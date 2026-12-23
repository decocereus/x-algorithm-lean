#!/usr/bin/env python3
"""Check RankRoundTrip.lean, and send requests of the compiled home mixer through the compiled ranker and back.

    python3 -B checks/RankRoundTrip.py UPSTREAM_ROOT [--built DIR]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. The Rust stand-ins and drivers come from checks/RankRequestPath.py and
checks/RankReplyPath.py. `--built DIR` takes compiled modules from DIR if each has the same source text there and is newer than it and its imports.

1. The upstream files are the pinned ones. Each text of RoundTripProof/Edited.lean is an item of upstream with one change.
2. RankRoundTrip.lean and everything it imports compile without warnings. Its theorems use only Lean's standard axioms, and the kernel accepts the owned modules
   again in a replay. No forbidden construct appears in them. The claims name the public theorems and what they are about, discharge nothing, and none of them is at `source`.
3. The loop on rustc. `VMRanker::score`, compiled from upstream, runs once with a ranker that fails, and its request is captured. The gRPC method, compiled from upstream
   with `rank`, answers exactly this request. Then `score` runs again on the same input with that answer. It must send the same request again.
4. The loop in Lean, on the same input. The parsed `score` runs in the `World` of the theorems, which makes its own request and its own answer. It is given neither. The lookups,
   every field of every request, every row of every answer, the fallbacks that are counted, and the posts at the end must be those of rustc.
5. The runs that meet the conditions of `there_and_back` are counted apart from the others, and so are those that meet the conditions of `with_config`. In the first the compiled programs must do
   what the theorem says: each post has the score that was sent for it, all its fields are those after the failed call, and only the failed call counts a fallback.
6. Small controls. Some are lists that can get to this scorer: a post or a repost alone, a post with a score of zero, two posts with one picture, and two posts with the ids, authors, network marks and cached scores of `config_example`, where the
   compiled programs must give the numbers of that theorem. The others are lists that For You does not send: a post with its repost, and two posts with one id.
7. Edits of the request, of the answer, and of the merge go through both. Each must change some run, and both must agree on every run.

Recorded from rustc and given to the evaluator: what the body of content dedup does to the scores. Not compared: DPP, debias, a value model with reported heads, NaN, timeouts, and all
metrics but the fallbacks of `score`.
Agreement on samples is evidence about the evaluators on this platform, not a proof. The messages, their bytes, the clients, the services and the switches are stand-ins. In particular
nothing is encoded: this file hands each field over under its name. Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import sys
import time

sys.dont_write_bytecode = True
import Scoring as S
import ScoringInputs as I
import RankReplyPath as P
import RankRequestPath as Q

ROOT = Path(__file__).resolve().parent.parent
OWN = ["RankRoundTrip"] + ["RoundTripProof." + p.stem for p in sorted((ROOT / "RoundTripProof").glob("*.lean"))]
WORKERS = 3
need = I.need
SCORE = "score"
# Name in Edited.lean if it is there, item, old Rust, new Rust.
EDITS = [
    ("askOriginal", "requestCandidate", "tweet_id: c.tweet_id", "tweet_id: c.retweeted_tweet_id.unwrap_or(c.tweet_id)"),
    ("askStale", "requestCandidate", "score: local.score", "score: c.score"),
    ("answerOriginal", "rankedCandidates", "tweet_id: c.tweet_id", "tweet_id: if c.is_retweet { c.retweeted_tweet_id } else { c.tweet_id }"),
    ("dropLast", "rankedCandidates", "        .zip(final_scores)\n", "        .zip(final_scores)\n        .take(req.candidates.len() - 1)\n"),
    (None, "rank", "s.unwrap_or(0.0)", "s.unwrap_or(1.0)"),
    (None, SCORE, "returned.remove(&c.tweet_id)", "returned.remove(&c.author_id)"),
    (None, SCORE, "if missing > 0 {", "if missing > 1 {"),
]


# ---------------------------------------------------------------- text and claims

def check_text(files, items):
    texts = dict(re.findall(r'^(?:read_item|reply_item) (\w+) r##"(.*?)"##$', (ROOT / "RoundTripProof/Edited.lean").read_text(), re.M | re.S))
    for name, item, old, new in EDITS:
        text = items[item][1]
        need(files[items[item][0]].count(text) == 1 and text.count(old) == 1, f"cannot edit {item}")
        need(name is None or texts.pop(name) == text.replace(old, new), f"{name} is not {item} with the edit of this file")
    need(not texts, f"Edited.lean has other texts: {sorted(texts)}")
    print(f"source: the pinned files, and {sum(e[0] is not None for e in EDITS)} edited texts with one change each", flush=True)


def check_claims(files):
    claims = json.loads((ROOT / "Inventory/claims/RankRoundTrip.json").read_text())
    public = {"RankRoundTrip." + n for n in re.findall(r"^theorem (\w+)", (ROOT / "RankRoundTrip.lean").read_text(), re.M)}
    need({t for c in claims for t in c["theorems"]} == public, "the claims and the public theorems differ")
    need(not any("discharges" in c for c in claims) and {c["level"] for c in claims} <= {"differential", "model"}, "a claim says more than this check shows")
    need(all(c["sources"] for c in claims), "a claim names no upstream source, which VerifyAll.py refuses")
    for path in {p for c in claims for p in c["sources"]}:
        need(path in files, f"the claims name {path}, which is not pinned here")
        for n in {n for c in claims for n in c["sources"].get(path, [])}:
            need(re.search(rf"\bfn {n}\b", files[path]), f"{path} has no {n}")
    print(f"claims: {len(claims)} claims name all {len(public)} public theorems, none of them at source", flush=True)


def lean_modules():
    texts, todo = {}, ["RankRoundTrip"]
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name not in texts and path.is_file():
            texts[name] = path.read_text()
            todo += re.findall(r"^import (\S+)", texts[name], re.M)
    for name in OWN:
        need(name in texts, f"{name} is not imported")
        code = re.sub(r'/-.*?-/|--[^\n]*|r##".*?"##', "", texts[name], flags=re.S)
        need(not re.search(I.FORBIDDEN, code), f"{name} uses a construct this check forbids")
    return texts


# ---------------------------------------------------------------- the home mixer

def count_fallbacks():
    """`record_fallback` of the home mixer writes to a stand-in that remembers it. It is shown after the calls of a run."""
    Q.CRATES["xai_stats_receiver"] = """thread_local! { pub static SEEN: std::cell::RefCell<Vec<String>> = Default::default(); }
pub struct R; impl R { pub fn incr(&self, name: &str, labels: &[(&str, &str)], n: u64) {
  if name.ends_with(".local_score_fallback") { SEEN.with(|s| s.borrow_mut().push(format!("fallback {} {n}", labels[0].1))) } } }
pub fn global_stats_receiver() -> Option<R> { Some(R) }"""
    Q.MAIN = P.patched(Q.MAIN, ('let calls = now(|n| n.log.join(" ; "));', 'let calls = now(|n| n.log.iter().cloned().chain(xai_stats_receiver::SEEN.take()).collect::<Vec<_>>().join(" ; "));'))


# ---------------------------------------------------------------- the ranker, on a request of the home mixer

def ranker_case(files):
    """The driver of the compiled gRPC method. It reads the request as `Show` of the home mixer's stand-in prints it, field by field."""
    uses = P.CASE[:P.CASE.index("fn case(t: &mut T)")]
    scores = ", ".join(f"{n}: " + ("{ t.v(T::f); Default::default() }" if n == "continuous_values" else "t.o(T::f)") for n in Q.scores(files))
    return uses + """
fn text(t: &mut T) -> String { t.s().strip_prefix("'").unwrap().to_string() }
fn features(t: &mut T) { t.b(); t.o(T::n::<i32>); t.b(); t.v_n(4); }
impl<'a> T<'a> { fn v_n(&mut self, n: usize) { for _ in 0..n { self.s(); } } }
/// `CandidatePayload` of the home mixer, in the bytes of the stand-in that the ranker decodes.
fn payload(t: &mut T) -> Vec<u8> {
  if t.b() { return vec![] }
  t.o(features); t.o(features); t.o(T::b); let quoted: u64 = t.n(); t.o(T::n::<u64>); t.o(T::n::<u64>); t.o(T::n::<u64>);
  let marks = [t.b(), t.b(), t.b()].map(|b| b.show()).join(" "); t.v_n(4);
  let media = t.v(T::n::<u64>); let md5s = t.v(text); let sources = t.v(T::n::<u64>);
  let md5s = md5s.iter().fold(md5s.len().to_string(), |s, x| s + " " + if x.is_empty() { "~" } else { x });
  format!("{marks} {quoted} {} {} {md5s} -", sources.show(), media.show()).into_bytes() }
fn sent(t: &mut T) -> pb::RankRequest {
  let viewer_id = t.n(); t.n::<u64>();
  let candidates = t.v(|t| pb::RankCandidate { tweet_id: t.n(), author_id: t.n(), retweeted_tweet_id: t.n(), score: t.o(T::f), in_network: t.b(), is_retweet: t.b(), is_reply: t.b(),
    is_mutual_follow_author: t.b(), cold_start_lift_to_rank: t.o(T::n), min_video_duration_ms: t.o(T::n), phoenix_scores: t.o(|t| pb::PhoenixScores { SENT_SCORES }), weighted_score: t.o(T::f),
    semantic_ids: t.v(T::n), fav_count: t.o(T::n), repost_count: t.o(T::n), experiment_payload: payload(t) });
  let value_model_id = text(t); let compute_value_model = t.b();
  let viewer = t.o(|t| pb::ViewerContext { user_id: t.n(), country_code: text(t), language_code: text(t), client_app_id: t.n(), client_version: t.o(text), user_roles: t.v(text), datacenter: text(t),
    has_phone_number: t.b(), resurrection_time_ms: t.o(T::n), product: text(t), now_ms: t.n(), fs_overrides: t.v(|t| (text(t), text(t))).into_iter().collect() });
  let (topic_request, include_top_heads, include_all_heads) = (t.b(), t.b(), t.b());
  t.v(|t| t.v_n(4)); t.n::<i32>(); let viewer_following_count = t.n();
  let experiment_payload = if t.b() { vec![] } else { t.o(T::n::<i64>); t.v(T::n::<i32>); t.v_n(2); t.o(T::n::<u64>); t.v(T::n::<u64>); t.v(T::n::<u64>); b"payload".to_vec() };
  pb::RankRequest { viewer_id, candidates, value_model_id, compute_value_model, viewer, viewer_following_count, topic_request, include_top_heads, include_all_heads, dpp_params: None, experiment_payload } }
fn case(t: &mut T) -> String {
  let config = t.b().then(|| Arc::new(ranking_config::RankingConfig::from_yaml("").unwrap())); let permits = t.n();
  let req = sent(t);
  let debias = DebiasModels { user: None, user_alt: None, user_changed_at_ms: 0 };
  let server = VMRankerServiceImpl { request_semaphore: Arc::new(tokio::sync::Semaphore(permits)), dpp: None, config: config.clone(), user_debias_alt: None, user_debias: None };
  let answer = guard(|| match finish(server.rank(tonic::Request(req.clone()))) { Ok(r) => r.0.candidates.show(), Err(e) => e.0.into() });
  // For the evaluator: what the body of content dedup does to the scores of the value model.
  let p = scoring::probe_params(&req, config.as_deref());
  let wants = req.compute_value_model || p.as_ref().is_some_and(|p| p.get(ps::ComputeValueModel));
  let vm = m::compute(&req, p.as_ref(), config.as_deref().map(|c| c.author_rules()), wants, &debias);
  let seen = scoring::probe_stages(&req, p.as_ref(), scoring::probe_served(&req, vm.as_ref())).swap_remove(1);
  let seen = seen.iter().fold(seen.len().to_string(), |s, (a, b)| format!("{s} {} {}", a.show(), b.show()));
  format!("{answer}\\t{seen}") }
impl Show for String { fn show(&self) -> String { self.clone() } }
""".replace("SENT_SCORES", scores)


# ---------------------------------------------------------------- Lean

LOOP = r'''
/-- The two texts of the ranker, with another one for each if given. -/
def rankE (I : Items) (O : ReplyPathProof.Outside Float) : ScoringInputs.Fn Float :=
  let G := ReplyPathProof.rankCtx fm O
  ReplyPathProof.callFn { G with fns := G.fns.map fun (n, f) => (n, match n == "ranked_candidates", I "rankedCandidates" with
    | true, some t => ReplyPathProof.callFn { fm, dflt := some (.list []) } "Self" t
    | _, _ => f) } "Self" ((I "rank").getD ReplyPathProof.Src.rank)
/-- `Site.reach` and `buildText` around edited texts. -/
def reachE (I : Items) (s : RoundTripProof.Site Float) : List V → Except V (List (OutcomeProof.Row Float))
  | [_, _, Q] => match s.down with
    | some e => .error e
    | none => RoundTripProof.heard (ReplyPathProof.handlerFn fm s.around (rankE I s.outside) [ReplyPathProof.serviceV s.server s.around, .ctor "Request" [RoundTripProof.carried Q]])
  | _ => .error (.str "arguments")
def builtE (I : Items) (E : Elsewhere Float) (marks : List V → List (Event Float) → Nat → Marks) (vs : List V) (past : List (Event Float)) : Reply V := match vs with
  | [_, q, .list cs, .list ns, .list ts, .list ls] => match shapeFn fm [.val q] [] with
    | .ok h _ => match buildE I E [.val h, .val q, .val (.list cs), .val (.list ns), .val (.list ts), .val (.list (marked (marks vs past) ls 0))] [] with
      | .ok r _ => .gave r
      | _ => .silent
    | _ => .silent
  | _ => .silent
/-- The loop. Without an edit it is the `World` of the theorems. -/
def loop (I : Items) (at' : List V → List (Event Float) → RoundTripProof.Site Float) (O : Outside Float) (E : Elsewhere Float) (marks : List V → List (Event Float) → Nat → Marks) : Outside Float :=
  let W := RoundTripProof.World fm at' O E marks
  let W := if (I "requestCandidate").isSome then { W with build := builtE I E marks } else W
  if (I "rankedCandidates").isSome || (I "rank").isSome then
    { W with dns := fun vs past => .gave (reachE I (at' vs past) vs), xds := fun vs past => .gave (reachE I (at' vs past) vs) } else W
example (at' O E marks) : loop (fun _ => none) at' O E marks = RoundTripProof.World fm at' O E marks := rfl

/-- A stage that is known on some lists only. -/
def known (l : List (List (Option Float) × List (Option Float))) (x : List (Option Float)) : ScoringInputs.Ans (List (Option Float)) :=
  match l.find? fun p => p.1.map (·.map Float.toBits) == x.map (·.map Float.toBits) with
  | some p => .ok p.2
  | none => .stuck "content dedup with other scores"
/-- The service. Its value model is the parsed one with the parsed weights and scorer, at the published parameters. -/
def siteOf (config permit : Bool) (dedup : List (List (Option Float) × List (Option Float))) (down : Option V) : RoundTripProof.Site Float where
  down
  outside := {
    compute := ScoringInputs.computeFn fm { clock := 1790000000000, coin := false, rules := fun _ => 0, debias := none, weights := LocalValueProof.rankerWeights fm,
                                            scores := LocalValueProof.rankerScores fm, heads := fun _ => .stuck "heads" }
    resolve := fun _ => ScoringInputs.publishedTable fm, anonymous := ScoringInputs.publishedTable fm
    demote := fun _ => .stuck "demotion", dedup := known dedup, critic := fun _ => .stuck "critic", diversify := fun _ _ _ => .stuck "DPP", history := fun _ => [], codes := fun _ => []
    dropped := false }
  around := { permit, coin := true, user := none, user_alt := none, changed_at := 0, sorts := fun _ l => .ok l }
  server := ⟨none, false, config⟩
'''
MAIN = r'''
def main (args : List String) : IO Unit := do
  let file :: edits := args | throw (.userError "usage")
  let lines := (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "")
  let (I, tree) ← match edits with
    | [] => pure ((fun _ => none : Items), none)
    | e :: _ => do
      let [name, path] := e.splitOn "=" | throw (.userError "usage")
      let text ← IO.FS.readFile path
      let some t := (if name == "score" then OutcomeProof.parseItem text else if name == "requestCandidate" then ScoringInputs.readItem text else ReplyPathProof.parseItem text)
        | throw (.userError s!"{name}: the edited text is outside the fragment")
      pure (if name == "score" then ((fun _ => none), some t) else ((fun n => if n == name then some t else none), none))
  for l in lines do
    let s := ((runWhole I tree).run ((l.splitOn " ").filter (· != ""))).1
    IO.println (" ".intercalate ((s.splitOn " ").filter (· != "")))
'''


def runner(files):
    """The runner of checks/RankRequestPath.py for the whole of `score`, with the service in place of the scripted answers."""
    text = Q.WHOLE[:Q.WHOLE.index("def main (args")]
    text = P.patched(text, ("import RankRequestPath", "import RankRoundTrip"), ('    | "rank", [.ctor _ [.str c], _, r] =>', '    | "record_fallback", [.str r, .int _ n] => some s!"fallback {r} {n}"\n    | "rank", [.ctor _ [.str c], _, r] =>'),
        ("def runWhole (tree : Option Rs)", LOOP + "\ndef runWhole (I : Items) (tree : Option Rs)"),
        ('  unless (← get).isEmpty do return "leftover input"\n', '  let config ← flag; let permit ← flag; let dedup ← vec (do return (← vec (opt num), ← vec (opt num)))\n  unless (← get).isEmpty do return "leftover input"\n'),
        ("  let O' := RankRequestPath.filled fm O (elsewhere c) marks\n", """  -- The scripted answers say only which route is down.
  let downOf := fun (r : Reply (Except V (List (OutcomeProof.Row Float)))) => match r with | .gave (.ok _) => none | _ => some (Val.str "scripted")
  let isXds := fun (vs : List V) => match vs with | .ctor _ [.str "xds"] :: _ => true | _ => false
  let O' := loop I (fun vs _ => siteOf config permit dedup (downOf (if isXds vs then xds else dns))) O (elsewhere c) marks
"""),
        ("""  return s!"{" ; ".intercalate (h.calls.filterMap called)} | {how}\"""", """  let row := fun (r : OutcomeProof.Row Float) => s!"{r.id} {show' (.flt r.score)} {show' (optV .flt r.weighted)} {r.heads.length}"
  let answers := h.calls.filterMap fun e => if e.name != "rank" then none else match (if isXds e.args then O'.xds else O'.dns) e.args [] with
    | .gave (.ok rs) => some (" ".intercalate (toString rs.length :: rs.map row))
    | _ => some "failed"
  return s!"{" ; ".intercalate (h.calls.filterMap called)} | {how} | {" ; ".intercalate answers}\""""))
    return Q.runner(files, text + MAIN)


# ---------------------------------------------------------------- cases

class Gen(Q.Gen):
    """Inputs for `VMRanker::score` with two open places, `@XDS` and `@DNS`, for the answers. A case is the line, the server, and which route is down."""

    def rows(self, ids):
        return ["0"]   # Attached or decoded responses are not the subject here.

    def reply(self, good, p=0.8, bad="123"):
        self.asked += 1   # `whole` asks for topics, labels, the two routes, and the cached critic, in this order.
        if self.asked in (3, 4):
            return ["@XDS" if self.asked == 3 else "@DNS"]
        return super().reply(good, p, bad) if self.asked < 3 else ["1"]

    def loop(self, size, config):
        self.asked, r = 0, self.r
        line = self.whole(size).split()
        if config:   # No reported heads. Their switches are the first tokens.
            i = 0
            for _, n in Q.FLAGS:
                k = 2 if line[i] == "+" else 1
                if n in ("EnableUnderTheHood", "EnablePostHeadsCard"):
                    line[i:i + k], k = ["+", "0"], 2
                i += k
            line[i + 5 + int(line[i + 4])] = "0"   # After the user, the time, two switches and the topics.
        return " ".join(line), config, r.random() < 0.92, r.choice([(0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (1, 1)])

    def small(self, posts, config=False, cached=False, second=False):
        """Posts with one number each: id, id of the original or None, a like prediction, and what else is not as in `single`. With `cached` the number is the cached weighted score, which is
        served as it is. With `second` there is an xDS client whose route is down, and DNS is tried after it."""
        lines = [self.single(i, original).split() for i, original, *_ in posts]
        lone = self.single(None).split()
        i = next(k for k, (a, b) in enumerate(zip(lone, lines[0])) if a != b)   # Where the number of posts stands.
        out = lines[0][:i] + [str(len(posts))]
        for line, (_, original, x, *more) in zip(lines, posts):
            more = more[0] if more else {}
            rest = line[i + 1:]
            end = len(rest) - (len(lone) - i - 1) - 7   # Seven tokens for this post come later.
            post = rest[:end]
            network = 3 if original is None else 4
            need(post[1] == "3" and post[network:network + 2] == ["+", "1"] and post[-12:-10] == ["0", "-"] and post[-6] == "-", "the small cases have another form")
            post[1] = str(more.get("author", 3))
            post[network + 1] = str(int(not more.get("out", False)))
            tail = post[-11:]
            if cached:
                tail[0:1] = ["+", S.bits(x)]
            if "picture" in more:
                tail[-6:-5] = ["+", "1", str(more["picture"]), "0", "0"]
            post = post[:-11] + tail
            if not cached:
                k = post.index(S.bits(0.5))
                post[k] = S.bits(x)
            out += post
        if cached:
            need(out[i - 15:i - 11] == ["7", "1790000000000", "0", "0"], "the small cases have another form")
            out[i - 13] = "1"
        mid = lone[i + 1:]
        # At the end are topics "0 0", labels "0 0", and the four of the ranker.
        need(mid[-8:] == ["0", "0", "0", "0", "1", "1", "1", "-"], "the small cases have another form")
        need(mid[:10] == "0 0 0 0 - - 0 0 1 0".split(), "the small cases have another form")
        if second:
            mid[:10] = f"0 0 0 1 VMRankerEnableFallback {self.keys['VMRankerEnableFallback']} b 1 - - 1 0 1 0".split()
        out += mid[:-8] + ["-", "-", "-", "0", "0", "0", "-"] * len(posts) + ["0", "0", "0", "0", "@XDS", "@DNS", "1", "-"]
        return " ".join(out), config, True, (int(second), 0)


# Lists that can get to this scorer, and after them lists that For You does not send. `turned` has the ids, authors, network marks and cached scores of `config_example`, `one picture` the numbers of `zero_and_missing`,
# and `second route` those of `second_route`.
CONTROLS = {
    "post": ([(10, None, 0.5)], False), "repost": ([(20, 10, 0.5)], False), "zero": ([(10, None, 0.0)], False, True), "repost, config": ([(20, 10, 0.5)], True),
    "turned": ([(1, None, 3.5, {"author": 11, "out": True}), (2, None, 3.3, {"author": 12})], True, True),
    "one picture": ([(1, None, 3.5, {"author": 11, "picture": 77}), (2, None, 2.0, {"author": 12, "picture": 77})], True, True),
    "second route": ([(1, None, 3.5), (2, None, 2.0)], False, True, True),
    "pair": ([(10, None, 0.5), (20, 10, 0.25)], False), "pair, config": ([(10, None, 0.5), (20, 10, 0.25)], True), "one id": ([(10, None, 0.5), (10, None, 0.25)], False),
}


# ---------------------------------------------------------------- the loop on rustc

def request(line):
    """The request of a run, if one was sent. All calls of the run must have the same."""
    sent = {tuple(w[1:] if g == "rank" else w) for g, w in Q.calls(line)[0] if g in ("rank", "predict")}
    need(len(sent) <= 1, "one run sends two different requests")
    return " ".join(sent.pop()) if sent else None


def around(tmp, tag, home, ranker, cases):
    """Failed run, captured request, answer, second run. Gives for each case the lines of the two runs, the answer, and the line for Lean."""
    def run(program, name, lines, *more):
        path = tmp / f"{tag}-{name}.txt"
        path.write_text("\n".join(lines) + "\n")
        out = S.run([program, path, *more], tmp).splitlines()
        need(len(out) == len(lines), f"{tag}: a run of {name} is missing")
        return out
    fill = lambda line, xds, dns: line.replace("@XDS", xds).replace("@DNS", dns)
    failed = run(home, "failed", [fill(c[0], "1", "1") for c in cases], "whole")
    requests = [request(x) for x in failed]
    where = [i for i, x in enumerate(requests) if x is not None]
    replies = dict(zip(where, (x.split("\t") for x in run(ranker, "ranker", [f"{int(cases[i][1])} {int(cases[i][2])} {requests[i]}" for i in where]))))
    lines, ours, answers = [], [], []
    for i, (line, config, permit, down) in enumerate(cases):
        answer, seen = replies.get(i, ["0", "0"])
        good = answer[0].isdigit()
        need(good or answer == "exhausted" and not permit, f"{tag}: the ranker answers {answer}")
        lines.append(fill(line, *("1" if d or not good else "0 " + answer for d in down)))
        ours.append(fill(line, *("1" if d else "0 0" for d in down)) + f" {int(config)} {int(permit)} {seen}")
        answers.append((answer, down))
    merged = run(home, "merged", lines, "whole")
    for i, (a, b) in enumerate(zip(requests, merged)):
        need(request(b) == a, f"{tag}: the request depends on the answer in case {i}")
    want = []
    for (answer, down), line in zip(answers, merged):
        w = answer.split()
        came = [("failed" if down[g[1][0] == "dns"] or not w[0].isdigit() else short(answer)) for g in Q.calls(line)[0] if g[0] == "rank"]
        want.append(" ".join(f"{line} | {' ; '.join(came)}".split()))
    return failed, merged, [a for a, _ in answers], requests, ours, want, [replies.get(i, ["0", "0"])[1] for i in range(len(cases))]


def table(answer):
    """The rows of an answer: id, score, weighted score or None, number of heads."""
    t = iter(answer.split())
    rows = []
    for _ in range(int(next(t))):
        i, score = next(t), next(t)
        weighted = next(t) if next(t) == "+" else None
        heads = int(next(t))
        for _ in range(3 * heads):
            next(t)
        rows.append((i, score, weighted, heads))
    need(next(t, None) is None, "an answer has another form")
    return rows


def short(answer):
    return " ".join([answer.split()[0], *(f"{i} {s} {'-' if w is None else '+ ' + w} {h}" for i, s, w, h in table(answer))])


def posts_of(line):
    """Final score and weighted score of each post after a run."""
    end = Q.calls(line)[1]
    need(end[0] == "ok", f"a run ends with {end[0]}")
    t, out = iter(end[2:]), []
    for _ in range(int(end[1])):
        pair = [next(t) if next(t) == "+" else None for _ in range(2)]
        if next(t) == "+":
            next(t)
        for _ in range(5):
            next(t)
        out.append(tuple(pair))
    return out


def rows_of(text, names):
    """Id, id of the original and score of each row of a request."""
    t = iter(text.split())
    opt = lambda: next(t) if next(t) == "+" else None
    skip = lambda n: [next(t) for _ in range(n)]
    many = lambda: skip(int(next(t)))
    def features():
        if next(t) == "+":
            skip(1); opt(); skip(5)
    skip(2)
    out = []
    for _ in range(int(next(t))):
        i, _, original = skip(3)
        score = opt()
        skip(4); opt(); opt()
        if next(t) == "+":
            for n in names:
                many() if n == "continuous_values" else opt()
        opt(); many(); opt(); opt()
        if next(t) == "0":
            features(); features(); opt(); skip(1); opt(); opt(); opt(); skip(7); many(); many(); many()
        out.append((i, original, score))
    return out


def fallbacks(line):
    return [w for g, w in Q.calls(line)[0] if g == "fallback"]


def conditions(case, merged, sent, seen):
    """Whether a run meets the conditions of `there_and_back`, or with a config those of `with_config`, and why not. The query is read back from the line."""
    line, config, permit, down = case
    t = line.split()
    flags, i = {}, 0
    for _, n in Q.FLAGS:
        flags[n], i = (t[i + 1], i + 2) if t[i] == "+" else (None, i + 1)
    cached, rescore = t[i + 2] == "1", t[i + 3] == "1"
    over = lambda n, default: t[t.index(n) + 3] if n in t else default
    critic = cached and not rescore and over("EnableRankerVmRank", "0") == over("EnableCachedCritic", "0") == "1" and over("PageDecodeEta", S.bits(0.0)) == S.bits(1.0)
    ids = [r[0] for r in sent]
    if len(set(ids)) < len(ids):
        return "one id twice"
    if critic:
        return "the cached critic is wanted"
    if not permit:
        return "no permit"
    xds = any(g == "rank" and w[0] == "xds" for g, w in Q.calls(merged)[0])
    if down[1] or xds and down[0] and over("VMRankerEnableFallback", "0") == "0":
        return "a route is down"
    if config:
        if flags["ValueModelMode"] not in (None, "weighted") or any(n in t for n in ("FavoriteWeight", "ReplyWeight", "DwellWeight")):
            return "other parameters than the ranker"
        s = iter(seen.split())
        scores = lambda: [next(s) if next(s) == "+" else None for _ in range(int(next(s)))]
        if any(scores() != scores() for _ in range(int(next(s)))):
            return "content dedup finds a repeat"
    return None


def check_theorem(gen, cases, failed, merged, answers, requests, seen):
    """What the theorems say, on the compiled programs. The runs that a theorem is about are counted apart."""
    met = {"there_and_back": 0, "with xDS down and DNS after it": 0, "with a post at zero": 0, "with_config": 0, "with another score than after a failure": 0}
    out = {False: {}, True: {}}
    for case, a, b, answer, sent, dedup in zip(cases, failed, merged, answers, requests, seen):
        _, config, permit, down = case
        if sent is None:
            continue
        need(Q.calls(a)[1][0] == Q.calls(b)[1][0], "a run ends in another way without an answer")
        if Q.calls(b)[1][0] != "ok":
            why = "a service panics or is silent"
        else:
            sent, posts = rows_of(sent, gen.names), posts_of(b)
            why = conditions(case, b, sent, dedup)
            rows = table(answer) if answer[0].isdigit() else None
            need(rows is None or [r[0] for r in rows] == [r[0] for r in sent], "the answer has not one row for each post")
        if why:
            out[config][why] = out[config].get(why, 0) + 1
            continue
        need([p[0] for p in posts] == [r[1] for r in rows] and not fallbacks(b), "a post has not the score of its row, or a fallback is counted")
        need(fallbacks(a) == [["rpc_error", str(len(posts))]], "a failed call does not count one fallback")
        if config:
            need([p[1] for p in posts] == [r[2] for r in rows], "a post has not the weighted score of its row")
            met["with_config"] += 1
            met["with another score than after a failure"] += posts != posts_of(a)
        else:
            need([p[0] for p in posts] == [r[2] for r in sent] and Q.calls(b)[1] == Q.calls(a)[1], "without a config a post has another score than was sent, or another field than after a failed call")
            met["there_and_back"] += 1
            met["with xDS down and DNS after it"] += any(g == "rank" and w[0] == "xds" and down[0] for g, w in Q.calls(b)[0])
            met["with a post at zero"] += any(p[0] == S.bits(0.0) for p in posts)
    need(all(met.values()), f"never reached: {met}")
    print(f"theorem: runs that meet the conditions: {met}. Other runs with a request, by the first condition that fails: without a config {out[False]}, with one {out[True]}", flush=True)


def check_controls(gen, names, failed, merged, answers, requests, dropped):
    got = {n: ([r[:2] for r in rows_of(q, gen.names)], table(a), [p[0] for p in posts_of(m)], [p[0] for p in posts_of(f)])
           for n, f, m, a, q in zip(names, failed, merged, answers, requests)}
    counted = {n: fallbacks(m) for n, m in zip(names, merged)}
    zero, bits = S.bits(0.0), lambda *xs: [S.bits(x) for x in xs]
    sent, rows, final, local = got["repost"]
    need(sent == [("20", "10")] and rows[0][0] == "20" and final == [rows[0][1]] == local and final[0] != zero, "a repost is not matched under its own id")
    need(got["post"][2] == final, "a repost has another score than its original")
    sent, rows, final, local = got["zero"]
    need(rows == [("10", zero, None, 0)] and final == [zero], "a score of zero gives no row")
    # The numbers of `config_example`.
    place = names.index("turned")
    sent, rows, final, local = got["turned"]
    need([r[0] for r in sent] == ["1", "2"] and [r[2] for r in rows_of(requests[place], gen.names)] == local == bits(3.5, 3.3), "the request of config_example has other scores")
    need(rows == [("1", *bits(2.625, 3.5), 0), ("2", *bits(3.3, 3.3), 0)] and final == bits(2.625, 3.3) and [p[1] for p in posts_of(merged[place])] == bits(3.5, 3.3),
         "the compiled programs give other numbers than config_example")
    # Two ordinary posts with one picture. The row of the second has 0.0. Without the row it keeps its score.
    sent, rows, final, local = got["one picture"]
    need([r[1] for r in rows] == final == bits(3.5, 0.0) and local == bits(3.5, 2.0), "content dedup does not clear the second post with one picture")
    gone = {n: (table(x.rsplit("|", 1)[1])[:], [p[0] for p in posts_of(x.rsplit("|", 1)[0])], fallbacks(x.rsplit("|", 1)[0])) for n, x in zip(names, dropped) if n in ("one picture", "zero")}
    need(gone["one picture"][1:] == (local, [["missing_candidate", "1"]]) and len(gone["one picture"][0]) == 1, "a missing row looks like a row with 0.0")
    need(gone["zero"] == ([], [zero], [["missing_candidate", "1"]]), "a post at zero does not count its missing row")
    routes = [w for g, w in Q.calls(merged[names.index("second route")])[0] if g == "rank"]
    need([w[0] for w in routes] == ["xds", "dns"] and routes[0][1:] == routes[1][1:] and got["second route"][2] == bits(3.5, 2.0), "DNS does not answer after xDS is down")
    # Lists that For You does not send.
    need(got["pair"][2] == got["pair"][3] and len(set(got["pair"][2])) == 2, "a post and its repost are mixed up")
    sent, rows, final, local = got["pair, config"]
    need([r[0] for r in rows] == ["10", "20"] and rows[1][1] == zero == final[1] != local[1] and final[0] != zero, "content dedup does not clear the repost")
    sent, rows, final, local = got["one id"]
    need(final == [rows[1][1], local[1]] and final[0] != local[0], "two posts with one id are merged in another way")
    need(counted == {n: [["missing_candidate", "1"]] if n == "one id" else [] for n in names}, f"other fallbacks are counted: {counted}")
    print(f"controls: {len(names)} small inputs. A repost alone is asked, answered and merged as itself. Two posts with the cached scores of config_example go out with 3.5 and 3.3 and come back with 2.625 and 3.3. "
          "Of two posts with one picture the second has a row with 0.0 and ends with it. With the edit that drops the row it keeps 2, and a fallback is counted", flush=True)


# ---------------------------------------------------------------- everything together

def compare(tmp, lean, env, files, items, gen):
    homes, rankers = tmp / "home", tmp / "ranker"
    homes.mkdir()
    rankers.mkdir()
    P.CASE = ranker_case(files)
    count_fallbacks()
    with ThreadPoolExecutor(2) as pool:
        libs = [pool.submit(Q.rust_crates, homes, files), pool.submit(P.base_program, rankers, files)]
        libs = [x.result() for x in libs]
    at_home = lambda e: e[1] in ("requestCandidate", SCORE)
    change = lambda e: (items[e[1]][0], items[e[1]][1], items[e[1]][1].replace(e[2], e[3]))
    jobs = [("home", None), ("ranker", None)] + [("home" if at_home(e) else "ranker", k) for k, e in enumerate(EDITS)]

    def compiled(job):
        side, k = job
        edit = None if k is None else change(EDITS[k])
        name = "original" if k is None else f"edit{k}"
        return Q.program(homes, libs[0], files, name, edit) if side == "home" else P.program(rankers, libs[1], files, P.embedded(), name, edit)
    with ThreadPoolExecutor(WORKERS) as pool:
        programs = dict(zip(jobs, pool.map(compiled, jobs)))
    print(f"rust: `VMRanker::score` and the gRPC method compiled from upstream, and {len(EDITS)} edited copies", flush=True)
    controls = [gen.small(*c) for c in CONTROLS.values()]
    cases = [gen.loop(n, c) for c in (False, True) for n in (1, 1, 2, 3, 4, 6, 9) for _ in range(16)] + controls
    few = cases[:-len(controls)][::3] + controls
    (lean / "Loop.lean").write_text(runner(files))
    ours = lambda tag, lines, *e: ((tmp / f"{tag}-lean.txt").write_text("\n".join(lines) + "\n"), S.run(["lean", "--run", "Loop.lean", tmp / f"{tag}-lean.txt", *e], lean, env).splitlines())[1]
    failed, merged, answers, requests, lines, want, seen = around(tmp, "original", programs["home", None], programs["ranker", None], cases)
    known = dict(zip((c[0] for c in cases), want))

    def one(k):
        if k is None:
            I.compare(want, ours("original", lines), lines, "the loop")
            return
        side = "home" if at_home(EDITS[k]) else "ranker"
        pair = [programs[s, k if s == side else None] for s in ("home", "ranker")]
        *_, theirs, new, _ = around(tmp, f"edit{k}", *pair, few)
        changed = sum(known[c[0]] != x for c, x in zip(few, new))
        need(changed, f"the edit {EDITS[k]} changes nothing")
        (lean / f"edit{k}.rs").write_text(change(EDITS[k])[2])
        I.compare(new, ours(f"edit{k}", theirs, f"{EDITS[k][1]}=edit{k}.rs"), theirs, f"edit {EDITS[k]}")
        return changed, new[-len(controls):]
    with ThreadPoolExecutor(WORKERS) as pool:
        results = list(pool.map(one, [None, *range(len(EDITS))]))[1:]
    sent = sum(r is not None for r in requests)
    recorded = sum(c[1] and x != "0" for c, x in zip(cases, seen))
    print(f"loop: rustc and Lean agree on {len(cases)} runs, {sent} with a request: the lookups, every field of the requests, every row of the answers, the fallbacks, and the posts at the end. "
          f"In {recorded} of them what content dedup did is recorded from rustc and not compared", flush=True)
    check_theorem(gen, cases, failed, merged, answers, requests, seen)
    n = len(controls)
    check_controls(gen, list(CONTROLS), *(x[-n:] for x in (failed, merged, answers, requests)), results[[e[0] for e in EDITS].index("dropLast")][1])
    counts = [c for c, _ in results]
    print(f"edits: rustc and Lean agree on all {len(EDITS)}. They change {counts} of {len(few)} runs.", flush=True)


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("upstream", type=Path)
    args.add_argument("--built", type=Path)
    args = args.parse_args()
    start = time.time()
    files = {**P.load(args.upstream), **Q.load(args.upstream)}
    score = S.body(files[Q.RANKER], "    async fn score(", "\n    }")
    need(f'r##"{score}"##' in (ROOT / "OutcomeProof/Source.lean").read_text(), "the text of `score` is not that of OutcomeProof")
    items = {**P.embedded(), "requestCandidate": Q.embedded()["requestCandidate"][1:], SCORE: (Q.RANKER, score)}
    check_text(files, items)
    check_claims(files)
    texts = lean_modules()
    with TemporaryDirectory() as name:
        tmp = Path(name).resolve()
        lean = tmp / "lean"
        lean.mkdir()
        env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": str(lean)}
        Q.OWN, Q.WORKERS = OWN, 1   # One Lean module after the other.
        Q.AUDIT = I.AUDIT.replace("import ScoringInputs", "import RankRoundTrip").replace("`ScoringInputs)", "`RankRoundTrip)").replace("`ScoringInputProof)", "`RoundTripProof)")
        Q.build(lean, env, texts, args.built and args.built.resolve())
        with ThreadPoolExecutor(2) as pool:
            Q.WORKERS = WORKERS
            jobs = [pool.submit(compare, tmp, lean, {**env, "LEAN_NUM_THREADS": "1"}, files, items, Gen(files)), pool.submit(Q.replay, lean, env)]
            for j in jobs:
                j.result()
    print(f"done in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
