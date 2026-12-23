#!/usr/bin/env python3
"""Check RankRoundTrip.lean, and send requests of the compiled home mixer through the compiled ranker and back.

    python3 -B checks/RankRoundTrip.py UPSTREAM_ROOT [--built DIR]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. The Rust stand-ins and drivers come from checks/RankRequestPath.py and
checks/RankReplyPath.py. `--built DIR` takes compiled modules from DIR if each has the same source text there and is newer than it and its imports.

1. The upstream files are the pinned ones. Each text of RoundTripProof/Edited.lean is an item of upstream with one change.
2. RankRoundTrip.lean and everything it imports compile without warnings. Its theorems use only Lean's standard axioms, and the kernel accepts the owned modules
   again in a replay. No forbidden construct appears in them. The claims name the public theorems, discharge nothing, and none of them is at `source`.
3. The loop on rustc. `VMRanker::score`, compiled from upstream, runs once with a ranker that fails, and its request is captured. The gRPC method, compiled from upstream
   with `rank`, answers exactly this request. Then `score` runs again on the same input with that answer. It must send the same request again.
4. The loop in Lean, on the same input. The parsed `score` runs in the `World` of the theorems, which makes its own request and its own answer. It is given neither. The lookups,
   every field of every request, every row of every answer, and the posts at the end must be those of rustc.
5. For the runs that `there_and_back` is about, the compiled programs must do what it says: each post has the score that was sent for it, as after the failed call.
6. Small controls: a repost alone, a post with a score of zero, a post with its repost, and two posts with one id.
7. Edits of the request, of the answer, and of the merge go through both. Each must change some run, and both must agree on every run.

Recorded from rustc and given to the evaluator: what the body of content dedup does to the scores. Not compared: DPP, debias, a value model with reported heads, NaN, and timeouts.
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
    text = P.patched(text, ("import RankRequestPath", "import RankRoundTrip"), ("def runWhole (tree : Option Rs)", LOOP + "\ndef runWhole (I : Items) (tree : Option Rs)"),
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

    def small(self, posts, config=False, cached=False):
        """Posts with one number each: id, id of the original or None, and a like prediction. With `cached` the number is the cached weighted score, which is served as it is."""
        lines = [self.single(i, original).split() for i, original, _ in posts]
        lone = self.single(None).split()
        i = next(k for k, (a, b) in enumerate(zip(lone, lines[0])) if a != b)   # Where the number of posts stands.
        out = lines[0][:i] + [str(len(posts))]
        for line, (_, _, x) in zip(lines, posts):
            rest = line[i + 1:]
            end = len(rest) - (len(lone) - i - 1) - 7   # Seven tokens for this post come later.
            post = rest[:end]
            if cached:
                need(post[-12:-10] == ["0", "-"], "the small cases have another form")
                out += post[:-11] + ["+", S.bits(x)] + post[-10:]
            else:
                k = post.index(S.bits(0.5))
                out += post[:k] + [S.bits(x)] + post[k + 1:]
        if cached:
            need(out[i - 15:i - 11] == ["7", "1790000000000", "0", "0"], "the small cases have another form")
            out[i - 13] = "1"
        mid = lone[i + 1:]
        cut = len(mid) - 8   # topics "0 0", labels "0 0", and the four of the ranker.
        need(mid[cut:] == ["0", "0", "0", "0", "1", "1", "1", "-"], "the small cases have another form")
        out += mid[:cut] + ["-", "-", "-", "0", "0", "0", "-"] * len(posts) + ["0", "0", "0", "0", "@XDS", "@DNS", "1", "-"]
        return " ".join(out), config, True, (0, 0)


CONTROLS = {
    "post": ([(10, None, 0.5)], False), "repost": ([(20, 10, 0.5)], False), "zero": ([(10, None, 0.0)], False, True),
    "pair": ([(10, None, 0.5), (20, 10, 0.25)], False), "pair, config": ([(10, None, 0.5), (20, 10, 0.25)], True), "repost, config": ([(20, 10, 0.5)], True),
    "one id": ([(10, None, 0.5), (10, None, 0.25)], False),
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
    return failed, merged, [a for a, _ in answers], requests, ours, want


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


def check_theorem(gen, cases, failed, merged, answers, requests):
    """What the theorems say, on the compiled programs."""
    n = {"rounds without a config": 0, "with a post at zero": 0, "rounds with a config": 0, "with a cleared row": 0, "with another score than after a failure": 0}
    for (_, config, permit, down), a, b, answer, sent in zip(cases, failed, merged, answers, requests):
        if sent is None or not permit or Q.calls(b)[1][0] != "ok":
            continue
        rows, posts, sent = table(answer), posts_of(b), rows_of(sent, gen.names)
        need([r[0] for r in rows] == [r[0] for r in sent], "the answer has not one row for each post")
        came = [g for g in Q.calls(b)[0] if g[0] == "rank" and not down[g[1][0] == "dns"]]
        if not came or len({r[0] for r in rows}) < len(rows) or not rows:
            continue
        need([p[0] for p in posts] == [r[1] for r in rows], "a post has not the score of its row")
        if config:
            n["rounds with a config"] += 1
            n["with a cleared row"] += any(r[1] == S.bits(0.0) for r in rows)
            n["with another score than after a failure"] += posts != posts_of(a)
        else:
            need([p[0] for p in posts] == [r[2] for r in sent] and posts == posts_of(a), "without a config a post has another score than was sent, or than after a failed call")
            n["rounds without a config"] += 1
            n["with a post at zero"] += any(p[0] == S.bits(0.0) for p in posts)
    need(all(n.values()), f"never reached: {n}")
    print(f"theorem: on the compiled programs each post has the score of the row with its own id. {n}", flush=True)


def check_controls(gen, names, failed, merged, answers, requests):
    got = {n: ([r[:2] for r in rows_of(q, gen.names)], table(a), [p[0] for p in posts_of(m)], [p[0] for p in posts_of(f)])
           for n, f, m, a, q in zip(names, failed, merged, answers, requests)}
    zero = S.bits(0.0)
    sent, rows, final, local = got["repost"]
    need(sent == [("20", "10")] and rows[0][0] == "20" and final == [rows[0][1]] == local and final[0] != zero, "a repost is not matched under its own id")
    need(got["post"][2] == final, "a repost has another score than its original")
    sent, rows, final, local = got["zero"]
    need(rows == [("10", zero, None, 0)] and final == [zero], "a score of zero gives no row")
    need(got["pair"][2] == got["pair"][3] and len(set(got["pair"][2])) == 2, "a post and its repost are mixed up")
    sent, rows, final, local = got["pair, config"]
    need([r[0] for r in rows] == ["10", "20"] and rows[1][1] == zero == final[1] != local[1] and final[0] != zero, "content dedup does not clear the repost")
    sent, rows, final, local = got["one id"]
    need(final == [rows[1][1], local[1]] and final[0] != local[0], "two posts with one id are merged in another way")
    print(f"controls: {len(names)} small inputs. A repost is asked, answered and merged as itself. A score of zero has a row. With a config content dedup gives a repost next to its original a row with 0.0", flush=True)


# ---------------------------------------------------------------- everything together

def compare(tmp, lean, env, files, items, gen):
    homes, rankers = tmp / "home", tmp / "ranker"
    homes.mkdir()
    rankers.mkdir()
    P.CASE = ranker_case(files)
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
    few = cases[::3] + controls
    (lean / "Loop.lean").write_text(runner(files))
    ours = lambda tag, lines, *e: ((tmp / f"{tag}-lean.txt").write_text("\n".join(lines) + "\n"), S.run(["lean", "--run", "Loop.lean", tmp / f"{tag}-lean.txt", *e], lean, env).splitlines())[1]
    failed, merged, answers, requests, lines, want = around(tmp, "original", programs["home", None], programs["ranker", None], cases)
    known = dict(zip((c[0] for c in cases), want))

    def one(k):
        if k is None:
            I.compare(want, ours("original", lines), lines, "the loop")
            return
        side = "home" if at_home(EDITS[k]) else "ranker"
        pair = [programs[s, k if s == side else None] for s in ("home", "ranker")]
        *_, theirs, new = around(tmp, f"edit{k}", *pair, few)
        changed = sum(known[c[0]] != x for c, x in zip(few, new))
        need(changed, f"the edit {EDITS[k]} changes nothing")
        (lean / f"edit{k}.rs").write_text(change(EDITS[k])[2])
        I.compare(new, ours(f"edit{k}", theirs, f"{EDITS[k][1]}=edit{k}.rs"), theirs, f"edit {EDITS[k]}")
        return changed, new[-len(controls):]
    with ThreadPoolExecutor(WORKERS) as pool:
        results = list(pool.map(one, [None, *range(len(EDITS))]))[1:]
    sent = sum(r is not None for r in requests)
    print(f"loop: rustc and Lean agree on {len(cases)} runs, {sent} with a request: the lookups, every field of the requests, every row of the answers, and the posts at the end", flush=True)
    check_theorem(gen, cases, failed, merged, answers, requests)
    n = len(controls)
    check_controls(gen, list(CONTROLS), *(x[-n:] for x in (failed, merged, answers, requests)))
    # A row with 0.0 and a missing row, for the same input.
    place = list(CONTROLS).index("pair, config")
    dropped = [p[0] for p in posts_of(results[[e[0] for e in EDITS].index("dropLast")][1][place].rsplit("|", 1)[0])]
    need(dropped[1] == posts_of(failed[-n:][place])[1][0] != S.bits(0.0), "a missing row looks like a row with 0.0")
    counts = [c for c, _ in results]
    print(f"edits: rustc and Lean agree on all {len(EDITS)}. They change {counts} of {len(few)} runs. Without its row the repost of the control keeps its local score, with the row it has 0.0", flush=True)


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
