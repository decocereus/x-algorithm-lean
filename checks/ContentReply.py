#!/usr/bin/env python3
"""Check ContentReply.lean, and compare the parsed `rank` with the parsed content dedup inside with rustc.

    python3 -B checks/ContentReply.py UPSTREAM_ROOT [--built DIR]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. The Rust stand-ins come from checks/RankReplyPath.py. `--built DIR` takes compiled modules
from DIR if each has the same source text there and is newer than it and its imports.

1. The upstream files are the pinned ones, and the parsed texts are in them. Without DPP `rank` makes these calls in this order: value model, demotion, content dedup, critic, rows.
2. ContentReply.lean and everything it imports compile without warnings. Its theorems use only Lean's standard axioms, and the kernel accepts the owned modules again in a
   replay. No forbidden construct appears in them. The claims name the public theorems, discharge nothing, and none of them is at `source`.
3. rustc compiles the upstream `rank` with the upstream value model and content dedup, and runs it on made-up messages with finite numbers. Lean gets the same input and nothing that
   rustc computed. It builds the message of `RequestPathProof` and runs `rankWith` with the parsed `apply` and the parsed value model. All rows must be equal: ids, both scores by their
   bits, and heads.
4. In the same run Lean computes `answer`, the formula of the theorems, from the scores of its own value model, and `rankFn` with the rule as its parameter. Both must give these rows.
5. Small messages with results that are written here by hand.
6. Edits of the Rust text go through both sides. Each must change some result, but for the neutral ones, which must change none. One edit takes the value model away. With it the
   scores that were sent go into content dedup, and so a missing score and a zero can be compared there.

Agreement on samples is evidence about the evaluators on this platform, not a proof. The protobuf messages, payload decoding, parameters and metrics are stand-ins.
Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import math
import os
import random
import re
import sys
import time

sys.dont_write_bytecode = True
import Scoring as S
import ScoringInputs as I
import RankReplyPath as P
import RankRequestPath as Q
from ScoringInputs import need

ROOT = Path(__file__).resolve().parent.parent
OWN = ["ContentReply"] + ["ContentReplyProof." + p.stem for p in sorted((ROOT / "ContentReplyProof").glob("*.lean"))]
SEED = 20261226
WORKERS = 2
ASKED = "req.compute_value_model || params.as_ref().is_some_and(|p| p.get(ComputeValueModel))"
call = lambda stage: f"\n    {stage}::apply(&req, params.as_ref(), &mut served_pre_dpp);"   # The one without DPP. The other one is indented more.

# What it is, the item, old Rust, new Rust.
AWAY = "the value model is taken away"
EDITS = [
    (AWAY, "rank", ASKED, "false"),
    ("content dedup is not called", "rank", call("content_dedup"), ""),
    ("a score that was taken is sent as 1", "rank", "s.unwrap_or(0.0)", "s.unwrap_or(1.0)"),
    ("the final score is sent as the weighted one", "rankedCandidates", "vm.weighted[i]", "vm.scores[i]"),
    ("the lowest score first", "dedupApply", "sb.total_cmp(sa)", "sa.total_cmp(sb)"),
    ("the larger index first on a tie", "dedupApply", "ia.cmp(ib)", "ib.cmp(ia)"),
    ("a repeat adds its keys", "dedupApply", "            continue;\n", ""),
    ("the quoted id counts as media", "dedupApply", "seen_posts.insert(quoted_post_id)", "seen_media.insert(quoted_post_id)"),
    ("the second switch is turned around", "dedupApply", "&& use_md5", "&& !use_md5"),
    ("neutral: the critic is not called, but it is idle", "rank", call("critic"), ""),
    ("neutral: demotion is not called, but it is off", "rank", call("negativity_demotion"), ""),
    ("neutral: zero is looked up, but is never there", "dedupApply", "id != 0 && seen_media.contains(&id)", "seen_media.contains(&id)"),
]


# ---------------------------------------------------------------- source and claims

def check_text(files, items):
    for name in ("rank", "rankedCandidates", "dedupApply", "resolveParams", "dppEnabled", "demotionApply", "criticApply"):
        path, text = items[name]
        need(files[path].count(text) == 1, f"{name} is not a unique text of {path}")
    rank = items["rank"][1]
    end = rank[rank.index('.map_err(|e| format!("DPP spawn_blocking failed: {e}"));\n    }\n'):]
    need(re.findall(r"\b(\w+::(?:compute|apply)|served_pre_dpp_scores|ranked_candidates)\(", end) ==
         ["value_model::compute", "served_pre_dpp_scores", "negativity_demotion::apply", "content_dedup::apply", "critic::apply", "ranked_candidates"], "`rank` has other steps without DPP")
    params = files["vm-ranker/params.rs"]
    for name, kind, value in (("ContentDedupEnabled", "bool", "true"), ("ContentDedupUseMd5", "bool", "true"), ("NegativityDemotionEnabled", "bool", "false"), ("CriticWeight", "f64", "0.0")):
        need(re.search(rf'param!\(\s*{name},\s*{kind},\s*"\w+",\s*{re.escape(value)}\s*\)', params), f"{name} is declared in another way")
    for what, item, old, new in EDITS:
        path, text = items[item]
        need(text.count(old) == 1 == files[path].count(old) and old != new, f"cannot make the edit {what!r}")
    # When the value model gives nothing: it is not asked, or there are no parameters.
    compute = S.body(files[I.VALUE_MODEL], "pub fn compute(", "\n}\n") + S.body(files[I.VALUE_MODEL], "fn compute_or_fallback(", "\n}\n")
    need(compute.count("return None;") == 1 and len(re.findall(r"Fallback::new\(", compute)) == 1 == compute.count("?;") and "params.ok_or_else(|| Fallback::new(" in compute,
         "the value model can fail in another way")
    print("source: the parsed texts are upstream. By default dedup is on, and demotion and the critic are off. With parameters the value model always answers", flush=True)


def check_claims(files):
    claims = json.loads((ROOT / "Inventory/claims/ContentReply.json").read_text())
    public = {"ContentReply." + n for n in re.findall(r"^theorem (\w+)", (ROOT / "ContentReply.lean").read_text(), re.M)}
    named = [t for c in claims for t in c["theorems"]]
    need(set(named) == public and len(named) == len(public), f"the claims and the public theorems differ: {sorted(set(named) ^ public)}")
    need(not any("discharges" in c for c in claims) and {c["level"] for c in claims} <= {"differential", "model"}, "a claim says more than this check shows")
    need(all(c["sources"] and c["check"] == "checks/ContentReply.py" for c in claims), "a claim names no upstream source or another check")
    for path in {p for c in claims for p in c["sources"]}:
        need(path in files, f"the claims name {path}, which is not pinned here")
        for n in {n for c in claims for n in c["sources"].get(path, [])}:
            need(re.search(rf"\bfn {n}\b", files[path]), f"{path} has no {n}")
    print(f"claims: {len(claims)} claims name all {len(public)} public theorems, none of them at source", flush=True)


def lean_modules():
    texts, todo = {}, ["ContentReply"]
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name not in texts and path.is_file():
            texts[name] = path.read_text()
            todo += re.findall(r"^(?:public )?import (\S+)", texts[name], re.M)
    for name in OWN:
        need(name in texts, f"{name} is not imported")
        code = re.sub(r'/-.*?-/|--[^\n]*|r##".*?"##', "", texts[name], flags=re.S)
        need(not re.search(I.FORBIDDEN, code), f"{name} uses a construct this check forbids")
    need(not any(n.startswith("RoundTripProof") or n == "RankRoundTrip" for n in texts), "the proof uses RankRoundTrip.lean")
    return texts


# ---------------------------------------------------------------- Rust

CASE = """
use vm_ranker::scoring::{DebiasModels, RankContext};
impl Show for pb::RankedCandidate { fn show(&self) -> String { [self.tweet_id.show(), self.score.show(), self.weighted_score.show(), self.top_heads.show()].join(" ") } }
fn finish<X>(f: impl std::future::Future<Output = X>) -> X {
  match std::pin::pin!(f).poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) { std::task::Poll::Ready(x) => x, _ => panic!("waits") } }
fn case(t: &mut T) -> String {
  let table = params(t);
  let mut req = request(t);
  // What the home mixer does not set, or always sets.
  req.viewer_following_count = 0; req.compute_value_model = true;
  for c in req.candidates.iter_mut() {
    c.retweeted_tweet_id = t.n();
    let mut more = t.s().to_string();
    for _ in 0..3 { let k: usize = t.n(); more += &format!(" {k}"); for _ in 0..k { more += " "; more += t.s(); } }
    if c.experiment_payload.len() > 5 { let flags = String::from_utf8(c.experiment_payload[..5].to_vec()).unwrap(); c.experiment_payload = format!("{flags} {more} -").into_bytes(); } }
  xai_feature_switches::ANON.with(|a| *a.borrow_mut() = table.0.clone());
  if let Some(v) = req.viewer.as_mut() { v.fs_overrides = table.0.clone(); }
  let bonus: HashMap<u64, f64> = t.v(|t| (t.n(), t.f())).into_iter().collect();
  xai_feature_switches::BONUS.with(|x| *x.borrow_mut() = bonus);
  let config = t.b().then(|| Arc::new(ranking_config::RankingConfig::from_yaml("").unwrap()));
  let debias = DebiasModels::default();
  // Only for the counts of this check. Lean does not get it.
  let p = scoring::probe_params(&req, config.as_deref());
  let vm = m::compute(&req, p.as_ref(), config.as_deref().map(|c| c.author_rules()), true, &debias);
  let before = scoring::probe_served(&req, vm.as_ref());
  let rows = finish(scoring::rank(req.clone(), RankContext { dpp: None, debias, config })).ok().unwrap();
  format!("{}\\t{}", rows.show(), before.show())
}
"""


# ---------------------------------------------------------------- Lean

# After the readers and the stand-ins of checks/ScoringInputs.py.
RUNNER = r'''
abbrev V := Val Float
def fm : FloatModel Float := f64 Float.pow
def digest : R String := return (← tok).replace "~" ""
/-- The published parameters with some values replaced. -/
def table : R (List (String × V)) := do
  let over ← vec (do
    let name ← tok; let _ ← tok
    match ← tok with
    | "f" => return (name, Val.flt (← num))
    | "b" => return (name, .bool (← flag))
    | "n" => return (name, u64 (← nat))
    | "w" => return (name, u32V (← nat))
    | _ => return (name, .str (← tok)))
  return (publishedTable fm).map fun (n, v) => (n, (over.lookup n).getD v)

/-- The row of the message for one post. -/
def line (c : RankCand Float) : R (ContentReplyProof.Line Float) := do
  let original ← nat; let quoted ← nat; let sources ← vec nat; let media ← vec nat; let md5s ← vec digest
  let p := c.payload.getD {}
  return {
    post := { tweet_id := c.tweet_id, author_id := c.author_id, in_network := some c.in_network, in_reply_to := if c.is_reply then some 1 else none,
              retweeted := if c.is_retweet then some original else none, mutual_follow := some c.is_mutual_follow_author, min_video_duration_ms := c.min_video_duration_ms,
              weighted_score := c.weighted_score, phoenix_scores := c.phoenix_scores.getD {} }
    score := c.score, lift := c.cold_start_lift_to_rank, extra := [], weighted := c.weighted_score, ids := [], favs := none, reposts := none
    sheet := { quoted, sources, mediaIds := media, md5s, labels := { marks := ⟨p.reply_ineligible, p.share_ineligible, p.click_ineligible⟩ } } }

/-- The parsed `rank` after an edit of one item. -/
def rankE (J : Items) (O : ReplyPathProof.Outside Float) : Fn Float :=
  let G := ContentReplyProof.ctxWith fm O (ContentProof.callWith fm (((J "dedupApply").map ContentProof.whole).getD ContentProof.text))
  let rowsE := ReplyPathProof.callFn { fm, dflt := some (.list []) } "Self" (tree J "rankedCandidates" ReplyPathProof.Src.rankedCandidates)
  ReplyPathProof.callFn { G with fns := G.fns.map fun f => if f.1 == "ranked_candidates" then (f.1, rowsE) else f } "Self" (tree J "rank" ReplyPathProof.Src.rank)
-- Without an edit it is the function of the theorems.
example (O) : rankE none' O = ContentReplyProof.rankWith fm O (ContentProof.applyFn fm) := rfl

/-- The answer of the value model, read back. -/
def vmOf : V → Option (Option (VmOut Float))
  | .none => some none
  | .some (.struct _ [("weighted", .list w), ("scores", .list s), ("debiased", .bool d), ("top_heads", h)]) => do
    let all ← match h with
      | .none => some none
      | .some (.list hs) => (hs.mapM heads).map some
      | _ => none
    return some { weighted := ← flts w, scores := ← flts s, debiased := d, top_heads := all }
  | _ => none
where
  flts (l : List V) : Option (List Float) := l.mapM fun | .flt x => some x | _ => none
  heads : V → Option (List (String × Float × Float))
    | .list l => l.mapM (fun | .tup [.str n, .flt c, .flt p] => some (n, c, p) | _ => none)
    | _ => none

def answered (a : Ans (V × List (Option V))) : String := match a with
  | .ok (.ctor "Ok" [v], _) => show' v
  | .ok _ => "another value"
  | .panic => "panic"
  | .stuck w => "stuck: " ++ w

def whole (J : Items) (edited away : Bool) : R String := do
  let t ← table; let q ← request
  let mut rows := []
  for c in q.candidates do rows := (← line c.2) :: rows
  let bonus ← vec (do return (← nat, ← num))
  let config ← flag
  let r : ContentReplyProof.Wire Float := {
    viewerId := q.viewer_id, time := 0, rows := rows.reverse
    viewer := q.viewer.map fun now => { user := q.viewer_id, country := "", language := "", app := 0, version := none, roles := [], datacenter := "", phone := false,
                                        resurrection := none, product := "", now, overrides := [] }
    topicRequest := q.topic, topHeads := q.include_top_heads, allHeads := q.include_all_heads, history := [], servedType := .none, payload := none }
  let H := host (fun _ => .panic) (fun a => (bonus.lookup a).getD 0) none
  let w := match H.weights [paramsV t, u64 r.viewerId] with | .ok (w, _) => w | _ => .none
  let H := { H with heads := headsOf (weightsOf w) }
  let O : ReplyPathProof.Outside Float := {
    compute := computeFn fm H, resolve := fun _ => t, anonymous := t, demote := fun _ => .stuck "demotion", dedup := fun _ => .stuck "the parameter", critic := fun _ => .stuck "critic",
    diversify := fun _ _ _ => .stuck "DPP", history := fun _ => [], codes := fun _ => [], dropped := false }
  let v : ReplyPathProof.Server Float := ⟨none, false, config⟩
  let D : V := .ctor "DebiasModels" []
  let args := [r.seen, v.enc D]
  if edited && !away then return answered (rankE J O args)
  let text := if edited then answered (rankE J O args) else answered (ContentReplyProof.rankWith fm O (ContentProof.applyFn fm) args)
  -- The formula of the theorems, from the same input. Without a config, or with the switch off, content dedup does nothing.
  let made : Option (Option (VmOut Float)) := if away then some none else match O.compute [r.seen, if config then .some (paramsV t) else .none, if config then .some (.ctor "AuthorRules" []) else .none, .bool true, D] with
    | .ok (m, _) => vmOf m
    | _ => none
  let some vm := made | return "the value model gives another value"
  let switch := fun (n : String) => match Bridge.assoc n t with | some (Val.bool b) => b | _ => false
  let on := config && switch "ContentDedupEnabled"; let md5 := switch "ContentDedupUseMd5"
  let reply := if on then ContentReplyProof.answer fm md5 vm r else ContentReplyProof.undeduped fm vm r
  let formula := show' (.list (reply.map OutcomeProof.Row.enc))
  if text != formula then return s!"text {text}, formula {formula}"
  if on && !edited then
    let old := answered (ReplyPathProof.rankFn fm (ContentReplyProof.withRule O md5 r) args)
    if text != old then return s!"text {text}, with the parameter {old}"
  return text

def runLine (J : Items) (edited away : Bool) (line : String) : String :=
  let (out, rest) := (whole J edited away).run ((line.splitOn " ").filter (· != ""))
  if rest.isEmpty then out else "leftover input"

/-- Files of cases: `cases`, or `cases=item=text`, or `cases=item=text=away` for the edit that takes the value model away. -/
def main (args : List String) : IO Unit := do
  let stdout ← IO.getStdout
  for a in args do
    let (file, J, edited, away) ← match a.splitOn "=" with
      | [file] => pure (file, (none' : Items), false, false)
      | file :: name :: path :: more => do
        let some t := ReplyPathProof.parseItem (← IO.FS.readFile path) | throw (.userError s!"{path}: the edited text is outside the fragment")
        if name == "dedupApply" then unless Bridge.accepts t do throw (.userError s!"{path}: the edited text is not accepted")
        pure (file, (fun n => if n == name then some t else none), true, !more.isEmpty)
      | _ => throw (.userError "usage")
    for l in (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "") do stdout.putStrLn (runLine J edited away l)
    stdout.putStrLn "end"
'''


def runner(files):
    text = I.runner(files)
    return P.patched(text[:text.index("/-! The conditions of `published_value`")], ("import ScoringInputs\n", "import ContentReply\n")) + RUNNER


# ---------------------------------------------------------------- cases

class Post:
    """A post with finite numbers. A cached weighted score of a post from the network, alone with its author, is also its final score at the published values."""
    def __init__(self, i, weighted=None, sent=None, quoted=0, media=(), md5s=(), sources=(), of=0, network=True, author=None, reply=0, mutual=0, lift=None, video=None, scores=None, marks=None):
        self.__dict__.update(locals())


def message(gen, posts, over={}, config=True, topic=False, heads=False, every=False, viewer=("7", "1790000000000"), bonus=()):
    one = lambda x, f=str: ["-"] if x is None else ["+", f(x)]
    out = [*gen.params(over), viewer[0], *one(viewer[1]), "0", str(int(topic)), str(int(heads)), str(int(every)), str(len(posts))]
    for p in posts:
        full = p.marks or p.quoted or p.media or p.md5s or p.sources
        out += [str(p.i), str(p.i + 1000 if p.author is None else p.author), *one(p.sent, S.bits), str(int(p.network)), str(p.reply), str(int(p.of != 0)), str(p.mutual), *one(p.lift), *one(p.video),
                "+", *(p.scores or ["-"] * len(gen.ps)), *one(p.weighted, S.bits), *(["=", *map(str, p.marks or (0, 0, 0))] if full else ["-"])]
    many = lambda xs: [str(len(xs)), *(str(x) or "~" for x in xs)]
    for p in posts:
        out += [str(p.of), str(p.quoted), *many(p.sources), *many(p.media), *many(p.md5s)]
    return " ".join(out + [str(len(bonus)), *(x for a, b in bonus for x in (str(a), S.bits(b))), str(int(config))])


def quotes(x, y, **kw):
    return [Post(21, x, quoted=99, **kw), Post(22, y, quoted=99, **kw)]


OFF, NO_MD5 = {"ContentDedupEnabled": False}, {"ContentDedupUseMd5": False}
DIGESTS = lambda: [Post(31, 5, media=[701], md5s=["d1"]), Post(32, 3, media=[702], md5s=["d2", "d1"])]
APART = [Post(21, 5, quoted=99), Post(22, 3, quoted=98), Post(31, 4, media=[701], md5s=["d1"]), Post(32, 2, media=[99], md5s=["d2"])]
CHAIN = [Post(31, 9, media=[701]), Post(32, 5, media=[701, 702]), Post(33, 3, media=[702])]
SENT = lambda x, y: [Post(21, None, x, quoted=99), Post(22, None, y, quoted=99)]
# Posts, the scores in the reply, the weighted scores in the reply, and more of the message. The posts of a message have different ids and authors, and none is a repost.
CONTROLS = {
    "two quotes": (quotes(5, 3), [5, 0], [5, 3], {}),
    "two quotes, turned": (quotes(3, 5), [0, 5], [3, 5], {}),
    "two quotes, no viewer": (quotes(5, 3), [5, 0], [5, 3], {"viewer": ("7", None)}),
    "one media id": ([Post(31, 5, media=[701]), Post(32, 3, media=[702, 701])], [5, 0], [5, 3], {}),
    "one digest": (DIGESTS(), [5, 0], [5, 3], {}),
    "one digest, no digests": (DIGESTS(), [5, 3], [5, 3], {"over": NO_MD5}),
    "no shared key": (APART, [5, 3, 4, 2], [5, 3, 4, 2], {}),
    "tie": (quotes(5, 5), [5, 0], [5, 5], {}),
    "the order changes": ([*quotes(5, 3), Post(11, 1)], [5, 0, 1], [5, 3, 1], {}),
    "below zero": (quotes(-1, -2), [-1, 0], [-1, -2], {}),
    "a zero is above -1": (quotes(0, -1), [0, 0], [0, -1], {}),
    "a repeat blocks none": (CHAIN, [9, 0, 3], [9, 5, 3], {}),
    "the higher weighted score loses": ([Post(21, 3.5, quoted=99, network=False), Post(22, 3.3, quoted=99)], [0, 3.3], [3.5, 3.3], {}),
    "switched off": (quotes(5, 3), [5, 3], [5, 3], {"over": OFF}),
    "critic without a pool": (quotes(5, 3), [5, 0], [5, 3], {"over": {"CriticWeight": 0.5, "CriticPoolTopK": 0}}),
    "critic without a weight": (quotes(5, 3), [5, 0], [5, 3], {"over": {"CriticWeight": math.inf}}),
    "one post": ([Post(21, 5, quoted=99)], [5], [5], {}),
    "no posts": ([], [], [], {}),
    # Without a config there is no value model and no content dedup, so the sent scores are copied and a missing one is 0.
    "no config": ([Post(21, 5, 4, quoted=99), Post(22, 3, None, quoted=99), Post(23, 3, -1, quoted=99)], [4, 0, -1], [None] * 3, {"config": False}),
}
# These are for the edit that takes the value model away, so the sent scores go into content dedup.
SENT_CONTROLS = {
    "a zero takes part": (SENT(0, -1), [0, 0], [None, None], {}),
    "a missing score does not": (SENT(None, -1), [0, -1], [None, None], {}),
    "a missing score is not taken": (SENT(3, None), [3, 0], [None, None], {}),
    "a zero is taken": (SENT(3, 0), [3, 0], [None, None], {}),
    "both missing": (SENT(None, None), [0, 0], [None, None], {}),
}


class Gen(I.Gen):
    """Messages with finite numbers and few different keys, so that there are many repeats."""
    def __init__(self, files):
        super().__init__(files)
        self.r = random.Random(SEED)
        self.kinds = dict(re.findall(r"param!\(\s*(\w+),\s*(\w+),", files["vm-ranker/params.rs"]))

    def params(self, over):
        out = [str(len(over))]
        for name, x in over.items():
            kind = {"bool": "b", "f64": "f", "u32": "w", "u64": "n"}[self.kinds[name]]
            out += [name, self.keys[name], kind, S.bits(x) if kind == "f" else str(int(x))]
        return out

    def scores(self, p, wild=False):
        r, out = self.r, []
        for n in self.ps:
            out += self.opt(S.bits(r.uniform(0, 300) if n == "dwell_time" or n.endswith("_secs") else r.choice([r.random(), 10 ** r.uniform(-6, 0)])), p)
        return out

    def over(self, on):
        """Finite values. Demotion is off and the critic is idle. Only the critic's own weight can be a number that is not finite, which is one way to be idle."""
        r, out = self.r, {}
        pick = lambda p, **kv: out.update({k: r.choice(v) for k, v in kv.items() if r.random() < p})
        pick(0.3, OonWeightFactor=[0.0, 0.5, 1.3], TopicOonWeightFactor=[0.25, 1.0], ExcludeIneligibleEngagementHeads=[True, False], FutureTime5mWeight=[0.0, 0.01],
             UserVideoContinuationWeight=[0.0, 0.002], EnableAuthorDiversity=[True, False], OonEngagementWeightFactor=[0.6, 1.2], InNetworkDwellTimeWeightFactor=[0.6, 1.2])
        pick(0.3, ContentDedupUseMd5=[True, False], CriticPoolTopK=[0, 2, 10])
        if r.random() < 0.3:
            out["CriticWeight"] = r.choice([0.0, -0.0, math.nan, math.inf]) if out.get("CriticPoolTopK", 200) else 0.5
        return out if on else {**out, "ContentDedupEnabled": False}

    def case(self, size, plain=False):
        """With `plain` there is a config, and content dedup is on."""
        r, wide = self.r, max(4, self.r.choice([2, 5]) * size)
        key = lambda: r.choice([0, *[r.randrange(1, wide)] * 6])
        some = lambda n: [key() for _ in range(r.choice([0, 0, *range(1, n + 1)]))]
        cached = r.choice([0.0, 0.5, 1.0, 1.0])
        number = lambda: r.choice([-1.5, 0.0, 0.25, 1.0, 2.0, 2.0, 3.5]) if r.random() < 0.6 else r.uniform(-2, 6)
        lifted = r.randrange(size) if size and r.random() < 0.25 else -1
        posts = []
        for k, i in enumerate(r.sample(range(1, wide + size), size)):
            full = r.random() < 0.75
            posts.append(Post(i, number() if r.random() < cached else None, number() if r.random() < 0.8 else None, *((key() if r.random() < 0.4 else 0, some(3), [k and f"d{k}" or "" for k in some(3)], some(1)) if full else ()),
                              of=r.randrange(1, wide) if r.random() < 0.15 else 0, network=r.random() < 0.6, author=r.randrange(50, 50 + max(2, size)), reply=int(r.random() < 0.2), mutual=int(r.random() < 0.3),
                              lift=r.randrange(size) if k == lifted else None, video=r.choice([None, 9000, 10001, 45000]), scores=self.scores(r.choice([0.3, 0.8])),
                              marks=tuple(int(r.random() < 0.4) for _ in range(3)) if full and r.random() < 0.5 else None))
        bonus = [(a, r.choice([0.0, 0.05, -0.4])) for a in range(50, 54) if r.random() < 0.3]
        return message(self, posts, self.over(plain or r.random() < 0.85), plain or r.random() < 0.9, r.random() < 0.15, r.random() < 0.4, r.random() < 0.5,
                       (str(self.viewer()), str(1_790_000_000_000 + r.randrange(10 ** 9)) if r.random() < 0.8 else None), bonus)


# ---------------------------------------------------------------- everything together

def rows_of(line):
    """Id, score, weighted score and heads of each row."""
    t = iter(line.split())
    out = []
    for _ in range(int(next(t))):
        i, s = int(next(t)), next(t)
        w = next(t) if next(t) == "+" else None
        out.append((i, s, w, [(next(t), next(t), next(t)) for _ in range(int(next(t)))]))
    need(next(t, None) is None, "a row has another form")
    return out


def by_hand(controls, results, what):
    # -0.0 and 0.0 are different bits. Nothing here makes a -0.0.
    for (name, (posts, scores, weighted, _)), got in zip(controls.items(), results):
        hand = [(p.i, S.bits(float(s)), None if w is None else S.bits(float(w)), []) for p, s, w in zip(posts, scores, weighted, strict=True)]
        need(rows_of(got) == hand, f"{name}: {what} gives {rows_of(got)}, and by hand it is {hand}")


def all_cases(gen):
    controls = [message(gen, c[0], **c[3]) for c in CONTROLS.values()]
    sent = [message(gen, c[0], **c[3]) for c in SENT_CONTROLS.values()]
    return controls, sent, controls + sent + [gen.case(n) for n in (1, 2, 3, 4, 6, 9, 14) for _ in range(24)] + [gen.case(30, True) for _ in range(4)]


def compare(tmp, lean, env, files, items):
    P.CASE = CASE
    libs = P.base_program(tmp, files)
    changes = [None, *((items[item][0], old, new) for _, item, old, new in EDITS)]
    with ThreadPoolExecutor(WORKERS) as pool:
        programs = list(pool.map(lambda k: P.program(tmp, libs, files, items, f"rust{k}", changes[k]), range(len(changes))))
    print(f"rust: the upstream ranker compiled, and {len(EDITS)} edited copies", flush=True)
    controls, sent, cases = all_cases(Gen(files))
    (tmp / "cases.txt").write_text("\n".join(cases) + "\n")

    def rust(k):
        out = [l.split("\t") for l in S.run([programs[k], tmp / "cases.txt"], tmp).splitlines()]
        need(len(out) == len(cases), "a run of rustc is missing")
        need(all(len(x) == 2 for x in out), f"rust{k}: the program did not finish a case: {[c for c, x in zip(cases, out) if len(x) != 2][:1]}")
        return [(" ".join(x[0].split()), x[1].split()) for x in out]
    with ThreadPoolExecutor(WORKERS) as pool:
        results = list(pool.map(rust, range(len(programs))))
    want = [[x[0] for x in r] for r in results]
    away = 1 + [e[0] for e in EDITS].index(AWAY)
    first = len(controls)
    by_hand(CONTROLS, want[0], "rustc")
    by_hand(SENT_CONTROLS, want[away][first:first + len(sent)], "rustc without the value model")
    print(f"controls: rustc gives the results that are written by hand on {len(CONTROLS)} small messages, and on {len(SENT_CONTROLS)} more without the value model", flush=True)
    finite = lambda b: b is None or (b != "nan" and math.isfinite(S.flt(b)))
    need(all(finite(s) and finite(w) for r in want for x in r for _, s, w, _ in rows_of(x)), "a score in a reply is not finite")

    # Which cases go to Lean. An edit gets cases that it changes, and others. The edit that takes the value model away also gets its own controls.
    changed, picks = [], [list(range(len(cases)))]
    for k in range(1, len(programs)):
        name, item, old, new = EDITS[k - 1]
        moved = [i for i in range(len(cases)) if want[k][i] != want[0][i]]
        changed.append(len(moved))
        need(bool(moved) != name.startswith("neutral"), f"the edit {name!r} changes {len(moved)} results")
        same = [i for i in range(len(cases)) if want[k][i] == want[0][i]]
        r = random.Random(SEED + k)
        pick = r.sample(moved, min(40, len(moved))) + r.sample(same, min(20, len(same)))
        picks.append(sorted({*pick, *range(first, first + len(sent))}) if k == away else pick)
        (lean / f"edit{k}.rs").write_text(P.patched(items[item][1], (old, new)))
    for k, pick in enumerate(picks):
        (lean / f"in{k}.txt").write_text("\n".join(cases[i] for i in pick) + "\n")
    (lean / "Reply.lean").write_text(runner(files))
    spec = lambda k: f"in{k}.txt" + (f"={EDITS[k - 1][1]}=edit{k}.rs" + ("=away" if k == away else "") if k else "")

    def ours(numbers):
        out = S.run(["lean", "--run", "Reply.lean", *map(spec, numbers)], lean, env).split("end\n")
        need(len(out) == len(numbers) + 1, "a run of Lean is missing")
        for k, block in zip(numbers, out):
            I.compare([want[k][i] for i in picks[k]], [" ".join(l.split()) for l in block.splitlines()], [cases[i] for i in picks[k]], f"edit {EDITS[k - 1][0]!r}" if k else "original")
    n = len(programs)
    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(ours, [[0], [*range(1, n, 2)], [*range(2, n, 2)]]))

    # What the messages reach, counted on rustc: the score before content dedup and the row after it.
    taken = lost = order = above = 0
    for (line, before) in results[0]:
        rows, b = rows_of(line), iter(before[1:])
        b = [next(b) if x == "+" else None for x in b]
        x = [0.0 if s is None else S.flt(s) for s in b]
        y = [S.flt(r[1]) for r in rows]
        need(len(x) == len(y), "a row is missing")
        gone = [i for i in range(len(x)) if x[i] != y[i]]
        need(all(y[i] == 0 for i in gone), "a score changed to something else than 0")
        taken, lost = taken + bool(gone), lost + len(gone)
        order += any(x[i] > x[j] and y[i] < y[j] for i in gone for j in range(len(x)) if j not in gone)
        above += any(x[i] < 0 for i in gone)
    heads = sum(any(r[3] for r in rows_of(l)) for l, _ in results[0])
    copies = sum(any(r[2] is None for r in rows_of(l)) for l, _ in results[0])
    seen = {"a score taken": taken, "another order after it": order, "a score below zero taken": above, "heads": heads, "no config": copies}
    need(all(seen.values()), f"never reached: {seen}")
    print(f"rustc: the parsed rank with the parsed dedup, the formula and the rank with a parameter give the rows of rustc on {len(cases)} messages. {lost} scores other than 0 are taken. Messages with {seen}", flush=True)
    print(f"edits: Lean follows all {len(EDITS)} on {sum(map(len, picks[1:]))} runs. They change {changed} of {len(cases)} results. The last three are neutral", flush=True)


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("upstream", type=Path)
    args.add_argument("--built", type=Path)
    args = args.parse_args()
    start = time.time()
    files, items = P.load(args.upstream), P.embedded()
    check_text(files, items)
    check_claims(files)
    texts = lean_modules()
    with TemporaryDirectory() as name:
        tmp = Path(name).resolve()
        lean = tmp / "lean"
        lean.mkdir()
        env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": str(lean)}
        Q.OWN, Q.WORKERS = OWN, 1   # One Lean module after the other.
        Q.AUDIT = I.AUDIT.replace("import ScoringInputs", "import ContentReply").replace("`ScoringInputs)", "`ContentReply)").replace("`ScoringInputProof)", "`ContentReplyProof)")
        Q.build(lean, env, texts, args.built and args.built.resolve())
        with ThreadPoolExecutor(2) as pool:
            jobs = [pool.submit(compare, tmp, lean, {**env, "LEAN_NUM_THREADS": "1"}, files, items), pool.submit(Q.replay, lean, env)]
            for j in jobs:
                j.result()
    print(f"done in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
