#!/usr/bin/env python3
"""Check RankContentDedup.lean, and compare the parsed `content_dedup::apply` and the rule with rustc.

    python3 -B checks/RankContentDedup.py UPSTREAM_ROOT [--built DIR]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. The Rust stand-ins come from checks/RankReplyPath.py. `--built DIR` takes compiled modules
from DIR if each has the same source text there and is newer than it and its imports.

1. The upstream files are the pinned ones. The text that Lean parses is the whole of `apply`, and the file holds nothing else but imports. `rank` calls it at two places.
2. RankContentDedup.lean and everything it imports compile without warnings. Its theorems use only Lean's standard axioms, and the kernel accepts the owned modules again in
   a replay. No forbidden construct appears in them. The claims name the public theorems, discharge nothing, and none of them is at `source`.
3. rustc compiles the upstream file as it is and runs `apply` on made-up requests. Lean gets the same input and nothing that rustc computed. It runs the parsed text, the rule of
   the theorems, and the rule of Scoring.lean with its merge sort. These three must agree with each other and with rustc: every score by its bits, and each panic. The
   counters that rustc sends to the metrics must be those of the loop in `passes`. No theorem is about their values.
4. Small requests with results that are written here by hand. They are those of the examples in Lean, and some more.
5. Edits of the Rust text go through both sides. Each edit but one must change some result, and Lean must follow it. The last one must change nothing.

Agreement on samples is evidence about the evaluator on this platform, not a proof. The protobuf messages, payload decoding, parameters and metrics are stand-ins. NaN is
compared as NaN, because Lean has one NaN. That rustc keeps the bits of each score that stays is checked in the Rust driver. Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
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
OWN = ["RankContentDedup"] + ["ContentProof." + p.stem for p in sorted((ROOT / "ContentProof").glob("*.lean"))]
SEED = 20261225
WORKERS = 2
ON, MD5 = "rust_home_mixer_vm_ranker_content_dedup_enabled", "rust_home_mixer_vm_ranker_content_dedup_use_md5"

# What it is, old Rust, new Rust.
EDITS = [
    ("the lowest score first", "sb.total_cmp(sa)", "sa.total_cmp(sb)"),
    ("the larger index first on a tie", "ia.cmp(ib)", "ib.cmp(ia)"),
    ("only scores that are not finite", "s.is_finite()", "!s.is_finite()"),
    ("a repost has its own id", "candidate.retweeted_tweet_id != 0", "candidate.retweeted_tweet_id == 0"),
    ("the quoted id counts as media", "seen_posts.insert(quoted_post_id)", "seen_media.insert(quoted_post_id)"),
    ("media ids count as post ids", "seen_media.insert(id)", "seen_posts.insert(id)"),
    ("the second switch is turned around", "&& use_md5", "&& !use_md5"),
    ("a repeat adds its keys", "            continue;\n", ""),
    ("the place in the order is cleared", "scores[idx] = None", "scores[rank] = None"),
    ("the first switch is turned around", "if !params.get(ContentDedupEnabled)", "if params.get(ContentDedupEnabled)"),
    ("neutral: zero is looked up, but is never there", "id != 0 && seen_media.contains(&id)", "seen_media.contains(&id)"),
]


# ---------------------------------------------------------------- source and claims

def check_text(files, items):
    path, text = items["dedupApply"]
    need(path == P.DEDUP and files[path].count(text) == 1, "the embedded text is not in the file")
    rest = files[path].replace(text, "")
    need(re.fullmatch(r"\s*(use [\w:]+(::\{[\w\s,]+\})?;\s*)+", rest), "the file has more than imports and `apply`")
    need(files[P.MOD].count("content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);") == 2 == files[P.MOD].count("content_dedup::"), "`rank` calls content dedup in another way")
    params = files["vm-ranker/params.rs"]
    for name, key in (("ContentDedupEnabled", ON), ("ContentDedupUseMd5", MD5)):
        need(re.search(rf'param!\(\s*{name},\s*bool,\s*"{key}",\s*true\s*\)', params), f"{name} is declared in another way")
    for what, old, _ in EDITS:
        need(text.count(old) == 1, f"cannot make the edit {what!r}")
    print("source: Lean parses the whole of content_dedup.rs but its imports. Both switches are declared as true", flush=True)


def check_claims(files):
    claims = json.loads((ROOT / "Inventory/claims/RankContentDedup.json").read_text())
    public = {"RankContentDedup." + n for n in re.findall(r"^theorem (\w+)", (ROOT / "RankContentDedup.lean").read_text(), re.M)}
    need({t for c in claims for t in c["theorems"]} == public, "the claims and the public theorems differ")
    need(not any("discharges" in c for c in claims) and {c["level"] for c in claims} <= {"differential", "model"}, "a claim says more than this check shows")
    need(all(c["sources"] for c in claims), "a claim names no upstream source")
    for path in {p for c in claims for p in c["sources"]}:
        need(path in files, f"the claims name {path}, which is not pinned here")
        for n in {n for c in claims for n in c["sources"].get(path, [])}:
            need(re.search(rf"\bfn {n}\b", files[path]), f"{path} has no {n}")
    print(f"claims: {len(claims)} claims name all {len(public)} public theorems, none of them at source", flush=True)


def lean_modules():
    texts, todo = {}, ["RankContentDedup"]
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
    return texts


# ---------------------------------------------------------------- Rust

# Metrics that write down what they are told. `M` is a type and a constant, because checks/RankReplyPath.py declares each metric as `M`.
METRICS = """
use std::cell::RefCell;
thread_local! { pub static LOG: RefCell<Vec<String>> = Default::default(); }
#[derive(Clone)] pub struct M { label: Option<String> }
pub const M: M = M { label: None };
impl M {
  fn log(&self, n: String) { LOG.with(|l| l.borrow_mut().push(format!("{}={n}", self.label.as_deref().unwrap_or("with")))) }
  pub fn with_label_values(&self, l: &[&str]) -> M { M { label: Some(l.join("+")) } }
  pub fn inc(&self) { self.log("1".into()) } pub fn dec(&self) { self.log("-1".into()) }
  pub fn inc_by<T: ToString>(&self, n: T) { self.log(n.to_string()) } pub fn observe(&self, x: f64) { self.log(x.to_string()) } }
pub struct Timer(M);
impl Timer { pub fn new(m: M) -> Self { Self(m) } }
impl Drop for Timer { fn drop(&mut self) { self.0.observe(0.0) } }
"""
PROBE = """
/// `apply` as `rank` calls it.
pub fn probe_dedup(req: &RankRequest, params: Option<&Params>, scores: &mut [Option<f64>]) { content_dedup::apply(req, params, scores) }
"""
CASE = """
use vm_ranker::metrics::LOG;
fn post(t: &mut T) -> pb::RankCandidate {
  let tweet_id = t.n(); let retweeted_tweet_id = t.n();
  let experiment_payload = match t.s() { "-" => vec![], "bad" => b"bad".to_vec(), _ => {
    let mut all = format!("0 0 0 {}", t.s());
    for _ in 0..3 { let k: usize = t.n(); all += &format!(" {k}"); for _ in 0..k { all += " "; all += t.s(); } }
    (all + " -").into_bytes() } };
  pb::RankCandidate { tweet_id, retweeted_tweet_id, experiment_payload, ..Default::default() } }
fn case(t: &mut T) -> String {
  let p = t.o(params); let candidates = t.v(post); let mut scores = t.v(|t| t.o(T::f));
  let before = scores.clone();
  let req = pb::RankRequest { candidates, ..Default::default() };
  LOG.with(|l| l.borrow_mut().clear());
  scoring::probe_dedup(&req, p.as_ref(), &mut scores);
  let same = scores.iter().zip(&before).all(|(a, b)| a.is_none() || a.map(f64::to_bits) == b.map(f64::to_bits));
  if !same { return "a score has other bits".into() }
  format!("{} | {}", scores.show(), LOG.with(|l| l.borrow().join(" ")))
}
"""


# ---------------------------------------------------------------- Lean

RUNNER = r'''import RankContentDedup
open Bridge (Val u64 assoc)
open ForYou.Scoring (RankCand Payload Arith)
open ReplyPathProof (slotsV slotsOf)
abbrev R := StateM (List String)
def tok : R String := modifyGet fun | [] => ("", []) | t :: ts => (t, ts)
def nat : R Nat := return (← tok).toNat!
def opt {β : Type} (g : R β) : R (Option β) := do if (← tok) == "+" then return some (← g) else return none
def vec {β : Type} (g : R β) : R (List β) := do
  let mut out := []
  for _ in [0:← nat] do out := (← g) :: out
  return out.reverse
def num : R Float := return Float.ofBits (← nat).toUInt64
def digest : R String := return (← tok).replace "~" ""

def fm : Bridge.FloatModel Float := Bridge.Machine.f64 Float.pow
/-- The declared parameters, with some values replaced. -/
def declared : List (String × Val Float) := Bridge.featureTable fm Bridge.Src.vmParams
def table : R (List (String × Val Float)) := do
  let over : List (String × Val Float) ← vec (do
    let name ← tok; let _ ← tok; let _ ← tok; let v ← tok
    return (name, Val.bool (v == "1")))
  return declared.map fun (n, v) => (n, (over.lookup n).getD v)

/-- The bytes for the parsed text, and the payload for the rule. -/
def bytes : R (Val Float × Option (Payload Float)) := do
  match ← tok with
  | "-" => return (ContentProof.Examples.bytesV none, none)
  | "bad" => return (.ctor "Bytes" [.bool false, .ctor "Err" [.str "bad"]], none)
  | _ =>
    let quoted ← nat; let sources ← vec nat; let media ← vec nat; let md5s ← vec digest
    let p : Payload Float := { quoted_tweet_id := quoted, source_post_ids := sources, media_ids := media, md5s := md5s }
    return (ContentProof.Examples.bytesV (some p), some p)
def post : R (Val Float × RankCand Float) := do
  let id ← nat; let original ← nat; let b ← bytes
  return (.struct "RankCandidate" [("tweet_id", u64 id), ("retweeted_tweet_id", u64 original), ("experiment_payload", b.1)],
    { tweet_id := id, retweeted_tweet_id := original, payload := b.2 })

def show' (l : List (Option Float)) : String := " ".intercalate (toString l.length :: l.map fun
  | none => "-"
  | some x => if x.isNaN then "+ nan" else s!"+ {x.toBits}")
/-- What the metrics are told, in the order of the text. -/
def counters (s : ContentProof.State Float) : String :=
  let some' := fun (name : String) (n : Nat) => if n > 0 then s!" {name}={n}" else ""
  some' "with" s.withMedia ++ some' "post" s.nPost ++ some' "media" s.nMedia ++ some' "md5" s.nMd5 ++ s!" 50={s.top50} 150={s.top150} " ++
    (if s.nPost + s.nMedia + s.nMd5 > 0 then "applied=1" else "no_drops=1")

def runLine (edit : Option Bridge.Rs) : R String := do
  let t ← opt table; let posts ← vec post; let l ← vec (opt num)
  unless (← get).isEmpty do return "leftover input"
  let cs := posts.map (·.2)
  let q : Val Float := .struct "RankRequest" [("candidates", .list (posts.map (·.1)))]
  let p : Val Float := match t with
    | none => Val.none
    | some t => Val.some (.struct "Params" t)
  let text := match ContentProof.callWith fm (edit.getD ContentProof.text) [q, p, slotsV l] with
    | .ok (.tup [], [none, none, some v]) => show' (slotsOf v)
    | .ok _ => "another shape"
    | .panic => "panic"
    | .stuck w => s!"stuck: {w}"
  if edit.isSome then return text
  -- The rule, from the same input.
  let switch := fun (n : String) => match t.bind (assoc n) with
    | some (Val.bool b) => b
    | _ => false
  let on := switch "ContentDedupEnabled"; let md5 := switch "ContentDedupUseMd5"
  if !on then return if text == show' l then text ++ " |" else s!"with the switch off the text gives {text}"
  let finite := l.map (·.filter Arith.fin)
  unless finite.zipIdx.all (fun (x, i) => x.isNone || decide (i < cs.length)) do
    return if text == "panic" then text else s!"a score has no post, and the text gives {text}"
  let rule := show' (ContentProof.cleared md5 cs l)
  -- `Scoring.dedup` with its merge sort.
  let gone := ForYou.Scoring.dropScan md5 cs {} ((ForYou.Scoring.presentDesc finite).map (·.1))
  let old := show' (l.zipIdx.map fun (x, i) => if gone.contains i then none else x)
  if text != rule || rule != old then return s!"text {text}, rule {rule}, Scoring {old}"
  return text ++ " |" ++ counters (ContentProof.passes md5 cs 0 { scores := l } (ContentProof.ranked l))

/-- Any number of `cases` or `cases=edited text`. -/
def main (args : List String) : IO Unit := do
  let stdout ← IO.getStdout
  for a in args do
    let (file, edit) ← match a.splitOn "=" with
      | [file] => pure (file, none)
      | [file, path] => do
        let some t := ReplyPathProof.parseItem (← IO.FS.readFile path) | throw (.userError s!"{path}: the edited text is outside the fragment")
        unless Bridge.accepts t do throw (.userError s!"{path}: the edited text is not accepted")
        pure (file, some (ContentProof.whole t))
      | _ => throw (.userError "usage")
    for l in (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "") do
      stdout.putStrLn ((runLine edit).run ((l.splitOn " ").filter (· != ""))).1
    stdout.putStrLn "end"
'''


# ---------------------------------------------------------------- cases

NAN, INF = float("nan"), float("inf")
MINUS_NAN = str(0xFFF8000000000000)
DEFAULT, ALL_BUT_MD5, OFF = {}, {MD5: 0}, {ON: 0}


def post(i, of=0, quoted=None, media=(), md5s=(), sources=(), bad=False):
    """A post. Without a quoted post and media it has no payload."""
    if bad:
        return [str(i), str(of), "bad"]
    if quoted is None and not (media or md5s or sources):
        return [str(i), str(of), "-"]
    many = lambda xs: [str(len(xs)), *(str(x) or "~" for x in xs)]
    return [str(i), str(of), "=", str(quoted or 0), *many(sources), *many(media), *many(md5s)]


def line(config, posts, scores):
    names = {ON: "ContentDedupEnabled", MD5: "ContentDedupUseMd5"}
    out = ["-"] if config is None else ["+", str(len(config)), *(t for k, v in config.items() for t in (names[k], k, "b", str(int(v))))]
    out += [str(len(posts)), *(t for p in posts for t in p), str(len(scores))]
    return " ".join(out + [t for s in scores for t in (["-"] if s is None else ["+", s if isinstance(s, str) else S.bits(s)])])


A, B, C = post(31, media=[701]), post(32, media=[701, 702]), post(33, media=[702])
D1, D2 = post(31, media=[701], md5s=["d1"]), post(32, media=[702], md5s=["d2", "d1"])
ONE = [post(i, media=[701]) for i in range(31, 36)]
TOP = 2 ** 64 - 1
# Config, posts, scores, and the rows that lose their score, or "panic". The posts of a request have different ids.
CONTROLS = {
    "repost below": (DEFAULT, [post(11), post(12, 11)], [5, 3], [1]),
    "repost above": (DEFAULT, [post(11), post(12, 11)], [3, 5], [0]),
    "two reposts of an absent post": (DEFAULT, [post(12, 11), post(13, 11)], [5, 3], [1]),
    "quote below": (DEFAULT, [post(11), post(21, quoted=11)], [5, 3], [1]),
    "quote above": (DEFAULT, [post(11), post(21, quoted=11)], [3, 5], [0]),
    "two quotes of an absent post": (DEFAULT, [post(21, quoted=99), post(22, quoted=99)], [5, 3], [1]),
    "repost of a quote": (DEFAULT, [post(12, 11, quoted=99), post(22, quoted=99)], [5, 3], [1]),
    "shared media": (DEFAULT, [A, post(32, media=[702, 701])], [5, 3], [1]),
    "source of media": (DEFAULT, [post(11), post(32, media=[701], sources=[11])], [5, 3], [1]),
    "two media of one source": (DEFAULT, [post(31, media=[701], sources=[98]), post(32, media=[702], sources=[98])], [5, 3], [1]),
    "shared digest": (DEFAULT, [D1, D2], [5, 3], [1]),
    "shared digest, no digests": (ALL_BUT_MD5, [D1, D2], [5, 3], []),
    "all different": (DEFAULT, [post(11), post(12, 13), post(21, quoted=14), post(31, media=[701], md5s=["d1"], sources=[15])], [5, 3, 4, 2], []),
    "media id like a post id": (DEFAULT, [post(701), post(32, media=[701])], [5, 3], []),
    "digest like a media id": (DEFAULT, [A, post(32, media=[702], md5s=["701"])], [5, 3], []),
    "zero is no key": (DEFAULT, [post(31, media=[0], md5s=[""], sources=[0]), post(32, media=[0], md5s=[""], sources=[0])], [5, 3], []),
    "post zero": (DEFAULT, [post(0), post(12, quoted=0)], [5, 3], []),
    "largest ids": (DEFAULT, [post(TOP), post(TOP - 1, quoted=TOP), post(TOP - 2, media=[TOP])], [5, 4, 3], [1]),
    "chain": (DEFAULT, [A, B, C], [9, 5, 3], [1]),
    "chain, turned": (DEFAULT, [A, B, C], [5, 9, 3], [0, 2]),
    "tie": (DEFAULT, [A, post(32, media=[701])], [5, 5], [1]),
    "tie, ids turned": (DEFAULT, [post(32, media=[701]), A], [5, 5], [1]),
    "below zero": (DEFAULT, [A, post(32, media=[701])], [-2, -1], [0]),
    "not finite": (DEFAULT, ONE, [NAN, INF, None, 1.0, 2.0], [3]),
    "minus infinity": (DEFAULT, ONE[:3], [-INF, 1.0, 2.0], [1]),
    "minus NaN": (DEFAULT, ONE[:3], [MINUS_NAN, 1.0, 2.0], [1]),
    "two zeros": (DEFAULT, ONE[:2], [-0.0, 0.0], [0]),
    "smallest number": (DEFAULT, ONE[:2], [0.0, 5e-324], [0]),
    "cannot be decoded": (DEFAULT, [A, post(32, bad=True), post(33, 32)], [5, 4, 3], [2]),
    "one post": (DEFAULT, [A], [5], []),
    "no posts": (DEFAULT, [], [], []),
    "a score too many": (DEFAULT, [post(11)], [5, 3], "panic"),
    "a missing score too many": (DEFAULT, [post(11)], [5, None], []),
    "NaN too many": (DEFAULT, [post(11)], [5, NAN], []),
    "a score too few": (DEFAULT, [post(11), post(12, 11)], [5], []),
    "no config": (None, [post(11), post(12, 11)], [5, 3], []),
    "no config, a score too many": (None, [post(11)], [5, 3], []),
    "switched off": (OFF, [post(11), post(12, 11)], [5, 3], []),
    "switched off, digests on": ({ON: 0, MD5: 1}, [D1, D2], [5, 3], []),
    "both written out": ({ON: 1, MD5: 1}, [D1, D2], [5, 3], [1]),
}


class Gen:
    """Requests with few different keys, so that there are many repeats."""
    def __init__(self):
        self.r = random.Random(SEED)

    def score(self):
        r = self.r
        if r.random() < 0.2:
            return r.choice([None, None, NAN, INF, -INF, 0.0, -0.0, 5e-324, -5e-324, 1.7976931348623157e308])
        return r.choice([-1.5, 0.25, 1.0, 2.0, 2.0, 3.5]) if r.random() < 0.5 else r.uniform(-4, 9)

    def case(self, size, plain=False):
        """With `plain` there is one score for each post, and both switches are on."""
        r, wide = self.r, max(4, self.r.choice([2, 5]) * size)
        key = lambda: r.choice([0, *[r.randrange(1, wide)] * 6])
        some = lambda n: [key() for _ in range(r.choice([0, 0, *range(1, n + 1)]))]
        ids = r.sample(range(1, wide + size), size) if r.random() < 0.85 else [key() for _ in range(size)]
        posts = []
        for i in ids:
            of = key() if r.random() < 0.25 else 0
            if r.random() < 0.3:
                posts.append(post(i, of, bad=r.random() < 0.2))
            else:
                posts.append(post(i, of, key() if r.random() < 0.3 else 0, some(3), [k and f"d{k}" or "" for k in some(3)], some(1)))
        count = size if plain or r.random() < 0.9 else max(0, size + r.choice([-2, -1, 1, 2]))
        config = DEFAULT if plain else r.choice([DEFAULT] * 8 + [ALL_BUT_MD5] * 4 + [{ON: 1, MD5: 1}, {ON: 0, MD5: 0}, OFF, None])
        return line(config, posts, [self.score() for _ in range(count)])


# ---------------------------------------------------------------- everything together

def compare(tmp, lean, env, files, items):
    text = items["dedupApply"][1]
    P.CASE, P.METRICS, P.PROBES = CASE, METRICS, P.PROBES + PROBE
    libs = P.base_program(tmp, files)
    changes = [None, *((P.DEDUP, old, new) for _, old, new in EDITS)]
    with ThreadPoolExecutor(WORKERS) as pool:
        programs = list(pool.map(lambda k: P.program(tmp, libs, files, items, f"rust{k}", changes[k]), range(len(changes))))
    print(f"rust: content_dedup.rs compiled from upstream, and {len(EDITS)} edited copies", flush=True)
    gen = Gen()
    controls = [line(*c[:3]) for c in CONTROLS.values()]
    cases = controls + [gen.case(n) for n in (1, 2, 3, 4, 6, 9, 14, 25) for _ in range(40)]
    small = len(cases)
    cases += [gen.case(n, True) for n in (70, 190)]
    (tmp / "cases.txt").write_text("\n".join(cases) + "\n")
    squeeze = lambda l: " ".join(l.split())

    def rust(k):
        out = [squeeze(l) for l in S.run([programs[k], tmp / "cases.txt"], tmp).splitlines()]
        need(len(out) == len(cases), "a run of rustc is missing")
        return out
    with ThreadPoolExecutor(WORKERS) as pool:
        results = list(pool.map(rust, range(len(programs))))
    want = results[0]
    scores = [[x.split("|")[0].strip() for x in r] for r in results]

    # The results that are written by hand, on rustc.
    number = lambda s: "-" if s is None else "+ nan" if s == MINUS_NAN or s != s else "+ " + S.bits(s)
    for (name, (_, _, given, gone)), got in zip(CONTROLS.items(), scores[0]):
        hand = gone if gone == "panic" else " ".join([str(len(given)), *(number(None if i in gone else s) for i, s in enumerate(given))])
        need(got == hand, f"{name}: rustc gives {got}, and by hand it is {hand}")
    print(f"controls: rustc gives the results that are written by hand on {len(CONTROLS)} small requests", flush=True)

    # Which cases go to Lean. An edit gets cases that it changes, and others. Lean has one NaN, so the edit that sorts NaN does not get the one with a sign.
    changed, picks = [], [list(range(len(cases)))]
    for k in range(1, len(programs)):
        new = [i for i in range(small) if scores[k][i] != scores[0][i]]
        changed.append(len(new))
        need(bool(new) != EDITS[k - 1][0].startswith("neutral"), f"the edit {EDITS[k - 1][0]!r} changes {len(new)} results")
        old = [i for i in range(small) if scores[k][i] == scores[0][i]]
        r = random.Random(SEED + k)
        picks.append([i for i in r.sample(new, min(60, len(new))) + r.sample(old, min(25, len(old))) if MINUS_NAN not in cases[i].split()])
        (lean / f"edit{k}.rs").write_text(text.replace(*EDITS[k - 1][1:]))
    for k, pick in enumerate(picks):
        (lean / f"in{k}.txt").write_text("\n".join(cases[i] for i in pick) + "\n")
    (lean / "Dedup.lean").write_text(RUNNER)

    def ours(numbers):
        out = S.run(["lean", "--run", "Dedup.lean", *(f"in{k}.txt" + (f"=edit{k}.rs" if k else "") for k in numbers)], lean, env).split("end\n")
        need(len(out) == len(numbers) + 1, "a run of Lean is missing")
        for k, block in zip(numbers, out):
            I.compare([(scores[k] if k else want)[i] for i in picks[k]], [squeeze(l) for l in block.splitlines()], [cases[i] for i in picks[k]],
                      f"edit {EDITS[k - 1][0]!r}" if k else "original")
    n = len(programs)
    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(ours, [[0], *(g for g in (range(1, n, 2), range(2, n, 2)))]))

    logs = [dict(w.split("=") for w in x.partition("|")[2].split()) for x in want]
    count = lambda f: sum(bool(f(x, g)) for x, g in zip(want, logs))
    seen = {"a post key": count(lambda x, g: "post" in g), "a media key": count(lambda x, g: "media" in g), "a digest": count(lambda x, g: "md5" in g),
            "no repeat": count(lambda x, g: "no_drops" in g), "a panic": want.count("panic"), "nothing done": count(lambda x, g: x != "panic" and not g),
            "a repeat after row 50": count(lambda x, g: g and sum(int(g.get(n, 0)) for n in ("post", "media", "md5")) > int(g["50"])),
            "a repeat after row 150": count(lambda x, g: g and sum(int(g.get(n, 0)) for n in ("post", "media", "md5")) > int(g["150"]))}
    need(all(seen.values()), f"never reached: {seen}")
    print(f"rustc: the parsed text, the rule and the rule of Scoring.lean give the scores of rustc on {len(cases)} requests, and the loop its counters. Requests with {seen}", flush=True)
    print(f"edits: Lean follows all {len(EDITS)} on {sum(map(len, picks[1:]))} runs. They change {changed} of {small} results. The last one is neutral", flush=True)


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
        Q.AUDIT = I.AUDIT.replace("import ScoringInputs", "import RankContentDedup").replace("`ScoringInputs)", "`RankContentDedup)").replace("`ScoringInputProof)", "`ContentProof)")
        Q.build(lean, env, texts, args.built and args.built.resolve())
        with ThreadPoolExecutor(2) as pool:
            jobs = [pool.submit(compare, tmp, lean, {**env, "LEAN_NUM_THREADS": "1"}, files, items), pool.submit(Q.replay, lean, env)]
            for j in jobs:
                j.result()
    print(f"done in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
