#!/usr/bin/env python3
"""Compare the evaluator of VisibilityWritesProof/Run.lean with compiled Rust, for the seven `apply` functions of VisibilityWrites.lean.

    python3 -B checks/VisibilityWrites.py /path/to/x-algorithm

1. The seven embedded texts, and the control, must equal upstream byte for byte.
2. rustc compiles these functions unchanged, with upstream's own PostCandidate. They run on random posts and random fetched values, with more
   and with fewer answers than posts. Lean runs the same text on the same values with `runApply`. All fields of all posts must be equal,
   and Lean must have a result for every case.
3. None of the seven may change the action, the reason or the drop flag in Rust. The control, VFFollowingCandidateHydrator, must change them.
4. Edited copies are compiled and run as well. Each must change the compiled result, and Lean must give the same new result. Three of them write one
   of the visibility fields. `Fields` must read each, and must add exactly that field to what the published text writes.
5. Texts with an operation that the evaluator does not support must be read by the parser and then have no result, which is `stuck`. A text that the
   parser does not read is `unread`. That says nothing about the evaluator, so it fails. The same template with a supported operation must have a result.

Types that upstream takes from other crates are stand-ins with one number, as in checks/Hydration.py. The values are random and not from a real request.
Fetching, `merge`, the framework and the stage are not run here. The theorems are not checked here. Standard library only, plus `lean` and `rustc`.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Delivery import RUSTC  # noqa: E402
from Hydration import APPLY, CANDIDATE, ENTRY, OPAQUE, PUBLISHED, PUBLISHED_MAIN, camel, compile_lean, cut, define, impls, lean, need, read, run, shipped, struct  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES = 80  # for each program
HELD = {"visibility_action", "visibility_reason", "drop_ancillary_posts"}
CONTROL = "vf_following_candidate_hydrator"
SEVEN = ["mutual_follow_jaccard_hydrator", "topic_feedback_context_hydrator", "ai_trend_feedback_context_hydrator", "video_media_hydrator",
         "video_embedding_hydrator", "immersive_author_engagement_counts_hydrator", "immersive_post_engagement_counts_hydrator"]
MODULES = ["Bridge.Syntax", "TimelineProof.Attr", "TimelineProof.Syntax", "TimelineProof.Semantics", "VisibilityWritesProof.Run",
           "HydrationProof.Syntax", "HydrationProof.Fields"]

# What it is about, the text, the part to replace, its replacement.
EDITS = [
    ("an answer clears the field", "mutualFollowJaccard", "candidate.mutual_follow_jaccard = jaccard;", "candidate.mutual_follow_jaccard = None;"),
    ("nothing is written", "mutualFollowJaccard", "candidate.mutual_follow_jaccard = jaccard;", "let _kept = jaccard;"),
    ("a pair is exchanged", "topicFeedbackContext", "(Some(topic), Some(id))", "(Some(id), Some(topic))"),
    ("another key", "topicFeedbackContext", "context.grok_topics.remove(&i)", "context.grok_topics.remove(&0)"),
    ("an entry is taken twice", "topicFeedbackContext", "candidate.grok_topics = context.grok_topics.remove(&i);",
     "candidate.grok_topics = context.grok_topics.remove(&i); candidate.grok_topics = context.grok_topics.remove(&i);"),
    ("one write less", "aiTrendFeedbackContext", "candidate.ai_trend_id = trend_id;", ""),
    ("another closure", "aiTrendFeedbackContext", "(Some(name), Some(id))", "(Some(name), None)"),
    ("one of three fields", "videoMedia", "candidate.video_media_id = value.media_id;", "candidate.video_media_id = None;"),
    ("a block hides a variable", "videoMedia", "candidate.video_media_id = value.media_id;",
     "{ let value = candidate.video_aspect_ratio; candidate.video_aspect_ratio = value; }"),
    ("None keeps the old value", "videoEmbedding", "candidate.video_embedding = embedding;",
     "if let Some(embedding) = embedding { candidate.video_embedding = Some(embedding); }"),
    ("an answer clears the counts", "immersiveAuthorEngagementCounts", "candidate.immersive_author_engagement_counts = counts;",
     "candidate.immersive_author_engagement_counts = None;"),
    ("an else", "immersivePostEngagementCounts", "candidate.immersive_post_counts = counts;\n            }",
     "candidate.immersive_post_counts = counts;\n            } else {\n                candidate.immersive_post_counts = None;\n            }"),
]
# These write one of the three visibility fields.
HARMFUL = [
    ("the flag", "mutualFollowJaccard", "candidate.mutual_follow_jaccard = jaccard;", "candidate.mutual_follow_jaccard = jaccard; candidate.drop_ancillary_posts = None;"),
    ("the reason", "aiTrendFeedbackContext", "candidate.ai_trend_id = trend_id;", "candidate.ai_trend_id = trend_id; candidate.visibility_reason = None;"),
    ("the action", "videoMedia", "candidate.video_media_id = value.media_id;", "candidate.video_media_id = value.media_id; candidate.visibility_action = None;"),
]
# The visibility field that each of them adds.
ADDS = {"the flag": "drop_ancillary_posts", "the reason": "visibility_reason", "the action": "visibility_action"}
# A supported operation in the template of STUCK, and its result. Without it, STUCK could be stuck because of the template or the input.
SUPPORTED = APPLY.replace("BEFORE", "").replace("INSIDE", "candidate.in_network = value;")
SUPPORTED_RESULT = "L 1 R PostCandidate 2 tweet_id s 1 in_network S s true"
# The first post has the answer `Some(true)`. In run 51528484312 the parser read all eight. None may become unread.
STUCK = [APPLY.replace("BEFORE", before).replace("INSIDE", inside) for before, inside in [
    ("candidates.reverse();", "candidate.in_network = value;"), ("", "*candidate = value;"), ("", "candidate.clone_from(&value);"),
    ("", "candidate.in_network = value.or(None);"), ("", "candidate.in_network = value.map_or(value.clone(), |x| Some(x));"), ("", "if value.is_some() { candidate.in_network = value; }"), ("", "candidate.unknown = value;"),
    ("", "if let Some(x) = value { continue; }")]]

# Every value as words. `s` a leaf, `N`/`S` an Option, `L` a list, `T` a tuple, `M` a map by key, `R` a struct.
ENC = r'''
pub trait Enc { fn enc(&self, o: &mut String); }
fn leaf(x: impl Debug, o: &mut String) { let t = format!("{x:?}"); assert!(!t.contains(char::is_whitespace)); *o += "s "; *o += &t; *o += " "; }
macro_rules! leaves { ($($t:ty)*) => { $(impl Enc for $t { fn enc(&self, o: &mut String) { leaf(self, o) } })* } }
leaves!(u64 i64 u32 i32 u8 usize f64 f32 bool String);
impl<T: Enc> Enc for Option<T> { fn enc(&self, o: &mut String) { match self { None => *o += "N ", Some(x) => { *o += "S "; x.enc(o) } } } }
impl<T: Enc> Enc for Vec<T> { fn enc(&self, o: &mut String) { *o += &format!("L {} ", self.len()); for x in self { x.enc(o) } } }
impl<T: Enc> Enc for Arc<T> { fn enc(&self, o: &mut String) { (**self).enc(o) } }
impl<T: Enc> Enc for Box<T> { fn enc(&self, o: &mut String) { (**self).enc(o) } }
impl<A: Enc, B: Enc> Enc for (A, B) { fn enc(&self, o: &mut String) { *o += "T 2 "; self.0.enc(o); self.1.enc(o) } }
impl<A: Enc, B: Enc, C: Enc> Enc for (A, B, C) { fn enc(&self, o: &mut String) { *o += "T 3 "; self.0.enc(o); self.1.enc(o); self.2.enc(o) } }
impl<K: Copy + Ord + std::fmt::Display, T: Enc> Enc for HashMap<K, T> { fn enc(&self, o: &mut String) {
    let mut es: Vec<_> = self.iter().collect(); es.sort_by_key(|e| *e.0);
    *o += &format!("M {} ", es.len()); for (k, x) in es { *o += &format!("{k} "); x.enc(o) } } }
fn held(c: &PostCandidate) -> String { let mut o = String::new(); c.visibility_action.enc(&mut o); c.visibility_reason.enc(&mut o); c.drop_ancillary_posts.enc(&mut o); o }
/// One line for each case: whether a visibility field changed, the fetched value, the posts before and the posts after.
fn go<H: TwoPhase>(h: H) where H::Fetched: Enc {
    let mut r = SEED;
    for _ in 0..CASES {
        let mut cs: Vec<PostCandidate> = Gen::make(&mut r);
        let fetched: H::Fetched = Gen::make(&mut r);
        let old: Vec<String> = cs.iter().map(held).collect();
        let (mut a, mut b, mut c) = (String::new(), String::new(), String::new());
        fetched.enc(&mut a); cs.enc(&mut b);
        h.apply(&ScoredPostsQuery { params: Switches, experiment: TopicFilteringExperiment::Unfiltered }, &mut cs, fetched);
        cs.enc(&mut c);
        println!("{} | {} | {} | {}", old != cs.iter().map(held).collect::<Vec<_>>(), a.trim(), b.trim(), c.trim());
    }
}
'''

DRIVER = r'''import HydrationProof.Syntax
import HydrationProof.Fields
import VisibilityWritesProof.Run
open TimelineProof (Val)

mutual
partial def value : List String → Except String (Val × List String)
  | "s" :: x :: r => .ok (.str x, r)
  | "N" :: r => .ok (.ctor "None" [], r)
  | "S" :: r => do let (v, r) ← value r; return (.ctor "Some" [v], r)
  | "L" :: n :: r => do let (vs, r) ← values n.toNat! r; return (.list vs, r)
  | "T" :: n :: r => do let (vs, r) ← values n.toNat! r; return (.tup vs, r)
  | "M" :: n :: r => do let (es, r) ← entries n.toNat! r; return (.map es, r)
  | "R" :: name :: n :: r => do let (fs, r) ← fields n.toNat! r; return (.struct name fs, r)
  | r => .error s!"not a value: {r.take 3}"
partial def values (n : Nat) (r : List String) : Except String (List Val × List String) := do
  let mut vs := #[]
  let mut r := r
  for _ in List.range n do
    let (v, t) ← value r
    vs := vs.push v
    r := t
  return (vs.toList, r)
partial def entries (n : Nat) (r : List String) : Except String (List (Nat × Val) × List String) := do
  let mut es := #[]
  let mut r := r
  for _ in List.range n do
    let k :: t := r | throw "no key"
    let (v, t) ← value t
    es := es.push (k.toNat!, v)
    r := t
  return (es.toList, r)
partial def fields (n : Nat) (r : List String) : Except String (List (String × Val) × List String) := do
  let mut fs := #[]
  let mut r := r
  for _ in List.range n do
    let k :: t := r | throw "no field"
    let (v, t) ← value t
    fs := fs.push (k, v)
    r := t
  return (fs.toList, r)
end

partial def words (v : Val) (o : Array String) : Array String := match v with
  | .str x => (o.push "s").push x
  | .ctor "None" [] => o.push "N"
  | .ctor "Some" [v] => words v (o.push "S")
  | .list vs => vs.foldl (fun o v => words v o) ((o.push "L").push (toString vs.length))
  | .tup vs => vs.foldl (fun o v => words v o) ((o.push "T").push (toString vs.length))
  | .map es => es.foldl (fun o e => words e.2 (o.push (toString e.1))) ((o.push "M").push (toString es.length))
  | .struct n fs => fs.foldl (fun o f => words f.2 (o.push f.1)) (((o.push "R").push n).push (toString fs.length))
  | _ => o.push "?"

def whole (s : String) : Except String Val := do
  let (v, r) ← value (s.splitOn " ")
  unless r.isEmpty do throw "words are left"
  return v

/-- The posts after the text `f`. -/
def answer (f : Bridge.Rs) (fetched posts : String) : Except String String := do
  let .list vs ← whole posts | throw "no list of posts"
  match VisibilityWrites.runApply f (.ctor "None" []) (.ctor "None" []) (← whole fetched) vs with
  | none => return "stuck"
  | some ws => return " ".intercalate (words (.list ws) #[]).toList

def texts : List String := [
TEXTS]

/-- First the fields that `Fields` reads off each text. Then an answer to each line `number | fetched | posts`. -/
def main : IO Unit := do
  let trees := (texts.map fun s => Bridge.parseItem s <|> HydrationProof.readItem s).toArray
  for t in trees do
    IO.println (match t with
      | none => "unread"
      | some f => match HydrationProof.Fields.applyWrites f with
        | some ws => "writes " ++ " ".intercalate ws
        | none => "refused")
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [k, fetched, posts] := line.trimAscii.toString.splitOn " | " | throw (IO.userError "a line has not three parts")
    match trees[k.toNat!]? with
    | some (some f) => match answer f fetched posts with
      | .ok s => IO.println s
      | .error e => throw (IO.userError e)
    | _ => IO.println "unread"
'''


def published(up):
    """{name: (text of `apply`, items that go with it)}, of the seven and the control."""
    embedded = dict(ENTRY.findall(read(ROOT / "HydrationProof/PublishedSource.lean")))
    out = {}
    for stem in [*SEVEN, CONTROL]:
        text = shipped(up / PUBLISHED / f"{stem}.rs")
        bodies = [body for trait, _, body in impls(text) if trait == "TwoPhaseHydrator"]
        need(len(bodies) == 1, f"{stem} has {len(bodies)} implementations of TwoPhaseHydrator")
        body, name = bodies[0], camel(stem, "apply")
        need(embedded.get(name) == cut(body, "apply"), f"{name} is not the text of {stem}.rs")
        fetched = re.search(r"^    type Fetched = .*;$", body, re.M)[0]
        todo, seen = [fetched], []
        while todo:  # the value types of this file
            for t in re.findall(r"\b[A-Z]\w+", todo.pop()):
                if t not in seen and re.search(rf"^pub struct {t} \{{", text, re.M):
                    seen.append(t)
                    todo.append(" ".join(x for _, x in struct(text, t)))
        out[name.removesuffix("Apply")] = (cut(body, "apply"), "".join(coded(t, struct(text, t)) for t in seen), f"{fetched}\n", cut(body, "merge"))
    return out


def coded(name, fields):
    """A published struct with random values, written as words with its field names."""
    return define(name, fields) + (f"impl Enc for {name} {{ fn enc(&self, o: &mut String) {{ *o += \"R {name} {len(fields)} \"; "
                                   + "".join(f'*o += "{f} "; self.{f}.enc(o); ' for f, _ in fields) + "} }\n")


def programs(texts):
    """[(what, name, text)]: the eight, then the edits. The first eight are unchanged."""
    out = [("published", name, t[0]) for name, t in texts.items()]
    for what, name, old, new in EDITS + HARMFUL:
        need(texts[name][0].count(old) == 1, f"{what}: {texts[name][0].count(old)} copies of {old!r}")
        out.append((what, name, texts[name][0].replace(old, new)))
    return out


def rust(up, tmp, texts, todo):
    """The lines of `go` for each program."""
    source = read(up / CANDIDATE)
    out = [PUBLISHED_MAIN, f"const SEED: u64 = 20261224; const CASES: usize = {CASES};\n", ENC, *(coded(n, [("id", "u64")]) for n in OPAQUE)]
    out += [coded(n, struct(source, n)) for n in ("ContentMedia", "PostCandidate")]
    out.append("impl PostCandidate { fn changed(&self, _: &Self, _: &mut BTreeSet<&'static str>) {} }\n")  # `report` of Hydration.py names it
    for k, (_, name, text) in enumerate(todo):
        _, types, fetched, merge = texts[name]
        out.append(f"mod p{k} {{ use super::*; {types}pub struct H; impl TwoPhase for H {{\n{fetched}{text}{merge}}} }}\n")
    out.append("fn main() { " + " ".join(f"go(p{k}::H);" for k in range(len(todo))) + " }\n")
    (tmp / "writes.rs").write_text("".join(out))
    run([*RUSTC, "--crate-name", "writes", "writes.rs"], tmp)
    lines = [line.split(" | ") for line in run([tmp / "writes"], tmp).splitlines()]
    need(len(lines) == CASES * len(todo) and all(len(x) == 4 for x in lines), f"Rust has {len(lines)} lines")
    return [lines[CASES * k:CASES * (k + 1)] for k in range(len(todo))]


def main(up):
    texts = published(up)
    todo = programs(texts)
    print(f"ok    {len(texts)} embedded texts equal upstream")
    with TemporaryDirectory() as t:
        tmp = Path(t).resolve()
        (tmp / "lean").mkdir()
        with ThreadPoolExecutor(1) as pool:
            compiled = pool.submit(rust, up, tmp, texts, todo)
            compile_lean(tmp / "lean", MODULES)
            answers = compiled.result()
        small = [SUPPORTED, *STUCK]
        asked = [f"{len(todo) + k} | L 1 S s true | L 1 R PostCandidate 2 tweet_id s 1 in_network N" for k in range(len(small))]
        lines = [f"{k} | {fetched} | {posts}" for k, rows in enumerate(answers) for _, fetched, posts, _ in rows] + asked
        driver = DRIVER.replace("TEXTS]", ",\n".join(f'r##"{x}"##' for x in [*(p[2] for p in todo), *small]) + "]")
        out = lean(tmp / "lean", "Driver", driver, "\n".join(lines) + "\n")
    judged, model = out[:len(todo) + len(small)], out[len(todo) + len(small):]
    need(len(model) == len(lines), f"{len(model)} answers from Lean for {len(lines)} lines")

    posts = compared = 0
    changed = {}
    for k, ((what, name, _), rows) in enumerate(zip(todo, answers, strict=True)):
        ours = model[CASES * k:CASES * (k + 1)]
        home = list(texts).index(name)
        first = answers[home]
        need([r[1:3] for r in rows] == [r[1:3] for r in first], f"{name}, {what}: other inputs")
        moved = sum(a[3] != b[3] for a, b in zip(rows, first))
        writes = set(judged[k].split()[1:]) if judged[k].startswith("writes ") else None
        touched = any(r[0] == "true" for r in rows)
        if what == "published":
            need(any(r[2] != r[3] for r in rows), f"{name} changes nothing in Rust")
            need(writes is not None, f"Fields does not read {name}")
            need(touched == (name == "vfFollowing"), f"{name}: Rust {'changes' if touched else 'keeps'} the visibility fields")
            need(writes & HELD == (HELD if name == "vfFollowing" else set()), f"{name} may write {sorted(writes)}")
        else:
            need(moved, f"{name}, {what}: the edit changes nothing in Rust")
            changed[what] = moved
        if k >= len(texts) + len(EDITS):
            need(touched, f"{name}, {what}: Rust keeps the visibility fields")
            need(writes is not None, f"{name}, {what}: Fields says {judged[k]!r}, and not what it writes")
            usual = set(judged[home].split()[1:])
            need(writes == usual | {ADDS[what]}, f"{name}, {what}: Fields says that it writes {sorted(writes)}, and not {ADDS[what]} besides {sorted(usual)}")
        for (_, fetched, before, after), b in zip(rows, ours, strict=True):
            need(after == b, f"{name}, {what}: Rust and Lean differ\n  fetched {fetched[:900]}\n  before  {before[:900]}\n  rust    {after[:900]}\n  lean    {b[:900]}")
            compared += 1
            posts += int(before.split()[1])
    print(f"ok    compiled Rust and the evaluator agree on {compared} calls with {posts} posts, and the evaluator always has a result")
    print("ok    in Rust the seven keep the action, the reason and the flag, and the control changes them")
    print(f"ok    {len(EDITS) + len(HARMFUL)} edits change the compiled result: " + ", ".join(f"{w} {n}" for w, n in changed.items()))
    print(f"ok    Fields reads the {len(HARMFUL)} edits that write a visibility field, and each adds exactly that field: " + ", ".join(ADDS[w] for w, *_ in HARMFUL))
    supported, *refused = model[CASES * len(todo):]
    need(judged[len(todo)] == "writes in_network" and supported == SUPPORTED_RESULT, f"the supported text gives {judged[len(todo)]!r} and {supported!r}")
    unread = [k for k, x in enumerate(refused) if x == "unread"]
    need(not unread, f"the parser does not read the unsupported texts {unread}, so they do not test the evaluator")
    need(refused == ["stuck"] * len(STUCK), f"an unsupported text has a result: {refused}")
    print(f"ok    {len(STUCK)} texts with an unsupported operation are read and have no result, 0 are unread, and the same template with a supported one has a result")


if __name__ == "__main__":
    need(len(sys.argv) == 2, "usage: VisibilityWrites.py UPSTREAM")
    main(Path(sys.argv[1]).resolve())
