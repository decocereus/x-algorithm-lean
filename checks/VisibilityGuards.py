#!/usr/bin/env python3
"""Check the Rust behind VisibilityGuards.lean and run it beside rustc.

    python3 -B checks/VisibilityGuards.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every upstream file read here has the pinned digest.
2. Each Rust text in GuardProof/Source*.lean is in the file its section names, byte for byte and
   once, inside the `impl` it claims. Every bit constant of compiled.rs is embedded. GuardProof/Program.lean
   gives each text the name that the Rust calls it by. Altered copies must fail.
3. X's own files, compiled by rustc, and the parsed text, run by the compiled evaluator, get the same
   random requests, authors, posts, placements and failures. Compared are the guard of every rule of
   every level, both words of facts for three masks, and for the rules of the two timeline levels and a
   changing part of the others the label test and the full evaluation, with a post and for the author
   rules without one. No guard may skip a rule that is true or unknown on loaded inputs.
4. Edits to the text are applied to both sides. Both must agree again, and the result must differ from
   the published one, so no theorem that states the published result can hold for the edited text.
5. Rust outside the fragment must be refused, and so must valid Rust that the parser once misread.
6. The start-up code of the published Rust, run on the lists of every level, does not panic. The names that it
   gives the rules of the first three levels are those of GuardProof/Registration.lean, in the same order.

Every fourth request has `search: None`, which is what every timeline request has. The check also reads the
lines of the service that make this so, and those that give a judged post no quoting author.

It compiles the modules that the parsed code needs, not the proofs. VerifyAll.py compiles those and
reads their axioms. The stand-ins for unpublished crates come from checks/Visibility.py. Work happens
in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import random
import re
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Visibility as crate_of

ROOT = Path(__file__).resolve().parent.parent
SEED = 706805
SLICES, CASES, EDIT_CASES = 4, 120, 40
SOURCES = [f"GuardProof/Source{n}.lean" for n in ("Models", "Rules", "Compiled")]
COMPILED = "visibility-filtering/rules/rule_spec/compiled.rs"
RULE = "visibility-filtering/rules/rule_spec/rule.rs"
INGRESS = "visibility-filtering/ingress.rs"
# Read here and not by checks/Visibility.py.
MORE = {INGRESS: "85040797aa1062d5a6710f3b7ed364e8352ebde183d9dad8a000ee506a879bb2"}
# Two lists of modules that can be compiled side by side, and those that need both.
APART = [["Visibility"], ["Bridge/Syntax", "GuardProof/Attr", "GuardProof/Syntax"] + [s.removesuffix(".lean") for s in SOURCES]]
THEN = ["GuardProof/Semantics", "GuardProof/Program", "GuardProof/Encode", "GuardProof/Written"]

# The name in GuardProof.Src, a text that occurs once in the item, and its replacement.
EDITS = [
    ("ruleGuardCompile", "acc.must_hold | acc.must_not_hold", "acc.must_hold"),
    ("ruleGuardCompile", "(acc.must_hold & acc.must_not_hold) != 0", "(acc.must_hold & acc.must_not_hold) == 0"),
    ("ruleGuardRejectsLabels", "!post.is_some_and", "post.is_some_and"),
    ("guardAccAnd", "self.must_hold | other.must_hold", "self.must_hold & other.must_hold"),
    ("guardAccOr", "self.must_hold & other.must_hold", "self.must_hold | other.must_hold"),
    ("compileCond", "compile_cond(*child, !positive)", "compile_cond(*child, positive)"),
    ("compileLeaf", "must_not_hold: exact,", "must_not_hold: exact | implied,"),
    ("viewerUnderage", "bit(1)", "bit(3)"),
    ("requestFacts", "used_mask & REQUEST_FACT_MASK", "used_mask & !REQUEST_FACT_MASK"),
    ("candidateFacts", "viewer_id == Some(author.id)", "viewer_id != Some(author.id)"),
    ("candidateFacts", "bits & wanted", "bits | wanted"),
    ("evaluateRule", "== Truth::False", "!= Truth::False"),
    ("truthOf", "context.failed().intersection(required)", "context.failed().union(required)"),
    ("truthAnd", "default: a && b", "default: a || b"),
    ("group", "truth = combine(truth, answer);", "truth = answer;"),
    ("searchPreferencesDefault", "safe_search: true", "safe_search: false"),
    ("ruleContextForPostAuthor", "candidate.failed.intersection(user_reads)", "candidate.failed"),
]
# Rust that the parser must refuse instead of guessing.
REFUSED = [
    ("compileCond", ".fold(GuardAcc::TAUTOLOGY, |acc, &c| {\n                acc.and(compile_cond(c, true))\n            })", ".fold(GuardAcc::TAUTOLOGY, |acc, &c| {\n                acc.and(compile_cond(c, true)?)\n            })"),
    ("requestFacts", "bits & wanted\n", "unsafe { bits & wanted }\n"),
    ("candidateFacts", "bits & wanted\n", "wanted & { bits |= 1; bits }\n"),
    # Valid Rust that an earlier parser accepted with another meaning.
    ("requestFacts", "bits & wanted\n", "#[cfg(test)] #[cfg(test)] bits |= 1;\n    bits & wanted\n"),
    ("requestFacts", "bits & wanted\n", "#[cfg(test)] debug_assert!(true);\n    bits & wanted\n"),
    ("requestFacts", "bits & wanted\n", "{ use Viewer as Flag; }\n    bits & wanted\n"),
    ("requestFacts", "bits & wanted\n", "let flag = |b: u64| b;\n    Some(bits & wanted).map(flag).unwrap_or(0)\n"),
    ("requestFacts", "bits & wanted\n", "bits & wanted & !(1u8 as u64)\n"),
    ("flag", "if cond { mask } else { 0 }", "if cond { return mask; } loop { }"),
]


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(args, text=None, **env):
    done = subprocess.run([str(a) for a in args], input=text, text=True, capture_output=True, timeout=540,
                          env=os.environ | {k: str(v) for k, v in env.items()})
    need(done.returncode == 0, f"{' '.join(map(str, args))[:200]}\n{(done.stdout + done.stderr)[-4000:]}")
    return done.stdout


# --- The embedded text --------------------------------------------------------------

def embedded(lean):
    """{name: (upstream path, impl, text)} for every item of the Source files."""
    out, path = {}, None
    for m in re.finditer(r'^/-! ### `([^`]+)` -/$|^guard_item (\w+) "(\w*)" r#"(.*?)"#$', lean, re.M | re.S):
        if m[1]:
            path = m[1]
        else:
            need(m[2] not in out, f"two items {m[2]}")
            out[m[2]] = path, m[3], m[4]
    count = len(re.findall(r"^guard_item ", lean, re.M))
    need(count == len(out) and count, f"read {len(out)} of {count} items")
    return out


def closing(s, k):
    """The end of the bracket that opens at `k`. Braces in the strings of these files are balanced."""
    depth = 0
    for i in range(k, len(s)):
        depth += (s[i] in "{") - (s[i] in "}")
        if depth == 0:
            return i + 1
    raise ValueError("open bracket")


def spans(src, me):
    """Where the `impl` blocks of a type are, without those of tests. The whole file for no type."""
    if not me:
        return [(0, len(src))]
    return [(m.start(), closing(src, m.end() - 1))
            for m in re.finditer(rf"^(#\[cfg\(test\)\]\n)?impl(?:<'a>)? (?:(?:Not|Default) for )?{me}(?:<'a>)? \{{", src, re.M) if not m[1]]


def in_place(item, src):
    """The item is once in its upstream file, inside the `impl` it claims."""
    path, me, text = item
    indent = "    " if me else ""
    found = [m.start() for m in re.finditer(rf"^{indent}(?:pub(?:\([\w: ]+\))? )?" + re.escape(text), src[path], re.M)]
    return sum(a <= k < b for k in found for a, b in spans(src[path], me)) == 1


def check_program(items, program):
    """Each embedded function and constant is linked under its Rust name."""
    linked = re.findall(r'\("([\w:]+)", Src\.(\w+)\.code\)', program)
    need(len(linked) == len(items) and {n for _, n in linked} == set(items), "Program.lean does not link each item once")
    need(len({n for n, _ in linked}) == len(linked), "Program.lean links a name twice")
    for called, name in linked:
        path, me, text = items[name]
        own = re.match(r"(?:const )?(?:fn|enum|const) (\w+)", text)[1]
        need(called == (f"{me}::{own}" if me else own), f"{name} is linked as {called}")


def check_text(items, program, src):
    bad = [name for name, item in items.items() if not in_place(item, src)]
    need(not bad, f"not once in the upstream file: {bad}")
    ours = {re.match(r"const (\w+)", text)[1] for path, me, text in items.values()
            if path == COMPILED and not me and text.startswith("const ") and "const fn" not in text}
    theirs = set(re.findall(r"^const (\w+): u64", src[COMPILED], re.M))
    need(ours == theirs, f"bit constants {sorted(ours ^ theirs)}")
    check_program(items, program)
    r = random.Random(SEED)
    for name, (path, me, text) in items.items():
        i = r.choice([i for i, c in enumerate(text) if c.isalnum()])
        altered = text[:i] + ("x" if text[i] != "x" else "y") + text[i + 1:]
        need(not in_place((path, me, altered), src), f"an altered copy of {name} was accepted")
        need(not in_place((path, me, text), {path: src[path].replace(text, altered)}), f"an upstream change to {name} was accepted")
    need(not in_place((COMPILED, "RuleGuard", items["guardAccAnd"][2]), src), "an item of another impl was accepted")
    # What the evaluator takes as given about names, macros and types that are not embedded.
    flat = lambda path: " ".join(src[path].split())
    scope = crate_of.CLIENT + "search.rs"
    for path, part in [
        (RULE, "macro_rules! all { ($($operand:tt)*) => { const { $crate::rules::rule_spec::rule::RuleCond::All( "
         "&$crate::rules::rule_spec::rule::conds!(@ [] $($operand)*), ) } }; }"),
        (RULE, "macro_rules! any { ($($operand:tt)*) => { const { $crate::rules::rule_spec::rule::RuleCond::Any( "
         "&$crate::rules::rule_spec::rule::conds!(@ [] $($operand)*), ) } }; }"),
        (RULE, "macro_rules! conds { (@ [$($done:expr),*]) => { [$($done),*] }; "
         "(@ [$($done:expr),*] ! $operand:expr $(, $($rest:tt)*)?) => { $crate::rules::rule_spec::rule::conds!( "
         "@ [$($done,)* $crate::rules::rule_spec::rule::RuleCond::Not(&$operand.leaf())] $($($rest)*)? ) }; "
         "(@ [$($done:expr),*] $operand:expr $(, $($rest:tt)*)?) => { "
         "$crate::rules::rule_spec::rule::conds!(@ [$($done,)* $operand.leaf()] $($($rest)*)?) }; }"),
        ("visibility-filtering/models/viewer.rs", "pub enum Viewer { LoggedIn { id: u64, profile: ViewerProfile, has_age_verified_18_label: bool, }, #[default] LoggedOut, }"),
        ("visibility-filtering/models/mod.rs", "pub enum Placement { Standalone, InnerQuoted { outer: TweetId }, RetweetSource, }"),
        ("visibility-filtering/models/mod.rs", "pub struct PostCandidate { pub author: UserEntity, pub edges: EdgeSet, pub post: PostEntity, pub failed: Hydrators, }"),
        ("visibility-filtering/models/tweet.rs", "pub enum ArticleLifecycle { Published, SoftDeleted, Draft, }"),
        (scope, "pub enum SearchQueryScope { #[default] Unspecified, FromAuthor, }"),
        # `searchContextDefault` of Program.lean writes out this derived `Default`.
        (scope, "#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)] pub struct SearchContext { "
         "pub preferences: SearchPreferences, pub query_scope: SearchQueryScope, }"),
    ]:
        need(part in flat(path), f"{path} no longer has {part!r}")
    # A timeline request has no `SearchContext`, a judged post has no quoting author, and the facts of the
    # request are computed with the mask of the policy.
    service = "visibility-filtering/"
    levels = [f"SafetyLevel::{l} => LevelSpec::Posts(PostLevel {{ proto: Some(vf_pb::SafetyLevel::{l}), evaluate_tweets: "
              f"Some(ThriftLevel::{t}), filter_search: None, rules: levels::{t}, unspecified_drop_is_exact: false, "
              "quote_entries: QuoteEntries::NotJudged, })" for l, t in
              [("TimelineHome", "TIMELINE_HOME"), ("TimelineHomeRecommendations", "TIMELINE_HOME_RECOMMENDATIONS")]]
    for path, part, times in [
        (INGRESS, "with_search(", 1),
        (INGRESS, "if matches!(rpc, Rpc::FilterSearch) { facts = facts.with_search(post.search.unwrap_or_default()); }", 1),
        (service + "models/viewer.rs", "search: Some(", 1), (service + "models/viewer.rs", "search: None,", 1),
        (service + "rules/safety_level.rs", levels[0], 1), (service + "rules/safety_level.rs", levels[1], 1),
        (service + "rules/context.rs", "author: &candidate.author, edges: candidate.edges, quote: None,", 2),
        (service + "rules/engine.rs", "request_facts: compiled::request_facts(viewer, countries, policy.used_facts),", 2),
    ]:
        need(flat(path).count(part) == times, f"{path} no longer has {part!r}")
    # Equality of values is the derived one.
    for path, kind in [("visibility-filtering/rules/rule_spec.rs", "Truth"), ("visibility-filtering/models/author.rs", "AuthorLabel"),
                       (RULE, "Audience"), ("visibility-filtering/models/viewer.rs", "VerifyBlurSupport"),
                       ("visibility-filtering/models/mod.rs", "Placement"), ("visibility-filtering/models/tweet.rs", "ArticleLifecycle"), (scope, "SearchQueryScope")]:
        head = re.search(rf"((?:^#\[[^\n]*\]\n)+)pub(?:\([\w: ]+\))? enum {kind} \{{", src[path], re.M)
        need(head and "PartialEq" in head[1] and not re.search(rf"impl PartialEq(?:<\w+>)? for {kind}\b", src[path]), f"{kind} has no derived equality")


# --- Rust ---------------------------------------------------------------------------

SHOW = r"""
/// Appended by the check. Prints the masks and the guard of a rule.
pub(in crate::rules) fn show(rule: &Rule) -> String {
    let ((mask, expected), g) = RuleGuard::compile(rule);
    format!("{mask} {expected} {} {:?} {:?} {:?} {}", bits(g.requirements), g.required_tweet_label, g.required_author_label, g.kind, g.exact)
}
pub(in crate::rules) fn bits(h: crate::hydration::Hydrators) -> u64 {
    use strum::VariantArray;
    Hydrator::VARIANTS.iter().filter(|&&x| h.contains(x)).map(|&x| 1u64 << x as u8).sum()
}
"""
PROBE = r"""
use crate::rules::rule_spec::{compiled::{self, RuleGuard}, observed::evaluate_rule, rule::Rule, Truth};
use crate::rules::context::{viewer_countries, RuleContext};
use crate::models::*;
use crate::hydration::Hydrators;
pub(crate) struct Listed { rule: &'static Rule, first: usize, author: bool }
/// The rules of every level, the timeline levels first, each list with its author rules in front.
pub(crate) fn listed() -> (Vec<Listed>, usize) {
    let mut out: Vec<Listed> = Vec::new();
    let mut timeline = 0;
    let first = [SafetyLevel::TimelineHome, SafetyLevel::TimelineHomeRecommendations];
    for l in first.iter().chain(SafetyLevel::VARIANTS.iter().filter(|l| !first.contains(l))) {
        let all = l.spec().rules().lists();
        out.extend(all.user.iter().map(|r| Listed { rule: r, first: 0, author: true }));
        out.extend(all.post.iter().map(|r| Listed { rule: r.rule, first: 0, author: false }));
        if *l == first[1] { timeline = out.len(); }
    }
    (out, timeline)
}
pub(crate) fn guards(all: &[Listed]) -> Vec<String> { all.iter().map(|r| compiled::show(r.rule)).collect() }
fn truth(t: Truth) -> String {
    match t { Truth::True => "T".into(), Truth::False => ".".into(),
        Truth::Unknown { default, failed } => format!("{}{}", if default { 'U' } else { 'u' }, compiled::bits(failed)) }
}
pub(crate) fn judge(all: &[Listed], timeline: usize, turn: usize, used: u64, viewer: &ViewerFeatures, lists: &crate::params::CountryLists,
    c: &PostCandidate, placement: Placement) -> (String, [u32; 3]) {
    let countries = viewer_countries(viewer, lists);
    let with = |post| move |used| compiled::candidate_facts(viewer.viewer.user_id(), &c.author, c.edges, post, placement, used);
    let own = |author: bool| all[..timeline].iter().filter(move |r| r.author == author);
    let mask = |author: bool| own(author).fold(0, |u, r| u | RuleGuard::compile(r.rule).0.0);
    let reads = own(true).fold(Hydrators::empty(), |h, r| h.union(RuleGuard::compile(r.rule).1.requirements));
    let mut out = String::new();
    for u in [u64::MAX, mask(true) | mask(false), used] {
        out += &format!("{} {} {} ", compiled::request_facts(viewer, countries, u), with(Some(&c.post))(u), with(None)(u));
    }
    let mut counts = [0; 3];
    for (i, r) in all.iter().enumerate() {
        if i >= timeline && i % 16 != turn % 16 { continue; }
        for author in [false, true] {
            let context = if author { RuleContext::for_post_author(viewer, c, reads, placement, countries) } else { RuleContext::for_post(viewer, c, placement, countries) };
            let post = if author { None } else { Some(&c.post) };
            let ((m, expected), g) = RuleGuard::compile(r.rule);
            let facts = compiled::request_facts(viewer, countries, m) | with(post)(m);
            let labels = g.rejects_labels(&c.author, post);
            let skips = ((facts ^ expected) & m) != 0 || labels;
            let ok = context.failed().intersection(g.requirements).is_empty();
            let t = evaluate_rule(r.rule, &context);
            counts[0] += 1;
            counts[1] += (ok && skips) as u32;
            counts[2] += (ok && if skips { t != Truth::False } else { g.exact && t != Truth::True }) as u32;
            out += &format!("{}{} ", if labels { 'R' } else { '-' }, truth(t));
        }
    }
    (out, counts)
}
"""
NO_SEARCH = """
impl RequestFacts { pub(crate) fn without_search(self) -> Self { Self { search: None, ..self } } }
"""
STARTS = """
/// The first call of `with_country_lists` for each level, with one list of names. A panic ends the program.
/// Prints each level with the names that it added.
pub(crate) fn starts() {
    let mut names = Vec::new();
    for l in SafetyLevel::VARIANTS {
        let old = names.len();
        named_policy(&mut names, &l.spec().rules().lists());
        println!("{l:?} {}", names[old..].iter().map(|n| n.2).collect::<Vec<_>>().join(" "));
    }
}
"""
MAIN = r"""
fn main() {
    if std::env::args().len() > 1 { crate::rules::engine::starts(); return; }
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut lines = input.lines().map(|l| l.split(' ').map(|x| x.parse::<u64>().unwrap()).collect::<Vec<_>>());
    let ids = lines.next().unwrap();
    let (all, timeline) = probe::listed();
    for g in probe::guards(&all) { println!("{g}"); }
    let mut counts = [0; 3];
    for (turn, line) in lines.enumerate() {
        let mut c = Case { left: line.iter(), percent: 0, calm: false, ids: &ids };
        c.calm = c.pick(2) == 0;
        let mut viewer = c.viewer();
        if turn % 4 == 3 { viewer.facts = viewer.facts.without_search(); }
        let lists = c.lists();
        let (author, edges, post) = (c.author(), c.edges(), c.post());
        let failed = if c.pick(2) == 0 { Hydrators::empty() } else { let calm = std::mem::replace(&mut c.calm, false); let s = c.nodes(); c.calm = calm; s };
        let placement = [Placement::Standalone, Placement::InnerQuoted { outer: TweetId(9) }, Placement::RetweetSource][c.at(3)];
        let used = c.pick(1 << 20) | c.pick(1 << 20) << 20 | c.pick(1 << 20) << 40 | c.pick(16) << 60;
        let (text, n) = probe::judge(&all, timeline, turn, used, &viewer, &lists, &PostCandidate { author, edges, post, failed }, placement);
        println!("{text}");
        for i in 0..3 { counts[i] += n[i]; }
    }
    println!("counts {} {} {}", counts[0], counts[1], counts[2]);
}
"""


def build(folder, texts):
    files = crate_of.crate(texts)
    files["rules/probe.rs"] += PROBE
    files["rules/rule_spec/compiled.rs"] += SHOW.replace("strum::", "crate::strum::")
    files["models/viewer.rs"] += NO_SEARCH
    files["rules/engine.rs"] += STARTS
    files["main.rs"] = files["main.rs"][:files["main.rs"].index("\nfn main() {")] + MAIN
    for name, text in files.items():
        (folder / name).parent.mkdir(parents=True, exist_ok=True)
        (folder / name).write_text(text)
    run(["rustc", "--edition", "2024", "-C", "debug-assertions=on", "-o", folder / "program", folder / "main.rs"])
    return folder / "program", files["generated.rs"]


# --- Lean ---------------------------------------------------------------------------

RUNNER = r"""
/-- Labels in every word of a `LabelSet` and beyond the last. -/
def world (bare : Bool) : GuardProof.World := ⟨fun l => 11 * GuardProof.someCode l + 3, fun a b h => GuardProof.someWorld.inj a b (by
  have : 11 * GuardProof.someCode a + 3 = 11 * GuardProof.someCode b + 3 := h
  show GuardProof.someCode a = GuardProof.someCode b; omega), bare⟩
def labelOf (k : Int) : String := nm (GuardProof.ofCode ((k - 3) / 11))

open GuardProof (Val Sem G)
/-- `GuardProof.link` with some items replaced. -/
def relink (new : List (String × Bridge.Rs)) (S : Sem) : Sem :=
  let find (l : List (String × Bridge.Rs)) (n : String) := (new.find? (·.1 == n)).map (·.2) <|> GuardProof.assoc n l
  { call := fun f vs => match find GuardProof.functions f with
      | some r => GuardProof.runFn S r vs
      | none => GuardProof.library f vs
    out := fun f vs => (find GuardProof.functions f).bind (GuardProof.runOut S · vs)
    const := fun c => (find GuardProof.constants c).bind fun r => (GuardProof.constOf S r).map (·.2)
    ctor := fun c => GuardProof.assoc c GuardProof.ctors }
def program (new : List (String × Bridge.Rs)) : Nat → Sem
  | 0 => G 0
  | n + 1 => relink new (program new n)

def get (f : String) : Val → Val | .data _ _ fs => (GuardProof.assoc f fs).getD (.str "?") | _ => .str "?"
def bitsOf : Val → String | .data "Hydrators" _ [(_, .int n)] => toString n | _ => "?"
def int : Val → String | .int n => toString n | _ => "?"
def num : Val → Nat | .int n => n | _ => 0
def last (s : String) : String := (s.splitOn "::").getLast!
def maybe (f : Val → String) : Val → String | .opt none => "None" | .opt (some v) => s!"Some({f v})" | _ => "?"
def guardText : Option Val → String
  | some (.tup [.tup [.int m, .int e], g]) =>
    let label := fun | .data _ _ [(_, .i32 k)] => labelOf k | _ => "?"
    let author := fun | .data _ n [] => last n | _ => "?"
    s!"{m} {e} {bitsOf (get "requirements" g)} {maybe label (get "required_tweet_label" g)} {maybe author (get "required_author_label" g)} {author (get "kind" g)} {match get "exact" g with | .bool b => toString b | _ => "?"}"
  | _ => "stuck"
def truthText : Option Val → String
  | some (.data "Truth" n fs) => if n == "Truth::True" then "T" else if n == "Truth::False" then "." else
    (match fs with | [(_, .bool d), (_, h)] => (if d then "U" else "u") ++ bitsOf h | _ => "?")
  | _ => "stuck"

def timelines : List SafetyLevel := [.TimelineHome, .TimelineHomeRecommendations]
def listed : List (Bool × Rule) := (timelines ++ LEVELS.filter (!timelines.contains ·)).flatMap fun l =>
  l.rules.user.map (true, ·) ++ l.rules.post.map (false, ·)
def timeline : Nat := (timelines.map fun l => l.rules.user.length + l.rules.post.length).sum

def judge (S : Sem) (rules : Array (Bool × Val × Option Val)) (turn : Nat) : M String := do
  let calm ← bit 2 0
  modify fun s => { s with calm }
  let drawn ← facts
  -- Every fourth request has no `SearchContext`, as those of the timeline.
  let bare := turn % 4 == 3
  let world := world bare
  let f := if bare then { drawn with safeSearch := true, hideBlockedAndMuted := true, scopedToAuthor := false } else drawn
  let a ← author; let edges ← edgeSet; let p ← post
  let failed ← if ← bit 2 0 then pure 0 else do
    modify fun s => { s with calm := false }
    let s ← nodeSet
    modify fun s => { s with calm }
    pure s
  let placement := #[Placement.Standalone, .InnerQuoted 9, .RetweetSource][← pick 3]!
  let u := #[← pick (2^20), ← pick (2^20), ← pick (2^20), ← pick 16]
  let used := u[0]! ||| u[1]! <<< 20 ||| u[2]! <<< 40 ||| u[3]! <<< 60
  let c : Ctx := { facts := f, author := a, edges := edges, post := some p, failed := failed, placement := placement }
  let viewer := GuardProof.viewerFeaturesV world f
  let countries := GuardProof.countriesV f
  let candidate := GuardProof.candidateV world c p
  let place := GuardProof.placementV placement
  let id := (S.call "Viewer::user_id" [get "viewer" viewer]).getD (.str "?")
  let masks := rules.map fun r => match r.2.2 with | some (.tup [.tup [.int m, _], g]) => (r.1, m, get "requirements" g) | _ => (r.1, 0, .str "?")
  let own := masks.extract 0 timeline
  let reads := (own.filter (·.1)).foldl (fun h r => (S.call "Hydrators::union" [h, r.2.2]).getD (.str "?")) ((S.call "Hydrators::empty" []).getD (.str "?"))
  let request := fun used => (S.call "request_facts" [viewer, countries, .int used]).getD (.str "stuck")
  let some_ := .opt (some (get "post" candidate))
  let facts := fun post used => (S.call "candidate_facts" [id, get "author" candidate, get "edges" candidate, post, place, .int used]).getD (.str "stuck")
  let mut out := ""
  for used in [2^64 - 1, own.foldl (fun u r => u ||| r.2.1) 0, used] do
    out := out ++ s!"{int (request used)} {int (facts some_ used)} {int (facts (.opt none) used)} "
  let contexts := [(some_, S.call "RuleContext::for_post" [viewer, candidate, place, countries]),
    (.opt none, S.call "RuleContext::for_post_author" [viewer, candidate, reads, place, countries])]
  for h : i in [0:rules.size] do
    if i ≥ timeline && i % 16 != turn % 16 then continue
    let (_, r, g) := rules[i]
    for (post, context) in contexts do
      let labels := match g with | some (.tup [_, g]) => S.call "RuleGuard::rejects_labels" [g, get "author" candidate, post] | _ => none
      let truth := context.bind fun k => S.call "evaluate_rule" [r, k]
      out := out ++ (match labels with | some (.bool true) => "R" | some (.bool false) => "-" | _ => "stuck") ++ truthText truth ++ " "
  return out

/-- `runner edits.json i < cases` runs the program with edit `i`, or the published one if there is none. -/
def main (args : List String) : IO Unit := do
  let edits ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile args.head!)).bind (·.getArr?))
  let text (j : Lean.Json) (k : String) := IO.ofExcept (j.getObjValAs? String k)
  let S ← match edits[args[1]!.toNat!]? with
    | none => pure (G 60)
    | some e => match GuardProof.parseItem (← text e "text") with
      | some r => pure (program [(← text e "called", GuardProof.inImpl (← text e "impl") r)] 60)
      | none => IO.println "refused"; return
  let input ← (← IO.getStdin).readToEnd
  let lines := (input.splitOn "\n").filter (· != "") |>.map fun l => (l.splitOn " ").map String.toNat!
  let out ← IO.getStdout
  let rules := listed.toArray.map fun (u, r) => let v := (GuardProof.written r).val (world false); (u, v, S.call "RuleGuard::compile" [v])
  for r in rules do out.putStrLn (guardText r.2.2)
  for (line, turn) in lines.tail.zipIdx do
    out.putStrLn ((judge S rules turn).run { left := line, ids := lines.head!.toArray }).1
"""


def runner(names, generated):
    text = crate_of.runner(names, generated)
    text = text[:text.index("def verdict : Verdict → String")]
    levels = re.search(r"^def LEVELS .*$", crate_of.runner(names, generated), re.M)[0]
    return text.replace("import Visibility\n", "import Lean.Data.Json\nimport GuardProof.Written\n", 1) + levels + "\n" + RUNNER


def compare(rust, lean, what):
    a, b = rust.splitlines(), lean.splitlines()
    need(a[-1].startswith("counts "), f"{what}: no counts")
    for i, (x, y) in enumerate(zip(a[:-1], b)):
        if x.split() != y.split():
            k = next(k for k, (p, q) in enumerate(zip(x.split() + [None], y.split() + [None])) if p != q)
            need(False, f"{what}, line {i + 1}, word {k + 1}: Rust {x.split()[k:k + 3]}, Lean {y.split()[k:k + 3]}")
    need(len(a) - 1 == len(b), f"{what}: {len(a) - 1} lines from Rust, {len(b)} from Lean")
    return [int(x) for x in a[-1].split()[1:]]


def main():
    need(len(sys.argv) == 2, __doc__)
    base, src = Path(sys.argv[1]).resolve(), {}
    for path, digest in (crate_of.DIGESTS | MORE).items():
        data = (base / path).read_bytes()
        need(sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        src[path] = data.decode()
    items = embedded("".join((ROOT / p).read_text() for p in SOURCES))
    program = (ROOT / "GuardProof/Program.lean").read_text()
    check_text(items, program, src)
    print(f"{len(items)} embedded items match {len({p for p, *_ in items.values()})} pinned upstream files, and altered copies fail")
    called = {n: c for c, n in re.findall(r'\("([\w:]+)", Src\.(\w+)\.code\)', program)}

    edits, sources = [], [src]
    for name, old, new in EDITS + REFUSED:
        path, me, text = items[name]
        need(text.count(old) == 1 and src[path].count(text) == 1, f"{name} has {text.count(old)} copies of {old!r}")
        edits.append({"called": called[name], "impl": me, "text": text.replace(old, new)})
        sources.append(src | {path: src[path].replace(text, text.replace(old, new))})
    good = len(EDITS)

    with TemporaryDirectory(prefix="guards-") as temp, ThreadPoolExecutor(2) as pool, ThreadPoolExecutor(2) as rust:
        work = Path(temp)
        lean = lambda *args, text=None: run(["lean", *args], text, LEAN_PATH=work, LEAN_NUM_THREADS=1)

        objects = []

        def module(m, root=ROOT):
            (work / m).parent.mkdir(parents=True, exist_ok=True)
            lean("-DwarningAsError=true", "-R", root, "-o", work / f"{m}.olean", "-c", work / f"{m}.c", root / f"{m}.lean")
            # Visibility.lean is mostly tables, which take long to optimize.
            objects.append(rust.submit(run, ["leanc", "-c", "-O0" if m == "Visibility" else "-O1", "-o", work / f"{m}.o", work / f"{m}.c"]))

        # Edited crates are built while Lean compiles its modules.
        builds = [rust.submit(build, work / f"rust{i}", s) for i, s in enumerate(sources[:good + 1])]
        list(pool.map(lambda ms: [module(m) for m in ms], APART))
        for m in THEN:
            module(m)
        (work / "Runner.lean").write_text(runner(crate_of.render(src)["names"], builds[0].result()[1]))
        module("Runner", work)
        for x in objects:
            x.result()
        run(["leanc", "-o", work / "runner", *(work / f"{m}.o" for m in sum(APART, []) + THEN + ["Runner"])])
        (work / "edits.json").write_text(json.dumps(edits))
        ours = lambda i, text: run([work / "runner", work / "edits.json", i], text)
        theirs = lambda i, text: run([builds[i].result()[0]], text)

        slices = [crate_of.cases(CASES, SEED + i) for i in range(SLICES)]
        few = crate_of.cases(EDIT_CASES, SEED + SLICES)
        a = [pool.submit(ours, 10 ** 6, text) for text in slices + [few]]
        b = [rust.submit(theirs, 0, text) for text in slices + [few]]
        totals = [compare(y.result(), x.result(), f"slice {i}") for i, (x, y) in enumerate(zip(a, b))]
        n, skips, wrong = map(sum, zip(*totals))
        need(wrong == 0, f"{wrong} guards disagree with their rules")
        need(n / 20 < skips < n * 19 / 20, f"{skips} of {n} skipped")
        print(f"{SLICES * CASES + EDIT_CASES} random cases, {n:,} rules judged: Rust and Lean agree. Guards skipped {skips:,}, never a rule that held")

        started = [line.split() for line in run([builds[0].result()[0], "start"]).splitlines()]
        need([l for l, *_ in started[:3]] == ["FilterAll", "TimelineHome", "TimelineHomeRecommendations"], f"levels start as {started}")
        names = [n for _, *new in started[:3] for n in new]
        listed = re.search(r"^def handedOut : List String :=\n((?:  .*\n)+)", (ROOT / "GuardProof/Registration.lean").read_text(), re.M)
        need(listed and re.findall(r'"([^"]+)"', listed[1]) == names, "Registration.lean does not list the names that the Rust hands out")
        print(f"named_policy of the published Rust returns for the lists of all {len(started)} levels. Up to the timeline levels it hands out the {len(names)} names of Registration.lean")

        plain = b[-1].result()
        a = [pool.submit(ours, i, few) for i in range(good)]
        b = [rust.submit(theirs, i + 1, few) for i in range(good)]
        unsound = 0
        for i, (x, y) in enumerate(zip(a, b)):
            counts = compare(y.result(), x.result(), f"edit {i} of {EDITS[i][0]}")
            need(y.result() != plain, f"edit {i} of {EDITS[i][0]} changes nothing")
            unsound += counts[2] > 0
        print(f"{good} edits: Rust and Lean agree and differ from the published result. {unsound} of them make guards wrong")
        for i, x in enumerate(pool.map(lambda i: ours(good + i, "0\n"), range(len(REFUSED)))):
            need(x == "refused\n", f"the parser accepted {REFUSED[i][2]!r}")
        print(f"{len(REFUSED)} texts outside the fragment are refused")
    print("PASS")


if __name__ == "__main__":
    main()
