#!/usr/bin/env python3
"""Check the Rust behind DecisionEngine.lean and run it beside rustc.

    python3 -B checks/DecisionEngine.py UPSTREAM

Needs lean and rustc on PATH, plus the Python standard library.

1. Every upstream file has its pinned digest. Every embedded item is upstream text, whole, in the `impl`
   block that the linker gives it. Altered copies are rejected.
2. The embedded functions, taken from the upstream files, are compiled by rustc around small stand-ins for
   the code that DecisionEngine.lean leaves open: the guard compiler, the bit facts, the leaves, the
   start-up checks and the names. The Lean evaluator runs its parse of the same functions with the same
   stand-ins. Both must give the same result or both panic: on random lists through `named_policy`,
   `fold_post` and `evaluate_with_request_facts`, and on random calls of `Decision::step` and `finish`.
3. The same after edits to the text, on a third of the cases. Each must change some result.
4. The parser refuses text that the evaluator would misread. It ignores no token of the embedded items,
   apart from commas, the `const` of `const fn`, the `&` of a pattern and the messages of panics.
5. rustc computes `MUST_HAVE` and the tier of every node from the upstream text, and Lean from its parse of
   that text. Both must agree, also after edits, each of which must change the set.
"""
import json
import os
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
SOURCE, TIERS = "DecisionProof/Source.lean", "DecisionProof/MustHave.lean"
SEED, FOLDS, STEPS, SHARDS = 2026, 1500, 700, 4
V = "visibility-filtering/"
ENGINE, KINDS, SPEC, VERDICT = V + "rules/engine.rs", V + "rules/action_kind.rs", V + "rules/rule_spec.rs", V + "models/verdict.rs"
RULE, LEAVES, OBSERVED = (V + f"rules/rule_spec/{x}.rs" for x in ("rule", "predicates", "observed"))
CONTEXT, NODES, LEVELS, EXPERIMENT = V + "rules/context.rs", V + "hydration/hydrator.rs", V + "rules/levels.rs", V + "rules/experiment.rs"
MODELS, VIEWER = V + "models/mod.rs", V + "models/viewer.rs"
STAKES, RELATIONS = V + "hydration/inventory.rs", V + "hydration/relation.rs"
DIGESTS = {
    "visibility-filtering/rules/engine.rs": "911d80591d9b033a1563761ab08fe8be5ef284f662ede5e53d7cf3bd9d75d413",
    "visibility-filtering/rules/action_kind.rs": "9940044a1fb7d565ca92bc724cf21c4b510b437f1ad8ab6786bc57b02d5a2c52",
    "visibility-filtering/rules/rule_spec.rs": "760b17c1e39e4f6d054951f71ac5508cd481487b97b3bd02c7da479bc1fab923",
    "visibility-filtering/rules/rule_spec/rule.rs": "92b61c793e9fc538a6070a6b1d17165c67aa9bef282819f226041cf80d2368d2",
    "visibility-filtering/rules/rule_spec/predicates.rs": "50fb2df2e67b40f806a1ef8a2d9d5d28d86617abe09a6db475009a6f12f6b087",
    "visibility-filtering/rules/rule_spec/observed.rs": "29f07c7b557c6c2ea7b08f7506c740e222c70c8fa46238d8ceac49087202b539",
    "visibility-filtering/rules/context.rs": "3facb6a6eb60e949daf655ae3ed5ffe60cab8b122dbf9d0edef12d0270044b33",
    "visibility-filtering/rules/levels.rs": "f5a9958979a5806cf20926524d0545f723a219cdcb92a240184dc6c5570ce463",
    "visibility-filtering/rules/experiment.rs": "7eb5cb07bb0f0bdd7cee815f6d479e40e2b9c2fb366054034a7371e26e8d3934",
    "visibility-filtering/hydration/hydrator.rs": "f0915ede7b87a8cb21116d99f529fcf615a443ba2f0a6bf4219b7d095f685543",
    "visibility-filtering/hydration/inventory.rs": "adfb8207227c97ff8e7733d0970c4aafa76df9b4aaa4fd9cb9535e568f8ade87",
    "visibility-filtering/hydration/relation.rs": "f147a722a04bebfe6c4b37b9d4c8c9fb74f9ce8778bb01293519b9e0de14ac58",
    "visibility-filtering/models/verdict.rs": "19a6d6e7ab3de0a6904dd1a9c7160e9377f5d44bf1901443a6357729a3ed63fb",
    "visibility-filtering/models/mod.rs": "f701dece0b8f2886ce63010a34c6fc8dd89217c2f500cd80dfba5cddd0a2e891",
    "visibility-filtering/models/viewer.rs": "fd01bdc1c5b2d30700227b44d1ddc010f0dc64c7790dfcd167a9f75f333602cb",
}

# The `impl` block of each item, or None for a free item. `Engine.lean` links by the same types.
OWNERS = {
    "Policy": "policyNew policyUser policyGated evaluateWithRequestFacts",
    "Decision": "filled decisionStep decisionFinish",
    "PostPolicy": "postGated foldPost",
    "ActionKind": "severity suppressedBy admitsDefaults bucket",
    "Defaults": "admit reliedOnBy",
    "Predicate": "predicateRequirements",
    "UserLeaf": "userLeafLeaf",
    "Audience": "condition",
    "RuleCond": "condLeaf",
    "DropAs": "reason",
    "ActionSpec": "actionRequirements complete actionKind",
    "Truth": "resolvesTrue truthAnd truthOr",
    "Not for Truth": "truthNot",
    "RuleContext": "forPost forPostAuthor narrow ctxFailed viewerId placement authorRaw postRaw edgesRaw",
    "Hydrators": "hydratorsEmpty hydratorsUnion hydratorsIntersection hydratorsIsEmpty mustHave hasMustHave",
    "Withholding": "withholdingKind",
    "Notice": "noticeKind",
    "LimitedEngagement": "limitedNew",
}
OWNERS = {name: owner for owner, names in OWNERS.items() for name in names.split()}
# The same for the items of MustHave.lean.
TIER_OWNERS = {
    "Stake": "tier",
    "Hydrators": "hydratorsWith",
    "NodeSpec": "nodeSpecNew specAfter specAlso specNames specViewer specRelation specQuotePair authorKeyed",
    "Hydrator": "spec isBestEffort",
}
TIER_OWNERS = {name: owner for owner, names in TIER_OWNERS.items() for name in names.split()}

# (item, text, replacement). The text occurs once in the item.
EDITS = [
    ("foldFrom", "if no_failures && ((facts ^ expected) & mask) != 0 {", "if ((facts ^ expected) & mask) != 0 {"),
    ("foldFrom", "guard.exact && inputs_ok", "guard.exact"),
    ("foldFrom", "        if truth == Truth::False {\n            continue;\n        }", "        if truth == Truth::False {\n            break;\n        }"),
    ("severity", "Self::Drop => 17", "Self::Drop => 9"),
    ("admitsDefaults", "!own_slot_filled && !self.suppressed_by(filled)", "!own_slot_filled"),
    ("decisionStep", "self.media = Some(Decided { value, id, by });\n                changed = true;", "self.media = Some(Decided { value, id, by });\n                changed = false;"),
    ("reliedOnBy", "Bucket::Media => self.withholding.union(self.media)", "Bucket::Media => self.media"),
    ("foldPost", "fold_from(&self.post, &post_ctx, post_facts, user)", "fold_from(&self.post, &post_ctx, post_facts, Folded::default())"),
    ("forPostAuthor", "candidate.failed.intersection(user_reads)", "candidate.failed"),
    ("evaluateRule", "audience.and(evaluate(rule.when, context))", "evaluate(rule.when, context)"),
]
# Edits to the text behind `MUST_HAVE`.
TIER_EDITS = [
    ("spec", 'H::Blocks => edge(E::Blocks, VIEWER_EDGES, MustHave, "author")', 'H::Blocks => edge(E::Blocks, VIEWER_EDGES, BestEffort, "author")'),
    ("spec", '"viewer_profile", MustHave, "viewer")', '"viewer_profile", BestEffort, "viewer")'),
    ("tier", "Stake::Absent(tier) => tier", "Stake::Absent(tier) => Tier::BestEffort"),
    ("nodeSpecNew", "            declared,\n", "            declared: Stake::Absent(declared.tier()),\n"),
    ("mustHaveSet", "if !node.is_best_effort()", "if node.is_best_effort()"),
    ("mustHaveSet", "        rest = tail;", "        if node.is_best_effort() {\n            break;\n        }\n        rest = tail;"),
]
SAME = {3}  # This edit gives every node another stake of the same tier.
# Text that would compile, or nearly, and that the evaluator would misread. The parser refuses it.
REFUSED = [
    ("admit", "let slot = match bucket {", "let me = self;\n        let slot = match bucket {"),
    ("decisionStep", "let filled = self.filled();", "let filled = self.filled();\n        let other = &mut changed;\n        let changed = 0;"),
    ("policyUser", "-> Self {", "-> &mut Self {"),
    ("named", "-> Vec<(&'static str, Rule)>", "-> HashSet<(&'static str, Rule)>"),
    ("severity", "Self::Drop => 17", "#[cfg(feature)] Self::Drop => 17"),
    ("foldFrom", "let truth = if", "let truth = 1 + if"),
    # Where test-only code ends must be certain, or the parser would drop or keep too much.
    ("decisionStep", "let filled = self.filled();", "#[cfg(test)]\n        if true {}\n        let filled = self.filled();"),
    ("decisionStep", "let filled = self.filled();", "#[cfg(test)]\n        let f = |a, b| a;\n        let filled = self.filled();"),
    ("severity", "Self::Drop => 17", "#[cfg(test)]\n            Self::Drop => { 3 }\n            Self::Drop => 17"),
    ("foldedDecl", "terminal: ", "#[cfg(feature)]\n    terminal: "),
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
    """{name: (upstream path, text)} for every item of Source.lean."""
    out, path = {}, None
    for m in re.finditer(r'^/-! ### `([^`]+)` -/$|^engine_item (\w+) r(#+)"(.*?)"\3$', lean, re.M | re.S):
        if m[1]:
            path = m[1]
        else:
            need(m[2] not in out, f"two items {m[2]}")
            out[m[2]] = path, m[4]
    need(len(out) == len(re.findall(r"^engine_item ", lean, re.M)) > 0, "not every item was read")
    return out


def close(text, i):
    """The end of the item that starts at `i`: its last brace, or the semicolon of a `const`."""
    depth, plain = 0, re.match(r"const (?!fn)", text[i:]) is not None
    for j in range(i, len(text)):
        depth += (text[j] in "([{") - (text[j] in ")]}")
        if depth == 0 and (text[j] == ";" or text[j] == "}" and not plain):
            return j + 1
    return -1


def blocks(text, owner):
    """The `impl` blocks of a type, as ranges. No block of these files has a `#[cfg(test)]` in front."""
    for m in re.finditer(rf"^impl(?:<'a>)? {re.escape(owner)}(?:<'\w+>)? \{{\n.*?^\}}", text, re.M | re.S):
        if not text[:m.start()].rstrip().endswith("#[cfg(test)]"):
            yield m.span()


def text_problems(items, src):
    """What makes the embedded items differ from the upstream files."""
    bad = []
    for name, (path, text) in items.items():
        owner = (OWNERS | TIER_OWNERS).get(name)
        spans = list(blocks(src[path], owner)) if owner else [(0, len(src[path]))]
        at = [m.start() for a, b in spans for m in re.finditer(re.escape(text), src[path][a:b]) for m in [re.compile(re.escape(text)).search(src[path], a + m.start())]]
        if len(at) != 1:
            bad.append(f"{name} is in {path} {len(at)} times")
        elif close(src[path], at[0]) != at[0] + len(text):
            bad.append(f"{name} is not a whole item")
        elif not owner and not re.search(r"(?:^|\n)(?:pub(?:\([\w: ]+\))? )?$", src[path][:at[0]]):
            bad.append(f"{name} is not at the top level")
        elif src[path][:at[0]].rstrip().endswith("#[cfg(test)]"):
            bad.append(f"{name} is only for tests")
    return bad


def check_text(lean, src):
    items = embedded(lean)
    bad = text_problems(items, src)
    need(not bad, bad[:5])
    r = random.Random(SEED)
    for name, (path, text) in items.items():
        i = r.choice([i for i, c in enumerate(text) if c.isalnum()])
        altered = text[:i] + ("x" if text[i] != "x" else "y") + text[i + 1:]
        need(text_problems(items | {name: (path, altered)}, src), f"an altered copy of {name} was accepted")
        need(text_problems(items, src | {path: src[path].replace(text, altered)}), f"an upstream change to {name} was accepted")
    flat = lambda path: " ".join(src[path].split())
    # What the evaluator and `World` take as given.
    for path, part in [
        (EXPERIMENT, "pub(crate) enum Experiment { #[cfg(test)] TestLaunch, #[cfg(test)] TestHoldback, }"),
        (ENGINE, "type Wired = (&'static str, Rule, Option<Experiment>);"),
        (ENGINE, "named_policy(&mut names, &level.spec().rules().lists())"),
        (ENGINE, "use crate::rules::rule_spec::compiled::{self, RuleGuard};"), (ENGINE, "use crate::rules::rule_spec::observed;"),
        (ENGINE, "use crate::rules::rule_spec::rule::{self, Rule};"), (ENGINE, "use std::cmp::Reverse;"),
        (RULE, "use super::leaves::{ViewerFollowsAuthor, ViewerIsAuthor};"), (LEAVES, "pub(in crate::rules) use super::UserLeaf::*;"),
        (OBSERVED, "use super::{truth_of, Truth};"),
        (LEVELS, "pub(crate) struct PostRow { pub(super) rule: &'static Rule, pub(super) experiment: Option<Experiment>, }"),
        (LEVELS, "pub(crate) struct LevelLists { pub(super) user: Vec<&'static UserRule>, pub(super) post: Vec<PostRow>, }"),
        (NODES, "pub struct Hydrators(u64);"),
        # The two parts of `MUST_HAVE` that MustHave.lean says by hand.
        (NODES, "pub const fn of(hydrator: Hydrator) -> Self { Self(1 << hydrator as u8) }"),
        (NODES, "strum::VariantArray)] #[strum(serialize_all = \"snake_case\")] #[repr(u8)] pub enum Hydrator {"),
        (NODES, "const _: () = assert!(variants_match_discriminants());"), (MODELS, "pub struct EdgeSet(Hydrators);"),
    ]:
        need(part in flat(path), f"{path} no longer has {part!r}")
    return items


def edited(items, name, old, new):
    path, text = items[name]
    need(text.count(old) == 1, f"{name} has {text.count(old)} copies of {old!r}")
    return text.replace(old, new)


# --- Rust --------------------------------------------------------------------------

# Declarations that the functions need, from upstream, without derives of other crates.
DECLS = [
    (ENGINE, ["struct Policy", "struct Folded", "struct StepOutcome", "struct Decision", "struct PostPolicy"]),
    (KINDS, ["enum ActionKind", "struct Filled", "enum Bucket", "struct Defaults"]),
    (SPEC, ["struct FosnrNotice", "enum LabelInterstitialSpec", "enum ActionSpec", "enum DropAs", "enum Contribution", "enum Truth"]),
    (RULE, ["struct Rule", "enum RuleCond", "struct NamedCond", "enum Audience"]),
    (LEAVES, ["enum Predicate"]), (CONTEXT, ["struct RuleContext<'a>"]), (LEVELS, ["struct LevelLists", "struct PostRow"]),
    (NODES, ["struct Hydrators"]), (EXPERIMENT, ["enum Experiment"]), (VIEWER, ["struct ViewerFeatures"]),
    (MODELS, ["struct PostCandidate", "struct EdgeSet", "enum Placement"]),
    (VERDICT, ["enum Verdict", "enum Notice", "enum LabelInterstitial", "struct PublicInterest", "struct EmergencyCopy", "struct FosnrReason",
               "struct Decided<T>", "enum Withholding", "enum DropReason", "enum NsfwViewerDropReason", "enum MediaRestriction",
               "struct MediaInterstitial", "struct LimitedEngagement", "enum TombstoneReason", "enum LimitedEngagementReason", "enum Evaluation"]),
]
FRAME = r'''#![allow(warnings)]
use std::{cmp::Reverse, ops::Not};
pub mod rules { pub mod rule_spec { pub mod rule { pub(crate) use crate::RuleCond; pub(crate) use {crate::all, crate::any, crate::conds}; } } }
mod rule { pub fn validate<'a>(rules: impl IntoIterator<Item = &'a crate::Rule>) -> Result<(), u64> {
    match rules.into_iter().find(|r| crate::row(r).invalid) { Some(r) => Err(0), None => Ok(()) } } }
mod observed { pub(crate) use crate::evaluate_rule; }
mod compiled { use crate::*;
    pub fn candidate_facts(viewer: Option<u64>, author: &UserEntity, edges: EdgeSet, post: Option<&PostEntity>, placement: Placement, used: u64) -> u64 {
        let at = match placement { Placement::Standalone => 0, Placement::InnerQuoted { outer } => 1 + outer.0, Placement::RetweetSource => 1 };
        (world().facts[post.is_some() as usize] ^ (viewer.unwrap_or(0) + author.n + edges.0.0 + post.map_or(0, |p| p.n) + at)) & used } }
mod xai_visibility_filtering { pub mod models { #[derive(Clone, Debug, PartialEq)] pub enum Action { Drop(DropReason) }
    #[derive(Clone, Debug, PartialEq)] pub struct DropReason {} } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum SafetyResultReason { NsfwHighPrecision }
#[derive(Clone, Debug, PartialEq)] pub struct SafetyResult { reason: Option<SafetyResultReason>, action: xai_visibility_filtering::models::Action }
#[derive(Clone, Debug, PartialEq)] pub enum FilteredReason { UnspecifiedReason, PossiblyUndesirable, ContainNsfwMedia, AuthorAccountIsInactive,
    AuthorIsSuspended, AuthorIsDeactivated, AuthorIsProtected, AuthorBlockViewer, ViewerBlocksAuthor, ViewerMutesAuthor, TweetIsBounced,
    TweetIsNullcast, ExclusiveTweet, SafetyResult(SafetyResult) }
#[derive(Clone, Debug, PartialEq)] pub enum InterstitialReason { NsfwX(bool) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct InterstitialAction(i32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct AppealablePolicy(i32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct SafetyLabelType(i32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum RuleId { R(u64) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum UserLeaf { ViewerIsAuthor, ViewerFollowsAuthor, U(u64) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum PostLeaf { P(u64) }
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub struct TweetId(u64);
#[derive(Clone, Debug, Default)] pub struct RequestFacts;
#[derive(Clone, Copy, Debug, Default)] pub struct ViewerCountryMatch;
#[derive(Clone, Debug, Default)] pub struct UserEntity { n: u64 }
#[derive(Clone, Debug, Default)] pub struct PostEntity { n: u64, safety_labels: () }
#[derive(Clone, Copy, Debug)] pub struct Quote;
#[derive(Clone, Debug, Default)] pub enum Viewer { LoggedIn { id: u64 }, #[default] LoggedOut }
impl Viewer { fn user_id(&self) -> Option<u64> { match self { Viewer::LoggedIn { id } => Some(*id), _ => None } } }
#[derive(Clone, Copy)] pub enum Hydrator { TweetSafetyLabels = 3 }
type Lookup = (); type Deletion = (); type UserRule = Rule; type RuleAction = ActionSpec;
type Wired = (&'static str, Rule, Option<Experiment>);
// The value that `Visibility.lean` computes. checks/Visibility.py checks it against the tiers.
const MUST_HAVE: Hydrators = Hydrators(@MUST_HAVE@);
use UserLeaf::{ViewerIsAuthor, ViewerFollowsAuthor};
impl Hydrators { const fn of(h: Hydrator) -> Self { Self(1 << h as u8) } }

// The code that DecisionEngine.lean leaves open, read from the case.
#[derive(Clone, Copy)] struct Row { name: &'static str, mask: u64, expected: u64, requirements: u64, exact: bool, label: u64, user_only: bool, invalid: bool }
#[derive(Default)] struct Given { rows: Vec<Row>, reads: Vec<u64>, holds: Vec<u64>, facts: [u64; 2] }
thread_local!(static WORLD: std::cell::Cell<&'static Given> = std::cell::Cell::new(Box::leak(Box::default())));
fn world() -> &'static Given { WORLD.with(|w| w.get()) }
fn row(rule: &Rule) -> Row { let RuleId::R(n) = rule.id; world().rows[n as usize] }
#[derive(Clone, Copy)] struct RuleGuard { requirements: Hydrators, label: u64, kind: ActionKind, exact: bool }
impl RuleGuard {
    fn compile(rule: &Rule) -> ((u64, u64), Self) { let r = row(rule);
        ((r.mask, r.expected), RuleGuard { requirements: Hydrators(r.requirements), label: r.label, kind: rule.action.kind(), exact: r.exact }) }
    fn rejects_labels(&self, author: &UserEntity, post: Option<&PostEntity>) -> bool { (self.label + author.n + post.map_or(0, |p| p.n + 1)) % 5 == 0 } }
impl Rule { fn is_user_only(&self) -> bool { row(self).user_only } }
fn interned_name(names: &mut Vec<(RuleId, RuleAction, &'static str)>, id: RuleId, action: &RuleAction) -> &'static str {
    let RuleId::R(n) = id; let name = world().rows[n as usize].name;
    if name == "bad" { panic!("no name") }
    names.push((id, action.clone(), name)); name }
impl UserLeaf { fn at(self) -> usize { match self { ViewerIsAuthor => 0, ViewerFollowsAuthor => 1, UserLeaf::U(n) => 2 + n as usize } }
    const fn requirements(self) -> Hydrators { LEAF_READS(match self { ViewerIsAuthor => 0, ViewerFollowsAuthor => 1, UserLeaf::U(n) => 2 + n as usize }) }
    fn holds(self, c: &RuleContext<'_>) -> bool { world().holds[self.at()] >> c.post.is_some() as u64 & 1 == 1 } }
impl PostLeaf { const fn requirements(self) -> Hydrators { let PostLeaf::P(n) = self; LEAF_READS(6 + n as usize) }
    fn holds(self, c: &RuleContext<'_>) -> bool { let PostLeaf::P(n) = self; world().holds[6 + n as usize] >> c.post.is_some() as u64 & 1 == 1 } }
// Fixed, because upstream's `requirements` are `const fn`.
const fn LEAF_READS(i: usize) -> Hydrators { Hydrators([0, 1 << 12, 1 << 0, 1 << 7, 1 << 24 | 1 << 1, 0, 1 << 1, 1 << 3, 1 << 24, 1 << 3 | 1 << 7][i]) }
impl LimitedEngagement { fn add(&mut self, reason: LimitedEngagementReason) -> bool { unreachable!() } }
fn fosnr_reason(n: FosnrNotice, _: &()) -> FosnrReason { unreachable!() }
fn appeal(n: &[FosnrNotice], _: &()) -> Option<Notice> { unreachable!() }
fn public_interest(_: &()) -> Option<LabelInterstitial> { unreachable!() }
fn emergency_dynamic(_: &()) -> Option<LabelInterstitial> { unreachable!() }
struct Experiments; impl Experiments { fn applies(&self, e: Experiment) -> bool { match e {} } fn expose(&self, e: Experiment) { match e {} } }
impl<'a> RuleContext<'a> { fn experiments(&self) -> Experiments { Experiments } fn post(&self, _: Hydrator) -> Option<&'a PostEntity> { unreachable!() } }

// Cases.
struct In<'a> { left: std::slice::Iter<'a, u64> }
impl In<'_> {
    fn n(&mut self) -> u64 { *self.left.next().unwrap() }
    fn b(&mut self) -> bool { self.n() == 1 }
    fn many<T>(&mut self, f: impl Fn(&mut Self) -> T) -> Vec<T> { (0..self.n()).map(|_| f(self)).collect() }
    fn cond(&mut self) -> RuleCond { match self.n() {
        0 => RuleCond::Leaf(Predicate::User(UserLeaf::U(self.n()))), 1 => RuleCond::Leaf(Predicate::Post(PostLeaf::P(self.n()))),
        2 => RuleCond::All(self.many(Self::cond).leak()), 3 => RuleCond::Any(self.many(Self::cond).leak()),
        4 => RuleCond::Not(Box::leak(Box::new(self.cond()))),
        5 => RuleCond::Named(Box::leak(Box::new(NamedCond { name: "N", condition: self.cond() }))),
        6 => ViewerIsAuthor.leaf(), _ => ViewerFollowsAuthor.leaf() } }
    fn drop(&mut self) -> DropAs { [DropAs::AuthorIsSuspended, DropAs::NsfwHighPrecisionSafetyResult, DropAs::NsfwViewerIsUnderage, DropAs::LocalLawsWithheld][self.n() as usize] }
    fn blur(&mut self) -> MediaRestriction { match self.n() { 0 => MediaRestriction::NsfwInterstitial,
        n => MediaRestriction::MediaInterstitial(MediaInterstitial { reason: InterstitialReason::NsfwX(n == 1), prompt: None }) } }
    fn action(&mut self) -> ActionSpec { match self.n() { 0 => ActionSpec::Drop(self.drop()), 1 => ActionSpec::MediaRestriction(self.blur()),
        2 => { self.n(); ActionSpec::Tombstone(TombstoneReason::Bounced) } _ => { self.n(); ActionSpec::LimitedEngagement(LimitedEngagementReason::StaleTweet) } } }
    fn rule(&mut self) -> (Row, Rule) {
        let id = self.n(); let name = [ "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "bad"][self.n() as usize];
        let audience = [Audience::Everyone, Audience::NonAuthors, Audience::NonFollowers, Audience::OnlyAuthor][self.n() as usize];
        let action = self.action();
        (Row { name, mask: self.n(), expected: self.n(), requirements: self.n(), exact: self.b(), label: self.n(), user_only: self.b(), invalid: self.b() },
         Rule { id: RuleId::R(id), audience, when: self.cond(), action }) }
    fn nodes(&mut self) -> Hydrators { Hydrators(self.n()) }
    fn decided<T>(&mut self, value: T) -> Decided<T> { Decided { value, id: RuleId::R(self.n()), by: "x" } }
    fn opt<T>(&mut self, f: impl Fn(&mut Self) -> T) -> Option<T> { if self.b() { Some(f(self)) } else { None } }
    fn label(&mut self) -> LabelInterstitial { LabelInterstitial::PublicInterest(PublicInterest { reason: SafetyResultReason::NsfwHighPrecision, limit: None }) }
    fn withholding(&mut self) -> Withholding { if self.b() { Withholding::Drop(self.drop().reason()) } else { Withholding::Tombstone(TombstoneReason::Bounced) } }
    fn notice(&mut self) -> Notice { let r = FosnrReason { policy: AppealablePolicy(1), level: 2, proactive: true, appeal_submitted: false };
        if self.b() { Notice::SoftIntervention(r) } else { Notice::Appealable(r) } }
    fn decision(&mut self) -> Decision { Decision { label_interstitial: self.opt(|c| { let v = c.label(); c.decided(v) }), media: self.opt(|c| { let v = c.blur(); c.decided(v) }),
        engagement: self.opt(|c| c.decided(LimitedEngagement::new(LimitedEngagementReason::StaleTweet))),
        defaults: Defaults { withholding: self.nodes(), media: self.nodes(), engagement: self.nodes() } } }
}
fn guarded(f: impl FnOnce() -> String) -> String { std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or("panic".into()) }
fn fold(c: &mut In) -> String {
    let (us, ps) = (c.many(In::rule), c.many(In::rule));
    let mut given = Given { rows: us.iter().chain(&ps).map(|r| r.0).collect(), reads: vec![], holds: c.many(In::n), facts: [c.n(), c.n()] };
    WORLD.with(|w| w.set(Box::leak(Box::new(given))));
    let keep = |rs: Vec<(Row, Rule)>| rs.into_iter().map(|r| &*Box::leak(Box::new(r.1))).collect::<Vec<_>>();
    let lists = LevelLists { user: keep(us), post: keep(ps).into_iter().map(|rule| PostRow { rule, experiment: None }).collect() };
    let viewer = ViewerFeatures { viewer: match c.n() { 0 => Viewer::LoggedOut, id => Viewer::LoggedIn { id } }, facts: RequestFacts };
    let candidate = PostCandidate { author: UserEntity { n: c.n() }, edges: EdgeSet(c.nodes()), post: PostEntity { n: c.n(), safety_labels: () }, failed: c.nodes() };
    let placement = match c.n() { 0 => Placement::Standalone, 1 => Placement::InnerQuoted { outer: TweetId(3) }, _ => Placement::RetweetSource };
    let request = c.n();
    let mut names = Vec::new();
    let Ok(policy) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| named_policy(&mut names, &lists))) else { return "no policy".into() };
    let order = |p: &Policy| p.rules.iter().map(|((n, r, _), _)| format!("{n}{:?}", r.id)).collect::<Vec<_>>().join(" ");
    let whole = guarded(|| format!("{:?}", policy.fold_post(&viewer, &candidate, placement, ViewerCountryMatch, request)));
    let context = RuleContext::for_post(&viewer, &candidate, placement, ViewerCountryMatch);
    let alone = guarded(|| format!("{:?}", policy.post.evaluate_with_request_facts(&context, request)));
    format!("[{}] [{}] {} {} | {whole} | {alone}", order(&policy.user), order(&policy.post), policy.used_facts, policy.hydrators.0)
}
fn step(c: &mut In) -> String {
    let mut decision = c.decision();
    let kind = [ActionKind::Appealable, ActionKind::Drop, ActionKind::Tombstone, ActionKind::LabelInterstitial, ActionKind::MediaRestriction,
        ActionKind::SoftIntervention, ActionKind::LimitedEngagement][c.n() as usize];
    let truth = match c.n() { 0 => Truth::True, 1 => Truth::False, _ => Truth::Unknown { default: c.b(), failed: c.nodes() } };
    let contribution = match c.n() { 0 => None, 1 => Some(Contribution::Withholding(c.withholding())), 2 => Some(Contribution::Notice(c.notice())),
        3 => Some(Contribution::LabelInterstitial(c.label())), 4 => Some(Contribution::Media(c.blur())),
        _ => if decision.engagement.is_none() { Some(Contribution::Engagement(LimitedEngagementReason::NonCompliant)) } else { None } };
    let failed = c.nodes();
    let outcome = decision.step(RuleId::R(77), "y", kind, truth, contribution);
    let shown = format!("{:?} {} {:?}", outcome.terminal, outcome.changed, decision);
    format!("{shown} | {}", guarded(|| format!("{:?}", finish(Folded { decision, terminal: outcome.terminal }, failed))))
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in std::io::read_to_string(std::io::stdin()).unwrap().lines() {
        let v: Vec<u64> = line.split(' ').map(|x| x.parse().unwrap()).collect();
        let mut c = In { left: v[1..].iter() };
        println!("{}", if v[0] == 0 { fold(&mut c) } else { step(&mut c) });
        assert!(c.left.next().is_none());
    }
}
'''


def declaration(src, path, head):
    text = src[path]
    at = [m.start() for m in re.finditer(rf"(?<![\w>]){re.escape(head)}(?![\w<])", text) if text[:m.start()].rstrip(" ").endswith(("\n", ")", "pub"))]
    need(len(at) == 1, f"{path}: {len(at)} declarations {head!r}")
    end = at[0] + re.search(r"^\}|;\n", text[at[0]:], re.M).end()
    before = re.search(r"(?:^(?:#\[.*\]|\s*\)?\]?|[ \w(\",=]+)\n)*[^\n]*\Z", text[:at[0]], re.M)[0]
    kept = set(re.findall(r"\b(?:Clone|Copy|PartialEq|Eq|Default|Hash)\b", " ".join(re.findall(r"derive\(([^)]*)\)", before))))
    body = re.sub(r"\bpub(?:\([\w: ]+\))? ", "", re.sub(r"^\s*#\[strum.*\]\n", "", text[at[0]:end], flags=re.M))
    debug = {"struct Policy", "struct PostPolicy", "struct LevelLists", "struct PostRow", "struct Folded", "struct RuleContext<'a>"}
    return f"#[derive({', '.join(sorted(kept | (set() if head in debug else {'Debug'})) or ['Clone'])})]\n{body}" if kept or head not in debug else body


def program(items, src, edit=None):
    texts = {name: text for name, (_, text) in items.items()} | (edit or {})
    out = [FRAME.replace("@MUST_HAVE@", str(MUST_HAVE))]
    out[0] = out[0].replace("#![allow(warnings)]\n", "#![allow(warnings)]\n" + "\n".join(
        re.search(rf"^macro_rules! {m} \{{\n.*?^\}}", src[RULE], re.M | re.S)[0] + (f"\npub(crate) use {m};" if m else "") for m in ("all", "any", "conds")) + "\n", 1)
    out += [declaration(src, path, head) for path, heads in DECLS for head in heads]
    step_gated = src[ENGINE][(i := src[ENGINE].index("    fn step_gated(")):close(src[ENGINE], i)]
    for owner in dict.fromkeys(OWNERS.values()):
        life = "<'a>" if owner == "RuleContext" else ""
        out.append(f"impl{life} {owner}{life} {{\n" + "\n".join(texts[n] for n in OWNERS if OWNERS[n] == owner and n != "truthNot")
                   + ("type Output = Self;\n" + texts["truthNot"] if owner == "Not for Truth" else "") + "\n}")
    out.append("impl Folded {\n" + step_gated + "\n}\nimpl Eq for ActionSpec {}")
    out += [text for name, text in texts.items() if name not in OWNERS and not name.endswith("Decl")]
    return "\n".join(out)


def tier_program(items, src, edit=None):
    """`MUST_HAVE` and the tier of every node, from the upstream text."""
    text = {name: text for name, (_, text) in items.items()} | (edit or {})
    seen = lambda a: ", ".join(dict.fromkeys(re.findall(rf"\b{a}::(\w+)", items["spec"][1])))
    nodes = re.findall(r"^    (\w+),$", text["hydratorDecl"], re.M)
    of = src[NODES][(i := src[NODES].index("const fn of(")):close(src[NODES], i)]
    out = ["#![allow(warnings)]", f"#[derive(Clone, Copy, Debug)] #[repr(u8)] {text['hydratorDecl']}",
           f"impl Hydrator {{ const VARIANTS: &'static [Hydrator] = &[{', '.join('Hydrator::' + n for n in nodes)}]; }}",
           f"#[derive(Clone, Copy, Debug, PartialEq, Eq)] enum Source {{ {seen('S')} }}", f"#[derive(Clone, Copy, Debug, PartialEq, Eq)] enum QueryFields {{ {seen('Q')} }}"]
    out += [declaration(src, path, head) for path, heads in [
        (NODES, ["enum Names", "struct Hydrators", "enum Part", "enum Edge", "struct NodeSpec"]), (STAKES, ["enum Stake", "enum Tier"]),
        (RELATIONS, ["enum Relation"])] for head in heads]
    owners = TIER_OWNERS | {"hydratorsEmpty": "Hydrators", "hydratorsUnion": "Hydrators"}
    out += [f"impl {o} {{\n" + "\n".join(text[n] for n in owners if owners[n] == o) + (of if o == "Hydrators" else "") + "\n}"
            for o in dict.fromkeys(owners.values())]
    out += [text[n] for n in ("actors", "viewerEdges", "mustHaveSet")]
    out.append('fn main() { println!("{} {}", MUST_HAVE.0, Hydrator::VARIANTS.iter().map(|h| h.is_best_effort().to_string()).collect::<Vec<_>>().join(" ")); }')
    return "\n".join(out)


def build_rust(folder, text):
    folder.mkdir()
    (folder / "main.rs").write_text(text)
    run(["rustc", "--edition", "2024", "-C", "debug-assertions=on", "-o", folder / "program", folder / "main.rs"])
    return folder / "program"


# --- Cases -------------------------------------------------------------------------

BITS = [0, 1, 3, 7, 12, 24]  # Nodes of both tiers.


def nodes(r, p):
    return sum(1 << b for b in BITS if r.random() < p)


def cond(r, depth, post):
    k = r.choice([0, 0, 1 if post else 0, 6, 7] if depth == 0 else [0, 1 if post else 0, 2, 2, 3, 3, 4, 5])
    return {0: lambda: [0, r.randrange(4)], 1: lambda: [1, r.randrange(4)], 6: lambda: [6], 7: lambda: [7],
            2: lambda: many(r, r.randrange(4), lambda: cond(r, depth - 1, post)), 3: lambda: many(r, r.randrange(4), lambda: cond(r, depth - 1, post)),
            4: lambda: cond(r, depth - 1, post), 5: lambda: cond(r, depth - 1, post)}[k]() if k in (0, 1, 6, 7) else [k] + (
        many(r, r.randrange(4), lambda: cond(r, depth - 1, post)) if k in (2, 3) else cond(r, depth - 1, post))


def many(r, n, f):
    return [n] + [x for _ in range(n) for x in f()]


def fold_case(r):
    bad, once = r.random() < 0.08, [True]
    ids = iter(range(100))

    def rule(post):
        kind = r.choices([0, 1, 2, 3], [4, 5, 1, 1 if once[0] else 0])[0]
        once[0] &= kind != 3
        arg = [r.randrange(4), r.randrange(3), 0, 0][kind]
        n = next(ids)
        mask = r.choice([0, 0, 1, 2, 4, 6])
        return [n, r.randrange(11) if bad else n % 10, r.choice([0, 0, 1, 2, 3]), kind, arg, mask, r.randrange(8) & mask, nodes(r, 0.25), int(r.random() < 0.3),
                r.randrange(5), int(not (bad and r.random() < 0.1)), int(bad and r.random() < 0.05)] + cond(r, 2, post)
    split = r.randrange(5)
    out = [0] + many(r, split, lambda: rule(False)) + many(r, r.randrange(6), lambda: rule(True))
    out += [10] + [r.choice([0, 3, 3, 1, 2]) for _ in range(10)] + [r.randrange(8), r.randrange(8)]
    return out + [r.randrange(3), r.randrange(4), nodes(r, 0.3), r.randrange(4), r.choice([0, 0, nodes(r, 0.2), nodes(r, 0.5)]), r.randrange(3), r.randrange(8)]


def step_case(r):
    opt = lambda f: [1] + f() if r.random() < 0.4 else [0]
    out = [1] + opt(lambda: [5]) + opt(lambda: [r.randrange(3), 6]) + opt(lambda: [7]) + [nodes(r, 0.2) for _ in range(3)] + [r.randrange(7)]
    t = r.choice([0, 1, 2, 2])
    out += [t] + ([r.randrange(2), nodes(r, 0.4)] if t == 2 else [])
    k = r.randrange(6)
    drop = r.randrange(2)
    out += [k] + {0: [], 1: [drop] + ([r.randrange(4)] if drop else []), 2: [r.randrange(2)], 3: [], 4: [r.randrange(3)], 5: []}[k]
    return out + [r.choice([0, nodes(r, 0.5)])]


# --- Lean --------------------------------------------------------------------------

# In an order that respects imports. The proofs are not needed to run the evaluator.
MODULES = ["Bridge/Syntax", "TimelineProof/Attr", "TimelineProof/Syntax", "TimelineProof/Semantics", "TimelineProof/Source", "Visibility",
           "TimelineProof/Rules", "DecisionProof/Syntax", "DecisionProof/Source", "DecisionProof/Semantics", "DecisionProof/Engine", "DecisionProof/MustHave"]
RUNNER = r"""import DecisionProof.MustHave
open TimelineProof (Val assoc)
open DecisionProof
open Bridge (Rs)
namespace Runner

partial def dbg : Val → String
  | .nat n => toString n
  | .bool b => toString b
  | .str s => s.quote
  | .list vs => "[" ++ ", ".intercalate (vs.map dbg) ++ "]"
  | .tup vs => "(" ++ ", ".intercalate (vs.map dbg) ++ ")"
  | .ctor n vs => (n.splitOn "::").getLast! ++ if vs.isEmpty then "" else "(" ++ ", ".intercalate (vs.map dbg) ++ ")"
  | .struct n fs => (n.splitOn "::").getLast! ++ if fs.isEmpty then "" else " { " ++ ", ".intercalate (fs.map fun (k, v) => k ++ ": " ++ dbg v) ++ " }"
  | _ => "?"
def out : Out → String | .ok v _ => dbg v | .panic => "panic" | .stuck => "STUCK"

/-- `DecisionProof.program` with some of its functions replaced. -/
def edited (edits : List (String × Rs)) (W : World) : Nat → String → Option Fn
  | 0 => fun _ => none
  | n+1 => fun g => match assoc g table with
    | some (self, f) => some (fnOf (ctxOf (edited edits W n) self) ((edits.lookup g).getD f))
    | none => match assoc g (outside W) with
      | some f => some f
      | none => assoc g defaultFns
def callE (edits : List (String × Rs)) (W : World) (g : String) (vs : List Val) : Out :=
  if edits.isEmpty then call W 40 g vs else match edited edits W 40 g with | some f => f.run vs | none => .stuck

abbrev In := StateM (List Nat)
instance : Inhabited (In Val) := ⟨pure (.tup [])⟩
def n : In Nat := modifyGet fun s => (s.headD 0, s.tail)
def b : In Bool := do return (← n) == 1
def many {α} (p : In α) : In (List α) := do (List.range (← n)).mapM fun _ => p
def opt (p : In Val) : In Val := do if ← b then return .ctor "Some" [← p] else return .ctor "None" []
def c0 (n : String) : Val := .ctor n []
def leaf (k : String) (v : Val) : Val := .ctor "RuleCond::Leaf" [.ctor ("Predicate::" ++ k) [v]]
partial def cond : In Val := do
  match ← n with
  | 0 => return leaf "User" (.ctor "UserLeaf::U" [.nat (← n)])
  | 1 => return leaf "Post" (.ctor "PostLeaf::P" [.nat (← n)])
  | 2 => return .ctor "RuleCond::All" [.list (← many cond)]
  | 3 => return .ctor "RuleCond::Any" [.list (← many cond)]
  | 4 => return .ctor "RuleCond::Not" [← cond]
  | 5 => return .ctor "RuleCond::Named" [.struct "NamedCond" [("name", .str "N"), ("condition", ← cond)]]
  | 6 => return leaf "User" (c0 "UserLeaf::ViewerIsAuthor")
  | _ => return leaf "User" (c0 "UserLeaf::ViewerFollowsAuthor")
def dropAs : In Val := do return c0 (#["DropAs::AuthorIsSuspended", "DropAs::NsfwHighPrecisionSafetyResult", "DropAs::NsfwViewerIsUnderage", "DropAs::LocalLawsWithheld"][← n]!)
def blur : In Val := do
  match ← n with
  | 0 => return c0 "MediaRestriction::NsfwInterstitial"
  | k => return .ctor "MediaRestriction::MediaInterstitial" [.struct "MediaInterstitial"
      [("reason", .ctor "InterstitialReason::NsfwX" [.bool (k == 1)]), ("prompt", c0 "None")]]
def action : In (Val × String) := do
  match ← n with
  | 0 => return (.ctor "ActionSpec::Drop" [← dropAs], "ActionKind::Drop")
  | 1 => return (.ctor "ActionSpec::MediaRestriction" [← blur], "ActionKind::MediaRestriction")
  | 2 => let _ ← n; return (.ctor "ActionSpec::Tombstone" [c0 "TombstoneReason::Bounced"], "ActionKind::Tombstone")
  | _ => let _ ← n; return (.ctor "ActionSpec::LimitedEngagement" [c0 "LimitedEngagementReason::StaleTweet"], "ActionKind::LimitedEngagement")
structure Given where
  name : String
  compiled : Compiled
  userOnly : Bool
  invalid : Bool
instance : Inhabited Compiled := ⟨⟨0, 0, 0, .tup [], .tup [], .tup [], false⟩⟩
instance : Inhabited Given := ⟨⟨"", default, false, false⟩⟩
def rule : In (Given × Val) := do
  let id ← n
  let name := #["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "bad"][← n]!
  let audience := #["Everyone", "NonAuthors", "NonFollowers", "OnlyAuthor"][← n]!
  let (act, kind) ← action
  let mask ← n
  let expected ← n
  let requirements ← n
  let sure ← b
  let k : Compiled := ⟨.ofNat 64 mask, .ofNat 64 expected, .ofNat 64 requirements, .nat (← n), .tup [], c0 kind, sure⟩
  let u ← b
  let i ← b
  return (⟨name, k, u, i⟩, .struct "Rule" [("id", .ctor "RuleId::R" [.nat id]), ("audience", c0 ("Audience::" ++ audience)), ("when", ← cond), ("action", act)])
def num (f : String) (v : Val) : Nat := match project f v with | some (.nat n) => n | _ => 0
def inner : Val → Option Val | .ctor "Some" [v] => some v | _ => none
def idOf (v : Val) : Nat := match project "id" v with | some (.ctor _ [.nat n]) => n | _ => 0
def READS : Array Nat := #[0, 1 <<< 12, 1 <<< 0, 1 <<< 7, 1 <<< 24 ||| 1 <<< 1, 0, 1 <<< 1, 1 <<< 3, 1 <<< 24, 1 <<< 3 ||| 1 <<< 7]
def leafAt : Val → Nat
  | .ctor "UserLeaf::ViewerIsAuthor" _ => 0
  | .ctor "UserLeaf::ViewerFollowsAuthor" _ => 1
  | .ctor "UserLeaf::U" [.nat n] => 2 + n
  | .ctor _ [.nat n] => 6 + n
  | _ => 0
def world (rows : Array Given) (hs : Array Nat) (f0 f1 : Nat) : World :=
  let row := fun v => rows[idOf v]!
  let holds := fun l c => (hs[leafAt l]! >>> (if ((project "post" c).bind inner).isSome then 1 else 0)) % 2 == 1
  { invalid := fun vs => if vs.any fun v => (row v).invalid then some (.nat 0) else none
    userOnly := fun v => (row v).userOnly
    intern := fun T i a => match i with
      | .ctor _ [.nat n] => let name := rows[n]!.name; if name == "bad" then none else some (name, T ++ [.tup [i, a, .str name]])
      | _ => none
    compile := fun v => (row v).compiled
    rejects := fun g a p => (num "required_tweet_label" g + num "n" a + ((inner p).map fun p => num "n" p + 1).getD 0) % 5 == 0
    facts := fun v a e p l u =>
      let at_ := match l with | .struct _ [(_, .ctor _ [.nat o])] => 1 + o | .ctor "Placement::RetweetSource" _ => 1 | _ => 0
      let edges := match e with | .ctor _ [.ctor _ [.nat e]] => e | _ => 0
      let viewer := match inner v with | some (.nat v) => v | _ => 0
      (BitVec.ofNat 64 (if (inner p).isSome then f1 else f0) ^^^ BitVec.ofNat 64 (viewer + num "n" a + edges + ((inner p).map (num "n")).getD 0 + at_)) &&& u
    userReads := fun l => .ofNat 64 READS[leafAt l]!
    postReads := fun l => .ofNat 64 READS[leafAt l]!
    userHolds := holds
    postHolds := holds
    viewerId := fun v => match v with | .struct _ [("id", .nat n)] => some n | _ => none }
def hyd' (n : Nat) : Val := .ctor "Hydrators" [.nat n]
def order (p : Val) : String := match project "rules" p with
  | some (.list rs) => " ".intercalate (rs.map fun | .tup [.tup [.str n, r, _], _] => n ++ dbg ((project "id" r).getD (.nat 0)) | _ => "?")
  | _ => "?"
def fold (e : List (String × Rs)) : In String := do
  let us ← many rule
  let ps ← many rule
  let hs ← many n
  let W := world ((us ++ ps).map (·.1)).toArray hs.toArray (← n) (← n)
  let lists : Val := .struct "LevelLists" [("user", .list (us.map (·.2))),
    ("post", .list (ps.map fun r => .struct "PostRow" [("rule", r.2), ("experiment", c0 "None")]))]
  let viewer := match ← n with | 0 => c0 "Viewer::LoggedOut" | v => .struct "Viewer::LoggedIn" [("id", .nat v)]
  let viewer : Val := .struct "ViewerFeatures" [("viewer", viewer), ("facts", .tup [])]
  let author : Val := .struct "UserEntity" [("n", .nat (← n))]
  let edges : Val := .ctor "EdgeSet" [hyd' (← n)]
  let post : Val := .struct "PostEntity" [("n", .nat (← n))]
  let candidate : Val := .struct "PostCandidate" [("author", author), ("edges", edges), ("post", post), ("failed", hyd' (← n))]
  let place := match ← n with | 0 => c0 "Placement::Standalone" | 1 => .struct "Placement::InnerQuoted" [("outer", .ctor "TweetId" [.nat 3])] | _ => c0 "Placement::RetweetSource"
  let countries : Val := .struct "ViewerCountryMatch" []
  let request := .nat (← n)
  match callE e W "named_policy" [.list [], lists] with
  | .panic => return "no policy"
  | .stuck => return "STUCK"
  | .ok p _ =>
    let get := fun f => (project f p).getD (.nat 0)
    let whole := callE e W "PostPolicy::fold_post" [p, viewer, candidate, place, countries, request]
    let alone := (callE e W "RuleContext::for_post" [viewer, candidate, place, countries]).bind fun c =>
      callE e W "Policy::evaluate_with_request_facts" [get "post", c, request]
    return s!"[{order (get "user")}] [{order (get "post")}] {dbg (get "used_facts")} {((dbg (get "hydrators")).drop 10).dropEnd 1} | {out whole} | {out alone}"
def decided (v : Val) : In Val := do return .struct "Decided" [("value", v), ("id", .ctor "RuleId::R" [.nat (← n)]), ("by", .str "x")]
def limited (r : String) : Val := .struct "LimitedEngagement" [("first", c0 ("LimitedEngagementReason::" ++ r)), ("rest", .list [])]
def label : Val := .ctor "LabelInterstitial::PublicInterest" [.struct "PublicInterest" [("reason", c0 "SafetyResultReason::NsfwHighPrecision"), ("limit", c0 "None")]]
def step (e : List (String × Rs)) : In String := do
  let W := world #[] #[] 0 0
  let l ← opt (decided label)
  let m ← opt (do decided (← blur))
  let g ← opt (decided (limited "StaleTweet"))
  let d : Val := .struct "Decision" [("label_interstitial", l), ("media", m), ("engagement", g),
    ("defaults", .struct "Defaults" [("withholding", hyd' (← n)), ("media", hyd' (← n)), ("engagement", hyd' (← n))])]
  let kind := c0 ("ActionKind::" ++ #["Appealable", "Drop", "Tombstone", "LabelInterstitial", "MediaRestriction", "SoftIntervention", "LimitedEngagement"][← n]!)
  let truth ← match ← n with
    | 0 => pure (c0 "Truth::True") | 1 => pure (c0 "Truth::False")
    | _ => do pure (.struct "Truth::Unknown" [("default", .bool (← b)), ("failed", hyd' (← n))])
  let some' := fun (k : String) (v : Val) => Val.ctor "Some" [.ctor ("Contribution::" ++ k) [v]]
  let contribution ← match ← n with
    | 0 => pure (c0 "None")
    | 1 => do
      if ← b then
        match callE e W "DropAs::reason" [← dropAs] with
        | .ok r _ => pure (some' "Withholding" (.ctor "Withholding::Drop" [r]))
        | _ => pure (c0 "?")
      else pure (some' "Withholding" (.ctor "Withholding::Tombstone" [c0 "TombstoneReason::Bounced"]))
    | 2 => do
      let r : Val := .struct "FosnrReason" [("policy", .ctor "AppealablePolicy" [.nat 1]), ("level", .nat 2), ("proactive", .bool true), ("appeal_submitted", .bool false)]
      pure (some' "Notice" (.ctor (if ← b then "Notice::SoftIntervention" else "Notice::Appealable") [r]))
    | 3 => pure (some' "LabelInterstitial" label)
    | 4 => do pure (some' "Media" (← blur))
    | _ => pure (if (inner g).isNone then some' "Engagement" (c0 "LimitedEngagementReason::NonCompliant") else c0 "None")
  let failed := hyd' (← n)
  match callE e W "Decision::step" [d, .ctor "RuleId::R" [.nat 77], .str "y", kind, truth, contribution] with
  | .ok (.struct _ [("terminal", t), ("changed", c)]) [d] =>
    return s!"{dbg t} {dbg c} {dbg d} | {out (callE e W "finish" [.struct "Folded" [("decision", d), ("terminal", t)], failed])}"
  | .panic => return "panic"
  | _ => return "STUCK"
/-- `MUST_HAVE`, and whether each node is best effort. -/
def tierLine (e : List (String × Rs)) : String :=
  let set := match mustHaveOf e with | some (.ctor "Hydrators" [.nat n]) => toString n | _ => "STUCK"
  " ".intercalate (set :: hydrators.map fun h => match tiers e 8 "Hydrator::is_best_effort" with | some f => out (f.run [h]) | none => "?")

/-- Tokens that may go without a change to the tree. -/
def idle : Bridge.Tok → Bool
  | .p ',' ' ' | .p '&' ' ' | .kw 14 | .str _ => true
  | _ => false
/-- How many tokens of an item were left out in turn, and those that the parser did not miss. -/
def ignored (s : String) : Nat × List String :=
  match (lex (4 * Bridge.fuel) false s.toList).bind (production Bridge.fuel) with
  | none => (0, ["does not lex"])
  | some ts =>
    let tree := fun ts => match item (parse Bridge.fuel) ts with | .ok r [] => if faithful r then some r else none | _ => none
    let whole := tree ts
    let at_ := (List.range ts.length).filter fun j => ts.length < 1000 || j % 8 == 0
    (at_.length, at_.filterMap fun j => if (ts[j]?.map idle).getD false then none else
      if tree (ts.take j ++ ts.drop (j+1)) == whole then some (reprStr ts[j]?) else none)
end Runner
open Runner in
def main (args : List String) : IO Unit := do
  let .ok j := Lean.Json.parse (← IO.FS.readFile args.head!) | throw (.userError "input")
  let get := fun {α} [Lean.FromJson α] k => IO.ofExcept ((j.getObjValAs? α k) : Except String α)
  IO.println s!"must have {Visibility.MUST_HAVE.toNat}"
  for (k, t) in (← get "refused" : List (String × String)) do IO.println s!"refused {k} {(parseItem t).isNone}"
  let lines := ((← get "cases" : String).splitOn "\n").filter (· != "") |>.map fun l => (l.splitOn " ").map String.toNat!
  let edits ← (← get "edits" : List (String × String)).mapM fun (k, t) => match parseItem t with
    | some r => pure [(k, r)]
    | none => throw (.userError s!"the edit of {k} does not parse: {why t}")
  let shard := (args.getD 1 "0").toNat!
  let tierEdits ← (← get "tiers" : List (String × String)).mapM fun (k, t) => match parseItem t with
    | some r => pure [(k, r)]
    | none => throw (.userError s!"the edit of {k} does not parse: {why t}")
  for e in [] :: tierEdits do IO.println s!"tiers {tierLine e}"
  for ((k, t), i) in (← get "items" : List (String × String)).zipIdx do if i % SHARDS == shard then
    let (n, bad) := ignored t
    IO.println s!"tokens {k} {n} {bad}"
  for (e, i) in ([] :: edits).zipIdx do
    if i % SHARDS == shard then
      IO.println s!"run {i}"
      for (l, k) in lines.zipIdx do if i == 0 || k % 3 == 0 then
        let (r, left) := ((if l.head! == 0 then fold e else step e).run l.tail)
        IO.println (if left.isEmpty then r else "input left")
"""
MUST_HAVE = 8669223792635


def build_lean(work):
    def build(name, needed):
        for f in needed:
            f.result()
        run(["lean", "-DwarningAsError=true", "-R", work, "-o", work / f"{name}.olean", work / f"{name}.lean"], LEAN_PATH=work, LEAN_NUM_THREADS=1)
    built = {}
    with ThreadPoolExecutor(3) as pool:
        for name in MODULES:
            text = (ROOT / f"{name}.lean").read_text()
            (work / name).parent.mkdir(exist_ok=True)
            (work / f"{name}.lean").write_text(text)
            needed = [m.replace(".", "/") for m in re.findall(r"^import (\S+)", text, re.M)]
            need(all(m in built or m == "Lean" for m in needed), f"{name} imports {needed}")
            built[name] = pool.submit(build, name, [built[m] for m in needed if m in built])
        for f in built.values():
            f.result()
    (work / "Runner.lean").write_text(RUNNER.replace("SHARDS", str(SHARDS)))
    return lambda file, shard: run(["lean", "--run", work / "Runner.lean", file, shard], LEAN_PATH=work, LEAN_NUM_THREADS=1)


def linked_name(items, name, module="DecisionProof/Engine.lean"):
    """The name that calls use, from the table in Engine.lean or MustHave.lean."""
    found = re.findall(rf'\("([\w:]+)", "\w*", Src\.{name}\)', (ROOT / module).read_text())
    need(len(found) == 1, f"{name} is linked {len(found)} times")
    return found[0]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    root, src = Path(sys.argv[1]).resolve(), {}
    for path, digest in DIGESTS.items():
        data = (root / path).read_bytes()
        need(sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        src[path] = data.decode()
    print(f"{len(src)} upstream files match their pinned digests")
    both = check_text((ROOT / SOURCE).read_text() + (ROOT / TIERS).read_text(), src)
    items = {name: item for name, item in both.items() if name in embedded((ROOT / SOURCE).read_text())}
    for name, owner in (OWNERS | TIER_OWNERS).items():
        module = "DecisionProof/Engine.lean" if name in items else TIERS
        call, engine = linked_name(both, name, module), (ROOT / module).read_text()
        need(call.split("::")[0] == owner.split()[-1] and f'"{call}", "{owner.split()[-1]}"' in engine, f"{name} is linked as {call}")
    print(f"{len(both)} embedded items are whole upstream items in their `impl` blocks; {2 * len(both)} altered copies are rejected")

    r = random.Random(SEED)
    cases = "\n".join(" ".join(map(str, c)) for c in [fold_case(r) for _ in range(FOLDS)] + [step_case(r) for _ in range(STEPS)])
    edits = [(e[0], edited(items, *e)) for e in EDITS]
    tier_edits = [(e[0], edited(both, *e)) for e in TIER_EDITS]
    with TemporaryDirectory(prefix="decision-engine-") as temp, ThreadPoolExecutor(4) as pool:
        work = Path(temp)
        (work / "input.json").write_text(json.dumps({"cases": cases, "edits": [[linked_name(items, k), t] for k, t in edits],
                                                     "refused": [[e[0], edited(items, *e)] for e in REFUSED],
                                                     "tiers": [["MUST_HAVE" if k == "mustHaveSet" else linked_name(both, k, TIERS), t] for k, t in tier_edits],
                                                     "items": [[name, text] for name, (_, text) in both.items()]}))
        lean = pool.submit(build_lean, work)
        tiers = [pool.submit(lambda i, e: run([build_rust(work / f"tiers{i}", tier_program(both, src, e))]).strip(), i, e)
                 for i, e in enumerate([None, *({k: t} for k, t in tier_edits)])]
        rust = [pool.submit(lambda i, e: run([build_rust(work / f"rust{i}", program(items, src, e))],
                                      cases if e is None else "\n".join(cases.splitlines()[::3])), i, e)
                for i, e in enumerate([None, *({k: t} for k, t in edits)])]
        tiers = [f.result() for f in tiers]
        rust, lean = [f.result().splitlines() for f in rust], lean.result()
        parts = list(pool.map(lambda k: lean(work / "input.json", k), range(SHARDS)))
    results, tokens = {}, 0
    for part in parts:
        head, *runs = re.split(r"^run (\d+)\n", part, flags=re.M)
        head, seen = [x for x in head.splitlines() if not x.startswith("tokens ")], re.findall(r"^tokens (\w+) (\d+) (.*)$", head, re.M)
        need(head == [f"must have {MUST_HAVE}"] + [f"refused {e[0]} true" for e in REFUSED] + [f"tiers {x}" for x in tiers],
             f"unexpected start of the Lean run:\n{head}\nrustc has\n{tiers}")
        need(all(bad == "[]" for _, _, bad in seen), f"the parser ignores tokens: {[x for x in seen if x[2] != '[]'][:5]}")
        tokens += sum(int(n) for _, n, _ in seen)
        results |= {int(i): text.splitlines() for i, text in zip(runs[::2], runs[1::2])}
    need(tokens > 5000, f"only {tokens} tokens were left out")
    need(tiers[0].split()[0] == str(MUST_HAVE) and "true" in tiers[0] and "false" in tiers[0], f"MUST_HAVE of rustc: {tiers[0]}")
    need(all((t == tiers[0]) == (i - 1 in SAME) for i, t in enumerate(tiers) if i), f"an edit to the tiers does not do what it should: {tiers}")
    need(sorted(results) == list(range(len(rust))), "the Lean run is incomplete")
    lines = cases.splitlines()
    for i, a in enumerate(rust):
        name = "the published text" if i == 0 else f"edit {i} of {EDITS[i - 1][0]}"
        part, whole = (lines, rust[0]) if i == 0 else (lines[::3], rust[0][::3])
        need(len(a) == len(results[i]) == len(part), f"{name}: {len(a)} results from Rust, {len(results[i])} from Lean")
        for x, y, z in zip(a, results[i], part):
            need(x == y, f"{name}, case {z}\n  Rust {x[:1500]}\n  Lean {y[:1500]}")
        need(i == 0 or a != whole, f"{name} changed nothing")
    folds, steps = rust[0][:FOLDS], rust[0][FOLDS:]
    count = lambda part, xs=folds: sum(part in x for x in xs)
    seen = {k: count(k) for k in ("no policy", "Withheld(", "media: Some(", "Partial {", "Complete {", "engagement: Some(")} | {
        k: count(k, steps) for k in ("Fosnr(", "label_interstitial: Some(", "| panic")}
    need(min(seen.values()) > 20, f"a kind of result is rare: {seen}")
    print(f"{FOLDS:,} pairs of lists and {STEPS:,} steps: rustc and the evaluator agree, no run is stuck")
    print("  " + ", ".join(f"{k.strip('| (:{')} {n}" for k, n in seen.items()))
    print(f"{len(EDITS)} edits to the text: rustc and the evaluator agree, and each changes some result")
    print(f"the parser refuses {len(REFUSED)} edits that the evaluator would misread, and misses each of {tokens:,} tokens left out in turn")
    print(f"MUST_HAVE and the tier of {len(tiers[0].split()) - 1} nodes: rustc and Lean agree on the text and on {len(TIER_EDITS)} edits, and {len(TIER_EDITS) - len(SAME)} change it")
    print("PASS")


if __name__ == "__main__":
    main()
