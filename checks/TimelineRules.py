#!/usr/bin/env python3
"""Check the Rust behind TimelineRules.lean and run it beside rustc.

    python3 -B checks/TimelineRules.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every upstream file read here has the pinned digest.
2. Each Rust text in TimelineProof/Source.lean is in the file its section names, byte for
   byte and once. Every constant the two levels reach is embedded, and no other rule file
   defines the same name. Altered copies must fail.
3. The parsed rules run in Lean. X's own rule files, compiled by rustc, must print the same
   two lists of rules, with every condition written out.
4. X's compiled engine judges random posts at both levels, with separate failed lookups.
   Whatever TimelineHome withholds, TimelineHomeRecommendations must withhold. The two
   exceptions proved in TimelineRules.lean must show up.
5. Both hydrators run in Lean from their text, and compiled, on random batches. The calls
   they make, every result and every candidate afterwards must be the same.
6. Edits to the rules and to the hydrators are applied to both sides. Both must still
   agree, and the result must differ from the published one, so no theorem that states the
   published result can hold for the edited text.

It compiles the modules that the parsed code needs, not Levels.lean, Hydrators.lean or
TimelineRules.lean. VerifyAll.py compiles those and reads their axioms.
The stand-ins for unpublished crates come from checks/Visibility.py and
checks/VisibilityFlow.py. Work happens in a temporary folder.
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
import Visibility as rules_crate
import VisibilityFlow as flow_crate

ROOT = Path(__file__).resolve().parent.parent
SEED = 706805
POSTS, BATCHES = 3000, 240
SOURCE = "TimelineProof/Source.lean"
RULES = "visibility-filtering/rules/"
LEVELS, AUTHOR, TWEET, SEARCH = (RULES + f"{n}.rs" for n in ("levels", "author_rules", "tweet_rules", "search_rules"))
CONDITIONS, SPEC = RULES + "rule_spec/conditions.rs", RULES + "safety_level.rs"
FOR_YOU = "home-mixer/candidate_hydrators/vf_candidate_hydrator.rs"
FOLLOWING = "home-mixer/candidate_hydrators/vf_following_candidate_hydrator.rs"
FILTER = "home-mixer/filters/vf_filter.rs"
DIGESTS = rules_crate.DIGESTS | flow_crate.DIGESTS
# Modules in an order that satisfies their imports. The two groups do not need each other.
LANES = (["Bridge/Syntax", "TimelineProof/Syntax", SOURCE.removesuffix(".lean")],
         ["Visibility", "Filters", "FilterComposition", "VisibilityFlow", "TimelineProof/Attr"])
THEN = ["TimelineProof/Semantics", "TimelineProof/Rules", "TimelineProof/Hydrate"]

# The name in TimelineProof.Src, the text, its replacement. The text occurs once in the item.
RULE_EDITS = [
    ("timelineHomeRecommendations", "        VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS,\n", "", "broken"),
    ("timelineHomeRecommendations", "        FOSNR_DROPS,\n", "", "broken"),
    ("ageGatingDrops", "&SENSITIVE_VIEWER_UNDERAGE_DROP_MEDIA_LABEL,", "", "kept"),
    ("timelineHome", "HOME_BLURS", "OON_POST_DROPS", "kept"),
    ("suspendedAuthorDrop", "NonAuthors", "Everyone", "kept"),
    ("viewerBlocksAuthorDrop", "!ViewerLoggedOut, ViewerBlocksAuthor", "!ViewerLoggedOut, !ViewerBlocksAuthor", "kept"),
    ("spamDropUndesirable", "SafetyLabelType::SPAM", "SafetyLabelType::PDNA", "kept"),
    ("isNsfwFlagged", "any!", "all!", "kept"),
    ("spec", "levels::TIMELINE_HOME_RECOMMENDATIONS", "levels::TIMELINE_HOME", "kept"),
]
FLOW_EDITS = [
    ("hydrate", "TimelineHomeRecommendations,", "TimelineHome,"),
    ("hydrate", "unwrap_or(false)", "unwrap_or(true)"),
    ("hydrate", "in_network_ids.push(retweeted_id)", "oon_ids.push(retweeted_id)"),
    ("hydrate", "oon_ids.push(quoted_id)", "in_network_ids.push(quoted_id)"),
    ("hydrate", "let mut all_results = oon_result;\n        all_results.extend(in_network_result);",
     "let mut all_results = in_network_result;\n        all_results.extend(oon_result);"),
    ("hydrate", "        oon_ids.dedup();\n", ""),
    ("hydrate", "&self.strato_vf_client", "&self.xai_vf_client"),
    ("fetchVfResults", "if tweet_ids.is_empty() {\n            return HashMap::new();\n        }", ""),
    ("shouldDropAncillary", "candidate.tombstone_ancestor_ids.contains", "candidate.ancestors.contains"),
    ("shouldDropAncillary", "= candidate.quoted_tweet_id", "= candidate.retweeted_tweet_id"),
    ("visibilityFields", "visibility.to_visibility_reason()", "None"),
    ("update", "        candidate.visibility_action = hydrated.visibility_action;\n", ""),
    ("followingFetch", "return None;", "return Some(Visibility { action: None, reason: None, drop_ancillary_posts: false });"),
    ("followingFetch", "post_ids.push(reposted_post_id);", ""),
    ("followingApply", "Some(visibility.drop_ancillary_posts)", "None"),
    ("shouldDropAction", "Action::Drop(_) | Action::Tombstone | Action::NotEvaluated => true", "Action::Drop(_) | Action::Tombstone => true, Action::NotEvaluated => false"),
]
# Text that the parser must refuse instead of guessing.
REFUSED = [
    ("suspendedAuthorDrop", "all![", "every!["),
    ("hydrate", "join(in_network_future, oon_future).await", "tokio::join!(in_network_future, oon_future)"),
    ("hydrate", "for candidate in candidates {", "while let Some(candidate) = it.next() {"),
    # Rust that the evaluator would run and get wrong: see `faithful` in TimelineProof/Syntax.lean.
    ("update", "candidate.visibility_action = hydrated.visibility_action;",
     "let other = candidate; other.visibility_action = hydrated.visibility_action;"),
    ("update", "candidate.visibility_action = hydrated.visibility_action;", "reset(candidate);"),
    ("followingApply", "for (candidate, visibility) in candidates.iter_mut().zip(visibility) {",
     "for candidate in candidates { candidate.visibility_action = None; }\n        for (candidate, visibility) in candidates.iter_mut().zip(visibility) {"),
    ("followingFetch", "Result<Vec<Option<Visibility>>, String>", "Result<HashSet<Option<Visibility>>, String>"),
    ("lists", "self.user.concat()", "self.user.iter().copied().collect()"),
    ("hydrate", "let user_id = query.user_id;", "let join = query.user_id;"),
    ("userLeaf", "    IsSourceTweet,", "    #[cfg(test)]\n    IsSourceTweet,"),
]
# Text that parses and must have no value: a future used without `.await`, and patterns that name the
# enum in another way than the value does.
STUCK = [
    ("hydrate", "join(in_network_future, oon_future).await", "join(in_network_future, oon_future)"),
    ("shouldDropAction", "Action::Allow | Action::Interstitial", "Self::Allow | Self::Interstitial"),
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
    for m in re.finditer(r'^/-! ### `([^`]+)` -/$|^(?:rust|timeline)_item (\w+) r(#+)"(.*?)"\3$', lean, re.M | re.S):
        if m[1]:
            path = m[1]
        else:
            need(m[2] not in out, f"{SOURCE} has two items {m[2]}")
            out[m[2]] = path, m[4]
    count = len(re.findall(r"^(?:rust|timeline)_item ", lean, re.M))
    need(count == len(out) and count, f"{SOURCE}: read {len(out)} of {count} items")
    return out


def text_problems(items, src):
    """What makes the embedded items differ from the upstream files."""
    bad = [f"{name} is not in {path} once" for name, (path, text) in items.items() if src[path].count(text) != 1]
    whole = {}
    for path in (LEVELS, AUTHOR, TWEET, SEARCH, CONDITIONS, RULES + "rule_spec/rule.rs"):
        for m in re.finditer(r"^(?:pub(?:\([\w: ]+\))? )?(?:const|static) (\w+):", src[path], re.M):
            whole.setdefault(m[1], []).append(path)
    ours = {re.match(r"const (\w+):", text)[1]: (path, text) for path, text in items.values() if re.match(r"const \w+:", text)}
    # Follow names from the two levels. A name that some rule file defines must be embedded from there.
    todo, seen = ["TIMELINE_HOME", "TIMELINE_HOME_RECOMMENDATIONS"], set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if whole.get(name) != [ours.get(name, (None,))[0]]:
            bad.append(f"{name} is defined in {whole.get(name)} and embedded from {ours.get(name, (None,))[0]}")
            continue
        todo += [x for x in re.findall(r"(?<!::)\b[A-Z][A-Z0-9_]+\b", ours[name][1].split("=", 1)[1]) if x in whole]
    extra = set(ours) - seen - {"NON_AUTHORS", "NON_FOLLOWERS"}
    return bad + [f"{name} is embedded but not reached" for name in sorted(extra)]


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
    # What the evaluator takes as given about names and macros.
    flat = lambda path: " ".join(src[path].split())
    for path, part in [
        (RULES + "rule_spec/rule.rs", "macro_rules! all { ($($operand:tt)*) => { const { $crate::rules::rule_spec::rule::RuleCond::All( "
         "&$crate::rules::rule_spec::rule::conds!(@ [] $($operand)*), ) } }; }"),
        (RULES + "rule_spec/rule.rs", "macro_rules! any { ($($operand:tt)*) => { const { $crate::rules::rule_spec::rule::RuleCond::Any( "
         "&$crate::rules::rule_spec::rule::conds!(@ [] $($operand)*), ) } }; }"),
        (RULES + "rule_spec/rule.rs", "macro_rules! conds { (@ [$($done:expr),*]) => { [$($done),*] }; "
         "(@ [$($done:expr),*] ! $operand:expr $(, $($rest:tt)*)?) => { $crate::rules::rule_spec::rule::conds!( "
         "@ [$($done,)* $crate::rules::rule_spec::rule::RuleCond::Not(&$operand.leaf())] $($($rest)*)? ) }; "
         "(@ [$($done:expr),*] $operand:expr $(, $($rest:tt)*)?) => { "
         "$crate::rules::rule_spec::rule::conds!(@ [$($done,)* $operand.leaf()] $($($rest)*)?) }; }"),
        (LEVELS, "use crate::rules::author_rules::*;"), (LEVELS, "use crate::rules::tweet_rules::*;"),
        (AUTHOR, "use crate::rules::rule_spec::leaves::*;"), (TWEET, "use crate::rules::rule_spec::leaves::*;"),
        (TWEET, "use crate::rules::rule_spec::conditions::*;"), (CONDITIONS, "use super::leaves::*;"),
        (FOR_YOU, "use xai_visibility_filtering::vf_client::SafetyLevel::{TimelineHome, TimelineHomeRecommendations};"),
        (FOR_YOU, "impl Hydrator<ScoredPostsQuery, PostCandidate> for VFCandidateHydrator { async fn hydrate( &self,"),
        (FOR_YOU, "impl VFCandidateHydrator { pub async fn new("), (FOR_YOU, "use std::collections::HashMap;"),
        (FOR_YOU, "use crate::params::EnableXaiVfClient;"),
        (FOLLOWING, "impl TwoPhaseHydrator<ScoredPostsQuery, PostCandidate> for VFFollowingCandidateHydrator {"),
        (FILTER, "use xai_visibility_filtering::models::Action;"),
        (LEVELS, "pub(crate) struct LevelLists { pub(super) user: Vec<&'static UserRule>, pub(super) post: Vec<PostRow>, }"),
        ("visibility-filtering/ingress.rs", "Rpc::FilterTweets => ( RetweetMerge::Unmerged,"),
        (FOR_YOU, "use futures::future::join;"), (FOR_YOU, "use crate::filters::vf_filter::should_drop_action;"),
        (FOLLOWING, "use xai_visibility_filtering::vf_client::SafetyLevel::TimelineHome;"),
        (FOLLOWING, "use crate::candidate_hydrators::vf_candidate_hydrator::{should_drop_ancillary, visibility_fields};"),
    ]:
        need(part in flat(path), f"{path} no longer has {part!r}")
    return items


def edited(items, name, old, new):
    path, text = items[name]
    need(text.count(old) == 1, f"{name} has {text.count(old)} copies of {old!r}")
    return path, text, text.replace(old, new)


# --- Rust: the rules ----------------------------------------------------------------

PROBE = r"""
fn lists(home: bool) -> crate::rules::levels::LevelLists {
    (if home { SafetyLevel::TimelineHome } else { SafetyLevel::TimelineHomeRecommendations }).spec().rules().lists()
}
pub(crate) fn policy(home: bool) -> PostPolicy { wired(&lists(home)) }
pub(crate) fn listed(home: bool) -> Vec<String> {
    let all = lists(home);
    all.user.iter().map(|r| format!("{r:?}")).chain(all.post.iter().map(|row|
        format!("PostRow {{ rule: {:?}, experiment: {} }}", row.rule, if row.experiment.is_some() { "Some" } else { "None" }))).collect()
}
"""
RULE_MAIN = r"""
fn withheld(e: &Evaluation) -> bool { matches!(e.verdict(), Verdict::Withheld(_)) }
fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut lines = input.lines().map(|l| l.split(' ').map(|x| x.parse::<u64>().unwrap()).collect::<Vec<_>>());
    let ids = lines.next().unwrap();
    for home in [true, false] { println!("level {home}"); for r in probe::listed(home) { println!("{r}"); } }
    let (home, other) = (probe::policy(true), probe::policy(false));
    let every = Hydrator::VARIANTS.iter().fold(Hydrators::empty(), |s, &h| s.with(h));
    let mut n = [0u32; 9];
    let mut before: Option<[Evaluation; 3]> = None;
    for line in lines {
        let mut c = Case { left: line.iter(), percent: 0, calm: false, ids: &ids };
        c.calm = c.pick(2) == 0;
        let viewer = c.viewer();
        let lists = c.lists();
        let (author, edges, post) = (c.author(), c.edges(), c.post());
        let placement = [Placement::Standalone, Placement::InnerQuoted { outer: TweetId(9) }, Placement::RetweetSource][c.at(3)];
        let mut nodes = || if c.pick(2) == 0 { Hydrators::empty() } else { c.nodes() };
        let (f, g) = (nodes(), nodes());
        let with = |edges: EdgeSet, failed| PostCandidate { author: author.clone(), edges, post: post.clone(), failed };
        let judge = |p: &PostPolicy, x: &PostCandidate| p.judge_post(&viewer, &lists, x, placement);
        let (h, o, same) = (judge(&home, &with(edges, f)), judge(&other, &with(edges, g)), judge(&other, &with(edges, f)));
        let user = |p: &PostPolicy, failed| p.judge_user(&viewer, &lists, &UserCandidate { user: author.clone(), edges, quote: None, failed }, placement);
        n[0] += withheld(&h) as u32;
        n[1] += withheld(&o) as u32;
        n[2] += (withheld(&h) && !(withheld(&o) && withheld(&same))) as u32;
        n[3] += (withheld(&h) && !withheld(&judge(&other, &with(EdgeSet::default(), every)))) as u32;
        n[4] += withheld(&user(&home, f)) as u32;
        n[5] += (withheld(&user(&home, f)) && !withheld(&user(&other, g))) as u32;
        // A repost of the post before this one.
        if let Some([bh, bo, bs]) = &before {
            let merge = |own: &Evaluation, source: &Evaluation| withheld(&retweet::merge_source(
                retweet::PostEvaluation { evaluation: own.clone(), source_tweet_id: Some(TweetId(7)) }, &HashMap::from([(TweetId(7), source.clone())])).0.evaluation);
            let m = merge(&h, bh);
            n[6] += (m && !withheld(&h)) as u32;
            n[7] += (m && !merge(&same, bs)) as u32;
            n[8] += (m && !merge(&o, bo)) as u32;
        }
        before = Some([h, o, same]);
    }
    println!("counts {}", n.map(|x| x.to_string()).join(" "));
}
"""


def build_rules(folder, texts):
    files = rules_crate.crate(texts)
    files["rules/probe.rs"] += PROBE
    files["main.rs"] = files["main.rs"][:files["main.rs"].index("\nfn main() {")] + RULE_MAIN
    for name, text in files.items():
        (folder / name).parent.mkdir(parents=True, exist_ok=True)
        (folder / name).write_text(text)
    run(["rustc", "--edition", "2024", "-o", folder / "program", folder / "main.rs"])
    return folder / "program"


def read_rules(out):
    """The two lists and the counts from one run."""
    lines = out.splitlines()
    second = lines.index("level false")
    return lines[1:second], lines[second + 1:-1], [int(x) for x in lines[-1].split()[1:]]


# --- Rust: the hydrators ------------------------------------------------------------

FLOW_MAIN = r"""
use std::{cell::RefCell, collections::HashMap, io::Read, pin::Pin, rc::Rc, sync::Arc};
use xai_visibility_filtering::{models::*, vf_client::*};
use models::{candidate::PostCandidate, query::*};
use xai_candidate_pipeline::hydrator::*;
use xai_twittercontext_proto::TwitterContextViewer;

/// Answers from a script and writes down each call.
struct Recorder { name: &'static str, seed: u64, log: Rc<RefCell<Vec<String>>> }
unsafe impl Send for Recorder {}
unsafe impl Sync for Recorder {}
impl VfClient for Recorder {
    fn get_result(&self, ids: Vec<u64>, level: SafetyLevel, user: u64, context: Option<TwitterContextViewer>)
        -> Pin<Box<dyn Future<Output = HashMap<u64, anyhow::Result<TweetVisibility>>> + '_>> {
        self.log.borrow_mut().push(format!("get_result({}, {ids:?}, {level:?}, {user}, {context:?})", self.name));
        let l = match level { SafetyLevel::TimelineHome => 1, SafetyLevel::TimelineHomeRecommendations => 2, _ => 3 } + if self.name == "Strato" { 10 } else { 0 };
        let down = h(self.seed, l, 0, 0) % 6 == 0;
        // One post more than asked for, so that an answer can come from the wrong call.
        let more = h(self.seed, l, 0, 1) % 12;
        let mut out = HashMap::new();
        for i in ids.into_iter().chain([more]) {
            let n = h(self.seed, l, 1, i);
            let action = || match n % 7 { 0 => Action::NotEvaluated, 1 => Action::Allow, 2 => Action::Drop(DropReason {}), 3 => Action::Interstitial,
                4 => Action::Downrank, 5 => Action::Tombstone, _ => Action::Avoid };
            let reason = match n / 7 % 3 { 0 => None, 1 => Some(FilteredReason::ContainNsfwMedia), _ => Some(FilteredReason::SafetyResult(SafetyResult { reason: None, action: action() })) };
            match n / 21 % 5 {
                0 => { out.remove(&i); }
                _ if down || n / 21 % 5 == 1 => { out.insert(i, Err(anyhow::Error(format!("e{l}-{i}")))); }
                _ => { out.insert(i, Ok(TweetVisibility { action: action(), reason })); }
            }
        }
        Box::pin(std::future::ready(out))
    }
}
fn row(c: &PostCandidate) -> String {
    format!("[{}, {:?}, {:?}, {:?}, {:?}, {:?}, {:?}, {:?}, {:?}]", c.tweet_id, c.in_network, c.ancestors, c.tombstone_ancestor_ids, c.quoted_tweet_id,
        c.retweeted_tweet_id, c.visibility_action, c.visibility_reason, c.drop_ancillary_posts)
}
fn rows(cs: &[PostCandidate]) -> String { cs.iter().map(row).collect::<Vec<_>>().join(" ") }
struct In(std::vec::IntoIter<u64>);
impl In {
    fn n(&mut self) -> u64 { self.0.next().unwrap() }
    fn list(&mut self) -> Vec<u64> { let n = self.n(); (0..n).map(|_| self.n()).collect() }
    fn opt(&mut self) -> Option<u64> { Some(self.n()).filter(|&n| n != 0) }
}
fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    for a in [Action::NotEvaluated, Action::Allow, Action::Drop(DropReason {}), Action::Interstitial, Action::Downrank, Action::Tombstone, Action::Avoid] {
        println!("{a:?} {}", filters::vf_filter::should_drop_action(&a));
    }
    for line in text.lines() {
        let mut i = In(line.split(' ').map(|t| t.parse().unwrap()).collect::<Vec<u64>>().into_iter());
        let (seed, user, xai, n) = (i.n(), i.n(), i.n() == 1, i.n());
        let cs: Vec<PostCandidate> = (0..n).map(|_| { let tweet_id = i.n(); PostCandidate {
            tweet_id, in_network: [Some(false), Some(true), None][i.n() as usize], ancestors: i.list(), tombstone_ancestor_ids: i.list(),
            quoted_tweet_id: i.opt(), retweeted_tweet_id: i.opt(), visibility_action: Some(Action::Avoid).filter(|_| tweet_id % 2 == 0),
            visibility_reason: None, drop_ancillary_posts: Some(true).filter(|_| tweet_id % 3 == 0) } }).collect();
        let q = ScoredPostsQuery { user_id: user, params: Params(xai) };
        let log = Rc::new(RefCell::new(vec![]));
        let client = |name| -> Arc<dyn VfClient + Send + Sync> { Arc::new(Recorder { name, seed, log: log.clone() }) };
        let calls = || { let mut l = log.take(); l.sort(); l.join(" ") };
        let hy = block_on(candidate_hydrators::vf_candidate_hydrator::VFCandidateHydrator::new(client("Strato"), client("Xai")));
        let out = block_on(hy.hydrate(&q, &cs));
        println!("for-you calls {}", calls());
        println!("for-you out {}", out.iter().map(|o| match o { Ok(c) => format!("Ok({})", row(c)), Err(e) => format!("Err({e:?})") }).collect::<Vec<_>>().join(" "));
        let mut after = cs.clone();
        for (c, o) in after.iter_mut().zip(out) { if let Ok(o) = o { hy.update(c, o); } }
        println!("for-you after {}", rows(&after));
        let hy = candidate_hydrators::vf_following_candidate_hydrator::VFFollowingCandidateHydrator::new(client("Strato"), client("Xai"));
        let out = block_on(hy.fetch(&q, &cs));
        println!("following calls {}", calls());
        println!("following out {out:?}");
        let mut after = cs.clone();
        hy.apply(&q, &mut after, out.unwrap());
        println!("following after {}", rows(&after));
    }
}
"""


def build_flow(folder, src):
    text = flow_crate.rust(src).removesuffix(flow_crate.DRIVER)
    for old, new in [
        ("pub struct Params;", "pub struct Params(pub bool);"),
        ("fn get(&self, _: crate::params::EnableXaiVfClient) -> bool { true }", "fn get(&self, _: crate::params::EnableXaiVfClient) -> bool { self.0 }"),
        ("    #[derive(Clone)]\n    pub struct TwitterContextViewer", "    #[derive(Clone, Debug)]\n    pub struct TwitterContextViewer"),
        ("pub struct Visibility {", "#[derive(Debug)]\npub struct Visibility {"),
    ]:
        need(text.count(old) == 1, f"the stand-ins have {text.count(old)} copies of {old!r}")
        text = text.replace(old, new)
    folder.mkdir(parents=True)
    (folder / "main.rs").write_text(text + FLOW_MAIN)
    run(["rustc", "--edition", "2024", "-o", folder / "program", folder / "main.rs"])
    return folder / "program"


def batches():
    """Small IDs, so that a batch often names one post in several roles."""
    r = random.Random(SEED)
    some = lambda n: [r.randrange(1, 12) for _ in range(r.randrange(n))]
    lines = [[1, 9, 1, 0], [2, 9, 0, 0]]
    while len(lines) < BATCHES:
        n = r.choice([1, 1, 2, 3, 4, 8])
        line = [r.randrange(1 << 20), r.choice([9, 1 << 40]), r.randrange(4) and 1, n]
        for _ in range(n):
            above = some(4)
            gone = [i for i in above if r.randrange(3) == 0] + some(2)
            line += [r.randrange(1, 12), r.randrange(3), len(above), *above, len(gone), *gone,
                     r.choice([0, r.randrange(1, 12)]), r.choice([0, 0, r.randrange(1, 12)])]
        lines.append(line)
    return "\n".join(" ".join(map(str, line)) for line in lines) + "\n"


# --- Lean ---------------------------------------------------------------------------

RUNNER = r"""
import Lean.Data.Json
import TimelineProof.Rules
import TimelineProof.Hydrate
open TimelineProof
open Bridge (Rs)
open Visibility (Act)

/-- A value as Rust's derived `Debug` prints it. -/
partial def dbg : Val → String
  | .nat n => toString n
  | .bool b => toString b
  | .str s => s.quote
  | .list vs => "[" ++ ", ".intercalate (vs.map dbg) ++ "]"
  | .tup vs => "(" ++ ", ".intercalate (vs.map dbg) ++ ")"
  | .map _ => "map"
  | .ctor n vs => (n.splitOn "::").getLast! ++ if vs.isEmpty then "" else "(" ++ ", ".intercalate (vs.map dbg) ++ ")"
  | .struct n fs => n ++ if fs.isEmpty then "" else " { " ++ ", ".intercalate (fs.map fun (k, v) => k ++ ": " ++ dbg v) ++ " }"
  | .fut .. => "future"

/-! The published items, some of them replaced. -/
abbrev Edits := List (String × Rs)
def Edits.of (e : Edits) (name : String) (r : Rs) : Rs := (e.lookup name).getD r
partial def nameOf : Rs → String
  | .const n .. | .fn n .. => n
  | .init _ f => nameOf f
  | _ => ""

def lists (e : Edits) (l : String) : Option Val := do
  let new := e.map fun p => (nameOf p.2, p.2)
  let G ← link ruleCtx <| (Src.conditions ++ Src.authorRules ++ Src.tweetRules ++ Src.levelRules).map
    fun r => (new.lookup (nameOf r)).getD r
  let s ← fnOf (levelCtx G) (e.of "spec" Src.spec) [.ctor l []]
  fnOf (levelCtx G) Src.lists [← specRules s]

deriving instance Repr for Visibility.Cond, Visibility.Rule
def show_ (p : Visibility.PostRules) : String := reprStr (p.user, p.post)
def printRules (e : Edits) : IO Unit := do
  for (l, h) in [("SafetyLevel::TimelineHome", true), ("SafetyLevel::TimelineHomeRecommendations", false)] do
    IO.println s!"level {h}"
    match lists e l with
    | some v@(.struct _ [("user", .list us), ("post", .list ps)]) =>
      for r in us ++ ps do IO.println (dbg r)
      -- The tables that the theorems name are what this decodes to, for the published text and no other.
      let table := show_ (if h then Visibility.TIMELINE_HOME else Visibility.TIMELINE_HOME_RECOMMENDATIONS)
      IO.println s!"table {(decodeRules v).any (show_ · == table)}"
      if e.isEmpty then IO.println s!"level {(level l).any (show_ · == table)}"
    | _ => IO.println "stuck"

def ctx (e : Edits) (W : World) : Ctx :=
  let base := baseCtx W
  let drops := fnOf base (e.of "shouldDropAction" Src.shouldDropAction)
  { base with
    fns := [("Self::fetch_vf_results", asyncOf base (e.of "fetchVfResults" Src.fetchVfResults)),
      ("should_drop_ancillary", fnOf { base with fns := [("should_drop_action", drops)] } (e.of "shouldDropAncillary" Src.shouldDropAncillary)),
      ("visibility_fields", fnOf base (e.of "visibilityFields" Src.visibilityFields))] }

def h (a b c d : Nat) : Nat :=
  let m := 2147483647
  let x := (a * 7919 + b * 104729 + c * 1299709 + d * 15485863 + 12345) % m
  let x := (x * x + 7) % m
  (x * x + 11) % m / 7
def acts : Array Act := #[.NotEvaluated, .Allow, .Drop, .Interstitial, .Downrank, .Tombstone, .Avoid]
def safety (a : Val) : Val := .ctor "SafetyResult" [.struct "SafetyResult" [("reason", .none), ("action", a)]]
def ask (seed : Nat) (client : Val) (is : List Nat) (level : String) (_ : Nat) (_ : Val) : TimelineProof.Reply := Id.run do
  let l := (if level = "SafetyLevel::TimelineHome" then 1 else if level = "SafetyLevel::TimelineHomeRecommendations" then 2 else 3) +
    (if dbg client = "Strato" then 10 else 0)
  let down := h seed l 0 0 % 6 == 0
  let mut out := []
  for i in is ++ [h seed l 0 1 % 12] do
    let n := h seed l 1 i
    let a := acts.getD (n % 7) .Avoid
    let reason := match n / 7 % 3 with | 0 => Val.none | 1 => .some (.ctor "ContainNsfwMedia" []) | _ => .some (safety (encAct a))
    out := out.filter (·.1 != i)
    if n / 21 % 5 == 0 then continue
    out := (i, if down || n / 21 % 5 == 1 then .err (.str s!"e{l}-{i}") else .ok a reason) :: out
  return out
/-- `to_visibility_reason`, which the theorems leave open. -/
def reason : Val → Val
  | .struct _ [("action", a), ("reason", r)] => match r, dbg a with
    | .ctor "Some" [.ctor "SafetyResult" _], _ => r
    | _, "Allow" => .none
    | _, "Interstitial" => .some (safety a)
    | .ctor "Some" _, _ => r
    | _, _ => .some (.ctor "UnspecifiedReason" [])
  | _ => .none
def FIELDS := ["tweet_id", "in_network", "ancestors", "tombstone_ancestor_ids", "quoted_tweet_id", "retweeted_tweet_id",
  "visibility_action", "visibility_reason", "drop_ancillary_posts"]
def world (seed : Nat) : World where
  ask := ask seed
  viewer _ := .some (.struct "TwitterContextViewer" [("request_country_code", .str "US")])
  reason := reason
  text := id
  blank := [("tweet_id", .nat 0), ("in_network", .none), ("ancestors", .list []), ("tombstone_ancestor_ids", .list []),
    ("quoted_tweet_id", .none), ("retweeted_tweet_id", .none)]
def row : Val → String
  | .struct "PostCandidate" fs => dbg (.list (FIELDS.map fun f => (fs.lookup f).getD (.str "missing")))
  | _ => "stuck"
def rows (vs : List Val) : String := " ".intercalate (vs.map row)

abbrev In := StateM (List Nat)
def next : In Nat := modifyGet fun s => (s.headD 0, s.tail)
def many {α} (p : In α) : In (List α) := do (List.range (← next)).mapM fun _ => p
def opt : In (Option Nat) := do let n ← next; return if n = 0 then none else some n
def cand : In Cand := do
  let i ← next
  return { id := i, inNetwork := #[some false, some true, none][← next]!, ancestors := ← many next, tombstones := ← many next,
           quoted := ← opt, retweeted := ← opt,
           rest := [("visibility_action", if i % 2 = 0 then .some (encAct .Avoid) else .none), ("visibility_reason", .none),
             ("drop_ancillary_posts", if i % 3 = 0 then .some (.bool true) else .none)] }

def batch (e : Edits) (line : List Nat) : List String :=
  let ((seed, user, xai, cs), _) := (do return (← next, ← next, (← next) == 1, ← many cand) : In _).run line
  let e : Edits := e
  let G := ctx e (world seed)
  let self := selfV (.ctor "Strato" []) (.ctor "Xai" [])
  let q := queryV user xai [] []
  let vs := cs.map Cand.enc
  let calls (l : List Val) := " ".intercalate ((l.map dbg).mergeSort (· ≤ ·))
  let forYou := match asyncOf G (e.of "hydrate" Src.hydrate) [self, q, .list vs] with
    | some (.fut (.list out) log) =>
      let one : Val → String | .ctor "Ok" [c] => s!"Ok({row c})" | v => dbg v
      let new := (vs.zip out).map fun
        | (c, .ctor "Ok" [x]) => ((run G (e.of "update" Src.update) [self, c, x]).bind (·.2.2.lookup "candidate")).getD .none
        | (c, _) => c
      [s!"for-you calls {calls log}", s!"for-you out {" ".intercalate (out.map one)}", s!"for-you after {rows new}"]
    | _ => ["stuck"]
  let following := match asyncOf G (e.of "followingFetch" Src.followingFetch) [self, q, .list vs] with
    | some (.fut v@(.ctor "Ok" [out]) log) =>
      let new := match (run G (e.of "followingApply" Src.followingApply) [self, q, .list vs, out]).bind (·.2.2.lookup "candidates") with
        | some (.list new) => rows new
        | _ => "stuck"
      [s!"following calls {calls log}", s!"following out {dbg v}", s!"following after {new}"]
    | _ => ["stuck"]
  forYou ++ following

def main (args : List String) : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile args.head!))
  let get {α} [Lean.FromJson α] (k : String) : IO α := IO.ofExcept (j.getObjValAs? α k)
  let edits (k : String) : IO (List Edits) := do
    let raw : List (String × String) ← get k
    raw.mapM fun (n, t) => match parseItem t with
      | some r => return [(n, r)]
      | none => throw (IO.userError s!"the parser refuses the edited {n}")
  for (n, t) in (← get "refused" : List (String × String)) do
    IO.println s!"refused {n} {(parseItem t).isNone}"
  for e in ← edits "stuck" do
    let G := ctx e (world 0)
    let cand : Cand := { id := 1, inNetwork := some true }
    let v := if e.any (·.1 == "hydrate") then asyncOf G (e.of "hydrate" Src.hydrate) [selfV .none .none, queryV 1 true [] [], .list [cand.enc]]
      else fnOf G (e.of "shouldDropAction" Src.shouldDropAction) [encAct .Allow]
    IO.println s!"stuck {(e.map (·.1))} {v.isNone}"
  for e in [] :: (← edits "rules") do
    IO.println "run rules"; printRules e
  let lines := ((← get "batches" : String).splitOn "\n").filter (· != "") |>.map fun l => (l.splitOn " ").map String.toNat!
  for e in [] :: (← edits "flow") do
    IO.println "run flow"
    for a in acts do
      IO.println s!"{dbg (encAct a)} {((fnOf (baseCtx (world 0)) (Edits.of e "shouldDropAction" Src.shouldDropAction) [encAct a]).map dbg).getD "stuck"}"
    for l in lines do for r in batch e l do IO.println r
"""


def build_lean(work, pool):
    path = {"LEAN_PATH": work, "LEAN_NUM_THREADS": 1}

    def compile_(names):
        for name in names:
            (work / name).parent.mkdir(exist_ok=True)
            (work / f"{name}.lean").write_text((ROOT / f"{name}.lean").read_text())
            run(["lean", "-DwarningAsError=true", "-R", work, "-o", work / f"{name}.olean", work / f"{name}.lean"], **path)
    list(pool.map(compile_, LANES))
    compile_(THEN)
    (work / "Runner.lean").write_text(RUNNER)
    return lambda file: run(["lean", "--run", work / "Runner.lean", file], **path)


def differ(name, rust, lean):
    for n, (a, b) in enumerate(zip(rust, lean)):
        need(a == b, f"{name}, line {n + 1}\n  Rust {a[:900]}\n  Lean {b[:900]}")
    need(len(rust) == len(lean), f"{name}: {len(rust)} lines from Rust, {len(lean)} from Lean")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    root, src = Path(sys.argv[1]).resolve(), {}
    for path, digest in DIGESTS.items():
        data = (root / path).read_bytes()
        need(sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        src[path] = data.decode()
    print(f"{len(src)} upstream files match their pinned digests")
    items = check_text((ROOT / SOURCE).read_text(), src)
    print(f"{len(items)} embedded items are upstream text; {2 * len(items)} altered copies are rejected")

    posts, page = rules_crate.cases(POSTS, SEED), batches()
    rule_edits = [edited(items, *e[:3]) for e in RULE_EDITS]
    flow_edits = [edited(items, *e) for e in FLOW_EDITS]
    patched = lambda e: src if e is None else src | {e[0]: src[e[0]].replace(e[1], e[2])}
    with TemporaryDirectory(prefix="timeline-rules-") as temp, ThreadPoolExecutor(4) as pool:
        work = Path(temp)
        (work / "input.json").write_text(json.dumps({
            "rules": [[e[0], x[2]] for e, x in zip(RULE_EDITS, rule_edits)],
            "flow": [[e[0], x[2]] for e, x in zip(FLOW_EDITS, flow_edits)],
            "refused": [[e[0], edited(items, *e)[2]] for e in REFUSED],
            "stuck": [[e[0], edited(items, *e)[2]] for e in STUCK], "batches": page}))
        rust_rules = [pool.submit(lambda i, e: run([build_rules(work / f"rules{i}", patched(e))], posts), i, e)
                      for i, e in enumerate([None, *rule_edits])]
        rust_flow = [pool.submit(lambda i, e: run([build_flow(work / f"flow{i}", patched(e))], page), i, e)
                     for i, e in enumerate([None, *flow_edits])]
        rust_rules, rust_flow = ([f.result() for f in fs] for fs in (rust_rules, rust_flow))
        parts = re.split(r"^run (?:rules|flow)\n", build_lean(work, pool)(work / "input.json"), flags=re.M)

    refused, parts = parts[0].splitlines(), parts[1:]
    need(refused == [f"refused {e[0]} true" for e in REFUSED] + [f"stuck [{e[0]}] true" for e in STUCK],
         f"text that cannot be read was accepted or given a value: {refused}")
    lean_rules, lean_flow = parts[:len(rust_rules)], parts[len(rust_rules):]
    need(len(lean_flow) == len(rust_flow), "the Lean run is incomplete")

    published = None
    for i, (a, b) in enumerate(zip(rust_rules, lean_rules)):
        name = "the published rules" if i == 0 else f"rule edit {i} of {RULE_EDITS[i - 1][0]}"
        home, other, n = read_rules(a)
        lines = b.splitlines()
        tables = [x for x in lines if x.startswith("table ")]
        checked = [x for x in lines if x in ("level true", "level false")]
        differ(name, ["level true", *home, "level false", *other],
               [x for k, x in enumerate(lines) if not x.startswith("table ") and not (i == 0 and lines[k - 1].startswith("table "))])
        if i == 0:
            published = home, other
            need(tables == ["table true"] * 2 and checked == ["level true", "level true", "level false", "level true"], "the parsed levels are not the tables")
            need(n[2] == n[5] == n[7] == 0, f"compiled counterexamples to the inclusion: {n}")
            need(min(n[k] for k in (0, 1, 3, 4, 6, 8)) > 0 and n[1] > n[0], f"a case never came up: {n}")
            print(f"both levels: {len(home)} and {len(other)} rules, the same from rustc and from the parsed text")
            print(f"compiled engine, {POSTS:,} posts: home withholds {n[0]}, recommendations {n[1]}, none of the {n[0]} shown there")
            print(f"  lost edges in the second call show {n[3]} of them; author rules alone withhold {n[4]}, none lost")
            print(f"  {n[6]} reposts are withheld for their original: none lost with equal failures, {n[8]} with others")
        else:
            need((home, other) != published and "table false" in tables, f"{name} changed nothing")
            broken = n[2] > 0
            need(broken == (RULE_EDITS[i - 1][3] == "broken"), f"{name}: inclusion broken is {broken}")
    print(f"{len(RULE_EDITS)} edits to the rules: Lean and rustc agree, each differs from the published lists, "
          f"{sum(e[3] == 'broken' for e in RULE_EDITS)} break the inclusion")

    for i, (a, b) in enumerate(zip(rust_flow, lean_flow)):
        name = "the published hydrators" if i == 0 else f"hydrator edit {i} of {FLOW_EDITS[i - 1][0]}"
        differ(name, a.splitlines(), b.splitlines())
        need(i == 0 or a != rust_flow[0], f"{name} changed nothing")
    text = rust_flow[0]
    both = sum(len(set.intersection(*map(set, (re.findall(r"\d+", x) for x in re.findall(r"get_result\(\w+, \[([^\]]*)\]", line))))) > 0
               for line in text.splitlines() if line.startswith("for-you calls") and line.count("get_result") == 2)
    need(both > BATCHES // 8 and "Err(" in text and "Strato" in text and "Xai" in text, "the batches miss a case")
    print(f"{BATCHES} batches through both hydrators, {both} with a post asked for at both levels: "
          f"calls, results and written fields agree")
    print(f"{len(FLOW_EDITS)} edits to the hydrators: Lean and rustc agree, and each changes the result")
    print(f"the parser refuses {len(REFUSED)} edits that it or the evaluator cannot read, and {len(STUCK)} more have no value")
    print("PASS")


if __name__ == "__main__":
    main()
