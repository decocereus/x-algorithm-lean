#!/usr/bin/env python3
"""Check FilterComposition.lean and run it against the pinned pipeline runner.

    python3 -B checks/FilterComposition.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every upstream file read here has the pinned digest.
2. The scorers and late hydrators of three pipelines, their order, their trait
   and the modelled fields each one writes match the Lean component lists.
3. No Following pipeline loads the viewer's mute or block list. Both timeline
   levels of the visibility rules drop muted and blocked authors.
4. The Lean file compiles without warnings and uses only the standard axioms.
5. Upstream's execute_stages, score, run_hydrators and select run on random
   pools with scripted answers, and must return what Lean returns.

The rig from checks/Filters.py supplies the filters and the stand-ins for
crates that upstream does not publish. Here `async` and tracing attributes are
removed from the runner files by text, and services answer from a script.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import random
import re
import shutil
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Filters as rig
from Filters import KEPT, item, need, run

MODEL = rig.ROOT / "FilterComposition.lean"
SEED = 20261222
CASES = 170
DIGESTS = {
    "candidate-pipeline/hydrator.rs":
        "5eef7ea22d1c1a48a6818213663dca0d459064a1b3104762cb91b5da76331b2f",
    "candidate-pipeline/scorer.rs":
        "73b338f21634d09cc0247a788ffe96d675e1a385921eb6a8dbcb4961ac17e7a6",
    "candidate-pipeline/selector.rs":
        "a2a19a2f18b9fee5041f95ece674bf38c36ecea4dc8e46027630721fcd5b1b9e",
    "home-mixer/candidate_hydrators/ads_brand_safety_vf_hydrator.rs":
        "baf6cedf4dc9b8959c1f269eeb06df74c63e191b128774df77d422ca35d99f65",
    "home-mixer/candidate_hydrators/ai_trend_feedback_context_hydrator.rs":
        "85883658355dd7970c18ba6f9ee172e7058285cbef89b31f76a92464ed0c4b3d",
    "home-mixer/candidate_hydrators/ancestor_video_hydrator.rs":
        "afd83f9cfea3a7d4092407e18ee8db5b5f93a0dba9389654ba31099a3db3d8fb",
    "home-mixer/candidate_hydrators/following_blocked_by_hydrator.rs":
        "037d74ca34f8b6b0c8e50418da1f09a6974c9f36da40b6759651a38305bc5379",
    "home-mixer/candidate_hydrators/following_replied_users_hydrator.rs":
        "6af42c7584b1dd22256218d1329f7047af38a977da543f6ebdb4c2e2a31e5300",
    "home-mixer/candidate_hydrators/immersive_author_engagement_counts_hydrator.rs":
        "947bf7030641425d2826fb266fc51d1c28ee3839935d2536461fde90f2f1d6bd",
    "home-mixer/candidate_hydrators/immersive_post_engagement_counts_hydrator.rs":
        "b41796cb177f8c652062f69f09138fe9bd61c8334cd527019ad85cb75cc4452e",
    "home-mixer/candidate_hydrators/mutual_follow_jaccard_hydrator.rs":
        "8d2c4e2dfc36cc048516cf1c4531561ea7dbaa78c7c40a9253a61ef93614616a",
    "home-mixer/candidate_hydrators/topic_feedback_context_hydrator.rs":
        "be75d85ec40f8e926d425052fdd1f7838c92351436effb42278bc841b44b9105",
    "home-mixer/candidate_hydrators/tweet_type_metrics_hydrator.rs":
        "f707c581a1f3e58e54dd7f366faab334ac2fd7f3a9035cd92eb1501e774d4e1c",
    "home-mixer/candidate_hydrators/vf_candidate_hydrator.rs":
        "64a7e4fc8752c7470fa5c31e4df8b167da650a197812c7e04c25e2a4a4f52d92",
    "home-mixer/candidate_hydrators/vf_following_candidate_hydrator.rs":
        "b7c51fd758991319afef897c4e210b03cc5c08db86deba5b13bd6af78871d2b2",
    "home-mixer/candidate_hydrators/video_embedding_hydrator.rs":
        "724067a2c67d1d9029d04221bb06fbb2d16131410f604fec11a6a8fbecfe0a88",
    "home-mixer/candidate_hydrators/video_media_hydrator.rs":
        "69829149c46d2a2ce1c4c8653d64ac0c7b9c6931bbab65d38cea810512806f0c",
    "home-mixer/query_hydrators/blocked_user_ids_query_hydrator.rs":
        "29a47698f4eba7d1a89af5e637daa553f45dd21a23095008b82fc904d75d3b1d",
    "home-mixer/query_hydrators/muted_user_ids_query_hydrator.rs":
        "1aeb9866a0da1497458ceb14be7ba9b6b51d4b60203e69622f6587f59d7ef4a0",
    "home-mixer/scorers/immersive_video_scorer.rs":
        "d4725cb7365bfc9cce3b09ecc8e5f7ab0adbb270028b15aaed84382e030fc2af",
    "home-mixer/scorers/page_decode_rerank_scorer.rs":
        "a26bc847b390c4847a1a66a5858ca22c6985f5ea75c8f13d603a1ccb554b131f",
    "home-mixer/scorers/page_rl_exploration_scorer.rs":
        "08834e003dfc17164ec8418eaa8853bcd2f9aabe8bb07c158fb46d68cb1f6bc8",
    "home-mixer/scorers/phoenix_scores_ranking_scorer.rs":
        "b00a8011f7b72611fe2a96a833d7e62809ffb474dd5e8722627bf30178d56039",
    "home-mixer/scorers/vm_ranker.rs":
        "bbe55d2ef59fa7c6e4f18f2c3870dd7ee45900a57bcbe8e3e6636cc6fdc12359",
    "home-mixer/selectors/passthrough_selector.rs":
        "aa9264fc13b1b8c17b784fc53bf735fa146050144260648363f9e06b2afacb89",
    "home-mixer/selectors/top_k_score_selector.rs":
        "fa94e7289bb2ef56ac6b420dc3f560b914132949e94f5529e14bec4beddfd98a",
    "home-mixer/sources/following_night_owl_source.rs":
        "cb46b763372bfe06174f80d7384893ccb29f5c05c8cc7bed2105b5eac8b50f6b",
    "visibility-filtering/rules/author_rules.rs":
        "631ba2b5d2faa2efb50d97a51c08deb4950eadf4c03afb81241388602516e4b5",
    "visibility-filtering/rules/levels.rs":
        "f5a9958979a5806cf20926524d0545f723a219cdcb92a240184dc6c5570ce463",
}
PHOENIX = "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"
FOLLOWING = "home-mixer/candidate_pipeline/following_candidate_pipeline.rs"
REVERSE = "home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs"
SEEDS = "home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs"
LISTS = {"phoenixScorers": (PHOENIX, "scorers"), "phoenixLate": (PHOENIX, "post_selection_hydrators"),
         "reverseChronLate": (REVERSE, "post_selection_hydrators"), "phoenixScoresScorers": (SEEDS, "scorers")}


# ---------------------------------------------------------------- wiring

def code(text):
    return text.split("#[cfg(test)]")[0]


def components(src, path, field):
    """Component names of one stage, in order."""
    text = src[path]
    found = re.findall(rf"let {field}: Vec<Box<dyn (?:Scorer|Hydrator)<\w+, \w+>>> = vec!\[\n(.*?)\n        \];", text, re.S)
    need(len(found) == 1, f"{path}: {len(found)} lists named {field}")
    names = []
    for boxed, local in re.findall(r"^            (?:Box::new\(\s*(\w+)|(\w+),$)", found[0], re.M):
        if local:
            made = re.findall(rf"let {local} = Box::new\((\w+) ", text)
            need(len(made) == 1, f"{local} is built {len(made)} times")
            boxed = made[0]
        names.append(boxed)
    return names


def home(src, name):
    found = [t for p, t in src.items() if re.search(rf"pub struct {name}\b", t)]
    need(len(found) == 1, f"{name} is defined {len(found)} times")
    return code(found[0])


def check_wiring(src, model, upstream):
    body = model.split("def put :")[1].split("\n\n")[0]
    slots = {k: set(re.findall(r"(\w+) :=", arm)) for k, arm in
             re.findall(r"\| \.(\w+), .*? =>\s*(.*?)(?=\n  \||$)", body, re.S)}
    kinds, writes = {}, 0
    for name, (path, field) in LISTS.items():
        ours = model.split(f"def {name} : List Component := [")[1].split("]")[0]
        ours = re.findall(r'name := "(\w+)", slot := \.(\w+)(, strict := false)?', ours)
        theirs = components(src, path, field)
        need([n for n, _, _ in ours] == theirs, f"{name}: source runs {theirs}")
        for component, slot, loose in ours:
            text = home(src, component)
            trait = re.findall(rf"impl (\w+)<ScoredPostsQuery, PostCandidate> for {component}\b", text)
            trait = [t for t in trait if t != "CachedFetch"]
            need(len(trait) == 1 and trait[0] in ("Scorer", "Hydrator", "TwoPhaseHydrator"), f"{component}: {trait}")
            need((trait[0] == "TwoPhaseHydrator") == bool(loose), f"{component} is a {trait[0]}")
            need("fn update_all" not in text and "fn apply_output" not in text, f"{component} overrides its runner")
            need(not re.search(r"\bcandidate\.\w+\s*\.(push|extend|insert|clear|take|replace|get_or_insert)\w*\(", text),
                 f"{component} edits a field in place")
            wrote = set(re.findall(r"\bcandidate\.(\w+)\s*=[^=]", text))
            need(wrote, f"{component} writes nothing")
            kept = {KEPT[w] for w in wrote if w in KEPT}
            need(kept == slots[slot], f"{component} writes {kept}, slot {slot} is {slots[slot]}")
            writes += len(wrote)
            kinds[component] = (trait[0], slot)
    # Stages that this model takes to be empty.
    need("fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>] {\n        &[]" in src[REVERSE],
         "Following posts now have scorers")
    need("fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] {\n        &[]"
         in src[SEEDS], "Phoenix Scores now has late hydrators")
    for path, name in ((PHOENIX, "TopKScoreSelector"), (REVERSE, "PassthroughSelector"), (SEEDS, "PassthroughSelector")):
        need(f"selector: {name}," in src[path] and "fn finalize" not in src[path]
             and "fn result_size_for" not in src[path], f"{path} selector")
    config = src["home-mixer/params/config.rs"]
    need("TOP_K_CANDIDATES_TO_SELECT: usize = 50;" in config and "def topK : Nat := 50" in model, "cut")
    const = lambda n: int(re.search(rf"const {n}: usize = (\d+);", config)[1])
    size = const("FOLLOWING_MAX_RESULT_SIZE") - const("FOLLOWING_ADS_TOP_K")
    need("FOLLOWING_POST_FETCH_SIZE: usize = FOLLOWING_MAX_RESULT_SIZE - FOLLOWING_ADS_TOP_K;" in config
         and f"def followingFetchSize : Nat := {size}\n" in model, "Following size")
    need("const RESULT_SIZE: usize = 2800;" in src[SEEDS] and "def phoenixScoresSize : Nat := 2800" in model, "seed size")
    # No scorer and no hydrator outside these lists may run between the filters,
    # and scorers are read in order, so the lists above are the whole middle.

    # Who loads the viewer's own mutes and blocks.
    loaders = {"MutedUserIdsQueryHydrator", "BlockedUserIdsQueryHydrator"}
    outer = re.search(r"let query_hydrators: Vec<.*?> = vec!\[(.*?)\n        \];", src[FOLLOWING], re.S)[1]
    outer = re.findall(r"^            Box::new\(\s*(\w+)", outer, re.M)
    need(outer == ["ServedHistoryQueryHydrator", "PastRequestTimestampsQueryHydrator", "FollowedUserIdsQueryHydrator"],
         f"Following query hydrators {outer}")
    need("fn dependent_query_hydrators" not in src[FOLLOWING] + src[REVERSE], "Following dependent query hydrators")
    need("fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {\n        &[]" in src[REVERSE],
         "the inner Following pipeline now loads query fields")
    users, writers = set(), set()
    for p in (upstream / "home-mixer").rglob("*.rs"):
        text = code(p.read_text())
        rel = p.relative_to(upstream).as_posix()
        if p.name != "performance_tests.rs" and any(re.search(rf"\b{n}\b", text) for n in loaders):
            users.add(rel)
        if re.search(r"\.(muted|blocked)_user_ids\s*=[^=]|\.user_features\s*=[^=]", text):
            writers.add(rel)
    own = {f"home-mixer/query_hydrators/{n}_user_ids_query_hydrator.rs" for n in ("muted", "blocked")}
    need(users == own | {PHOENIX}, f"mute and block loaders are used in {users}")
    need(writers == own, f"mute and block lists are written in {writers}")
    fresh = item(src["home-mixer/models/query.rs"], "user_features: UserFeatures {")
    need(set(re.findall(r"^\s+(\w+)[,:]", fresh, re.M)) == {"muted_keywords", "follower_count"} and "..Default" in fresh,
         "a new query starts with other user features")
    source = src["home-mixer/sources/following_night_owl_source.rs"]
    need("posts.sort_by_key(|b| std::cmp::Reverse(b.tweet_id));" in source, "Following is no longer newest first")
    # Mutes and blocks that visibility applies instead. Read, not run.
    levels, rules = src["visibility-filtering/rules/levels.rs"], src["visibility-filtering/rules/author_rules.rs"]
    need("VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS: &[&UserRule] =\n    &[&VIEWER_BLOCKS_AUTHOR_DROP, &VIEWER_MUTES_AUTHOR_DROP];"
         in levels, "visibility no longer groups blocks and mutes")
    for kind in ("Blocks", "Mutes"):
        need(f"when: all![!ViewerLoggedOut, Viewer{kind}Author],\n    action: drop_post(DropAs::Viewer{kind}Author)," in rules,
             f"visibility rule for {kind}")
    for level in ("TIMELINE_HOME", "TIMELINE_HOME_RECOMMENDATIONS"):
        body = levels.split(f"const {level}: PostRules = ")[1].split("};")[0]
        need("VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS" in body.split("post: &[")[0], f"{level} skips mutes")
    for name, ask in (("VFCandidateHydrator", "in_network_ids.push(retweeted_id);"),
                      ("VFFollowingCandidateHydrator", ".get_result(post_ids, TimelineHome,")):
        need(ask in home(src, name), f"{name} asks visibility for other posts")
    print(f"Wiring: {len(kinds)} scorers and late hydrators in 4 lists match, with {writes} field writes. "
          "No Following pipeline loads account mutes or blocks. Visibility rules cover both.")
    return kinds


# ---------------------------------------------------------------- Rust

def plain(text):
    """Runner source without async and attribute macros."""
    text = code(text)
    text = re.sub(r"#\[async_trait\]|#\[xai_stats_macro::receive_stats\([^\n]*\)\]", "", text)
    text = re.sub(r"#\[tracing::instrument\(.*?\)\]", "", text, flags=re.S)
    text = text.replace("async fn", "fn")
    return re.sub(r"\s*\.await\b", "", text)


PIPELINE = r"""
pub mod util { pub fn short_type_name(full: &'static str) -> &'static str { full } }
pub mod pipeline_summary {
    use crate::candidate_pipeline::PipelineStage;
    macro_rules! quiet { ($t:ident) => { pub struct $t; impl $t {
        pub fn record_components(&self, _: usize, _: usize) {} pub fn finish(&self) {}
        pub fn finish_with_size(&self, _: usize) {} pub fn finish_with_input(&self, _: usize) {}
        pub fn finish_filters(&self, _: usize, _: usize) {} pub fn finish_with_errors(&self, _: usize, _: usize) {}
        pub fn finish_with_results<T>(&self, _: &T) {} } } }
    quiet!(StageStats); quiet!(ComponentStats);
    impl StageStats { pub fn begin(_: PipelineStage) -> Self { Self } }
    impl ComponentStats { pub fn begin(_: PipelineStage, _: &str, _: &str) -> Self { Self } }
    pub fn emit(_: &str, _: std::time::Instant, _: usize) {}
}
pub mod scorer { @SCORER@ }
pub mod selector { @SELECTOR@ }
pub mod hydrator { @HYDRATOR@ }
pub mod candidate_pipeline {
    use crate::{filter::Filter, hydrator::Hydrator, scorer::Scorer, selector::{Selector, SelectResult}};
    use crate::pipeline_summary::{self, StageStats};
    use std::{sync::Arc, time::Instant};
    #[derive(Copy, Clone, Debug)] @STAGE@
    impl PipelineStage { pub fn stat_labels(self, _: &'static str, _: &'static str) -> [(&'static str, &'static str); 3] {
        [("", ""); 3] } }
    pub trait PipelineQuery: Clone + 'static {}
    impl<T: Clone + 'static> PipelineQuery for T {}
    pub trait PipelineCandidate: Clone + Send + Sync + 'static {}
    impl<T: Clone + Send + Sync + 'static> PipelineCandidate for T {}
    @RESULT@
    pub struct SideEffectInput<Q, C> { pub query: Arc<Q>, pub selected_candidates: Vec<C>, pub non_selected_candidates: Vec<C> }
    fn join_all<I: IntoIterator>(all: I) -> Vec<I::Item> { all.into_iter().collect() }
    pub trait CandidatePipeline<Q: PipelineQuery, C: PipelineCandidate> {
        fn retrieved(&self) -> Vec<C>;
        fn filters(&self) -> &[Box<dyn Filter<Q, C>>];
        fn scorers(&self) -> &[Box<dyn Scorer<Q, C>>];
        fn selector(&self) -> &dyn Selector<Q, C>;
        fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>];
        fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>];
        fn result_size(&self) -> usize;
        fn hydrate_query(&self, q: Q) -> Q { q }
        fn hydrate_dependent_query(&self, q: Q) -> Q { q }
        fn fetch_candidates(&self, _: &Q) -> Vec<C> { self.retrieved() }
        fn hydrate(&self, _: &Q, candidates: Vec<C>) -> Vec<C> { candidates }
        fn run_side_effects(&self, _: Arc<SideEffectInput<Q, C>>) {}
        fn stat_result_size(&self, _: &[C]) {}
        fn name(&self) -> &'static str { "" }
        @STEPS@
    }
}
"""
STEPS = ["fn result_size_for(", "fn finalize(", "fn retain_retrieved_candidates(", "fn execute_stages(",
         "fn hydrate_post_selection(", "fn run_hydrators(", "fn filter(", "fn filter_post_selection(",
         "fn run_filters(", "fn score(", "fn select("]

# Each scripted component keeps upstream's update, apply and merge.
COMPOSE = r"""
mod selectors { pub mod top { @TOP@ } pub mod passthrough { @PASS@ } }
mod components {
    use super::{Row, Script};
    use crate::models::{brand_safety::BrandSafetyVerdict, candidate::*, query::ScoredPostsQuery};
    use xai_candidate_pipeline::{candidate_pipeline::PipelineStage, hydrator::{Hydrator, TwoPhaseHydrator}, scorer::Scorer};
    use xai_visibility_filtering::models::{Action, DropReason, FilteredReason};
    use xai_x_thrift::tweet_safety_label::SafetyLabelType;
    pub fn number(s: &str) -> Option<f64> { (s != "n").then(|| s.parse().unwrap()) }
    pub fn truth(s: &str) -> Option<bool> { (s != "n").then(|| s == "t") }
    pub fn action(s: &str) -> Option<Action> { (s != "n").then(|| [Action::NotEvaluated, Action::Allow,
        Action::Drop(DropReason), Action::Interstitial, Action::Downrank, Action::Tombstone,
        Action::Avoid][s.parse::<usize>().unwrap()].clone()) }
    fn split(s: &str) -> Vec<&str> { s.split(':').collect() }
    fn media(s: &str) -> VideoMedia { let p = split(s); VideoMedia {
        aspect_ratio: number(p[0]).map(|x| x as f32), media_id: (p[1] != "n").then(|| p[1].parse().unwrap()),
        md5_hashes: (p[2] != "n").then(|| p[2].split(',').filter(|x| !x.is_empty()).map(String::from).collect()) } }
    fn open_score(s: &str) -> PostCandidate { PostCandidate { phoenix_scores: PhoenixScores {
        video_open_score: number(s), ..Default::default() }, ..Default::default() } }
    fn score(s: &str) -> PostCandidate { PostCandidate { score: number(s), weighted_score: Some(0.5), ..Default::default() } }
    fn visibility(s: &str) -> PostCandidate { let p = split(s); PostCandidate {
        visibility_action: action(p[0]), drop_ancillary_posts: truth(p[1]), ..Default::default() } }
    fn brand(s: &str) -> PostCandidate { let p = split(s); PostCandidate {
        brand_safety_verdict: (p[0] != "n").then(|| [BrandSafetyVerdict::Safe, BrandSafetyVerdict::LowRisk,
            BrandSafetyVerdict::MediumRisk, BrandSafetyVerdict::HighRisk][p[0].parse::<usize>().unwrap()]),
        safety_labels: p[1].split(',').filter(|x| !x.is_empty()).map(|x| SafetyLabelInfo {
            label_type: SafetyLabelType(x.parse().unwrap()) }).collect(), ..Default::default() } }
    fn ancestor_video(s: &str) -> PostCandidate { PostCandidate { ancestor_has_video: truth(s), ..Default::default() } }
    fn seen_visibility(s: &str) -> Visibility { let p = split(s); Visibility {
        action: action(p[0]), reason: None, drop_ancillary_posts: truth(p[1]).unwrap() } }
    fn blocks(s: &str) -> BlocksViewer { let p = split(s); BlocksViewer {
        author: truth(p[0]).unwrap(), quoted_author: truth(p[1]) } }
    @TYPES@
    @COMPONENTS@
}
use xai_candidate_pipeline::{candidate_pipeline::{CandidatePipeline, PipelineStage as Stage}, hydrator::Hydrator, scorer::Scorer, selector::Selector};

// The sort takes its decorated path only for large candidates, as upstream.
const _: () = assert!(std::mem::size_of::<PostCandidate>() >= 256);

#[derive(Clone)]
pub struct Script { on: bool, fail: bool, delta: i64, answers: Vec<String> }
impl Script {
    fn new(r: &Row) -> Self { Self { on: r.or("on"), fail: r.or("fail"), delta: r.or("delta"),
        answers: r.words("answers").unwrap_or_default() } }
    // The answer depends on what the component was shown, so snapshots matter.
    fn replies(&self, seen: &[PostCandidate]) -> Vec<Option<&str>> {
        (0..(seen.len() as i64 + self.delta).max(0) as usize).map(|i| {
            let bump = seen.get(i).map_or(0, |c| c.score.is_some() as usize
                + 2 * c.visibility_action.is_some() as usize + c.phoenix_scores.video_open_score.is_some() as usize);
            let a = self.answers[(i + bump) % self.answers.len()].as_str();
            (!self.fail && a != "e").then_some(a)
        }).collect()
    }
}
struct Pipe { posts: Vec<PostCandidate>, pre: Vec<Post>, post: Vec<Post>, scorers: Vec<Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>>,
    late: Vec<Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>>, selector: Box<dyn Selector<ScoredPostsQuery, PostCandidate>>, size: usize }
impl CandidatePipeline<ScoredPostsQuery, PostCandidate> for Pipe {
    fn retrieved(&self) -> Vec<PostCandidate> { self.posts.clone() }
    fn filters(&self) -> &[Post] { &self.pre }
    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>] { &self.scorers }
    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, PostCandidate> { &*self.selector }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] { &self.late }
    fn post_selection_filters(&self) -> &[Post] { &self.post }
    fn result_size(&self) -> usize { self.size }
}
fn show_all(c: &PostCandidate) -> String {
    let n = |x: Option<f64>| x.map_or("n".into(), |v| format!("{v}"));
    let b = |x: Option<bool>| x.map_or("n", |v| if v { "t" } else { "f" });
    let action = c.visibility_action.as_ref().map_or("n".into(), |a| match a { Action::NotEvaluated => 0, Action::Allow => 1,
        Action::Drop(_) => 2, Action::Interstitial => 3, Action::Downrank => 4, Action::Tombstone => 5, Action::Avoid => 6 }.to_string());
    let brand = c.brand_safety_verdict.map_or("n".into(), |v| match v { BrandSafetyVerdict::HighRisk => 3,
        BrandSafetyVerdict::MediumRisk => 2, BrandSafetyVerdict::LowRisk => 1, _ => 0 }.to_string());
    [show_post(c), c.tweet_id.to_string(), n(c.score), n(c.phoenix_scores.video_open_score), action, b(c.drop_ancillary_posts).into(), brand,
     c.safety_labels.iter().map(|l| l.label_type.0.to_string()).collect::<Vec<_>>().join(","),
     n(c.video_aspect_ratio.map(f64::from)), c.video_media_id.map_or("n".into(), |v| v.to_string()),
     c.video_md5_hashes.as_ref().map_or("n".into(), |v| v.join(",")), b(c.ancestor_has_video).into(),
     b(c.author_blocks_viewer).into(), b(c.quoted_author_blocks_viewer).into(), b(Some(c.video_carousel_extra)).into()].join("/")
}
fn compose(kind: &str, name: &str, lines: &[&str], mut q: ScoredPostsQuery) -> String {
    let scripts: HashMap<String, Script> = lines.iter().filter(|l| l.starts_with("r\t"))
        .map(|l| { let r = Row::new(l); (r.0["name"].to_string(), Script::new(&r)) }).collect();
    let posts: Vec<PostCandidate> = lines.iter().filter(|l| l.starts_with("c\t")).map(|l| { let r = Row::new(l);
        PostCandidate { carousel_only: r.or("flagged"), ..candidate(&r) } }).collect();
    if kind == "select" {
        let r = selectors::top::TopKScoreSelector.run(&q, posts, Stage::Selector);
        return join(r.selected.iter().map(show_all).collect());
    }
    let filters = |names: &[&str]| names.iter().map(|n| post_filter(n).expect(n)).collect::<Vec<Post>>();
    let script = |n: &str| scripts[n].clone();
    let pipe = match name {
        "phoenix" => Pipe { posts, pre: filters(&[@PHOENIX_PRE@]), post: filters(&[@PHOENIX_POST@]),
            scorers: vec![@PHOENIX_SCORERS@], late: vec![@PHOENIX_LATE@],
            selector: Box::new(selectors::top::TopKScoreSelector), size: params::RESULT_SIZE },
        "reverse_chron" => {
            // Nothing on this path fills these lists. check_wiring reads that from the source.
            q.user_features.muted_user_ids.clear();
            q.user_features.blocked_user_ids.clear();
            Pipe { posts, pre: filters(&[@REVERSE_PRE@]), post: filters(&[@REVERSE_POST@]),
                scorers: vec![], late: vec![@REVERSE_LATE@],
                selector: Box::new(selectors::passthrough::PassthroughSelector), size: params::FOLLOWING_POST_FETCH_SIZE }
        }
        "phoenix_scores" => Pipe { posts, pre: filters(&[@SEEDS_PRE@]), post: filters(&[@SEEDS_POST@]),
            scorers: vec![@SEEDS_SCORERS@], late: vec![],
            selector: Box::new(selectors::passthrough::PassthroughSelector), size: 2800 },
        _ => unreachable!(),
    };
    join(pipe.execute_stages(q).selected_candidates.iter().map(show_all).collect())
}
"""
ANSWER = {"openScore": "open_score", "score": "score", "visibility": "visibility", "brand": "brand",
          "ancestorVideo": "ancestor_video"}
FETCHED = {"VFFollowingCandidateHydrator": ("Vec<Option<Visibility>>", "a.map(seen_visibility)"),
           "VideoMediaHydrator": ("Vec<Option<VideoMedia>>", "a.map(media)"),
           "FollowingBlockedByHydrator": ("Vec<BlocksViewer>", "blocks(a.unwrap())")}


def scripted(src, name, trait, slot):
    text = home(src, name)
    impl = text[re.search(rf"impl {trait}<ScoredPostsQuery, PostCandidate> for {name}\b", text).start():]
    head = f"pub struct {name}(pub Script);\nimpl {trait}<ScoredPostsQuery, PostCandidate> for {name} {{\n" \
           "    fn enable(&self, _: &ScoredPostsQuery) -> bool { self.0.on }\n"
    if trait == "TwoPhaseHydrator":
        kind, make = FETCHED[name]
        need(f"type Fetched = {kind};" in impl, f"{name} fetches another type")
        return head + f"""    type Fetched = {kind};
    fn fetch(&self, _: &ScoredPostsQuery, seen: &[PostCandidate]) -> Result<Self::Fetched, String> {{
        if self.0.fail {{ return Err("down".into()); }}
        Ok(self.0.replies(seen).into_iter().map(|a| {make}).collect())
    }}
    {item(impl, "fn apply(")}
    {item(impl, "fn merge(")}
}}"""
    ask = "score" if trait == "Scorer" else "hydrate"
    return head + f"""    fn {ask}(&self, _: &ScoredPostsQuery, seen: &[PostCandidate]) -> Vec<Result<PostCandidate, String>> {{
        self.0.replies(seen).into_iter().map(|a| a.map({ANSWER[slot]}).ok_or("no answer".to_string())).collect()
    }}
    {item(impl, "fn update(")}
}}"""


def build_rust(tmp, src, kinds, orders):
    """Extend the rig from checks/Filters.py in memory and build it once."""
    runner = plain(src["candidate-pipeline/candidate_pipeline.rs"])
    steps = "\n".join(item(runner, s) for s in STEPS)
    parts = {"SCORER": plain(src["candidate-pipeline/scorer.rs"]), "SELECTOR": plain(src["candidate-pipeline/selector.rs"]),
             "HYDRATOR": plain(src["candidate-pipeline/hydrator.rs"]), "STEPS": steps,
             "STAGE": item(runner, "pub enum PipelineStage"),
             "RESULT": item(runner, "pub struct PipelineResult<Q, C>")}
    text = PIPELINE
    for key, value in parts.items():
        text = text.replace(f"@{key}@", re.sub(r"use tonic::async_trait;", "", value))
    stubs = dict(rig.STUBS)
    old = stubs["xai_candidate_pipeline"]
    stage = "#[derive(Clone, Copy)] pub enum PipelineStage { Filter }"
    need(stage in old and "struct StageStats;" in old, "the rig in checks/Filters.py changed")
    stubs["xai_candidate_pipeline"] = "#![allow(unused)]\npub const SPAN_LEVEL: u8 = 0;\n" + old.replace(
        stage, "pub use crate::candidate_pipeline::PipelineStage;") + text
    stubs["tracing"] += """
pub mod field { pub struct Empty; }
pub struct Span;
impl Span { pub fn current() -> Self { Self } pub fn record<T>(&self, _: &str, _: T) {} }"""
    stubs["xai_stats_receiver"] += """
pub enum HistogramBuckets { Bucket0To50 }
impl Receiver { pub fn observe(&self, _: &str, _: &[(&str, &str)], _: f64, _: HistogramBuckets) {} }"""
    marker = "#[derive(Clone, Debug, PartialEq)] pub struct DropReason;"
    need(marker in stubs["xai_visibility_filtering"], "the rig in checks/Filters.py changed")
    stubs["xai_visibility_filtering"] = stubs["xai_visibility_filtering"].replace(
        marker, marker + " #[derive(Clone, Debug, PartialEq)] pub struct FilteredReason;")

    live = {n: k for n, k in kinds.items() if k[1] != "outside"}
    built = lambda name: ", ".join(f'Box::new(components::{n}(script("{n}")))' for n in
                                   components(src, *LISTS[name]) if n in live)
    quoted = lambda name: ", ".join(f'"{n}"' for n in orders[name])
    fill = {
        "TOP": src["home-mixer/selectors/top_k_score_selector.rs"], "PASS": src["home-mixer/selectors/passthrough_selector.rs"],
        "TYPES": "\n".join(item(src[f"home-mixer/candidate_hydrators/{f}.rs"], f"pub struct {n} ") for f, n in (
            ("video_media_hydrator", "VideoMedia"), ("vf_following_candidate_hydrator", "Visibility"),
            ("following_blocked_by_hydrator", "BlocksViewer"))),
        "COMPONENTS": "\n".join(scripted(src, n, *k) for n, k in live.items()),
        "PHOENIX_SCORERS": built("phoenixScorers"), "PHOENIX_LATE": built("phoenixLate"),
        "REVERSE_LATE": built("reverseChronLate"), "SEEDS_SCORERS": built("phoenixScoresScorers"),
        "PHOENIX_PRE": quoted("phoenixPre"), "PHOENIX_POST": quoted("phoenixPost"),
        "REVERSE_PRE": quoted("reverseChronPre"), "REVERSE_POST": quoted("reverseChronPost"),
        "SEEDS_PRE": quoted("phoenixScoresPre"), "SEEDS_POST": quoted("phoenixScoresPost"),
    }
    extra = COMPOSE
    for key, value in fill.items():
        extra = extra.replace(f"@{key}@", value)
    main = rig.RUST_MAIN
    for at, new in (("\nfn main() {", extra + "\nfn main() {"),
                    ('        let rows = lines[2..]', '        if let k @ ("pipe" | "select") = lines[0].split(\'\\t\').next().unwrap() {\n'
                     '            writeln!(out, "{}", compose(k, names[0], &lines[2..], q)).unwrap(); continue;\n        }\n'
                     '        let rows = lines[2..]'),
                    ("        #[derive(Clone, Debug, Default)] pub struct PostEngagementCounts",
                     "        #[derive(Clone, Debug, Default)] pub struct SlateContext;\n"
                     "        #[derive(Clone, Debug)] pub struct RankerVmRank;\n"
                     "        #[derive(Clone, Debug, Default)] pub struct VideoQualityLabels;\n"
                     "        #[derive(Clone, Debug, Default)] pub struct PostEngagementCounts")):
        need(main.count(at) == 1, "the rig in checks/Filters.py changed")
        main = main.replace(at, new)
    wrote = {w for n in live for w in re.findall(r"\bcandidate\.(\w+)\s*=[^=]", home(src, n))}
    rig.STUBS, rig.RUST_MAIN = stubs, main
    rig.CAND_EXTRA = [*rig.CAND_EXTRA, *sorted(wrote - set(rig.CAND) - set(rig.CAND_EXTRA))]
    first, second = rig.STUB_ORDER
    rig.STUB_ORDER = [[n for n in first if n != "xai_candidate_pipeline"], [*second, "xai_candidate_pipeline"]]
    return rig.build_rust(tmp, src)


# ---------------------------------------------------------------- Lean

LEAN_MAIN = r"""
namespace FilterComposition.Run
open XFilters XFilters.Run

def truth (s : String) : Option Bool := if s == "n" then none else some (s == "t")
def number (s : String) : Option F64 := if s == "n" then none else decimal s
def actions : List Action := [.notEvaluated, .allow, .drop, .interstitial, .downrank, .tombstone, .avoid]
def verdicts : List Verdict := [.safe, .low, .medium, .high]
def commas (s : String) : List String := (s.splitOn ",").filter (· != "")

def parse : (k : Slot) → String → Patch k
  | .openScore, s => number s
  | .score, s => number s
  | .visibility, s => let p := s.splitOn ":"; (p[0]!.toNat?.map (actions[·]!), truth p[1]!)
  | .brand, s => let p := s.splitOn ":"
    (p[0]!.toNat?.bind (verdicts[·]?), (commas p[1]!).map String.toNat!)
  | .media, s => let p := s.splitOn ":"
    (number p[0]!, p[1]!.toNat?.map UInt64.ofNat, if p[2]! == "n" then none else some (commas p[2]!))
  | .ancestorVideo, s => truth s
  | .blocksViewer, s => let p := s.splitOn ":"; (p[0]! == "t", truth p[1]!)
  | .outside, _ => ()

def bump (c : Cand) : Nat :=
  c.score.isSome.toNat + 2 * c.visibility.isSome.toNat + c.openScore.isSome.toNat

def services (q : Row) (rows : List Row) (flags : List UInt64) : Services where
  on n _ := (rows.find? (·.lookup "name" == some n)).any (is · "on")
  reply n k _ seen := match rows.find? (·.lookup "name" == some n) with
    | none => []
    | some r =>
      let answers := (words r "answers").toArray
      let seen := seen.toArray
      (List.range (seen.size + (int? r "delta").getD 0).toNat).map fun i =>
        let a := answers[(i + (seen[i]?.map bump).getD 0) % answers.size]!
        if is r "fail" || a == "e" then none else some (parse k a)
  flagged c := flags.contains c.id
  moeCarouselOnly _ := is q "p.EnableVideoCarouselMoeSource" && !is q "p.EnablePhoenixMOESource" && !is q "sid"
  extras _ := (nat? q "p.VideoCarouselExtraCandidates").getD 30
  rank _ vs := vs.mergeSort fun a b => !F64.lt (a.openScore.getD (.fin 0)) (b.openScore.getD (.fin 0))
  rank_perm _ xs := List.mergeSort_perm xs _

def numerals : List String := ["inf", "-inf", "0", "-1", "-0.5", "0.5", "1.25", "2", "3", "0.25", "0.75", "0.125", "1", "1.5"]
def showNumber (v : Option F64) : String := match v with
  | none => "n"
  | some v => (numerals.find? (decimal · == some v)).getD "?"
def showTruth (v : Option Bool) : String := match v with | none => "n" | some b => if b then "t" else "f"
def showNat (v : Option Nat) : String := (v.map toString).getD "n"
def showAll (c : Cand) : String := String.intercalate "/" [
  showPost c, toString c.id, showNumber c.score, showNumber c.openScore, showNat (c.visibility.map (actions.idxOf ·)),
  showTruth c.dropAncillary, showNat (c.brand.map (verdicts.idxOf ·)), String.intercalate "," (c.labels.map toString),
  showNumber c.aspect, showNat (c.mediaId.map (·.toNat)), (c.md5.map (String.intercalate ",")).getD "n",
  showTruth c.ancestorVideo, showTruth c.authorBlocksViewer, showTruth c.quotedBlocksViewer, showTruth (some c.carouselExtra)]
end FilterComposition.Run

open XFilters XFilters.Run FilterComposition FilterComposition.Run in
def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  for case in (← IO.FS.readFile args.head!).splitOn "\n\n" do
    let lines := (case.splitOn "\n").filter (· != "")
    if lines.length < 2 then continue
    let settings := row lines[1]!
    let q := query settings
    let rows := (lines.filter (·.startsWith "c\t")).map row
    let flags := (rows.filter (is · "flagged")).filterMap (id? · "id")
    let s := services settings ((lines.filter (·.startsWith "r\t")).map row) flags
    let xs := rows.map cand
    let result := match (lines[0]!.splitOn "\t") with
      | ["select", _] => topKSelect s q xs
      | [_, "phoenix"] => scoredPosts s q xs
      | [_, "reverse_chron"] => followingPosts s q xs
      | _ => phoenixScoresPosts s q xs
    out.putStrLn (join (result.map showAll))
"""


def lean_program(tmp, model):
    head = rig.LEAN_MAIN.split("open XFilters XFilters.Run in\ndef main")
    need(len(head) == 2, "the rig in checks/Filters.py changed")
    rig.LEAN_MAIN = head[0] + LEAN_MAIN
    path, names = rig.lean_program(tmp, model)
    path.write_text(path.read_text().replace("import Filters\n", "import FilterComposition\n", 1))
    return path, names


def check_proofs(tmp, env, model):
    names = re.findall(r"^theorem ([\w.]+)", model, re.M)
    need(not re.search(r"\b(sorry|native_decide|bv_decide|axiom|unsafe|implemented_by|extern)\b",
                       re.sub(r"--.*", "", model)), "forbidden word in the model")
    (tmp / "Audit2.lean").write_text("import FilterComposition\n" + "".join(
        f"#print axioms FilterComposition.{n}\n" for n in names))
    out = run(*env, tmp / "Audit2.lean")
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    need(used <= rig.ALLOWED_AXIOMS, f"axioms {used}")
    need(out.count("'FilterComposition.") == len(names) > 0, "missing theorem in the audit")
    return f"Lean: {len(names)} theorems, no warnings. Axioms: {sorted(used)}."


# ---------------------------------------------------------------- cases

class Cases(rig.Cases):
    def __init__(self, src, topics, names, kinds, groups):
        super().__init__(src, topics, names)
        self.r = random.Random(SEED)
        self.live = {n: slot for n, (_, slot) in kinds.items() if slot != "outside"}
        self.loose = {n for n, (trait, _) in kinds.items() if trait == "TwoPhaseHydrator"}
        self.table = groups

    def answer(self, name, slot, mild):
        r = self.r
        if self.chance(.12) and name != "FollowingBlockedByHydrator":
            return "e"
        flag = lambda p: "t" if self.chance(p) else "f"
        rare = .08 if mild else .4
        return {
            "openScore": lambda: r.choice(["n", "0.25", "0.5", "0.75", "0.125", "0", "1"]),
            "score": lambda: r.choice(["n", "inf", "-inf", "0", "-1", "-0.5", "0.5", "1.25", "2", "3"]),
            "visibility": lambda: f"{2 if self.chance(rare) else r.choice(['n', 0, 1, 3, 4])}:{flag(rare)}",
            "brand": lambda: f"{r.choice(['n', 0, 0, 1, 2, 3])}:{r.choice(['', '1', '2,4'])}",
            "media": lambda: f"{r.choice(['n', '0.5', '0.75', '1.5'])}:{r.choice(['n', *range(1, 60)])}:{r.choice(['n', '', 'a', 'b,c'])}",
            "ancestorVideo": lambda: r.choice(["n", flag(rare)]),
            "blocksViewer": lambda: f"{flag(rare)}:{r.choice(['n', flag(rare)])}",
        }[slot]()

    def script(self, name, slot, mild):
        r = self.r
        rows = {"name": name, "on": str(self.chance(.85)).lower(), "fail": str(self.chance(.06)).lower(),
                "delta": r.choice([-1, 1, -3]) if self.chance(.12) else 0,
                "answers": "".join(";" + self.answer(name, slot, mild) for _ in range(r.randint(1, 17)))}
        return "r\t" + "\t".join(f"{k}={v}" for k, v in rows.items())

    def compose(self, kind, name, i):
        r = self.r
        base = r.choice(self.table)
        self.near = [*r.sample(base, min(4, len(base))), r.choice(self.topics), 42]
        self.focus = r.choice([2, 3, 6])
        mild = i % 4 != 0
        q = self.query(False, {"p.EnableVideoCarousel": "true", "isBottom": "false", "requestType": 0} if i % 2 else {})
        if mild:
            # Mostly unrestricted requests, so that large pools reach the cut.
            q = re.sub(r"\t(topics|excludedTopics|seenIds|ownBloom|crossBloom|muted|mutedKeywords|p\.Enable(?!VideoCarousel)\w*"
                       r"|p\.PhoenixScoresResultSize)=[^\t]*", "", q)
        for key, values in (("EnableVideoCarouselMoeSource", ["true", "false"]), ("EnablePhoenixMOESource", ["true", "false"]),
                            ("VideoCarouselExtraCandidates", [0, 1, 4, 30])):
            if self.chance(.4):
                q += f"\tp.{key}={r.choice(values)}"
        rows = [f"{kind}\t{name}", q, *(self.script(n, s, mild) for n, s in self.live.items())]
        for j in range(1, (r.randint(40, 150) if mild else r.randint(0, 30)) + 1):
            c = self.candidate(j, mild).replace("\tscore=nan", "")
            # Distinct fresh IDs, except where duplicates are wanted.
            if mild and self.chance(.9):
                c = re.sub(r"\tid=\d+", f"\tid={1000 + 8 * j + r.randint(0, 3)}", c)
            if mild and self.chance(.75):
                c = re.sub(r"\tancestors=[^\t]*", "", c)
            if mild:
                c = re.sub(r"\tinNetwork=false", "\tinNetwork=true", c) if self.chance(.7) else c
            # The Lean flag is a function of the ID, so only the distinct IDs above carry it.
            lone = 1000 <= int(re.search(r"\tid=(\d+)", c)[1]) < 10**6
            rows.append(c + ("\tflagged=true" if name == "phoenix" and lone and self.chance(.05) else ""))
        return "\n".join(rows)

    def build_all(self):
        out = [(name, self.compose("pipe", name, i)) for name in ("phoenix", "reverse_chron", "phoenix_scores")
               for i in range(CASES if name == "phoenix" else CASES // 2)]
        return out + [("select", self.compose("select", "phoenix", i)) for i in range(CASES)]


def witnesses(kinds):
    """The counterexamples proved in Lean, with the post IDs it predicts."""
    live = [n for n, (_, slot) in kinds.items() if slot != "outside"]

    def case(pipe, query, answers, *rows):
        scripts = [f"r\tname={n}\ton={'true' if n in answers else 'false'}\tanswers=;{answers.get(n, 'e')}" for n in live]
        return "\n".join([f"pipe\t{pipe}", "\t".join(["q", "user=9", "hasSequence=true", *query]), *scripts,
                          *("c\t" + r.replace(" ", "\t") + f"\ttext=#{i}" for i, r in enumerate(rows))])
    muted = ["muted=;2"]
    post, repost = "id=100 author=1 inNetwork=true", "id=200 author=2 inNetwork=true retweetOf=100 retweetUser=1"
    older, native = repost.replace("200", "144").replace("author=2", "author=3"), "id=300 author=2 inNetwork=true"
    again = "id=400 author=1 inNetwork=true retweetOf=300 retweetUser=2"
    on = [*muted, "carouselEligible=true", "p.EnableVideoCarousel=true"]
    low = "id=1000 author=3 inNetwork=true score=-1 ancestors=;8"
    video = "id=8 author=1 inNetwork=true sources=;5 hasVideo=true openScore=1 score=5"
    thread = [f"id={1000 + 8 * i} author=1 inNetwork=true score=1 ancestors=;8" for i in range(50)]
    vf, following_vf = "VFCandidateHydrator", "VFFollowingCandidateHydrator"
    out = [(f"muted repost first, request type {t}", "", case("phoenix", [*muted, f"requestType={t}"], {}, repost, post))
           for t in (0, 1, 3)]
    out += [
        ("original first", "100", case("phoenix", muted, {}, post, repost)),
        ("original first, visibility drops it", "", case("phoenix", muted, {vf: "2:f"}, post, repost)),
        ("Following, muted repost first", "100", case("reverse_chron", muted, {}, repost, post)),
        ("Following without a visibility answer", "300 200", case("reverse_chron", muted, {}, native, repost)),
        ("Following, visibility drops the muted account", "", case("reverse_chron", muted, {following_vf: "2:f"}, native, repost)),
        ("repost of a muted author, no answer", "400", case("phoenix", muted, {}, again)),
        ("repost of a muted author, dropped", "", case("phoenix", muted, {vf: "1:t"}, again)),
        ("Scored Posts hides it", "", case("phoenix", muted, {}, native)),
        # Only the first post answers with a drop, because replies are read by position.
        ("Following, newest repost muted", "", case("reverse_chron", [], {following_vf: "2:f;1:f"}, repost, older)),
        ("Following, older repost alone", "144", case("reverse_chron", [], {following_vf: "1:f"}, older)),
        ("visibility says drop", "", case("phoenix", [], {vf: "2:f"}, post)),
        ("visibility lookup fails", "100", case("phoenix", [], {vf: "e"}, post)),
        ("visibility has no answer", "100", case("phoenix", [], {vf: "n:f"}, post)),
        ("50 replies, one conversation", "1000", case("phoenix", [], {}, *thread, post + " score=0")),
        ("49 replies, one conversation", "1000 100", case("phoenix", [], {}, *thread[:49], post + " score=0")),
        ("carousel extra beats a negative reply", "", case("phoenix", on, {}, low, video)),
        ("carousel off", "1000", case("phoenix", muted, {}, low, video)),
        ("carousel on, positive reply", "1000", case("phoenix", on, {}, low.replace("score=-1", "score=1"), video)),
        ("prediction replaced by scoring", "100", case("phoenix", [], {"PhoenixScorer": "1"}, post)),
    ]
    return out


def main():
    need(len(sys.argv) == 2, "usage: checks/FilterComposition.py UPSTREAM_ROOT")
    upstream = Path(sys.argv[1]).resolve()
    for tool in ("lean", "rustc"):
        need(shutil.which(tool), f"{tool} is not on PATH")
    src = {}
    for path, digest in {**rig.DIGESTS, **DIGESTS}.items():
        data = (upstream / path).read_bytes()
        need(sha256(data).hexdigest() == digest, f"unexpected source for {path}")
        src[path] = data.decode()
    print(f"Source: {len(src)} files match their pinned digests.")
    model, base = MODEL.read_text(), rig.MODEL.read_text()
    kinds = check_wiring(src, model, upstream)
    topics = dict(re.findall(r"const (\w+): i64 = (\d+);", code(src["home-mixer/filters/topic_ids_filter.rs"])))
    with TemporaryDirectory(prefix="x-composition-") as directory:
        tmp = Path(directory)
        runner, names = lean_program(tmp, base)
        env = ["env", f"LEAN_PATH={tmp}", "lean"]

        def compile_models():
            for name, text in (("Filters", base), ("FilterComposition", model)):
                (tmp / f"{name}.lean").write_text(text)
                run(*env, "-DwarningAsError=true", "-R", tmp, "-o", tmp / f"{name}.olean", tmp / f"{name}.lean")

        with ThreadPoolExecutor(3) as pool:
            rust = pool.submit(build_rust, tmp, src, kinds, rig.source_orders(src))
            pool.submit(compile_models).result()
            proofs = pool.submit(check_proofs, tmp, env, model)
            cases = Cases(src, topics, names, kinds, rig.topic_groups(src, topics)).build_all()
            fixed = witnesses(kinds)
            cases += [("witness", c) for _, _, c in fixed]
            chunks = [cases[i::4] for i in range(4)]
            paths = [tmp / f"cases{i}.txt" for i in range(4)]
            for path, chunk in zip(paths, chunks):
                path.write_text("\n\n".join(c for _, c in chunk) + "\n\n")
            with ThreadPoolExecutor(4) as four:
                ours = list(four.map(lambda p: run(*env, "--run", runner, p).split("\n")[:-1], paths))
            binary = rust.result()
            theirs = [run(binary, p).split("\n")[:-1] for p in paths]
            print(proofs.result())
    results, stats = {}, {}
    for chunk, a, b in zip(chunks, theirs, ours):
        need(len(chunk) == len(a) == len(b), f"{len(chunk)} cases, {len(a)} Rust, {len(b)} Lean")
        for (key, c), x, y in zip(chunk, a, b):
            need(x == y, f"{key} differs\n{c}\nRust {x}\nLean {y}")
            results[c] = x
            s = stats.setdefault(key, [0, 0, 0, 0])
            shown = x.split(" ") if x else []
            s[0] += 1
            s[1] += bool(shown)
            s[2] += len(shown) >= {"phoenix": 35, "reverse_chron": 101, "select": 50}.get(key, 1)
            s[3] += any(p.endswith("/t") for p in shown)
    for name, expected, c in fixed:
        got = " ".join(p.split("/")[1] for p in results[c].split(" ") if p)
        need(got == expected, f"{name}: Rust returns {got!r}, Lean proves {expected!r}")
    need(results[fixed[-1][2]].split("/")[3] == "1", "PhoenixScorer no longer replaces the video-open prediction")
    del stats["witness"]
    weak = {k: s for k, s in stats.items() if s[1] < s[0] // 2 or not s[2]}
    need(not weak and stats["select"][3] > 20, f"weak cases (runs, non-empty, full, with extras): {stats}")
    print(f"Rust and Lean agree on {sum(s[0] for s in stats.values())} runs. (runs, non-empty, full, with extras) "
          + ", ".join(f"{k} {tuple(s)}" for k, s in stats.items()))
    print(f"Witnesses: {len(fixed)} cases proved in Lean behave the same in the Rust pipeline.")


if __name__ == "__main__":
    main()
