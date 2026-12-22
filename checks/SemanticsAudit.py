#!/usr/bin/env python3
"""Compare Bridge/Semantics.lean with rustc. See notes/SemanticsAudit.md.

    python3 -B checks/SemanticsAudit.py /path/to/x-algorithm

1. Each embedded item must be verbatim text of the upstream file it names, and
   each must be run below or be listed in NOT_RUN or DECLARATIONS.
2. Upstream filters and the value model, compiled by rustc, must agree with
   `eval` on the embedded syntax trees, on random inputs. A stuck result fails.
3. Each small program has one required outcome: agree with rustc, be refused by
   the parser, or be stuck for a stated reason. A value that rustc does not give
   always fails. For the programs that `eval` once got wrong, the outcome must also
   depend on the rule that was added. See REPAIRED.

Standard library only. Needs `lean` and `rustc`. All work is in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
PARTS = ["SourceFilters", "SourceValue", "SourceParams"]
FILTERS = {  # upstream module: (Rust type, embedded name)
    "self_tweet_filter": ("SelfTweetFilter", "selfTweetFilter"),
    "core_data_hydration_filter": ("CoreDataHydrationFilter", "coreDataFilter"),
    "ancestor_video_filter": ("AncestorVideoFilter", "ancestorVideoFilter"),
    "ancillary_vf_filter": ("AncillaryVFFilter", "ancillaryVfFilter"),
    "video_filter": ("VideoFilter", "videoFilter"),
    "vf_filter": ("VFFilter", "vfFilter"),
    "oon_nsfw_simclusters_filter": ("OONNsfwSimclustersFilter", "oonNsfwFilter"),
    "non_nsfw_consumer_soft_nsfw_filter": ("NonNsfwConsumerSoftNsfwFilter", "softNsfwFilter"),
    "new_user_soft_nsfw_filter": ("NewUserSoftNsfwFilter", "newUserSoftNsfwFilter"),
    "oon_retweet_reply_filter": ("OONRetweetReplyFilter", "oonRetweetReplyFilter"),
    "ineligible_subscription_filter": ("IneligibleSubscriptionFilter", "subscriptionFilter"),
    "author_socialgraph_filter": ("AuthorSocialgraphFilter", "socialgraphFilter"),
    "previously_served_posts_filter": ("PreviouslyServedPostsFilter", "servedFilter"),
    "previously_seen_posts_backup_filter": ("PreviouslySeenPostsBackupFilter", "seenBackupFilter"),
    "result_size_filter": ("ResultSizeFilter", "resultSizeFilter"),
    "drop_duplicates_filter": ("DropDuplicatesFilter", "dropDuplicatesFilter"),
    "retweet_deduplication_filter": ("RetweetDeduplicationFilter", "retweetDedupFilter"),
    "popular_topics_author_dedup_filter": ("PopularTopicsAuthorDedupFilter", "topicsAuthorDedupFilter"),
    "dedup_conversation_filter": ("DedupConversationFilter", "dedupConversationFilter"),
    "self_reply_chain_filter": ("SelfReplyChainFilter", "selfReplyChainFilter"),
    "fair_share_ranking_filter": ("FairShareRankingFilter", "fairShareFilter"),
}
CANDIDATE = """tweet_id: u64|author_id: u64|in_reply_to_tweet_id: Option<u64>|retweeted_tweet_id: Option<u64>
retweeted_user_id: Option<u64>|quoted_user_id: Option<u64>|conversation_id: Option<u64>
subscription_author_id: Option<u64>|in_network: Option<bool>|ancestor_has_video: Option<bool>
drop_ancillary_posts: Option<bool>|author_blocks_viewer: Option<bool>|quoted_author_blocks_viewer: Option<bool>
nsfw_author: Option<bool>|soft_nsfw: Option<bool>|min_video_duration_ms: Option<i32>
quoted_max_video_duration_ms: Option<i32>|served_type: Option<pb::ServedType>|visibility_action: Option<vf::Action>
score: Option<f64>|ancestors: Vec<u64>|ancestor_users: Vec<u64>|retrieval_sources: Vec<RetrievalSource>"""
FEATURES = "subscribed_user_ids: Vec<i64>|followed_user_ids: Vec<i64>|blocked_user_ids: Vec<i64>|muted_user_ids: Vec<i64>"
QUERY = "user_id: u64|served_ids: Vec<u64>|impressed_post_ids: Vec<u64>|user_features: UserFeatures|params: Params"


def split(fields):
    return [f.split(": ", 1) for f in fields.replace("\n", "|").split("|")]


# Values travel as one line of space-separated words, in the same form on both sides.
ENC = r"""
pub trait Enc { fn enc(&self, o: &mut Vec<String>); }
macro_rules! ints { ($($t:ident)*) => { $(impl Enc for $t {
    fn enc(&self, o: &mut Vec<String>) { o.push(format!("i:{}:{}", stringify!($t), self)) } })* } }
ints!(u8 u32 u64 u128 usize i32 i64);
impl Enc for bool { fn enc(&self, o: &mut Vec<String>) { o.push(format!("b:{}", self)) } }
impl Enc for f64 { fn enc(&self, o: &mut Vec<String>) {
    o.push(if self.is_nan() { "f:nan".into() } else if *self == 0.0 { "f:0".into() } else { format!("f:{}", self.to_bits()) }) } }
impl Enc for str { fn enc(&self, o: &mut Vec<String>) { o.push(format!("s:{}", self)) } }
impl Enc for String { fn enc(&self, o: &mut Vec<String>) { self.as_str().enc(o) } }
impl<T: Enc + ?Sized> Enc for &T { fn enc(&self, o: &mut Vec<String>) { (**self).enc(o) } }
impl<T: Enc> Enc for Option<T> { fn enc(&self, o: &mut Vec<String>) {
    match self { None => o.push("N".into()), Some(x) => { o.push("O".into()); x.enc(o) } } } }
impl<T: Enc> Enc for [T] { fn enc(&self, o: &mut Vec<String>) { o.push(format!("L:{}", self.len())); for x in self { x.enc(o) } } }
impl<T: Enc> Enc for Vec<T> { fn enc(&self, o: &mut Vec<String>) { self.as_slice().enc(o) } }
impl<T: Enc, const N: usize> Enc for [T; N] { fn enc(&self, o: &mut Vec<String>) { self.as_slice().enc(o) } }
impl<A: Enc> Enc for (A,) { fn enc(&self, o: &mut Vec<String>) { o.push("T:1".into()); self.0.enc(o) } }
impl<A: Enc, B: Enc> Enc for (A, B) { fn enc(&self, o: &mut Vec<String>) { o.push("T:2".into()); self.0.enc(o); self.1.enc(o) } }
macro_rules! enc_struct { ($n:ident { $($f:ident)* }) => { impl Enc for $n { fn enc(&self, o: &mut Vec<String>) {
    let k = [$(stringify!($f)),*].len(); o.push(format!("S:{}:{}", stringify!($n), k));
    $(o.push(stringify!($f).to_string()); self.$f.enc(o);)* } } } }
pub fn words(xs: &[&dyn Enc]) -> String { let mut o = vec![xs.len().to_string()]; for x in xs { x.enc(&mut o) } o.join(" ") }
pub fn case<T: Enc>(name: &str, args: String, f: impl FnOnce() -> T + std::panic::UnwindSafe) {
    let r = match std::panic::catch_unwind(f) { Ok(v) => { let mut o = vec![]; v.enc(&mut o); o.join(" ") }, Err(_) => "P".into() };
    println!("{}\t{}\t{}", name, args, r);
}
pub struct Rng(pub u64);
impl Rng {
    pub fn n(&mut self, k: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) % k }
    pub fn b(&mut self) -> bool { self.n(2) == 0 }
    pub fn opt<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> Option<T> { if self.n(3) == 0 { None } else { Some(f(self)) } }
    pub fn many<T>(&mut self, k: u64, mut f: impl FnMut(&mut Self) -> T) -> Vec<T> { let m = self.n(k); (0..m).map(|_| f(self)).collect() }
}
pub trait Pick { fn pick(r: &mut Rng) -> Self; }
impl Pick for bool { fn pick(r: &mut Rng) -> Self { r.b() } }
impl Pick for u64 { fn pick(r: &mut Rng) -> Self { if r.n(12) == 0 { u64::MAX - r.n(4) } else { r.n(6) } } }
impl Pick for i64 { fn pick(r: &mut Rng) -> Self { if r.n(6) == 0 { -1 - r.n(4) as i64 } else { r.n(6) as i64 } } }
impl Pick for i32 { fn pick(r: &mut Rng) -> Self { [0, 1, 10_000, 30_000, 30_001, -1][r.n(6) as usize] } }
impl Pick for u32 { fn pick(r: &mut Rng) -> Self { r.n(9) as u32 } }
impl Pick for f64 { fn pick(r: &mut Rng) -> Self {
    if TAME.load(std::sync::atomic::Ordering::Relaxed) { return [0.0, 1.0, 0.5, r.n(1000) as f64 / 997.0, r.n(1000) as f64 / 97.0, -(r.n(1000) as f64) / 997.0][r.n(6) as usize] }
    match r.n(24) {
    0 => 0.0, 1 => 1.0, 2 => f64::NAN, 3 => f64::INFINITY, 4 => -1.0, 5 => 1e-3, 6 => -(r.n(1000) as f64) / 7.0,
    _ => r.n(1_000_000) as f64 / 999_983.0 * [1.0, 1.0, 30.0][r.n(3) as usize] } } }
/// While set, `f64` inputs are finite and small, so that whole pools have no NaN.
pub static TAME: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub fn tame(on: bool) { TAME.store(on, std::sync::atomic::Ordering::Relaxed) }
impl<T: Pick> Pick for Option<T> { fn pick(r: &mut Rng) -> Self { r.opt(T::pick) } }
impl<T: Pick> Pick for Vec<T> { fn pick(r: &mut Rng) -> Self { r.many(4, T::pick) } }
impl Pick for String { fn pick(r: &mut Rng) -> Self { ["multiplicative", "weighted", ""][r.n(3) as usize].into() } }
"""

FILTER_MAIN = r"""#![allow(warnings)]
extern crate self as rustc_hash;
extern crate self as xai_candidate_pipeline;
extern crate self as xai_home_mixer_proto;
extern crate self as xai_visibility_filtering;
extern crate self as xai_x_thrift;
pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
pub type FxHashSet<K> = std::collections::HashSet<K>;
macro_rules! names { ($n:ident $($v:ident)*) => {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)] pub enum $n { $($v),* }
    impl Enc for $n { fn enc(&self, o: &mut Vec<String>) { o.push(format!("C:{}::{:?}:0", stringify!($n), self)) } }
    impl Pick for $n { fn pick(r: &mut Rng) -> Self { let v = [$($n::$v),*]; v[r.n(v.len() as u64) as usize] } } } }
@ENC@
names!(ServedType ForYouPhoenixRetrieval ForYouPhoenixRetrievalCold ForYouSimclusters ForYouPopularTopics ForYouInNetwork);
pub mod content_understanding { #[derive(Clone, Copy, PartialEq)] #[allow(non_camel_case_types)] pub enum NsfwConsumptionLevel { SOME_CONSUMER, HEAVY_CONSUMER } }
pub mod component_library { pub mod utils {
    pub fn duration_since_creation_opt(_: u64) -> Option<std::time::Duration> { None }
    pub mod client_utils { #[derive(PartialEq)] pub enum RequestContext { ForegroundTruncate } impl RequestContext { pub fn parse(_: &str) -> Self { Self::ForegroundTruncate } } } } }
pub mod scorers { pub mod phoenix_scorer { pub const PHOENIX_RANKER_KILL_SWITCH_DECIDER: &str = ""; } }
pub mod params {
    use crate::*;
    pub trait Key { type V; fn of(p: &models::query::Params) -> Self::V; }
    macro_rules! keys { ($($k:ident $t:ty, $f:ident;)*) => { $(pub struct $k; impl Key for $k { type V = $t; fn of(p: &models::query::Params) -> $t { p.$f } })* } }
    keys! { PhoenixScoresResultSize u32, size; EnablePhoenixOonReplies bool, oon; PhoenixOonRepliesRootOnly bool, root;
        EnableFairShareRanking bool, oon; EnableSimclustersSource bool, oon; EnableNonNsfwConsumerSoftNsfwFilter bool, oon;
        EnableNewUserSoftNsfwFilter bool, oon; NewUserSoftNsfwFilterMaxAccountAgeSecs u64, wide; NewUserSoftNsfwFilterMaxScoringSeqLength u64, wide;
        EnableServedFilterAllRequests bool, oon; }
}
pub mod models {
    pub mod candidate {
        use crate::*;
        pub mod pb { pub use crate::ServedType; }
        pub mod vf { pub use crate::models::Action; }
        #[derive(Clone)] pub struct RetrievalSource { pub served_type: pb::ServedType, pub position: Option<u32> }
        enc_struct!(RetrievalSource { served_type position });
        impl Pick for RetrievalSource { fn pick(r: &mut Rng) -> Self { Self { served_type: Pick::pick(r), position: Pick::pick(r) } } }
        #[derive(Clone)] pub struct PostCandidate { @CAND_DECL@ }
        enc_struct!(PostCandidate { @CAND_NAMES@ });
        impl Pick for PostCandidate { fn pick(r: &mut Rng) -> Self { Self { @CAND_PICK@ } } }
        pub trait CandidateHelpers { fn get_original_tweet_id(&self) -> u64; }
        impl CandidateHelpers for PostCandidate {
@ORIGINAL@
        }
    }
    pub mod query {
        use crate::*;
        #[derive(Clone, Copy, PartialEq)] pub enum RequestType { ForYou }
        #[derive(Clone)] pub struct Params { pub size: u32, pub oon: bool, pub root: bool, pub wide: u64 }
        impl Params { pub fn get<K: params::Key>(&self, _: K) -> K::V { K::of(self) } }
        impl Enc for Params { fn enc(&self, o: &mut Vec<String>) { o.push("S:Params:3".into());
            o.push("PhoenixScoresResultSize".into()); self.size.enc(o); o.push("EnablePhoenixOonReplies".into()); self.oon.enc(o);
            o.push("PhoenixOonRepliesRootOnly".into()); self.root.enc(o); } }
        impl Pick for Params { fn pick(r: &mut Rng) -> Self { Self { size: Pick::pick(r), oon: r.b(), root: r.b(), wide: 0 } } }
        #[derive(Clone)] pub struct UserFeatures { @FEAT_DECL@ }
        enc_struct!(UserFeatures { @FEAT_NAMES@ });
        impl Pick for UserFeatures { fn pick(r: &mut Rng) -> Self { Self { @FEAT_PICK@ } } }
        pub struct Decider; impl Decider { pub fn enabled(&self, _: &str) -> bool { false } }
        pub struct Meta { pub length: u64 } pub struct Sequence { pub metadata: Option<Meta> }
        pub struct ScoredPostsQuery { @QUERY_DECL@, pub request_type: RequestType, pub exclude_videos: bool, pub is_bottom_request: bool,
            pub request_context: String, pub has_cached_posts: bool, pub scoring_sequence: Option<Sequence>, pub decider: Option<Decider>,
            pub viewer_nsfw_consumption: Option<content_understanding::NsfwConsumptionLevel> }
        impl ScoredPostsQuery { pub fn is_topic_request(&self) -> bool { false } }
        enc_struct!(ScoredPostsQuery { @QUERY_NAMES@ });
        impl Pick for ScoredPostsQuery { fn pick(r: &mut Rng) -> Self { Self { @QUERY_PICK@, request_type: RequestType::ForYou, exclude_videos: false,
            is_bottom_request: false, request_context: String::new(), has_cached_posts: false, scoring_sequence: None, decider: None, viewer_nsfw_consumption: None } } }
    }
    #[derive(Clone, Copy, PartialEq, Debug)] pub enum Action { Allow, Interstitial, Avoid, Downrank, Drop(u8), Tombstone, NotEvaluated }
    use crate::*;
    impl Enc for Action { fn enc(&self, o: &mut Vec<String>) { match self {
        Action::Drop(x) => { o.push("C:Action::Drop:1".into()); x.enc(o) }, a => o.push(format!("C:Action::{:?}:0", a)) } } }
    impl Pick for Action { fn pick(r: &mut Rng) -> Self {
        [Action::Allow, Action::Interstitial, Action::Avoid, Action::Downrank, Action::Drop(3), Action::Tombstone, Action::NotEvaluated][r.n(7) as usize] } }
}
pub mod filter {
    use crate::*;
    pub trait Filter<Q, C> { fn enable(&self, _: &Q) -> bool { true } fn filter(&self, query: &Q, candidates: Vec<C>) -> FilterResult<C>; }
@RESULT@
    impl<C: Enc> Enc for FilterResult<C> { fn enc(&self, o: &mut Vec<String>) {
        o.push("S:FilterResult:2".into()); o.push("kept".into()); self.kept.enc(o); o.push("removed".into()); self.removed.enc(o) } }
}
pub mod selector {
    pub trait Selector<Q, C> { fn size(&self) -> Option<usize>; fn sort(&self, candidates: Vec<C>) -> Vec<C>;
@SELECT@
    }
@SELECTED@
    use crate::*;
    impl<C: Enc> Enc for SelectResult<C> { fn enc(&self, o: &mut Vec<String>) {
        o.push("S:SelectResult:2".into()); o.push("selected".into()); self.selected.enc(o); o.push("non_selected".into()); self.non_selected.enc(o) } }
    pub struct Sel { pub limit: Option<usize> }
    enc_struct!(Sel { limit });
    impl Selector<u64, u64> for Sel { @SIZE@ @SORT@ }
}
/// The published file with a way in to a private function.
pub mod fair { include!("fair.rs"); pub fn audit(c: &[usize], b: usize) -> Vec<usize> { fair_share_counts(c, b) } }
@TOPK@
pub mod util { pub mod candidates_util { use crate::models::candidate::PostCandidate;
@RELATED@
} }
pub mod candidate_hydrators { pub mod phoenix_reply_ancestors_hydrator { use crate::models::candidate::{pb, PostCandidate};
@PHOENIX@
} }
pub mod filters {
@MODS@
}
use filter::Filter;
use std::panic::AssertUnwindSafe as A;
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut r = Rng(88172645463325252);
    for i in 0..60u64 {
        let q = models::query::ScoredPostsQuery::pick(&mut r);
        let cs: Vec<models::candidate::PostCandidate> = r.many(3 + i % 12, Pick::pick);
        let args = words(&[&q, &cs]);
@CALLS@
        let huge = i % 5 == 4;
        let counts: Vec<usize> = r.many(7, |r| if huge { (u64::MAX / (1 + r.n(6)) - r.n(9)) as usize } else { r.n(40) as usize });
        let budget = if huge && r.b() { usize::MAX - r.n(9) as usize } else { r.n(120) as usize };
        case("fair_share_counts", words(&[&counts, &budget]), A(|| fair::audit(&counts, budget)));
        let sel = selector::Sel { limit: r.opt(|r| r.n(9) as usize) };
        let ids: Vec<u64> = r.many(9, Pick::pick);
        case("Selector::select", words(&[&sel, &0u64, &ids]), A(|| selector::Selector::select(&sel, &0u64, ids.clone())));
    }
    case("TOP_K_CANDIDATES_TO_SELECT", words(&[]), A(|| TOP_K_CANDIDATES_TO_SELECT));
}
"""

VALUE_MAIN = r"""#![allow(warnings)]
extern crate self as rustc_hash;
extern crate self as md5;
pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
/// Only a positive perturbation reaches this, and no case below has one.
pub fn compute(_: String) -> [u8; 16] { unreachable!() }
#[path = "@UP@/xai-value-model/inputs.rs"] pub mod inputs;
#[path = "@UP@/xai-value-model/phoenix_scores.rs"] pub mod phoenix_scores;
pub mod scoring;
pub mod weights;
use inputs::*; use phoenix_scores::*; use scoring::*; use weights::*;
use std::panic::AssertUnwindSafe as A;
@ENC@
@STRUCTS@
enc_struct!(PostFusionMultiplier { author_diversity oon });
enc_struct!(ValueScores { weighted scores });
pub struct Params { @PDECL@ }
impl Params { pub fn get<K: Key>(&self, _: K) -> K::V { K::of(self) } }
pub trait Key { type V; fn of(p: &Params) -> Self::V; }
@KEYS@
impl Pick for Params { fn pick(r: &mut Rng) -> Self { let mut p = Self { @PPICK@ }; p.WeightPerturbationSigma = -(r.n(2) as f64); p } }
impl Params { fn defaults() -> Self { Self { @PDEF@ } } }
impl Enc for Params { fn enc(&self, o: &mut Vec<String>) { o.push(format!("S:Params:{}", @PCOUNT@)); @PENC@ } }
@FROM@
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut r = Rng(2463534242123456789);
    let p = Params::defaults();
    case("vm params", words(&[]), A(|| Params::defaults()));
    case("weights_from_params", words(&[&p, &7u64]), A(|| weights_from_params(&p, 7)));
    for i in 0..60 {
        let p = Params::pick(&mut r);
        case("weights_from_params", words(&[&p, &7u64]), A(|| weights_from_params(&p, 7)));
        let mut w = if i % 3 == 0 { weights_from_params(&Params::defaults(), 7) } else { ValueModelWeights::pick(&mut r) };
        if i % 2 == 0 { w.multiplicative = r.b(); w.not_dwelled_power_exponent = f64::pick(&mut r); w.not_dwelled_power_offset = 0.05; }
        let c = CandidateScoringInputs::pick(&mut r);
        let x = f64::pick(&mut r); let y = f64::pick(&mut r); let z = f64::pick(&mut r);
        let wc = words(&[&w, &c]);
        case("weighted_terms", wc.clone(), A(|| weighted_terms(&w, &c)));
        case("compute_weighted_score", wc.clone(), A(|| compute_weighted_score(&w, &c)));
        case("fuse_heads", wc, A(|| fuse_heads(&w, &c)));
        case("offset_score", words(&[&x, &w]), A(|| offset_score(x, &w)));
        case("unoffset_score", words(&[&x, &w]), A(|| unoffset_score(x, &w)));
        case("diversity_multiplier", words(&[&x, &y, &z]), A(|| diversity_multiplier(x, y, z)));
        let ctx = QueryScoringContext::pick(&mut r);
        case("class_factor_score", words(&[&w, &ctx, &c, &x]), A(|| audit_class(&w, &ctx, &c, x)));
        let cs: Vec<CandidateScoringInputs> = r.many(7, Pick::pick);
        let ids: Vec<u64> = cs.iter().map(|c| c.author_id).collect();
        let ss: Vec<f64> = ids.iter().map(|_| { let v = f64::pick(&mut r); if v.is_nan() { 0.5 } else if r.b() { 1.0 } else { v } }).collect();
        case("author_pool_counts", words(&[&ids, &ss]), A(|| author_pool_counts(&ids, &ss)));
        case("post_fusion_multipliers", words(&[&w, &ctx, &cs, &ss]), A(|| post_fusion_multipliers(&w, &ctx, &cs, &ss)));
        tame(true);
        let mut w = if i % 3 == 0 { weights_from_params(&Params::defaults(), 7) } else { ValueModelWeights::pick(&mut r) };
        w.multiplicative = i % 4 == 3; w.multiplier_pre_offset = i % 5 == 4; w.enable_author_diversity = i % 7 != 6;
        let ctx = QueryScoringContext::pick(&mut r);
        let mut cs: Vec<CandidateScoringInputs> = r.many(12, Pick::pick);
        for (k, c) in cs.iter_mut().enumerate() {
            if i % 2 == 0 || k == 0 { c.cold_start_lift_to_rank = None } if i % 3 == 0 { c.author_exploration_bonus = 0.0 } if i % 4 < 2 { c.weighted_score = None } }
        case("compute_value_scores", words(&[&w, &ctx, &cs]), A(|| compute_value_scores(&w, &ctx, &cs)));
        let ss: Vec<f64> = cs.iter().skip(i % 2).map(|_| f64::pick(&mut r)).collect();
        case("apply_cold_start_decisions", words(&[&ss, &cs]), A(|| apply_cold_start_decisions(&ss, &cs)));
        tame(false);
        let m = PostFusionMultiplier { author_diversity: x, oon: y };
        case("PostFusionMultiplier::apply", words(&[&m, &z]), A(|| m.apply(z)));
    }
}
"""

DRIVER = r"""import SemanticsAudit
open Bridge Bridge.Src SemanticsAudit

/-- Position in the order of `f64::total_cmp`. -/
def rankBits (x : Float) : Int :=
  let b : Int := x.toBits.toNat
  if b < 2 ^ 63 then b else 2 ^ 63 - 1 - b

/-- Hardware floats. `max` returns the operand that is not NaN, as in Rust. -/
def ieee : FloatModel Float where
  lit m e := OfScientific.ofScientific m true e
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  lt a b := a < b
  le a b := a ≤ b
  eq a b := a == b
  max a b := if a.isNaN then b else if b.isNaN then a else if a < b then b else a
  min a b := if a.isNaN then b else if b.isNaN then a else if b < a then b else a
  powf := Float.pow
  finite := Float.isFinite
  nan := Float.isNaN
  negInf := -1 / 0
  ofInt := Float.ofInt
  total a b := compare (rankBits a) (rankBits b)
  sum0 := -0.0

def tyName : IntTy → String
  | .u8 => "u8" | .u32 => "u32" | .u64 => "u64" | .u128 => "u128" | .usize => "usize"
  | .i32 => "i32" | .i64 => "i64" | .lit => "lit"

partial def enc : Val Float → List String
  | .bool b => [s!"b:{b}"]
  | .int t n => [s!"i:{tyName t}:{n}"]
  | .flt x => [if x.isNaN then "f:nan" else if x == 0 then "f:0" else s!"f:{x.toBits}"]
  | .str s => ["s:" ++ s]
  | .none => ["N"]
  | .some v => "O" :: enc v
  | .list vs => s!"L:{vs.length}" :: vs.flatMap enc
  | .tup vs => s!"T:{vs.length}" :: vs.flatMap enc
  | .struct n fs => s!"S:{n}:{fs.length}" :: fs.flatMap fun (f, v) => f :: enc v
  | .ctor n vs => s!"C:{n}:{vs.length}" :: vs.flatMap enc
  | .set _ => ["set"]
  | .map _ => ["map"]
  | .ref .. => ["ref"]
  | .closure _ => ["closure"]

mutual
partial def dec : List String → Option (Val Float × List String)
  | [] => none
  | w :: r => match w.splitOn ":" with
    | ["N"] => some (.none, r)
    | ["O"] => (dec r).map fun (v, r) => (.some v, r)
    | ["b", b] => some (.bool (b == "true"), r)
    | ["i", t, n] => do some (.int (← intTyOf t) (← n.toInt?), r)
    | ["f", "nan"] => some (.flt (0 / 0), r)
    | ["f", n] => do some (.flt (Float.ofBits (← n.toNat?).toUInt64), r)
    | ["s", s] => some (.str s, r)
    | ["L", n] => do let (vs, r) ← decs (← n.toNat?) r; some (.list vs, r)
    | ["T", n] => do let (vs, r) ← decs (← n.toNat?) r; some (.tup vs, r)
    | ["S", s, n] => do let (vs, r) ← flds (← n.toNat?) r; some (.struct s vs, r)
    | ["C", s, "", v, n] => do let (vs, r) ← decs (← n.toNat?) r; some (.ctor (s ++ "::" ++ v) vs, r)
    | _ => none
partial def decs : Nat → List String → Option (List (Val Float) × List String)
  | 0, r => some ([], r)
  | n+1, r => do let (v, r) ← dec r; let (vs, r) ← decs n r; some (v :: vs, r)
partial def flds : Nat → List String → Option (List (String × Val Float) × List String)
  | 0, r => some ([], r)
  | n+1, f :: r => do let (v, r) ← dec r; let (vs, r) ← flds n r; some ((f, v) :: vs, r)
  | _, [] => none
end

def show_ : Res Float (Val Float) → String
  | .ok v _ => " ".intercalate (enc v)
  | .panic => "P"
  | .stuck w => "stuck " ++ w
  | _ => "control"

/-! Linking, written independently of the contexts in the bridge theorems. The
item called `skip` is replaced by a stuck one, to see whether any run needs it. -/
section
variable (skip : String)
def fn' (G : Ctx Float) (n : String) (f : Rs) (self := "Self") : Ctx Float :=
  if n == skip then { G with fns := (n, fun _ _ => .stuck "skipped") :: G.fns } else G.fn n f self
def meth' (G : Ctx Float) (n : String) (f : Rs) : Ctx Float :=
  if n == skip then { G with meths := (n, false, fun _ _ => .stuck "skipped") :: G.meths } else G.meth n f

def filterCtx : Ctx Float :=
  [("has_video", hasVideo), ("should_drop_action", shouldDropAction),
   ("is_labeled_soft_nsfw_out_of_network", isLabeledSoftNsfw),
   ("is_phoenix_home_retrieval", isPhoenixHomeRetrieval),
   ("related_post_ids_iter", relatedPostIdsIter), ("deduplicate", deduplicate),
   ("get_original_tweet_id", getOriginalTweetId), ("get_conversation_id", getConversationId),
   ("should_keep", shouldKeep), ("served_type", servedTypeFn),
   ("group_by_served_type", groupByServedType), ("fair_share_counts", fairShareCounts),
   ("selection_mask", selectionMask)].foldl
    (fun G (n, f) => if n == "get_original_tweet_id" then meth' skip G n f else fn' skip G n f)
    (fn' skip { fm := ieee } "FilterResult::partition" filterResultPartition "FilterResult")

def constOf : Rs → List (String × Val Float)
  | .const n t e | .feature n t e => match eval { fm := ieee } e [] with
    | .ok v _ => if n == skip then [] else [(n, coerce t v)]
    | _ => []
  | .cons a b => constOf a ++ constOf b
  | _ => []

def declOf : Rs → List (String × Rs)
  | .structDecl n fs => if n == skip then [] else [(n, fs)]
  | _ => []

/-- Two helpers of the selector, and `combined`, which the bridge does not embed. -/
def extra (s : String) : Rs := (parseItem s).getD .nil

def selectCtx : Ctx Float :=
  meth' skip (meth' skip { fm := ieee } "size" (extra r##"@SIZE@"##)) "sort" (extra r##"@SORT@"##)

def valueCtx : Ctx Float :=
  [("apply", applyHead), ("product", productHead), ("future_time_5m_term", futureTimeTerm),
   ("weighted_terms", weightedTerms), ("compute_weighted_score", computeWeightedScore),
   ("offset_score", offsetScore), ("unoffset_score", unoffsetScore), ("engage_sum", engageSum),
   ("skip_score", skipScore), ("time_factor", timeFactor),
   ("multiplicative_score", multiplicativeScore), ("oon_applies", oonApplies),
   ("diversity_multiplier", diversityMultiplier), ("author_pool_counts", authorPoolCounts),
   ("fuse_heads", fuseHeads), ("class_factor_score", classFactorScore),
   ("post_fusion_multipliers", postFusionMultipliers), ("add_exploration_bonus", addExplorationBonus),
   ("apply_cold_start_decisions", applyColdStart),
   ("compute_value_scores_with_adjustment", scoresWithAdjustment)].foldl
    (fun G (n, f) => fn' skip G n f)
    ([("combined", extra r##"@COMBINED@"##), ("bidirectional_boost_eligible", boostEligible),
      ("reply_weight_for", replyWeightFor), ("dwell_weight_for", dwellWeightFor),
      ("positive_sum", positiveSum), ("negative_sum", negativeSum), ("total_sum", totalSum),
      ("multiplicative_negative_sum", multNegativeSum), ("multiplicative_total_sum", multTotalSum),
      ("offset_negative_sum", offsetNegativeSum), ("offset_total_sum", offsetTotalSum),
      ("set_multiplicative", setMultiplicative), ("perturbed", perturbed)].foldl
      (fun G (n, f) => meth' skip G n f)
      -- `apply` is also the name of `PostFusionMultiplier::apply`
      { fm := ieee, decls := declOf skip weightsDecl
        meths := [("apply", false, callFn { fm := ieee } "Self" multiplierApply)]
        consts := [negativeScoresOffset, minSkipBase, minNotDwelledOffset, vmMultiplicative].flatMap
          (constOf skip) })
end

def constants : List (String × Val Float) :=
  constOf "" topKCandidates ++
  [("vm params", .struct "Params" (constOf "" vmParams))]

def table : List (String × (String → Ctx Float) × Rs × Bool) :=
  [@TABLE@]

/-- The grammar without the rules in `accepts`. -/
def parseAny (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | some ts => match item (parse fuel) ts with
    | .ok r [] => some r
    | _ => none
  | none => none

def link (p : String → Option Rs) (G : Ctx Float) : List String → Option (Ctx Float × Rs)
  | [] => none
  | [s] => (p s).map (G, ·)
  | s :: t => match p s with
    | some (.fn n (.cons (.param (.var "self") u) ps) rt b) =>
      link p (G.meth n (.fn n (.cons (.param (.var "self") u) ps) rt b)) t
    | some (.fn n ps rt b) => link p (G.fn n (.fn n ps rt b)) t
    | _ => none

def programs : List (String × List String) := [
@PROGRAMS@
]

def flagged (items : List String) : Bool :=
  items.any fun s => !textOk s || match parseAny s with
    | some r => hazards [] [] false r != [] || (owners r).any (!reviewedOwners.contains ·)
    | none => false

def why (items : List String) : String :=
  (items.findSome? fun s => match parseItemD s with
    | .error e => some (if e.startsWith "a restriction" then "restriction" else "syntax")
    | .ok _ => none).getD "not linked"

def main (args : List String) : IO Unit := do
  -- Hypotheses of the bridge theorems that hold for `f64`.
  unless ieee.le (ieee.lit 0 1) (ieee.lit 10 1) && ieee.le (ieee.lit 0 1) (ieee.lit 0 1) &&
      ieee.finite (ieee.lit 0 1) do throw <| IO.userError "float hypotheses"
  let linked := programs.map fun (n, items) =>
    (n, link parseItem { fm := ieee } items, link parseAny { fm := ieee } items, why items, flagged items)
  let mut runs : Array ((String → String) × String × String) := #[]
  for line in ← IO.FS.lines args.head! do
    match line.splitOn "\t" with
    | [name, input, _] =>
      let some (vs, []) := (match input.splitOn " " with
        | n :: r => n.toNat?.bind (decs · r)
        | [] => none) | IO.println s!"{name}\tbad input"
      if let some (mk, f, self) := table.lookup name then
        let vs := if self then Val.ctor "Self" [] :: vs else vs
        let go := fun skip => show_ (callFn (mk skip) "Self" f (vs.map .val) [])
        let r := go ""
        runs := runs.push (go, name, r)
        IO.println s!"{name}\t{r}"
      else if let some v := constants.lookup name then
        IO.println s!"{name}\t{" ".intercalate (enc v)}"
      else match linked.find? (·.1 == name) with
      | some (_, strict, any, w, flag) =>
        let go := fun (G, f) => show_ (callFn G "Self" f (vs.map .val) [])
        IO.println s!"{name}\t{(strict.map go).getD ("refused " ++ w)}\t{(any.map go).getD "refused"}\t{flag}"
      | none => IO.println s!"{name}\tno such function"
    | _ => IO.println "bad line"
  -- Every linked item must matter to some run, so none is linked in vain.
  if let some (_, mk, _) := runs[0]?.bind fun r => table.find? (·.1 == r.2.1) then
    let G := mk ""
    let own := if (G.fns.map (·.1)).contains "fuse_heads" then "ValueModelWeights" :: G.consts.map (·.1) else []
    for n in G.fns.map (·.1) ++ G.meths.map (·.1) ++ own do
      unless n == "apply" || runs.any fun (go, _, r) => go n != r do IO.println s!"UNUSED\t{n}"
"""

# name, items (the last one is called), argument lists written in Rust. An
# optional last entry is Rust that only rustc sees, such as a type or a `use`.
AGREE = [
    ("shadowing", ["fn f(a: u64) -> u64 { let x = a; let y = { let x = x + 1; x * 2 }; x * 100 + y }"], ["3u64"]),
    ("precedence", ["fn f(a: u64, b: u64) -> bool { a + b * 2 - 1 == 6 || a < b && b as f64 / 2.0 > 1.0 && !(a == 3) }"],
     ["1u64, 3u64", "2u64, 9u64", "3u64, 9u64", "9u64, 3u64"]),
    ("subtract_left", ["fn f(a: f64, b: f64, c: f64) -> f64 { a - b - c / b / c * -a }"], ["1.5f64, 3.0f64, 7.0f64"]),
    ("loop_control", ["fn f(xs: Vec<u64>) -> u64 { let mut t: u64 = 0; for x in xs { if x == 2 { continue; } if x > 5 { break; } t += x; } t }"],
     ["vec![1u64, 2, 3, 9, 4]", "vec![2u64]"]),
    ("return_in_loop", ["fn f(xs: Vec<u64>) -> Option<u64> { for (i, x) in xs.iter().enumerate() { if *x == 7 { return Some(i as u64); } } None }"],
     ["vec![1u64, 7, 7]", "vec![1u64]"]),
    ("closure_return", ["fn f(xs: Vec<u64>) -> Vec<bool> { xs.iter().map(|x| { if *x == 1 { return true; } *x > 4 }).collect() }"],
     ["vec![1u64, 2, 5]"]),
    ("closure_state", ["fn twice(mut g: impl FnMut(u64) -> bool) -> bool { let a = g(1); let b = g(2); a && b }",
                       "fn f(a: u64) -> u64 { let mut n: u64 = a; let r = twice(|x| { n = n * 10 + x; x > 1 }); if r { 0 } else { n } }"], ["4u64"]),
    ("short_circuit", ["fn f(xs: Vec<u64>) -> u64 { let mut n: u64 = 0; let r = xs.iter().any(|x| { n += 1; *x == 2 }); if r && n < 9 { n } else { 99 } }"],
     ["vec![1u64, 2, 3]", "vec![1u64]"]),
    ("question", ["fn f(a: Option<u64>, b: Option<u64>) -> Option<u64> { let c = a? + 1; Some(c * b?) }"],
     ["Some(2u64), Some(3u64)", "None::<u64>, Some(3u64)", "Some(2u64), None::<u64>"]),
    ("let_else", ["fn f(a: Option<u64>) -> u64 { let Some(x) = a else { return 77; }; x + 1 }"], ["Some(1u64)", "None::<u64>"]),
    ("let_chain", ["fn f(a: Option<u64>, b: u64) -> u64 { if let Some(x) = a && x > b { x - b } else { b } }"],
     ["Some(9u64), 4u64", "Some(1u64), 4u64", "None::<u64>, 4u64"]),
    ("guards", ["fn f(a: Option<u64>) -> u64 { match a { Some(x) if x > 5 => 1, Some(3 | 4) => 2, Some(x) => x * 10, None => 3 } }"],
     ["Some(9u64)", "Some(4u64)", "Some(2u64)", "None::<u64>"]),
    ("division", ["fn f(a: i64, b: i64) -> i64 { a / b * 100 + a % b }"], ["-7i64, 2i64", "7i64, -2i64", "1i64, 0i64", "i64::MIN, -1i64"]),
    ("overflow", ["fn f(a: u64, b: u64) -> u64 { a * b - 1 }"], ["u64::MAX, 2u64", "0u64, 5u64", "3u64, 5u64"]),
    ("casts", ["fn f(a: i64) -> Vec<u64> { vec![a as u64, a as u32 as u64, a as i32 as u64, a as u8 as u64] }"],
     ["-1i64", "4294967297i64", "2147483648i64", "i64::MIN"]),
    ("stable_sort", ["fn f(xs: Vec<(u64, u64)>) -> Vec<(u64, u64)> { let mut v = xs; v.sort_by(|a, b| b.0.cmp(&a.0)); v }"],
     ["vec![(1u64, 1u64), (2, 2), (1, 3), (2, 4), (1, 5)]"]),
    ("nested_places", ["fn f(xs: Vec<Vec<u64>>) -> Vec<Vec<u64>> { let mut v = xs; v[1].push(8); v[0][1] += 5; let old = std::mem::replace(&mut v[0], vec![]); v.push(old); v }"],
     ["vec![vec![1u64, 2], vec![3]]", "vec![vec![1u64], vec![3]]"]),
    ("split", ["fn f(xs: Vec<Vec<u64>>, n: usize) -> Vec<Vec<u64>> { let mut v = xs; let (a, b) = v.split_at_mut(n); a[0].append(&mut b[0]); v }"],
     ["vec![vec![1u64], vec![2], vec![3]], 1usize", "vec![vec![1u64], vec![2], vec![3]], 2usize", "vec![vec![1u64]], 4usize"]),
    ("map_entry", ["fn f(xs: Vec<u64>) -> Vec<u64> { let mut m: FxHashMap<u64, u64> = FxHashMap::default(); let mut o: Vec<u64> = Vec::new(); for x in xs { match m.entry(x) { Entry::Occupied(e) => { o.push(*e.get()); } Entry::Vacant(e) => { e.insert(x * 10); } } if let Some(v) = m.get_mut(&x) { *v += 1; } } o }"],
     ["vec![3u64, 3, 4, 3, 4]"]),
    ("set_insert", ["fn f(xs: Vec<u64>) -> Vec<bool> { let mut s: HashSet<u64> = HashSet::new(); let mut o: Vec<bool> = Vec::new(); for x in xs { o.push(s.insert(x)); } o }"],
     ["vec![3u64, 3, 4, 3]"]),
    ("float_compare", ["fn f(a: f64, b: f64) -> Vec<bool> { vec![a < b, a <= b, a > b, a >= b, a == b, a != b, a.partial_cmp(&b).is_none(), a.is_finite()] }"],
     ["1.0f64, 2.0f64", "f64::NAN, 1.0f64", "f64::INFINITY, 1.0f64", "-0.0f64, 0.0f64"]),
    ("clamp", ["fn f(a: f64, b: f64, c: f64) -> f64 { a.clamp(b, c) }"], ["5.0f64, 0.0f64, 1.0f64", "f64::NAN, 0.0f64, 1.0f64", "1.0f64, 2.0f64, 1.0f64"]),
    ("struct_update", ["fn f(a: u64) -> u64 { let mut p = (a, 2u64); p.0 += p.1; let (x, y) = p; x * 10 + y }"], ["5u64"]),
    ("index_order", ["fn f(a: usize) -> Vec<u64> { let mut i: usize = a; let mut v: Vec<u64> = vec![0u64, 0, 0]; v[i] = { i += 1; 7 }; v }"], ["0usize"]),
    ("opassign_order", ["fn f(a: usize) -> Vec<u64> { let mut i: usize = a; let mut v: Vec<u64> = vec![1u64, 2, 3]; v[i] += { i += 1; 7 }; v }"], ["0usize"]),
    ("let_else_loop", ["fn f(xs: Vec<Option<u64>>) -> u64 { let mut t: u64 = 0; for x in xs { let Some(y) = x else { continue; }; t += y; } t }"], ["vec![Some(1u64), None, Some(4)]"]),
    ("reversed_range", ["fn f(a: usize) -> usize { let mut c: usize = 0; for i in a..2 { c += 1; } c }"], ["5usize"]),
    ("float_neg_zero", ["fn f(xs: Vec<f64>) -> f64 { let s: f64 = xs.iter().sum(); 1.0 / s }"], ["Vec::<f64>::new()"]),
    ("ref_binding_by_value", ["fn f(a: u64) -> Vec<(u64, u64)> { let mut v: Vec<(u64, u64)> = vec![(a, 1)]; for (x, y) in &mut v { *y += *x; } v }"], ["2u64"]),
    ("clone_ref", ["fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; let r = &mut v; let ys = r.clone(); r[0] = 9; ys }"], ["1u64"]),
    ("param_iter", ["fn inner(xs: &mut Vec<u64>) -> Vec<u64> { let ys: Vec<u64> = xs.iter().copied().collect(); xs[0] = 9; ys }", "fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; inner(&mut v) }"], ["1u64"]),
    ("deref_param_assign", ["fn inner(xs: &mut Vec<u64>) { *xs = vec![4u64]; }", "fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; inner(&mut v); v }"], ["1u64"]),
    ("early_return_out", ["fn inner(x: &mut u64) -> bool { *x += 1; if *x > 3 { return true; } *x += 10; false }", "fn f(a: u64) -> u64 { let mut n: u64 = a; let b = inner(&mut n); n }"], ["5u64"]),
    ("question_out", ["fn inner(x: &mut u64, o: Option<u64>) -> Option<u64> { *x += 1; let y = o?; *x += y; Some(1) }", "fn f(a: u64) -> u64 { let mut n: u64 = a; let b = inner(&mut n, None); n }"], ["5u64"]),
    ("neg_literal", ["fn f(a: i64) -> i64 { let x = -5; let y = x + 7; y * a }"], ["3i64"]),
    ("int_pattern", ["fn f(a: u64) -> u64 { match a { 0 | 1 => 5, 2 => 6, _ => 7 } }"], ["2u64"]),
    ("ref_iter_enumerate", ["fn f(a: u64) -> u64 { let mut v: Vec<u64> = vec![a, 2]; let r = &mut v; let m = r.iter().copied().min(); r[0] = 0; m.unwrap_or(7) }"], ["1u64"]),
]
# One input each, then the outcome: `agrees`, `refused restriction` for a rule in
# `accepts`, `refused syntax` for the lexer or grammar, or `stuck` with its reason.
# `eval` once returned a wrong value for each of these.
FIXED = [
    ("loop_over_parameter", ["fn bump(xs: &mut Vec<u64>) { for x in xs { *x += 1; } }", "fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; bump(&mut v); v }"], "1u64", "refused restriction"),
    ("effect_in_filter", ["fn ap(mut g: impl FnMut(u64) -> bool) -> u64 { let xs: Vec<u64> = vec![1u64, 2, 3]; let mut it = xs.iter().filter(|x| g(**x)); it.next().copied().unwrap_or(0) }", "fn f(a: u64) -> u64 { let mut n: u64 = a; let r = ap(|x| { n += 1; x > 0 }); r * 100 + n }"], "5u64", "refused restriction"),
    ("implicit_reborrow", ["fn inner(xs: &mut Vec<u64>) { xs.push(7); }", "fn outer(xs: &mut Vec<u64>) { inner(xs); }", "fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; outer(&mut v); v }"], "1u64", "refused restriction"),
    ("untyped_subtract", ["fn f(n: u64) -> bool { let mut k = 0; if n == 99 { k = n; } k - 1 < n }"], "5u64", "stuck literal type"),
    ("untyped_index", ["fn f(a: u64) -> u64 { let xs: Vec<u64> = vec![a, 8]; let mut i = 0; if a == 9 { i = 1; } xs[i - 1] }"], "5u64", "stuck literal type"),
    ("untyped_result", ["fn f(a: u8) -> u8 { let mut x = 255; if a == 9 { x = a; } x += 1; x }"], "1u8", "stuck literal type"),
    ("hex_literal", ["fn f(a: u64) -> u64 { a + 0x10 }"], "2u64", "refused syntax"),
    ("turbofish_set", ["fn f(xs: Vec<u64>) -> usize { xs.into_iter().collect::<HashSet<u64>>().len() }"], "vec![1u64, 1]", "refused restriction"),
    ("qualified_set", ["fn f(xs: Vec<u64>) -> usize { let s: std::collections::HashSet<u64> = xs.into_iter().collect(); s.len() }"], "vec![1u64, 1]", "refused restriction"),
    ("btree_set", ["fn f(xs: Vec<u64>) -> usize { let s: BTreeSet<u64> = xs.into_iter().collect(); s.len() }"], "vec![1u64, 1]", "refused restriction"),
    ("tuple_contains", ["fn f(a: u64) -> bool { let v: Vec<(u64, u64)> = vec![(a, 2)]; v.contains(&(a, 2)) }"], "1u64", "stuck key comparison"),
    ("reference_contains", ["fn f(a: u64) -> bool { let ys: Vec<u64> = vec![a]; let mut xs: Vec<u64> = vec![a]; let mut r = false; for x in &mut xs { r = ys.contains(x); } r }"], "1u64", "refused restriction"),
    ("negative_range", ["fn f(a: i64) -> i64 { let mut c: i64 = 0; for _ in a..3 { c += 1; } c }"], "-3i64", "stuck .."),
    ("min_remainder", ["fn f(a: i64) -> i64 { let b: i64 = -1; a % b }"], "i64::MIN", "agrees"),
    ("empty_float_sum", ["fn f(xs: Vec<f64>) -> f64 { xs.iter().sum() }"], "Vec::<f64>::new()", "agrees"),
    ("move_copy", ["fn ap(mut g: impl FnMut(u64) -> bool) -> bool { g(1) }", "fn f(a: u64) -> u64 { let mut n: u64 = a; ap(move |x| { n += x; true }); n }"], "5u64", "refused syntax"),
    ("iterator_reused", ["fn f(xs: Vec<u64>) -> u64 { let mut it = xs.iter(); let b = it.any(|x| *x == 1); if b { it.next().copied().unwrap_or(0) } else { 9 } }"], "vec![1u64, 2]", "refused restriction"),
    ("reference_to_closure", ["fn ap(mut g: impl FnMut(&mut u64) -> bool) -> u64 { let mut z: u64 = 1; g(&mut z); z }", "fn f(a: u64) -> u64 { let mut n: u64 = a; let r = ap(|x| { *x += 5; true }); n += 0; r * 100 + n }"], "3u64", "refused restriction"),
    ("entry_insert_result", ["fn f(a: u64) -> u64 { let mut m: FxHashMap<u64, u64> = FxHashMap::default(); match m.entry(a) { Entry::Occupied(e) => *e.get(), Entry::Vacant(e) => *e.insert(5) } }"], "1u64", "agrees"),
    ("lazy_extract_if", ["fn f(xs: Vec<u64>) -> usize { let mut v = xs; let _ = v.extract_if(.., |x| *x == 1); v.len() }"], "vec![1u64, 2]", "refused restriction"),
]
# Never known to be wrong. `eval` gives no answer although Rust has one.
NO_ANSWER = [
    ("i8_overflow", ["fn f(a: u64) -> bool { let x: i8 = 100; let y: i8 = 27; let z = x + y; z + 1 > 0 }"], "1u64", "stuck literal type"),
    ("u8_literal_sum", ["fn f(a: u8) -> u8 { let xs = vec![100, 27, 1]; let mut s = 0; for x in xs { s += x; } if a == 0 { s = a; } s }"], "1u8", "stuck literal type"),
    ("option_take", ["fn f(a: u64) -> u64 { let mut o = Some(a); let b = o.take(); if o.is_some() { 1 } else { 2 } }"], "1u64", "stuck take"),
    ("matched_ref_param", ["fn inner(o: &mut Option<u64>) { match &mut *o { Some(x) => { *x = 5; } None => {} } }", "fn f(a: u64) -> u64 { let mut o = Some(a); inner(&mut o); o.unwrap_or(0) }"], "1u64", "stuck match"),
    ("closure_nested_effect", ["fn ap(mut g: impl FnMut(u64) -> bool) -> bool { g(1) }", "fn f(a: u64) -> u64 { let xs: Vec<u64> = vec![a, 2, 3]; let mut n: u64 = 0; let r = &mut n; let mut it = xs.iter().filter(|x| { *r += 1; true }); let y = it.next(); n }"], "1u64", "stuck filter"),
    ("nested_ref_push", ["fn inner(xs: Vec<&mut u64>) { for x in xs { *x += 1; } }", "fn f(a: u64) -> u64 { let mut n: u64 = a; inner(vec![&mut n]); n }"], "1u64", "refused restriction"),
    ("cast_chain", ["fn f(a: f64) -> u64 { a as u64 }"], "2.5f64", "stuck as"),
    ("nan_sort", ["fn f(xs: Vec<f64>) -> Vec<f64> { let mut v = xs; v.sort_by(|a, b| b.partial_cmp(a).unwrap_or(Ordering::Equal)); v }"], "vec![1.0f64, f64::NAN, 2.0]", "stuck sort_by"),
    ("lazy_panic", ["fn f(a: u64) -> u64 { let xs: Vec<u64> = vec![a, 0]; let mut it = xs.iter().map(|x| 6 / *x); it.next().unwrap_or(0) }"], "2u64", "stuck lazy panic"),
]
# An audit found that `eval` gave each of these the wrong value in the fifth column.
# The fourth is the outcome required now. Where a rule in `accepts` refuses the
# program, `eval` must still give the old value once the rule is bypassed. So each
# case tests the rule, and is not refused for some other reason. An optional last
# entry is Rust that only rustc sees.
REPAIRED = [
    ("ref_in_tuple", ["fn f(a: u64) -> u64 { let mut n: u64 = a; let t = (&mut n, 1u64); *t.0 = 5; n }"], "1u64", "refused restriction", "i:u64:1"),
    ("ref_in_vec", ["fn f(a: u64) -> u64 { let mut n: u64 = a; let mut q: Vec<&mut u64> = Vec::new(); q.push(&mut n); *q[0] = 5; n }"], "1u64", "refused restriction", "i:u64:1"),
    ("ref_in_option_param", ["fn inner(o: Option<&mut u64>) { if let Some(x) = o { *x = 5; } }", "fn f(a: u64) -> u64 { let mut n: u64 = a; inner(Some(&mut n)); n }"], "1u64", "refused restriction", "i:u64:1"),
    ("ref_from_closure", ["fn ap<'a>(g: impl FnOnce() -> &'a mut u64) -> u64 { let z: u64 = 1; let r = g(); *r += 1; z }", "fn f(a: u64) -> u64 { let mut n: u64 = a; let r = ap(|| &mut n); r * 100 + n }"], "5u64", "refused restriction", "i:u64:205"),
    ("ref_option_to_closure", ["fn ap(mut g: impl FnMut(Option<&mut u64>) -> bool) -> u64 { let mut z: u64 = 1; g(Some(&mut z)); z }", "fn f(a: u64) -> u64 { let mut n: u64 = a; let r = ap(|o| { if let Some(x) = o { *x += 5; } true }); n += 0; r * 100 + n }"], "3u64", "refused restriction", "i:u64:108"),
    ("param_in_tuple", ["fn inner(xs: &mut Vec<u64>) { let t = (xs, 1u64); t.0.push(7); }", "fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; inner(&mut v); v }"], "1u64", "refused restriction", "L:1 i:u64:1"),
    ("param_in_block", ["fn inner(xs: &mut Vec<u64>) { let r = { xs }; r.push(7); }", "fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; inner(&mut v); v }"], "1u64", "refused restriction", "L:1 i:u64:1"),
    ("param_in_if", ["fn inner(xs: &mut Vec<u64>, ys: &mut Vec<u64>, b: bool) { let r = if b { xs } else { ys }; r.push(7); }", "fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; let mut w: Vec<u64> = vec![]; inner(&mut v, &mut w, true); v }"], "1u64", "refused restriction", "L:1 i:u64:1"),
    ("param_in_struct", ["fn mk<'a>(x: &'a mut u64) -> W<'a> { W { r: x } }", "fn f(a: u64) -> u64 { let mut n: u64 = a; let w = mk(&mut n); *w.r = 5; n }"], "1u64", "refused restriction", "i:u64:1", "pub struct W<'a> { r: &'a mut u64 }"),
    ("copied_through_ref", ["fn f(a: u64) -> u64 { let mut v: Vec<u64> = vec![a]; let r = &mut v; let ys: Vec<u64> = r.iter().copied().collect(); r[0] = 9; ys[0] + 0 }"], "1u64", "agrees", "i:u64:9"),
    ("copied_result_ref", ["fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a]; let r = &mut v; let ys: Vec<u64> = r.iter().copied().collect(); ys }"], "1u64", "agrees", "L:1 ref"),
    ("for_mut_iterator", ["fn f(xs: Vec<u64>) -> u64 { let mut it = xs.iter(); for x in &mut it { if *x == 2 { break; } } it.next().copied().unwrap_or(0) }"], "vec![1u64, 2, 3]", "refused restriction", "i:u64:1"),
    ("zip_mut_iterator", ["fn f(xs: Vec<u64>) -> u64 { let ys: Vec<u64> = vec![1u64]; let mut it = xs.iter(); let zs: Vec<(u64, u64)> = ys.iter().copied().zip(&mut it).map(|(a, b)| (a, *b)).collect(); it.next().copied().unwrap_or(0) }"], "vec![1u64, 2, 3]", "refused restriction", "i:u64:1"),
    ("bump_in_lazy", ["fn bump(k: &mut u64) -> bool { *k += 1; true }", "fn f(a: u64) -> u64 { let xs: Vec<u64> = vec![a, 2, 3]; let mut n: u64 = 0; let r = &mut n; let mut it = xs.iter().filter(|x| bump(r)); let y = it.next(); n }"], "1u64", "refused restriction", "i:u64:3"),
    ("generic_closure", ["fn ap<F: FnMut(u64) -> bool>(mut g: F) -> u64 { let xs: Vec<u64> = vec![1u64, 2, 3]; let mut it = xs.iter().filter(|x| g(**x)); it.next().copied().unwrap_or(0) }", "fn f(a: u64) -> u64 { let mut n: u64 = a; let r = ap(|x| { n += 1; x > 0 }); r * 100 + n }"], "5u64", "refused restriction", "i:u64:108"),
    ("four_tuple", ["fn f(a: u64) -> u64 { let mut xs: Vec<(u64, u64, u64, u64)> = vec![(a, 2, 3, 4)]; for (p, q, r, s) in &mut xs { *s = 9; } let mut o: u64 = 0; for (p, q, r, s) in xs { o = r * 10 + s; } o }"], "1u64", "agrees", "i:u64:94"),
    ("const_one_letter", ["fn f(a: u64) -> bool { N == M }"], "1u64", "stuck N", "b:false", "const N: u64 = 3; const M: u64 = 3;"),
    ("imported_variant", ["fn f(a: u64) -> bool { Less == Ordering::Less }"], "1u64", "stuck Less", "b:false", "use std::cmp::Ordering::*; use std::cmp::Ordering;"),
    ("imported_variant_match", ["fn f(a: u64) -> u64 { match a.cmp(&5) { Less => 1, _ => 2 } }"], "1u64", "stuck match", "i:u64:2", "use std::cmp::Ordering::*;"),
    ("imported_entry", ["fn f(a: u64) -> u64 { let mut m: FxHashMap<u64, u64> = FxHashMap::default(); m.insert(a, 4); match m.entry(a) { Occupied(e) => *e.get(), _ => 0 } }"], "1u64", "stuck match", "i:u64:0", "use std::collections::hash_map::Entry::*;"),
    ("field_set", ["fn mk(xs: Vec<u64>) -> K { let x = xs.into_iter().collect(); K { kept: x } }", "fn f(xs: Vec<u64>) -> usize { let k = mk(xs); k.kept.len() }"], "vec![1u64, 1]", "refused restriction", "i:usize:2", "pub struct K { kept: HashSet<u64> }"),
    ("block_comment", ["fn f(a: u64, b: u64) -> u64 { a /* b // */\n }"], "8u64, 2u64", "refused syntax", "i:u64:4"),
    ("default_value", ["fn f(a: u64) -> u64 { let x: u64 = Default::default(); x }"], "1u64", "refused restriction", "C:Default::default:0"),
    ("two_constants", ["fn f(a: u64) -> bool { W::Aa == W::Bb }"], "1u64", "stuck W::Aa", "b:false", "pub struct W; impl W { const Aa: u64 = 3; const Bb: u64 = 3; }"),
    ("renamed_type", ["fn f(a: u64) -> bool { O::Less == Ordering::Less }"], "1u64", "stuck O::Less", "b:false", "use std::cmp::Ordering as O;"),
    ("custom_equality", ["fn f(a: u64) -> bool { E::Aa == E::Bb }"], "1u64", "stuck E::Aa", "b:false", "pub enum E { Aa, Bb } impl PartialEq for E { fn eq(&self, _: &E) -> bool { true } }"),
]
# Variants of the programs above, written along with the rules. Same columns, with
# None where the old `eval` was not wrong.
VARIANTS = [
    ("take_from_ref", ["fn f(xs: Vec<u64>) -> u64 { let mut it = xs.iter(); let r = &mut it; let ys: Vec<u64> = r.take(1).copied().collect(); it.next().copied().unwrap_or(0) }"], "vec![1u64, 2, 3]", "refused restriction", "i:u64:1"),
    ("loop_over_ref", ["fn f(xs: Vec<u64>) -> u64 { let mut it = xs.iter(); let r = &mut it; for x in r { if *x == 2 { break; } } it.next().copied().unwrap_or(0) }"], "vec![1u64, 2, 3]", "refused restriction", "i:u64:1"),
    ("loop_shadowed_vec", ["fn f(xs: Vec<u64>) -> u64 { let v: Vec<u64> = xs; let mut v = v.iter(); for x in &mut v { if *x == 2 { break; } } v.next().copied().unwrap_or(0) }"], "vec![1u64, 2, 3]", "refused restriction", "i:u64:1"),
    ("zip_ref", ["fn f(xs: Vec<u64>) -> u64 { let ys: Vec<u64> = vec![1u64]; let mut it = xs.iter(); let r = &mut it; let zs: Vec<(u64, u64)> = ys.iter().copied().zip(r).map(|(a, b)| (a, *b)).collect(); it.next().copied().unwrap_or(0) }"], "vec![1u64, 2, 3]", "refused restriction", "i:u64:1"),
    ("chain_mut_iterator", ["fn f(xs: Vec<u64>) -> u64 { let ys: Vec<u64> = vec![1u64]; let mut it = xs.iter(); let zs: Vec<&u64> = ys.iter().chain(&mut it).collect(); it.next().copied().unwrap_or(0) }"], "vec![1u64, 2, 3]", "refused restriction", "i:u64:1"),
    ("once_ref", ["fn f(a: u64) -> u64 { let mut n: u64 = a; for x in std::iter::once(&mut n) { *x = 5; } n }"], "1u64", "refused restriction", None),
    ("mut_pattern", ["fn f(a: u64) -> u64 { let mut n: u64 = a; let &mut x = &mut n; n = 5; x * 10 + n }"], "1u64", "refused syntax", "i:u64:55"),
    ("one_tuple", ["fn f(a: u64) -> (u64,) { (a,) }"], "1u64", "agrees", "i:u64:1"),
    ("one_tuple_pattern", ["fn f(a: u64) -> u64 { let t = (a,); let (x,) = t; x + t.0 }"], "4u64", "agrees", None),
    ("four_tuple_places", ["fn f(a: u64) -> u64 { let mut t = (a, 2u64, 3u64, 4u64, 5u64); t.3 += 5; let r = &mut t; r.4 = 7; let (p, q, x, y, z) = &mut t; *y += 1; t.3 * 100 + t.4 * 10 + t.2 }"], "1u64", "agrees", None),
    ("ref_from_get_mut", ["fn inner(o: Option<impl std::ops::DerefMut<Target = u64>>) { if let Some(mut x) = o { *x = 5; } }", "fn f(a: u64) -> u64 { let mut m: FxHashMap<u64, u64> = FxHashMap::default(); m.insert(a, 1); inner(m.get_mut(&a)); m.get(&a).copied().unwrap_or(0) }"], "1u64", "refused restriction", None),
    ("get_mut_kept", ["fn f(a: u64) -> u64 { let mut m: FxHashMap<u64, u64> = FxHashMap::default(); m.insert(a, 1); let o = m.get_mut(&a); let t = (o, 1u64); if let Some(x) = t.0 { *x = 5; } m.get(&a).copied().unwrap_or(0) }"], "1u64", "refused restriction", None),
    ("element_in_tuple", ["fn f(a: u64) -> Vec<u64> { let mut v: Vec<u64> = vec![a, 2]; for x in &mut v { let t = (x, 1u64); *t.0 += 5; } v }"], "1u64", "refused restriction", None),
    ("vacant_result_kept", ["fn f(a: u64) -> u64 { let mut m: FxHashMap<u64, u64> = FxHashMap::default(); match m.entry(a) { Entry::Vacant(e) => { let t = (e.insert(5), 1u64); *t.0 += 1; } Entry::Occupied(e) => {} } m.get(&a).copied().unwrap_or(0) }"], "1u64", "refused restriction", None),
    ("extract_if_writes", ["fn f(xs: Vec<u64>) -> Vec<u64> { let mut v = xs; let r: Vec<u64> = v.extract_if(.., |x| { *x += 1; *x == 2 }).collect(); v }"], "vec![1u64, 2]", "refused restriction", "L:1 i:u64:2"),
    ("extract_if_matches", ["fn f(xs: Vec<Option<u64>>) -> Vec<Option<u64>> { let mut v = xs; let r: Vec<Option<u64>> = v.extract_if(.., |x| { if let Some(y) = x { *y = 9; } false }).collect(); v }"], "vec![Some(1u64)]", "refused restriction", "L:1 O i:u64:1"),
    ("closure_renamed", ["fn ap(g: impl Fn(u64) -> u64, h: impl Fn(u64) -> u64) -> u64 { let g = h; g(1) }", "fn f(a: u64) -> u64 { ap(|x| x + 1, |x| x + 7) }"], "1u64", "refused restriction", None),
    ("closure_forwarded", ["fn g(x: u64) -> u64 { x + 100 }", "fn inner(g: impl Fn(u64) -> u64) -> u64 { g(1) }", "fn outer(h: impl Fn(u64) -> u64) -> u64 { inner(h) }", "fn f(a: u64) -> u64 { outer(|x| x + 7) }"], "1u64", "stuck parameters", "i:u64:101"),
    ("lazy_method", ["fn bump(&mut self) -> bool { self.n += 1; true }", "fn f(a: u64) -> u64 { let xs: Vec<u64> = vec![a, 2, 3]; let mut c = C { n: 0 }; let mut it = xs.iter().filter(|x| c.bump()); let y = it.next(); c.n }"], "1u64", "refused restriction", "i:u64:3", "pub struct C { n: u64 }"),
    ("lazy_method_library_name", ["fn first(&mut self) -> bool { self.n += 1; true }", "fn f(a: u64) -> u64 { let xs: Vec<u64> = vec![a, 2, 3]; let mut c = C { n: 0 }; let mut it = xs.iter().filter(|x| c.first()); let y = it.next(); c.n }"], "1u64", "stuck first", "i:u64:3", "pub struct C { n: u64 }"),
    ("where_closure", ["fn ap<F>(mut g: F) -> u64 where F: FnMut(Option<&mut u64>) -> bool { let mut z: u64 = 1; g(Some(&mut z)); z }", "fn f(a: u64) -> u64 { ap(|o| { if let Some(x) = o { *x += 5; } true }) }"], "3u64", "refused restriction", None),
    ("tuple_struct_name", ["fn f(a: u64) -> W { W(a) }"], "1u64", "stuck W", None, "pub struct W(pub u64); impl Enc for W { fn enc(&self, o: &mut Vec<String>) { self.0.enc(o) } }"),
    ("returned_variant", ["fn f(a: u64) -> bool { let x = a.cmp(&5); x == Less }"], "1u64", "stuck Less", "b:false", "use std::cmp::Ordering::*;"),
    ("constant_pattern", ["fn f(a: u64) -> u64 { match a { N => 1, _ => 2 } }"], "3u64", "stuck match", None, "const N: u64 = 3;"),
    ("ordering_constant", ["fn f(a: u64) -> bool { Ordering::Aa == Ordering::Bb }"], "1u64", "stuck Ordering::Aa", "b:false", "pub struct Ordering; impl Ordering { const Aa: u64 = 3; const Bb: u64 = 3; }"),
    ("get_constant", ["fn get(&self, k: u64) -> u64 { k }", "fn f(a: u64) -> u64 { let c = C { n: 0 }; c.get(N) }"], "1u64", "stuck N", "C:N:0", "pub struct C { n: u64 } const N: u64 = 3;"),
    ("kept_set", ["fn mk(xs: Vec<u64>) -> Kept { let kept = xs.into_iter().collect(); Kept { kept } }", "fn f(xs: Vec<u64>) -> usize { let k = mk(xs); k.kept.len() }"], "vec![1u64, 1]", "refused restriction", "i:usize:2", "pub struct Kept { kept: HashSet<u64> }"),
    ("nested_comment", ["fn f(a: u64, b: u64) -> u64 { a /* /* */ + 5 */ + b }"], "8u64, 2u64", "refused syntax", None),
    ("default_argument", ["fn inner(x: u64) -> u64 { x }", "fn f(a: u64) -> u64 { inner(Default::default()) }"], "1u64", "refused restriction", "C:Default::default:0"),
]
# Embedded items that no comparison runs.
NOT_RUN = {"ageFilter"}  # Reads the clock.
DECLARATIONS = {"filterResultDecl", "contextDecl", "scoresDecl", "inputsDecl"}  # Nothing to run.
# Results left with an integer whose type `eval` never fixed. The numbers agree.
UNTYPED = {"author_pool_counts"}
# Types that a file could rename on import. See `embedded_owners`.
OWNERS = ["Ordering", "Entry", "ServedType", "Action"]


def run(args, cwd=None, **env):
    done = subprocess.run([str(a) for a in args], cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, env={**os.environ, **env})
    if done.returncode:
        raise SystemExit(f"{' '.join(map(str, args))}\n{done.stdout[-5000:]}")
    return done.stdout


def embedded():
    """{name: (upstream path, text)}, read from the generated Lean files."""
    items = {}
    for part in PARTS:
        text = (ROOT / "Bridge" / f"{part}.lean").read_text()
        for path, name, body in re.findall(r'^-- (\S+)[^\n]*\nrust_items? (\w+) r##"(.*?)"##$', text, re.M | re.S):
            items[name] = (path, body)
        if len(re.findall(r"^rust_items? ", text, re.M)) != len(re.findall(r'^-- \S+.*\nrust_items? ', text, re.M)):
            raise SystemExit(f"{part}.lean has an item without a source path")
    return items


def check_text(items, up):
    for name, (path, body) in items.items():
        text = (up / path).read_text().split("#[cfg(test)]")[0]
        if text.count(body) != 1:
            raise SystemExit(f"{name}: its text occurs {text.count(body)} times in {path}")
    weights = (up / "xai-value-model/weights.rs").read_text()
    if not re.search(r"#\[derive\([^)]*\bDefault\b[^)]*\)\]\npub struct ValueModelWeights", weights):
        raise SystemExit("ValueModelWeights no longer derives Default, which `fillDefault` assumes")
    # `eval` takes an untyped `collect` stored in one of these fields for a `Vec`.
    vecs = {}
    for path, name in (("candidate-pipeline/filter.rs", "FilterResult<C>"), ("xai-value-model/scoring.rs", "ValueScores")):
        fields = re.findall(r"^    pub (\w+): (\w+)", item(up, path, f"pub struct {name} {{"), re.M)
        if len(fields) != 2 or {kind for _, kind in fields} != {"Vec"}:
            raise SystemExit(f"{name} has a field that is not a Vec: {fields}")
        vecs[name.split("<")[0]] = [f for f, _ in fields]
    # `eval` compares constructors by name, which needs the derived equality.
    # `ServedType` is generated from a schema that is not published.
    models = (up / "visibility-filtering-client/models.rs").read_text()
    if not re.search(r"#\[derive\([^)]*\bPartialEq\b[^)]*\)\]\n(?:#\[serde[^\n]*\n)?pub enum Action \{", models):
        raise SystemExit("Action no longer derives PartialEq")
    # The lists that `eval` and `accepts` trust.
    semantics, syntax = ((ROOT / f"Bridge/{f}.lean").read_text() for f in ("Semantics", "Syntax"))
    listed = re.findall(r'"(\w+)::(\w+)"', semantics.split("def variants")[1].split("]")[0])
    body = item(up, "visibility-filtering-client/models.rs", "pub enum Action {")
    declared = re.findall(r"^    (\w+)", body, re.M)
    if {t for t, _ in listed} != set(OWNERS) or {v for t, v in listed if t == "Action"} != set(declared):
        raise SystemExit(f"`variants` does not list the variants of Action: {declared}")
    trusted = re.findall(r'\("(\w+)", "(\w+)"\)', syntax.split("def vecFields")[1].split("]")[0])
    if sorted(trusted) != sorted((o, f) for n, fs in vecs.items() for o in ([n, "Self"] if n == "FilterResult" else [n]) for f in fs):
        raise SystemExit(f"`vecFields` differs from the declarations: {trusted}")
    for path in {path for path, _ in items.values()}:
        if found := re.findall(rf"\bas ({'|'.join(OWNERS)})\b|\b(?:{'|'.join(OWNERS)}) as \w+", (up / path).read_text().split("#[cfg(test)]")[0]):
            raise SystemExit(f"{path} renames {found} on import")


def item(up, path, first):
    """A braced item with the given first line, by indentation."""
    text = (up / path).read_text()
    found = re.findall(rf"^{re.escape(first)}.*?^{re.match(' *', first)[0]}}}$", text, re.M | re.S)
    if len(found) != 1:
        raise SystemExit(f"{path}: {first!r} occurs {len(found)} times")
    return found[0]


def fill(text, **parts):
    for key, value in parts.items():
        text = text.replace(f"@{key}@", value)
    return text


def filter_program(up, tmp, items):
    hm = up / "home-mixer"
    for path, fields in (("candidate", CANDIDATE), ("user_features", FEATURES), ("query", QUERY)):
        text = (hm / f"models/{path}.rs").read_text()
        for name, kind in split(fields):
            if f"\n    pub {name}: {kind},\n" not in text:
                raise SystemExit(f"{path}.rs does not declare {name}: {kind}")
    parts = {}
    for key, fields in (("CAND", CANDIDATE), ("FEAT", FEATURES), ("QUERY", QUERY)):
        fields = split(fields)
        parts[f"{key}_DECL"] = ", ".join(f"pub {n}: {t}" for n, t in fields)
        parts[f"{key}_NAMES"] = " ".join(n for n, _ in fields)
        parts[f"{key}_PICK"] = ", ".join(f"{n}: Pick::pick(r)" for n, _ in fields)
    (tmp / "fair.rs").write_text((hm / "filters/fair_share_ranking_filter.rs").read_text().split("#[cfg(test)]")[0])
    mods = "\n".join(f'#[path = "{hm}/filters/{m}.rs"] pub mod {m};' for m in FILTERS)
    calls = "\n".join(f'case("{m}", args.clone(), A(|| filters::{m}::{t}.filter(&q, cs.clone())));'
                      for m, (t, _) in FILTERS.items())
    return fill(FILTER_MAIN, ENC=ENC, SIZE=SIZE, SORT=SORT, TOPK=items["topKCandidates"][1], SELECT=items["selectorSelect"][1],
                SELECTED=item(up, "candidate-pipeline/selector.rs", "pub struct SelectResult<C> {"), MODS=mods, CALLS=calls, **parts,
                ORIGINAL=item(up, "home-mixer/models/candidate.rs", "    fn get_original_tweet_id(&self) -> u64 {"),
                RESULT=item(up, "candidate-pipeline/filter.rs", "pub struct FilterResult<C> {") + "\n"
                + item(up, "candidate-pipeline/filter.rs", "impl<C> FilterResult<C> {"),
                RELATED=item(up, "home-mixer/util/candidates_util.rs", "pub fn related_post_ids_iter("),
                PHOENIX=item(up, "home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs",
                             "pub fn is_phoenix_home_retrieval("))


def value_program(up, tmp):
    vm = up / "xai-value-model"
    (tmp / "scoring.rs").write_text((vm / "scoring.rs").read_text().split("#[cfg(test)]")[0] + """
pub fn audit_class(w: &ValueModelWeights, q: &QueryScoringContext, c: &CandidateScoringInputs, s: f64) -> Option<f64> {
    class_factor_score(w, q, c, s)
}
""")
    shutil.copy(vm / "weights.rs", tmp / "weights.rs")
    structs = ""
    for path, name in (("weights", "ValueModelWeights"), ("phoenix_scores", "PhoenixScores"), ("inputs", "CandidateScoringInputs"),
                       ("inputs", "ClassFactors"), ("inputs", "QueryScoringContext")):
        fields = re.findall(r"^    pub (\w+):", item(up, f"xai-value-model/{path}.rs", f"pub struct {name} {{"), re.M)
        structs += f"enc_struct!({name} {{ {' '.join(fields)} }});\nimpl Pick for {name} {{ fn pick(r: &mut Rng) -> Self {{ Self {{ "
        structs += ", ".join(f"{f}: Pick::pick(r)" for f in fields) + " } } }\n"
    params = re.findall(r'param!\(\s*(\w+),\s*(\w+),\s*"[^"]*",\s*(.*?),?\s*\);', (up / "vm-ranker/params.rs").read_text(), re.S)
    clone = lambda n: f"p.{n}.clone()"
    return fill(VALUE_MAIN, ENC=ENC, UP=str(up), STRUCTS=structs, PCOUNT=str(len(params)),
                PDECL=", ".join(f"{n}: {t}" for n, t, _ in params),
                PPICK=", ".join(f"{n}: Pick::pick(r)" for n, _, _ in params),
                PDEF=", ".join(f"{n}: {d}{'.to_string()' if t == 'String' else ''}" for n, t, d in params),
                PENC=" ".join(f'o.push("{n}".into()); self.{n}.enc(o);' for n, _, _ in params),
                KEYS="\n".join(f"pub struct {n}; impl Key for {n} {{ type V = {t}; fn of(p: &Params) -> {t} {{ {clone(n)} }} }}"
                               for n, t, _ in params),
                FROM=item(up, "vm-ranker/scoring/value_model.rs", "pub fn weights_from_params("))


def programs():
    """[(name, items, inputs, Rust-only text)]"""
    one = [(p[0], p[1], [p[2]], "") for p in FIXED + NO_ANSWER]
    one += [(p[0], p[1], [p[2]], "".join(p[5:])) for p in REPAIRED + VARIANTS]
    return [(n, i, a, "") for n, i, a in AGREE] + one


def small_programs():
    out = ["#![allow(warnings)]", "#![allow(arithmetic_overflow, unconditional_panic)]", ENC,
           "use std::collections::*; use std::collections::hash_map::Entry; type FxHashMap<K, V> = HashMap<K, V>;",
           "use std::cmp::Ordering;", "use std::panic::AssertUnwindSafe as A;"]
    calls = []
    for name, items, inputs, only in programs():
        # A method is written without its `impl`. The type it belongs to is always `C`.
        rest = " ".join(f"impl C {{ {i} }}" if "self" in i.split(")")[0] else i for i in items[:-1])
        out.append(f"mod {name} {{ use super::*; {only} {rest} pub {items[-1]} }}")
        for args in inputs:
            names = re.findall(r"(\w+): ", items[-1].split(") ->")[0])
            binds = f"let ({''.join(n + ', ' for n in names)}) = ({args},);"
            refs = ", ".join(f"&{n}" for n in names)
            passed = ", ".join(f"{n}.clone()" for n in names)
            calls.append(f'{{ {binds} case("{name}", words(&[{refs}]), A(|| {name}::f({passed}))); }}')
    return "\n".join(out) + "\nfn main() { std::panic::set_hook(Box::new(|_| {})); " + "\n".join(calls) + " }\n"


def rust_cases(tmp, name, text):
    folder = tmp / name
    folder.mkdir(exist_ok=True)
    (folder / "main.rs").write_text(text)
    run(["rustc", "--edition=2024", "-Cdebug-assertions=on", "-Coverflow-checks=on", "-o", folder / "main", folder / "main.rs"], folder)
    (folder / "cases").write_text(run([folder / "main"]))
    return folder / "cases"


def compile_lean(tmp, up, items):
    build = tmp / "build"
    (build / "Bridge").mkdir(parents=True)
    env = {"LEAN_PATH": str(build)}

    def one(module):
        path = module.replace(".", "/")
        shutil.copy(ROOT / f"{path}.lean", build / f"{path}.lean")
        run(["lean", "-o", f"{path}.olean", f"{path}.lean"], build, **env)
    one("Bridge.Syntax")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(one, ["Bridge.Semantics"] + [f"Bridge.{p}" for p in PARTS]))
    one("SemanticsAudit")
    table = [f'("{m}", filterCtx, {n}, true)' for m, (_, n) in FILTERS.items()]
    table += [f'("{r}", filterCtx, {n}, false)' for r, n in [("fair_share_counts", "fairShareCounts")]]
    table += [f'("{r}", valueCtx, {n}, false)' for r, n in VALUES]
    table += ['("Selector::select", selectCtx, selectorSelect, false)']
    quote = lambda s: f'r##"{s}"##'
    small = [f'  ("{n}", [{", ".join(map(quote, i))}])' for n, i, _, _ in programs()]
    text = fill(DRIVER, TABLE=",\n   ".join(table), PROGRAMS=",\n".join(small), SIZE=SIZE, SORT=SORT,
                COMBINED=item(up, "xai-value-model/scoring.rs", "    pub fn combined(&self) -> f64 {"))
    named = {n for n in items if re.search(rf"\b{n}\b", text)}
    if named & (NOT_RUN | DECLARATIONS) or set(items) != named | NOT_RUN | DECLARATIONS:
        raise SystemExit(f"items with no comparison and no reason: {sorted(set(items) - named - NOT_RUN - DECLARATIONS)}")
    (build / "Driver.lean").write_text(text)
    run(["lean", "-o", "Driver.olean", "Driver.lean"], build, **env)
    return build


def compare(build, cases):
    """[(name, rustc result, eval result, result without `accepts`, flagged)]. The Lean interpreter runs `eval`."""
    lean = run(["lean", "--run", "Driver.lean", cases], build, LEAN_PATH=str(build)).splitlines()
    rust = [line.split("\t") for line in cases.read_text().splitlines()]
    if unused := [x for x in lean if x.startswith("UNUSED")]:
        raise SystemExit(f"no run needs {unused}")
    if len(lean) != len(rust):
        raise SystemExit(f"{len(rust)} cases, {len(lean)} results: {lean[:3]}")
    return [(r[0], r[2], *(x.split("\t")[1:] + ["", ""])[:3]) for r, x in zip(rust, lean)]


VALUES = [("weights_from_params", "weightsFromParams"), ("weighted_terms", "weightedTerms"),
          ("compute_weighted_score", "computeWeightedScore"), ("fuse_heads", "fuseHeads"), ("offset_score", "offsetScore"),
          ("unoffset_score", "unoffsetScore"), ("diversity_multiplier", "diversityMultiplier"),
          ("class_factor_score", "classFactorScore"), ("author_pool_counts", "authorPoolCounts"),
          ("post_fusion_multipliers", "postFusionMultipliers"), ("PostFusionMultiplier::apply", "multiplierApply"),
          ("compute_value_scores", "computeValueScores"), ("apply_cold_start_decisions", "applyColdStart")]
# The two methods an implementor of `Selector` provides, as used here.
SIZE = "fn size(&self) -> Option<usize> { self.limit }"
SORT = "fn sort(&self, candidates: Vec<u64>) -> Vec<u64> { let mut v = candidates; v.sort_by(|a, b| b.cmp(a)); v }"


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    items = embedded()
    check_text(items, up)
    print(f"{len(items)} embedded items are verbatim upstream text")
    with TemporaryDirectory() as folder, ThreadPoolExecutor(4) as pool:
        tmp = Path(folder)
        (tmp / "value").mkdir()
        (tmp / "filters").mkdir()
        build = pool.submit(compile_lean, tmp, up, items)
        texts = {"filters": filter_program(up, tmp / "filters", items), "value": value_program(up, tmp / "value"), "programs": small_programs()}
        cases = {n: pool.submit(rust_cases, tmp, n, t) for n, t in texts.items()}
        cases = {n: c.result() for n, c in cases.items()}
        build = build.result()
        results = dict(zip(cases, pool.map(lambda c: compare(build, c), cases.values())))
    bad, seen = [], {}

    def same(rust, lean):
        """Equal, where an integer whose type `eval` never fixed need only have the right value."""
        if "i:lit:" in lean:
            rust, lean = (re.sub(r"\bi:\w+:", "i:", x) for x in (rust, lean))
        return rust == lean
    for name, rust, lean, *_ in results["filters"] + results["value"]:
        seen.setdefault(name, set()).add(rust)
        if not same(rust, lean) or "i:lit:" in lean and name not in UNTYPED:
            bad.append((name, rust, lean))
    once_wrong = REPAIRED + VARIANTS
    want = {p[0]: p[3] for p in FIXED + NO_ANSWER + once_wrong}
    old = {p[0]: p[4] for p in once_wrong if p[4]}
    if len(want) + len(AGREE) != len(programs()) or len({p[0] for p in programs()}) != len(programs()):
        raise SystemExit("two small programs share a name")
    if odd := [n for n, o in want.items() if o != "agrees" and not o.startswith(("refused ", "stuck "))]:
        raise SystemExit(f"only agreement or no answer may be expected: {odd}")
    for name, rust, lean, bypassed, flag in results["programs"]:
        expected = want.get(name, "agrees")
        got = "agrees" if same(rust, lean) else lean
        if got == lean and not lean.startswith(("refused ", "stuck ")):
            bad.append((f"{name}, WRONG VALUE", rust, lean))
        elif got != expected:
            bad.append((f"{name}, expected {expected}", rust, lean))
        if name in old and same(rust, old[name]):
            bad.append((f"{name}, its recorded wrong value is right", rust, old[name]))
        if name in old and got == "refused restriction" and bypassed != old[name]:
            bad.append((f"{name}, does not test the restriction: without it, expected {old[name]}", rust, bypassed))
        if name in {p[0] for p in REPAIRED} and flag != "true":
            bad.append((f"{name}, not flagged by the Lean scan", rust, lean))
    for name, rust, lean in bad[:12]:
        print(f"MISMATCH {name}\n  rustc {rust[:600]}\n  eval  {lean[:600]}")
    once = {"TOP_K_CANDIDATES_TO_SELECT", "vm params"}  # Constants.
    flat = sorted(n for n, r in seen.items() if len(r) < 3 and n not in once)
    if bad or flat:
        raise SystemExit(f"{len(bad)} mismatches. Functions with fewer than 3 distinct results: {flat}")
    print(f"{len(results['filters']) + len(results['value'])} runs of {len(seen)} upstream functions and constants agree with rustc, including panics")
    print(f"{len(items) - len(NOT_RUN) - len(DECLARATIONS)} of {len(items)} items were run. Not run: {sorted(NOT_RUN)}. Declarations: {len(DECLARATIONS)}")
    print(f"{len(results['programs']) - len(want)} runs of {len(AGREE)} small programs agree")
    for what, group in (("programs from the first audit", FIXED), ("programs from the second audit", REPAIRED),
                        ("variants of those", VARIANTS), ("programs outside the fragment", NO_ANSWER)):
        kinds = [p[3].split()[0] for p in group]
        print(f"{len(group)} {what}: {kinds.count('agrees')} agree, {kinds.count('refused')} refused, {kinds.count('stuck')} stuck, none wrong")
    print("This is a test of finitely many programs. It does not show that every accepted program is right.")


if __name__ == "__main__":
    main()
