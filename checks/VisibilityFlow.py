#!/usr/bin/env python3
"""Check VisibilityFlow.lean and run it beside the pinned client and hydrators.

    python3 -B checks/VisibilityFlow.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every upstream file read here has the pinned digest.
2. The text that ties the parts together still says what the notes rely on: where
   the visibility filters and hydrators run, which feeds load the mute list, how
   FilterTweets treats reposts, and what a failed mute lookup sets.
3. VisibilityFlow.lean compiles without warnings and uses only standard axioms.
4. Upstream's filter_tweets, evaluate_tweets and filter_search run against a
   scripted service. RPCs fail one by one. Replies are short, reordered, repeated
   or padded, and rows lack an action or a reason. Lean must read the same answers.
5. Upstream's two visibility hydrators run on top of that client, followed by
   VFFilter and AncillaryVFFilter. Lean must write and keep the same.
6. The outcome decoders and the action of every older Strato reason match.

Upstream does not publish tonic's generated types or its RPC wrapper. Small
stand-ins replace them, and also anyhow and futures. Attributes are removed by
text. The bodies that run are otherwise upstream's.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
DIGESTS = {
    "home-mixer/candidate_hydrators/vf_candidate_hydrator.rs":
        "64a7e4fc8752c7470fa5c31e4df8b167da650a197812c7e04c25e2a4a4f52d92",
    "home-mixer/candidate_hydrators/vf_following_candidate_hydrator.rs":
        "b7c51fd758991319afef897c4e210b03cc5c08db86deba5b13bd6af78871d2b2",
    "home-mixer/candidate_pipeline/following_candidate_pipeline.rs":
        "9dd5eaaa3024088dd195f0077716b6917e77e19ea959740bb633a2d7ee27622c",
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs":
        "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
    "home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs":
        "259f19202e7396da4ee64f534cb7200712c999a38a67b2f1b9220b34f19c0d46",
    "home-mixer/filters/ancillary_vf_filter.rs":
        "cdb8b10b49ae78708fb35a00662e3fea45db9c801db06c5a9595b4d7f0a4968c",
    "home-mixer/filters/vf_filter.rs":
        "33f42784645515722f4a38555d61f18757a9d8f38e2a1db0f3b89257c20e63f4",
    "visibility-filtering-client/evaluated.rs":
        "8c52def96ed38e041b0d9b7d19936669be0cf287df17338dc77809022713270e",
    "visibility-filtering-client/models.rs":
        "042a91562cf4a98b73bb2f7bc9ca63c5761d17c5fbb49b504d12f94ad0cdb03b",
    "visibility-filtering-client/notifications.rs":
        "9ebf68dd2f7b58a43d476d11813dcdf87d13da8c4ee0e280e349221e3d5c2ae4",
    "visibility-filtering-client/search.rs":
        "e8bccee96eb144a899edb7417a77c70fb9516a9330e58d60d70a8bd964cfcc3c",
    "visibility-filtering-client/vf_client.rs":
        "3249f944661ed47e7d90a1ac671f7cde8f9281d8887f91c48b1671335b9d7a8b",
    "visibility-filtering/filter_tweets.rs":
        "b4c2df05f10f6cd3cfe26ac4fd7d5e238552d44c99369f622c25fa125c6866b4",
    "visibility-filtering/hydration/hydrator.rs":
        "f0915ede7b87a8cb21116d99f529fcf615a443ba2f0a6bf4219b7d095f685543",
    "visibility-filtering/hydration/inventory.rs":
        "adfb8207227c97ff8e7733d0970c4aafa76df9b4aaa4fd9cb9535e568f8ade87",
    "visibility-filtering/hydration/store.rs":
        "461f68144ca7406d57a169a69f652707b9ae8cf339899df5bf174c78d121dc79",
    "visibility-filtering/ingress.rs":
        "85040797aa1062d5a6710f3b7ed364e8352ebde183d9dad8a000ee506a879bb2",
}
CLIENT = "visibility-filtering-client/"
HOME = "home-mixer/"


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(*args, env=None):
    r = subprocess.run([str(a) for a in args], text=True, capture_output=True, env=env)
    need(r.returncode == 0, f"{' '.join(map(str, args))[:200]}\n{(r.stdout + r.stderr)[-6000:]}")
    return r.stdout


def item(text, head):
    """The one item that starts with `head`, to the end of its first brace group."""
    need(text.count(head) == 1, f"source has {text.count(head)} copies of {head!r}")
    start = text.index(head)
    depth = 0
    for i in range(text.index("{", start), len(text)):
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        if depth == 0:
            return text[start:i + 1]
    raise SystemExit("FAILED: unbalanced braces")


def code(text):
    return text.split("#[cfg(test)]\nmod ")[0]


# ---------------------------------------------------------------- source text

def check_text(src):
    def has(path, *parts):
        flat = " ".join(code(src[path]).split())
        at = 0
        for part in parts:
            at = flat.find(" ".join(part.split()), at)
            need(at >= 0, f"{path} no longer has {part!r} in this order")

    phoenix = HOME + "candidate_pipeline/phoenix_candidate_pipeline.rs"
    posts = HOME + "candidate_pipeline/reverse_chron_posts_pipeline.rs"
    outer = HOME + "candidate_pipeline/following_candidate_pipeline.rs"
    has(phoenix, "MutedUserIdsQueryHydrator {", "let post_selection_hydrators", "VFCandidateHydrator::new(",
        "let post_selection_filters", "Box::new(VFFilter), Box::new(AncillaryVFFilter),")
    has(posts, "VFFollowingCandidateHydrator::new(",
        "Box::new(AuthorSocialgraphFilter), Box::new(VFFilter), Box::new(AncillaryVFFilter),",
        "fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] { &[] }")
    for path in (posts, outer):
        need("MutedUserIds" not in src[path], f"{path} now loads the mute list")
    has("visibility-filtering/ingress.rs", "let (retweet_merge, switches) = match rpc {",
        "Rpc::FilterTweets => ( RetweetMerge::Unmerged,", "Rpc::EvaluateTweets => ( RetweetMerge::Merged,")
    has("visibility-filtering/filter_tweets.rs", "ingress::post_batch( Rpc::FilterTweets,",
        "let results = outcomes .iter()", "treatment::filter_tweets_result")
    has("visibility-filtering/hydration/store.rs", "fn edges_and_failed(",
        "&& self.edge_holds(node, key) == Some(true) { edges = edges.with(node); }",
        "if classify(self.stake(node), answer).fails_node() { answered_incompletely = answered_incompletely.with(node); }")
    has("visibility-filtering/hydration/hydrator.rs",
        'H::Mutes => edge(E::Mutes, VIEWER_EDGES, MustHave, "author")',
        'edge(E::MuteRetweets, VIEWER_EDGES, MustHave, "retweeter")')
    has("visibility-filtering/hydration/inventory.rs", "fn fails_node(self) -> bool {",
        "matches!(self, Effect::Fails | Effect::Unresolves(Cause::Failed))", "fn classify(")


# ---------------------------------------------------------------- Rust

STANDINS = r'''
#![allow(warnings)]
use std::future::Future;

// One scripted number for each (seed, level, RPC, slot). The Lean runner has the same function.
pub fn h(a: u64, b: u64, c: u64, d: u64) -> u64 {
    const M: u64 = 2147483647;
    let x = (a * 7919 + b * 104729 + c * 1299709 + d * 15485863 + 12345) % M;
    let x = (x * x + 7) % M;
    (x * x + 11) % M / 7
}

fn block_on<F: Future>(f: F) -> F::Output {
    let mut f = std::pin::pin!(f);
    match f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) {
        std::task::Poll::Ready(v) => v,
        _ => panic!("the stand-ins never wait"),
    }
}

pub mod anyhow {
    #[derive(Debug)]
    pub struct Error(pub String);
    impl std::fmt::Display for Error {
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.0) }
    }
    impl From<crate::tonic::Status> for Error {
        fn from(s: crate::tonic::Status) -> Self { Error(s.0) }
    }
    pub type Result<T, E = Error> = std::result::Result<T, E>;
    pub trait Context<T> { fn context(self, m: &str) -> Result<T>; }
    impl<T> Context<T> for Option<T> {
        fn context(self, m: &str) -> Result<T> { self.ok_or_else(|| Error(m.to_string())) }
    }
    macro_rules! anyhow_ { ($($t:tt)*) => { $crate::anyhow::Error(format!($($t)*)) } }
    macro_rules! bail_ { ($($t:tt)*) => { return Err($crate::anyhow::Error(format!($($t)*))) } }
    macro_rules! ensure_ { ($c:expr, $($t:tt)*) => { if !$c { return Err($crate::anyhow::Error(format!($($t)*))) } } }
    pub(crate) use {anyhow_ as anyhow, bail_ as bail, ensure_ as ensure};
}

pub mod futures {
    pub mod future {
        use std::future::Future;
        pub async fn join_all<I: IntoIterator>(i: I) -> Vec<<I::Item as Future>::Output> where I::Item: Future {
            let mut out = Vec::new();
            for f in i { out.push(f.await); }
            out
        }
        pub async fn try_join_all<I: IntoIterator, T, E>(i: I) -> Result<Vec<T>, E>
        where I::Item: Future<Output = Result<T, E>> {
            let mut out = Vec::new();
            for f in i { out.push(f.await?); }
            Ok(out)
        }
        pub async fn join<A: Future, B: Future>(a: A, b: B) -> (A::Output, B::Output) { (a.await, b.await) }
    }
}

pub mod tonic {
    #[derive(Debug, Clone)]
    pub struct Status(pub String);
    impl std::fmt::Display for Status {
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.0) }
    }
    pub mod metadata { #[derive(Clone, Default)] pub struct MetadataMap; }
    pub struct Request<T> { pub inner: T, meta: metadata::MetadataMap }
    impl<T> Request<T> {
        pub fn new(inner: T) -> Self { Self { inner, meta: Default::default() } }
        pub fn metadata_mut(&mut self) -> &mut metadata::MetadataMap { &mut self.meta }
    }
}

pub mod xai_twittercontext_proto {
    #[derive(Clone)]
    pub struct TwitterContextViewer { pub request_country_code: String }
    pub trait GetTwitterContextViewer { fn get_viewer(&self) -> Option<TwitterContextViewer>; }
}

pub mod xai_x_thrift {
    pub mod safety_level {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub struct SafetyLevel(pub i32);
        impl SafetyLevel { pub const FILTER_NONE: Self = Self(0); }
    }
}

pub mod xai_visibility_filtering_proto {
    #[derive(Debug, Clone)] pub struct KeywordMatch { pub keyword: String }
    #[derive(Debug, Clone, Copy, Default)] pub struct DropReason {}
    #[derive(Debug, Clone, Default)] pub struct Action { pub kind: Option<action::Kind> }
    pub mod action {
        #[derive(Debug, Clone)]
        pub enum Kind {
            NotEvaluated(bool), Allow(bool), Drop(super::DropReason), Interstitial(bool),
            Downrank(bool), Tombstone(bool), Avoid(bool),
        }
    }
    #[derive(Debug, Clone, Default)] pub struct SafetyResult { pub action: Option<Action> }
    #[derive(Debug, Clone, Default)] pub struct FilteredReason { pub reason: Option<filtered_reason::Reason> }
    pub mod filtered_reason {
        #[derive(Debug, Clone)]
        pub enum Reason {
            ContainNsfwMedia(bool), AuthorBlockViewer(bool), PossiblyUndesirable(bool),
            UnspecifiedReason(bool), AuthorAccountIsInactive(bool), AuthorIsProtected(bool),
            AuthorIsUnsafe(bool), ReportedTweet(bool), TweetIsBounced(bool), AuthorIsDeactivated(bool),
            AuthorIsSuspended(bool), ViewerMutesAuthor(bool), TweetIsNullcast(bool),
            ExclusiveTweet(bool), ViewerBlocksAuthor(bool),
            TweetMatchesViewerMutedKeyword(super::KeywordMatch), SafetyResult(super::SafetyResult),
        }
    }
    pub enum SafetyLevel { FilterAll = 0, TimelineHome = 1, TimelineHomeRecommendations = 2, ImmersiveExpandedRecommendations = 3 }
    pub struct TweetInput { pub tweet_id: u64, pub author_id: Option<u64> }
    pub struct VisibilityFilterRequest {
        pub safety_level: i32, pub tweets: Vec<TweetInput>, pub viewer_id: Option<u64>, pub country_code: Option<String>,
    }
    #[derive(Debug, Clone)]
    pub struct TweetVisibilityResult { pub tweet_id: u64, pub action: Option<Action>, pub filtered_reason: Option<FilteredReason> }
    pub struct VisibilityFilterResponse { pub results: Vec<TweetVisibilityResult> }
    #[derive(Debug, Clone, Copy)] pub struct QuoteContext { pub outer_tweet_id: u64 }
    #[derive(Debug, Clone, Copy)] pub struct TweetData { pub tweet_id: u64, pub quote_context: Option<QuoteContext> }
    #[derive(Debug, Clone, Default)] pub struct EvaluateTweetsRequest { pub tweets: Vec<TweetData>, pub viewer_id: Option<u64> }
    pub struct Allowed {} pub struct NotEvaluated {} pub struct NotFound {} pub struct Failed {}
    pub struct TweetEvaluation { pub outcome: Option<tweet_evaluation::Outcome> }
    pub mod tweet_evaluation {
        pub enum Outcome { ResultStateThriftCompact(Vec<u8>), NotEvaluated(super::NotEvaluated), Failed(super::Failed) }
    }
    pub struct EvaluateTweetsResponse { pub results: Vec<TweetEvaluation> }
    pub struct FilterSearchRequest { pub safety_level: i32, pub viewer_id: Option<u64>, pub post_ids: Vec<u64>, pub search_context: Option<()> }
    pub struct SearchDropped { pub reason: Option<i32> }
    pub struct NotificationDropped { pub reason: Option<i32> }
    pub struct SearchVisibilityResult { pub outcome: Option<search_visibility_result::Outcome> }
    pub mod search_visibility_result {
        pub enum Outcome { Allowed(super::Allowed), Dropped(super::SearchDropped), NotFound(super::NotFound), Failed(super::Failed) }
    }
    pub struct FilterSearchResponse { pub results: Vec<SearchVisibilityResult> }
    pub mod notification_visibility_result {
        pub enum Outcome { Allowed(super::Allowed), Dropped(super::NotificationDropped), Failed(super::Failed) }
    }
    // Numbers 0 to 7 have a name, and 0 is the default.
    macro_rules! reasons { ($($n:ident),*) => { $(
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Default)] pub struct $n(pub i32);
        impl TryFrom<i32> for $n { type Error = (); fn try_from(i: i32) -> Result<Self, ()> { if (0..8).contains(&i) { Ok(Self(i)) } else { Err(()) } } }
    )* } }
    reasons!(SearchDropReason, NotificationDropReason);

    // The scripted service.
    use crate::{h, tonic::{Request, Status}};
    use std::{cell::RefCell, collections::HashMap, future::{ready, Ready}, rc::Rc};
    #[derive(Clone)]
    pub struct Service { pub seed: u64, pub calls: Rc<RefCell<HashMap<i32, u64>>> }
    fn action(n: u64) -> Option<Action> {
        use action::Kind as K;
        Some(Action { kind: match n {
            0 => return None, 1 => None, 2 => Some(K::NotEvaluated(true)), 4 => Some(K::Drop(DropReason {})),
            5 => Some(K::Interstitial(true)), 6 => Some(K::Downrank(true)), 7 => Some(K::Tombstone(true)),
            8 => Some(K::Avoid(true)), _ => Some(K::Allow(true)),
        } })
    }
    fn reason(n: u64) -> Option<FilteredReason> {
        use filtered_reason::Reason as R;
        Some(FilteredReason { reason: match n {
            0 => return None, 1 => None, 2 => Some(R::UnspecifiedReason(true)), 3 => Some(R::ViewerMutesAuthor(true)),
            4 => Some(R::SafetyResult(SafetyResult { action: action(5) })), 5 => Some(R::SafetyResult(SafetyResult { action: None })),
            6 => Some(R::TweetIsBounced(true)),
            _ => Some(R::TweetMatchesViewerMutedKeyword(KeywordMatch { keyword: "w".into() })),
        } })
    }
    impl Service {
        fn next(&self, level: i32) -> u64 { let mut m = self.calls.borrow_mut(); let k = m.entry(level).or_default(); *k += 1; *k - 1 }
        pub fn filter_tweets(&mut self, r: Request<VisibilityFilterRequest>) -> Ready<Result<VisibilityFilterResponse, Status>> {
            let r = r.inner;
            assert!(r.tweets.len() <= 50 && r.viewer_id == Some(9));
            let (s, l, k) = (self.seed, r.safety_level as u64, self.next(r.safety_level));
            if h(s, l, k, 0) % 3 == 0 { return ready(Err(Status("down".into()))); }
            let row = |i: u64, copy: u64| TweetVisibilityResult {
                tweet_id: i, action: action(h(s + copy, l, k, i + 10) % 10), filtered_reason: reason(h(s + copy, l, k, i + 5000) % 8) };
            let ids: Vec<u64> = r.tweets.iter().map(|t| t.tweet_id).collect();
            let results = match h(s, l, k, 1) % 5 {
                2 => ids.iter().filter(|&&i| h(s, l, k, i + 9000) % 3 != 0).map(|&i| row(i, 0)).collect(),
                3 => std::iter::once(70).chain(ids.iter().rev().copied()).map(|i| row(i, 0)).collect(),
                4 => ids.iter().map(|&i| row(i, 0)).chain(ids.iter().map(|&i| row(i, 1))).collect(),
                _ => ids.iter().map(|&i| row(i, 0)).collect(),
            };
            ready(Ok(VisibilityFilterResponse { results }))
        }
        // One code for each result. `None` is an RPC that failed.
        fn codes(&self, level: i32, n: usize) -> (u64, Option<Vec<u64>>) {
            let (s, l, k) = (self.seed, level as u64, self.next(level));
            assert!(n >= 1 && n <= 50);
            let clean = h(s, l, 999, 0) % 3 != 0;
            if !clean && h(s, l, k, 1) % 5 == 0 { return (k, None); }
            let n = if !clean && h(s, l, k, 1) % 5 == 1 { n - 1 } else { n };
            (k, Some((0..n as u64).map(|j| if !clean && h(s, l, k, j + 10) % 60 == 0 { 0 } else { 1 + h(s, l, k, j + 10) % 6 }).collect()))
        }
        pub fn evaluate_tweets(&mut self, r: Request<EvaluateTweetsRequest>) -> Ready<Result<EvaluateTweetsResponse, Status>> {
            use tweet_evaluation::Outcome as O;
            let (k, codes) = self.codes(70, r.inner.tweets.len());
            ready(codes.map(|cs| EvaluateTweetsResponse { results: cs.into_iter().enumerate().map(|(j, c)| TweetEvaluation { outcome: match c {
                0 => if k % 2 == 0 { None } else { Some(O::ResultStateThriftCompact(vec![])) },
                5 => Some(O::NotEvaluated(NotEvaluated {})), 6 => Some(O::Failed(Failed {})),
                _ => Some(O::ResultStateThriftCompact(vec![k as u8, j as u8])),
            } }).collect() }).ok_or(Status("down".into())))
        }
        pub fn filter_search(&mut self, r: Request<FilterSearchRequest>) -> Ready<Result<FilterSearchResponse, Status>> {
            let (k, codes) = self.codes(80, r.inner.post_ids.len());
            ready(codes.map(|cs| FilterSearchResponse { results: cs.into_iter().enumerate().map(|(j, c)|
                SearchVisibilityResult { outcome: crate::search_wire(c, (k * 50) as i32 + j as i32) }).collect() }).ok_or(Status("down".into())))
        }
    }
}

pub fn search_wire(c: u64, n: i32) -> Option<xai_visibility_filtering_proto::search_visibility_result::Outcome> {
    use xai_visibility_filtering_proto::{self as p, search_visibility_result::Outcome as O};
    Some(match c {
        0 => return None, 1 | 2 => O::Allowed(p::Allowed {}), 3 => O::Dropped(p::SearchDropped { reason: Some(n) }),
        4 => O::Dropped(p::SearchDropped { reason: None }), 5 => O::NotFound(p::NotFound {}), _ => O::Failed(p::Failed {}),
    })
}

// xai_visibility_common::client_rpc
pub mod client_rpc {
    use crate::tonic::{Request, Status};
    use std::future::Future;
    pub struct ClientRpc;
    #[derive(Clone)] pub struct CallConfig;
    pub struct Call;
    impl CallConfig { pub fn start(&self, _: &ClientRpc) -> Call { Call } }
    impl Call {
        pub async fn send<T, R, F: Future<Output = Result<R, Status>>>(&self, r: Request<T>, f: impl FnOnce(Request<T>) -> F) -> Result<R, Status> { f(r).await }
        pub fn answered(&self, _: usize) {}
        pub fn finish<T>(&self, r: T) -> T { r }
    }
}

pub mod models {
    pub mod candidate {
        use crate::xai_visibility_filtering::models::{Action, FilteredReason};
        #[derive(Clone, Default)]
        pub struct PostCandidate {
            pub tweet_id: u64, pub in_network: Option<bool>, pub ancestors: Vec<u64>, pub tombstone_ancestor_ids: Vec<u64>,
            pub quoted_tweet_id: Option<u64>, pub retweeted_tweet_id: Option<u64>, pub visibility_action: Option<Action>,
            pub visibility_reason: Option<FilteredReason>, pub drop_ancillary_posts: Option<bool>,
        }
    }
    pub mod query {
        use crate::xai_twittercontext_proto::*;
        pub struct Params;
        impl Params { pub fn get(&self, _: crate::params::EnableXaiVfClient) -> bool { true } }
        pub struct ScoredPostsQuery { pub user_id: u64, pub params: Params }
        impl GetTwitterContextViewer for ScoredPostsQuery {
            fn get_viewer(&self) -> Option<TwitterContextViewer> { Some(TwitterContextViewer { request_country_code: "US".into() }) }
        }
    }
}
pub mod params { pub struct EnableXaiVfClient; }

pub mod xai_candidate_pipeline {
    pub mod filter {
        pub struct FilterResult<C> { pub kept: Vec<C>, pub removed: Vec<C> }
        pub trait Filter<Q, C> { fn filter(&self, q: &Q, c: Vec<C>) -> FilterResult<C>; }
    }
    pub mod hydrator {
        pub trait Hydrator<Q, C> {
            async fn hydrate(&self, q: &Q, c: &[C]) -> Vec<Result<C, String>>;
            fn update(&self, c: &mut C, h: C);
        }
        pub trait TwoPhaseHydrator<Q, C> {
            type Fetched;
            async fn fetch(&self, q: &Q, c: &[C]) -> Result<Self::Fetched, String>;
            fn apply(&self, q: &Q, c: &mut [C], f: Self::Fetched);
            fn merge(&self, c: &mut C, h: C);
        }
    }
}
'''

DRIVER = r'''
use std::{cell::RefCell, rc::Rc, sync::Arc, io::Read};
use xai_visibility_filtering::{models::*, vf_client::*, search::*, notifications::NotificationOutcome, evaluated::EvaluationResult};
use xai_visibility_filtering_proto as vf_pb;
use models::{candidate::PostCandidate, query::*};
use xai_candidate_pipeline::{filter::Filter, hydrator::*};

fn act(a: &Action) -> String { format!("{a:?}").split('(').next().unwrap().to_string() }
fn why(r: &Option<FilteredReason>) -> String {
    match r {
        None => "-".into(),
        Some(FilteredReason::SafetyResult(s)) => { assert!(s.reason.is_none()); format!("SafetyResult:{}", act(&s.action)) }
        Some(r) => format!("{r:?}").split('(').next().unwrap().to_string(),
    }
}
fn show_search(o: &SearchOutcome) -> String {
    match o {
        SearchOutcome::Dropped { reason } => format!("Dropped:{}", reason.map_or("-".into(), |r| r.0.to_string())),
        o => format!("{o:?}"),
    }
}
struct In(std::vec::IntoIter<u64>);
impl In {
    fn n(&mut self) -> u64 { self.0.next().unwrap() }
    fn list(&mut self) -> Vec<u64> { let n = self.n(); (0..n).map(|_| self.n()).collect() }
    fn opt(&mut self) -> Option<u64> { Some(self.n()).filter(|&n| n != 0) }
}
fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    for line in text.lines() {
        let mut i = In(line.split(' ').map(|t| t.parse().unwrap()).collect::<Vec<u64>>().into_iter());
        let (kind, seed) = (i.n(), i.n());
        let client = || XaiVfClient {
            client: vf_pb::Service { seed, calls: Rc::new(RefCell::new(Default::default())) }, config: client_rpc::CallConfig };
        println!("{}", match kind {
            0 => {
                let ids = i.list();
                let m = block_on(client().filter_tweets(&ids, SafetyLevel::TimelineHome, Some(9), Some("US")));
                (0..=70).map(|id| match m.get(&id) {
                    None => ".".into(), Some(Err(_)) => "!".into(),
                    Some(Ok(v)) => format!("{}/{}/{}", act(&v.action), why(&v.reason), why(&v.to_visibility_reason())),
                }).collect::<Vec<String>>().join(" ")
            }
            1 | 2 => {
                let n = i.n();
                let mut cs: Vec<PostCandidate> = (0..n).map(|_| PostCandidate {
                    tweet_id: i.n(), in_network: [Some(false), Some(true), None][i.n() as usize], ancestors: i.list(),
                    tombstone_ancestor_ids: i.list(), quoted_tweet_id: i.opt(), retweeted_tweet_id: i.opt(), ..Default::default() }).collect();
                let q = ScoredPostsQuery { user_id: 9, params: Params };
                let c: Arc<dyn VfClient + Send + Sync> = Arc::new(client());
                if kind == 1 {
                    let hy = block_on(candidate_hydrators::vf_candidate_hydrator::VFCandidateHydrator::new(c.clone(), c));
                    let out = block_on(hy.hydrate(&q, &cs));
                    assert_eq!(out.len(), cs.len());
                    for (c, o) in cs.iter_mut().zip(out) { if let Ok(o) = o { hy.update(c, o); } }
                } else {
                    let hy = candidate_hydrators::vf_following_candidate_hydrator::VFFollowingCandidateHydrator::new(c.clone(), c);
                    let out = block_on(hy.fetch(&q, &cs)).unwrap();
                    assert_eq!(out.len(), cs.len());
                    hy.apply(&q, &mut cs, out);
                }
                let wrote: Vec<String> = cs.iter().map(|c| format!("{}:{}:{}", c.tweet_id, c.visibility_action.as_ref().map_or("-".into(), act),
                    c.drop_ancillary_posts.map_or("-".into(), |b| b.to_string()))).collect();
                let kept = filters::vf_filter::VFFilter.filter(&q, cs).kept;
                let kept = filters::ancillary_vf_filter::AncillaryVFFilter.filter(&q, kept).kept;
                format!("{} | {}", wrote.join(" "), kept.iter().map(|c| c.tweet_id.to_string()).collect::<Vec<_>>().join(" "))
            }
            3 => {
                let n = i.n();
                let tweets: Vec<vf_pb::TweetData> = (0..n).map(|_| vf_pb::TweetData { tweet_id: i.n(),
                    quote_context: i.opt().map(|outer_tweet_id| vf_pb::QuoteContext { outer_tweet_id }) }).collect();
                let plan = plan_evaluate_chunks(&tweets);
                let out = block_on(client().evaluate_tweets(vf_pb::EvaluateTweetsRequest { tweets, viewer_id: None }, &Default::default()));
                format!("{} | {}", plan.iter().map(|c| c.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(",")).collect::<Vec<_>>().join(" "),
                    match out { Err(_) => "!".into(), Ok(v) => v.iter().map(|r| match r {
                        EvaluationResult::Evaluated(s) => format!("{}.{}", s[0], s[1]), r => format!("{r:?}") }).collect::<Vec<_>>().join(" ") })
            }
            4 => {
                let ids = i.list();
                match block_on(client().filter_search(SearchRequest { safety_level: xai_x_thrift::safety_level::SafetyLevel(6), viewer_id: None,
                    post_ids: &ids, search_context: SearchContext }, &Default::default())) {
                    Err(_) => "!".into(), Ok(v) => v.iter().map(show_search).collect::<Vec<_>>().join(" ") }
            }
            _ => {
                use FilteredReason as R;
                let acts = || [Action::NotEvaluated, Action::Allow, Action::Drop(DropReason {}), Action::Interstitial, Action::Downrank, Action::Tombstone, Action::Avoid];
                let mut rs = vec![None];
                rs.extend([R::ContainNsfwMedia, R::AuthorBlockViewer, R::PossiblyUndesirable, R::UnspecifiedReason, R::AuthorAccountIsInactive,
                    R::AuthorIsProtected, R::AuthorIsUnsafe, R::ReportedTweet, R::TweetMatchesViewerMutedKeyword(KeywordMatch { keyword: "w".into() }),
                    R::TweetIsBounced, R::AuthorIsDeactivated, R::AuthorIsSuspended, R::ViewerMutesAuthor, R::TweetIsNullcast, R::ExclusiveTweet,
                    R::ViewerBlocksAuthor].map(Some));
                rs.extend(acts().map(|action| Some(R::SafetyResult(SafetyResult { reason: None, action }))));
                let mut out: Vec<String> = rs.iter().map(|r| act(&action_from_strato_reason(r))).collect();
                out.extend(acts().iter().map(|a| filters::vf_filter::should_drop_action(a).to_string()));
                for n in [-3, 0, 5, 7, 8, 99] { for c in 0..7 {
                    out.push(SearchOutcome::decode(search_wire(c, n)).map_or("!".into(), |o| show_search(&o)));
                    use vf_pb::notification_visibility_result::Outcome as O;
                    let wire = match c { 0 => None, 1 | 2 => Some(O::Allowed(vf_pb::Allowed {})), 3 => Some(O::Dropped(vf_pb::NotificationDropped { reason: Some(n) })),
                        4 => Some(O::Dropped(vf_pb::NotificationDropped { reason: None })), 5 => continue, _ => Some(O::Failed(vf_pb::Failed {})) };
                    out.push(match NotificationOutcome::decode(wire) { Err(_) => "!".into(),
                        Ok(NotificationOutcome::Dropped { reason }) => format!("Dropped:{}", reason.map_or("-".into(), |r| r.0.to_string())),
                        Ok(o) => format!("{o:?}") });
                } }
                out.join(" ")
            }
        });
    }
}
'''


def plain(text):
    """Remove what only unpublished or external derive macros read."""
    text = re.sub(r"^\s*#\[(serde|async_trait|tonic::async_trait).*\]\n", "", text, flags=re.M)
    text = re.sub(r"\b(Serialize|Deserialize|strum::FromRepr)\b,? ?", "", text)
    return re.sub(r"\bpub\(crate\) (?!use)", "pub ", text)


def rust(src):
    vf, models = src[CLIENT + "vf_client.rs"], src[CLIENT + "models.rs"]
    search, notes, evaluated = (src[CLIENT + f"{n}.rs"] for n in ("search", "notifications", "evaluated"))
    derive = "#[derive(Debug, Clone, PartialEq)]\n"
    level = "#[derive(Debug, Clone, PartialEq)]\n" + item(vf, "pub enum SafetyLevel {").replace("#[default]", "")
    parts = [STANDINS, "pub mod xai_visibility_filtering {\npub mod models {\nuse crate::xai_visibility_filtering_proto as vf_pb;\n",
             "#[derive(Debug, Clone, PartialEq, Default)]\n", item(models, "pub struct KeywordMatch {"),
             derive, item(models, "pub enum SafetyResultReason {"),
             "#[derive(Debug, Clone, PartialEq, Default)]\n", item(models, "pub struct SafetyResult {"),
             "#[derive(Debug, Clone, PartialEq, Default)]\n", item(models, "pub enum Action {"),
             "#[derive(Debug, Clone, PartialEq, Default)]\n", item(models, "pub struct DropReason {"),
             derive, item(models, "pub enum FilteredReason {"), "\n",
             models[models.index("macro_rules! proto_oneof {"):models.index("#[cfg(test)]")], "}\n",
             "pub mod search {\nuse crate::anyhow::{self, bail, Result}; use crate::xai_visibility_filtering_proto as vf_pb;\n"
             "use crate::xai_x_thrift::safety_level::SafetyLevel;\n"
             "#[derive(Debug, Clone, Copy, PartialEq, Eq)] pub struct SearchContext;\n"
             "impl SearchContext { pub fn into_proto(self) {} }\n#[derive(Clone, Copy)]\n",
             item(search, "pub struct SearchRequest<'a> {"), "\n#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n",
             item(search, "pub enum SearchOutcome {"), item(search, "impl SearchOutcome {"), "}\n",
             "pub mod notifications {\nuse crate::anyhow::{self, bail, Result}; use crate::xai_visibility_filtering_proto as vf_pb;\n"
             "#[derive(Debug)]\n", item(notes, "pub enum NotificationOutcome {"), item(notes, "impl NotificationOutcome {"), "}\n",
             "pub mod evaluated {\nuse crate::anyhow::{self, bail, ensure, Result}; use crate::xai_visibility_filtering_proto as vf_pb;\n"
             "type TweetFieldsResultState = Vec<u8>;\n"
             "fn decode_result_state(b: &[u8]) -> Result<Vec<u8>> { ensure!(b.len() == 2, \"corrupt\"); Ok(b.to_vec()) }\n"
             "#[derive(Debug)]\n", item(evaluated, "pub enum EvaluationResult {"), item(evaluated, "impl EvaluationResult {"), "}\n",
             "pub mod vf_client {\nuse super::{models::*, evaluated::EvaluationResult, search::*};\n"
             "use crate::{anyhow::{self, anyhow, Context, Result}, client_rpc::*, futures, tonic, xai_x_thrift};\n"
             "use crate::xai_twittercontext_proto::TwitterContextViewer; use crate::xai_visibility_filtering_proto as vf_pb;\n"
             "use std::{collections::{HashMap, HashSet}, future::Future, pin::Pin};\n"
             "const FILTER_TWEETS: ClientRpc = ClientRpc; const EVALUATE_TWEETS: ClientRpc = ClientRpc; const FILTER_SEARCH: ClientRpc = ClientRpc;\n",
             level, "\n#[derive(Debug, Clone)]\n", item(vf, "pub struct TweetVisibility {"), item(vf, "impl TweetVisibility {"),
             item(vf, "pub(crate) fn action_from_strato_reason("), "\n",
             re.search(r"pub\(crate\) const XAI_VF_MAX_BATCH_SIZE: usize = \d+;", vf)[0], "\n",
             item(vf, "fn decode_exact<In, Out>("),
             "\n#[derive(Clone)]\npub struct XaiVfClient { pub client: vf_pb::Service, pub config: CallConfig }\n"
             "unsafe impl Send for XaiVfClient {} unsafe impl Sync for XaiVfClient {}\nimpl XaiVfClient {\n",
             item(vf, "pub async fn filter_tweets("), item(vf, "pub async fn evaluate_tweets("), item(vf, "pub async fn filter_search("),
             item(item(vf, "impl VfClient for XaiVfClient {"), "async fn get_result(").replace("get_result(", "upstream_get_result("),
             "\n}\npub trait VfClient { fn get_result(&self, post_ids: Vec<u64>, safety_level: SafetyLevel, for_user_id: u64, "
             "context: Option<TwitterContextViewer>) -> Pin<Box<dyn Future<Output = HashMap<u64, Result<TweetVisibility>>> + '_>>; }\n"
             "impl VfClient for XaiVfClient { fn get_result(&self, a: Vec<u64>, b: SafetyLevel, c: u64, d: Option<TwitterContextViewer>) "
             "-> Pin<Box<dyn Future<Output = HashMap<u64, Result<TweetVisibility>>> + '_>> { Box::pin(self.upstream_get_result(a, b, c, d)) } }\n",
             item(vf, "pub(crate) fn plan_evaluate_chunks("), item(vf, "pub(crate) fn decode_response("),
             item(vf, "pub(crate) fn to_proto_safety_level("), item(vf, "pub(crate) fn result_to_visibility("),
             item(vf, "pub(crate) fn chunk_results("), "}\n}\n"]
    for folder, names in (("candidate_hydrators", ("vf_candidate_hydrator", "vf_following_candidate_hydrator")),
                          ("filters", ("vf_filter", "ancillary_vf_filter"))):
        parts.append(f"pub mod {folder} {{\n")
        for name in names:
            body = code(src[HOME + f"{folder}/{name}.rs"]).replace("use tonic::async_trait;\n", "")
            parts.append(f"pub mod {name} {{\n" + re.sub(r"^use (xai_|anyhow|futures|tonic)", r"use crate::\1", body, flags=re.M) + "}\n")
        parts.append("}\n")
    return plain("".join(parts)) + DRIVER


# ---------------------------------------------------------------- Lean

RUNNER = r'''
import VisibilityFlow
open Visibility VisibilityFlow

def h (a b c d : Nat) : Nat :=
  let m := 2147483647
  let x := (a * 7919 + b * 104729 + c * 1299709 + d * 15485863 + 12345) % m
  let x := (x * x + 7) % m
  (x * x + 11) % m / 7

def acts : List Act := [.NotEvaluated, .Allow, .Drop, .Interstitial, .Downrank, .Tombstone, .Avoid]
def act (a : Act) : String := ((reprStr a).splitOn ".").getLast!
def action (n : Nat) : Option (Option Act) :=
  if n = 0 then none else if n = 1 then some none else some (some (acts[n - 2]?.getD .Allow))
def reasonOf : Nat → Option (Option FilteredReason)
  | 0 => none | 1 => some none | 2 => some (some .UnspecifiedReason) | 3 => some (some .ViewerMutesAuthor)
  | 4 => some (some (.SafetyResult none .Interstitial)) | 5 => some (some (.SafetyResult none .NotEvaluated))
  | 6 => some (some .TweetIsBounced) | _ => some (some (.TweetMatchesViewerMutedKeyword "w"))
def why : Option FilteredReason → String
  | none => "-"
  | some (.SafetyResult _ a) => "SafetyResult:" ++ act a
  | some (.TweetMatchesViewerMutedKeyword _) => "TweetMatchesViewerMutedKeyword"
  | some r => ((reprStr r).splitOn ".").getLast!

def service (seed l k : Nat) (ids : List Nat) : Reply :=
  let row := fun copy i => (⟨i, action (h (seed + copy) l k (i + 10) % 10), reasonOf (h (seed + copy) l k (i + 5000) % 8)⟩ : Wire)
  if h seed l k 0 % 3 = 0 then none else some <| match h seed l k 1 % 5 with
    | 2 => (ids.filter fun i => h seed l k (i + 9000) % 3 != 0).map (row 0)
    | 3 => (70 :: ids.reverse).map (row 0)
    | 4 => ids.map (row 0) ++ ids.map (row 1)
    | _ => ids.map (row 0)
def levels (seed : Nat) : SafetyLevel → Nat → List Nat → Reply
  | .TimelineHome => service seed 1 | .TimelineHomeRecommendations => service seed 2 | _ => fun _ _ => none

/-- The model nests functions, which is slow to run. This table reads the same, by `look_table`. -/
def table (send : Nat → List Nat → Reply) (ids : List Nat) :
    List (List Nat × Option (List (Nat × Visibility))) :=
  (rpcs ids).reverse.map fun p => (p.1, (send p.2 p.1).map (chunkResults p.1))
def look (t : List (List Nat × Option (List (Nat × Visibility)))) (ids : List Nat) : Answers := fun i =>
  match t.find? fun r => r.1.contains i && r.2.isSome with
  | some r => some (lastOf (r.2.getD []) i)
  | none => if i ∈ ids then some none else none
theorem look_table (send : Nat → List Nat → Reply) (ids : List Nat) :
    look (table send ids) ids = callVf send ids := by
  funext i
  rw [call_exact, look, table, List.find?_map, answeredBy]
  simp only [Function.comp_def, Option.isSome_map]
  cases h : (rpcs ids).reverse.find? fun p => p.1.contains i && (send p.2 p.1).isSome with
  | none => rfl
  | some p =>
    have := List.find?_some h
    simp only [Bool.and_eq_true] at this
    obtain ⟨ws, e⟩ := Option.isSome_iff_exists.1 this.2
    simp [e]
theorem shown_rows (f send rows) : shownRows f send rows =
    (rows.filter fun c => survives (hydrateRow (results f send rows) c)).map (·.id) := rfl

/-- An outcome code with the RPC and place it came from. -/
def codes (seed l k n : Nat) : Option (List (Nat × Nat × Nat)) :=
  let clean := h seed l 999 0 % 3 != 0
  if !clean && h seed l k 1 % 5 == 0 then none else
  let n := if !clean && h seed l k 1 % 5 == 1 then n - 1 else n
  some <| (List.range n).map fun j =>
    (if !clean && h seed l k (j + 10) % 60 == 0 then 0 else 1 + h seed l k (j + 10) % 6, k, j)

def outcomeWire (c : Nat) (n : Int) : Option OutcomeWire := match c with
  | 0 => none | 1 | 2 => some .Allowed | 3 => some (.Dropped (some n)) | 4 => some (.Dropped none)
  | 5 => some .NotFound | _ => some .Failed
def named (n : Int) : Bool := 0 ≤ n && n < 8
def outcome : Option OutcomeWire → String
  | none => "!" | some (.Dropped r) => "Dropped:" ++ (r.map toString).getD "-"
  | some o => ((reprStr o).splitOn ".").getLast!
def join' (xs : List String) : String := " ".intercalate xs

abbrev In := StateM (List Nat)
def next : In Nat := modifyGet fun s => (s.headD 0, s.tail)
def many (p : In α) : In (List α) := do (List.range (← next)).mapM fun _ => p
def opt : In (Option Nat) := do let n ← next; return if n = 0 then none else some n

def one : In String := do
  let kind ← next
  let seed ← next
  match kind with
  | 0 =>
    let ids ← many next
    let t := table (service seed 1) ids
    let m := look t ids
    return join' <| (List.range 71).map fun i => match m i with
      | none => "." | some none => "!"
      | some (some v) => s!"{act v.action}/{why v.reason}/{why v.toReason}"
  | 1 | 2 =>
    let rows ← many do
      return ({id := ← next, inNetwork := (← next) == 1, ancestors := ← many next, tombstones := ← many next,
               quoted := ← opt, retweeted := ← opt} : Row)
    let f : Feed := if kind = 1 then .ForYou else .Following
    let home := asks f .TimelineHome rows
    let other := asks f .TimelineHomeRecommendations rows
    let t := table (levels seed .TimelineHome) home
    let u := table (levels seed .TimelineHomeRecommendations) other
    let m : Answers := fun i => (look t home i).or (look u other i)
    have _same : m = results f (levels seed) rows := by
      funext i; simp only [m, t, u, look_table, results, home, other]
    return join' (rows.map fun c => match hydrateRow m c with
      | none => s!"{c.id}:-:-" | some (a, d) => s!"{c.id}:{(a.map act).getD "-"}:{d}") ++ " | " ++
      join' (((rows.filter fun c => survives (hydrateRow m c)).map (·.id)).map toString)
  | 3 =>
    let ts ← many do return ({id := ← next, outer := ← opt} : Entry)
    let out := evaluateTweets (fun k c => codes seed 70 k c.length)
      (fun (c, k, j) => match c with
        | 0 => none | 5 => some "NotEvaluated" | 6 => some "Failed" | _ => some s!"{k}.{j}") ts
    return join' ((plan ts).map fun c => ",".intercalate (c.map toString)) ++ " | " ++
      (out.map join').getD "!"
  | 4 =>
    let ids ← many next
    let out := filterSearch (fun k c => codes seed 80 k c.length)
      (fun (c, k, j) => decodeOutcome named (outcomeWire c (k * 50 + j))) ids
    return (out.map fun os => join' (os.map (outcome ∘ some))).getD "!"
  | _ =>
    let rs : List FilteredReason := [.ContainNsfwMedia, .AuthorBlockViewer, .PossiblyUndesirable,
      .UnspecifiedReason, .AuthorAccountIsInactive, .AuthorIsProtected, .AuthorIsUnsafe, .ReportedTweet,
      .TweetMatchesViewerMutedKeyword "w", .TweetIsBounced, .AuthorIsDeactivated, .AuthorIsSuspended,
      .ViewerMutesAuthor, .TweetIsNullcast, .ExclusiveTweet, .ViewerBlocksAuthor] ++ acts.map (.SafetyResult none ·)
    return join' <| (none :: rs.map some).map (act ∘ stratoAction) ++ acts.map (toString ∘ callerDrops) ++
      ([-3, 0, 5, 7, 8, 99] : List Int).flatMap fun n => (List.range 7).flatMap fun c =>
        let o := outcome (decodeOutcome named (outcomeWire c n))
        if c = 5 then [o] else [o, o]

def main (args : List String) : IO Unit := do
  for line in (← IO.FS.readFile args.head!).splitOn "\n" do
    if line != "" then IO.println (one.run' ((line.splitOn " ").map String.toNat!)).run
'''


# ---------------------------------------------------------------- cases

def cases():
    r = random.Random(SEED)
    out = [[9, 0]]
    opt = lambda p, ids: r.choice(ids) if r.random() < p else 0
    for n in range(160):
        size = r.choice([0, 1, 5, 49, 50, 51, 99, 100, 101, 149, 170])
        span = r.choice([1, 3, 60, 70])
        ids = [r.randint(1, span) for _ in range(size)]
        if n % 8 == 0:
            ids = ids[:50] * 3
        out.append([0, r.randrange(10**6), len(ids), *ids])
    for n in range(320):
        kind = 1 + n % 2
        wide = r.random() < .3
        size = r.choice([30, 52, 60]) if wide else r.randint(0, 6)
        ids = list(range(1, 400 if wide else 9))
        line = [kind, r.randrange(10**6), size]
        for _ in range(size):
            up = [r.choice(ids) for _ in range(r.choice([0, 0, 1, 2]))]
            dead = [i for i in up if r.random() < .3] + ([r.choice(ids)] if r.random() < .1 else [])
            line += [r.choice(ids), r.randrange(3), len(up), *up, len(dead), *dead, opt(.35, ids), opt(.3, ids)]
        out.append(line)
    for n in range(200):
        size = r.choice([0, 1, 4, 12, 49, 50, 51, 60, 120, 130])
        span = r.choice([2, 5, 60, 200])
        quotes = r.choice([0, .3, .6, .97])
        line = [3, r.randrange(10**6), size]
        for _ in range(size):
            line += [r.randint(1, span), opt(quotes, range(1, span + 2))]
        out.append(line)
    for tail in (48, 49, 50, 51, 98, 99, 100):  # quotes of one outer around the split, the outer first, last or repeated
        quotes = [x for i in range(tail) for x in (100 + i, 7)]
        for body in ([7, 0] + quotes, quotes + [7, 0], [5, 0] + quotes + [7, 0, 7, 0]):
            out.append([3, 3 * tail, len(body) // 2, *body])
    for _ in range(80):
        size = r.choice([0, 1, 49, 50, 51, 100, 120])
        out.append([4, r.randrange(10**6), size, *(r.randint(1, 99) for _ in range(size))])
    return [" ".join(map(str, c)) for c in out]


def coverage(lines, answers):
    """The random cases must reach the branches that matter."""
    by = {}
    for line, a in zip(lines, answers):
        by.setdefault(line.split(" ")[0], []).append((line, a))
    seen = {
        "error, absent and default answers": any("!" in a and "." in a.split() and "NotEvaluated" in a for _, a in by["0"]),
        "failed own answers": all(any(":-:-" in a for _, a in by[k]) for k in "12"),
        "attached posts that drop": all(any("Allow:true" in a for _, a in by[k]) for k in "12"),
        "whole evaluation failures and successes": {a.endswith("| !") for _, a in by["3"]} == {True, False},
        "split quote groups": any(a.count(" 0,") + a.startswith("0,") > 1 for _, a in by["3"]),
        "whole search failures and successes": {a == "!" for _, a in by["4"]} == {True, False},
        "unnamed search reasons": any("Dropped:0" in a for _, a in by["4"]),
    }
    for name, ok in seen.items():
        need(ok, f"no case reaches {name}")
    return {k: len(v) for k, v in by.items()}


def main():
    need(len(sys.argv) == 2, "usage: checks/VisibilityFlow.py UPSTREAM_ROOT")
    for tool in ("lean", "rustc"):
        need(shutil.which(tool), f"{tool} is not on PATH")
    root = Path(sys.argv[1])
    src = {}
    for path, digest in DIGESTS.items():
        with open(root / path, "rb") as f:
            data = f.read()
        need(sha256(data).hexdigest() == digest, f"{path} does not have the pinned digest")
        src[path] = data.decode()
    check_text(src)
    with TemporaryDirectory(prefix="visibility-flow-") as tmp:
        tmp = Path(tmp)
        env = {**os.environ, "LEAN_PATH": str(tmp), "LEAN_NUM_THREADS": "1"}

        def build(*modules):
            for m in modules:
                (tmp / f"{m}.lean").write_text((ROOT / f"{m}.lean").read_text())
                run("lean", "-DwarningAsError=true", "-R", tmp, "-o", tmp / f"{m}.olean", tmp / f"{m}.lean", env=env)

        def build_rig():
            (tmp / "rig.rs").write_text(rust(src))
            run("rustc", "--edition=2024", "-Awarnings", "-o", tmp / "rig", tmp / "rig.rs")

        with ThreadPoolExecutor(2) as pool:  # two at a time, one thread each
            for job in [pool.submit(build_rig), pool.submit(build, "Visibility"),
                        pool.submit(build, "Filters", "FilterComposition")]:
                job.result()
        build("VisibilityFlow")
        names = re.findall(r"^theorem ([\w.']+)", (ROOT / "VisibilityFlow.lean").read_text(), re.M)
        need(len(names) == len(set(names)) and len(names) > 60, "theorem names are missing or repeated")
        (tmp / "Axioms.lean").write_text("import VisibilityFlow\n" + "".join(
            f"#print axioms VisibilityFlow.{n}\n" for n in names))
        used = run("lean", tmp / "Axioms.lean", env=env)
        axioms = set(re.findall(r"[\w.]+", " ".join(re.findall(r"axioms: \[(.*?)\]", used, re.S))))
        need(used.count("VisibilityFlow.") == len(names) and axioms <= {"propext", "Classical.choice", "Quot.sound"},
             f"unexpected axioms: {axioms}")
        lines = cases()
        (tmp / "cases.txt").write_text("\n".join(lines))
        r = subprocess.run([tmp / "rig"], input="\n".join(lines), text=True, capture_output=True)
        need(r.returncode == 0, r.stderr[-3000:])
        theirs = r.stdout.split("\n")[:-1]
        (tmp / "Runner.lean").write_text(RUNNER)
        ours = run("lean", "--run", tmp / "Runner.lean", tmp / "cases.txt", env=env).split("\n")[:-1]
    need(len(theirs) == len(ours) == len(lines), f"{len(theirs)} Rust and {len(ours)} Lean answers for {len(lines)} cases")
    for line, a, b in zip(lines, theirs, ours):
        need(a == b, f"case {line[:300]}\nRust {a[:900]}\nLean {b[:900]}")
    n = coverage(lines, theirs)
    print(f"{len(DIGESTS)} pinned files. {len(names)} theorems, standard axioms only.")
    print(f"Rust and Lean agree on {n['0']} filter_tweets calls, {n['1']} For You and {n['2']} Following pages, "
          f"{n['3']} evaluate_tweets calls, {n['4']} filter_search calls and the outcome table.")


if __name__ == "__main__":
    main()
