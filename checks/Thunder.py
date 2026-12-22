"""Check Thunder.lean, then compare it with the pinned Thunder source.

usage: python3 -B checks/Thunder.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. The upstream post store, request
service, feeder and consumer are compiled as whole, unedited files. Their external crates are
replaced by the small stand-ins below. The wall clock is replaced by overriding clock_gettime, so
hours pass without waiting and without touching the source. Work happens in a private temporary
directory.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
CASES, FEEDS, POLLS = 2000, 500, 500
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Small limits so that random cases reach every one of them. SCAN stays below CAP, as upstream.
SMALL = {"MAX_POSTING_LIST_SIZE": 5, "MAX_TINY_POSTS_PER_USER_SCAN": 3, "MAX_ORIGINAL_POSTS_PER_AUTHOR": 2,
         "MAX_REPLY_POSTS_PER_AUTHOR": 2, "MAX_VIDEO_POSTS_PER_AUTHOR": 2, "MAX_POSTS_TO_RETURN": 7,
         "MAX_VIDEOS_TO_RETURN": 3, "MAX_INPUT_LIST_SIZE": 4}
LIMITS = "{ cap := 5, scan := 3, originals := 2, replies := 2, videos := 2, posts := 7, videoPosts := 3, input := 4 }"
DAY = 86400
RET = 2 * DAY
BLOCKED = 1720665183188922368
DIGESTS = {
    "thunder/args.rs": "295ca38bac7f114dd043f21bd9fcf5b37097784d13130ad2e082801c1393284b",
    "thunder/config.rs": "d24a126f534cea073e58acca6dc07a330770779ac8bec72cf66f922c2dc40954",
    "thunder/kafka/mod.rs": "bfdff5d5840f77f7b68d4b4c5da8fb43c0e45be94118ee729941e5c06f010fdb",
    "thunder/kafka/tweet_events_listener.rs": "37ce36d16014fa8f719db75bc54cc4362b52869723c3ac8f06867875d5f2a705",
    "thunder/kafka/tweet_events_listener_v2.rs": "f623e0cee248554ab493098997364e2038ad0ebbb1c282d5f9455f5122befe04",
    "thunder/kafka/utils.rs": "3386350a0f69175c3319cc14390502a3f3aa53ab92d32740c4ab0df81c648d51",
    "thunder/kafka_utils.rs": "b2c8ef02d2c0d0c4f59876bb3707bb454e9a15a3a32ea705e70cd88cc2212282",
    "thunder/main.rs": "c0c50f35dc24c6ead18334cc643a9a7903408c9ef977c66142f1276e93bec132",
    "thunder/metrics.rs": "6fbf0334b5bf3e8b7ddecf9a771b103290f390076f47406c128ab440d487a72e",
    "thunder/posts/mod.rs": "1494eb72209a5e1274c34fb68e9dc402e6f371139144b396cc1fa17b0c1fbea7",
    "thunder/posts/post_store.rs": "83bf150ddfa1bea90e72e33e5f1cb3e2d7ed77ba52381d9ec873dd7809fc7de1",
    "thunder/schema/tweet_events.rs": "7af52d0a2b2bc500cc04f676e844be46c4952007fa79b128e0ca3e6e5e5d5f87",
    "thunder/thunder_service.rs": "eafff3afb94d3027712e9888bf075b6f02dc6c9c704c86b13d8c4a51ff465b58",
}
# Text in files that are read but not run, in this order, with whitespace collapsed.
READ_ONLY = {
    "thunder/main.rs": [
        "kafka_utils::start_kafka(&args, post_store.clone(), &xai_user, tx).await?;",
        "wait_for_catchup(&mut rx, num_catchup_signals, terminated).await",
        "post_store.finalize_init().await?;",
        "Arc::clone(&post_store).start_auto_trim(2);",
        "http_server.set_readiness(true);",
    ],
    "thunder/kafka_utils.rs": [
        "if args.is_serving { let unique_id = uuid::Uuid::new_v4().to_string();",
        ".with_auto_offset_reset(args.auto_offset_reset.clone())",
        "start_tweet_event_processing_v2(",
        "if !args.is_serving {",
        ".with_enable_auto_commit(false)",
        ".with_enable_idempotence(true)",
        "start_tweet_event_processing(tweet_events_consumer_config, producer_config, args).await;",
    ],
    "thunder/args.rs": [
        '#[arg(long, default_value = "earliest")] pub auto_offset_reset: String,',
        '#[arg(long, default_value = "1000")] pub kafka_batch_size: usize,',
        "#[arg(long, default_value_t = 172800)] pub post_retention_seconds: u64,",
        '#[arg(long, default_value = "32")] pub kafka_num_threads: usize,',
        "#[arg(long, default_value_t = 0)] pub request_timeout_ms: u64,",
    ],
    "thunder/schema/tweet_events.rs": [
        "pub struct QuotedTweetDeleteEvent { pub quoting_tweet_id: Option<i64>,",
    ],
}
MACROS = r"""
extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro_derive(Parser, attributes(arg, command))]
pub fn parser(_: TokenStream) -> TokenStream { TokenStream::new() }
#[proc_macro_attribute]
pub fn async_trait(_: TokenStream, item: TokenStream) -> TokenStream { item }
"""

# One crate stands in for every external crate. rustc sees it under each of their names.
STUBS = r"""
#![allow(async_fn_in_trait, dead_code)]
use std::cell::{Cell, Ref, RefCell, RefMut};
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::future::Future;
use std::hash::Hash;
use std::ops::{Deref, DerefMut};
use std::pin::Pin;
use std::rc::Rc;
use std::task::{Context as Cx, Poll, Waker};
use std::time::Duration;
pub use macros::*;

// ---- anyhow
#[derive(Debug)] pub struct Error(pub String);
pub type Result<T, E = Error> = std::result::Result<T, E>;
impl fmt::Display for Error { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { f.write_str(&self.0) } }
pub trait Context<T> { fn context(self, c: &str) -> Result<T>; }
impl<T, E: fmt::Display> Context<T> for std::result::Result<T, E> {
    fn context(self, c: &str) -> Result<T> { self.map_err(|e| Error(format!("{c}: {e}"))) }
}
#[macro_export] macro_rules! bail { ($($x:tt)*) => { return Err($crate::Error(format!($($x)*))) } }
// ---- log
#[macro_export] macro_rules! info { ($($x:tt)*) => {{ let _ = format!($($x)*); }} }
#[macro_export] macro_rules! warn { ($($x:tt)*) => {{ let _ = format!($($x)*); }} }
#[macro_export] macro_rules! debug { ($($x:tt)*) => {{ let _ = format!($($x)*); }} }
#[macro_export] macro_rules! error { ($($x:tt)*) => {{ let _ = format!($($x)*); }} }
// ---- lazy_static
#[macro_export] macro_rules! lazy_static {
    ($(#[$m:meta])* static ref $n:ident: $t:ty = $e:expr;) => { $(#[$m])* static $n: std::sync::LazyLock<$t> = std::sync::LazyLock::new(|| $e); }
}

// ---- dashmap. A write while the same map is borrowed panics, where the real one could deadlock.
pub struct DashMap<K, V>(RefCell<HashMap<K, V>>);
pub struct Held<'a, K, V>(Ref<'a, HashMap<K, V>>, K);
pub struct HeldMut<'a, K, V>(RefMut<'a, HashMap<K, V>>, K);
pub struct Slot<'a, K, V>(&'a DashMap<K, V>, K);
impl<K: Eq + Hash, V> Held<'_, K, V> { pub fn key(&self) -> &K { &self.1 } pub fn value(&self) -> &V { &self.0[&self.1] } }
impl<K: Eq + Hash, V> Deref for Held<'_, K, V> { type Target = V; fn deref(&self) -> &V { self.value() } }
impl<K: Eq + Hash, V> HeldMut<'_, K, V> { pub fn value_mut(&mut self) -> &mut V { self.0.get_mut(&self.1).unwrap() } }
impl<K: Eq + Hash, V> Deref for HeldMut<'_, K, V> { type Target = V; fn deref(&self) -> &V { &self.0[&self.1] } }
impl<K: Eq + Hash, V> DerefMut for HeldMut<'_, K, V> { fn deref_mut(&mut self) -> &mut V { self.value_mut() } }
impl<K: Eq + Hash + Copy, V> DashMap<K, V> {
    pub fn new() -> Self { DashMap(RefCell::new(HashMap::new())) }
    pub fn get(&self, k: &K) -> Option<Held<'_, K, V>> { let m = self.0.borrow(); m.contains_key(k).then(|| Held(m, *k)) }
    pub fn get_mut(&self, k: &K) -> Option<HeldMut<'_, K, V>> { let m = self.0.borrow_mut(); m.contains_key(k).then(|| HeldMut(m, *k)) }
    pub fn insert(&self, k: K, v: V) -> Option<V> { self.0.borrow_mut().insert(k, v) }
    pub fn remove(&self, k: &K) -> Option<(K, V)> { self.0.borrow_mut().remove(k).map(|v| (*k, v)) }
    pub fn remove_if(&self, k: &K, f: impl FnOnce(&K, &V) -> bool) -> Option<(K, V)> {
        let mut m = self.0.borrow_mut();
        if m.get(k).is_some_and(|v| f(k, v)) { m.remove(k).map(|v| (*k, v)) } else { None }
    }
    pub fn contains_key(&self, k: &K) -> bool { self.0.borrow().contains_key(k) }
    pub fn entry(&self, k: K) -> Slot<'_, K, V> { Slot(self, k) }
    pub fn len(&self) -> usize { self.0.borrow().len() }
    pub fn capacity(&self) -> usize { self.0.borrow().capacity() }
    pub fn clear(&self) { self.0.borrow_mut().clear() }
    fn keys(&self) -> Vec<K> { self.0.borrow().keys().copied().collect() }
    pub fn iter(&self) -> impl Iterator<Item = Held<'_, K, V>> { self.keys().into_iter().map(|k| Held(self.0.borrow(), k)) }
    pub fn iter_mut(&self) -> impl Iterator<Item = HeldMut<'_, K, V>> { self.keys().into_iter().map(|k| HeldMut(self.0.borrow_mut(), k)) }
}
impl<'a, K: Eq + Hash + Copy, V: Default> Slot<'a, K, V> {
    pub fn or_default(self) -> HeldMut<'a, K, V> { let mut m = self.0.0.borrow_mut(); m.entry(self.1).or_default(); HeldMut(m, self.1) }
}

// ---- tokio: one thread, tasks polled in turn, time that moves only when told
type Task = Pin<Box<dyn Future<Output = ()>>>;
thread_local! {
    static TASKS: RefCell<Vec<Task>> = const { RefCell::new(Vec::new()) };
    static TICKS: Cell<u64> = const { Cell::new(0) };
    pub static PANICS: Cell<usize> = const { Cell::new(0) };
}
pub struct Yield(bool);
impl Future for Yield { type Output = (); fn poll(mut self: Pin<&mut Self>, _: &mut Cx) -> Poll<()> {
    if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending } } }
pub struct JoinHandle<T>(Rc<RefCell<Option<T>>>);
impl<T> Future for JoinHandle<T> { type Output = std::result::Result<T, Error>; fn poll(self: Pin<&mut Self>, _: &mut Cx) -> Poll<Self::Output> {
    match self.0.borrow_mut().take() { Some(v) => Poll::Ready(Ok(v)), None => Poll::Pending } } }
pub fn spawn<F: Future + 'static>(f: F) -> JoinHandle<F::Output> {
    let slot = Rc::new(RefCell::new(None));
    let out = slot.clone();
    TASKS.with(|t| t.borrow_mut().push(Box::pin(async move { let v = f.await; *out.borrow_mut() = Some(v); })));
    JoinHandle(slot)
}
/// Poll every task until `rounds` passes go by. Enough passes means nothing else can move.
pub fn settle(rounds: usize) {
    let mut cx = Cx::from_waker(Waker::noop());
    for _ in 0..rounds {
        let mut now = TASKS.with(|t| std::mem::take(&mut *t.borrow_mut()));
        now.retain_mut(|t| match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| t.as_mut().poll(&mut cx))) {
            Ok(p) => p.is_pending(),
            Err(_) => { PANICS.with(|p| p.set(p.get() + 1)); false }
        });
        TASKS.with(|t| { let mut t = t.borrow_mut(); now.append(&mut t); *t = now; });
    }
}
pub fn block_on<F: Future>(f: F) -> F::Output {
    let mut f = Box::pin(f);
    let mut cx = Cx::from_waker(Waker::noop());
    for _ in 0..1_000_000 { if let Poll::Ready(v) = f.as_mut().poll(&mut cx) { return v; } settle(1); }
    panic!("stalled")
}
pub fn drop_tasks() { TASKS.with(|t| t.borrow_mut().clear()); }
pub mod task {
    use super::*;
    /// Runs at once, but the caller resumes a turn later, so another task may run in between.
    pub fn spawn_blocking<T: 'static>(f: impl FnOnce() -> T) -> impl Future<Output = std::result::Result<T, Error>> { let v = f(); async move { Yield(false).await; Ok(v) } }
}
pub mod time {
    use super::*;
    pub use std::time::Instant as StdInstant;
    pub enum MissedTickBehavior { Skip }
    #[derive(Clone, Copy)] pub struct Instant(u64);
    impl Instant { pub fn now() -> Self { Instant(TICKS.with(|t| t.get())) } }
    impl std::ops::Add<Duration> for Instant { type Output = Instant; fn add(self, d: Duration) -> Instant { Instant(self.0 + d.as_secs()) } }
    pub struct Interval(u64, u64);
    pub fn interval_at(start: Instant, d: Duration) -> Interval { Interval(start.0, d.as_secs()) }
    pub fn interval(d: Duration) -> Interval { interval_at(Instant::now(), d) }
    impl Interval {
        pub fn set_missed_tick_behavior(&mut self, _: MissedTickBehavior) {}
        pub async fn tick(&mut self) { while TICKS.with(|t| t.get()) < self.0 { Yield(false).await } self.0 += self.1; }
    }
    pub async fn sleep(_: Duration) { Yield(false).await }
    pub fn advance(secs: u64) { TICKS.with(|t| t.set(t.get() + secs)) }
}
pub mod sync {
    use super::*;
    pub struct RwLock<T>(RefCell<T>);
    impl<T> RwLock<T> {
        pub fn new(v: T) -> Self { RwLock(RefCell::new(v)) }
        pub async fn read(&self) -> Ref<'_, T> { loop { if let Ok(g) = self.0.try_borrow() { return g } Yield(false).await } }
        pub async fn write(&self) -> RefMut<'_, T> { loop { if let Ok(g) = self.0.try_borrow_mut() { return g } Yield(false).await } }
    }
    pub struct Semaphore(Cell<usize>);
    pub struct Permit(std::sync::Arc<Semaphore>);
    impl Drop for Permit { fn drop(&mut self) { self.0.0.set(self.0.0.get() + 1) } }
    impl Semaphore {
        pub fn new(n: usize) -> Self { Semaphore(Cell::new(n)) }
        pub async fn acquire_owned(self: std::sync::Arc<Self>) -> Result<Permit> {
            while self.0.get() == 0 { Yield(false).await } self.0.set(self.0.get() - 1); Ok(Permit(self.clone())) }
    }
    pub mod mpsc {
        use super::super::*;
        pub struct Sender<T>(pub Rc<RefCell<Vec<T>>>);
        impl<T> Clone for Sender<T> { fn clone(&self) -> Self { Sender(self.0.clone()) } }
        impl<T> Sender<T> { pub async fn send(&self, v: T) -> Result<()> { self.0.borrow_mut().push(v); Ok(()) } }
    }
}

// ---- governor: a bucket that never refills
pub mod clock { pub struct DefaultClock; }
pub mod state { pub struct InMemoryState; pub struct NotKeyed; }
pub struct Quota(u32);
impl Quota { pub fn per_second(n: std::num::NonZeroU32) -> Self { Quota(n.get()) } }
pub struct RateLimiter<A, B, C>(Cell<u32>, std::marker::PhantomData<(A, B, C)>);
impl<A, B, C> RateLimiter<A, B, C> {
    pub fn direct(q: Quota) -> Self { RateLimiter(Cell::new(q.0), std::marker::PhantomData) }
    pub fn check(&self) -> std::result::Result<(), ()> { if self.0.get() == 0 { return Err(()) } self.0.set(self.0.get() - 1); Ok(()) }
}
// ---- tonic
pub struct Request<T>(pub T);
impl<T> Request<T> { pub fn into_inner(self) -> T { self.0 } }
pub struct Response<T>(pub T);
impl<T> Response<T> { pub fn new(v: T) -> Self { Response(v) } pub fn into_inner(self) -> T { self.0 } }
#[derive(Debug, PartialEq)] pub enum Status { Exhausted, Internal }
impl Status { pub fn resource_exhausted(_: &str) -> Self { Status::Exhausted } pub fn internal(_: String) -> Self { Status::Internal } }
pub mod codec { pub enum CompressionEncoding { Zstd } }

// ---- xai_thunder_proto and prost. Payloads are indexes into a table of events.
#[derive(Debug, Clone, Copy, Default, PartialEq)] pub struct LightPost {
    pub post_id: i64, pub author_id: i64, pub created_at: i64, pub in_reply_to_post_id: Option<i64>, pub in_reply_to_user_id: Option<i64>,
    pub is_retweet: bool, pub is_reply: bool, pub source_post_id: Option<i64>, pub source_user_id: Option<i64>, pub has_video: bool, pub conversation_id: Option<i64> }
pub type TweetCreateEvent = LightPost;
#[derive(Debug, Clone, Copy, Default, PartialEq)] pub struct TweetDeleteEvent { pub post_id: i64, pub deleted_at: i64 }
#[derive(Debug, Clone, Default)] pub struct InNetworkEvent { pub event_variant: Option<in_network_event::EventVariant> }
pub mod in_network_event { #[derive(Debug, Clone)] pub enum EventVariant { TweetCreateEvent(super::TweetCreateEvent), TweetDeleteEvent(super::TweetDeleteEvent) } }
thread_local! { static WIRE: RefCell<Vec<InNetworkEvent>> = const { RefCell::new(Vec::new()) }; }
pub trait Message { fn encode_to_vec(&self) -> Vec<u8>; }
impl Message for InNetworkEvent { fn encode_to_vec(&self) -> Vec<u8> {
    WIRE.with(|w| { let mut w = w.borrow_mut(); w.push(self.clone()); (w.len() - 1).to_le_bytes().to_vec() }) } }
pub fn index(p: &[u8]) -> Result<usize> { Ok(usize::from_le_bytes(p.try_into().context("bad payload")?)) }
pub fn decode(p: &[u8]) -> Result<InNetworkEvent> { let i = index(p)?; Ok(WIRE.with(|w| w.borrow()[i].clone())) }
#[derive(Debug, Clone, Default)] pub struct PerAuthorLimits { pub max_posts_per_author: Option<u32>, pub max_replies_reposts_per_author: Option<u32> }
#[derive(Debug, Clone, Default)] pub struct GetInNetworkPostsRequest { pub user_id: u64, pub following_user_ids: Vec<u64>, pub max_results: u32,
    pub exclude_tweet_ids: Vec<u64>, pub algorithm: String, pub debug: bool, pub is_video_request: bool, pub per_author_limits: Option<PerAuthorLimits> }
#[derive(Debug, Clone, Default)] pub struct GetInNetworkPostsResponse { pub posts: Vec<LightPost> }
pub mod in_network_posts_service_server {
    use super::*;
    pub trait InNetworkPostsService { async fn get_in_network_posts(&self, r: Request<GetInNetworkPostsRequest>) -> std::result::Result<Response<GetInNetworkPostsResponse>, Status>; }
    pub struct InNetworkPostsServiceServer<T>(T);
    impl<T> InNetworkPostsServiceServer<T> { pub fn new(t: T) -> Self { Self(t) }
        pub fn accept_compressed(self, _: codec::CompressionEncoding) -> Self { self } pub fn send_compressed(self, _: codec::CompressionEncoding) -> Self { self } }
}

// ---- xai_kafka: consumers read SCRIPT, producers write SENT
#[derive(Clone, Default)] pub struct KafkaMessage { pub payload: Option<Vec<u8>> }
pub struct KafkaProducerConfig;
pub struct PartitionLag { pub partition_id: i32, pub lag: i64 }
thread_local! {
    pub static SCRIPT: RefCell<VecDeque<(Vec<KafkaMessage>, i64)>> = const { RefCell::new(VecDeque::new()) };
    pub static SENT: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    pub static FAIL_SEND: Cell<usize> = const { Cell::new(usize::MAX) };
    pub static COMMITS: Cell<usize> = const { Cell::new(0) };
    static LAG: Cell<i64> = const { Cell::new(0) };
}
pub struct KafkaProducer;
impl KafkaProducer {
    pub fn new(_: KafkaProducerConfig) -> Self { KafkaProducer }
    pub async fn start(&mut self) -> Result<()> { Ok(()) }
    pub async fn send(&self, p: &[u8]) -> Result<()> {
        if SENT.with(|s| s.borrow().len()) == FAIL_SEND.with(|f| f.get()) { FAIL_SEND.with(|f| f.set(usize::MAX)); return Err(Error("send".into())) }
        SENT.with(|s| s.borrow_mut().push(p.to_vec())); Ok(()) }
}
pub mod config { #[derive(Clone, Default)] pub struct Base { pub topic: String } #[derive(Clone, Default)] pub struct KafkaConsumerConfig { pub base_config: Base, pub partitions: Option<Vec<i32>> } }
pub mod consumer {
    use super::*;
    pub struct KafkaConsumer(Vec<i32>);
    impl KafkaConsumer {
        pub fn new(c: config::KafkaConsumerConfig) -> Self { KafkaConsumer(c.partitions.unwrap()) }
        pub async fn start(&mut self) -> Result<()> { Ok(()) }
        pub async fn poll(&mut self, _: usize) -> Result<Vec<KafkaMessage>> { loop {
            if let Some((m, lag)) = SCRIPT.with(|s| s.borrow_mut().pop_front()) { LAG.with(|l| l.set(lag)); return Ok(m) } Yield(false).await } }
        pub async fn get_partition_lags(&self) -> Result<Vec<PartitionLag>> { Ok(self.0.iter().map(|&p| PartitionLag { partition_id: p, lag: LAG.with(|l| l.get()) }).collect()) }
        pub fn commit_offsets(&mut self) -> Result<()> { COMMITS.with(|c| c.set(c.get() + 1)); Ok(()) }
    }
}
"""

# The crate: upstream files by path, plus stand-ins for generated and remote parts.
CRATE = r"""
#![allow(dead_code, unused_imports, unused_variables, unused_mut)]
#[path = "@UP@/args.rs"] pub mod args;
#[path = "@CONFIG@"] pub mod config;
#[path = "@UP@/kafka/mod.rs"] pub mod kafka;
#[path = "@UP@/posts/mod.rs"] pub mod posts;
#[path = "@UP@/thunder_service.rs"] pub mod thunder_service;
pub mod metrics {
    #[derive(Clone, Copy)] pub struct Metric;
    impl Metric { pub fn inc(&self) {} pub fn dec(&self) {} pub fn set(&self, _: f64) {} pub fn observe(&self, _: f64) {} pub fn with_label_values<T: ?Sized>(&self, _: &T) -> Metric { Metric } }
    pub struct Timer; impl Timer { pub fn new(_: Metric) -> Self { Timer } }
@METRICS@
}
pub mod schema {
    pub mod tweet {
        #[derive(Clone, Default)] pub struct Reply { pub in_reply_to_status_id: Option<i64>, pub in_reply_to_user_id: Option<i64> }
        #[derive(Clone, Default)] pub struct Share { pub source_status_id: Option<i64>, pub source_user_id: Option<i64> }
        #[derive(Clone, Default)] pub struct Core { pub nullcast: Option<bool>, pub created_at_secs: Option<i64>, pub reply: Option<Reply>, pub share: Option<Share>, pub conversation_id: Option<i64> }
        #[derive(Clone, Default)] pub struct Tweet { pub id: Option<i64>, pub core_data: Option<Core>, pub media: Option<Vec<super::tweet_media::Entity>> }
    }
    pub mod tweet_media {
        #[derive(Clone, Default)] pub struct VideoInfo { pub duration_millis: Option<i32> }
        #[derive(Clone)] pub enum MediaInfo { VideoInfo(VideoInfo), Other }
        #[derive(Clone)] pub struct Entity { pub media_info: Option<MediaInfo> }
    }
    pub mod tweet_events {
        use super::tweet::Tweet;
        #[derive(Clone, Default)] pub struct User { pub id: Option<i64> }
        #[derive(Clone)] pub struct Create { pub tweet: Option<Tweet>, pub user: Option<User> }
        #[derive(Clone)] pub struct Delete { pub tweet: Option<Tweet> }
        #[derive(Clone)] pub struct Quoted { pub quoting_tweet_id: Option<i64> }
        #[derive(Clone)] pub enum TweetEventData { TweetCreateEvent(Create), TweetDeleteEvent(Delete), QuotedTweetDeleteEvent(Quoted), Other }
        #[derive(Clone)] pub struct TweetEvent { pub data: Option<TweetEventData> }
    }
}
pub mod deserializer {
    use super::schema::tweet_events::TweetEvent;
    thread_local! { pub static EVENTS: std::cell::RefCell<Vec<TweetEvent>> = const { std::cell::RefCell::new(Vec::new()) }; }
    pub fn deserialize_tweet_event(p: &[u8]) -> anyhow::Result<TweetEvent> { let i = anyhow::index(p)?; Ok(EVENTS.with(|e| e.borrow()[i].clone())) }
    pub fn deserialize_tweet_event_v2(p: &[u8]) -> anyhow::Result<xai_thunder_proto::InNetworkEvent> { anyhow::decode(p) }
}
pub mod strato_client { pub struct StratoClient(pub Option<Vec<i64>>);
    impl StratoClient { pub async fn fetch_following_list(&self, _: i64, _: i32) -> anyhow::Result<Vec<i64>> { self.0.clone().ok_or(anyhow::Error("strato".into())) } } }
include!("@DRIVER@");
"""

DRIVER = r"""
use std::sync::Arc;
use std::sync::atomic::{AtomicI64, Ordering::SeqCst};
use anyhow::{block_on, settle, KafkaMessage, SCRIPT, SENT};
use xai_thunder_proto::{*, in_network_event::EventVariant, in_network_posts_service_server::InNetworkPostsService};
use posts::post_store::PostStore;
use thunder_service::ThunderServiceImpl;
use strato_client::StratoClient;

// Replaces the C library's clock for this program. Real time is NOW. Every monotonic reading is
// STEP milliseconds after the last.
static NOW: AtomicI64 = AtomicI64::new(0);
static MONO: AtomicI64 = AtomicI64::new(1_000_000);
static STEP: AtomicI64 = AtomicI64::new(0);
#[repr(C)] pub struct Timespec { s: i64, n: i64 }
#[unsafe(no_mangle)] pub extern "C" fn clock_gettime(id: i32, t: *mut Timespec) -> i32 {
    let (s, n) = if id == 0 { (NOW.load(SeqCst), 0) } else { let m = MONO.fetch_add(STEP.load(SeqCst), SeqCst); (m / 1000, m % 1000 * 1_000_000) };
    unsafe { *t = Timespec { s, n } }; 0
}
fn clock(t: i64) { NOW.store(t, SeqCst) }

struct Tokens(std::vec::IntoIter<i64>);
impl Tokens {
    fn next(&mut self) -> i64 { self.0.next().unwrap() }
    fn size(&mut self) -> usize { self.next() as usize }
    fn list<T>(&mut self, mut f: impl FnMut(&mut Self) -> T) -> Vec<T> { let n = self.size(); (0..n).map(|_| f(self)).collect() }
    fn flag(&mut self) -> bool { self.next() != 0 }
    fn opt(&mut self) -> Option<i64> { let v = self.next(); (v != 0).then_some(v) }
    fn cap(&mut self) -> Option<u32> { let v = self.next(); (v >= 0).then_some(v as u32) }
    fn post(&mut self) -> LightPost { LightPost { post_id: self.next(), author_id: self.next(), created_at: self.next(), is_reply: self.flag(), is_retweet: self.flag(),
        has_video: self.flag(), in_reply_to_post_id: self.opt(), in_reply_to_user_id: self.opt(), source_post_id: self.opt(), source_user_id: self.opt(), conversation_id: self.opt() } }
}
fn service(store: &Arc<PostStore>) -> ThunderServiceImpl { ThunderServiceImpl::new(store.clone(), Arc::new(StratoClient(None)), u32::MAX) }
fn ask(s: &ThunderServiceImpl, r: GetInNetworkPostsRequest) -> Vec<LightPost> { block_on(s.get_in_network_posts(tonic::Request(r))).ok().unwrap().into_inner().posts }
fn ids(s: &ThunderServiceImpl, following: &[u64], video: bool) -> Vec<i64> {
    ask(s, GetInNetworkPostsRequest { user_id: 9, following_user_ids: following.to_vec(), is_video_request: video, ..Default::default() }).iter().map(|p| p.post_id).collect() }

fn history(t: &mut Tokens) -> Vec<i64> {
    let (timeout, ret) = (t.next() as u64, t.next() as u64);
    let store = Arc::new(PostStore::new(ret, timeout));
    STEP.store(1, SeqCst);
    let mut out = vec![];
    let n = t.size();
    for _ in 0..n { match t.next() {
        1 => clock(t.next()),
        2 => store.insert_posts(t.list(|t| t.post())),
        3 => store.mark_as_deleted(vec![TweetDeleteEvent { post_id: t.next(), deleted_at: t.next() }]),
        4 => block_on(store.finalize_init()).unwrap(),
        5 => { block_on(store.trim_old_posts(t.size())); }
        _ => {
            let r = GetInNetworkPostsRequest { user_id: t.next() as u64, is_video_request: t.flag(), max_results: t.next() as u32,
                per_author_limits: { let (a, b) = (t.cap(), t.cap()); (a.is_some() || b.is_some()).then_some(PerAuthorLimits { max_posts_per_author: a, max_replies_reposts_per_author: b }) },
                following_user_ids: t.list(|t| t.next() as u64), exclude_tweet_ids: t.list(|t| t.next() as u64), ..Default::default() };
            out.extend(ask(&service(&store), r).iter().map(|p| p.post_id)); out.push(-1);
        }
    } }
    STEP.store(0, SeqCst);
    out
}

fn arguments(batch: usize) -> args::Args { @ARGS@ }
fn message(p: Vec<u8>) -> KafkaMessage { KafkaMessage { payload: Some(p) } }
fn created(p: LightPost) -> KafkaMessage { message(InNetworkEvent { event_variant: Some(EventVariant::TweetCreateEvent(p)) }.encode_to_vec()) }
fn deleted(post_id: i64, deleted_at: i64) -> KafkaMessage { message(InNetworkEvent { event_variant: Some(EventVariant::TweetDeleteEvent(TweetDeleteEvent { post_id, deleted_at })) }.encode_to_vec()) }
fn script(messages: Vec<KafkaMessage>, lag: i64) { SCRIPT.with(|s| s.borrow_mut().push_back((messages, lag))) }
fn consume(store: &Arc<PostStore>, batch: usize) -> anyhow::sync::mpsc::Sender<i64> {
    let tx = anyhow::sync::mpsc::Sender(Default::default());
    let n = block_on(kafka::tweet_events_listener_v2::start_tweet_event_processing_v2(xai_kafka::config::KafkaConsumerConfig::default(), store.clone(), &arguments(batch), tx.clone()));
    assert_eq!(n, 1); tx
}
fn reset() { anyhow::drop_tasks(); SCRIPT.with(|s| s.borrow_mut().clear()); SENT.with(|s| s.borrow_mut().clear()); }

/// Feed upstream events through the published feeder and return what it sent.
fn feed(events: Vec<schema::tweet_events::TweetEventData>) -> Vec<InNetworkEvent> {
    let batch = events.len();
    let messages = events.into_iter().map(|d| deserializer::EVENTS.with(|e| { let mut e = e.borrow_mut();
        e.push(schema::tweet_events::TweetEvent { data: Some(d) }); message((e.len() - 1).to_le_bytes().to_vec()) })).collect();
    script(messages, 0);
    block_on(kafka::tweet_events_listener::start_tweet_event_processing(xai_kafka::config::KafkaConsumerConfig::default(), xai_kafka::KafkaProducerConfig, &arguments(batch)));
    settle(12);
    anyhow::drop_tasks();
    SENT.with(|s| std::mem::take(&mut *s.borrow_mut())).iter().map(|p| anyhow::decode(p).unwrap()).collect()
}
fn upstream(t: &mut Tokens) -> schema::tweet_events::TweetEventData {
    use schema::{tweet::*, tweet_media::*, tweet_events::*};
    match t.next() {
        0 => {
            let p = t.post(); let nullcast = t.flag();
            let media = t.list(|t| { let ms = t.next(); Entity { media_info: match ms { -2 => Some(MediaInfo::Other), -1 => Some(MediaInfo::VideoInfo(VideoInfo { duration_millis: None })), n => Some(MediaInfo::VideoInfo(VideoInfo { duration_millis: Some(n as i32) })) } } });
            let core = Core { nullcast: Some(nullcast), created_at_secs: Some(p.created_at), conversation_id: p.conversation_id,
                reply: p.is_reply.then_some(Reply { in_reply_to_status_id: p.in_reply_to_post_id, in_reply_to_user_id: p.in_reply_to_user_id }),
                share: p.is_retweet.then_some(Share { source_status_id: p.source_post_id, source_user_id: p.source_user_id }) };
            TweetEventData::TweetCreateEvent(Create { tweet: Some(Tweet { id: Some(p.post_id), core_data: Some(core), media: Some(media) }), user: Some(User { id: Some(p.author_id) }) })
        }
        1 => TweetEventData::TweetDeleteEvent(Delete { tweet: Some(Tweet { id: Some(t.next()), core_data: Some(Core { created_at_secs: Some(t.next()), ..Default::default() }), media: None }) }),
        2 => TweetEventData::QuotedTweetDeleteEvent(Quoted { quoting_tweet_id: Some(t.next()) }),
        _ => TweetEventData::Other,
    }
}
fn show(e: &InNetworkEvent) -> Vec<i64> { match e.event_variant.as_ref().unwrap() {
    EventVariant::TweetCreateEvent(p) => vec![0, p.post_id, p.author_id, p.created_at, p.is_reply as i64, p.is_retweet as i64, p.has_video as i64, p.in_reply_to_post_id.unwrap_or(0),
        p.in_reply_to_user_id.unwrap_or(0), p.source_post_id.unwrap_or(0), p.source_user_id.unwrap_or(0), p.conversation_id.unwrap_or(0)],
    EventVariant::TweetDeleteEvent(d) => vec![1, d.post_id, d.deleted_at] } }

/// Video i by author 100 + i arrives in the scripted polls, as a post or as one of three spellings of
/// a reply. After each poll, list the videos served, then the posts and replies served.
fn polls(t: &mut Tokens) -> Vec<i64> {
    let batch = t.size();
    reset(); clock(1000);
    let store = Arc::new(PostStore::new(100_000, 0));
    let _tx = consume(&store, batch);
    settle(4);
    let (mut next, mut out) = (0, vec![]);
    let n = t.size();
    for _ in 0..n {
        let kinds = t.list(|t| t.next());
        let count = kinds.len() as i64;
        let batch = (next..).zip(kinds).map(|(i, k)| created(LightPost { post_id: i + 1, author_id: 100 + i, created_at: i, has_video: true,
            is_reply: k == 1, in_reply_to_user_id: (k == 2).then_some(5), in_reply_to_post_id: (k == 3).then_some(999), ..Default::default() })).collect();
        script(batch, t.next());
        next += count;
        settle(8);
        let s = service(&store);
        for video in [true, false] { out.extend((100..100 + next as u64).flat_map(|u| ids(&s, &[u], video))); out.push(-1); }
    }
    reset();
    out
}

@WITNESSES@

pub fn run() {
    std::panic::set_hook(Box::new(|i| { if !i.to_string().contains("Tweet events processing thread") { eprintln!("{i}") } }));
    let path = std::env::args().nth(1).unwrap();
    if path == "witnesses" { return witnesses(); }
    for line in std::fs::read_to_string(path).unwrap().lines() {
        let (kind, rest) = line.split_once(' ').unwrap();
        let mut t = Tokens(rest.split(' ').map(|x| x.parse().unwrap()).collect::<Vec<i64>>().into_iter());
        let out = match kind {
            "history" => history(&mut t),
            "feed" => { reset(); clock(t.next()); feed(t.list(upstream)).iter().flat_map(show).collect() }
            _ => polls(&mut t),
        };
        println!("{}", out.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "));
    }
}
"""

# Fixed scenarios through the published service with the published constants.
WITNESSES = r"""
const H: i64 = 3600;
const RET: u64 = 172_800;
fn post(post_id: i64, author_id: i64, created_at: i64) -> LightPost { LightPost { post_id, author_id, created_at, ..Default::default() } }
fn video(p: LightPost) -> LightPost { LightPost { has_video: true, ..p } }
fn repost(p: LightPost, of: i64) -> LightPost { LightPost { is_retweet: true, source_post_id: Some(of), source_user_id: Some(of), ..p } }
fn started() -> Arc<PostStore> { reset(); clock(100 * H); let s = Arc::new(PostStore::new(RET, 0)); block_on(s.finalize_init()).unwrap(); s }
/// Insert at creation time, trimming one fifth of authors every two minutes, as published.
struct Live { store: Arc<PostStore>, next: i64, iter: usize }
impl Live {
    fn new() -> Self { let store = started(); Live { store, next: 100 * H + 120, iter: 1 } }
    fn to(&mut self, t: i64) { while self.next <= t { clock(self.next); block_on(self.store.trim_old_posts(self.iter)); self.iter += 1; self.next += 120; } clock(t) }
    fn add(&mut self, p: LightPost) { self.to(p.created_at); self.store.insert_posts(vec![p]) }
}
fn check(name: &str, ok: bool) { if !ok { println!("BAD {name}"); std::process::exit(1) } println!("ok {name}") }

fn witnesses() {
    let t0 = 100 * H + 10;
    use config::*;
    assert_eq!((MAX_POSTING_LIST_SIZE, MAX_TINY_POSTS_PER_USER_SCAN, MAX_INPUT_LIST_SIZE, MAX_POSTS_TO_RETURN), (5000, 500, 10000, 1200));
    // 1. Video overflow: one original video, then 5,000 reposts of other people's videos, 34 s apart.
    let mut l = Live::new();
    l.add(video(post(1, 7, t0)));
    for i in 0..5000 {
        let t = t0 + 34 * (i + 1);
        l.add(video(post(100_000 + i, 20_000 + i, t - 1)));
        if i == 4999 {
            let s = service(&l.store);
            check("4,999 later reposts leave the original in the feed reply", ids(&s, &[7], false).contains(&1));
        }
        l.add(repost(post(200_000 + i, 7, t), 100_000 + i));
    }
    let s = service(&l.store);
    let got = ids(&s, &[7], false);
    check("the 5,000th video repost removes the original from the feed reply", got.len() == 30 && !got.contains(&1));
    check("all 5,001 posts were inside the 48 hour window", 34 * 5000 < RET as i64);
    l.store.insert_posts(vec![video(post(1, 7, t0))]);
    check("sending the original again does not bring it back", !ids(&s, &[7], false).contains(&1));

    // 2. Repeat: a repost, 5,000 original videos, source deleted, repost sent again.
    let mut l = Live::new();
    l.add(video(post(1, 8, t0)));
    let again = repost(post(2, 7, t0 + 1), 1);
    l.add(again.clone());
    for i in 0..5000 { l.add(video(post(10 + i, 7, t0 + 34 * (i + 1)))); }
    let s = service(&l.store);
    check("5,000 later videos hide the repost", !ids(&s, &[7], false).contains(&2));
    l.store.insert_posts(vec![again.clone()]);
    check("sent again while its source is stored, the repost stays hidden", !ids(&s, &[7], false).contains(&2));
    l.store.mark_as_deleted(vec![TweetDeleteEvent { post_id: 1, deleted_at: t0 + 34 * 5000 }]);
    l.store.insert_posts(vec![again.clone()]);
    let got = ids(&s, &[7], false);
    check("sent again after its source is deleted, one reply lists it three times", got.iter().filter(|&&i| i == 2).count() == 3 && got.len() == 53);

    // 3. Scan budget: replies to a post Thunder does not hold.
    for (n, seen) in [(499, true), (500, false)] {
        let mut l = Live::new();
        l.add(repost(post(1, 7, t0), 5));
        for i in 0..n { l.add(LightPost { is_reply: true, in_reply_to_post_id: Some(3), ..post(10 + i, 7, t0 + 60 * (i + 1)) }); }
        check(&format!("{n} unanswerable replies after a repost: {}", if seen { "still served" } else { "reply is empty" }), ids(&service(&l.store), &[7], false) == if seen { vec![1] } else { vec![] });
    }
    let mut l = Live::new();
    for i in 0..501 { l.add(post(10 + i, 7, t0 + i)); }
    l.store.mark_as_deleted((1..501).map(|i| TweetDeleteEvent { post_id: 10 + i, deleted_at: t0 + 600 }).collect());
    check("500 deleted originals hide the one that remains", ids(&service(&l.store), &[7], false).is_empty());

    // 4. Startup: the published finalize_init, with a consumer insert landing after its sort.
    reset(); clock(100 * H);
    let store = Arc::new(PostStore::new(RET, 0));
    store.insert_posts((0..10).map(|i| post(10 + i, 7, 99 * H + i)).collect());
    let late = store.clone();
    tokio::spawn(async move { late.insert_posts(vec![post(1, 7, 90 * H)]) });
    block_on(store.finalize_init()).unwrap();
    let s = service(&store);
    check("startup race: the late post sits at the new end of the timeline", ids(&s, &[7], false).len() == 11);
    clock(90 * H + RET as i64 + 1);
    for k in 1..6 { block_on(store.trim_old_posts(k)); }
    check("startup race: once it expires the author's ten newer posts vanish, trims included", ids(&s, &[7], false).is_empty());
    store.insert_posts(vec![post(2, 7, 130 * H)]);
    check("startup race: only posts written later come back", ids(&s, &[7], false) == vec![2]);
    reset(); clock(100 * H);
    let store = Arc::new(PostStore::new(RET, 0));
    store.insert_posts((0..10).map(|i| post(10 + i, 7, 99 * H + i)).collect());
    block_on(store.finalize_init()).unwrap();
    store.insert_posts(vec![post(1, 7, 90 * H)]);
    clock(90 * H + RET as i64 + 1);
    check("startup control: the same late post after startup hides nothing", ids(&service(&store), &[7], false).len() == 10);

    // 5. Intake: the published consumer, batch 1,000.
    reset(); clock(100 * H);
    let store = Arc::new(PostStore::new(RET, 0));
    let tx = consume(&store, 1000);
    script(vec![created(post(1, 7, 99 * H))], 0);
    settle(12);
    check("catch-up applies a short batch and signals once", tx.0.borrow().len() == 1);
    block_on(store.finalize_init()).unwrap();
    let s = service(&store);
    script(vec![deleted(1, 100 * H)], 0);
    for i in 0..998 { script(vec![created(post(100 + i, 5000 + i, 100 * H))], 0); }
    settle(3000);
    clock(110 * H);
    check("a deletion followed by 998 events is still waiting ten hours later", ids(&s, &[7], false) == vec![1]);
    script(vec![created(post(2, 6000, 100 * H))], 0);
    settle(12);
    check("the 1,000th event applies it", ids(&s, &[7], false).is_empty());

    // 6. Feeder: quoted deletions, and a batch replayed after a failed send.
    reset(); clock(100 * H);
    use schema::{tweet::*, tweet_events::*};
    let tweet = |id| Tweet { id: Some(id), core_data: Some(Core { created_at_secs: Some(99 * H), ..Default::default() }), media: None };
    let create = |id| TweetEventData::TweetCreateEvent(Create { tweet: Some(tweet(id)), user: Some(User { id: Some(7) }) });
    let sent = feed(vec![create(1), create(2), TweetEventData::QuotedTweetDeleteEvent(Quoted { quoting_tweet_id: Some(1) })]);
    let store = Arc::new(PostStore::new(RET, 0));
    let _tx = consume(&store, 3);
    script(sent.iter().map(|e| message(e.encode_to_vec())).collect(), 0);
    settle(12);
    check("deleting a quoted post removes the post that quotes it", ids(&service(&store), &[7], false) == vec![2]);
    reset();
    let panics = anyhow::PANICS.with(|p| p.get());
    let commits = anyhow::COMMITS.with(|c| c.get());
    anyhow::FAIL_SEND.with(|f| f.set(1));
    let first = feed(vec![create(1), create(2), create(3)]);
    check("a failed send stops the feeder thread before it commits, after other posts went out",
        first.len() == 2 && anyhow::PANICS.with(|p| p.get()) == panics + 1 && anyhow::COMMITS.with(|c| c.get()) == commits);
    let second = feed(vec![create(1), create(2), create(3)]);
    check("the uncommitted batch is sent again in full, so posts are redelivered", second.len() == 3 && first.iter().all(|e| second.iter().any(|f| show(e) == show(f))));

    // 7. Request limits.
    let store = started();
    store.insert_posts((1..=3).map(|i| post(i, 10_000 + i, 99 * H + i)).collect());
    let s = service(&store);
    let full = |following: Vec<u64>, exclude: Vec<u64>| ask(&s, GetInNetworkPostsRequest { user_id: 9, following_user_ids: following, exclude_tweet_ids: exclude, ..Default::default() }).len();
    let pad = |n: u64| (0..n).map(|i| 1_000_000 + i);
    check("an exclusion in place 10,000 works and one in place 10,001 is ignored",
        full(vec![10_001], pad(9_999).chain([1]).collect()) == 0 && full(vec![10_001], pad(10_000).chain([1]).collect()) == 1);
    check("the 10,000th distinct author is read and the 10,001st is not", full(pad(9_999).chain([1_000_000, 10_001]).collect(), vec![]) == 1 && full(pad(10_000).chain([10_001]).collect(), vec![]) == 0);
    check("a blocked account still uses one of the 10,000 places", full(pad(9_999).chain([1720665183188922368, 10_001]).collect(), vec![]) == 0);
    let one = ThunderServiceImpl::new(store.clone(), Arc::new(StratoClient(Some(vec![10_001, 10_002]))), 1);
    let debug = || GetInNetworkPostsRequest { user_id: 9, debug: true, ..Default::default() };
    check("a debug request with no authors uses the remote follow list", ask(&one, debug()).len() == 2);
    check("past the rate limit the service returns an error", block_on(one.get_in_network_posts(tonic::Request(debug()))).err() == Some(tonic::Status::Exhausted));
    check("a failed remote follow list is an error, not an empty reply", block_on(service(&store).get_in_network_posts(tonic::Request(debug()))).err() == Some(tonic::Status::Internal));

    // 8. The published trim schedule. A reply to a stored post disappears when the parent is trimmed.
    let store = started();
    store.insert_posts((1..=5).flat_map(|u| [post(u, u, 60 * H), LightPost { is_reply: true, in_reply_to_post_id: Some(u), ..post(10 + u, 10 * u, 99 * H) }]).collect());
    let s = service(&store);
    clock(60 * H + RET as i64 + 1);
    store.clone().start_auto_trim(2);
    settle(4);
    let left = || ids(&s, &[10, 20, 30, 40, 50], false).len();
    let mut seen = vec![left()];
    for _ in 0..5 { anyhow::time::advance(120); settle(4); seen.push(left()); }
    check("five ticks of the published trimmer cover every author, one fifth at a time", seen == vec![5, 4, 3, 2, 1, 0]);
}
"""

LEAN_DRIVER = r"""
import Thunder
open ForYou.InNetwork ForYou.Retrieval ForYou.Retrieval.Thunder
abbrev P := StateM (List Int)
def tok : P Int := modifyGet fun | [] => (0, []) | x :: xs => (x, xs)
def nat : P Nat := return (← tok).toNat
def flag : P Bool := return (← tok) != 0
def opt : P (Option Nat) := do let x ← nat; return if x = 0 then none else some x
def cap : P (Option Nat) := do let x ← tok; return if x < 0 then none else some x.toNat
def many {α : Type} (p : P α) : P (List α) := do (List.replicate (← nat) ()).mapM fun _ => p
def ints (xs : List Nat) : List Int := xs.map Int.ofNat
def limits : Limits := @LIMITS@

def post : P Post := do
  let id ← nat; let author ← nat; let created ← tok; let isReply ← flag; let isRetweet ← flag; let hasVideo ← flag
  let replyTo ← opt; let replyUser ← opt; let source ← opt; let sourceUser ← opt; let conversation ← opt
  return { id, author, created, isReply, isRetweet, hasVideo, replyTo, replyUser, source, sourceUser, conversation }

def keys : List Nat := List.range 12
/-- One `SortOf`, with stored timelines so that later reads stay cheap. -/
def sorted (s : Store) : Store :=
  let sort (m : Nat → List Tiny) : Nat → List Tiny :=
    let all := keys.map fun u => (m u).mergeSort fun a b => decide (a.created ≤ b.created)
    fun u => all.getD u []
  { s with originals := sort s.originals, secondary := sort s.secondary, videos := sort s.videos, ready := true }

def history : P (List Int) := do
  let timeout ← nat; let ret ← tok
  let mut s : Store := { ready := false }
  let mut now : Int := 0
  let mut out : List Int := []
  for _ in List.range (← nat) do
    match ← nat with
    | 1 => now := ← tok
    | 2 =>
      for p in (← many post).mergeSort (fun a b => decide (a.created ≤ b.created)) do
        if admissible now ret p then s := insertOne limits.cap s p
    | 3 => let i ← nat; let t ← tok; s := markDeleted s i t
    | 4 =>
      s := sorted s
      for k in List.range 5 do s := trimStore limits.cap now ret k keys s
      s := bury s
    | 5 => s := trimStore limits.cap now ret (← nat) keys s
    | _ =>
      let viewer ← nat; let video ← flag; let maxResults ← nat; let maxPosts ← cap; let maxReplies ← cap
      let following ← many nat; let excluded ← many nat
      let q : Request := { viewer, following, excluded, maxResults, video, maxPosts, maxReplies }
      let n := (q.users limits).length
      let (r₁, r₂) := if timeout = 0 then (n, n) else (timeout - 1, timeout - 1 - n)
      out := out ++ ints ((topK Post.created (q.size limits) (pool limits s now ret q r₁ r₂)).map (·.id)) ++ [-1]
  return out

def upstream : P Upstream := do
  match ← nat with
  | 0 =>
    let p ← post; let nullcast ← flag
    let media ← many (do let ms ← tok; return if ms = -2 then .other else .video (if ms = -1 then none else some ms))
    return .create p nullcast media
  | 1 => return .delete (← nat) (← tok)
  | 2 => return .quotedDelete (← nat)
  | _ => return .other

def showEvent : Event → List Int
  | .insert p => ([0, (p.id : Int), (p.author : Int), p.created] : List Int) ++ [p.isReply, p.isRetweet, p.hasVideo].map (if · then 1 else 0) ++
    [p.replyTo, p.replyUser, p.source, p.sourceUser, p.conversation].map fun o => (o.getD 0 : Int)
  | .delete i t => [1, i, t]

def feed : P (List Int) := do
  let now ← tok
  let sent := (← many upstream).filterMap (feeder now @RET@)
  let creates := sent.filter fun | .insert _ => true | _ => false
  let deletes := sent.filter fun | .delete .. => true | _ => false
  return (creates ++ deletes).flatMap showEvent

/-- Video `i` as a post (0) or as one of three spellings of a reply. -/
def arrival (k i : Nat) : Post :=
  { id := i, author := 99 + i, created := i - 1, hasVideo := true, isReply := k == 1,
    replyUser := if k = 2 then some 5 else none, replyTo := if k = 3 then some 999 else none }

def polls : P (List Int) := do
  let batch ← nat
  let mut st : List Post × List Post := ([], [])
  let mut next := 1
  let mut waiting := true
  let mut out : List Int := []
  for _ in List.range (← nat) do
    let kinds ← many nat; let lag ← nat
    let caught := waiting && decide (lag < batch)
    if caught then waiting := false
    let arrived := (kinds.zipIdx next).map fun (k, i) => arrival k i
    st := poll batch st (caught, arrived)
    next := next + kinds.length
    let held := st.2.map normalize
    out := out ++ ints ((held.filter (!·.isReply)).map (·.id)) ++ [-1] ++
      ints ((held.filter (·.replyTo = none)).map (·.id)) ++ [-1]
  return out

def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines (args.getD 0 "")) do
    match line.splitOn " " with
    | kind :: rest =>
      let act := if kind = "history" then history else if kind = "feed" then feed else polls
      IO.println (" ".intercalate ((act.run' (rest.map String.toInt!)).map toString))
    | [] => pure ()
"""


def require(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(args, **kw):
    done = subprocess.run([str(a) for a in args], text=True, capture_output=True, **kw)
    require(done.returncode == 0, f"{args[0]}\n{done.stdout[-6000:]}{done.stderr[-6000:]}")
    return done.stdout


# --- Lean -------------------------------------------------------------------------------------

def check_lean(tmp):
    text = (ROOT / "Thunder.lean").read_text()
    code = re.sub(r"/-.*?-/|--[^\n]*", " ", text, flags=re.S)
    for word in ("sorry", "admit", "native_decide", "axiom", "unsafe", "partial", "implemented_by"):
        require(not re.search(rf"\b{word}\b", code), f"forbidden word {word}")
    names, scope = [], []
    for line in code.splitlines():
        if m := re.match(r"namespace (\S+)", line):
            scope.append(m[1])
        elif m := re.match(r"end (\S+)", line):
            if scope and scope[-1] == m[1]:
                scope.pop()
        elif m := re.match(r"theorem (\S+)", line):
            names.append(".".join([*scope, m[1]]))
    require(names and len(set(names)) == len(names), "theorem names")
    env = {**os.environ, "LEAN_PATH": str(tmp)}
    for module in ("Retrieval", "Thunder"):
        run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", tmp / f"{module}.olean", ROOT / f"{module}.lean"], env=env)
    audit = tmp / "Audit.lean"
    audit.write_text("import Thunder\n" + "\n".join(f"#print axioms {n}" for n in names) + "\n")
    out = run(["lean", audit], env=env)
    found = re.findall(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
    require([n for n, _ in found] == names, "axiom report does not list every theorem")
    used = {a.strip() for _, axioms in found for a in axioms.split(",") if a.strip()}
    require(used <= ALLOWED_AXIOMS, f"axioms {used}")
    return f"Lean: {len(names)} theorems, axioms {sorted(used)}"


# --- Rust -------------------------------------------------------------------------------------

CRATES = ("anyhow", "clap", "dashmap", "governor", "lazy_static", "log", "prost", "tokio", "tonic", "xai_kafka", "xai_thunder_proto")


def build(upstream, tmp):
    """Compile upstream once with its own config.rs and once with small limits."""
    (tmp / "macros.rs").write_text(MACROS)
    (tmp / "stubs.rs").write_text(STUBS)
    run(["rustc", "--edition=2024", "--crate-type=proc-macro", "macros.rs"], cwd=tmp)
    (macros,) = [p for p in tmp.iterdir() if p.stem == "libmacros"]
    run(["rustc", "--edition=2024", "-O", "--crate-type=rlib", "--extern", f"macros={macros}", "stubs.rs"], cwd=tmp)
    config = (upstream / "thunder/config.rs").read_text()
    for name, value in SMALL.items():
        config, n = re.subn(rf"(pub const {name}: usize = )\d+;", rf"\g<1>{value};", config)
        require(n == 1, f"config.rs constant {name}")
    (tmp / "limits.rs").write_text(config)
    metrics = re.findall(r"pub static ref (\w+):", (upstream / "thunder/metrics.rs").read_text())
    values = {"String": "String::new()", "Option<String>": "None", "bool": "false", "usize": "1", "u16": "1", "u32": "1", "u64": "1", "i32": "1"}
    fields = re.findall(r"^    pub (\w+): ([\w<>]+),", (upstream / "thunder/args.rs").read_text(), re.M)
    special = {"kafka_batch_size": "batch", "post_retention_seconds": str(RET), "lag_monitor_interval_secs": "1000000"}
    args = "args::Args { " + ", ".join(f"{n}: {special.get(n, values[t])}" for n, t in fields) + " }"
    (tmp / "driver.rs").write_text(DRIVER.replace("@ARGS@", args).replace("@WITNESSES@", WITNESSES))

    def compile_with(name, path):
        body = CRATE.replace("@UP@", str(upstream / "thunder")).replace("@CONFIG@", str(path))
        body = body.replace("@METRICS@", "\n".join(f"    pub static {m}: Metric = Metric;" for m in metrics))
        (tmp / f"{name}.rs").write_text(body.replace("@DRIVER@", str(tmp / "driver.rs")) + "\nfn main() { run() }\n")
        run(["rustc", "--edition=2024", "-O", "-L", tmp, *[x for c in CRATES for x in ("--extern", f"{c}={tmp / 'libstubs.rlib'}")],
             tmp / f"{name}.rs", "-o", tmp / name])
        return tmp / name
    with ThreadPoolExecutor(2) as jobs:
        real = jobs.submit(compile_with, "real", upstream / "thunder/config.rs")
        small = jobs.submit(compile_with, "small", tmp / "limits.rs")
        return real.result(), small.result()


# --- Random cases -----------------------------------------------------------------------------

def flat(*xs):
    out = []
    for x in xs:
        out += flat(*x) if isinstance(x, (list, tuple)) else [int(x)]
    return out


def counted(xs):
    return [len(xs), *xs]


def make_history(rng):
    """A whole life of one store: catch-up, startup, then inserts, deletes, trims and requests."""
    r = rng.randint
    ret = 20_000
    now = 50_000
    # A post ID fixes the payload. Creation times are distinct, so no sort has ties.
    times = rng.sample(range(now - 21_000, now + 24_000), 24)
    crowd = rng.choice([[1], [1, 1, 1, 6], [1, 2, 3, 4, 5, 6]])
    # A flood is one author posting videos and reposting them, which reaches the video limit often.
    flood = r(0, 3) == 0
    posts = {}
    for i in range(1, 25):
        kind = rng.choice(["post", "post", "post", "repost"] if flood else ["post", "post", "reply", "repost"])
        reply, repost = kind == "reply", kind == "repost"
        posts[i] = [i, 1 if flood else rng.choice(crowd), times[i - 1], reply, repost, not repost if flood else r(0, 2) > 0,
                    r(1, 25) if reply else 0, r(0, 6) if reply else 0, r(1, 25) if repost else 0,
                    r(0, 9) if repost or r(0, 3) == 0 else 0, r(0, 25)]

    def due():
        return [i for i in posts if times[i - 1] <= now + rng.choice([0, 0, 5, 9])]

    def request():
        following = [rng.choice([1, 1, 2, 3, 4, 5, 6, 6, 0, BLOCKED]) for _ in range(r(0, 7))]
        return [6, r(1, 9), r(0, 2) == 0, rng.choice([0, 0, 0, 1, 4, 30]), r(-1, 3), r(-1, 3), counted(following),
                counted([r(1, 25) for _ in range(rng.choice([0, 0, 2, 6]))])]

    ops, startup = [[1, now]], r(0, 6)
    for step in range(r(8, 30)):
        if step == startup:
            ops.append([4])
        roll = r(0, 9)
        if roll < 5 and due():
            ops.append([2, counted([posts[rng.choice(due())] for _ in range(r(1, 6))])])
        elif roll == 5:
            i = r(1, 24)
            ops.append([3, i, max(now, times[i - 1])])
        elif roll < 8:
            # Sometimes stop at the last second in which some post is unexpired, or one past it.
            edge = [t + ret + d for t in times for d in (0, 1) if now < t + ret + d <= now + 4000]
            now = rng.choice(edge) if edge and r(0, 3) == 0 else now + rng.choice([10, 1500, 1500, 4000])
            ops.append([1, now])
        elif roll == 8 and step > startup:
            ops.append([5, r(1, 9)])
        else:
            ops.append(request())
    ops += [request(), request()]
    timeout = rng.choice([0, 0, 0, r(1, 8)])
    return " ".join(map(str, ["history", timeout, ret, *flat(counted(ops))]))


def make_feed(rng):
    r = rng.randint
    now = 1_000_000
    events = []
    for i in range(r(1, 8)):
        kind = r(0, 5)
        if kind < 3:
            reply, repost = r(0, 2) == 0, r(0, 2) == 0
            events.append([0, i + 1, r(1, 9), now - r(0, RET), reply, repost, 0, r(0, 5) * reply, r(0, 5) * reply, r(0, 5) * repost,
                           r(0, 5) * repost, r(0, 5), r(0, 4) == 0, counted([rng.choice([-2, -1, 4999, 5000, 60000]) for _ in range(rng.choice([0, 1, 1, 1, 2]))])])
        elif kind == 3:
            events.append([1, r(1, 9), now - RET + r(-2, 2)])
        else:
            events.append([2, r(1, 9)] if kind == 4 else [3])
    return " ".join(map(str, ["feed", now, *flat(counted(events))]))


def make_polls(rng):
    r = rng.randint
    batch = r(1, 5)
    polls = [[counted([r(0, 3) for _ in range(r(0, 4))]), rng.choice([0, batch - 1, batch, 9, 9])] for _ in range(r(1, 8))]
    return " ".join(map(str, ["polls", batch, *flat(counted(polls))]))


def compare(binary, tmp, inputs, workers=4):
    """Run the same lines through Rust and Lean, in parallel shares."""
    env = {**os.environ, "LEAN_PATH": str(tmp)}
    (tmp / "Driver.lean").write_text(LEAN_DRIVER.replace("@LIMITS@", LIMITS).replace("@RET@", str(RET)))

    def share(k):
        path = tmp / f"cases{k}.txt"
        mine = inputs[k::workers]
        path.write_text("\n".join(mine) + "\n")
        source = run([binary, path]).splitlines()
        model = run(["lean", "--run", tmp / "Driver.lean", path], env=env).splitlines()
        require(len(source) == len(model) == len(mine), f"{len(source)} {len(model)} {len(mine)} outputs")
        return list(zip(mine, source, model))
    with ThreadPoolExecutor(workers) as jobs:
        rows = [row for part in jobs.map(share, range(workers)) for row in part]
    tally = {}
    for line, source, model in rows:
        require(source == model, f"{line}\n  source {source}\n  model  {model}")
        kind = line.split(" ", 1)[0]
        n, some, replies, repeats = tally.get(kind, (0, 0, 0, 0))
        answers = [a.split() for a in source.split("-1")] if kind == "history" else []
        tally[kind] = (n + 1, some + any(x != "-1" for x in source.split()), replies + sum(map(bool, answers)),
                       repeats + any(len(a) != len(set(a)) for a in answers))
    return tally


def main():
    require(len(sys.argv) == 2, __doc__)
    upstream = Path(sys.argv[1]).resolve()
    for name, digest in DIGESTS.items():
        require(sha256((upstream / name).read_bytes()).hexdigest() == digest, f"{name} is not the pinned file")
    for name, texts in READ_ONLY.items():
        body, at = " ".join((upstream / name).read_text().split()), 0
        for text in texts:
            at = body.find(text, at)
            require(at >= 0, f"{name} lacks {text!r} in order")
    print(f"Source: {len(DIGESTS)} pinned files match, {sum(map(len, READ_ONLY.values()))} read-only passages in order")
    rng = random.Random(SEED)
    inputs = [make_history(rng) for _ in range(CASES)] + [make_feed(rng) for _ in range(FEEDS)] + [make_polls(rng) for _ in range(POLLS)]
    with TemporaryDirectory(prefix="x-thunder-") as name:
        tmp = Path(name).resolve()
        with ThreadPoolExecutor(2) as jobs:
            lean, rust = jobs.submit(check_lean, tmp), jobs.submit(build, upstream, tmp)
            print(lean.result())
            real, small = rust.result()
        print("Published constants, unedited Rust:")
        for line in run([real, "witnesses"]).splitlines():
            require(line.startswith("ok "), line)
            print("  " + line[3:])
        print("Source and Lean agree, small limits:")
        for kind, (n, some, replies, repeats) in compare(small, tmp, inputs).items():
            extra = f", {replies} nonempty replies, {repeats} cases with a repeated post" if kind == "history" else ""
            print(f"  {kind:8} {n:5} cases, {some} with output{extra}")


if __name__ == "__main__":
    main()
