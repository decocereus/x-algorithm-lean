"""Check Entry.lean, then compare it with the pinned Home Mixer entry code.

usage: python3 -B checks/Entry.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. The pinned Rust
is compiled against small stand-ins for crates that the release leaves out:
tonic, tokio, the protobuf and Thrift types, feature switches, Gizmoduck,
Manhattan and Jetfuel. Time is a counter, so late and missing replies are exact.
Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import random
import re
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
COUNTS = {"serve": 6000, "narrow": 6000, "group": 3000, "util": 3000, "carousel": 3000}
WORKERS = min(4, os.cpu_count() or 1)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DIGESTS = {
    "home-mixer/params/mod.rs":
        "67931dbdf90c1636e371c8f1da13e2e454954c88e89135aa287663a9d16a2096",
    "home-mixer/params/param.rs":
        "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/params/config.rs":
        "0845ead222edf2608fc3bfe484217ca4641c6a3eddc6e579a32421f5be3259c1",
    "home-mixer/models/query.rs":
        "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
    "home-mixer/models/engagement_signals.rs":
        "58d988cce45f6b1164887811753e42ad4bfd30df787f1685e8c92afd3c837248",
    "home-mixer/models/in_network_reply.rs":
        "816345baa82041cc965291148d412a30caab6cb42114ca151661b959a7e099d1",
    "home-mixer/models/fs_recipient.rs":
        "688a3c49aa2cd1e8d8ebfd839a077e9ba69c5b981fd73b55d6dd413ab882dc86",
    "home-mixer/for_you_server.rs":
        "f786f64f84b65de154572b9acb0e30d6916495569082dcddd7f6f6af161285d7",
    "home-mixer/following_feed_server.rs":
        "ea7363a39cbc73253f1b6f9a476c5f7df1f46cc074e3caee844f6b2135934863",
    "home-mixer/ranked_following_feed_server.rs":
        "512cfce7a55f892df596e20e3264eca42b7ef9178a32dc1f4919012b1940dfda",
    "home-mixer/phoenix_scores_server.rs":
        "d0f4db497bd8faed5e5b9e9086814afc94157388ee6f13eacb70848efee805bf",
    "home-mixer/sources/scored_posts_source.rs":
        "e3d611f13d520a370210bbe1364e2f44efbbf03a0b481c31c6b74def9c158332",
    "home-mixer/util/candidates_util.rs":
        "524ce8c8904d41b6abeff7ecd9d6aa7c64cc1d50dc8307dbb645e3491bdf4a2d",
    "home-mixer/util/conversation_grouping.rs":
        "0c917f05be3b15429bc1318065e9323751c676927101cf75721f2112f78d7dbf",
    "home-mixer/util/feed_log.rs":
        "388f60595e7129b101f037da2adc2b0ed559db4f3494380f3aca8a6712fd21d8",
    "home-mixer/util/heads_card.rs":
        "ae5f9562e919d42929c259a5f4612b96e118e19b02d4c2f5b238aa9e90ccea38",
    "home-mixer/util/string_case.rs":
        "c84c6854c06d76dadab9f934c9306635d134304c246b503c99427946f1ebcf24",
    "home-mixer/util/under_the_hood.rs":
        "1102ced70b921ac2306648e5dde68d6c2e8020d3f59f9da44e3f2a015f5fbac8",
    "home-mixer/util/video_carousel.rs":
        "7fd8d07ddee32548c2a5e91c0ebe8d5287d0542daa26101498eb58f7212633da",
    "home-mixer/util/urt/mod.rs":
        "900dcf4da74680e47388dd36338dfd16ac7cfca3fab677b4b74091a591dc72a3",
    "home-mixer/util/urt/client_event.rs":
        "d11b2283408a472d324d330a2c0320a01b158428c29c659c5d8a2939d6ba476b",
    "home-mixer/util/urt/convo_marshaller.rs":
        "45424adea6e4aeb7a7e7d92043b13368c1fe014665ba6d0471f10d5466c21d05",
    "home-mixer/util/urt/cursors.rs":
        "a88db8c968f4bf37f527f6d0ea3a01cfe908c7198619b67fc84cab1c456a6caf",
    "home-mixer/util/urt/feed_survey_marshaller.rs":
        "c30c1e4894df5f3bdda4692b8a567e0ad2cf0ce47764a18439b335dff72a0ae8",
    "home-mixer/util/urt/frame_marshaller.rs":
        "a82f05ac6735249424ce0ba045bad93c53438333092f76f09db6de02f4bf972e",
    "home-mixer/util/urt/navigation.rs":
        "e706edc841aad51ac9328fadfa89a07d4c13c418b28f6037fa6b6651a139e16f",
    "home-mixer/util/urt/new_tweets_pill.rs":
        "6989c34478d284db50c5244f3a5cd20896c285f5b964086793c86d7edddfd712",
    "home-mixer/util/urt/post_marshaller.rs":
        "a7dd3d8f008c7b71201ec1fae0523c746ef70cff628b2113517a1c09517bb6f7",
    "home-mixer/util/urt/push_to_home_marshaller.rs":
        "2f17a868910341a75ff13e1c0afc3483f98cc9e2d2ad3e37aeddb429fe095023",
    "home-mixer/util/urt/video_carousel_marshaller.rs":
        "8d88d29a33eaf0a06258153f8bdabad1ab9328d5a1d96e71178463d705b92cc5",
    "home-mixer/util/urt/wtf_marshaller.rs":
        "7017c597b52bf95434af987633107b6557736949c1aa770e864f345b9641594a",
    "home-mixer/util/urt/reverse_chron_following/mod.rs":
        "57cca4468357a544e6f23ebccf33c34fc3d95731d4eea95ee6cef90d431eb03b",
    "home-mixer/util/urt/reverse_chron_following/cursors.rs":
        "903dbb1fe5d5f6e9ec2bae42ac43604d6dbb604b4a1124640e171873c5fdb2b7",
    "home-mixer/server.rs":
        "74daf4798b32e3e1da668478eb8380ce8e11d619b1597ab951d04d3d737f61eb",
    "home-mixer/scored_posts_server.rs":
        "4a1effa9f8733d9874dcf9123d3a577335663027a76e0af53247d476f6be7f56",
    "home-mixer/models/candidate.rs":
        "1bdc70147687dc5a11b91f9cd6a04fda4d75cfbb7e1842f36a396ade43845ed3",
    "home-mixer/models/user_features.rs":
        "cfb3daff99eac518d6c3104615e65c0b64578ec70b6016e5086877edcca82cc1",
    "home-mixer/models/brand_safety.rs":
        "1be20b99e7a3a7be41f2da60b926bb809615fad1010bdfd5a40cf8b570ba478a",
    "home-mixer/clients/resurrection_date_client.rs":
        "3d55a571cf6c8ef24443d11c2dce9f02b1440cc9cd3c34a88b37546d10e4370a",
    "home-mixer/sources/sid_source.rs":
        "f7f8054e9fdc77c5b96c19692e32a938e9fc52880dd4ed19818b98f0c48c6a0d",
    "home-mixer/sources/jetfuel_direct_frame_source.rs":
        "28b9d3feb280847d789cad47812d052c554b51640d35410a29a2ead55dba9f11",
    "candidate-pipeline/candidate_pipeline.rs":
        "f85a47c175c4d12b5e8a88e9222ba6de3198a7535d4f74d4ffcd43951c05c15f",
    "candidate-pipeline/pipeline_summary.rs":
        "0fee190721f3f8dc7e130aa8461527a66583ba389c8cb68e2c5e3a06c23118a9",
}
# Compiled as they are, after one import line. The rest of DIGESTS is used in part.
WHOLE = [
    "params/mod.rs",
    "params/param.rs",
    "params/config.rs",
    "models/query.rs",
    "models/engagement_signals.rs",
    "models/in_network_reply.rs",
    "models/fs_recipient.rs",
    "for_you_server.rs",
    "following_feed_server.rs",
    "ranked_following_feed_server.rs",
    "phoenix_scores_server.rs",
    "sources/scored_posts_source.rs",
    "util/candidates_util.rs",
    "util/conversation_grouping.rs",
    "util/feed_log.rs",
    "util/heads_card.rs",
    "util/string_case.rs",
    "util/under_the_hood.rs",
    "util/video_carousel.rs",
    "util/urt/mod.rs",
    "util/urt/client_event.rs",
    "util/urt/convo_marshaller.rs",
    "util/urt/cursors.rs",
    "util/urt/feed_survey_marshaller.rs",
    "util/urt/frame_marshaller.rs",
    "util/urt/navigation.rs",
    "util/urt/new_tweets_pill.rs",
    "util/urt/post_marshaller.rs",
    "util/urt/push_to_home_marshaller.rs",
    "util/urt/video_carousel_marshaller.rs",
    "util/urt/wtf_marshaller.rs",
    "util/urt/reverse_chron_following/mod.rs",
    "util/urt/reverse_chron_following/cursors.rs",
]

HELPER = r'''
// Attributes that change nothing here, and derives whose output is never read.
extern crate proc_macro;
use proc_macro::{TokenStream, TokenTree};
#[proc_macro_attribute] pub fn async_trait(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute] pub fn receive_stats(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_derive(Serialize, attributes(serde))] pub fn ser(_: TokenStream) -> TokenStream { TokenStream::new() }
#[proc_macro_derive(Deserialize, attributes(serde))] pub fn de(_: TokenStream) -> TokenStream { TokenStream::new() }
#[proc_macro_derive(Display)] pub fn display(input: TokenStream) -> TokenStream {
  let mut it = input.into_iter();
  while let Some(t) = it.next() { if let TokenTree::Ident(i) = &t { if i.to_string() == "enum" { break } } }
  let name = it.next().unwrap();
  format!("impl std::fmt::Display for {name} {{ fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{ std::fmt::Debug::fmt(self, f) }} }}").parse().unwrap()
}
'''

EXT = r'''
// Stand-ins for crates that the release does not contain. Shapes follow their uses.
use std::cell::RefCell; use std::collections::{BTreeMap, HashMap}; use std::future::Future; use std::pin::Pin;
pub type Fut<'a, T> = Pin<Box<dyn Future<Output = T> + 'a>>;

/// What one test case tells the outside world to do.
#[derive(Clone, Default)] pub struct Reply<T> { pub hangs: bool, pub ms: u64, pub value: Option<T> }
#[derive(Clone, Default)] pub struct World {
  pub viewer: Reply<crate::clients::gizmoduck_client::ViewerData>, pub revived: Reply<Option<i64>>,
  pub trace_reply: Reply<Option<String>>, pub cards: HashMap<u64, Reply<Option<String>>>,
  pub switches: Vec<(String, String)>, pub prediction_id: u64, pub now_id: i64, pub encodes: bool,
  pub setting: bool, pub limited: bool, pub items: Vec<xai_home_mixer_proto::FeedItem>,
  pub candidates: Vec<crate::models::candidate::PostCandidate>,
  pub carousel: Option<Vec<crate::models::candidate::PostCandidate>>,
  pub trace: Option<xai_candidate_pipeline::pipeline_summary::PipelineTrace>,
  pub page: Option<(bool, Option<u64>)>, pub seen_query: Option<crate::models::query::ScoredPostsQuery> }
thread_local! { pub static WORLD: RefCell<World> = RefCell::new(World::default()); }
pub fn world<R>(f: impl FnOnce(&mut World) -> R) -> R { WORLD.with(|w| f(&mut w.borrow_mut())) }

/// A clock that moves only when every future waits, to the next multiple of `tick`.
pub mod clock {
  use std::cell::Cell; use std::future::Future; use std::pin::Pin; use std::task::{Context, Poll, Waker};
  thread_local! { static NOW: Cell<u64> = Cell::new(0); static NEXT: Cell<u64> = Cell::new(u64::MAX); }
  pub fn now() -> u64 { NOW.with(|n| n.get()) }
  pub fn ready_at(t: u64) -> bool { if now() >= t { true } else { NEXT.with(|n| n.set(n.get().min(t))); false } }
  /// `None` when nothing can ever wake the future.
  pub fn run<T>(tick: u64, f: impl Future<Output = T>) -> Option<T> {
    let mut f = std::pin::pin!(f); let mut cx = Context::from_waker(Waker::noop());
    NOW.with(|n| n.set(0));
    loop {
      NEXT.with(|n| n.set(u64::MAX));
      if let Poll::Ready(v) = f.as_mut().poll(&mut cx) { return Some(v) }
      let next = NEXT.with(|n| n.get());
      if next == u64::MAX { return None }
      NOW.with(|n| n.set(next.div_ceil(tick) * tick));
    }
  }
  pub fn answer<'a, T: Clone + 'a>(r: super::Reply<T>) -> super::Fut<'a, Result<T, String>> {
    let start = now();
    Box::pin(std::future::poll_fn(move |_| {
      if r.hangs || !ready_at(start + r.ms) { return Poll::Pending }
      Poll::Ready(r.value.clone().ok_or("remote error".to_string())) }))
  }
}

pub mod tokio {
  pub async fn join2<A: std::future::Future, B: std::future::Future>(a: A, b: B) -> (A::Output, B::Output) {
    let (mut a, mut b) = (std::pin::pin!(a), std::pin::pin!(b)); let (mut x, mut y) = (None, None);
    std::future::poll_fn(|cx| {
      if x.is_none() { if let std::task::Poll::Ready(v) = a.as_mut().poll(cx) { x = Some(v) } }
      if y.is_none() { if let std::task::Poll::Ready(v) = b.as_mut().poll(cx) { y = Some(v) } }
      if x.is_some() && y.is_some() { std::task::Poll::Ready(()) } else { std::task::Poll::Pending }
    }).await;
    (x.unwrap(), y.unwrap())
  }
  macro_rules! join { ($a:expr, $b:expr $(,)?) => { crate::ext::tokio::join2($a, $b).await } }
  pub(crate) use join;
  pub mod time {
    use std::future::Future; use std::task::Poll; use std::time::Duration;
    #[derive(Clone, Copy)] pub struct Instant(u64);
    impl Instant { pub fn now() -> Self { Self(crate::ext::clock::now()) }
      pub fn elapsed(&self) -> Duration { Duration::from_millis(crate::ext::clock::now() - self.0) } }
    impl std::ops::Add<Duration> for Instant { type Output = Self;
      fn add(self, d: Duration) -> Self { Self(self.0 + d.as_millis() as u64) } }
    /// Polls the call first and the deadline second, as tokio does.
    pub async fn timeout_at<F: Future>(at: Instant, f: F) -> Result<F::Output, ()> {
      let mut f = std::pin::pin!(f);
      std::future::poll_fn(move |cx| {
        if let Poll::Ready(v) = f.as_mut().poll(cx) { return Poll::Ready(Ok(v)) }
        if crate::ext::clock::ready_at(at.0) { Poll::Ready(Err(())) } else { Poll::Pending } }).await
    }
    pub fn timeout<F: Future>(d: Duration, f: F) -> impl Future<Output = Result<F::Output, ()>> { timeout_at(Instant::now() + d, f) }
  }
}
pub mod futures { pub mod future {
  pub async fn join_all<F: std::future::Future>(fs: impl IntoIterator<Item = F>) -> Vec<F::Output> {
    let mut fs: Vec<_> = fs.into_iter().map(|f| (Box::pin(f), None)).collect();
    std::future::poll_fn(|cx| { let mut done = true;
      for (f, out) in &mut fs { if out.is_none() {
        match f.as_mut().poll(cx) { std::task::Poll::Ready(v) => *out = Some(v), _ => done = false } } }
      if done { std::task::Poll::Ready(()) } else { std::task::Poll::Pending } }).await;
    fs.into_iter().map(|(_, v)| v.unwrap()).collect()
  } } }

pub mod tonic {
  pub use helper::async_trait;
  #[derive(Debug, Clone, PartialEq)] pub enum Code { InvalidArgument, Internal }
  #[derive(Debug, Clone)] pub struct Status(pub Code, pub String);
  impl Status { pub fn invalid_argument(m: impl Into<String>) -> Self { Self(Code::InvalidArgument, m.into()) }
    pub fn internal(m: impl Into<String>) -> Self { Self(Code::Internal, m.into()) } }
  impl std::fmt::Display for Status { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.1) } }
  pub struct Request<T> { pub meta: metadata::MetadataMap, pub body: T }
  impl<T> Request<T> { pub fn metadata(&self) -> &metadata::MetadataMap { &self.meta } pub fn into_inner(self) -> T { self.body } }
  pub struct Response<T>(pub T);
  impl<T> Response<T> { pub fn new(t: T) -> Self { Self(t) } }
  pub mod metadata { #[derive(Default)] pub struct MetadataMap(pub Option<crate::util::strato_context::StratoContext>); }
  pub mod codec { pub enum CompressionEncoding {} }
}
pub mod tracing {
  pub struct Span;
  pub trait Instrument: Sized { fn instrument(self, _: Span) -> Self { self } }
  impl<F: std::future::Future> Instrument for F {}
  macro_rules! quiet { ($($t:tt)*) => { () } }
  macro_rules! info_span { ($($t:tt)*) => { crate::ext::tracing::Span } }
  pub(crate) use {info_span, quiet as info, quiet as warn};
}
pub mod serde {
  pub use helper::{Deserialize, Serialize};
  pub trait Serializer: Sized { type Ok; type Error;
    fn serialize_none(self) -> Result<Self::Ok, Self::Error>; fn serialize_str(self, _: &str) -> Result<Self::Ok, Self::Error>; }
  pub trait Serialize { fn serialize<S: Serializer>(&self, _: S) -> Result<S::Ok, S::Error> { unimplemented!() } }
  impl<T: ?Sized> Serialize for T {}
  pub mod de { pub trait Error { fn custom(_: &str) -> Self; } }
  pub trait Deserializer<'de>: Sized { type Error: de::Error; }
  pub trait Deserialize<'de>: Sized { fn deserialize<D: Deserializer<'de>>(_: D) -> Result<Self, D::Error> { unimplemented!() } }
  impl<'de, T> Deserialize<'de> for T {}
}
pub mod strum { pub use helper::Display; }
pub mod bytes { #[derive(Clone, Debug, Default)] pub struct Bytes(pub Vec<u8>);
  impl From<Vec<u8>> for Bytes { fn from(v: Vec<u8>) -> Self { Self(v) } }
  impl std::ops::Deref for Bytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } } }
pub mod prost { pub use super::bytes; }
pub mod serde_json {
  #[derive(Clone)] pub enum Value { Null, Bool(bool), Num(String), Str(String), List(Vec<Value>), Map(Vec<(String, Value)>) }
  impl std::fmt::Display for Value { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { match self {
    Value::Null => write!(f, "null"), Value::Bool(b) => write!(f, "{b}"), Value::Num(n) => write!(f, "{n}"), Value::Str(s) => write!(f, "{s:?}"),
    Value::List(v) => { write!(f, "[")?; for (i, x) in v.iter().enumerate() { if i > 0 { write!(f, ",")? } write!(f, "{x}")? } write!(f, "]") }
    Value::Map(v) => { write!(f, "{{")?; for (i, (k, x)) in v.iter().enumerate() { if i > 0 { write!(f, ",")? } write!(f, "{k:?}:{x}")? } write!(f, "}}") } } } }
  impl std::ops::Index<&str> for Value { type Output = Value; fn index(&self, k: &str) -> &Value {
    match self { Value::Map(m) => m.iter().find(|(n, _)| n == k).map(|(_, v)| v).unwrap_or(&Value::Null), _ => &Value::Null } } }
  impl std::ops::IndexMut<&str> for Value { fn index_mut(&mut self, k: &str) -> &mut Value { let Value::Map(m) = self else { panic!() };
    if !m.iter().any(|(n, _)| n == k) { m.push((k.into(), Value::Null)) } &mut m.iter_mut().find(|(n, _)| n == k).unwrap().1 } }
  impl From<bool> for Value { fn from(x: bool) -> Self { Value::Bool(x) } }
  impl From<&str> for Value { fn from(x: &str) -> Self { Value::Str(x.into()) } }
  impl From<String> for Value { fn from(x: String) -> Self { Value::Str(x) } }
  impl From<&String> for Value { fn from(x: &String) -> Self { Value::Str(x.clone()) } }
  impl From<&Value> for Value { fn from(x: &Value) -> Self { x.clone() } }
  impl From<&&str> for Value { fn from(x: &&str) -> Self { Value::Str(x.to_string()) } }
  macro_rules! num { ($($t:ty),*) => { $(impl From<$t> for Value { fn from(x: $t) -> Self { Value::Num(x.to_string()) } }
    impl From<&$t> for Value { fn from(x: &$t) -> Self { Value::Num(x.to_string()) } })* } }
  num!(u32, u64, f32, f64);
  impl<T: Clone + Into<Value>> From<&Option<T>> for Value { fn from(x: &Option<T>) -> Self { x.clone().map_or(Value::Null, Into::into) } }
  impl From<&Vec<Value>> for Value { fn from(x: &Vec<Value>) -> Self { Value::List(x.clone()) } }
  macro_rules! json { ({ $($k:literal : $v:expr),* $(,)? }) => {
    crate::ext::serde_json::Value::Map(vec![$(($k.to_string(), crate::ext::serde_json::Value::from(&$v))),*]) } }
  pub(crate) use json;
}

pub mod xai_stats_macro { pub use helper::receive_stats; }
pub mod xai_stats_receiver { pub struct R; pub fn global_stats_receiver() -> Option<R> { Some(R) }
  impl R { pub fn incr(&self, _: &str, _: &[(&str, &str)], _: u64) {} pub fn observe_expo(&self, _: &str, _: &[(&str, &str)], _: f64) {} } }
pub mod xai_pipeline_tracing {
  pub struct B3RequestInfo; pub fn extract_b3_info(_: &super::tonic::metadata::MetadataMap) -> B3RequestInfo { B3RequestInfo }
  impl B3RequestInfo { pub fn force_sample(&mut self) {} pub fn root_span(&self, s: super::tracing::Span) -> super::tracing::Span { s }
    pub fn inject_trace_response_header<T>(&self, _: &mut super::tonic::Response<T>) {} } }
pub mod xai_decider { #[derive(Clone, Debug)] pub struct Decider; pub struct DeciderStore;
  impl Decider { pub fn new(_: DeciderStore) -> Self { Self } pub fn with_recipient(&self, _: u64) -> Self { Self } }
  impl DeciderStore { pub fn new(_: std::collections::HashMap<String, i32>) -> Self { Self } } }
pub mod xai_feature_switches {
  use std::collections::HashMap;
  #[derive(Clone, Debug, Default)] pub struct Params(pub HashMap<String, String>);
  pub trait Param { type T: Text; const KEY: &'static str; fn default() -> Self::T; }
  pub trait Text { fn read(s: &str) -> Self; }
  macro_rules! text { ($($t:ty),*) => { $(impl Text for $t { fn read(s: &str) -> Self { s.parse().unwrap() } })* } }
  text!(bool, f64, u32, u64, i32, i64, usize, String);
  impl<T> Text for Vec<T> { fn read(_: &str) -> Self { unimplemented!() } }
  impl Params { pub fn get<P: Param>(&self, _: P) -> P::T { self.0.get(P::KEY).map_or_else(P::default, |s| P::T::read(s)) } }
  macro_rules! param { ($n:ident, String, $k:literal, $d:expr $(,)?) => { #[derive(Clone, Copy)] pub struct $n;
    impl crate::ext::xai_feature_switches::Param for $n { type T = String; const KEY: &'static str = $k; fn default() -> String { $d.into() } } };
    ($n:ident, $t:ty, $k:literal, $d:expr $(,)?) => { #[derive(Clone, Copy)] pub struct $n;
    impl crate::ext::xai_feature_switches::Param for $n { type T = $t; const KEY: &'static str = $k; fn default() -> $t { $d } } } }
  pub(crate) use param;
  pub struct FeatureSwitches; pub struct Results(HashMap<String, String>);
  impl FeatureSwitches { pub fn new(_: Vec<()>) -> Result<Self, ()> { Ok(Self) }
    pub fn match_recipient(&self, _: &SimpleRecipient) -> Results { Results(crate::ext::world(|w| w.switches.iter().cloned().collect())) } }
  impl Results { pub fn override_fs(&mut self, k: String, v: &String) { self.0.insert(k, v.clone()); } }
  impl From<Results> for Params { fn from(r: Results) -> Self { Self(r.0) } }
  pub struct SimpleRecipient; pub struct RecipientBuilder;
  impl RecipientBuilder { pub fn new() -> Self { Self } pub fn user_id(self, _: u64) -> Self { self } pub fn country(self, _: &str) -> Self { self }
    pub fn language(self, _: &str) -> Self { self } pub fn client_app_id(self, _: i64) -> Self { self }
    pub fn client_version_opt(self, _: Option<&str>) -> Self { self } pub fn user_roles(self, _: impl Iterator<Item = String>) -> Self { self }
    pub fn custom_string(self, _: &str, _: &str) -> Self { self } pub fn custom_i64(self, _: &str, _: i64) -> Self { self }
    pub fn custom_bool(self, _: &str, _: bool) -> Self { self } pub fn custom_opt_string(self, _: &str, _: Option<&str>) -> Self { self }
    pub fn custom_opt_i64(self, _: &str, _: Option<i64>) -> Self { self } pub fn build(self) -> SimpleRecipient { SimpleRecipient } }
}
pub mod xai_core_entities { pub mod entities { #[derive(Clone, Copy, Debug, PartialEq)] pub struct SubscriptionLevel(pub u64);
  impl SubscriptionLevel { pub fn as_str(&self) -> &'static str { "level" } } } }
pub mod xai_geo_ip { #[derive(Clone, Debug)] pub struct LocationInfo; }
pub mod xai_proto { pub mod engagement_counter { #[derive(Clone, Debug)] pub struct PostEngagers; } }
pub mod xai_twittercontext_proto { pub trait GetTwitterContextViewer { fn get_viewer(&self) -> Option<TwitterContextViewer>; }
  #[derive(Default)] pub struct TwitterContextViewer { pub user_id: i64, pub client_application_id: i64, pub request_country_code: String,
    pub request_language_code: String, pub other: () } }
pub mod xai_vm_ranker_proto { #[derive(Clone, Debug)] pub struct RankResponse;
  pub mod experiment { #[derive(Clone, Debug)] pub struct HistoryTopics; #[derive(Clone, Debug)] pub struct RecentView; #[derive(Clone, Debug)] pub struct PostTopics; } }
pub mod xai_visibility_filtering { pub mod models { #[derive(Clone, Debug)] pub struct Action; #[derive(Clone, Debug)] pub struct FilteredReason(pub u64); }
  pub mod vf_client { pub struct VfClient; pub struct XaiVfClient; } }
pub mod xai_safety_label_store_client { pub struct ProdTweetSafetyLabelClient; pub struct TweetSafetyLabelClient; }
pub mod xai_x_rpc { pub mod wily_lookup_service { pub struct ShardCoordinate; } }
pub mod xai_value_model { pub const VALUE_MODEL_MULTIPLICATIVE: i32 = 0;
  #[derive(Clone, Debug, Default)] pub struct ValueModelWeights { pub cont_dwell_time: f64, pub video_continuation: f64 }
  impl ValueModelWeights { pub fn set_multiplicative(&mut self, _: i32, _: f64, _: f64, _: f64) {} } }
pub mod xai_x_thrift {
  pub mod content_understanding { #[derive(Clone, Debug)] pub struct NsfwConsumptionLevel; }
  pub mod non_polling_timestamps { #[derive(Clone, Debug)] pub struct NonPollingTimestamps; }
  pub mod served_history { #[derive(Clone, Debug)] pub struct ServedHistory; }
  pub mod tweet_safety_label { #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct SafetyLabelType(pub i64); impl SafetyLabelType { THRIFT_LABELS } }
}
pub mod xai_recsys_proto {
  pub mod gender_prediction { #[derive(Clone, Debug)] pub struct InferredGenderLabel; }
  #[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Timezone(pub usize); #[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct DeviceNetworkType(pub usize);
  pub fn timezone_string_to_enum(s: &str) -> Timezone { Timezone(s.len()) }
  pub fn network_type_string_to_enum(s: &str) -> DeviceNetworkType { DeviceNetworkType(s.len() + 1) }
  #[derive(Clone, Debug)] pub struct RecentSearchQueries; #[derive(Clone, Debug)] pub struct UserActionSequence; #[derive(Clone, Debug)] pub struct ScoreInfo;
  pub const SAFETY_BIT_AUTHOR_NSFW: u64 = 1;
  #[derive(Clone, Debug)] pub struct EngagementCounts; #[derive(Clone, Copy, Debug)] pub struct DspClientContext(pub u64);
  #[derive(Clone, Debug, Default)] pub struct SlateContext { pub k: u32, pub pool_rank: u32, pub pool_rank_gap: Option<u32>, pub fatigue: f64,
    pub pre_diversity_score: f64, pub sid_known: bool, pub sid_k1: u32, pub sid_k2: u32, pub sid_k3: u32, pub sid_gap1: Option<u32>, pub sid_gap2: Option<u32>,
    pub sid_gap3: Option<u32>, pub recon_cos_milli: Option<u32>, pub recon_count_above: Option<u32>, pub recon_gap_above: Option<u32>, pub exact_k: Option<u32>, pub exact_gap: Option<u32> }
  /// Only the entry ID that `marshal_ad` would give.
  #[derive(Clone, Debug, Default)] pub struct AdIndexInfo { pub entry: String }
}
pub mod xai_stringcenter { pub struct S; pub fn global() -> Option<S> { None } impl S { pub fn get(&self, _: &str, _: &str, _: Option<&str>) -> Option<String> { None } } }
pub mod xai_account_recommendations_mixer_proto {
  #[derive(PartialEq)] pub enum ContextType { Geo, NewUser, Other }
  #[derive(Clone, Debug, Default)] pub struct WhoToFollowResponse { pub header: Option<Header>, pub footer: Option<Footer>, pub user_recommendations: Vec<UserRecommendation> }
  #[derive(Clone, Debug, Default)] pub struct Header { pub title: Option<String> }
  #[derive(Clone, Debug, Default)] pub struct Footer { pub action: Option<Action> }
  #[derive(Clone, Debug, Default)] pub struct Action { pub title: String, pub action_url: String }
  #[derive(Clone, Debug, Default)] pub struct AdImpression { pub impression_id: Option<String> }
  #[derive(Clone, Debug, Default)] pub struct UserRecommendation { pub user_id: i64, pub social_text: Option<String>, pub ad_impression: Option<AdImpression>, pub tracking_token: Option<String> }
  impl UserRecommendation { pub fn context_type(&self) -> ContextType { ContextType::Other } }
}
pub mod xai_candidate_pipeline {
  pub mod pipeline_summary { TRACE_STRUCTS }
  pub mod source { pub trait Source<Q, C> { fn enable(&self, q: &Q) -> bool; async fn source(&self, q: &Q) -> Result<Vec<C>, String>; } }
  pub mod candidate_pipeline { use std::sync::Arc;
    pub trait PipelineQuery { fn params(&self) -> &crate::ext::xai_feature_switches::Params; fn decider(&self) -> Option<&crate::ext::xai_decider::Decider>; }
    PIPELINE_RESULT
    pub trait CandidatePipeline<Q, C> {
      async fn execute_traced(&self, query: Q) -> (PipelineResult<Q, C>, Option<super::pipeline_summary::PipelineTrace>);
      async fn execute(&self, query: Q) -> PipelineResult<Q, C> { self.execute_traced(query).await.0 } } }
  pub mod component_library {
    pub mod models { #[derive(Clone, Debug, Default)] pub struct PhoenixScores { pub dwell_time: Option<f64>, pub video_open_score: Option<f64>,
      pub vqv_score: Option<f64>, pub home_video_continuation_secs: Option<f64>, pub not_interested_score: Option<f64> } }
    pub mod clients { use crate::ext::{Fut, Reply, clock, world};
      pub mod strato_client { #[derive(Clone, Debug)] pub struct UserDemographics; }
      pub mod phoenix_retrieval_client { #[derive(Clone, Copy, Debug, PartialEq)] pub struct PhoenixRetrievalCluster; }
      #[derive(Default)] pub struct JetfuelView { pub client_app_id: i64, pub client_version: String, pub user_agent: String, pub locale: String,
        pub country_code: String, pub user_id: Option<u64>, pub other: () }
      pub trait JetfuelClient { fn post_frame<'a>(&'a self, route: &'a str, body: &'a str, view: &'a JetfuelView) -> Fut<'a, Result<Option<String>, String>>; }
      pub struct ProdJetfuelClient;
      /// Replies to a card by the post ID in its body, as the real service must.
      impl JetfuelClient for ProdJetfuelClient {
        fn post_frame<'a>(&'a self, route: &'a str, body: &'a str, _: &'a JetfuelView) -> Fut<'a, Result<Option<String>, String>> {
          clock::answer(world(|w| match route {
            "/cards/under_the_hood/trace" => { assert!(body.contains("\"stages\"")); w.trace_reply.clone() }
            "/cards/under_the_hood/heads" => { let id = body.split("\"tweet_id\":\"").nth(1).unwrap().split('"').next().unwrap().parse().unwrap();
              w.cards.get(&id).cloned().unwrap_or(Reply { hangs: false, ms: 0, value: Some(None) }) }
            _ => panic!("{route}") })) } } }
    pub mod utils { use crate::ext::world;
      pub fn generate_request_id() -> u64 { world(|w| w.prediction_id) } pub fn non_zero(n: u64) -> Option<u64> { (n != 0).then_some(n) }
      pub fn resolve_request_id(n: u64) -> u64 { if n == 0 { 777 } else { n } } pub fn current_time_to_id() -> i64 { world(|w| w.now_id) }
      pub fn creation_epoch_days(_: u64) -> i64 { 0 } pub fn days_since_creation(_: u64) -> i64 { 0 }
      pub fn duration_since_creation_opt(_: u64) -> Option<std::time::Duration> { None }
      pub mod client_utils {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum RequestContext { PullToRefresh, Launch, Navigate, ManualRefresh, ViewportAwareRefresh, TweetSelfThread, BackgroundFetch, Other }
        impl RequestContext { pub fn parse(s: &str) -> Self { match s { "ptr" => Self::PullToRefresh, "launch" => Self::Launch, "navigate" => Self::Navigate,
          "manual" => Self::ManualRefresh, "viewport" => Self::ViewportAwareRefresh, "self" => Self::TweetSelfThread, "background" => Self::BackgroundFetch, _ => Self::Other } } }
        pub struct ClientPlatform; impl ClientPlatform { pub fn is_ios(a: i32) -> bool { a == 1 } pub fn is_android(a: i32) -> bool { a == 2 } } } } } }

pub mod xai_home_mixer_proto { use super::bytes::Bytes; use std::collections::HashMap;
  macro_rules! msg { ($($n:ident { $($f:ident: $t:ty),* $(,)? })*) => { $(#[derive(Clone, Debug, Default)] pub struct $n { $(pub $f: $t),* })* } }
  #[derive(Clone, Copy, Debug, PartialEq, Eq)] #[repr(i32)] pub enum ServedType { Undefined = 0, ForYouPhoenixRetrievalPopularVideo = 1, ForYouPhoenixRetrievalMoe = 2, ForYouInNetwork = 3 }
  impl TryFrom<i32> for ServedType { type Error = (); fn try_from(n: i32) -> Result<Self, ()> { Ok(match n { 0 => Self::Undefined, 1 => Self::ForYouPhoenixRetrievalPopularVideo,
    2 => Self::ForYouPhoenixRetrievalMoe, 3 => Self::ForYouInNetwork, _ => return Err(()) }) } }
  impl ServedType { pub fn as_str_name(&self) -> &'static str { ["UNDEFINED", "FOR_YOU_PHOENIX_RETRIEVAL_POPULAR_VIDEO", "FOR_YOU_PHOENIX_RETRIEVAL_MOE", "FOR_YOU_IN_NETWORK"][*self as usize] } }
  #[repr(i32)] pub enum SafetyLabelType { PROTO_LABELS } impl From<SafetyLabelType> for i32 { fn from(l: SafetyLabelType) -> i32 { l as i32 } }
  #[derive(Clone, Debug)] pub struct FilteredReason(pub u64);
  impl From<super::xai_visibility_filtering::models::FilteredReason> for FilteredReason { fn from(r: super::xai_visibility_filtering::models::FilteredReason) -> Self { Self(r.0) } }
  impl ScoredPost { pub fn served_type(&self) -> ServedType { ServedType::try_from(self.served_type).unwrap_or(ServedType::Undefined) } }
  msg! {
    ScoredPost { tweet_id: u64, author_id: u64, retweeted_tweet_id: u64, retweeted_user_id: u64, in_reply_to_tweet_id: u64, score: f32, in_network: bool, served_type: i32,
      last_scored_timestamp_ms: u64, prediction_request_id: u64, ancestors: Vec<u64>, tombstone_ancestor_ids: Vec<u64>, ancestor_users: Vec<u64>, quoted_user_id: u64,
      screen_names: HashMap<u64, String>, visibility_reason: Option<FilteredReason>, tweet_type_metrics: Bytes, following_replied_user_ids: Vec<u64>, brand_safety_verdict: i32,
      sfa_score: Option<f64>, safety_label_types: Vec<i32>, tweet_text: String, predicted_dwell_sec: Option<f32>, topic_feedback_topic: Option<String>,
      topic_feedback_topic_id: Option<String>, ai_trend_name: Option<String>, ai_trend_id: Option<String>, under_the_hood: Option<UnderTheHoodScores>, nsfw_author_ads: bool,
      supplementary_frame: Option<Frame> }
    UnderTheHoodScores { weighted_score: Option<f64>, value_model: String, top_heads: Vec<HeadContribution> }
    HeadContribution { head: String, contribution: f64, share: f64 }
    Frame { payload: String, height: i32, is_dismissible: bool, placement_id: i64, route: String, occurrence: u32, fetch_route: String }
    PushToHomePost { tweet_id: u64, in_reply_to_tweet_id: u64, conversation_id: u64, facepile_user_ids: Vec<u64>, served_type: i32 }
    WhoToFollowModule { who_to_follow_response: Option<super::xai_account_recommendations_mixer_proto::WhoToFollowResponse> }
    PromptModule { kind: u64, entry: String } FeedSurveyModule {} VideoCarouselModule { videos: Vec<ScoredPost> }
    FeedItem { position: i32, item: Option<feed_item::Item> }
    PipelineTrace { pipeline: String, latency_us: u64, stages: Vec<PipelineStageTrace>, code_url: String }
    PipelineStageTrace { name: String, total_count: u32, enabled_count: u32, offset_us: u64, latency_us: u64, input_count: Option<u32>, candidate_count: Option<u32>,
      kept_count: Option<u32>, removed_count: Option<u32>, components: Vec<PipelineComponentTrace>, nested: Vec<PipelineTrace> }
    PipelineComponentTrace { name: String, offset_us: u64, latency_us: u64, input_count: Option<u32>, candidate_count: Option<u32>, kept_count: Option<u32>,
      removed_count: Option<u32>, filter_rate: Option<f32>, code_url: String }
    DeviceStatus { battery_level: Option<f64>, is_charging: Option<bool>, brightness_level: Option<f64>, video_muted: Option<bool>, volume_level: Option<f64>, audio_route: Option<String>,
      curr_session_time: Option<u64>, curr_session_depth: Option<u64>, prev_session_gap: Option<u64>, time_zone: String, device_network_type: String, ip_address: String,
      user_agent: String, client_version: String, device_id: String, mobile_device_id: String, mobile_device_ad_id: String }
    ScoredPostsQuery { viewer_id: u64, client_app_id: i32, country_code: String, language_code: String, seen_ids: Vec<u64>, served_ids: Vec<u64>, in_network_only: bool,
      is_bottom_request: bool, topic_ids: Vec<i64>, excluded_topic_ids: Vec<i64>, exclude_videos: bool, request_id: u64, is_preview: bool, push_to_home_post_id: u64,
      is_under_the_hood_request: bool, is_polling: bool, cursor: String, request_context: String, device_status: Option<DeviceStatus>, dsp_client_context: Option<super::xai_recsys_proto::DspClientContext> }
    DebugScoredPostsQuery { query: Option<ScoredPostsQuery>, feature_switch_overrides: HashMap<String, String> }
    ForYouFeedQuery { query: Option<ScoredPostsQuery> } RankedFollowingFeedQuery { query: Option<ScoredPostsQuery> } FollowingFeedQuery { query: Option<ScoredPostsQuery> }
    DebugForYouFeedQuery { query: Option<ScoredPostsQuery>, feature_switch_overrides: HashMap<String, String> }
    DebugRankedFollowingFeedQuery { query: Option<ScoredPostsQuery>, feature_switch_overrides: HashMap<String, String> }
    DebugFollowingFeedQuery { query: Option<ScoredPostsQuery>, feature_switch_overrides: HashMap<String, String> }
    PhoenixScoresQuery { query: Option<ScoredPostsQuery>, candidate_tweet_ids: Vec<u64> }
    DebugPhoenixScoresQuery { query: Option<PhoenixScoresQuery>, feature_switch_overrides: HashMap<String, String> }
    PhoenixScore { tweet_id: u64, score: Option<f64>, author_id: u64 }
    ScoredPostsResponse { scored_posts: Vec<ScoredPost> } DebugScoredPostsResponse { scored_posts: Vec<ScoredPost>, debug_json: String, pipeline_trace: Option<PipelineTrace> }
    ForYouFeedResponse { items: Vec<FeedItem>, pipeline_trace: Option<PipelineTrace> } ForYouFeedUrtResponse { urt: Bytes }
    RankedFollowingFeedResponse { items: Vec<FeedItem> } RankedFollowingFeedUrtResponse { urt: Bytes }
    FollowingFeedResponse { items: Vec<FeedItem> } FollowingFeedUrtResponse { urt: Bytes }
    PhoenixScoresResponse { scores: Vec<PhoenixScore> } DebugPhoenixScoresResponse { scores: Vec<PhoenixScore>, debug_json: String } }
  pub mod feed_item { use super::*; #[derive(Clone, Debug)] pub enum Item { Post(ScoredPost), PushToHome(PushToHomePost), Ad(crate::ext::xai_recsys_proto::AdIndexInfo),
    WhoToFollow(WhoToFollowModule), Prompt(PromptModule), Frame(Frame), FeedSurvey(FeedSurveyModule), VideoCarousel(VideoCarouselModule) } }
  macro_rules! service { ($($m:ident $t:ident { $($f:ident: $q:ident -> $r:ident),* })*) => { $(pub mod $m { use crate::ext::tonic::*;
    pub trait $t { $(async fn $f(&self, request: Request<super::$q>) -> Result<Response<super::$r>, Status>;)* } })* } }
  service! {
    scored_posts_service_server ScoredPostsService { get_scored_posts: ScoredPostsQuery -> ScoredPostsResponse, get_debug_scored_posts: DebugScoredPostsQuery -> DebugScoredPostsResponse }
    for_you_feed_service_server ForYouFeedService { get_for_you_feed: ForYouFeedQuery -> ForYouFeedResponse, get_for_you_feed_urt: ForYouFeedQuery -> ForYouFeedUrtResponse,
      get_debug_for_you_feed: DebugForYouFeedQuery -> ForYouFeedResponse, get_debug_for_you_feed_urt: DebugForYouFeedQuery -> ForYouFeedUrtResponse }
    ranked_following_feed_service_server RankedFollowingFeedService { get_ranked_following_feed_urt: RankedFollowingFeedQuery -> RankedFollowingFeedUrtResponse,
      get_debug_ranked_following_feed: DebugRankedFollowingFeedQuery -> RankedFollowingFeedResponse }
    following_feed_service_server FollowingFeedService { get_following_feed_urt: FollowingFeedQuery -> FollowingFeedUrtResponse, get_debug_following_feed: DebugFollowingFeedQuery -> FollowingFeedResponse }
    phoenix_scores_service_server PhoenixScoresService { get_phoenix_scores: PhoenixScoresQuery -> PhoenixScoresResponse, get_debug_phoenix_scores: DebugPhoenixScoresQuery -> DebugPhoenixScoresResponse } }
}

pub mod xai_urt_thrift { use std::collections::BTreeMap;
  macro_rules! th { ($($n:ident { $($f:ident: $t:ty),* $(,)? })*) => { $(#[derive(Clone, Debug)] pub struct $n { $(pub $f: $t),* })* } }
  macro_rules! en { ($($n:ident { $($v:ident = $k:literal),* })*) => { $(#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct $n(pub i32); impl $n { $(pub const $v: Self = Self($k);)* })* } }
  type No = Option<()>;
  pub mod color { en! { RosettaColor { TWITTER_BLUE = 0, WHITE = 1 } } }
  pub mod icon { en! { HorizonIcon { VIDEO_PLAYER_LIST = 0 } } }
  pub mod operation { en! { CursorType { TOP = 0, BOTTOM = 1, GAP = 2, SHOW_MORE = 3 } }
    th! { TimelineCursor { value: String, cursor_type: CursorType, display_treatment: super::No, stop_on_empty_response: super::No, cursor_info: super::No, url: super::No } }
    #[derive(Clone, Debug)] pub enum TimelineOperation { Cursor(TimelineCursor) } }
  pub mod cursor { use super::operation::CursorType;
    #[derive(Clone, Debug, PartialEq)] pub struct UrtOrderedCursor { pub initial_sort_index: i64, pub id: Option<i64>, pub cursor_type: Option<CursorType>, pub gap_boundary_id: Option<i64> }
    impl UrtOrderedCursor { pub fn new(s: i64, id: Option<i64>, t: Option<CursorType>, g: impl Into<Option<i64>>) -> Self { Self { initial_sort_index: s, id, cursor_type: t, gap_boundary_id: g.into() } } }
    #[derive(Clone, Debug)] pub enum RequestCursor { UrtOrderedCursor(UrtOrderedCursor) } }
  fn opt<T: ToString>(o: Option<T>) -> String { o.map_or("-".into(), |x| x.to_string()) }
  pub fn cursor_to_string(c: &cursor::RequestCursor) -> Result<String, String> { let cursor::RequestCursor::UrtOrderedCursor(c) = c;
    Ok(format!("C{},{},{},{}", c.initial_sort_index, opt(c.id), opt(c.cursor_type.map(|t| t.0)), opt(c.gap_boundary_id))) }
  pub mod cursor_utils { pub fn decode_ordered_cursor(s: &str) -> Result<Option<super::cursor::UrtOrderedCursor>, String> {
    if s == "other" { return Ok(None) } let Some(s) = s.strip_prefix('C') else { return Err("bad cursor".into()) };
    let v: Vec<Option<i64>> = s.split(',').map(|x| x.parse().ok()).collect();
    Ok(Some(super::cursor::UrtOrderedCursor { initial_sort_index: v[0].unwrap(), id: v[1], cursor_type: v[2].map(|t| super::operation::CursorType(t as i32)), gap_boundary_id: v[3] })) } }
  pub mod frame { #[derive(Clone, Debug)] pub struct Frame { pub payload: String, pub height: i16, pub dismissible: bool, pub placement_id: i64 }
    impl Frame { pub fn new(payload: String, height: i16, dismissible: bool, placement_id: i64) -> Self { Self { payload, height, dismissible, placement_id } } } }
  pub mod promoted { use super::No; th! { PromotedMetadata { advertiser_id: i64, impression_id: No, disclosure_type: No, experiment_values: No, promoted_trend_id: No, promoted_trend_name: No,
    promoted_trend_query_term: No, ad_metadata_container: No, promoted_trend_description: No, impression_string: Option<String>, click_tracking_info: No, advertiser_name: No, rtb_ad_metadata: No } } }
  pub mod social_context { #[derive(Clone, Debug)] pub enum SocialContext { GeneralContext(super::metadata::GeneralContext) } }
  pub mod feedback { en! { FeedbackEngagementType { RELEVANCE_PROMPT = 0 } } #[derive(Clone, Debug)] pub enum FeedbackEntity { FeedbackId(i64) }
    th! { FeedbackMetadata { injection_type: super::No, engagement_type: Option<FeedbackEngagementType>, entity_ids: Option<Vec<FeedbackEntity>>, ttl_ms: Option<i64> } } }
  pub mod metadata { use super::No; en! { ContextType { TOPIC = 0, LOCATION = 1, NEW_USER = 2, FOLLOW = 3 } UrlType { EXTERNAL_URL = 0, DEEP_LINK = 1 } }
    th! { ClientEventInfo { component: Option<String>, element: Option<String>, details: Option<ClientEventDetails>, action: No, entity_token: No }
      ClientEventDetails { timelines_details: Option<TimelinesDetails>, trends_details: No, search_request_details: No, search_result_details: No, moments_details: No, conversation_details: No,
        live_event_details: No, periscope_details: No, topic_details: No, news_details: No, guide_details: No, notification_details: No, article_details: No, commerce_details: No,
        ai_trend_details: No, spotlight_details: No, entry_point_pivot_details: No, adindex_details: Option<AdindexDetails> }
      TimelinesDetails { injection_type: Option<String>, controller_data: Option<String>, source_data: Option<String> } AdindexDetails { serialized_controller_data: Option<String> }
      FeedbackInfo { id: i64 } FeedbackAction { id: i64 } Callback { endpoint: String } Url { url_type: UrlType, url: String, urt_endpoint_options: No }
      GeneralContext { context_type: ContextType, text: String, url: No, context_image_urls: No, landing_url: No }
      TweetContext { context_type: ContextType, text: String, context_image_urls: No, landing_url: Option<Url>, context: Option<TweetContextDetails>, icon: No }
      TopicFeedbackContext { topic: Option<String>, url: Option<Url>, topic_id: Option<String> } }
    #[derive(Clone, Debug)] pub enum TweetContextDetails { TopicFeedbackContext(TopicFeedbackContext) } }
  pub mod tweet { use super::No; en! { TweetDisplayType { TWEET = 0, MEDIA_SHORT = 1 } TweetFacepileDisplayType { MUTUAL_REPLIED = 0 } }
    th! { TweetFacepile { user_ids: Vec<i64>, display_type: Option<TweetFacepileDisplayType> }
      Tweet { id: i64, display_type: TweetDisplayType, promoted_metadata: No, social_context: No, highlights: No, campaign_metadata: No, display_size: No, inner_tombstone_info: No, follow_prompt: No,
        tweet_composer: No, timelines_score_info: No, preroll_metadata: No, quote_pivot: No, preview_metadata: No, min_spacing: No, reply_badge: No, has_moderated_replies: No,
        tweet_context: Option<super::metadata::TweetContext>, tweet_social_proof: No, forward_pivot: No, education_prompt: No, rux_context: No, inner_forward_pivot: No, reactive_triggers: No,
        topic_follow_prompt: No, conversation_annotation: No, contextual_tweet_ref: No, reactive_triggers_v2: No, destination: No, ssp_metadata: No, tweet_facepile: Option<TweetFacepile>,
        supplementary_frame: Option<super::frame::Frame> } }
    impl TweetFacepile { pub fn new(user_ids: Vec<i64>, t: impl Into<Option<TweetFacepileDisplayType>>) -> Self { Self { user_ids, display_type: t.into() } } } }
  pub mod item_user { use super::No; en! { UserDisplayType { USER = 0, USER_COMPACT = 1 } }
    th! { User { id: i64, display_type: UserDisplayType, promoted_metadata: Option<super::promoted::PromotedMetadata>, social_context: Option<super::social_context::SocialContext>, highlights: No,
      enable_reactive_blending: Option<bool>, reactive_triggers: No, awards_given: No } } }
  pub mod relevance_prompt { use super::{No, metadata::Callback}; en! { RelevancePromptDisplayType { COMPACT = 0 } }
    th! { RelevancePrompt { title: String, confirmation: String, is_relevant_text: String, not_relevant_text: String, is_relevant_callback: Callback, not_relevant_callback: Callback,
      reactive_triggers: No, display_type: Option<RelevancePromptDisplayType>, is_relevant_follow_up: No, not_relevant_follow_up: No, subtitle: No, neutral_text: Option<String>, neutral_callback: Option<Callback> } } }
  pub mod prompt { th! { Prompt { content: PromptContent, client_event_info: Option<super::metadata::ClientEventInfo>, impression_callbacks: super::No } }
    #[derive(Clone, Debug)] pub enum PromptContent { RelevancePrompt(super::relevance_prompt::RelevancePrompt) } }
  pub mod item { use super::{No, metadata::*}; th! { TimelineItem { content: TimelineItemContent, client_event_info: Option<ClientEventInfo>, feedback_info: Option<FeedbackInfo>, prompt: No, reactive_triggers: No } }
    #[derive(Clone, Debug)] pub enum TimelineItemContent { Tweet(super::tweet::Tweet), User(super::item_user::User), Frame(super::frame::Frame), Prompt(super::prompt::Prompt), Stub(&'static str) } }
  pub mod timeline_module { use super::{No, metadata::*}; en! { ModuleDisplayType { VERTICAL_CONVERSATION = 0, COMPACT_CAROUSEL = 1, VERTICAL = 2 } ModuleHeaderDisplayType { CLASSIC = 0 } ModuleFooterDisplayType { CLASSIC = 0 } }
    th! { TimelineModule { items: Vec<ModuleItem>, display_type: ModuleDisplayType, header: Option<ModuleHeader>, footer: Option<ModuleFooter>, client_event_info: Option<ClientEventInfo>,
        feedback_info: Option<FeedbackInfo>, metadata: Option<ModuleMetadata>, show_more_behavior: No }
      ModuleItem { entry_id: String, item: super::item::TimelineItem, dispensable: No, tree_display: No, pill_group: No }
      ModuleHeader { text: String, sticky: Option<bool>, context: No, social_context: No, icon: Option<super::icon::HorizonIcon>, button: No, custom_icon: No, display_type: Option<ModuleHeaderDisplayType>, landing_url: No }
      ModuleFooter { text: String, url: No, landing_url: Option<Url>, dismiss_after_interaction: No, display_type: Option<ModuleFooterDisplayType> }
      ModuleMetadata { ads_metadata: No, conversation_metadata: Option<ModuleConversationMetadata>, grid_carousel_metadata: No, vertical_metadata: No, pill_group_metadata: No, bento_metadata: No, classifier: No }
      ModuleConversationMetadata { all_tweet_ids: Option<Vec<i64>>, social_context: No, enable_deduplication: Option<bool> } } }
  pub mod entry { th! { TimelineEntry { entry_id: String, sort_index: i64, content: TimelineEntryContent, expiry_time: super::No } }
    #[derive(Clone, Debug)] pub enum TimelineEntryContent { Item(super::item::TimelineItem), TimelineModule(super::timeline_module::TimelineModule), Operation(super::operation::TimelineOperation) } }
  pub mod richtext { th! { RichText { text: String, entities: Vec<()>, rtl: super::No, alignment: super::No } } }
  pub mod instruction { use super::No; en! { AlertType { NEW_TWEETS = 0 } ShowAlertDisplayLocation { TOP = 0 } ShowAlertIcon { UP_ARROW = 0 } }
    th! { AddEntries { entries: Vec<super::entry::TimelineEntry> } ClearCache { retain_viewport_items: Option<bool> } Navigation { start_at_top: Option<bool>, get_newer: No }
      ShowAlertColorConfiguration { background: super::color::RosettaColor, text: super::color::RosettaColor, border: Option<super::color::RosettaColor> }
      ShowAlertIconDisplayInfo { icon: ShowAlertIcon, tint: super::color::RosettaColor }
      ShowAlert { alert_type: AlertType, text: No, trigger_delay_ms: Option<i32>, display_duration_ms: Option<i32>, client_event_info: Option<super::metadata::ClientEventInfo>, collapse_delay_ms: No,
        user_ids: Option<Vec<i64>>, rich_text: Option<super::richtext::RichText>, icon_display_info: Option<ShowAlertIconDisplayInfo>, color_config: ShowAlertColorConfiguration,
        display_location: ShowAlertDisplayLocation, navigation_metadata: No } }
    #[derive(Clone, Debug)] pub enum TimelineInstruction { AddEntries(AddEntries), ClearCache(ClearCache), Navigation(Navigation), ShowAlert(ShowAlert), ShowCover } }
  pub mod response { use super::No; en! { TimelineState { OK = 0 } }
    th! { ResponseObjects { feedback_actions: Option<super::BTreeMap<String, super::metadata::FeedbackAction>>, immediate_reactions: No } TimelineResponse { state: TimelineState, timeline: Timeline }
      Timeline { id: String, instructions: Vec<super::instruction::TimelineInstruction>, response_objects: Option<ResponseObjects>, metadata: Option<TimelineMetadata> }
      TimelineMetadata { title: No, scribe_config: Option<TimelineScribeConfig>, reader_mode_config: No, display_type_config: No }
      TimelineScribeConfig { page: Option<String>, section: No, entity_token: No } } }
  /// The bytes are the text that main.rs prints for a timeline.
  pub fn serialize_binary(t: &response::TimelineResponse) -> Result<Vec<u8>, String> {
    if crate::ext::world(|w| w.encodes) { Ok(crate::timeline_text(t).into_bytes()) } else { Err("encoder".into()) } }
}
'''

MAIN = r'''
#![allow(warnings)]
extern crate helper;
pub mod ext;
pub mod params;
pub mod ads { pub mod drops { #[derive(Debug, Default)] pub struct AdDrops; } }
pub mod models { pub mod query; pub mod candidate; pub mod engagement_signals; pub mod in_network_reply; pub mod fs_recipient; pub mod user_features; pub mod brand_safety; }
pub mod clients {
  pub mod gizmoduck_client { use crate::ext::{*, xai_core_entities::entities::SubscriptionLevel};
    #[derive(Clone, Default)] pub struct ViewerData { pub roles: Vec<String>, pub muted_keywords: Vec<String>, pub follower_count: Option<i64>, pub subscription_level: Option<SubscriptionLevel>,
      pub has_phone_number: bool, pub age_in_years: Option<i32>, pub created_at_msec: Option<i64>, pub allow_for_you_recommendations: Option<bool> }
    pub struct QueryFields; impl QueryFields { pub const ROLES: i32 = 0; pub const MUTE_SETTINGS: i32 = 1; pub const COUNTS: i32 = 2; pub const SAFETY: i32 = 3;
      pub const EXTENDED_PROFILE: i32 = 4; pub const ACCOUNT: i32 = 5; pub const DEVICES: i32 = 6; pub const EXTENDED_ACCOUNT: i32 = 7; }
    pub trait GizmoduckClient { fn get_viewer_data_with_fields<'a>(&'a self, id: u64, fields: &'a [i32]) -> Fut<'a, Result<ViewerData, String>>; }
    #[derive(Default)] pub struct MockGizmoduckClient; pub struct ProdGizmoduckClient;
    impl GizmoduckClient for MockGizmoduckClient { fn get_viewer_data_with_fields<'a>(&'a self, _: u64, _: &'a [i32]) -> Fut<'a, Result<ViewerData, String>> { clock::answer(world(|w| w.viewer.clone())) } } }
  pub mod resurrection_date_client { use crate::ext::*;
    RESURRECTION_FIELDS
    pub trait ResurrectionDateClient { fn fetch(&self, id: u64) -> Fut<'_, Result<Option<i64>, String>>; }
    pub struct MockResurrectionDateClient; pub struct ProdResurrectionDateClient;
    impl ResurrectionDateClient for MockResurrectionDateClient { fn fetch(&self, _: u64) -> Fut<'_, Result<Option<i64>, String>> { clock::answer(world(|w| w.revived.clone())) } } } }
pub mod candidate_pipeline { use crate::{ext::{*, xai_candidate_pipeline::{candidate_pipeline::*, pipeline_summary::PipelineTrace}, xai_home_mixer_proto::FeedItem}, models::{candidate::PostCandidate, query::*}};
  pub struct PhoenixXdsConfig; pub struct VmRankerXdsConfig;
  /// Records the query, then returns the configured candidates and the hydrated query.
  fn answer<C>(mut q: ScoredPostsQuery, selected: Vec<C>) -> (PipelineResult<ScoredPostsQuery, C>, Option<PipelineTrace>) { world(|w| {
    w.seen_query = Some(q.clone());
    (q.video_carousel, q.following_pagination_meta, q.served_post_score_infos) = Default::default(); // the copy above keeps its own cells
    q.under_the_hood_setting_enabled = w.setting; q.under_the_hood_trace_limited = w.limited;
    if let Some(v) = &w.carousel { q.video_carousel.set(v.clone()).unwrap() }
    if let Some((t, b)) = w.page { q.following_pagination_meta.set(FollowingPaginationMeta { response_truncated: t, bottom_tweet_id: b }).unwrap() }
    (PipelineResult { retrieved_candidates: vec![], filtered_candidates: vec![], selected_candidates: selected, query: std::sync::Arc::new(q) }, w.trace.clone()) }) }
  macro_rules! pipe { ($($m:ident $t:ident $c:ident $f:ident)*) => { $(pub mod $m { pub struct $t; } impl CandidatePipeline<ScoredPostsQuery, $c> for $m::$t {
    async fn execute_traced(&self, q: ScoredPostsQuery) -> (PipelineResult<ScoredPostsQuery, $c>, Option<PipelineTrace>) { let v = world(|w| w.$f.clone()); answer(q, v) } })* } }
  pipe! { for_you_candidate_pipeline ForYouCandidatePipeline FeedItem items following_candidate_pipeline FollowingCandidatePipeline FeedItem items
    ranked_following_candidate_pipeline RankedFollowingCandidatePipeline FeedItem items
    phoenix_candidate_pipeline PhoenixCandidatePipeline PostCandidate candidates phoenix_scores_pipeline PhoenixScoresPipeline PostCandidate candidates } }
pub mod side_effects { pub mod phoenix_request_cache_side_effect { use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
  pub fn served_post_score_infos(_: &ScoredPostsQuery, _: &[PostCandidate]) -> std::collections::HashMap<u64, crate::ext::xai_recsys_proto::ScoreInfo> { Default::default() } } }
pub mod scorers { pub mod value_model { use crate::{ext::xai_value_model::ValueModelWeights, models::{candidate::PostCandidate, query::ScoredPostsQuery}};
  pub fn weights_for(_: &ScoredPostsQuery) -> ValueModelWeights { Default::default() }
  pub fn weighted_score(_: &ScoredPostsQuery, _: &ValueModelWeights, _: &PostCandidate) -> f64 { unreachable!() } } }
pub mod sources { pub mod scored_posts_source;
  pub mod sid_source { use crate::models::query::ScoredPostsQuery; use crate::params::EnableSidSource; SID_ENABLED }
  pub mod jetfuel_direct_frame_source { use crate::ext::{*, xai_candidate_pipeline::component_library::clients::JetfuelView}; use crate::models::query::ScoredPostsQuery; FRAME_VIEW } }
pub mod util { pub mod candidates_util; pub mod conversation_grouping; pub mod feed_log; pub mod heads_card; pub mod string_case; pub mod under_the_hood; pub mod urt; pub mod video_carousel;
  pub mod retry { pub fn connect_with_retry() {} }
  pub mod shadow { pub fn is_shadow_traffic(_: &crate::ext::xai_feature_switches::Params, id: u64) -> bool { id % 2 == 1 } }
  pub mod strato_context { #[derive(Clone, Default)] pub struct StratoContext { pub ad_id: String, pub is_polling: bool, pub mobile_device_id: String }
    pub fn parse(m: &crate::ext::tonic::metadata::MetadataMap) -> Option<StratoContext> { m.0.clone() } }
  pub mod video_carousel_ctr_model { #[derive(Debug)] pub struct CtrModel; impl CtrModel { pub fn score(&self, _: f64, _: Option<&[f32]>) -> f64 { unreachable!() } } } }
pub mod server; pub mod for_you_server; pub mod following_feed_server; pub mod ranked_following_feed_server; pub mod phoenix_scores_server; pub mod scored_posts_server;

use ext::{*, xai_home_mixer_proto as pb, xai_urt_thrift as urt, tonic::{Request, Status}, xai_candidate_pipeline::{pipeline_summary as ps, source::Source}};
use pb::feed_item::Item; use models::{candidate::*, query::{ScoredPostsQuery, RequestType}, brand_safety::BrandSafetyVerdict};
use std::{collections::{HashMap, HashSet}, sync::Arc};

// Printing. Entry.lean's driver prints the same text.
trait P { fn p(&self) -> String; }
impl P for bool { fn p(&self) -> String { (*self as u8).to_string() } }
macro_rules! plain { ($($t:ty),*) => { $(impl P for $t { fn p(&self) -> String { self.to_string() } })* } } plain!(u8, u32, u64, usize, i16, i32, i64);
impl P for f64 { fn p(&self) -> String { self.to_bits().to_string() } }
impl P for f32 { fn p(&self) -> String { self.to_bits().to_string() } }
impl P for String { fn p(&self) -> String { format!("~{self}") } }
impl<T: P> P for Option<T> { fn p(&self) -> String { self.as_ref().map_or("-".into(), |x| format!("+{}", x.p())) } }
impl<T: P> P for [T] { fn p(&self) -> String { format!("[{}]", self.iter().map(P::p).collect::<Vec<_>>().join(",")) } }
impl<T: P> P for Vec<T> { fn p(&self) -> String { self[..].p() } }
impl<A: P, B: P> P for (A, B) { fn p(&self) -> String { format!("({},{})", self.0.p(), self.1.p()) } }
impl<K: P + Ord + Clone, V: P + Clone> P for HashMap<K, V> { fn p(&self) -> String { let mut v: Vec<_> = self.iter().map(|(k, v)| (k.clone(), v.clone())).collect(); v.sort_by(|a, b| a.0.cmp(&b.0)); v.p() } }
macro_rules! rec { ($($e:expr),* $(,)?) => { format!("({})", [$($e.p()),*].join(",")) } }
impl P for pb::Frame { fn p(&self) -> String { rec!(self.payload, self.height, self.is_dismissible, self.placement_id, self.route, self.occurrence, self.fetch_route) } }
impl P for pb::HeadContribution { fn p(&self) -> String { rec!(self.head, self.contribution, self.share) } }
impl P for pb::UnderTheHoodScores { fn p(&self) -> String { rec!(self.weighted_score, self.value_model, self.top_heads) } }
impl P for pb::ScoredPost { fn p(&self) -> String { rec!(self.tweet_id, self.author_id, self.retweeted_tweet_id, self.retweeted_user_id, self.in_reply_to_tweet_id, self.score, self.in_network,
  self.served_type, self.last_scored_timestamp_ms, self.prediction_request_id, self.ancestors, self.tombstone_ancestor_ids, self.ancestor_users, self.quoted_user_id, self.screen_names,
  self.visibility_reason.as_ref().map(|r| r.0), self.tweet_type_metrics.0, self.following_replied_user_ids, self.brand_safety_verdict, self.sfa_score, self.safety_label_types, self.tweet_text,
  self.predicted_dwell_sec, self.topic_feedback_topic, self.topic_feedback_topic_id, self.ai_trend_name, self.ai_trend_id, self.under_the_hood, self.nsfw_author_ads, self.supplementary_frame) } }
impl P for pb::FeedItem { fn p(&self) -> String { let s = match &self.item { Some(Item::Post(p)) => format!("post{}", p.p()),
  Some(Item::PushToHome(p)) => format!("push{}", rec!(p.tweet_id, p.in_reply_to_tweet_id, p.conversation_id)), Some(Item::Ad(a)) => format!("ad({})", a.entry.p()),
  Some(Item::WhoToFollow(w)) => format!("wtf({})", w.who_to_follow_response.is_some().p()), Some(Item::Prompt(m)) => format!("prompt{}", if m.kind == 0 { m.entry.p() } else { m.kind.p() }),
  Some(Item::Frame(f)) => format!("frame{}", f.p()), Some(Item::FeedSurvey(_)) => "survey".into(), Some(Item::VideoCarousel(c)) => format!("carousel{}", c.videos.p()), None => "unset".into() };
  format!("{}:{s}", self.position) } }
impl P for pb::PipelineComponentTrace { fn p(&self) -> String { rec!(self.name, self.offset_us, self.latency_us, self.input_count, self.candidate_count, self.kept_count, self.removed_count, self.filter_rate, self.code_url) } }
impl P for pb::PipelineStageTrace { fn p(&self) -> String { rec!(self.name, self.total_count, self.enabled_count, self.offset_us, self.latency_us, self.input_count, self.candidate_count, self.kept_count,
  self.removed_count, self.components, self.nested) } }
impl P for pb::PipelineTrace { fn p(&self) -> String { rec!(self.pipeline, self.latency_us, self.stages, self.code_url) } }
impl P for urt::cursor::UrtOrderedCursor { fn p(&self) -> String { rec!(self.initial_sort_index, self.id, self.cursor_type.map(|t| t.0), self.gap_boundary_id) } }

fn inner_frame(f: &Option<urt::frame::Frame>) -> String { f.as_ref().map(|f| Shown(rec!(f.payload, f.height, f.dismissible, f.placement_id))).p() }
struct Shown(String); impl P for Shown { fn p(&self) -> String { self.0.clone() } }
fn entry_text(e: &urt::entry::TimelineEntry) -> String {
  use urt::{entry::TimelineEntryContent as C, item::TimelineItemContent as I, timeline_module::ModuleDisplayType as D};
  let tweet = |i: &urt::item::TimelineItem| match &i.content { I::Tweet(t) => Some(t.clone()), _ => None };
  let (kind, tweets, all, frame, cursor) = match &e.content {
    C::Item(i) => match &i.content { I::Tweet(t) => ("post", vec![t.id], vec![], inner_frame(&t.supplementary_frame), None), I::Frame(f) => ("frame", vec![], vec![], inner_frame(&Some(f.clone())), None),
      I::Prompt(_) => ("survey", vec![], vec![], "-".into(), None), I::Stub(k) => (*k, vec![], vec![], "-".into(), None), I::User(_) => unreachable!() },
    C::Operation(urt::operation::TimelineOperation::Cursor(c)) => { let v = urt::cursor_utils::decode_ordered_cursor(&c.value).unwrap().unwrap(); assert_eq!(v.cursor_type, Some(c.cursor_type)); ("cursor", vec![], vec![], "-".into(), Some(v)) }
    C::TimelineModule(m) => { let ts: Vec<_> = m.items.iter().filter_map(|i| tweet(&i.item)).collect(); let ids: Vec<i64> = ts.iter().map(|t| t.id).collect();
      let all = m.metadata.as_ref().and_then(|m| m.conversation_metadata.as_ref()).and_then(|c| c.all_tweet_ids.clone()).unwrap_or_default();
      let last = ts.last().map_or("-".into(), |t| inner_frame(&t.supplementary_frame));
      for t in &ts { assert!(t.supplementary_frame.is_none() || Some(&t.id) == ids.last()) }
      let kind = if e.entry_id.starts_with("push-to-home-") { "pushToHome" } else if m.items.iter().any(|i| matches!(i.item.content, I::User(_))) { "whoToFollow" }
        else if m.display_type == D::VERTICAL_CONVERSATION { "conversation" } else if m.display_type == D::COMPACT_CAROUSEL { "carousel" } else { "?" };
      (kind, ids, all, last, None) } };
  rec!(e.entry_id, Shown(kind.into()), e.sort_index, tweets, all, Shown(frame), cursor)
}
pub fn timeline_text(t: &urt::response::TimelineResponse) -> String { use urt::instruction::TimelineInstruction as T;
  assert_eq!(t.timeline.metadata.as_ref().unwrap().scribe_config.as_ref().unwrap().page.as_ref(), Some(&t.timeline.id));
  let mut out = vec![t.timeline.id.p()];
  for i in &t.timeline.instructions { out.push(match i { T::ClearCache(_) => "clear".into(), T::Navigation(n) => { assert_eq!((n.start_at_top, n.get_newer), (Some(true), None)); "top".into() }
    T::ShowAlert(a) => format!("pill{}", rec!(a.trigger_delay_ms.unwrap(), a.user_ids)), T::ShowCover => "cover".into(),
    T::AddEntries(a) => format!("entries[{}]", a.entries.iter().map(entry_text).collect::<Vec<_>>().join(",")) }) }
  out.join(" ") }

fn query_text(q: &ScoredPostsQuery) -> String {
  let now = models::query::current_time_ms(); let i = q.fs_recipient_inputs.as_ref().unwrap(); let d = &q.device_state;
  assert!((now - q.request_time_ms).abs() < 3_600_000 && (now - i.now_ms).abs() < 3_600_000 && q.decider.is_some());
  let g = &q.params; use params::*;
  let switches = [g.get(EnableUnderTheHood), g.get(EnableUnderTheHoodFrame), g.get(EnableUnderTheHoodSetting), g.get(EnablePostHeadsCard), g.get(EnableRanking), g.get(EnableExactPostHeads),
    g.get(EnablePostHeadsSupplementaryFrame), g.get(EnableEntryIdRandomHash)];
  // Everything that Entry.lean's Query leaves out must still have its default value.
  let rest = ScoredPostsQuery { user_id: 0, client_app_id: 0, country_code: String::new(), language_code: String::new(), seen_ids: vec![], served_ids: vec![], in_network_only: false,
    request_type: RequestType::ForYou, is_bottom_request: false, is_top_request: false, user_features: Default::default(), user_roles: vec![], params: Default::default(), decider: None, request_id: 0,
    prediction_id: 0, request_time_ms: 0, return_backbone_scores: false, is_debug_request: false, topic_ids: vec![], excluded_topic_ids: vec![], exclude_videos: false, ip_address: String::new(),
    user_agent: String::new(), time_zone: Default::default(), time_zone_name: String::new(), device_network_type: Default::default(), client_version: String::new(), device_id: String::new(),
    mobile_device_id: String::new(), mobile_device_ad_id: String::new(), device_state: Default::default(), dsp_client_context: None, user_age_in_years: None, user_created_at_msec: None,
    resurrection_time_ms: None, fs_recipient_inputs: None, subscription_level: None, is_shadow_traffic: false, is_under_the_hood_request: false, is_preview: false, is_polling: false, cursor: None,
    request_context: String::new(), push_to_home_post_id: None, seed_candidate_post_ids: vec![], ..q.clone() };
  assert_eq!(format!("{rest:?}"), format!("{:?}", ScoredPostsQuery::default()));
  let f = &q.user_features; assert_eq!(*f, models::user_features::UserFeatures { muted_keywords: f.muted_keywords.clone(), follower_count: f.follower_count, ..Default::default() });
  rec!(q.user_id, q.client_app_id, q.country_code, q.language_code, q.seen_ids, q.served_ids, q.in_network_only, q.request_type.to_string(), q.is_bottom_request, q.is_top_request, f.muted_keywords,
    f.follower_count, q.user_roles, switches, q.request_id, q.prediction_id, q.return_backbone_scores, q.is_debug_request, q.topic_ids, q.excluded_topic_ids, q.exclude_videos, q.ip_address, q.user_agent,
    q.time_zone.0, q.time_zone_name, q.device_network_type.0, q.client_version, q.device_id, q.mobile_device_id, q.mobile_device_ad_id,
    Shown(rec!(d.battery_level, d.is_charging, d.brightness_level, d.video_muted, d.volume_level, d.audio_route, d.curr_session_time, d.curr_session_depth, d.prev_session_gap)),
    q.dsp_client_context.map(|c| c.0), q.user_age_in_years, q.user_created_at_msec, q.resurrection_time_ms,
    Shown(rec!(i.user_id, i.country_code, i.language_code, i.client_app_id, i.client_version, i.user_roles, i.datacenter, i.has_phone_number, i.subscription_level.map(|l| l.0), i.follower_count,
      i.resurrection_time_ms, i.product, i.fs_overrides)),
    q.subscription_level.map(|l| l.0), q.is_shadow_traffic, q.is_under_the_hood_request, q.is_preview, q.is_polling, q.cursor, q.request_context, q.push_to_home_post_id, q.seed_candidate_post_ids)
}

// Reading.
struct R<'a>(std::str::SplitAsciiWhitespace<'a>);
impl R<'_> {
  fn t(&mut self) -> String { self.0.next().expect("token").to_string() }
  fn n(&mut self) -> u64 { self.t().parse().unwrap() }
  fn i(&mut self) -> i64 { self.t().parse().unwrap() }
  fn b(&mut self) -> bool { self.n() == 1 }
  fn f(&mut self) -> f64 { f64::from_bits(self.n()) }
  fn s(&mut self) -> String { self.t()[1..].to_string() }
  fn o<T>(&mut self, f: impl Fn(&mut Self) -> T) -> Option<T> { if self.t() == "-" { None } else { Some(f(self)) } }
  fn l<T>(&mut self, f: impl Fn(&mut Self) -> T) -> Vec<T> { (0..self.n()).map(|_| f(self)).collect() }
  fn name(&mut self) -> &'static str { Box::leak(self.s().into_boxed_str()) }
  fn reply<T>(&mut self, f: impl Fn(&mut Self) -> T) -> Reply<T> { if self.t() == "h" { Reply { hangs: true, ms: 0, value: None } } else { Reply { hangs: false, ms: self.n(), value: self.o(f) } } }
  fn heads(&mut self) -> Vec<(String, f64, f64)> { self.l(|r| (r.s(), r.f(), r.f())) }
  fn frame(&mut self) -> pb::Frame { pb::Frame { payload: self.s(), height: self.i() as i32, is_dismissible: self.b(), placement_id: self.i(), route: self.s(), occurrence: self.n() as u32, fetch_route: self.s() } }
  fn post(&mut self) -> pb::ScoredPost { pb::ScoredPost { tweet_id: self.n(), author_id: self.n(), retweeted_tweet_id: self.n(), retweeted_user_id: self.n(), in_reply_to_tweet_id: self.n(),
    score: f32::from_bits(self.n() as u32), served_type: self.i() as i32, ancestors: self.l(R::n), tombstone_ancestor_ids: self.l(R::n), following_replied_user_ids: self.l(R::n),
    under_the_hood: self.o(|r| pb::UnderTheHoodScores { weighted_score: r.o(R::f), value_model: r.s(), top_heads: r.heads().into_iter().map(|(head, contribution, share)| pb::HeadContribution { head, contribution, share }).collect() }),
    supplementary_frame: self.o(R::frame), ..Default::default() } }
  fn item(&mut self) -> pb::FeedItem { let position = self.i() as i32; let item = match self.t().as_str() { "post" => Some(Item::Post(self.post())),
    "push" => Some(Item::PushToHome(pb::PushToHomePost { tweet_id: self.n(), in_reply_to_tweet_id: self.n(), conversation_id: self.n(), facepile_user_ids: vec![5], served_type: 0 })),
    "ad" => Some(Item::Ad(xai_recsys_proto::AdIndexInfo { entry: self.s() })),
    "wtf" => Some(Item::WhoToFollow(pb::WhoToFollowModule { who_to_follow_response: self.b().then(|| xai_account_recommendations_mixer_proto::WhoToFollowResponse { user_recommendations: vec![Default::default()], ..Default::default() }) })),
    "prompt" => Some(Item::Prompt(pb::PromptModule { kind: self.n(), entry: self.s() })), "frame" => Some(Item::Frame(self.frame())), "survey" => Some(Item::FeedSurvey(Default::default())),
    "carousel" => Some(Item::VideoCarousel(pb::VideoCarouselModule { videos: self.l(R::post) })), "unset" => None, x => panic!("{x}") }; pb::FeedItem { position, item } }
  fn candidate(&mut self) -> PostCandidate { let mut c = PostCandidate { tweet_id: self.n(), author_id: self.n(), retweeted_tweet_id: self.o(R::n), retweeted_user_id: self.o(R::n), in_reply_to_tweet_id: self.o(R::n),
    score: self.o(R::f), in_network: self.o(R::b), served_type: self.o(|r| pb::ServedType::try_from(r.i() as i32).unwrap()), last_scored_at_ms: self.o(R::n), prediction_request_id: self.o(R::n),
    ancestors: self.l(R::n), tombstone_ancestor_ids: self.l(R::n), ancestor_users: self.l(R::n), quoted_tweet_id: self.o(R::n), quoted_user_id: self.o(R::n), author_screen_name: self.o(R::s),
    retweeted_screen_name: self.o(R::s), visibility_reason: self.o(|r| xai_visibility_filtering::models::FilteredReason(r.n())), tweet_type_metrics: self.o(|r| r.l(|r| r.n() as u8)),
    following_replied_user_ids: self.l(R::n), brand_safety_verdict: self.o(|r| { use BrandSafetyVerdict::*; [Unspecified, Safe, LowRisk, MediumRisk, HighRisk][r.n() as usize] }), sfa_score: self.o(R::f),
    safety_labels: self.l(|r| SafetyLabelInfo { label_type: xai_x_thrift::tweet_safety_label::SafetyLabelType(r.i()), description: None, source: None }), tweet_text: self.s(), ..Default::default() };
    c.phoenix_scores.dwell_time = self.o(R::f); c.topic_feedback_topic = self.o(R::s); c.topic_feedback_topic_id = self.o(R::s); c.ai_trend_name = self.o(R::s); c.ai_trend_id = self.o(R::s);
    c.weighted_score = self.o(R::f); c.top_heads = self.heads(); c.nsfw_author_ads = self.o(R::b); c.min_video_duration_ms = self.o(|r| r.i() as i32); c.quoted_video_duration_ms = self.o(|r| r.i() as i32);
    c.retrieval_sources = self.l(|r| RetrievalSource::from_served_type(pb::ServedType::try_from(r.i() as i32).unwrap())); c.carousel_only = self.b(); c.has_video = self.o(R::b); c.media_count = self.o(|r| r.i() as i32);
    c.phoenix_scores.video_open_score = self.o(R::f); c.video_aspect_ratio = [None, Some(0.5), Some(1.0), Some(f32::NAN), Some(0.99999994)][self.n() as usize]; c.video_media_id = self.o(R::n);
    let h = self.l(R::s); c.video_md5_hashes = if h.is_empty() { None } else { Some(h) }; c.semantic_ids = self.o(|r| r.l(|r| r.i() as i32)); c.video_embedding = self.o(|r| r.l(|r| r.n() as f32)); c }
  fn trace(&mut self) -> ps::PipelineTrace { ps::PipelineTrace { pipeline: self.name(), type_name: self.name(), latency_us: self.n(), stages: self.l(R::stage) } }
  fn stage(&mut self) -> ps::StageTrace { let u = |r: &mut R| r.n() as usize; ps::StageTrace { name: self.name(), total: u(self), enabled: u(self), offset_us: self.n(), latency_us: self.o(R::n), size: self.o(u), kept: self.o(u), removed: self.o(u),
    components: self.l(|r| ps::ComponentTrace { name: r.name(), type_name: r.name(), offset_us: r.n(), latency_us: r.n(), input_count: r.o(u), fetched: r.o(u), kept: r.o(u), removed: r.o(u), errors: None }), nested: self.l(R::trace) } }
  fn query(&mut self) -> pb::ScoredPostsQuery { pb::ScoredPostsQuery { viewer_id: self.n(), client_app_id: self.i() as i32, country_code: self.s(), language_code: self.s(), seen_ids: self.l(R::n), served_ids: self.l(R::n),
    in_network_only: self.b(), is_bottom_request: self.b(), topic_ids: self.l(R::i), excluded_topic_ids: self.l(R::i), exclude_videos: self.b(), request_id: self.n(), is_preview: self.b(), push_to_home_post_id: self.n(),
    is_under_the_hood_request: self.b(), is_polling: self.b(), cursor: self.s(), request_context: self.s(), device_status: self.o(|r| pb::DeviceStatus { battery_level: r.o(R::f), is_charging: r.o(R::b),
      brightness_level: r.o(R::f), video_muted: r.o(R::b), volume_level: r.o(R::f), audio_route: r.o(R::s), curr_session_time: r.o(R::n), curr_session_depth: r.o(R::n), prev_session_gap: r.o(R::n), time_zone: r.s(),
      device_network_type: r.s(), ip_address: r.s(), user_agent: r.s(), client_version: r.s(), device_id: r.s(), mobile_device_id: r.s(), mobile_device_ad_id: r.s() }), dsp_client_context: self.o(|r| xai_recsys_proto::DspClientContext(r.n())) } }
}

fn failure(s: Status) -> String { format!("error {:?} {}", s.0, s.1) }
fn serve(r: &mut R) -> String {
  use clients::gizmoduck_client::ViewerData;
  let (endpoint, tick) = (r.n(), r.n());
  let pairs = |r: &mut R| r.l(|r| (r.s(), r.s()));
  let mut w = World { prediction_id: r.n(), now_id: r.i(), encodes: r.b(), switches: pairs(r), ..Default::default() };
  let query = r.o(R::query); let o: HashMap<String, String> = pairs(r).into_iter().collect();
  let strato = r.o(|r| util::strato_context::StratoContext { ad_id: r.s(), is_polling: r.b(), mobile_device_id: r.s() }); let seeds = r.l(R::n);
  w.viewer = r.reply(|r| ViewerData { roles: r.l(R::s), muted_keywords: r.l(R::s), follower_count: r.o(R::i), subscription_level: r.o(|r| xai_core_entities::entities::SubscriptionLevel(r.n())), has_phone_number: r.b(),
    age_in_years: r.o(|r| r.i() as i32), created_at_msec: r.o(R::i), allow_for_you_recommendations: r.o(R::b) });
  w.revived = r.reply(|r| r.o(R::i)); w.trace_reply = r.reply(|r| r.o(R::s)); w.cards = r.l(|r| (r.n(), r.reply(|r| r.o(R::s)))).into_iter().collect();
  w.setting = r.b(); w.limited = r.b(); w.items = r.l(R::item); w.candidates = r.l(R::candidate); w.carousel = r.o(|r| r.l(R::candidate)); w.trace = r.o(R::trace); w.page = r.o(|r| (r.b(), r.o(R::n)));
  world(|x| *x = w);
  use pb::{scored_posts_service_server::*, for_you_feed_service_server::*, ranked_following_feed_service_server::*, following_feed_service_server::*, phoenix_scores_service_server::*};
  let b = server::QueryBuilder::mock();
  let scored = Arc::new(scored_posts_server::ScoredPostsServer::new(b.clone(), Arc::new(candidate_pipeline::phoenix_candidate_pipeline::PhoenixCandidatePipeline)));
  let for_you = for_you_server::ForYouFeedServer::new(b.clone(), candidate_pipeline::for_you_candidate_pipeline::ForYouCandidatePipeline, Arc::new(xai_candidate_pipeline::component_library::clients::ProdJetfuelClient));
  let ranked = ranked_following_feed_server::RankedFollowingFeedServer::new(b.clone(), candidate_pipeline::ranked_following_candidate_pipeline::RankedFollowingCandidatePipeline);
  let following = following_feed_server::FollowingFeedServer::new(b.clone(), candidate_pipeline::following_candidate_pipeline::FollowingCandidatePipeline);
  let phoenix = phoenix_scores_server::PhoenixScoresServer::new(Arc::new(candidate_pipeline::phoenix_scores_pipeline::PhoenixScoresPipeline), b);
  macro_rules! call { ($s:ident $t:ident $f:ident $q:expr, $x:ident => $out:expr) => { clock::run(tick, async { match $t::$f(&*$s, Request { meta: tonic::metadata::MetadataMap(strato), body: $q }).await { Ok(tonic::Response($x)) => $out, Err(e) => failure(e) } }) } }
  let (for_you, ranked, following, phoenix) = (&for_you, &ranked, &following, &phoenix);
  let text = |u: bytes::Bytes| String::from_utf8(u.0).unwrap(); let scores = |v: Vec<pb::PhoenixScore>| v.iter().map(|s| rec!(s.tweet_id, s.score, s.author_id)).collect::<Vec<_>>().join(",");
  let out = match endpoint {
    0 => call!(scored ScoredPostsService get_scored_posts query.unwrap_or_default(), x => format!("{} -", x.scored_posts.p())),
    1 => call!(scored ScoredPostsService get_debug_scored_posts pb::DebugScoredPostsQuery { query, feature_switch_overrides: o }, x => format!("{} {}", x.scored_posts.p(), x.pipeline_trace.p())),
    2 => call!(for_you ForYouFeedService get_for_you_feed pb::ForYouFeedQuery { query }, x => format!("{} {}", x.items.p(), x.pipeline_trace.p())),
    3 => call!(for_you ForYouFeedService get_for_you_feed_urt pb::ForYouFeedQuery { query }, x => text(x.urt)),
    4 => call!(for_you ForYouFeedService get_debug_for_you_feed pb::DebugForYouFeedQuery { query, feature_switch_overrides: o }, x => format!("{} {}", x.items.p(), x.pipeline_trace.p())),
    5 => call!(for_you ForYouFeedService get_debug_for_you_feed_urt pb::DebugForYouFeedQuery { query, feature_switch_overrides: o }, x => text(x.urt)),
    6 => call!(ranked RankedFollowingFeedService get_ranked_following_feed_urt pb::RankedFollowingFeedQuery { query }, x => text(x.urt)),
    7 => call!(ranked RankedFollowingFeedService get_debug_ranked_following_feed pb::DebugRankedFollowingFeedQuery { query, feature_switch_overrides: o }, x => x.items.p()),
    8 => call!(following FollowingFeedService get_following_feed_urt pb::FollowingFeedQuery { query }, x => text(x.urt)),
    9 => call!(following FollowingFeedService get_debug_following_feed pb::DebugFollowingFeedQuery { query, feature_switch_overrides: o }, x => x.items.p()),
    10 => call!(phoenix PhoenixScoresService get_phoenix_scores pb::PhoenixScoresQuery { query, candidate_tweet_ids: seeds }, x => scores(x.scores)),
    11 => call!(phoenix PhoenixScoresService get_debug_phoenix_scores pb::DebugPhoenixScoresQuery { query: Some(pb::PhoenixScoresQuery { query, candidate_tweet_ids: seeds }), feature_switch_overrides: o }, x => scores(x.scores)),
    _ => unreachable!() };
  let seen = world(|w| w.seen_query.take());
  // The source that feeds ranked posts into the For You and Ranked Following pipelines.
  let source = match &seen { Some(q) if endpoint < 2 => clock::run(tick, sources::scored_posts_source::ScoredPostsSource { scored_posts_server: scored }.source(q)).unwrap().unwrap().p(), _ => "none".into() };
  format!("{} | {} | {source}", seen.as_ref().map_or("none".into(), query_text), out.unwrap_or("hangs".into()))
}
fn ids(v: &[PostCandidate]) -> Vec<u64> { v.iter().map(|c| c.tweet_id).collect() }
fn with(pairs: Vec<(&'static str, String)>) -> ScoredPostsQuery { ScoredPostsQuery { params: xai_feature_switches::Params(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect()), ..Default::default() } }
fn key<Q: xai_feature_switches::Param>(_: Q) -> &'static str { Q::KEY }
fn main() {
  use util::{candidates_util as cu, video_carousel as vc}; use params::*;
  for line in std::io::stdin().lines() { let line = line.unwrap(); let mut toks = R(line.split_ascii_whitespace()); let r = &mut toks;
    let out = match r.t().as_str() {
      "serve" => serve(r),
      "group" => { let items = r.l(R::item); let (a, b) = util::conversation_grouping::select_conversation_modules(items); format!("{} {}", a.p(), b.p()) }
      "narrow" => { let (a, b) = (r.f(), r.f()); let (x, y) = (a as f32, b as f32); let c = |o: Option<std::cmp::Ordering>| o.map_or("none".into(), |o| (o as i8 as i64).p());
        format!("{} {} {} {}", if x.is_nan() { "nan".into() } else { x.p() }, if y.is_nan() { "nan".into() } else { y.p() }, c(a.partial_cmp(&b)), c(x.partial_cmp(&y))) }
      "util" => { let c = r.candidate(); let mut q = ScoredPostsQuery::default(); q.user_features.follower_count = r.o(R::i); let (ms, checks, moe, popular, sid) = (r.i() as i32, r.b(), r.b(), r.b(), r.b()); let seen: HashSet<u64> = r.l(R::n).into_iter().collect();
        assert_eq!(cu::get_related_post_ids(&c), cu::related_post_ids_iter(&c).collect::<Vec<_>>());
        assert_eq!(cu::vqv_weight(&q, &c, ms, 2.5) == 2.5, cu::vqv_eligible(&q, &c, ms)); assert_eq!(cu::quoted_vqv_weight(&c, ms, 2.5, checks) == 2.5, cu::quoted_vqv_eligible(&c, ms, checks));
        let p = with(vec![(key(EnableVideoCarouselMoeOnly), moe.to_string()), (key(EnableVideoCarouselPopularOnly), popular.to_string()), (key(EnableSidSource), sid.to_string())]);
        rec!(cu::get_related_post_ids(&c), cu::vqv_eligible(&q, &c, ms), cu::quoted_vqv_eligible(&c, ms, checks), vc::is_carousel_video(&c), vc::is_carousel_only(&c, moe), vc::allowed_source(&p)(&c), vc::was_seen(&seen, &c),
          c.get_original_tweet_id(), c.get_original_author_id()) }
      "carousel" => { let (feed, pool) = (r.l(R::candidate), r.l(R::candidate)); let (author, levels, near, open, weighted, count) = (r.b(), r.n() as usize, r.o(R::f), r.f(), r.f(), r.n() as usize); let seen: HashSet<u64> = r.l(R::n).into_iter().collect();
        let zero = |k| (k, "0".to_string());
        let q = with(vec![(key(VideoCarouselVideoOpenWeight), open.to_string()), (key(VideoCarouselWeightedScoreWeight), weighted.to_string()), zero(key(VideoCarouselImmersiveVqvWeight)), zero(key(VideoCarouselNotInterestedWeight)),
          zero(key(VideoCarouselOpenTimesImmersiveDwellWeight)), zero(key(VideoCarouselValueModelWeight)), zero(key(VideoCarouselVideoContinuationWeight))]);
        let s = vc::CarouselScoring::from_query(&q); let top = vc::top_videos_by_carousel_score(&pool, count, &s, &seen); assert!(top.iter().all(|c| c.video_carousel_extra));
        let picked = vc::select_videos(&pool, &feed, &s, author, levels, near);
        rec!(ids(&picked), ids(&top), feed.iter().map(|c| vc::shows_carousel_video(c, &pool)).collect::<Vec<_>>()) }
      x => panic!("{x}") };
    assert!(r.0.next().is_none(), "unread tokens"); println!("{out}"); }
}
'''

DRIVER = r'''import Entry
open ForYou.Entry
-- Reads the cases that main.rs reads and prints what Entry.lean says about them.

class P (α : Type) where p : α → String
export P (p)
instance : P Nat := ⟨toString⟩
instance : P Int := ⟨toString⟩
instance : P Bool := ⟨fun b => if b then "1" else "0"⟩
instance : P String := ⟨("~" ++ ·)⟩
instance {α} [P α] : P (Option α) := ⟨fun | none => "-" | some a => "+" ++ p a⟩
instance {α} [P α] : P (List α) := ⟨fun l => "[" ++ ",".intercalate (l.map p) ++ "]"⟩
def rec' (l : List String) : String := "(" ++ ",".intercalate l ++ ")"
instance {α β} [P α] [P β] : P (α × β) := ⟨fun x => rec' [p x.1, p x.2]⟩
instance : P Frame := ⟨fun f => rec' [p f.payload, p f.height, p f.dismissible, p f.placementId, p f.route, p f.occurrence, p f.fetchRoute]⟩
instance : P Head := ⟨fun h => rec' [p h.name, p h.contribution, p h.share]⟩
instance : P HeadScores := ⟨fun s => rec' [p s.weightedScore, p s.valueModel, p s.topHeads]⟩
def byKey (l : List (Nat × String)) := l.mergeSort (·.1 ≤ ·.1)
instance : P Post := ⟨fun x => rec' [p x.tweetId, p x.authorId, p x.retweetedTweetId, p x.retweetedUserId, p x.inReplyToTweetId, p x.score, p x.inNetwork,
  p x.servedType, p x.lastScoredMs, p x.predictionRequestId, p x.ancestors, p x.tombstoneAncestorIds, p x.ancestorUsers, p x.quotedUserId, p (byKey x.screenNames),
  p x.visibilityReason, p x.tweetTypeMetrics, p x.followingRepliedUserIds, p x.brandSafetyVerdict, p x.sfaScore, p x.safetyLabelTypes, p x.tweetText,
  p x.predictedDwellSec, p x.topicFeedbackTopic, p x.topicFeedbackTopicId, p x.aiTrendName, p x.aiTrendId, p x.underTheHood, p x.nsfwAuthorAds, p x.supplementaryFrame]⟩
instance : P FeedItem := ⟨fun x => toString x.position ++ ":" ++ match x.item with
  | .post q => "post" ++ p q
  | .pushToHome q => "push" ++ rec' [p q.tweetId, p q.inReplyToTweetId, p q.conversationId]
  | .ad e => s!"ad({p e})"
  | .whoToFollow b => s!"wtf({p b})"
  | .prompt (.entry e) => "prompt" ++ p e
  | .prompt .cover => "prompt1"
  | .prompt .invalid => "prompt2"
  | .frame f => "frame" ++ p f
  | .survey => "survey"
  | .carousel vs => "carousel" ++ p vs
  | .unset => "unset"⟩
def rate (x : Nat × Nat) : Nat := if x.2 = 0 then 0 else (Float32.ofNat x.1 / Float32.ofNat x.2).toBits.toNat
instance : P WireComponent := ⟨fun c => rec' [p c.name, p c.offsetUs, p c.latencyUs, p c.input, p c.candidates, p c.kept, p c.removed, p (c.filterRate.map rate), p c.codeUrl]⟩
mutual
partial def showTrace : WireTrace → String
  | .mk pipeline latency stages url => rec' [p pipeline, p latency, "[" ++ ",".intercalate (stages.map showStage) ++ "]", p url]
partial def showStage : WireStage → String
  | .mk name total enabled offset latency input candidates kept removed components nested => rec' [p name, p total, p enabled, p offset, p latency, p input, p candidates, p kept, p removed,
      p components, "[" ++ ",".intercalate (nested.map showTrace) ++ "]"]
end
instance : P WireTrace := ⟨showTrace⟩
def cursorCode : CursorType → Nat | .top => 0 | .bottom => 1 | .gap => 2 | .other => 3
instance : P Cursor := ⟨fun c => rec' [p c.initialSortIndex, p c.id, p (c.cursorType.map cursorCode), p c.gapBoundaryId]⟩
def kindName : Kind → String
  | .post => "post" | .conversation => "conversation" | .pushToHome => "pushToHome" | .ad => "ad" | .whoToFollow => "whoToFollow" | .prompt => "prompt" | .frame => "frame"
  | .survey => "survey" | .carousel => "carousel" | .cursor => "cursor"
def innerFrame : Option Frame → String
  | none => "-"
  | some f => "+" ++ rec' [p f.payload, p f.height, p f.dismissible, p f.placementId]
instance : P Entry := ⟨fun e => rec' [p e.id, kindName e.kind, p e.sortIndex, p e.tweets, p e.conversation, innerFrame e.frame, p e.cursor]⟩
instance : P Timeline := ⟨fun t => " ".intercalate (p t.page :: t.instructions.map (fun
  | .clearCache => "clear" | .navigateToTop => "top" | .cover => "cover" | .newPostsPill d u => "pill" ++ rec' [p d, p u]) ++ ["entries" ++ p t.entries])⟩
def switchBits (s : Switches) : List Bool := [s.underTheHood, s.underTheHoodFrame, s.underTheHoodSetting, s.postHeadsCard, s.ranking, s.exactPostHeads, s.supplementaryFrame, s.entryIdRandomHash]
def uniq (l : List (String × String)) : List (String × String) := l.mergeSort (·.1 ≤ ·.1)
instance : P Query := ⟨fun q => let d := q.deviceState; let i := q.switchInputs
  rec' [p q.userId, p q.clientAppId, p q.countryCode, p q.languageCode, p q.seenIds, p q.servedIds, p q.inNetworkOnly, p q.requestType.product, p q.isBottomRequest, p q.isTopRequest, p q.mutedKeywords,
    p q.followerCount, p q.userRoles, p (switchBits q.switches), p q.requestId, p q.predictionId, p q.returnBackboneScores, p q.isDebugRequest, p q.topicIds, p q.excludedTopicIds, p q.excludeVideos,
    p q.ipAddress, p q.userAgent, p q.timeZone, p q.timeZoneName, p q.networkType, p q.clientVersion, p q.deviceId, p q.mobileDeviceId, p q.mobileDeviceAdId,
    rec' [p d.batteryLevel, p d.isCharging, p d.brightnessLevel, p d.videoMuted, p d.volumeLevel, p d.audioRoute, p d.currSessionTime, p d.currSessionDepth, p d.prevSessionGap],
    p q.dspClientContext, p q.ageInYears, p q.createdAtMsec, p q.resurrectionTimeMs,
    rec' [p i.userId, p i.countryCode, p i.languageCode, p i.clientAppId, p i.clientVersion, p i.userRoles, p i.datacenter, p i.hasPhoneNumber, p i.subscriptionLevel, p i.followerCount,
      p i.resurrectionTimeMs, p i.product, p (uniq i.overrides)],
    p q.subscriptionLevel, p q.isShadowTraffic, p q.isUnderTheHoodRequest, p q.isPreview, p q.isPolling, p q.cursor, p q.requestContext, p q.pushToHomePostId, p q.seedCandidatePostIds]⟩

abbrev R := StateM (Array String × Nat)
def t : R String := modifyGet fun (a, i) => (a[i]!, (a, i + 1))
def n : R Nat := return (← t).toNat!
def z : R Int := return (← t).toInt!
def b : R Bool := return (← n) == 1
def s : R String := return ((← t).drop 1).toString
def o {α} (f : R α) : R (Option α) := do if (← t) == "-" then return none else return some (← f)
def l {α} (f : R α) : R (List α) := do (List.replicate (← n) ()).mapM fun _ => f
def both' {α β} (f : R α) (g : R β) : R (α × β) := do let x ← f; let y ← g; return (x, y)
def remote {α} (f : R α) : R (Remote α) := do if (← t) == "h" then return .hangs else let ms ← n; return .returns ms (← o f)
def heads : R (List Head) := l do return { name := ← s, contribution := ← n, share := ← n }
def frame : R Frame := do return { payload := ← s, height := ← z, dismissible := ← b, placementId := ← z, route := ← s, occurrence := ← n, fetchRoute := ← s }
def post : R Post := do return {
  tweetId := ← n, authorId := ← n, retweetedTweetId := ← n, retweetedUserId := ← n, inReplyToTweetId := ← n, score := ← n, servedType := ← z, ancestors := ← l n,
  tombstoneAncestorIds := ← l n, followingRepliedUserIds := ← l n, underTheHood := ← o (do return { weightedScore := ← o n, valueModel := ← s, topHeads := ← heads }), supplementaryFrame := ← o frame }
def itemBody : R Item := do
  match ← t with
  | "post" => return .post (← post)
  | "push" => return .pushToHome { tweetId := ← n, inReplyToTweetId := ← n, conversationId := ← n }
  | "ad" => return .ad (← s)
  | "wtf" => return .whoToFollow (← b)
  | "prompt" =>
    let k ← n
    let e ← s
    return .prompt (if k = 0 then .entry e else if k = 1 then .cover else .invalid)
  | "frame" => return .frame (← frame)
  | "survey" => return .survey
  | "carousel" => return .carousel (← l post)
  | _ => return .unset
def item : R FeedItem := do return { position := ← z, item := ← itemBody }
def source : R Source := do return match ← n with | 1 => .popularVideo | 2 => .moe | _ => .other
def candidate : R Candidate := do return {
  tweetId := ← n, authorId := ← n, retweetedTweetId := ← o n, retweetedUserId := ← o n, inReplyToTweetId := ← o n, score := ← o n, inNetwork := ← o b, servedType := ← o z,
  lastScoredAtMs := ← o n, predictionRequestId := ← o n, ancestors := ← l n, tombstoneAncestorIds := ← l n, ancestorUsers := ← l n, quotedTweetId := ← o n, quotedUserId := ← o n, authorScreenName := ← o s,
  retweetedScreenName := ← o s, visibilityReason := ← o n, tweetTypeMetrics := ← o (l n), followingRepliedUserIds := ← l n, brandSafetyVerdict := ← o z, sfaScore := ← o n, safetyLabels := ← l z, tweetText := ← s,
  dwellTime := ← o n, topicFeedbackTopic := ← o s, topicFeedbackTopicId := ← o s, aiTrendName := ← o s, aiTrendId := ← o s, weightedScore := ← o n, topHeads := ← heads, nsfwAuthorAds := ← o b,
  minVideoDurationMs := ← o z, quotedVideoDurationMs := ← o z, retrievalSources := ← l source, carouselOnly := ← b, hasVideo := ← o b, mediaCount := ← o z, videoOpenScore := ← o n,
  vertical := ← (do let r ← n; return r == 1 || r == 4), videoMediaId := ← o n, videoMd5Hashes := ← l s, semanticIds := ← o (l z), videoEmbedding := ← o (l n) }
def component : R Component := do return { name := ← s, typeName := ← s, offsetUs := ← n, latencyUs := ← n, input := ← o n, fetched := ← o n, kept := ← o n, removed := ← o n }
instance : Inhabited Trace := ⟨.mk "" "" 0 []⟩
instance : Inhabited Stage := ⟨.mk "" 0 0 0 none none none none [] []⟩
mutual
partial def trace : R Trace := do return .mk (← s) (← s) (← n) (← l stage)
partial def stage : R Stage := do return .mk (← s) (← n) (← n) (← n) (← o n) (← o n) (← o n) (← o n) (← l component) (← l trace)
end
def device : R DeviceStatus := do return {
  state := { batteryLevel := ← o n, isCharging := ← o b, brightnessLevel := ← o n, videoMuted := ← o b, volumeLevel := ← o n, audioRoute := ← o s, currSessionTime := ← o n, currSessionDepth := ← o n, prevSessionGap := ← o n }
  timeZone := ← s, networkType := ← s, ipAddress := ← s, userAgent := ← s, clientVersion := ← s, deviceId := ← s, mobileDeviceId := ← s, mobileDeviceAdId := ← s }
def query : R ProtoQuery := do return {
  viewerId := ← n, clientAppId := ← z, countryCode := ← s, languageCode := ← s, seenIds := ← l n, servedIds := ← l n, inNetworkOnly := ← b, isBottomRequest := ← b,
  topicIds := ← l z, excludedTopicIds := ← l z, excludeVideos := ← b, requestId := ← n, isPreview := ← b, pushToHomePostId := ← n, isUnderTheHoodRequest := ← b, isPolling := ← b, cursor := ← s,
  requestContext := ← s, device := ← o device, dspClientContext := ← o n }
def viewer : R ViewerData := do return {
  roles := ← l s, mutedKeywords := ← l s, followerCount := ← o z, subscriptionLevel := ← o n, hasPhoneNumber := ← b, ageInYears := ← o z, createdAtMsec := ← o z,
  allowForYouRecommendations := ← o b }

def client : Client where
  context x := ([("ptr", .pullToRefresh), ("launch", .launch), ("navigate", .navigate), ("manual", .manualRefresh), ("viewport", .viewportAwareRefresh), ("self", .tweetSelfThread),
    ("background", .backgroundFetch)] : List (String × Context)).lookup x |>.getD .other
  isIos a := a == 1
  isAndroid a := a == 2
def decode (x : String) : Option (Option Cursor) :=
  if x == "other" then some none else if !x.startsWith "C" then none else
  match ((x.drop 1).toString.splitOn ",").map String.toInt? with
  | [some i, id, k, gap] => some (some ⟨i, id, k.map fun | 0 => .top | 1 => .bottom | 2 => .gap | _ => .other, gap⟩)
  | _ => none
/-- Later values replace earlier ones, as a map insert does. -/
def evalSwitches (base : List (String × String)) (x : SwitchInputs) : Switches :=
  let get (key : String) (d : Bool) := (((base ++ x.overrides).reverse.lookup ("rust_home_mixer_enable_" ++ key)).map (· == "true")).getD d
  { underTheHood := get "under_the_hood" false, underTheHoodFrame := get "under_the_hood_frame" false, underTheHoodSetting := get "under_the_hood_setting" false
    postHeadsCard := get "post_heads_card" false, ranking := get "ranking" true, exactPostHeads := get "exact_post_heads" false
    supplementaryFrame := get "post_heads_supplementary_frame" false, entryIdRandomHash := get "entry_id_random_hash" false }
def label (x : Int) : Option Int := if 0 ≤ x ∧ x < LABELS then some x else none
def endpoints : List Endpoint := [.scoredPosts, .debugScoredPosts, .forYou, .forYouUrt, .debugForYou, .debugForYouUrt, .rankedFollowingUrt, .debugRankedFollowing, .followingUrt, .debugFollowing,
  .phoenixScores, .debugPhoenixScores]
def statusText : Status → String
  | .invalidArgument m => "error InvalidArgument " ++ m
  | .internal => "error Internal failed to serialize URT: encoder"

def serve : R String := do
  let e := endpoints.getD (← n) .forYou
  let tick ← n
  let predictionId ← n
  let nowId ← z
  let encodes ← b
  let base ← l (both' s s)
  let q ← o query
  let overrides ← l (both' s s)
  let strato ← o (do return ({ adId := ← s, isPolling := ← b, mobileDeviceId := ← s } : StratoContext))
  let r : Request := { query := q, overrides, strato := strato.getD {}, candidateTweetIds := ← l n }
  let calls : Calls := { viewer := ← remote viewer, resurrection := ← remote (o z), traceFrame := ← remote (o s), card := fun _ => .hangs }
  let cards ← l (both' n (remote (o s)))
  let setting ← b
  let limited ← b
  let items ← l item
  let selected ← l candidate
  let carousel ← o (l candidate)
  let trace ← o trace
  let page := (← o (both' b (o n))).map fun x => ({ truncated := x.1, bottomTweetId := x.2 } : Pagination)
  let env : Env := { datacenter := "mock", switchClockMs := 0, requestClockMs := 0, predictionId, resolveRequestId := fun x => if x = 0 then 777 else x, evalSwitches := evalSwitches base
                     isShadow := fun _ x => x % 2 == 1, timeZone := String.length, networkType := (·.length + 1), decodeCursor := decode }
  -- A task that wakes only at multiples of `tick` polls at the first one after the limit.
  let late (limit : Nat) := (limit + tick - 1) / tick * tick
  let seen := late viewerTimeoutMs
  match admit env e r (polled seen calls.viewer) (polled seen calls.resurrection) with
  | .error x => return s!"none | {statusText x} | none"
  | .ok q =>
    let test := testUsers.contains q.userId
    let head := if test then "none" else p q
    let q' := { q with underTheHoodSettingEnabled := setting, underTheHoodTraceLimited := limited }
    let urt (s : Surface) (i : TimelineInput) (feed : List FeedItem) := if encodes then p (timeline client nowId s i feed) else statusText .internal
    let feed : Option Feed :=
      if test then some ⟨[], none⟩ else
      let out : PipelineOutput := { query := q', selected := items, trace }
      let card (i : Nat) := match items[i]?.map (·.item) with
        | some (.post x) => polled (late cardBudgetMs) ((cards.reverse.lookup (cardTweetId x)).getD (.returns 0 (some none)))
        | _ => .failed
      match calls.traceFrame with
      | .hangs => if requestsTraceFrame client out then none else some (finish client out .failed card)
      | .returns _ x => some (finish client out (.ofReply x) card)
    let plain := if test then [] else items
    let posts := if test then [] else toPosts q' label selected
    let page := if test then {} else page.getD {}
    let body : String := match e with
      | .scoredPosts => p posts ++ " -"
      | .debugScoredPosts => p posts ++ " " ++ p (if !test && q'.isUnderTheHoodRequest then trace.map Trace.wire else none)
      | .forYou | .debugForYou => (feed.map fun (f : Feed) => p f.items ++ " " ++ p f.trace).getD "hangs"
      | .forYouUrt | .debugForYouUrt => (feed.map fun (f : Feed) => urt .home (forYouInput client q) f.items).getD "hangs"
      | .rankedFollowingUrt | .followingUrt => urt e.surface (followingInput client e q page) plain
      | .debugRankedFollowing | .debugFollowing => p plain
      | .phoenixScores | .debugPhoenixScores => ",".intercalate ((if test then [] else selected).map fun (c : Candidate) => rec' [p c.tweetId, p c.score, p c.authorId])
    let source := if !test && e.requestType == .scoredPosts then p (sourceItems q' label selected carousel) else "none"
    return s!"{head} | {body} | {source}"

def cosine (a c : List Nat) : Float :=
  let (d, x, y) := (a.zip c).foldl (fun (d, x, y) (u, v) => let u := u.toFloat; let v := v.toFloat; (d + u * v, x + u * u, y + v * v)) ((0, 0, 0) : Float × Float × Float)
  if x == 0 || y == 0 then 0 else d / (x.sqrt * y.sqrt)
def fl (x : Nat) : Float := .ofBits (.ofNat x)
def carousel : R String := do
  let feed ← l candidate
  let pool ← l candidate
  let byAuthor ← b
  let semanticLevels ← n
  let near ← o n
  let openW ← n
  let weighted ← n
  let count ← n
  let seen ← l n
  let opened (c : Candidate) := (c.videoOpenScore.map fl).getD 0
  let score (c : Candidate) := fl openW * opened c + fl weighted * (c.weightedScore.map fl).getD 0
  let ahead (a c : Candidate) := score a > score c || (score a == score c && opened a ≥ opened c)
  let options : CarouselOptions := { byAuthor, semanticLevels, near := near.map fun limit a c => cosine a c ≥ fl limit }
  let ids (l : List Candidate) := p (l.map (·.tweetId))
  return rec' [ids (selectVideos options ahead feed pool), ids (topVideos ahead count seen pool), p (feed.map (showsCarouselVideo · pool))]

def util : R String := do
  let c ← candidate
  let followers ← o z
  let ms ← z
  let checks ← b
  let moe ← b
  let popular ← b
  let sid ← b
  let seen ← l n
  return rec' [p (relatedIds c), p (vqvEligible followers c ms), p (quotedVqvEligible c ms checks), p (isCarouselVideo c), p (isCarouselOnly moe c), p (allowedSource (moe && !sid) popular c), p (wasSeen seen c),
    p (originalTweetId c), p (originalAuthorId c)]
def compare' (w top x y : Nat) : String :=
  let nan (v : Nat) := top < v % 2 ^ w
  if nan x || nan y then "none" else let x := order w x; let y := order w y; if x < y then "-1" else if x = y then "0" else "1"
def narrowing : R String := do
  let x ← n
  let y ← n
  let f (v : Nat) := if infinity32 < narrow v % 2 ^ 31 then "nan" else p (narrow v)
  return s!"{f x} {f y} {compare' 63 infinity64 x y} {compare' 31 infinity32 (narrow x) (narrow y)}"
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let toks := (line.trimAscii.toString.splitOn " ").toArray
    let (out, _, used) := (show R String from do match ← t with
      | "serve" => serve
      | "group" => return (let g := groupConversations; let (a, c) := g (← l item); s!"{p a} {p c}")
      | "narrow" => narrowing
      | "util" => util
      | _ => carousel).run (toks, 0)
    unless used == toks.size do throw (IO.userError "unread tokens")
    IO.println out
'''

STUBS = {
    # The unpublished Thrift and ad types that these four build from are not modelled.
    "util/urt/ad_marshaller.rs": """
use xai_recsys_proto::AdIndexInfo; use xai_urt_thrift::{entry::*, item::*}; use crate::models::query::RequestType;
pub(super) fn stub(id: &str, sort_index: i64, kind: &'static str) -> TimelineEntry { TimelineEntry { entry_id: id.into(), sort_index, expiry_time: None,
  content: TimelineEntryContent::Item(TimelineItem { content: TimelineItemContent::Stub(kind), client_event_info: None, feedback_info: None, prompt: None, reactive_triggers: None }) } }
pub(super) fn marshal_ad(ad: &AdIndexInfo, sort_index: i64, _: RequestType) -> TimelineEntry { stub(&ad.entry, sort_index, "ad") }
""",
    "util/urt/prompt_marshaller.rs": """
use xai_home_mixer_proto::PromptModule; use xai_urt_thrift::{entry::TimelineEntry, instruction::TimelineInstruction};
pub(super) enum PromptUrtResult { Entry(TimelineEntry), Instruction(TimelineInstruction) }
pub(super) fn marshal_prompt(m: &PromptModule, sort_index: i64) -> Option<PromptUrtResult> { match m.kind {
  0 => Some(PromptUrtResult::Entry(super::ad_marshaller::stub(&m.entry, sort_index, "prompt"))), 1 => Some(PromptUrtResult::Instruction(TimelineInstruction::ShowCover)), _ => None } }
""",
    "util/urt/feedback.rs": """
use std::collections::BTreeMap; use xai_home_mixer_proto::ScoredPost; use xai_urt_thrift::{feedback::FeedbackMetadata, metadata::*};
pub(super) const FEEDBACK_TTL_MS: i64 = 0;
pub(super) struct PostFeedback { pub feedback_info: FeedbackInfo, pub actions: BTreeMap<String, FeedbackAction> }
pub(super) fn build_dont_like_feedback(p: &ScoredPost, _: u64, _: &str, _: Option<&str>) -> Option<PostFeedback> {
  (p.author_id % 2 == 0).then(|| PostFeedback { feedback_info: FeedbackInfo { id: 1 }, actions: BTreeMap::from([("a".into(), FeedbackAction { id: 1 })]) }) }
pub(super) fn build_video_carousel_feedback(_: &str, _: Option<&str>) -> Option<PostFeedback> { None }
pub(super) fn feedback_url(t: &str, _: &FeedbackMetadata) -> String { t.into() }
""",
    "util/urt/controller_data.rs": """
use xai_recsys_proto::AdIndexInfo; use xai_urt_thrift::metadata::AdindexDetails;
pub(super) fn post_controller_data(_: &[u8], _: u64, _: i32, _: u64) -> Option<String> { None }
pub(super) fn ad_item_controller_data() -> Option<String> { None }
pub(super) fn ad_index_controller_data(_: &AdIndexInfo) -> Option<AdindexDetails> { None }
pub(super) fn wtf_controller_data(_: &str) -> Option<String> { None }
""",
}


def run(args, cwd, env, text=None):
    r = subprocess.run([str(a) for a in args], cwd=cwd, env=env, input=text, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode:
        raise SystemExit(f"{' '.join(map(str, args))}\n{r.stdout[-4000:]}{r.stderr[-8000:]}")
    return r.stdout


def read_sources(root):
    files = {}
    for name, digest in DIGESTS.items():
        data = (root / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"{name} is not the pinned file")
        files[name] = data.decode()
    return files


def item(text, start):
    """The source of one Rust item, from `start` to its closing brace."""
    if text.count(start) != 1:
        raise SystemExit(f"expected exactly one {start!r}")
    begin = i = text.index(start)
    depth = 0
    while True:
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        i += 1
        if text[i - 1] == "}" and depth == 0:
            return text[begin:i] + "\n"


def between(text, start, end):
    if text.count(start) != 1 or end not in text[text.index(start):]:
        raise SystemExit(f"cannot find {start!r} .. {end!r}")
    begin = text.index(start)
    return text[begin:text.index(end, begin)]


def check_proofs(tmp, env):
    text = (ROOT / "Entry.lean").read_text()
    (tmp / "Entry.lean").write_text(text)
    run(["lean", "-DwarningAsError=true", "-o", "Entry.olean", "Entry.lean"], tmp, env)
    names = re.findall(r"^theorem ([\w.?']+)", text, re.M)
    (tmp / "Audit.lean").write_text("import Entry\n" + "".join(
        f"#print axioms ForYou.Entry.{n}\n" for n in names))
    out = run(["lean", "Audit.lean"], tmp, env)
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    if used - ALLOWED_AXIOMS or out.count("'ForYou.Entry.") != len(names) or not names:
        raise SystemExit(f"unexpected axioms: {sorted(used - ALLOWED_AXIOMS)}")
    return len(names)


def build_rust(tmp, files, env):
    src = tmp / "src"
    hm = {n.removeprefix("home-mixer/"): t for n, t in files.items() if n.startswith("home-mixer/")}
    pipeline = files["candidate-pipeline/candidate_pipeline.rs"]
    summary = files["candidate-pipeline/pipeline_summary.rs"]
    candidate = hm["models/candidate.rs"]
    labels = re.findall(r"SafetyLabelType::(\w+) => (?:\{\s*)?HM::(\w+)", hm["util/candidates_util.rs"])
    ext = EXT
    for key, value in {
        "THRIFT_LABELS": "".join(f"pub const {a}: Self = Self({i}); " for i, (a, _) in enumerate(labels)),
        "PROTO_LABELS": ", ".join(f"{b} = {i}" for i, (_, b) in enumerate(labels)),
        "TRACE_STRUCTS": "".join("#[derive(Clone, Default)]\n" + item(summary, f"pub struct {s} ")
                                 for s in ("PipelineTrace", "StageTrace", "ComponentTrace")),
        "PIPELINE_RESULT": item(pipeline, "pub struct PipelineResult<Q, C> ")
                           + item(pipeline, "impl<Q: Default, C> PipelineResult<Q, C> "),
    }.items():
        ext = ext.replace(key, value, 1)
    main = MAIN
    for key, value in {
        "RESURRECTION_FIELDS": item(hm["clients/resurrection_date_client.rs"], "pub fn compute_resurrection_fs_fields("),
        "SID_ENABLED": item(hm["sources/sid_source.rs"], "pub fn sid_source_enabled("),
        "FRAME_VIEW": item(hm["sources/jetfuel_direct_frame_source.rs"], "pub(crate) fn view("),
    }.items():
        main = main.replace(key, value, 1)

    head = "use crate::ext::*;\n"
    out = {"main.rs": main, "ext.rs": ext, **{n: head + t for n, t in STUBS.items()}}
    for name in WHOLE:
        out[name] = head + hm[name]
    # Everything in server.rs up to the start-up code: QueryBuilder and the twelve handlers.
    out["server.rs"] = head + hm["server.rs"].split(
        "#[tonic::async_trait]\nimpl xai_x_service_builder::XService for HomeMixerServer")[0]
    out["scored_posts_server.rs"] = (head + hm["scored_posts_server.rs"]).replace(
        item(hm["scored_posts_server.rs"], "pub(crate) fn build_debug_json("),
        "pub(crate) fn build_debug_json(_: &PipelineResult<ScoredPostsQuery, PostCandidate>) -> String { String::new() }\n")
    names = ["get_screen_names", "get_original_tweet_id", "get_original_author_id", "semantic_id_prefix"]
    impl = item(candidate, "impl CandidateHelpers for PostCandidate ")
    methods = [item(impl, f"fn {n}(") for n in names]
    out["models/candidate.rs"] = (
        head + candidate[:candidate.index("#[derive")].replace("use crate::models::content_features;\n", "")
        + between(candidate, "#[derive(Clone, Debug)]\npub struct RankerVmRank", "pub trait CandidateHelpers")
        + "pub trait CandidateHelpers {" + "".join(m[:m.index("{")] + ";" for m in methods) + "}\n"
        + "impl CandidateHelpers for PostCandidate {" + "".join(methods) + "}\n")
    out["models/user_features.rs"] = head + "#[derive(Debug, Clone, PartialEq, Default)]\n" + item(
        hm["models/user_features.rs"], "pub struct UserFeatures ")
    out["models/brand_safety.rs"] = head + between(
        hm["models/brand_safety.rs"], "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::", "#[derive(Clone, Copy, Debug, PartialEq, Eq)]")
    for name, text in out.items():
        path = src / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    (tmp / "helper.rs").write_text(HELPER)
    run(["rustc", "--edition=2024", "--crate-type=proc-macro", "helper.rs"], tmp, env)
    lib = next(p for p in tmp.iterdir() if p.name.startswith("libhelper"))
    run(["rustc", "--edition=2024", "-O", "-Cdebug-assertions=on", "--extern", f"helper={lib}", "-o", "pinned", "src/main.rs"], tmp, env)
    return len(labels)


class Cases:
    """Random cases as space-separated tokens. Strings start with ~."""

    def __init__(self, labels):
        self.r = random.Random(SEED)
        self.labels = labels

    def flag(self, p=0.5):
        return int(self.r.random() < p)

    def opt(self, f, p=0.5):
        return ["+", *f()] if self.r.random() < p else ["-"]

    def many(self, f, n):
        k = self.r.randint(0, n)
        return [k, *(x for _ in range(k) for x in f())]

    def id(self):
        return [self.r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 123, 2**63 + 5, 2**64 - 1, self.r.getrandbits(62)])]

    def small(self):
        return [self.r.randint(1, 9)]

    def word(self, *words):
        return ["~" + self.r.choice(words or ("", "a", "b", "xy", "Zed"))]

    def num(self):
        x = self.r.choice([0.0, -0.0, 0.5, 1.0, -1.0, 3.25, 1e300, 1e-50, 1.0000000000000002, float("inf"), self.r.gauss(0, 9)])
        return [struct.unpack("<Q", struct.pack("<d", x))[0]]

    def score(self):
        return [struct.unpack("<Q", struct.pack("<d", float(self.r.randint(0, 4))))[0]]

    def reply(self, f, p=0.9):
        if self.flag(0.12):
            return ["h"]
        return ["r", self.r.choice([0, 0, 0, 1, 199, 200, 201, 250, 299, 300, 301, 900]), *self.opt(f, p)]

    def heads(self):
        return self.many(lambda: [*self.word("fav", "reply"), *self.num(), *self.num()], 2)

    def frame(self):
        return [*self.word(), self.r.randint(0, 900), self.flag(), self.r.randint(0, 5),
                *self.word("/cards/under_the_hood/heads", "/cards/under_the_hood/trace", "//a/b", "c/d/"),
                self.r.randint(0, 3), *self.word("/f")]

    def post(self):
        tweet = self.id()
        ancestors = self.many(self.id, 4) if self.flag(0.4) else [0]
        return [*tweet, *self.id(), *(self.id() if self.flag(0.3) else [0]), *self.id(),
                *(self.id() if self.flag(0.5) else [0]), self.r.choice([0, 1065353216]), self.r.randint(0, 5),
                *ancestors, *self.many(self.id, 2), *(self.many(self.id, 2) if self.flag(0.2) else [0]),
                *self.opt(lambda: [*self.opt(self.num), *self.word("vm_ranker"), *self.heads()], 0.7),
                *self.opt(self.frame, 0.1)]

    def item(self, posts=0.6):
        kind = "post" if self.flag(posts) else self.r.choice(
            ["push", "ad", "wtf", "prompt", "frame", "survey", "carousel", "unset"])
        rest = {"post": self.post, "push": lambda: [*self.id(), *self.id(), *self.id()], "ad": self.word,
                "wtf": lambda: [self.flag()], "prompt": lambda: [self.r.randint(0, 2), *self.word("p-1", "p-2")],
                "frame": self.frame, "carousel": lambda: self.many(self.post, 3)}.get(kind, list)()
        return [self.r.randint(-2, 40), kind, *rest]

    def candidate(self):
        w, o = self.word, self.opt
        return [*self.id(), *self.id(), *o(self.id, 0.3), *o(self.id, 0.3), *o(self.id, 0.3), *o(self.num, 0.9),
                *o(lambda: [self.flag()]), *o(lambda: [self.r.randint(0, 3)]), *o(self.id), *o(self.id),
                *self.many(self.id, 2), *self.many(self.id, 2), *self.many(self.id, 2), *o(self.id), *o(self.id),
                *o(w), *o(w), *o(self.id), *o(lambda: self.many(lambda: [self.r.randint(0, 255)], 3)),
                *self.many(self.id, 2), *o(lambda: [self.r.randint(0, 4)]), *o(self.num),
                *self.many(lambda: [self.r.randint(-1, self.labels + 2)], 3), *w(), *o(self.num), *o(w), *o(w), *o(w), *o(w),
                *self.media(o(self.num), self.num)]

    def media(self, weighted, opened, video=0.8):
        """The end of a candidate: ranking heads and the fields the carousel reads."""
        o, r = self.opt, self.r
        ms = lambda: [r.choice([-1, 0, 9999, 10000, 10001])]
        return [*weighted, *self.heads(), *o(lambda: [self.flag()]), *o(ms), *o(ms),
                *self.many(lambda: [r.randint(0, 3)], 2), self.flag(0.1), *o(lambda: [self.flag(0.95)], video),
                *o(lambda: [r.choice([0, 1, 1, 1, 2])]), *o(opened, video), r.choice([0, 1, 1, 1, 1, 2, 3, 4]),
                *o(self.id, 0.3), *(self.many(self.word, 1) if self.flag(0.2) else [0]),
                *o(lambda: self.many(lambda: [r.randint(0, 2)], 3)), *o(lambda: [3, *(r.randint(0, 3) for _ in range(3))])]

    def video(self):
        """A candidate that a carousel can usually take."""
        return [self.r.randint(1, 30), self.r.randint(1, 9), *self.opt(self.small, 0.2), *self.opt(self.small, 0.2),
                *self.opt(self.id, 0.05), "-", "-", "-", "-", "-", 0, 0, 0, *self.opt(self.id, 0.2), "-", "-", "-", "-", "-", 0, "-", "-",
                0, "~", "-", "-", "-", "-", "-", *self.media(self.opt(self.score), self.score, 0.97)]

    def trace(self, depth=2):
        count = lambda: [self.r.choice([0, 1, 2, 7, 50, 2**32 - 1, 2**32 + 3])]
        kind = lambda: self.word("xai_home_mixer::a::B", "xai_home_mixer::a::b::C<x::Y>", "xai_home_mixer::B", "other::a::B", "", "x::xai_home_mixer::a::B")
        part = lambda: [*self.word("F", "G"), *kind(), *count(), *count(), *(x for _ in range(4) for x in self.opt(count, 0.7))]
        stage = lambda: [*self.word("S", "T"), *count(), *count(), *count(), *(x for _ in range(4) for x in self.opt(count, 0.7)),
                         *self.many(part, 2), *(self.many(lambda: self.trace(depth - 1), 1) if depth else [0])]
        return [*self.word("P"), *kind(), *count(), *self.many(stage, 2)]

    def cursor(self):
        o = lambda f: self.r.choice(["-", f()])
        return self.word("", "other", "bad", *["C{},{},{},{}".format(
            self.r.randint(-5, 10**15), o(lambda: self.r.randint(-1, 9)), o(lambda: self.r.randint(0, 3)), o(lambda: self.r.randint(-1, 9))) for _ in range(6)])

    def query(self):
        r, w, o = self.r, self.word, self.opt
        i64 = lambda: [r.choice([-3, 0, 5, 2**40])]
        device = lambda: [*o(self.num), *o(lambda: [self.flag()]), *o(self.num), *o(lambda: [self.flag()]), *o(self.num), *o(w), *o(self.id), *o(self.id),
                          *o(self.id), *(x for _ in range(8) for x in w())]
        viewer = r.choice([0, 123, 234]) if self.flag(0.12) else r.choice([1, 2, 5, 77, 2**63 + 5])
        return [viewer, r.randint(0, 3), *w("", "US"), *w("", "en", "ja-JP"), *self.many(self.id, 3), *self.many(self.id, 3), self.flag(0.3),
                self.flag(0.3), *self.many(i64, 2), *self.many(i64, 2), self.flag(), *self.id(), self.flag(), *self.id(), self.flag(0.3), self.flag(0.2),
                *self.cursor(), *w("", "ptr", "launch", "navigate", "manual", "viewport", "self", "background"), *o(device, 0.7), *o(self.id)]

    def switches(self, p):
        names = ["under_the_hood", "under_the_hood_frame", "under_the_hood_setting", "post_heads_card", "ranking",
                 "post_heads_supplementary_frame", "exact_post_heads", "entry_id_random_hash", "video_carousel_header_icon",
                 "video_carousel_see_less_often", "page_logging"]
        on = {n: "true" if self.flag(0.4 if n in ("under_the_hood_setting", "post_heads_supplementary_frame") else 0.85) else "false" for n in names}
        chosen = [n for n in names if self.flag(p)]
        return [len(chosen), *(x for n in chosen for x in ("~rust_home_mixer_enable_" + n, "~" + on[n]))]

    def serve(self, k):
        r, o = self.r, self.opt
        text = lambda: o(lambda: self.word("PAY", "LOAD"), 0.85)
        time = lambda: o(lambda: [r.choice([-1, 0, 10**12])])
        viewer = lambda: [*self.many(self.word, 2), *self.many(self.word, 2), *o(lambda: [r.choice([0, 9999, 10000])]), *o(self.small), self.flag(),
                          *o(lambda: [r.randint(0, 99)]), *time(), *o(lambda: [self.flag()], 0.7)]
        size, posts = r.choice([(3, 0.6), (8, 0.7), (25, 0.85)])
        endpoint = k % 12 if self.flag(0.6) else r.randint(2, 5)
        return ["serve", endpoint, r.choice([1, 1, 7, 90, 500]), r.randint(0, 99), 10**15, self.flag(0.95), *self.switches(0.9), *o(self.query, 0.96),
                *self.switches(0.2), *o(lambda: [*self.word(), self.flag(0.2), *self.word()]), *self.many(self.id, 3),
                *self.reply(viewer), *self.reply(time), *self.reply(text),
                *self.many(lambda: [*self.id(), *self.reply(text)], 14), self.flag(0.6), self.flag(0.15),
                *self.many(lambda: self.item(posts), size), *self.many(self.candidate, 4), *o(lambda: self.many(self.candidate, 2)),
                *o(self.trace, 0.85), *o(lambda: [self.flag(0.8), *o(self.id)], 0.8)]

    def bits(self):
        r = self.r
        edge = r.choice([0, 1, 2**52, 0x36A0000000000000, 0x3690000000000000, 0x3810000000000000, 0x47EFFFFFE0000000, 0x47EFFFFFF0000000,
                         0x7FF0000000000000, 0x3FF0000000000000, 0x3FF0000010000000, 0x3FF0000030000000])
        x = r.choice([r.getrandbits(63), edge, max(0, edge + r.randint(-3, 3)), (r.randint(870, 1152) << 52) + r.getrandbits(52),
                      (r.randint(870, 1152) << 52) + (r.getrandbits(24) << 28)])
        return x + (r.getrandbits(1) << 63)

    def narrow(self, _):
        x = self.bits()
        return ["narrow", x, self.r.choice([self.bits(), x + self.r.randint(0, 2) if x % 2**63 < 2**63 - 2 else x])]

    def group(self, _):
        few = lambda: [self.r.randint(1, 9)]
        post = lambda: [0, "post", *few(), 1, *(few() if self.flag(0.25) else [0]), 0, *(few() if self.flag(0.75) else [0]), 0, 0,
                        *self.many(few, 3), 0, 0, "-", "-"]
        return ["group", *self.many(lambda: post() if self.flag(0.9) else self.item(0), 9)]

    def util(self, _):
        return ["util", *self.candidate(), *self.opt(lambda: [self.r.choice([-1, 9999, 10000, 10001])]), self.r.choice([0, 9999, 10000]),
                self.flag(), self.flag(), self.flag(), self.flag(0.3), *self.many(self.id, 5)]

    def carousel(self, _):
        near = lambda: [struct.unpack("<Q", struct.pack("<d", self.r.choice([0.0, 0.5, 0.9, 1.0, 1.1])))[0]]
        whole = lambda: self.score()
        return ["carousel", *self.many(self.video, 3), *self.many(self.video, 14), self.flag(0.4), self.r.randint(0, 3), *self.opt(near, 0.5),
                *whole(), *whole(), self.r.randint(0, 6), *self.many(self.id, 3)]


def answers(command, tmp, env, lines):
    out = run(command, tmp, env, "\n".join(lines) + "\n").splitlines()
    if len(out) != len(lines):
        raise SystemExit("missing output")
    return out


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    files = read_sources(Path(sys.argv[1]).resolve())
    with TemporaryDirectory(prefix="entry-check-") as name:
        tmp = Path(name)
        env = {**os.environ, "LEAN_PATH": str(tmp)}
        with ThreadPoolExecutor(WORKERS) as pool:
            proofs, build = pool.submit(check_proofs, tmp, env), pool.submit(build_rust, tmp, files, env)
            theorems, labels = proofs.result(), build.result()
            cases = Cases(labels)
            lines = [" ".join(map(str, getattr(cases, kind)(k))) for kind, count in COUNTS.items() for k in range(count)]
            (tmp / "Driver.lean").write_text(DRIVER.replace("LABELS", str(labels)))
            # Every WORKERS-th case goes to the same pair of processes.
            parts = [lines[k::WORKERS] for k in range(WORKERS)]
            rust, lean = ([None] * len(lines) for _ in range(2))
            jobs = [(out, k, pool.submit(answers, command, tmp, env, parts[k])) for k in range(WORKERS)
                    for out, command in ((rust, [tmp / "pinned"]), (lean, ["lean", "--run", "Driver.lean"]))]
            for out, k, job in jobs:
                out[k::WORKERS] = job.result()
    for line, a, b in zip(lines, rust, lean):
        if a != b:
            at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            raise SystemExit(f"case: {line[:3000]}\nRust: ..{a[max(0, at - 200):at + 200]}\nLean: ..{b[max(0, at - 200):at + 200]}")
    require_coverage(lines, rust)
    print(f"{theorems} theorems checked; pinned Rust and Entry.lean agree on "
          + ", ".join(f"{n} {k}" for k, n in COUNTS.items()) + " cases")


def require_coverage(lines, out):
    """The random cases must reach each behaviour that the notes describe."""
    serve = [(int(l.split()[1]), o) for l, o in zip(lines, out) if l.startswith("serve")]
    wanted = {
        "viewer 0": lambda e, o: "viewer_id must be specified" in o, "missing query": lambda e, o: "query must be specified" in o,
        "encoder failure": lambda e, o: "error Internal" in o, "hung trace call": lambda e, o: "| hangs |" in o,
        "trace frame": lambda e, o: e == 2 and "| [0:frame(~" in o, "heads frame": lambda e, o: "under_the_hood/heads,0" in o,
        "second heads frame": lambda e, o: e == 2 and "under_the_hood/heads,1" in o, "gap cursor": lambda e, o: "cursor-gap" in o,
        "clear cache": lambda e, o: " clear " in o, "navigation": lambda e, o: " top " in o, "home pill": lambda e, o: e in (3, 5, 6) and " pill(" in o,
        "following pill without faces": lambda e, o: " pill(240000,-)" in o, "cover": lambda e, o: " cover " in o,
        "carousel": lambda e, o: ",carousel," in o, "source carousel": lambda e, o: e < 2 and "0:carousel[" in o,
        "returned trace": lambda e, o: e in (1, 2, 4) and "/home-mixer/a" in o, "infinite dwell": lambda e, o: e < 2 and "+2139095040" in o,
    }
    missing = [k for k, f in wanted.items() if not any(f(e, o) for e, o in serve)]
    if missing or {e for e, o in serve if not o.startswith("none")} != set(range(12)):
        raise SystemExit(f"cases never reached: {missing}")


if __name__ == "__main__":
    main()
