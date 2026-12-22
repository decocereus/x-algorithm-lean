"""Compare Serving.lean with the pinned Phoenix ranking server.

    python3 -B checks/Serving.py UPSTREAM
    python3 -B checks/Serving.py UPSTREAM --engine

The first form cuts X's own Rust and Python text for ID hashing, history and candidate packing,
batch copies, embedding lookup, stale-request handling and replies. It compiles or runs that text
with small stand-ins for Arrow, protobuf, rayon and numpy, and compares every result with Lean's on
the same cases. It needs Lean, rustc and the standard library.

The second form is optional. It builds X's real `xai-recsys` crate with real Arrow and protobuf, and
runs the packing and hashing code under real numpy and numba. notes/Serving.md says what it needs.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import __future__
import ast
import hashlib
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
CONFIG = "phoenix/crates/common/xai-recsys/src/model_config.rs"
UTIL = "phoenix/crates/common/xai-recsys/src/util.rs"
ENGINE = "phoenix/crates/serving/xai-recsys-engine/src/python.rs"
QUEUE = "phoenix/crates/serving/xai-recsys-engine/src/request_queue.rs"
TABLE = "phoenix/crates/serving/xai-recsys-engine/src/emb_table.rs"
HASHES = "phoenix/xrex/models/recsys_embedding.py"
RUNNER = "phoenix/xrex/inference/model_runner.py"
H2D = "phoenix/xrex/inference/h2d.py"
PACKING = "phoenix/xrex/data/recsys/sequence_packing.py"
DEMO = "phoenix/reference/retrieve_then_rank.py"
DIGESTS = {
    "phoenix/crates/common/xai-recsys/src/model_config.rs": "19b16b3e3610f90ee7673f85743b56d870a3657515487aaf9bc416c3774cb1f7",
    "phoenix/crates/common/xai-recsys/src/util.rs": "37149cb12288c83d2389c9e84a59406931ee51ce4be3ed8f1c54a32bdfda3eaf",
    "phoenix/crates/serving/xai-recsys-engine/src/python.rs": "425704d0d1fdf399b8af5e28d8386ba63cd3aa7c228f8eb1f8bad0eeb6fe3dac",
    "phoenix/crates/serving/xai-recsys-engine/src/request_queue.rs": "505c79312998ea4c9da9dbf7ec7dd2972f76bbcac31b2fe46879c3556d1fbef7",
    "phoenix/crates/serving/xai-recsys-engine/src/emb_table.rs": "eb8b06f3b2699bf7d4848e7fbcc59fe718963797ee6567f62770f5091340d976",
    "phoenix/xrex/models/recsys_embedding.py": "ede06f24f67d448ce26ecac96fd7837fd8739d7cf31a111ebd5d60fefc00b366",
    "phoenix/xrex/inference/model_runner.py": "ae48a1e1a9c2048542a9da478603e5950a27e5f0a1eaa2dbd9cdb3b4110f61b7",
    "phoenix/xrex/inference/h2d.py": "a967d607aad9fedb9dce83bae572a69ff05952e7fe994b1be06059d75693c35a",
    "phoenix/xrex/data/recsys/sequence_packing.py": "79ccc83956f5faaaacb8938d655ebe6a070f1e7f0bca15e1adc0d2cc9adc092e",
    "phoenix/reference/retrieve_then_rank.py": "d7266500b4e6501c27c575d5e5dc78a52591023092af075ea9ba2c6a1671c8e7",
}

# Published hash keys (HashKeys in recsys_embedding.py): (scale, bias) pairs, modulus.
KEYS = {
    "user": ([(196742702, 1935840681), (1852108266, 167407236)], 2859568897),
    "item": ([(2161410491, 1935840681), (1754358832, 167407236)], 2361375383),
    "author": ([(371965780, 139686260), (328930218, 37755056)], 631860353),
}
SEED = 20260706
SIZES = {"user": 1000, "item": 1200, "buckets": 1100, "author": 500}


# --- Cutting source text -------------------------------------------------------

def cut(text, start, end, count=1):
    """The text from `start` up to `end`. `start` must occur `count` times; the first is used."""
    assert text.count(start) == count, (start, text.count(start))
    at = text.index(start)
    return text[at:text.index(end, at)]


def rust_fn(text, head, indent=""):
    return cut(text, head, f"\n{indent}}}\n") + f"\n{indent}}}\n"


def py_defs(text, names, cls=None):
    """Compile the named functions of a module, or methods of one class, without their decorators."""
    tree = ast.parse(text)
    body = tree.body if cls is None else next(
        n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == cls).body
    found = [n for n in body if isinstance(n, ast.FunctionDef) and n.name in names]
    assert {n.name for n in found} == set(names), names
    for n in found:
        n.decorator_list = [d for d in n.decorator_list if ast.unparse(d) == "property"]
    return compile(ast.Module(found, []), "upstream", "exec", __future__.annotations.compiler_flag)


# --- Stand-ins for the Rust slices ---------------------------------------------

RUST_STUBS = r"""
use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::rc::Rc;

mod log {
    macro_rules! quiet { ($($t:tt)*) => { () } }
    pub(crate) use quiet as debug;
    pub(crate) use quiet as error;
}

// Sequential stand-in for rayon. Every parallel body here writes disjoint chunks.
pub mod rayon { pub mod prelude {
    pub trait Par<T> {
        fn par_iter(&self) -> std::slice::Iter<'_, T>;
        fn par_iter_mut(&mut self) -> std::slice::IterMut<'_, T>;
        fn par_chunks(&self, n: usize) -> std::slice::Chunks<'_, T>;
        fn par_chunks_mut(&mut self, n: usize) -> std::slice::ChunksMut<'_, T>;
        fn par_chunks_exact(&self, n: usize) -> std::slice::ChunksExact<'_, T>;
        fn par_chunks_exact_mut(&mut self, n: usize) -> std::slice::ChunksExactMut<'_, T>;
    }
    impl<T> Par<T> for [T] {
        fn par_iter(&self) -> std::slice::Iter<'_, T> { self.iter() }
        fn par_iter_mut(&mut self) -> std::slice::IterMut<'_, T> { self.iter_mut() }
        fn par_chunks(&self, n: usize) -> std::slice::Chunks<'_, T> { self.chunks(n) }
        fn par_chunks_mut(&mut self, n: usize) -> std::slice::ChunksMut<'_, T> { self.chunks_mut(n) }
        fn par_chunks_exact(&self, n: usize) -> std::slice::ChunksExact<'_, T> { self.chunks_exact(n) }
        fn par_chunks_exact_mut(&mut self, n: usize) -> std::slice::ChunksExactMut<'_, T> { self.chunks_exact_mut(n) }
    }
} }

#[derive(Clone, Copy, PartialEq, Debug, Default)]
#[allow(non_camel_case_types)]
pub struct f16(i32);
impl f16 { pub const ZERO: f16 = f16(0); }

pub struct Metric;
impl Metric {
    fn with_label_values(&self, _: &[&str]) -> &Metric { self }
    fn inc(&self) {}
    fn observe(&self, _: f64) {}
}
static COLUMNAR_COLUMN_MISTYPED_TOTAL: Metric = Metric;

mod pb {
    use super::BTreeMap;
    #[derive(Default, Clone)] pub struct AuthorInfo { pub is_following_user: Option<bool> }
    #[derive(Default, Clone)] pub struct AdInfo {
        pub line_item_id: i64, pub campaign_id: i64, pub funding_instrument_id: i64,
        pub app_purchase_value_mean_usd: Option<f32>,
    }
    #[derive(Default, Clone)] pub struct TweetInfo {
        pub tweet_id: u64, pub author_id: u64, pub semantic_ids: Vec<i32>, pub fav_count: u64,
        pub reply_count: u64, pub retweet_count: u64, pub quote_count: u64, pub view_count: u64,
        pub first_video_duration_ms: u64, pub is_author_followed_by_user: bool,
        pub author_info: Option<AuthorInfo>, pub ad_info: Option<AdInfo>,
    }
    #[derive(Default)] pub struct CandidateSet {
        pub user_id: u64, pub candidates: Vec<TweetInfo>, pub product_surface: i32,
    }
    #[derive(Default)] pub struct Meta {
        pub dwell_time: f64, pub product_surface: i32, pub time_zone: String, pub safety_label_mask: u64,
    }
    #[derive(Default)] pub struct Action { pub action_name: i32, pub user_action_meta: Option<Meta> }
    #[derive(Default)] pub struct Event {
        pub tweet_info: Option<TweetInfo>, pub actions: Vec<Action>, pub impressed_time_ms: i64,
    }
    pub struct EventList { pub aggregated_user_actions: Vec<Event> }
    pub struct Container { pub data: Option<super::xai_recsys_proto::user_action_sequence_data_container::Data> }
    pub struct UserActionSequence { pub user_id: u64, pub user_actions_data: Option<Container> }
    pub struct ClientContext; pub struct UserContext; pub struct ConversionHistoryContext;
    pub enum ContinuousActionName { DwellTime = 0 }
    pub enum ProductSurface { Unknown = 0 }
    pub fn timezone_string_to_enum(_: &str) -> i32 { 0 }
    #[derive(Default)] pub struct NextActionDistribution {
        pub candidate: Option<TweetInfo>, pub requested_action_logits: Vec<f32>,
        pub index_to_logits: BTreeMap<u32, f32>, pub index_to_continuous_values: BTreeMap<u32, f32>,
        pub top_log_probs: Vec<f32>, pub logits: Vec<f32>, pub continuous_actions_values: Vec<f32>,
    }
    #[derive(Default)] pub struct CandidateDistributionSet {
        pub user_id: u64, pub candidate_distributions: Vec<NextActionDistribution>, pub unused: (),
    }
}
mod xai_recsys_proto { pub mod user_action_sequence_data_container {
    pub enum Data { OrderedAggregatedUserActionsList(crate::pb::EventList), Other }
} }

// Arrow columns and a reader over streams held in memory. Byte 0 of the input picks the stream.
pub trait Array { fn as_any(&self) -> &dyn Any; }
pub struct Prim<T> { v: Vec<T> }
impl<T: Copy + 'static> Array for Prim<T> { fn as_any(&self) -> &dyn Any { self } }
impl<T: Copy> Prim<T> {
    fn value(&self, i: usize) -> T { self.v[i] }
    fn values(&self) -> &[T] { &self.v }
    fn len(&self) -> usize { self.v.len() }
    fn is_null(&self, _: usize) -> bool { false }
    fn is_valid(&self, _: usize) -> bool { true }
}
type Int64Array = Prim<i64>; type Int32Array = Prim<i32>; type Int16Array = Prim<i16>;
type BooleanArray = Prim<bool>; type Float32Array = Prim<f32>;
pub struct FixedSizeListArray { rows: Vec<Rc<dyn Array>> }
impl Array for FixedSizeListArray { fn as_any(&self) -> &dyn Any { self } }
impl FixedSizeListArray {
    fn value(&self, i: usize) -> Rc<dyn Array> { self.rows[i].clone() }
    fn is_null(&self, _: usize) -> bool { false }
}
mod arrow {
    pub mod error { #[derive(Debug)] pub struct ArrowError; }
    pub mod record_batch {
        pub struct RecordBatch { pub rows: usize, pub cols: Vec<(String, Box<dyn crate::Array>)> }
        impl RecordBatch {
            pub fn num_rows(&self) -> usize { self.rows }
            pub fn column_by_name(&self, n: &str) -> Option<&Box<dyn crate::Array>> {
                self.cols.iter().find(|c| c.0 == n).map(|c| &c.1)
            }
        }
    }
}
use arrow::record_batch::RecordBatch;
thread_local! {
    static STREAM: RefCell<Option<Vec<RecordBatch>>> = const { RefCell::new(None) };
    static NOW: Cell<u64> = const { Cell::new(0) };
}
struct Cursor;
impl Cursor { fn new(b: &[u8]) -> Cursor { assert_eq!(b, [1]); Cursor } }
struct StreamReader { left: std::vec::IntoIter<RecordBatch> }
impl StreamReader {
    fn try_new(_: Cursor, _: Option<()>) -> Result<Self, arrow::error::ArrowError> {
        STREAM.with(|s| s.borrow_mut().take()).map(|b| StreamReader { left: b.into_iter() }).ok_or(arrow::error::ArrowError)
    }
    fn next(&mut self) -> Option<Result<RecordBatch, arrow::error::ArrowError>> { self.left.next().map(Ok) }
}

@COLUMN_CONSTS@
const AUTHOR_NSFW_BIT: u64 = 0;
mod history_display_location {
    pub const COLUMN: &str = "displayLocation";
}
mod history_app_conv_values {
    pub const EVENT_SLOTS: usize = 1;
    pub fn column(_: &super::RecordBatch) -> Option<&super::FixedSizeListArray> { None }
    pub fn zeros(_: &super::ModelConfig) -> Vec<f32> { Vec::new() }
    pub fn copy_row(_: &super::FixedSizeListArray, _: usize, _: &mut [f32]) {}
}
fn snowflake_to_creation_ts_sec(_: i64) -> i32 { 0 }
fn candidate_impression_sec(_: &pb::CandidateSet) -> i32 { 0 }
fn stamp_engagement_counts(_: &mut [i64], _: usize, _: usize, _: u64, _: u64, _: u64, _: u64, _: u64) {}
fn stamp_video_duration(_: &ModelConfig, _: &mut [i64], _: usize, _: i64) {}

#[derive(Default)]
pub struct HashTableConfig {
    user_id_table_size: usize, user_hash_scales: Vec<i64>, user_biases: Vec<i64>, user_modulus: i64,
    item_id_table_size: usize, item_hash_vocab_size: usize, item_hash_scales: Vec<i64>,
    item_biases: Vec<i64>, item_modulus: i64,
    author_id_table_size: usize, author_hash_scales: Vec<i64>, author_biases: Vec<i64>, author_modulus: i64,
    ip_id_table_size: usize, ip_hash_scales: Vec<i64>, ip_biases: Vec<i64>, ip_modulus: i64,
    output_vocab_size: usize, num_continuous_actions: usize, num_post_int64_features: usize,
    video_completion_history: bool, history_display_location: bool, history_app_conv_values: bool,
    candidate_app_purchase_value_mean: bool,
}
#[derive(Default)]
pub struct ModelConfig {
    hash_table: HashTableConfig, history_seq_len: usize, candidate_seq_len: usize,
    multimodal_embedding_dim: usize, search_query_embedding_dim: usize, sid_num_levels: usize,
}
"""

RUST_ENGINE = r"""
#[derive(Default)]
pub struct InputBuffer {
    user_hashes: Vec<i32>, history_post_hashes: Vec<i32>, history_auth_hashes: Vec<i32>,
    history_product_surfaces: Vec<i32>, history_post_ids: Vec<i64>, history_semantic_ids: Vec<u16>,
    candidate_post_hashes: Vec<i32>, candidate_auth_hashes: Vec<i32>, candidate_semantic_ids: Vec<u16>,
    num_history: usize,
}
impl InputBuffer {
    @NUM_REAL@
    fn candidates(model_config: &ModelConfig, candidate_set: &pb::CandidateSet) -> (Vec<i32>, Vec<i32>, Vec<u16>) {
        @CANDIDATES@
        (candidate_post_hashes, candidate_auth_hashes, candidate_semantic_ids)
    }
    fn compute_for_item(model_config: &ModelConfig, sequence: &Option<pb::UserActionSequence>,
        candidate_set: &pb::CandidateSet, _: Option<Vec<f16>>, _: Option<&pb::ClientContext>,
        _: Option<&pb::UserContext>, _: Option<&pb::ConversionHistoryContext>) -> Self {
        use xai_recsys_proto::user_action_sequence_data_container::Data;
        let (candidate_post_hashes, candidate_auth_hashes, candidate_semantic_ids) = Self::candidates(model_config, candidate_set);
        @PROTO@
        InputBuffer { user_hashes, history_post_hashes, history_auth_hashes, history_product_surfaces, history_post_ids,
            history_semantic_ids, candidate_post_hashes, candidate_auth_hashes, candidate_semantic_ids, num_history: valid_entry_count }
    }
    fn compute_from_columnar_bytes(model_config: &ModelConfig, columnar_bytes: &[u8],
        candidate_set: &pb::CandidateSet, _: Option<Vec<f16>>, _: Option<&pb::ClientContext>,
        _: Option<&pb::UserContext>, _: Option<&pb::ConversionHistoryContext>) -> Result<Self, arrow::error::ArrowError> {
        let (candidate_post_hashes, candidate_auth_hashes, candidate_semantic_ids) = Self::candidates(model_config, candidate_set);
        @COLUMNAR@
        Ok(InputBuffer { user_hashes, history_post_hashes, history_auth_hashes, history_product_surfaces, history_post_ids,
            history_semantic_ids, candidate_post_hashes, candidate_auth_hashes, candidate_semantic_ids, num_history: valid_entry_count })
    }
}
struct MmEmbeddingsClient;
impl MmEmbeddingsClient {
    async fn fetch_mm_embeddings(&self, _: Vec<u64>, _: usize, _: usize) -> Result<Vec<f16>, String> { Err(String::new()) }
}
struct Wire { sequences: Vec<pb::UserActionSequence>, columnar_sequences: Vec<Vec<u8>> }
async fn choose(mut request: Wire, candidate_set: pb::CandidateSet, model_config: &ModelConfig) -> InputBuffer {
    let mm_embeddings_client = &None::<MmEmbeddingsClient>;
    let request_id = "";
    let (client_context, user_context, conversion_history) =
        (None::<pb::ClientContext>, None::<pb::UserContext>, None::<pb::ConversionHistoryContext>);
    @POP@
    @CHOOSE@
    input_buffer
}
fn block_on<F: Future>(f: F) -> F::Output {
    match Box::pin(f).as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) {
        std::task::Poll::Ready(v) => v,
        _ => unreachable!(),
    }
}

mod batch {
    use super::{f16, Rc};
    pub mod xai_recsys { pub mod util { pub use crate::repeat_query_into; } }
    use crate::rayon::prelude::*;
    #[derive(Default)] pub struct InputBuffer { candidate_embeddings: Vec<f16>, candidate_search_query_embeddings: Vec<f32>, @FIELDS@ }
    impl InputBuffer { @NUM_REAL@ }
    #[derive(Default)] pub struct Item { input_buffer: Option<InputBuffer> }
    pub struct Items { items: Vec<Item> }
    #[derive(Default)] pub struct Hash { @COUNTS@ }
    pub struct Config { hash_table: Hash }
    pub fn run(batch_size: usize, shards: usize, real: Vec<usize>) -> Vec<String> {
        const NUM_CONVERSION_DENSE_FEATURES: usize = 2;
        const NUM_CONVERSION_HISTORY_HASHES: usize = 2;
        let (num_user_hashes, num_ip_hashes, num_author_hashes, num_item_hashes) = (2usize, 2usize, 2usize, 2usize);
        let (candidate_seq_len, history_seq_len, output_vocab_size, num_continuous_actions) = (4usize, 3usize, 2usize, 2usize);
        let (embedding_dim, search_query_embedding_dim, sid_num_levels) = (2usize, 2usize, 2usize);
        let model_config = Config { hash_table: Hash { @COUNT_VALUES@ } };
        @WIDTHS@
        let request = Items { items: real.iter().enumerate().map(|(i, &q)| {
            let i = i as i32 + 1;
            let mut b = InputBuffer { candidate_embeddings: vec![f16(i); 8], candidate_search_query_embeddings: vec![i as f32; 2], @FIELD_VALUES@ };
            for (s, h) in b.candidate_post_hashes.iter_mut().enumerate() { *h = if s / 2 < q { i } else { 0 }; }
            Item { input_buffer: Some(b) }
        }).collect() };
        let length_of_input = request.items.len().min(batch_size);
        fn old<T>(rows: usize, width: usize, f: impl Fn(i32) -> T) -> Vec<T> {
            (0..rows * width).map(|k| f(-1 - (k / width) as i32)).collect()
        }
        @DECLARE@
        let mut mm: Vec<Vec<f16>> = (0..shards).map(|_| old(batch_size / shards, 8, f16)).collect();
        let mut candidate_embeddings_slices: Vec<&mut [f16]> = mm.iter_mut().map(|v| &mut v[..]).collect();
        let mut sq = old(batch_size, 8, |v| v as f32);
        {
            let candidate_search_query_embeddings_slice = Some(&mut sq[..]);
            @BORROW@
            @COPY@
        }
        let mut out = Vec::new();
        @REPORT@
        let flat: Vec<i32> = mm.iter().flatten().map(|v| v.0).collect();
        out.push(format!("mm {:?}", flat.chunks(8).map(|r| { assert!(r.iter().all(|v| v == &r[0])); r[0] }).collect::<Vec<_>>()));
        out.push(format!("query {:?}", sq.chunks(2).map(|r| { assert_eq!(r[0], r[1]); r[0] as i32 }).collect::<Vec<_>>()));
        out.push(format!("posts {:?}", b_candidate_post_hashes_slice.chunks(2).map(|r| { assert_eq!(r[0], r[1]); r[0] }).collect::<Vec<_>>()));
        out
    }
}

mod queue {
    #[derive(Clone, Copy, PartialEq, PartialOrd)] pub struct Instant(pub u64);
    #[derive(Clone, Copy, PartialEq, PartialOrd)] pub struct Duration(pub u64);
    impl Duration { pub const MAX: Duration = Duration(u64::MAX); }
    impl Instant {
        fn now() -> Instant { Instant(super::NOW.with(|n| n.get())) }
        fn saturating_duration_since(&self, o: Instant) -> Duration { Duration(self.0.saturating_sub(o.0)) }
    }
    @TRAIT@
    @EXPIRED@
    pub struct Item { pub id: usize, pub at: u64, pub deadline: Option<u64>, pub stale: super::Rc<super::RefCell<Vec<usize>>> }
    impl QueuedItem for Item {
        fn enqueue_time(&self) -> Instant { Instant(self.at) }
        fn deadline(&self) -> Option<Instant> { self.deadline.map(Instant) }
        fn on_stale_drop(self, _: Duration) { self.stale.borrow_mut().push(self.id); }
    }
    pub struct Queue { pub max_staleness: Duration }
    impl Queue {
        pub fn drain<T: QueuedItem>(&self, items: Vec<T>) -> Vec<T> {
            @DRAIN@
            fresh
        }
    }
}

mod reply {
    use super::{pb, Rc, RefCell};
    pub struct Tx(pub Rc<RefCell<Option<pb::CandidateDistributionSet>>>);
    impl Tx { fn send(self, r: Result<pb::CandidateDistributionSet, ()>) -> Result<(), ()> { *self.0.borrow_mut() = r.ok(); Ok(()) } }
    pub struct Item {
        pub candidate_set: pb::CandidateSet, pub sender: Option<Tx>, pub return_candidate_tweet_id_only: bool,
        pub return_logits_list: bool, pub return_log_map: bool, pub return_logprob: bool,
        pub requested_action_indices: Vec<u32>, pub requested_continuous_action_indices: Vec<u32>,
    }
    pub struct View<T>(pub Vec<T>);
    impl<T> View<T> { fn outer_iter(&self) -> std::slice::Iter<'_, T> { self.0.iter() } }
    pub fn run(items: Vec<Item>, responses: View<View<Vec<f32>>>, continuous_predictions: View<View<Vec<f32>>>, batch_size: usize) {
        @REPLY@
    }
}

mod table {
    use super::Metric;
    use super::rayon::prelude::*;
    use std::time::Instant;
    #[cfg(target_arch = "aarch64")]
    use std::arch::aarch64::{vld4q_u64, vst4q_u64};
    #[cfg(target_arch = "x86_64")]
    use std::arch::x86_64::{__m256i, _mm_sfence, _mm256_stream_load_si256, _mm256_stream_si256};
    static EMBEDDING_GATHER_DURATION_SECONDS: Metric = Metric;
    @TABLE@
}

struct Aligned { v: Vec<u8>, at: usize, len: usize }
impl Aligned {
    fn new(len: usize) -> Self { let v = vec![0xEEu8; len + 64]; let at = v.as_ptr().align_offset(64); Aligned { v, at, len } }
    fn get(&mut self) -> &mut [u8] { &mut self.v[self.at..self.at + self.len] }
}

fn config(H: usize, C: usize) -> ModelConfig {
    let keys = |s: &[(i64, i64)]| (s.iter().map(|k| k.0).collect::<Vec<_>>(), s.iter().map(|k| k.1).collect::<Vec<_>>());
    @KEYS@
    ModelConfig { hash_table: HashTableConfig {
        user_id_table_size: sizes.0, user_hash_scales: user.0, user_biases: user.1, user_modulus: user_m,
        item_id_table_size: sizes.1, item_hash_vocab_size: sizes.2, item_hash_scales: item.0, item_biases: item.1, item_modulus: item_m,
        author_id_table_size: sizes.3, author_hash_scales: author.0, author_biases: author.1, author_modulus: author_m,
        output_vocab_size: 2, num_continuous_actions: 1, ..Default::default()
    }, history_seq_len: H, candidate_seq_len: C, sid_num_levels: 2, ..Default::default() }
}

fn main() {
    let mut input = String::new();
    std::io::Read::read_to_string(&mut std::io::stdin(), &mut input).unwrap();
    for line in input.lines() {
        let mut words = line.split(' ');
        let op = words.next().unwrap();
        let mut int = || words.next().unwrap().parse::<i64>().unwrap();
        macro_rules! n { () => { int() as usize } }
        macro_rules! many { ($e:expr) => {{ let k = n!(); (0..k).map(|_| $e).collect::<Vec<_>>() }} }
        let mut out = String::new();
        match op {
            "hash" => {
                let (kind, id) = (int(), int());
                let h = config(1, 1).hash_table;
                for k in 0..2 {
                    let v = match kind { 0 => h.hash_user_id(id, k), 1 => h.hash_item_id(id, k), _ => h.hash_author_id(id, k) };
                    write!(out, "{v} ").unwrap();
                }
            }
            "req" => {
                let (H, C, has_sequence, sequence_user, user) = (n!(), n!(), int() != 0, int() as u64, int() as u64);
                let events = many!((int() != 0, int(), int(), int() as i32));
                let mode = int();
                let batches = many!(many!((int(), int(), int() as i32)));
                let cands = many!((int() as u64, int() as u64));
                STREAM.with(|s| *s.borrow_mut() = (mode >= 3).then(|| batches.iter().map(|b| {
                    let ids = |f: fn(&(i64, i64, i32)) -> i64| Box::new(Prim { v: b.iter().map(f).collect::<Vec<_>>() }) as Box<dyn Array>;
                    let mut cols: Vec<(String, Box<dyn Array>)> = vec![
                        (PRODUCT_SURFACE_SEQ_COLUMN.into(), Box::new(Prim { v: b.iter().map(|e| e.2).collect::<Vec<_>>() })),
                        ("semanticId".into(), Box::new(FixedSizeListArray { rows: b.iter().map(|e| Rc::new(Prim { v: vec![e.2, e.2 + 1] }) as Rc<dyn Array>).collect() })),
                    ];
                    if mode != 4 { cols.push(("tweetId".into(), ids(|e| e.0))); }
                    if mode != 5 { cols.push(("authorId".into(), ids(|e| e.1))); }
                    else { cols.push(("authorId".into(), Box::new(Prim { v: b.iter().map(|e| e.1 as i32).collect::<Vec<_>>() }))); }
                    RecordBatch { rows: b.len(), cols }
                }).collect()));
                let sequence = pb::UserActionSequence { user_id: sequence_user, user_actions_data: Some(pb::Container { data: Some(
                    xai_recsys_proto::user_action_sequence_data_container::Data::OrderedAggregatedUserActionsList(pb::EventList {
                        aggregated_user_actions: events.iter().map(|e| pb::Event {
                            tweet_info: e.0.then(|| pb::TweetInfo { tweet_id: e.1 as u64, author_id: e.2 as u64, semantic_ids: vec![e.3, e.3 + 1], ..Default::default() }),
                            actions: vec![pb::Action { action_name: 1, user_action_meta: Some(pb::Meta { product_surface: e.3, ..Default::default() }) }],
                            impressed_time_ms: 0 }).collect() })) }) };
                let set = pb::CandidateSet { user_id: user, candidates: cands.iter().map(|c| pb::TweetInfo { tweet_id: c.0, author_id: c.1, ..Default::default() }).collect(), product_surface: 0 };
                let wire = Wire { sequences: if has_sequence { vec![sequence] } else { vec![] },
                    columnar_sequences: match mode { 0 => vec![], 1 => vec![vec![]], _ => vec![vec![1]] } };
                let b = block_on(choose(wire, set, &config(H, C)));
                write!(out, "{} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {}", b.num_history, b.user_hashes, b.history_post_hashes, b.history_auth_hashes,
                    b.history_product_surfaces, b.history_semantic_ids, b.history_post_ids, b.candidate_post_hashes, b.candidate_auth_hashes, b.num_real_candidates(2, C)).unwrap();
            }
            "batch" => {
                let (size, shards) = (n!(), n!());
                out = batch::run(size, shards, many!(n!())).join("; ");
            }
            "queue" => {
                let (now, limit) = (int() as u64, int());
                NOW.with(|n| n.set(now));
                let stale = Rc::new(RefCell::new(Vec::new()));
                let mut id = 0;
                let items = many!({ id += 1; let (d, at) = (int(), int() as u64);
                    queue::Item { id, at, deadline: (d >= 0).then_some(d as u64), stale: stale.clone() } });
                let q = queue::Queue { max_staleness: if limit < 0 { queue::Duration::MAX } else { queue::Duration(limit as u64) } };
                let fresh: Vec<usize> = q.drain(items).iter().map(|i| i.id).collect();
                write!(out, "{fresh:?} {:?}", stale.borrow()).unwrap();
            }
            "reply" => {
                let (slots, actions, rows, size) = (n!(), n!(), n!(), n!());
                let boxes = RefCell::new(Vec::new());
                let items = many!({
                    let (user, form, id_only) = (int() as u64, int(), int() != 0);
                    let cands = many!(int() as u64);
                    let wanted = many!(int() as u32);
                    let got = Rc::new(RefCell::new(None));
                    boxes.borrow_mut().push(got.clone());
                    reply::Item {
                        candidate_set: pb::CandidateSet { user_id: user, candidates: cands.iter().map(|&c| pb::TweetInfo { tweet_id: c, author_id: c + 1, ..Default::default() }).collect(), product_surface: 0 },
                        sender: Some(reply::Tx(got)), return_candidate_tweet_id_only: id_only, return_logits_list: form == 0,
                        return_log_map: form == 1, return_logprob: form == 2, requested_action_indices: wanted.clone(),
                        requested_continuous_action_indices: wanted }
                });
                let cube = |sign: f32| reply::View((0..rows).map(|i| reply::View((0..slots).map(|j|
                    (0..actions).map(|k| sign * (1 + i * 10000 + j * 100 + k) as f32).collect()).collect())).collect());
                reply::run(items, cube(1.0), cube(-1.0), size);
                let int = |v: &Vec<f32>| v.iter().map(|x| if x.is_infinite() { 0 } else { *x as i64 }).collect::<Vec<_>>();
                let pairs = |m: &BTreeMap<u32, f32>| m.iter().map(|(k, v)| (*k, *v as i64)).collect::<Vec<_>>();
                for got in boxes.borrow().iter() {
                    match &*got.borrow() {
                        None => out.push_str("dropped; "),
                        Some(r) => {
                            write!(out, "user {}", r.user_id).unwrap();
                            for e in &r.candidate_distributions {
                                let c = e.candidate.as_ref().unwrap();
                                write!(out, " [{} {} {:?} {:?} {:?} {:?} {:?} {:?}]", c.tweet_id, c.author_id, int(&e.requested_action_logits), pairs(&e.index_to_logits),
                                    pairs(&e.index_to_continuous_values), int(&e.top_log_probs), int(&e.logits), int(&e.continuous_actions_values)).unwrap();
                            }
                            out.push_str("; ");
                        }
                    }
                }
            }
            "gather" => {
                let (rows, shards, threads, size) = (n!(), n!(), n!(), n!());
                let idx = many!(int() as u32);
                let mut t = Aligned::new(rows * size);
                for (k, b) in t.get().iter_mut().enumerate() { *b = (k / size * 7 + k % size * 3) as u8; }
                let mut bufs: Vec<Aligned> = (0..shards).map(|_| Aligned::new(idx.len() / shards * size)).collect();
                let mut slices: Vec<&mut [u8]> = bufs.iter_mut().map(|b| b.get()).collect();
                table::embedding_gather_into(t.get(), &idx, &mut slices, size, threads).unwrap();
                let table: Vec<&[u8]> = t.get().chunks(size).map(|r| &*r).collect();
                let found: Vec<Vec<i64>> = slices.iter().map(|s| s.chunks(size).map(|r|
                    table.iter().position(|t| t == &r).map_or(-1, |p| p as i64)).collect()).collect();
                write!(out, "{found:?}").unwrap();
            }
            _ => unreachable!(),
        }
        println!("{op} {out}");
    }
}
"""


def rust_program(src):
    """X's text for each step, placed into the harness above."""
    util, engine = src[UTIL], src[ENGINE]
    proto = rust_fn(util, "    pub fn compute_for_item(", "    ")
    columnar = rust_fn(util, "    pub fn compute_from_columnar_bytes(", "    ")
    ready = "        let num_user_hashes = "
    columnar = cut(columnar, ready, "        let history_ad_row_mask = if ")
    # The no-rows arm fills about sixty unrelated fields. Keep the ones compared here.
    arm = cut(columnar, "            _ => {\n                let user_features", "        let num_rows = batch.num_rows();")
    for field in ("user_hashes", "history_post_hashes", "history_auth_hashes", "history_product_surfaces"):
        assert re.search(rf"^ +{field},$", arm, re.M) and not re.search(rf"\b{field}\s*\[", arm), field
    for text in ("num_history: 0,", "history_post_ids: vec![0i64; history_seq_len],",
                 "history_semantic_ids: vec![0u16; history_seq_len * sid_num_levels],"):
        assert arm.count(text) == 1, text
    columnar = columnar.replace(arm, """            _ => return Ok(Self { user_hashes, history_post_hashes, history_auth_hashes,
                history_product_surfaces, candidate_post_hashes, candidate_auth_hashes, candidate_semantic_ids, num_history: 0,
                history_post_ids: vec![0i64; history_seq_len],
                history_semantic_ids: vec![0u16; history_seq_len * sid_num_levels] }),
        };
""")

    quick = cut(engine, "impl PrepareBatch<PredictRequestBatch> for RankingBatchPrep {", "\nstruct RetrievalBatchPrep")
    copy = cut(quick, "            user_hashes_slice\n", "\n        });\n\n        let history_hist")
    targets = copy_targets(quick, copy)
    counts = sorted(set(re.findall(r"model_config\.hash_table\.(\w+);", copy)))
    fields = {field: width for _, width, field in targets}
    optional = {v for v, _, _ in targets if re.search(rf"= {v}\b|\({v},", copy)}
    moved = {v for v in optional if re.search(rf"Some\(sl\) = {v}\b", copy)}

    consts = "\n".join(f'const {c}: &str = "{c}";' for c in sorted(set(re.findall(
        r'(?:batch, |^ +)(\b[A-Z_0-9]+_COLUMN)\b', columnar, re.M)))) + """
const WEB_CONV_RANKED_URL_ID_COLUMNS: [&str; 1] = ["rankedUrl"];
const WEB_CONV_TIME_ON_SITE_INFERRED_MS_SEQ: usize = 0;
const WEB_CONV_TIME_ON_SITE_MEASURED_MS_SEQ: usize = 0;"""
    reply = cut(engine, "                for (i, ((mut item, response), cont_pred_batch)) in items", "                let duration = start.elapsed();\n                PREDICT_REPLY_LATENCY")
    table = src[TABLE]
    keys = "".join(f"    let {n} = keys(&{[tuple(p) for p in pairs]}); let {n}_m = {m};\n" for n, (pairs, m) in KEYS.items())
    parts = {
        "COLUMN_CONSTS": consts,
        "NUM_REAL": rust_fn(util, "    pub fn num_real_candidates(", "    "),
        "CANDIDATES": cut(rust_fn(util, "    fn new_with_candidates(", "    "), "        let num_author_hashes = ", "        if sid_num_levels > 0 {"),
        "PROTO": cut(proto, ready, "        let history_ad_row_mask = if "),
        "COLUMNAR": columnar,
        "POP": cut(engine, "        let sequence = request.sequences.pop();", "        let mut candidate_set = match request.candidate_sets.pop()", 2),
        "CHOOSE": cut(cut(engine, "async fn handle_request(", "\npub trait PrepareBatch"), "    let mut input_buffer = if let Some(ref columnar_bytes)", "    if let Some(reply) = &reply {"),
        "FIELDS": ", ".join(f"{f}: Vec<i32>" for f in fields),
        "FIELD_VALUES": ", ".join(f"{f}: vec![i; {w}]" for f, w in fields.items()),
        "COUNTS": ", ".join(f"{c}: usize" for c in counts),
        "COUNT_VALUES": ", ".join(f"{c}: 2" for c in counts),
        "WIDTHS": "".join(f"let {short(copy, c)} = 2usize;\n" for c in counts),
        "DECLARE": "".join(f"let mut b_{v} = old(batch_size, {w}, |v| v);\n" for v, w, _ in targets),
        "BORROW": "".join(f"let {'' if v in moved else 'mut '}{v} = {'Some(&mut b_' + v + '[..])' if v in optional else '&mut b_' + v + '[..]'};\n" for v, _, _ in targets),
        "COPY": copy,
        "REPORT": "".join(f'out.push(format!("{f} {{:?}}", b_{v}.chunks({w}).map(|r| {{ assert!(r.iter().all(|v| v == &r[0])); r[0] }}).collect::<Vec<_>>()));\n'
                          for v, w, f in targets if f != "candidate_post_hashes"),
        "TRAIT": cut(src[QUEUE], "pub trait QueuedItem {", "fn is_expired"),
        "EXPIRED": rust_fn(src[QUEUE], "fn is_expired<"),
        "DRAIN": cut(src[QUEUE], "        let now = Instant::now();\n        let mut fresh", "        fresh\n    }"),
        "REPLY": reply,
        "TABLE": cut(table, "fn copy_rows_generic(", "\n#[pyfunction]\npub fn embedding_gather<'py>("),
        "KEYS": keys + f"    let sizes = {tuple(SIZES.values())};",
    }
    program = RUST_STUBS + rust_fn(util, "fn typed_column<") + rust_fn(util, "pub fn stamp_semantic_ids(") \
        + rust_fn(util, "pub fn repeat_query_into(") + cut(src[CONFIG], "impl HashTableConfig {", "\n}\n") + "\n}\n" + RUST_ENGINE
    for name, text in parts.items():
        assert f"@{name}@" in program, name
        program = program.replace(f"@{name}@", text)
    return program, [f for _, _, f in targets if f != "candidate_post_hashes"]


def short(copy, count):
    return re.search(rf"let (\w+) = model_config\.hash_table\.{count};", copy)[1]


def copy_targets(quick, copy):
    """(buffer, row width, request field) for every plain row copy. Each buffer must be the server
    array of the same name as the field, so a crossed pair fails here."""
    row = r"\s*\.par_chunks_exact_mut\(([^;]*?)\)\s*\.take\(length_of_input\)\s*\.zip\(request\.items\.par_iter\(\)\)\s*" \
          r"\.for_each\(\|\(\w+, item\)\| \{\s*if let Some\(ref \w+\) = item\.input_buffer \{\s*\w+\s*\.copy_from_slice\(&\w+\.(\w+)\);"
    found = re.findall(r"(\w+_slice)" + row, copy)
    found += re.findall(r"let Some\((?:ref mut )?sl\) = (\w+_slice)\s*\{\s*sl" + row, copy)
    found += [(v, w, f) for v, w, f in re.findall(r"copy_perceived_i32!\((\w+), ([^;]*), (\w+)\);", copy)]
    copies = copy.count(".copy_from_slice(&") - 1 + copy.count("copy_perceived_i32!(")  # minus macro body, multimodal row
    assert len(found) == copies - 1 and len({v for v, _, _ in found}) == len(found), (len(found), copies)
    for v, _, field in found:
        source = re.search(rf"let (?:mut )?{v} = (\w+)\s*\.as_(?:mut|slice_mut)\(\)", quick)[1]
        array = re.search(rf"let mut {source} = self\s*\.(\w+)\s*\.(?:bind|as_ref)", quick)[1]
        assert array.replace("post_sids", "semantic_ids") == field, (array, field)
    return found


# --- Lean side -----------------------------------------------------------------

LEAN_DRIVER = r"""
import Serving
open Serving

abbrev P := StateM (List Int)
def int : P Int := do let xs ← get; set xs.tail; pure (xs.headD 0)
def nat : P Nat := return (← int).toNat
def many (p : P α) : P (List α) := do (List.range (← nat)).mapM fun _ => p

@KEYS@

def item (id : Int) : List Int := itemKeys.map (rustHash · bucketsSize (65 + userSize) id)
def author (id : Int) : List Int := authorKeys.map (rustHash · authorSize (65 + userSize + itemSize) id)
def user (id : Int) : List Int := userKeys.map (rustHash · userSize 65 id)

def hash : P String := do
  let kind ← int; let id ← int
  let h := if kind = 0 then user id else if kind = 1 then item id else author id
  pure (String.join (h.map (s!"{·} ")))

def hashTrain : P String := do
  let kind ← int; let id ← int
  let h := if kind = 0 then userKeys.map (trainHash · userSize 65 id)
    else if kind = 1 then itemKeys.map (trainHash · bucketsSize (65 + userSize) id)
    else authorKeys.map (trainHash · authorSize (65 + userSize + itemSize) id)
  pure (String.join (h.map (s!"{·} ")))

def req : P String := do
  let H ← nat; let C ← nat; let has ← int; let seqUser ← int; let setUser ← int
  let events ← many (do pure ((← int) != 0, ((← int), (← int)), (← int)))
  let mode ← int
  let batches ← many (many (do pure (((← int), (← int)), (← int))))
  let cands ← many (do pure ((← int), (← int)))
  let events := if has = 0 then [] else events
  let seqUser := if has = 0 then 0 else seqUser
  let columnar : Option Arrow := if mode ≤ 1 then none else if mode = 2 then some .broken
    else some (.batches (batches.map (·.map (·.1))))
  let first := batches.head?.getD []
  let cols : Columns := {
    rows := first.length
    tweet := if mode = 4 then none else some (first.map (·.1.1))
    author := if mode = 5 then none else some (first.map (·.1.2)) }
  let option := events.map fun e => if e.1 then some e.2.1 else none
  let hist {β : Type} [BEq β] (zero : β) (f : Ids → β) : Nat × List β :=
    let a := if mode ≤ 2 then protoHistory H zero f option else columnarHistory H zero f cols
    -- The one-definition form used by the boundary theorem must agree as well.
    let b := history H zero f columnar (option.map protoIds)
    if mode ≥ 4 ∨ (a.1 == b.1 ∧ a.2 == b.2) then a else (0, [])
  let rich := if mode ≤ 2 then events.map (fun e => (if e.1 then e.2.1 else (0, 0), e.2.2))
    else if mode = 3 then first else []
  let payload {β : Type} (zero : β) (f : Int → β) := (packed H zero (usable ·.1) (f ·.2) (window H rich)).2
  let posts := hist [0, 0] (item ·.1)
  let candPosts := candidateRow C [0, 0] (item ·.1) cands
  pure s!"{posts.1} {user (viewer columnar setUser seqUser)} {posts.2.flatten} {(hist [0, 0] (author ·.2)).2.flatten} \
{payload 0 id} {(payload [0, 0] fun p => [p + 1, p + 2]).flatten} {(hist 0 (·.1)).2} {candPosts.flatten} {(candidateRow C [0, 0] (author ·.2) cands).flatten} \
{queried (candidateRow C 0 (fun c => (item c.1).headD 0) cands)}"

def fields : List String := @FIELDS@

def batch : P String := do
  let size ← nat; let shards ← nat; let real ← many nat
  let old := (List.range size).map fun (r : Nat) => (-1 - r : Int)
  let ids := (List.range real.length).map fun (i : Nat) => (i + 1 : Int)
  let plain := toString (copyRows old ids)
  let mm := (List.range shards).flatMap (shardRows (size / shards) 0 ids (old.take (size / shards)))
  let slots := real.mapIdx fun (i : Nat) q => candidateRow 4 (0 : Int) (fun _ => (i + 1 : Int)) (List.replicate q ())
  let query := (copyRows (List.replicate size [0, 0, 0, 0]) (slots.map fun s =>
    candidateRow 4 0 (fun _ => s.headD 0) (List.replicate (queried s) ()))).flatten
  let posts := (copyRows (old.map (List.replicate 4)) slots).flatten
  pure ("; ".intercalate (fields.map (fun f => s!"{f} {plain}") ++ [s!"mm {mm}", s!"query {query}", s!"posts {posts}"]))

def queue : P String := do
  let now ← nat; let limit ← int
  let items ← many (do pure ((← int), (← nat)))
  let opt (x : Int) := if x < 0 then none else some x.toNat
  let ids := items.mapIdx fun i x => (i + 1, isExpired (opt limit) (opt x.1) x.2 now)
  let scores := (ids.filter (!·.2)).map fun x => ((x.1 : Int), ([] : List Unit))
  let out := (outcomes (·.2) scores ids).zip ids
  let fresh := out.filterMap fun | (.scored u _, _) => some u | _ => none
  let stale := out.filterMap fun | (.expired, x) => some x.1 | _ => none
  pure s!"{fresh} {stale}"

def entry (a : Int × Bool × List Nat) (r : Request Int) (c : Int) (d k : List Int) : String :=
  let (form, idOnly, wanted) := a
  let ignore := r.user * 0
  let a := if form = 0 then logitsList 0 wanted d else []
  let m := if form = 1 then logitsMap wanted d else []
  let q := if form ≤ 1 then logitsMap wanted.eraseDups.mergeSort k else []
  let p := if form = 2 then d else []
  let l := if form = 3 then d else []
  let v := if form ≥ 2 then k else []
  s!" [{c + ignore} {if idOnly then 0 else c + 1} {a} {m} {q} {p} {l} {v}]"

def reply : P String := do
  let slots ← nat; let actions ← nat; let rows ← nat; let size ← nat
  let items ← many (do pure ((← int), (← int), (← int) != 0, (← many int), (← many nat)))
  let cube (sign : Int) := (List.range rows).map fun (i : Nat) => (List.range slots).map fun (j : Nat) =>
    (List.range actions).map fun (k : Nat) => sign * (1 + i * 10000 + j * 100 + k)
  let one (x : Int × Int × Bool × List Int × List Nat) (o : List (List Int) × List (List Int)) :=
    replyBatch (entry (x.2.1, x.2.2.1, x.2.2.2.2)) 1 [⟨x.1, x.2.2.2.1⟩] [o]
  let outs := (cube 1).zip (cube (-1))
  -- `replyBatch` decides who is answered. `one` adds each request's own options.
  let who := (replyBatch (fun _ _ _ _ => ()) size (items.map fun x => ⟨x.1, x.2.2.2.1⟩) outs).length
  let answers := ((items.zip outs).take who).flatMap fun x => one x.1 x.2
  pure (String.join (answers.map (fun a => s!"user {a.1}{String.join a.2}; ") ++
    List.replicate (items.length - who) "dropped; "))

def gatherOp : P String := do
  let rows ← nat; let shards ← nat; let threads ← nat; let _ ← nat; let idx ← many nat
  pure (toString (gather id rows shards threads idx))

def bucket : P String := do
  let n ← nat; let bs ← many nat
  pure (toString (selectBucket bs n))

def demo : P String := do
  let n ← int; let d ← int
  pure (toString (demoScore (mkRat n d.toNat)))

def pack : P String := do
  let B ← nat; let pre ← nat; let C ← nat; let real ← many nat
  let r := (real.getD · 0)
  let us := List.range real.length
  pure s!"{(List.range (real.length + 1)).map (cu B pre C r)} {us.map fun u => histLen B (pre + C) (r u)} \
{us.flatMap fun u => (List.range (r u)).map (histPos B pre C r u)} {us.flatMap fun u => (List.range C).map (candPos B pre C r u)}"

def main (args : List String) : IO Unit := do
  for line in ← IO.FS.lines args.head! do
    let words := (line.splitOn " ").filter (· ≠ "")
    let ints := words.tail.filterMap String.toInt?
    let op := words.headD ""
    let p := match op with
      | "hash" => hash | "train" => hashTrain | "req" => req | "batch" => batch | "queue" => queue
      | "reply" => reply | "gather" => gatherOp | "bucket" => bucket | "demo" => demo | "pack" => pack
      | _ => pure "?"
    IO.println s!"{op} {(p.run ints).1}"
"""


def lean_driver(fields):
    keys = "".join(f"def {n}Keys : List HashKey := [{', '.join(f'⟨{s}, {b}, {m}⟩' for s, b in pairs)}]\n"
                   for n, (pairs, m) in KEYS.items())
    keys += "".join(f"def {n}Size : Nat := {v}\n" for n, v in SIZES.items())
    return LEAN_DRIVER.replace("@KEYS@", keys).replace("@FIELDS@", "[" + ", ".join(f'"{f}"' for f in fields) + "]")


# --- A small numpy for X's Python packing and hashing -----------------------------

class I64(int):
    """int64 with wrapping, as numba compiles it. `%` floors, like numba's."""
    def __new__(cls, x):
        return int.__new__(cls, (int(x) + 2**63) % 2**64 - 2**63)
    __mul__ = __rmul__ = lambda a, b: I64(int(a) * int(b))
    __add__ = __radd__ = lambda a, b: I64(int(a) + int(b))
    __mod__ = lambda a, b: I64(int(a) % int(b))
    __sub__ = lambda a, b: I64(int(a) - int(b))


def prod(xs):
    n = 1
    for x in xs:
        n *= x
    return n


class ND:
    """Row-major array. Reshaping shares storage, as numpy does for whole arrays."""

    def __init__(self, shape, data):
        self.shape, self.data = tuple(shape), data
        assert prod(self.shape) == len(data), (shape, len(data))

    ndim = property(lambda s: len(s.shape))
    size = property(lambda s: len(s.data))
    dtype = property(lambda s: "int")
    __len__ = lambda s: s.shape[0]
    __hash__ = None

    def ravel(self):
        return self.reshape(-1)

    def astype(self, dtype, copy=True):
        return ND(self.shape, [int(x) for x in self.data])

    def reshape(self, *shape):
        shape = list(shape[0]) if len(shape) == 1 and isinstance(shape[0], tuple) else list(shape)
        if -1 in shape:
            known = -prod(shape)
            shape[shape.index(-1)] = len(self.data) // known if known else 0
        return ND(shape, self.data)

    def _where(self, key):
        """Shape of the selection, and the flat offset of each selected element."""
        key = list(key if isinstance(key, tuple) else (key,))
        key += [slice(None)] * (self.ndim - sum(k is not None for k in key))
        arrays = [k for k in key if isinstance(k, ND)]
        common = broadcast(*[a.shape for a in arrays]) if arrays else ()
        shape, terms, axis, placed = [], [], 0, None
        steps = [prod(self.shape[i + 1:]) for i in range(self.ndim)]
        for k in key:
            if k is None:
                shape.append(1)
                continue
            if isinstance(k, slice):
                r = range(*k.indices(self.shape[axis]))
                terms.append((len(shape), [i * steps[axis] for i in r]))
                shape.append(len(r))
            elif isinstance(k, ND):
                if placed is None:
                    placed = len(shape)
                    shape += common
                assert all(-self.shape[axis] <= i < self.shape[axis] for i in k.data)
                terms.append((None, [i % self.shape[axis] * steps[axis] for i in spread(k, common)]))
            else:
                assert -self.shape[axis] <= k < self.shape[axis]
                terms.append((-1, k % self.shape[axis] * steps[axis]))
            axis += 1
        offsets = []
        for idx in indices(shape):
            n = 0
            for at, t in terms:
                if at == -1:
                    n += t
                elif at is None:
                    c = 0
                    for i, d in zip(idx[placed:placed + len(common)], common):
                        c = c * d + i
                    n += t[c]
                else:
                    n += t[idx[at]]
            offsets.append(n)
        return shape, offsets

    def __getitem__(self, key):
        shape, at = self._where(key)
        got = [self.data[i] for i in at]
        return ND(shape, got) if shape else got[0]

    def __setitem__(self, key, value):
        shape, at = self._where(key)
        vals = spread(value, shape) if isinstance(value, ND) else [value] * len(at)
        for i, v in zip(at, vals):
            self.data[i] = v

    def _op(self, other, f):
        if not isinstance(other, ND):
            return ND(self.shape, [f(a, other) for a in self.data])
        shape = broadcast(self.shape, other.shape)
        return ND(shape, [f(a, b) for a, b in zip(spread(self, shape), spread(other, shape))])

    __add__ = __radd__ = lambda s, o: s._op(o, lambda a, b: a + b)
    __mul__ = __rmul__ = lambda s, o: s._op(o, lambda a, b: a * b)
    __sub__ = lambda s, o: s._op(o, lambda a, b: a - b)
    __rsub__ = lambda s, o: s._op(o, lambda a, b: b - a)
    __floordiv__ = lambda s, o: s._op(o, lambda a, b: a // b)
    __ne__ = lambda s, o: s._op(o, lambda a, b: a != b)
    __eq__ = lambda s, o: s._op(o, lambda a, b: a == b)
    __neg__ = lambda s: s._op(0, lambda a, _: -a)

    def sum(self, axis=None):
        if axis is None:
            return sum(self.data)
        assert axis == self.ndim - 1
        n = self.shape[-1]
        return ND(self.shape[:-1], [sum(self.data[i * n:i * n + n]) for i in range(prod(self.shape[:-1]))])


def indices(shape):
    out = [()]
    for d in shape:
        out = [i + (j,) for i in out for j in range(d)]
    return out


def broadcast(*shapes):
    n = max(map(len, shapes))
    padded = [(1,) * (n - len(s)) + tuple(s) for s in shapes]
    out = tuple(next((d for d in ds if d != 1), 1) for ds in zip(*padded))
    assert all(d in (1, o) for s in padded for d, o in zip(s, out)), shapes
    return out


def spread(a, shape):
    s = (1,) * (len(shape) - a.ndim) + a.shape
    assert all(d in (1, o) for d, o in zip(s, shape)), (a.shape, shape)
    out = []
    for idx in indices(shape):
        n = 0
        for i, d in zip(idx, s):
            n = n * d + (i if d > 1 else 0)
        out.append(a.data[n])
    return out


def _concat(parts, axis=0):
    if axis == 0:
        assert all(p.ndim == 1 for p in parts)
        return ND((sum(p.size for p in parts),), [x for p in parts for x in p.data])
    assert axis == 1 and all(p.ndim == 2 for p in parts)
    rows = parts[0].shape[0]
    data = [x for r in range(rows) for p in parts for x in p.data[r * p.shape[1]:(r + 1) * p.shape[1]]]
    return ND((rows, sum(p.shape[1] for p in parts)), data)


def _cumsum(a, axis=None, dtype=None):
    n = a.shape[-1]
    assert a.ndim == 1 or axis == 1
    out = []
    for r in range(a.size // n if n else 0):
        t = 0
        for x in a.data[r * n:r * n + n]:
            t += x
            out.append(t)
    return ND(a.shape, out)


def _take(a, idx, axis, mode, out):
    assert axis == 0 and mode == "clip"
    w = prod(a.shape[1:])
    out.data[:] = [x for i in idx.data for x in a.data[min(max(i, 0), a.shape[0] - 1) * w:][:w]]


def _repeat(a, n):
    ns = n.data if isinstance(n, ND) else [n] * a.size
    assert a.ndim == 1 and len(ns) == a.size
    out = [x for x, k in zip(a.data, ns) for _ in range(k)]
    return ND((len(out),), out)


def _filled(value):
    def make(shape, dtype=None):
        shape = shape if isinstance(shape, tuple) else (shape,)
        return ND(shape, [value] * prod(shape))
    return make


FAKE_NUMPY = SimpleNamespace(
    ndarray=ND, int32="int32", intp="intp", float32="float32", bool_="bool", int64="int64",
    zeros=_filled(0), ones=_filled(1), empty=_filled(None), concatenate=_concat, cumsum=_cumsum, take=_take,
    repeat=_repeat, tile=lambda a, n: ND((a.size * n,), a.data * n), asarray=lambda a: a,
    arange=lambda n, dtype=None: ND((n,), list(range(n))),
    array_equal=lambda a, b: a.shape == b.shape and a.data == b.data,
    flatnonzero=lambda a: (lambda xs: ND((len(xs),), xs))([i for i, x in enumerate(a.data) if x]),
    count_nonzero=lambda a, axis: (a != 0).sum(axis=axis),
    where=lambda c, a, b: ND(c.shape, [x if t else y for t, x, y in zip(
        c.data, spread(a, c.shape) if isinstance(a, ND) else [a] * c.size,
        spread(b, c.shape) if isinstance(b, ND) else [b] * c.size)]),
)


def trainer_hash(src, np, array, jit):
    """X's Python hash class, with the check's sizes. Returns ids, kind -> two hashes per ID."""
    ns = {"np": np}
    exec(py_defs(src[HASHES], ["_hash_ids_batch"]), ns)
    ns["_hash_ids_batch"] = jit(ns["_hash_ids_batch"])
    exec(py_defs(src[HASHES], ["offset_user", "offset_item", "offset_author", "get_user_hash", "get_item_hash", "get_author_hash"], "HashTable"), ns)
    names = [n for n in ns if n.startswith(("offset_", "get_"))]
    keys = {"user_id_table_size": SIZES["user"], "item_id_table_size": SIZES["item"],
            "author_id_table_size": SIZES["author"], "effective_item_hash_buckets": SIZES["buckets"]}
    for n, attr in (("user", "usr"), ("item", "itm"), ("author", "aut")):
        pairs, keys[f"{n}_modulus"] = KEYS[n]
        keys[f"num_{n}_hashes"] = 2
        for part, i in (("scales", 0), ("bias", 1)):
            keys[f"_{attr}_{part}"] = array([p[i] for p in pairs])
    table = type("HashTable", (), {n: ns[n] for n in names})()
    table.hash_keys = SimpleNamespace(**keys)
    methods = [table.get_user_hash, table.get_item_hash, table.get_author_hash]
    return lambda kind, ids: methods[kind](array(ids))


def packer(src, np, array):
    """X's `pack_batch`, called as the server calls it. Returns the line Lean prints."""
    ns = {"np": np, "cast": lambda _, x: x, "RecsysFeaturesBatch": dict, "PACK_BLOCK_SIZE": 128,
          "PostSeq": dict, "SequencePackedLayout": SimpleNamespace, "long_term_author_profile": SimpleNamespace(present=lambda b: {})}
    exec(py_defs(src[PACKING], ["pack_batch"]), ns)
    alloc = SimpleNamespace(empty=lambda shape, dtype: np.zeros(shape, dtype="int64"))

    def run(devices, B, pre, C, H, lens, cands, users):
        n = len(lens)
        # Event t of user u is u * 1000 + t + 1, so every token can be traced back.
        hist = [[u * 1000 + t + 1 if t < r else 0 for t in range(H)] for u, r in enumerate(lens)]
        posts = [[u * 1000 + j + 1 if j < c else 0 for j in range(C)] for u, c in enumerate(cands)]
        cube = lambda rows, w: array([x for r in rows for x in r]).reshape(n, w, 1)
        blank = lambda: array([0] * n).reshape(n, 1)
        batch = {"user_hashes": array(users).reshape(n, 1), "user_ip_hashes": blank(), "num_positive_candidates": None,
                 "history_seq": {"post_hashes": cube(hist, H)}, "candidate_seq": {"post_hashes": cube(posts, C)},
                 **{f"user_{k}": blank() for k in ("categorical_features", "bool_features", "float_features", "int64_features", "installed_apps_multihot")}}
        out = ns["pack_batch"](batch, devices, pre, None, None, block_size=B, alloc=alloc)
        flat = lambda a: [int(x) for x in a.reshape(-1).tolist()] if hasattr(a, "tolist") else [int(x) for x in a.data]
        layout, per = out["packing_layout"], n // devices
        lines = []
        for d in range(devices):
            row = lambda a: (lambda xs: xs[d * len(xs) // devices:(d + 1) * len(xs) // devices])(flat(a))
            cu, seg, hpos, cpos = map(row, (layout.cu_seqlens, layout.segment_ids, layout.history_positions, layout.candidate_positions))
            tokens, slots = row(out["history_seq"]["post_hashes"]), row(out["candidate_seq"]["post_hashes"])
            mine = range(d * per, (d + 1) * per)
            real = [lens[u] if users[u] else 0 for u in mine]
            # Identity: the packed history is each user's events in order, and candidate slots do not move.
            assert [t for t in tokens if t] == [u * 1000 + t + 1 for u, r in zip(mine, real) for t in range(r)]
            assert slots == [x for u in mine for x in posts[u]]
            # A position is stored exactly where a token is, and the mask marks exactly the real tokens.
            assert [p for p, t in zip(hpos, tokens) if t] == [p for p in hpos if p]
            want = [0] * len(seg)
            for k, u in enumerate(mine):
                for p in range(pre):
                    want[cu[k] + p] = int(users[u] != 0)
            for p in hpos:
                want[p] = 1 if p else want[p]
            for p, x in zip(cpos, slots):
                want[p] = -int(x != 0)
            assert seg == want and [int(x) for x in row(layout.padding_mask)] == [int(x != 0) for x in seg]
            hist_len = [cu[k + 1] - cu[k] - pre - C for k in range(per)]
            lines.append((f"pack {line(B, pre, C, real)}", f"pack {cu} {hist_len} {[p for p in hpos if p]} {cpos}"))
        return lines
    return run


# --- Source facts that need no execution -----------------------------------------

def embedding_layout(src):
    """The forward pass must cut the joined lookup at the borders where the six groups were joined."""
    tree = ast.parse(src[H2D])
    lookup = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "lookup_h2d_embeddings")
    fields = {n.targets[0].id: ast.unparse(n.value) for n in ast.walk(lookup)
              if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name) and n.targets[0].id.endswith("_src")}
    joined = next(n.value.elts for n in lookup.body if isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) == "segments")
    order = [fields[ast.unparse(e).split(".")[0]] for e in joined] + ["batch['user_ip_hashes']"]
    assert "segments.append(user_ip_src.reshape(total_batch, -1))" in ast.unparse(lookup)
    assert all(ast.unparse(e).endswith(".reshape(total_batch, -1)") for e in joined)
    assert "combined_indices = np.concatenate(segments, axis=1).reshape(-1)" in ast.unparse(lookup)
    names = ["history_post", "history_author", "candidate_post", "candidate_author", "user", "user_ip"]
    assert order == ["batch['history_seq']['post_hashes']", "batch['history_seq']['auth_hashes']", "batch['candidate_seq']['post_hashes']",
                     "batch['candidate_seq']['auth_hashes']", "batch['user_hashes']", "batch['user_ip_hashes']"], order

    build = next(n for n in ast.walk(ast.parse(src[RUNNER])) if isinstance(n, ast.FunctionDef) and n.name == "_build_and_register_forward_jit")
    calls = [n for n in ast.walk(build) if isinstance(n, ast.Call) and ast.unparse(n.func) == "RecsysEmbeddings"]
    slices = next(n for n in ast.walk(build) if isinstance(n, ast.Call) and ast.unparse(n.func) == "EmbeddingSlices")
    end = next(n for n in ast.walk(build) if isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) == "_user_end")
    assert len(calls) == 2
    rng, seen = random.Random(3), 0
    for call in calls:
        for _ in range(20):
            sizes = [rng.randint(1, 50) for _ in names]
            env = dict(zip(["_hist_post_seq", "_hist_auth_seq", "_cand_post_seq", "_cand_auth_seq", "_user_seq", "_ip_seq"], sizes))
            env |= {"_cand_post_keep": sizes[2], "_cand_auth_keep": sizes[3]}
            ev = lambda e: eval(compile(ast.Expression(e), "upstream", "eval"), {}, env)
            env["_user_end"] = ev(end.value)
            env["sl"] = SimpleNamespace(**{k.arg: ev(k.value) for k in slices.keywords})
            start = 0
            for name, size in zip(names, sizes):
                value = next(k.value for k in call.keywords if k.arg == name + "_embeddings")
                part = next(n.slice.elts[1] for n in ast.walk(value) if isinstance(n, ast.Subscript) and ast.unparse(n.value) == "merged_embeddings")
                got = (ev(part.lower) if part.lower else 0, ev(part.upper))
                assert got == (start, start + size), (name, got, start, size)
                start += size
                seen += 1
    return seen


def nan_is_only_logged(src):
    """`reply_request` runs whether or not the outputs contain NaN."""
    handler = next(n for n in ast.walk(ast.parse(src[RUNNER])) if isinstance(n, ast.FunctionDef) and n.name == "maybe_process_and_reply")

    def path(node, trail):
        if isinstance(node, ast.Call) and ast.unparse(node.func) == "self.reply_request":
            return trail
        for child in ast.iter_child_nodes(node):
            found = path(child, trail + [node])
            if found:
                return found
    above = path(handler, [])
    assert above and not any(isinstance(n, (ast.If, ast.Try)) for n in above)
    tests = [n for n in ast.walk(handler) if isinstance(n, ast.If) and ast.unparse(n.test) == "has_nan"]
    assert len(tests) == 1 and not any(isinstance(n, (ast.Return, ast.Raise)) for n in ast.walk(tests[0]))
    assert not any(isinstance(n, ast.Assign) and "has_nan" in ast.unparse(n.value) and "output" in ast.unparse(n.targets[0]) for n in ast.walk(handler))


# --- Cases -----------------------------------------------------------------------

def line(*xs):
    out = []
    for x in xs:
        if isinstance(x, list):
            out += [len(x), *[line(y) for y in x]]
        elif isinstance(x, tuple):
            out.append(line(*x))
        else:
            out.append(int(x))
    return " ".join(map(str, out))


def cases(rng):
    big = lambda: rng.choice([rng.randint(1, 50), rng.randint(10**18, 2 * 10**18 + 10**17), rng.randint(1, 2**63 - 1)])
    maybe = lambda p=.2: 0 if rng.random() < p else big()
    ids = [0, 1, -1, 2, 2**31, 2**63 - 1, -2**63, 2 * 10**18, 4266977, 4266978] + [big() for _ in range(60)] + [-big() for _ in range(20)]
    out = [f"hash {k} {i}" for k in range(3) for i in ids]

    def request(H, C, events, mode, batches, cands, has=1, users=None):
        a, b = users or (maybe(.4), maybe(.4))
        return f"req {line(H, C, has, a, b, events, mode, batches, cands)}"
    for _ in range(500):
        H, C, mode = rng.randint(1, 6), rng.randint(1, 5), rng.choice([0, 1, 2, 3, 3, 3, 4, 5])
        events = [(rng.random() > .15, maybe(), maybe(), rng.randint(1, 9)) for _ in range(rng.randint(0, 9))]
        batches = [[(maybe(), rng.randint(0, 2**31 - 1) if mode == 5 else maybe(), rng.randint(1, 9)) for _ in range(rng.randint(0, 9))]
                   for _ in range(rng.randint(0, 3))]
        out.append(request(H, C, events, mode, batches, [(maybe(), maybe()) for _ in range(rng.randint(0, 7))], rng.random() > .1))
    # The documented layout, on both sides of the 127-event boundary, in both formats.
    for n in (0, 1, 126, 127, 128, 129, 500):
        rows = [(big(), big(), 1) for _ in range(n)]
        cands = [(big(), big()) for _ in range(16)]
        for tail in ([], [(0, 5, 1), (5, 0, 1)]):
            out.append(request(128, 16, [(1, *r) for r in rows + tail], 0, [], cands, users=(7, 7)))
            out.append(request(128, 16, [], 3, [rows + tail], cands, users=(7, 7)))
    for _ in range(80):
        shards = rng.choice([1, 2, 4])
        size = shards * rng.randint(1, 4)
        out.append(f"batch {line(size, shards, [rng.randint(0, 4) for _ in range(rng.randint(1, size + 2))])}")
    for _ in range(200):
        now = rng.randint(5, 20)
        out.append(f"queue {line(now, rng.choice([-1, 0, 3, 8]), [(rng.choice([-1, now - 1, now, now + 1, rng.randint(0, 25)]), rng.randint(0, 22)) for _ in range(rng.randint(0, 8))])}")
    for _ in range(200):
        slots, actions, rows = rng.randint(1, 4), rng.randint(1, 5), rng.randint(1, 5)
        items = []
        for _ in range(rng.randint(1, 6)):
            form = rng.randint(0, 3)
            wanted = sorted(rng.sample(range(8), rng.randint(0, 5))) if form == 1 else [rng.randint(0, 7) for _ in range(rng.randint(0, 5))]
            items.append((maybe(), form, rng.randint(0, 1), [maybe() // 2 for _ in range(rng.randint(0, 6))], wanted))
        out.append(f"reply {line(slots, actions, rows, rng.choice([len(items), len(items), rng.randint(0, 6)]), items)}")
    for _ in range(80):
        rows, shards = rng.randint(1, 30), rng.randint(1, 4)
        idx = [rng.choice([rng.randrange(rows), rng.randrange(rows), rows, rows + rng.randint(1, 10**6)]) for _ in range(shards * rng.randint(1, 12))]
        out.append(f"gather {line(rows, shards, rng.randint(1, 20), rng.choice([64, 128, 192, 256, 1024, 1984, 2112]), idx)}")
    return out


def python_cases(rng, src, np, array, jit=lambda f: f):
    """(Lean input, X's answer) for the parts of the server written in Python."""
    out = []
    hashes = trainer_hash(src, np, array, jit)
    ids = [0, 1, -1, 2**63 - 1, -2**63, 2 * 10**18] + [rng.randint(-2**63, 2**63 - 1) for _ in range(150)]
    for kind in range(3):
        got = hashes(kind, ids)
        out += [(f"train {kind} {i}", f"train {int(got[n, 0])} {int(got[n, 1])} ") for n, i in enumerate(ids)]
    ns = {}
    exec(py_defs(src[RUNNER], ["select_bucket"], next(
        n.name for n in ast.parse(src[RUNNER]).body if isinstance(n, ast.ClassDef)
        and any(isinstance(m, ast.FunctionDef) and m.name == "select_bucket" for m in n.body))), ns)
    for _ in range(200):
        buckets = sorted(rng.sample(range(1, 40), rng.randint(1, 5)))
        n = rng.randint(0, 45)
        out.append((f"bucket {line(n, buckets)}", f"bucket {ns['select_bucket'](SimpleNamespace(sorted_buckets=buckets), n)}"))
    # The demo's formula, fed what the runner sends.
    assert "log_probs = jax.nn.log_sigmoid(outputs[0]).astype(jnp.float32)" in src[RUNNER]
    shown = next(n.value.body for n in ast.walk(ast.parse(src[DEMO])) if isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) == "p_fav")
    shown = compile(ast.Expression(shown), "upstream", "eval")
    for n in range(1, 41):
        got = eval(shown, {"np": math, "logits": [math.log(n / 40)], "fav_idx": 0})
        out.append((f"demo {n} 40", f"demo {Fraction(got).limit_denominator(1000)}"))
    pack = packer(src, np, array)
    for _ in range(60):
        devices, per, B, pre, C = rng.randint(1, 2), rng.randint(1, 4), rng.choice([4, 8]), rng.randint(1, 3), rng.randint(1, 5)
        H = B * rng.randint(2, 4) - pre - C
        n = devices * per
        out += pack(devices, B, pre, C, H, [rng.choice([0, H, rng.randint(0, H)]) for _ in range(n)],
                    [rng.randint(0, C) for _ in range(n)], [rng.randint(0, 3) for _ in range(n)])
    return out


# Small faults put into X's text. Each must change an answer in the named step, or the comparison
# proves nothing there. Faults in different steps share one build.
MUTANTS = [
    [("req", UTIL, "if tweet_info.author_id == 0 || tweet_info.tweet_id == 0 {", "if tweet_info.tweet_id == 0 {"),
     ("reply", ENGINE, ".zip(item.candidate_set.candidates.iter())", ".zip(item.candidate_set.candidates.iter().rev())"),
     ("batch", ENGINE, "shard_slice.fill(f16::ZERO);", ""),
     ("queue", QUEUE, "Some(deadline) => now > deadline,", "Some(deadline) => now >= deadline,"),
     ("gather", TABLE, "if idx >= table_slice.len() {\n                idx = 0;", "if idx >= table_slice.len() {\n                idx = table_slice.len() - row_size;")],
    [("req", UTIL, "if tweet_id == 0 || author_id == 0 {", "if tweet_id == 0 {"),
     ("reply", ENGINE, "user_id: item.candidate_set.user_id,", "user_id: i as u64,"),
     ("batch", ENGINE, "let chunk_size = batch_size / num_shards;", "let chunk_size = length_of_input.div_ceil(num_shards);"),
     ("queue", QUEUE, "> max_staleness\n", ">= max_staleness\n"),
     ("gather", TABLE, "row_index_chunk\n                .par_chunks(thread_chunk)", "row_index_chunk[..row_index_chunk.len() - 1]\n                .par_chunks(thread_chunk)")],
    [("req", UTIL, "let start_row = num_rows.saturating_sub(history_seq_len);", "let start_row = num_rows.saturating_sub(history_seq_len.max(2) - 1);"),
     ("reply", ENGINE, "if i >= batch_size {", "if i > batch_size {")],
    [("req", UTIL, "let base_tweet_idx = j * num_item_hashes;", "let base_tweet_idx = (candidates_to_process - 1 - j) * num_item_hashes;"),
     ("reply", ENGINE, ".unwrap_or(f32::NEG_INFINITY)", ".unwrap_or(1.0)")],
    [("req", UTIL, ".take_while(|ch| ch.first().is_some_and(|&h| h != 0))", ".filter(|ch| ch.first().is_some_and(|&h| h != 0))")],
    [("hash", CONFIG, "(hash_result % (self.effective_item_hash_buckets() as i64 - 1) + 1) as usize;", "(hash_result % (self.effective_item_hash_buckets() as i64)) as usize;")],
]


def mutate(src, faults):
    src = dict(src)
    for _, path, old, new in faults:
        assert old in src[path], old
        src[path] = src[path].replace(old, new)
    return src


# --- Running ----------------------------------------------------------------------

def run(args, cwd, stdin=None, **env):
    done = subprocess.run([str(a) for a in args], cwd=cwd, text=True, input=stdin, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, env={**os.environ, **env})
    if done.returncode:
        sys.exit(f"FAIL {' '.join(map(str, args))}\n{(done.stdout + done.stderr)[-4000:]}")
    return done.stdout


def rust_answers(tmp, name, src, stdin):
    program, fields = rust_program(src)
    (tmp / f"{name}.rs").write_text(program)
    # Release profile arithmetic: wrapping, as in the engine's build.
    run(["rustc", "--edition=2024", "-Awarnings", "-Coverflow-checks=off", "-o", tmp / name, tmp / f"{name}.rs"], tmp)
    done = subprocess.run([tmp / name], input=stdin, text=True, capture_output=True)
    return done.stdout.splitlines(), done, fields


def compare(want, got, lines, who):
    for i, l in enumerate(lines):
        a, b = (want[i] if i < len(want) else None), (got[i] if i < len(got) else None)
        if a != b:
            sys.exit(f"FAIL {who}\n  case {l[:400]}\n  source {str(a)[:1500]}\n  lean   {str(b)[:1500]}")
    assert len(want) == len(got) == len(lines)


def audit(tmp, text):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    banned = re.findall(r"\b(sorry|admit|native_decide|axiom|unsafe|partial|implemented_by|extern|csimp|debug\.skipKernelTC)\b", code)
    if banned:
        sys.exit(f"FAIL banned in Serving.lean: {sorted(set(banned))}")
    names = re.findall(r"^theorem (\S+)", code, re.M)
    (tmp / "Audit.lean").write_text("import Serving\n" + "".join(f"#print axioms Serving.{n}\n" for n in names))
    out = run(["lean", "Audit.lean"], tmp, LEAN_PATH=str(tmp))
    used = {a.strip() for block in re.findall(r"depends on axioms: \[(.*?)\]", out, re.S) for a in block.split(",")}
    if not used <= {"propext", "Classical.choice", "Quot.sound"} or out.count("'Serving.") != len(names):
        sys.exit(f"FAIL axioms: {sorted(used)}")
    return len(names)


def build_lean(tmp):
    for module in ("Phoenix", "Serving"):
        (tmp / f"{module}.lean").write_text((ROOT / f"{module}.lean").read_text())
        run(["lean", "-DwarningAsError=true", "-o", f"{module}.olean", f"{module}.lean"], tmp, LEAN_PATH=str(tmp))


def lean_answers(tmp, name, driver, lines):
    (tmp / f"{name}.lean").write_text(driver)
    (tmp / f"{name}.txt").write_text("\n".join(lines) + "\n")
    return run(["lean", "--run", f"{name}.lean", f"{name}.txt"], tmp, LEAN_PATH=str(tmp)).splitlines()


# --- Optional: X's real crate, numpy and numba --------------------------------------

REAL_ENGINE = r"""
// Same input lines as the harness, through X's crate with real Arrow streams and protobuf types.
use std::io::Read;
use std::sync::Arc;
use arrow::array::*;
use arrow::datatypes::{DataType, Field, Int32Type, Schema};
use arrow::ipc::writer::StreamWriter;
use xai_recsys::model_config::{HashTableConfig, ModelConfig};
use xai_recsys::util::InputBuffer;
use xai_recsys_proto as pb;
use pb::user_action_sequence_data_container::Data;

fn config(h: usize, c: usize, cat: usize) -> ModelConfig {
    let keys = |s: &[(i64, i64)]| (s.iter().map(|k| k.0).collect::<Vec<_>>(), s.iter().map(|k| k.1).collect::<Vec<_>>());
@KEYS@
    let m = ModelConfig::from_params(sizes.0, user.0, user.1, user_m, sizes.1, sizes.2, item.0, item.1, item_m,
        sizes.3, author.0, author.1, author_m, 2, 1, h, c, 0, 0, 0, vec![], vec![], 1, 0, 7, 0, 4, 0, 0, cat, 0, 0, 0, false);
    ModelConfig { sid_num_levels: 2, hash_table: HashTableConfig { ..m.hash_table }, ..m }
}

fn stream(batches: &[Vec<(i64, i64, i32)>], mode: i64) -> Vec<u8> {
    if mode == 1 { return vec![]; }
    if mode == 2 { return vec![1, 2, 3]; }
    let build = |b: &Vec<(i64, i64, i32)>| {
        let mut cols: Vec<(&str, ArrayRef)> = vec![
            ("productSurface", Arc::new(Int32Array::from_iter_values(b.iter().map(|e| e.2)))),
            ("semanticId", Arc::new(FixedSizeListArray::from_iter_primitive::<Int32Type, _, _>(b.iter().map(|e| Some(vec![Some(e.2), Some(e.2 + 1)])), 2)))];
        if mode != 4 { cols.push(("tweetId", Arc::new(Int64Array::from_iter_values(b.iter().map(|e| e.0))))); }
        if mode != 5 { cols.push(("authorId", Arc::new(Int64Array::from_iter_values(b.iter().map(|e| e.1))))); }
        else { cols.push(("authorId", Arc::new(Int32Array::from_iter_values(b.iter().map(|e| e.1 as i32))))); }
        let schema = Schema::new(cols.iter().map(|(n, a)| Field::new(*n, a.data_type().clone(), true)).collect::<Vec<_>>());
        RecordBatch::try_new(Arc::new(schema), cols.into_iter().map(|c| c.1).collect()).unwrap()
    };
    let made: Vec<RecordBatch> = batches.iter().map(build).collect();
    let schema = made.first().map_or_else(|| Arc::new(Schema::new(vec![Field::new("tweetId", DataType::Int64, true)])), |b| b.schema());
    let mut out = Vec::new();
    let mut w = StreamWriter::try_new(&mut out, &schema).unwrap();
    for b in &made { w.write(b).unwrap(); }
    w.finish().unwrap();
    drop(w);
    out
}

fn sequence(user_id: u64, events: &[(bool, i64, i64, i32)], mask: u64) -> pb::UserActionSequence {
    pb::UserActionSequence { user_id, user_actions_data: Some(pb::UserActionSequenceDataContainer { data: Some(
        Data::OrderedAggregatedUserActionsList(pb::AggregatedUserActionList { aggregated_user_actions: events.iter().map(|e| pb::AggregatedUserAction {
            tweet_info: e.0.then(|| pb::TweetInfo { tweet_id: e.1 as u64, author_id: e.2 as u64, semantic_ids: vec![e.3, e.3 + 1], ..Default::default() }),
            actions: vec![pb::ActionInfo { user_action_meta: Some(pb::UserActionMeta { product_surface: e.3, safety_label_mask: mask, ..Default::default() }), ..Default::default() }],
            ..Default::default() }).collect(), ..Default::default() })) }), ..Default::default() }
}

fn main() {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input).unwrap();
    for line in input.lines() {
        let mut words = line.split(' ');
        let op = words.next().unwrap();
        let mut int = || words.next().unwrap().parse::<i64>().unwrap();
        macro_rules! n { () => { int() as usize } }
        macro_rules! many { ($e:expr) => {{ let k = n!(); (0..k).map(|_| $e).collect::<Vec<_>>() }} }
        if op == "hash" {
            let (kind, id) = (int(), int());
            let h = config(1, 1, 0).hash_table;
            let v = |k| match kind { 0 => h.hash_user_id(id, k), 1 => h.hash_item_id(id, k), _ => h.hash_author_id(id, k) };
            println!("hash {} {} ", v(0), v(1));
        } else if op == "req" {
            let (h, c, has, seq_user, user) = (n!(), n!(), int() != 0, int() as u64, int() as u64);
            let events = many!((int() != 0, int(), int(), int() as i32));
            let mode = int();
            let batches = many!(many!((int(), int(), int() as i32)));
            let cands = many!((int() as u64, int() as u64));
            let m = config(h, c, 0);
            let set = pb::CandidateSet { user_id: user, candidates: cands.iter().map(|&(tweet_id, author_id)| pb::TweetInfo { tweet_id, author_id, ..Default::default() }).collect(), ..Default::default() };
            let seq = has.then(|| sequence(seq_user, &events, 0));
            let proto = || InputBuffer::compute_for_item(&m, &seq, &set, None, None, None, None);
            let bytes = if mode == 0 { vec![] } else { stream(&batches, mode) };
            let b = if bytes.is_empty() { proto() } else {
                InputBuffer::compute_from_columnar_bytes(&m, &bytes, &set, None, None, None, None).unwrap_or_else(|_| proto()) };
            println!("req {} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {}", b.num_history, b.user_hashes, b.history_post_hashes, b.history_auth_hashes,
                b.history_product_surfaces, b.history_semantic_ids, b.history_post_ids, b.candidate_post_hashes, b.candidate_auth_hashes, b.num_real_candidates(2, c));
        }
    }
    // Same event in both formats, with every safety label set on the protobuf one.
    let m = config(1, 1, 32);
    let set = pb::CandidateSet::default();
    let a = InputBuffer::compute_for_item(&m, &Some(sequence(0, &[(true, 5, 6, 1)], u64::MAX)), &set, None, None, None, None);
    let b = InputBuffer::compute_from_columnar_bytes(&m, &stream(&[vec![(5, 6, 1)]], 3), &set, None, None, None, None).unwrap();
    let differ: Vec<_> = (0..32).filter(|&i| a.history_categorical_features[i] != b.history_categorical_features[i])
        .map(|i| (i, a.history_categorical_features[i], b.history_categorical_features[i])).collect();
    println!("labels {differ:?}");
}
"""

REAL_PYTHON = """
import importlib.util, json, random, sys
sys.dont_write_bytecode = True
import numba, numpy
spec = importlib.util.spec_from_file_location("serving", sys.argv[1])
s = importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)
src = {p: open(sys.argv[2] + "/" + p).read() for p in s.DIGESTS}
rng = random.Random(s.SEED)
s.cases(rng)
print(json.dumps(s.python_cases(rng, src, numpy, lambda xs: numpy.array(xs, dtype=numpy.int64), numba.njit)))
"""


def real_python(root, tmp, expected):
    (tmp / "real.py").write_text(REAL_PYTHON)
    out = run(["uv", "run", "--isolated", "--no-project", "--python", "3.12", "--with", "numpy,numba",
               "python", "-B", "real.py", Path(__file__).resolve(), root], tmp)
    got = [tuple(c) for c in json.loads(out)]
    assert got == expected, next((a, b) for a, b in zip(got, expected) if a != b)
    return f"PASS real numpy and numba give the same {len(got)} answers as the stand-ins."


def real_engine(root, src, tmp, lines, answers):
    ws = Path(os.environ.get("SERVING_WORKSPACE", tmp / "ws"))
    members = ["crates/common/xai-recsys", "crates/serving/xai-recsys-proto", "crates/x-product/xai-user-debias"]
    for m in members:
        shutil.copytree(root / "phoenix" / m, ws / m, dirs_exist_ok=True)
    shutil.copy(root / "phoenix/Cargo.lock", ws / "Cargo.lock")
    manifest = (root / "phoenix/Cargo.toml").read_text()
    (ws / "Cargo.toml").write_text(re.sub(r"^members = \[.*?\]", "members = " + json.dumps(members), manifest, flags=re.S | re.M))
    keys = "".join(f"    let {n} = keys(&{[tuple(p) for p in pairs]}); let {n}_m = {m};\n" for n, (pairs, m) in KEYS.items())
    examples = ws / members[0] / "examples"
    examples.mkdir(exist_ok=True)
    (examples / "serving.rs").write_text(REAL_ENGINE.replace("@KEYS@", keys + f"    let sizes = {tuple(SIZES.values())};"))
    protoc = tmp / "protoc"
    protoc.write_text('#!/bin/sh\nexec uv run --isolated --no-project --python 3.12 --with grpcio-tools==1.71.0 python -m grpc_tools.protoc "$@"\n')
    protoc.chmod(0o755)
    env = {"PROTOC": str(protoc), "FEATURE_CONFIG_PY": str(root / "phoenix/xrex/data/recsys/feature_config.py"),
           "CARGO_PROFILE_DEV_OVERFLOW_CHECKS": "false", "CARGO_PROFILE_DEV_DEBUG": "0"}
    mine = [(l, a) for l, a in zip(lines, answers) if l.split()[0] in ("hash", "req")]
    out = run(["cargo", "run", "-q", "-p", "xai-recsys", "--example", "serving"], ws, "\n".join(l for l, _ in mine) + "\n", **env).splitlines()
    compare([a for _, a in mine], out[:-1], [l for l, _ in mine], "the stand-ins differ from X's crate")
    tests = run(["cargo", "test", "-q", "-p", "xai-recsys", "--lib"], ws, **env)
    passed = re.search(r"test result: ok\. (\d+) passed", tests)[1]
    return f"PASS X's real xai-recsys crate gives the same {len(mine)} answers. Its own {passed} tests pass.\n" \
           f"     Category features that differ between formats for one labelled event (index, protobuf, Arrow): {out[-1][7:]}"


def main():
    args = sys.argv[1:]
    if len(args) not in (1, 2) or args[1:] not in ([], ["--engine"]):
        sys.exit(__doc__)
    root = Path(args[0]).resolve()
    src = {}
    for path, digest in DIGESTS.items():
        data = (root / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            sys.exit(f"FAIL {path} is not the pinned file")
        src[path] = data.decode()

    checked = embedding_layout(src)
    nan_is_only_logged(src)
    rng = random.Random(SEED)
    rust_lines = cases(rng)
    python = python_cases(rng, src, FAKE_NUMPY, lambda xs: ND((len(xs),), [I64(x) for x in xs]))
    lines = rust_lines + [c[0] for c in python]
    stdin = "\n".join(rust_lines) + "\n"
    extra = []
    with TemporaryDirectory(prefix="serving-") as name, ThreadPoolExecutor(6) as pool:
        tmp = Path(name)
        lean = pool.submit(build_lean, tmp)
        real = pool.submit(rust_answers, tmp, "x", src, stdin)
        broken = [pool.submit(rust_answers, tmp, f"m{i}", mutate(src, m), stdin) for i, m in enumerate(MUTANTS)]
        answers, done, fields = real.result()
        if done.returncode:
            sys.exit(f"FAIL source excerpts stopped\n{done.stderr[-3000:]}")
        lean.result()
        theorems = pool.submit(audit, tmp, (tmp / "Serving.lean").read_text())
        model = lean_answers(tmp, "Driver", lean_driver(fields), lines)
        compare(answers + [c[1] for c in python], model, lines, "Serving.lean differs from the source")
        for faults, job in zip(MUTANTS, broken):
            got = job.result()[0]
            for step, _, old, new in faults:
                if [l for l in got if l.startswith(step)] == [l for l in answers if l.startswith(step)]:
                    sys.exit(f"FAIL this fault went unnoticed: {old} -> {new}")
        count = theorems.result()
        if args[1:]:
            jobs = [pool.submit(real_python, root, tmp, python), pool.submit(real_engine, root, src, tmp, rust_lines, answers)]
            extra = [j.result() for j in jobs]
    kinds = {}
    for l in lines:
        kinds[l.split()[0]] = kinds.get(l.split()[0], 0) + 1
    print(f"PASS {count} theorems, no added axioms. Lean equals X's text on {len(lines)} cases: "
          + ", ".join(f"{v} {k}" for k, v in kinds.items()) + ".")
    print(f"PASS {len(fields) + 1} request fields each reach the same-named batch array. {checked} embedding cuts match the join order. "
          f"NaN outputs are still sent. All {sum(map(len, MUTANTS))} planted faults were caught.")
    if extra:
        print("\n".join(extra))


if __name__ == "__main__":
    main()
