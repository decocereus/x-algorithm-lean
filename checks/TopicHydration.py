#!/usr/bin/env python3
"""Check TopicHydration.lean against an upstream checkout.

    python3 -B checks/TopicHydration.py /path/to/x-algorithm [--text]

1. The six texts of TopicHydrationProof/Source.lean must equal upstream byte for byte. The declarations that Reader.lean and Context.lean rely on must be the ones quoted
   here, among them the enum with its `derive`. Altered copies must fail.
2. Upstream's hydrator, filter and whole candidate-pipeline crate are compiled unmodified, with stand-ins for crates that are not published. Compiled Rust fetches the
   lookups from a client that fails, has no data or answers with labels, applies them and filters. Lean gets the same request, the overrides that Rust parsed and the lookups
   that Rust fetched. It runs the texts with `Bridge.eval` and also computes the specification. Labels, kept and removed posts must agree, in order. The named requests have
   answers written here beforehand. In some requests the lookups are given directly, with fewer or more of them than posts.
3. Fourteen edited files are compiled as well. Each must change the answer to a named request as stated, and Lean must give what the edited Rust gives. Two of them change
   how a lookup is decoded, which no theorem is about. There Lean follows because it gets the lookups that Rust fetched. Two of them change `resolve`, through which the
   harness reads the overrides. For those Lean gets the overrides that the unmodified Rust parsed.

`--text` stops after step 1, which needs neither Lean nor Rust. Otherwise lean and rustc must be on PATH. Work happens in a temporary folder.
The proofs are not compiled here. VerifyAll.py does that.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import random
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Delivery
import Filters
import TopicFilter
from TopicFilter import ROOT, WORKERS, closure, fail, once, run

SOURCE = ROOT / "TopicHydrationProof/Source.lean"
HYDRATOR = "home-mixer/candidate_hydrators/filtered_topics_hydrator.rs"
FEATURES = "home-mixer/models/candidate_features.rs"
FILTER = "home-mixer/filters/topic_ids_filter.rs"
CANDIDATE = "home-mixer/models/candidate.rs"
QUERY = "home-mixer/models/query.rs"
OWN_DIGEST = "a71c6ac2786004c16f709eddc9b6d1b65332a056651d38c07f30c0c837e39e82"
NAMES = [(HYDRATOR, "enable", "fn enable("), (HYDRATOR, "experiment", "fn experiment("), (HYDRATOR, "apply", "fn apply(\n"), (FEATURES, "parse", "pub fn parse(s: &str) -> Self {\n"),
         (FEATURES, "labelsFor", "pub fn topic_ids_for_experiment(\n"), (FILTER, "resolve", "pub fn resolve(\n")]
ENTRY = re.compile(r'^hydration_item (\w+) r##"(.*?)"##$', re.M | re.S)
HEAD = "impl TwoPhaseHydrator<ScoredPostsQuery, PostCandidate> for FilteredTopicsHydrator {\n"
ENUM = """#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TopicFilteringExperiment {
    Unfiltered,
    CuratedV0,
    CuratedV0V1,
    PostBased90Pct,
    PostBased75Pct,
    PostBased50Pct,
}
"""
LISTS = """pub struct FilteredTopicsByExperiment {
    pub unfiltered_topic_ids: Option<Vec<i64>>,
    pub curated_v0_topic_ids: Option<Vec<i64>>,
    pub curated_v0_v1_topic_ids: Option<Vec<i64>>,
    pub post_based_90pct_topic_ids: Option<Vec<i64>>,
    pub post_based_75pct_topic_ids: Option<Vec<i64>>,
    pub post_based_50pct_topic_ids: Option<Vec<i64>>,
}
"""
MAP = "pub struct TopicFilteringOverrideMap {\n    overrides: HashMap<i64, TopicFilteringExperiment>,\n}\n"
ALIAS = "type Topics = Option<Arc<FilteredTopicsByExperiment>>;\n"
DECLS = [(FEATURES, ENUM), (FEATURES, LISTS), (FILTER, MAP), (HYDRATOR, ALIAS), (HYDRATOR, HEAD)]
KINDS = ["Unfiltered", "CuratedV0", "CuratedV0V1", "PostBased90Pct", "PostBased75Pct", "PostBased50Pct"]


# --- 1. the texts -------------------------------------------------------------------

def compare(source, files):
    """What is wrong with the texts in Lean, given the upstream files."""
    found = ENTRY.findall(source)
    if [n for n, _ in found] != [n for _, n, _ in NAMES] or source.count("hydration_item ") != len(NAMES):
        return ["other names than expected"]
    text = dict(found)
    wrong = []
    for path, name, head in NAMES:
        if not text[name].startswith(head) or files[path].count(text[name]) != 1:
            wrong.append(f"{name} is not in {path} once")
    for path, declaration in DECLS:
        if files[path].count(declaration) != 1:
            wrong.append(f"{declaration.splitlines()[0]!r} is not in {path} as quoted")
    if HEAD in files[HYDRATOR]:
        block = files[HYDRATOR].split(HEAD, 1)[1].split("\n}\n", 1)[0]
        if re.findall(r"^    (?:async )?fn (\w+)", block, re.M) != ["enable", "fetch", "fetch_for_stage", "apply", "merge"] or text["apply"] not in block or text["enable"] not in block:
            wrong.append("the functions of the block differ")
    return wrong


def check_text(files):
    source = SOURCE.read_text()
    if wrong := compare(source, files):
        fail("; ".join(wrong))
    text = dict(ENTRY.findall(source))
    missed = []
    altered = 0
    for path, name, _ in NAMES:
        # One character upstream, one character in Lean, the text twice, and the text left out in Lean.
        at = files[path].index(text[name]) + len(text[name]) // 2
        half = source.index(text[name]) + len(text[name]) // 2
        entry = f'hydration_item {name} r##"{text[name]}"##\n'
        for kind, s, f in [("changed upstream", source, files[path][:at] + "~" + files[path][at + 1:]), ("changed in Lean", source[:half] + "~" + source[half + 1:], files[path]),
                           ("twice upstream", source, files[path] + text[name]), ("missing in Lean", source.replace(entry, ""), files[path])]:
            altered += 1
            if not compare(s, {**files, path: f}):
                missed.append(f"{name} {kind}")
    for path, old, new in [(FEATURES, "Clone, Copy, PartialEq, Eq, Hash)]\npub enum TopicF", "Clone, Copy, Eq, Hash)]\npub enum TopicF"),
                           (FEATURES, "    CuratedV0,\n", "    CuratedV0(i32),\n"),
                           (FEATURES, "    pub curated_v0_topic_ids: Option<Vec<i64>>,\n", "    pub curated_v0_topic_ids: Vec<i64>,\n"),
                           (HYDRATOR, ALIAS, "type Topics = Arc<FilteredTopicsByExperiment>;\n"),
                           (HYDRATOR, HEAD, HEAD + "    fn name(&self) -> &'static str {\n        \"other\"\n    }\n\n")]:
        altered += 1
        if not compare(source, {**files, path: once(files[path], old, new)}):
            missed.append(new)
    if missed:
        fail(f"these altered copies pass: {missed}")
    return text, altered


# --- the requests -------------------------------------------------------------------

def cell(values):
    """A list. `None` is absent, and an empty list is not."""
    return "-" if values is None else "+".join(map(str, values)) or "."


def answer(**lists):
    """What the client has for a post: field numbers of FilteredTopicsByExperiment and their lists. Field 0 is unknown to it and is skipped."""
    return "&".join(f"{k[1:]}:{cell(v)}" for k, v in sorted(lists.items())) or "0:."


LOST, NOTHING, BROKEN, NULL = "E", "", "!", "~"


def case(topics, excluded, posts, *, id="?", overrides="?", mode="fetch", given=""):
    """`posts`: the old filtered and unfiltered labels, what the client has, and the number of the original if the post is a repost. `?` leaves a parameter at its default."""
    rows = []
    for n, (old, raw, wire, *of) in enumerate(posts, 1):
        rows.append(f"{n},{of[0] if of else n},{cell(old)},{cell(raw)},{wire}")
    return "\t".join([mode, cell(topics), cell(excluded), id, overrides, ";".join(rows), given])


def named(k):
    """Requests with the answer that the unmodified code must give: `enable` of hydrator and filter, the lookups, the labels after `apply`, the kept and the removed posts.
    A lookup is `F` if it failed, `N` if there is nothing, and else the lists found."""
    pop, music, politics, seven = k["XAI_POP"], k["XAI_MUSIC"], k["XAI_POLITICS"], list(range(1, 8))
    return {
        "old labels": (case([42], [], [([42], None, LOST), ([42], None, NOTHING), ([42], None, BROKEN), ([42], None, NULL)]),
                       "11|F;N;F;N|42/-;-/-;42/-;-/-|#1 #3|#2 #4"),
        "labels found": (case([42], [], [(None, None, answer(f6=[42])), ([42], None, answer(f6=[44])), ([42], [42], answer(f1=[42])), ([42], None, answer(f1=[42], f6=[]))]),
                         "11|6:42;6:44;1:42;1:42&6:.|42/-;44/-;-/42;./42|#1|#2 #3 #4"),
        "an answer without any list": (case([42], [], [([42], [42], answer())]), "11|0:.|-/-||#1"),
        "over the supertopic": (case([pop], [], [(None, None, answer(f1=[pop], f6=[music])), (None, [pop], answer(f6=[music]))]),
                                f"11|1:{pop}&6:{music};6:{music}|{music}/{pop};{music}/-|#1|#2"),
        "an excluded topic changes the list": (case([42], [99], [(None, None, answer(f1=[44], f6=[42])), (None, None, answer(f1=[42], f6=[44]))]),
                                               "11|1:44&6:42;1:42&6:44|44/-;42/-|#2|#1"),
        "seven topics": (case(seven, [], [(None, None, answer(f1=[politics], f6=[99])), (None, None, LOST), ([politics], None, NOTHING), ([politics], None, LOST)]),
                         f"11|1:{politics}&6:99;F;N;F|{politics}/-;-/-;-/-;{politics}/-|#2 #3|#1 #4"),
        "one topic seven times": (case([42] * 7, [], [([44], None, NOTHING)]), "11|N|-/-|#1|"),
        "one topic twice": (case([42, 42], [], [([42], None, NOTHING), (None, None, answer(f6=[42]))]), "11|N;6:42|-/-;42/-|#2|#1"),
        "only an excluded topic": (case([], [43], [([44], None, LOST), ([44], None, NOTHING), ([43], None, LOST), (None, None, answer(f1=[44], f6=[43]))]),
                                   "11|F;N;F;1:44&6:43|44/-;-/-;43/-;44/-|#1 #4|#2 #3"),
        "an excluded topic twice": (case([], [43, 43], [([44], None, LOST), ([44], None, NOTHING), ([43], None, LOST), (None, None, answer(f1=[44], f6=[43]))]),
                                    "11|F;N;F;1:44&6:43|44/-;-/-;43/-;44/-|#1 #4|#2 #3"),
        "removed out of order": (case([42], [43], [(None, None, answer(f1=[42, 43])), (None, None, answer(f1=[44])), (None, None, answer(f1=[42]))]),
                                 "11|1:42+43;1:44;1:42|42+43/-;44/-;42/-|#3|#2 #1"),
        "two overrides": (case([42, 44], [], [(None, None, answer(f2=[99], f5=[42]))], overrides="42=PostBased75Pct, 44=CuratedV0"), "11|2:99&5:42|42/-|#1|"),
        "an override for the second topic": (case([44, 42], [], [(None, None, answer(f5=[42]))], overrides="42=PostBased75Pct"), "11|5:42|42/-|#1|"),
        "an override given twice": (case([42], [], [(None, None, answer(f2=[42], f5=[44]))], overrides="42=PostBased75Pct,x,y=z,42=CuratedV0"), "11|2:42&5:44|42/-|#1|"),
        "an unknown experiment": (case([42], [], [(None, None, answer(f1=[42], f6=[44]))], id="Nothing"), "11|1:42&6:44|42/-|#1|"),
        "a repost": (case([42], [], [(None, None, answer(f6=[42])), (None, None, answer(f6=[42]), 1)]), "11|6:42;6:42|42/-;42/-|#1 #2|"),
        "one answer too few": (case([42], [], [(None, None, answer(f6=[42])), ([42], None, answer(f6=[44]))], mode="short"), "11|6:42;F|42/-;42/-|#1 #2|"),
        "fewer lookups than posts": (case([42], [], [([42], None, ""), ([42], None, "")], mode="given", given="N"), "11|N|-/-;42/-|#2|#1"),
        "more lookups than posts": (case([42], [], [(None, None, "")], mode="given", given="6:42;N"), "11|6:42;N|42/-|#1|"),
        "no lookups": (case([42], [], [([42], None, ""), (None, None, "")], mode="given"), "11||42/-;-/-|#1|#2"),
        "no topics": (case([], [], [([44], None, answer(f1=[44], f6=[42])), ([44], None, NOTHING)]), "00|1:44&6:42;N|42/44;-/-|#1 #2|"),
    }


SIZES = {"one to six topics": 90, "more than six topics": 50, "excluded topics": 50, "one to six and excluded": 40, "more than six and excluded": 25, "no topics": 10}


def drawn(k):
    """Random requests by kind. The same ones every time."""
    r = random.Random(20261224)
    pool = [*k.values(), 42, 43, 44, 99]
    pairs = [("XAI_POP", "XAI_MUSIC"), ("XAI_AI", "XAI_TECHNOLOGY"), ("XAI_NBA", "XAI_BASKETBALL"), ("XAI_CATS", "XAI_PETS")]
    out = []
    for kind, count in SIZES.items():
        for _ in range(count):
            asked = r.sample(pool, r.randint(1, 6)) if "one to six" in kind else r.sample(pool, r.randint(5, 8)) if "more than six" in kind else []
            pair = [k[n] for n in r.choice(pairs)]
            if "one to six" in kind and r.random() < .5:
                asked = asked[:5] + [pair[0]]
            if "one to six" in kind and len(asked) < 6 and r.random() < .3:
                asked = asked + [r.choice(asked)]
            while "more than six" in kind and len(asked) < 7:
                asked = asked + [r.choice(asked)]
            excluded = [r.choice(pool[-12:]) for _ in range(r.randint(1, 3))] if "excluded" in kind else []
            near = [*asked, *asked, *excluded, *pair, *r.sample(pool, 4)]
            labels = lambda absent, empty: None if (x := r.random()) < absent else [] if x < absent + empty else r.sample(near, r.randint(1, 3))

            def wire():
                x = r.random()
                if x < .4:
                    return [LOST, NOTHING, BROKEN, NULL][int(x * 10)]
                return answer(**{f"f{i}": l for i in range(1, 7) if (l := labels(.3, .1)) is not None})
            posts, has = [], {}
            for n in range(1, 8):
                of = r.randint(1, n)
                of = of if r.random() < .2 else n
                posts.append((labels(.2, .1), labels(.4, .1), has.setdefault(of, wire()), of))
            entries = [f"{r.choice(asked or pool)}{r.choice(['=', ' = '])}{r.choice([*KINDS, 'Other'])}" for _ in range(r.randint(0, 3))]
            if r.random() < .3:
                entries.append(r.choice(["", "x=CuratedV0", "42", "42=CuratedV0=1"]))
            mode, given = r.choices(["fetch", "short", "given"], [6, 1, 2])[0], ""
            if mode == "given":
                looks = [r.choice(["F", "N", answer(f1=labels(0, .1), f6=labels(0, .1))]) for _ in range(r.randint(0, 9))]
                given = ";".join(looks)
            out.append((kind, case(asked, excluded, posts, id=r.choice(["?", *KINDS, "Other", ""]), overrides=",".join(entries) if entries else "?", mode=mode, given=given)))
    return out


# --- 2. Rust ------------------------------------------------------------------------

STUBS = r'''
// xai_strato and thrift. Bytes hold a text: `!` cannot be decoded, `~` decodes to nothing, and `1:42+43&6:.` has the fields 1 and 6. Upstream's `from_thrift` reads the fields.
impl Bytes { pub fn is_empty(&self) -> bool { self.0.is_empty() } }
pub mod protocol {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum TType { Stop, Struct, List }
    pub struct TFieldIdentifier { pub field_type: TType, pub id: Option<i16> }
    pub trait TInputProtocol {
        fn read_struct_begin(&mut self) -> Result<(), String>; fn read_struct_end(&mut self) -> Result<(), String>;
        fn read_field_begin(&mut self) -> Result<TFieldIdentifier, String>; fn read_field_end(&mut self) -> Result<(), String>;
        fn skip(&mut self, t: TType) -> Result<(), String>; fn read_ids(&mut self) -> Vec<i64>;
    }
    pub trait TOutputProtocol {}
    pub struct Fields(pub std::collections::VecDeque<(i16, Vec<i64>)>);
    impl TInputProtocol for Fields {
        fn read_struct_begin(&mut self) -> Result<(), String> { Ok(()) }
        fn read_struct_end(&mut self) -> Result<(), String> { Ok(()) }
        fn read_field_begin(&mut self) -> Result<TFieldIdentifier, String> {
            Ok(match self.0.front() { Some((id, _)) => TFieldIdentifier { field_type: TType::List, id: Some(*id) }, None => TFieldIdentifier { field_type: TType::Stop, id: None } }) }
        fn read_field_end(&mut self) -> Result<(), String> { self.0.pop_front(); Ok(()) }
        fn skip(&mut self, _: TType) -> Result<(), String> { Ok(()) }
        fn read_ids(&mut self) -> Vec<i64> { self.0.front().unwrap().1.clone() }
    }
}
pub trait MValCodec: Sized { fn thrift_type() -> protocol::TType; fn from_thrift(proto: &mut dyn protocol::TInputProtocol) -> Self; fn to_thrift(&self, proto: &mut dyn protocol::TOutputProtocol); }
impl MValCodec for Vec<i64> {
    fn thrift_type() -> protocol::TType { protocol::TType::List }
    fn from_thrift(proto: &mut dyn protocol::TInputProtocol) -> Self { proto.read_ids() }
    fn to_thrift(&self, _: &mut dyn protocol::TOutputProtocol) {}
}
pub struct StratoValue<T> { pub v: Option<T> }
pub enum StratoResult<T> { Ok(T), Err(String) }
pub fn ids(s: &str) -> Vec<i64> { if s == "." { vec![] } else { s.split('+').map(|x| x.parse().unwrap()).collect() } }
pub fn decode<T: MValCodec>(bytes: &Bytes) -> StratoResult<StratoValue<T>> {
    match bytes.0.as_str() {
        "!" => StratoResult::Err("cannot be decoded".to_string()),
        "~" => StratoResult::Ok(StratoValue { v: None }),
        text => { let fields = text.split('&').map(|f| { let (id, list) = f.split_once(':').unwrap(); (id.parse().unwrap(), ids(list)) }).collect();
            StratoResult::Ok(StratoValue { v: Some(T::from_thrift(&mut protocol::Fields(fields))) }) }
    }
}
'''

PIPELINE = r'''#![allow(unused)]
// X's whole candidate-pipeline crate, plus the client and the cache, which are not in the release. This cache keeps everything.
pub use engine::*;
pub mod component_library {
    pub mod clients {
        use std::{error::Error, future::Future, pin::Pin};
        pub trait StratoClient {
            fn batch_get_filtered_topics_by_experiment<'a>(&'a self, ids: &'a [u64]) -> Pin<Box<dyn Future<Output = Vec<Result<xai_strato::Bytes, Box<dyn Error>>>> + Send + 'a>>;
        }
    }
    pub mod utils {
        use std::{collections::HashMap, hash::Hash, sync::Mutex, time::Duration};
        pub struct MokaCache<K, V>(Mutex<HashMap<K, V>>, fn(&V) -> Duration);
        pub fn build_moka_cache_value_ttl<K, V>(_: u64, ttl: fn(&V) -> Duration) -> MokaCache<K, V> { MokaCache(Mutex::new(HashMap::new()), ttl) }
        #[tonic::async_trait]
        impl<K: Eq + Hash + Send + Sync + 'static, V: Clone + Send + Sync + 'static> engine::hydrator::CacheStore<K, V> for MokaCache<K, V> {
            async fn get(&self, key: &K) -> Option<V> { self.0.lock().unwrap().get(key).cloned() }
            async fn insert(&self, key: K, value: V) { (self.1)(&value); self.0.lock().unwrap().insert(key, value); }
        }
    }
}
'''

MAIN = r'''#![allow(dead_code, unused)]
#[path = "@U@/home-mixer/params/mod.rs"] mod params;
mod models {
    pub mod candidate {
        #[derive(Clone, Debug, Default)] pub struct PostCandidate { @CANDIDATE@ }
        pub trait CandidateHelpers { fn get_original_tweet_id(&self) -> u64; }
        impl CandidateHelpers for PostCandidate { @HELPER@ }
    }
    pub mod candidate_features {
        use thrift::protocol::{TInputProtocol, TOutputProtocol, TType};
        use xai_strato::MValCodec;
        @FEATURES@
    }
    pub mod query {
        use xai_feature_switches::Params;
        #[derive(Clone, Default)] pub struct ScoredPostsQuery { @QUERY@ }
        impl ScoredPostsQuery { @QUERY_FNS@ }
        impl xai_candidate_pipeline::candidate_pipeline::PipelineQuery for ScoredPostsQuery {
            fn params(&self) -> &Params { &self.params }
            fn decider(&self) -> Option<&xai_decider::Decider> { None }
        }
    }
}
mod filters { #[path = "@HERE@/topic_ids_filter.rs"] pub mod topic_ids_filter; }
mod candidate_hydrators { #[path = "@HERE@/filtered_topics_hydrator.rs"] pub mod filtered_topics_hydrator; }

use candidate_hydrators::filtered_topics_hydrator::FilteredTopicsHydrator;
use filters::topic_ids_filter::{TopicFilteringOverrideMap, TopicIdsFilter};
use models::{candidate::PostCandidate, candidate_features::{FilteredTopicsByExperiment, TopicFilteringExperiment}, query::ScoredPostsQuery};
use std::{collections::HashMap, future::Future, io::BufRead, pin::Pin, sync::Arc};
use xai_candidate_pipeline::{candidate_pipeline::PipelineStage, component_library::clients::StratoClient, filter::Filter, hydrator::{Hydrator, TwoPhaseHydrator}};
use xai_strato::{ids, Bytes};

type Look = Option<Option<Arc<FilteredTopicsByExperiment>>>;
type Own = FilteredTopicsHydrator;

/// Answers by the number of the original post. In the mode `short` the last answer is missing.
struct Client { answers: HashMap<u64, String>, short: bool }
impl StratoClient for Client {
    fn batch_get_filtered_topics_by_experiment<'a>(&'a self, ids: &'a [u64]) -> Pin<Box<dyn Future<Output = Vec<Result<Bytes, Box<dyn std::error::Error>>>> + Send + 'a>> {
        let answers = &self.answers;
        let give = move |i: &u64| -> Result<Bytes, Box<dyn std::error::Error>> { match answers[i].as_str() { "E" => Err("lost".into()), text => Ok(Bytes(text.to_string())) } };
        let texts: Vec<u64> = ids.iter().copied().take(ids.len() - self.short as usize).collect();
        Box::pin(async move { texts.iter().map(give).collect::<Vec<_>>() })
    }
}

fn list(s: &str) -> Option<Vec<i64>> { if s == "-" { None } else { Some(ids(s)) } }
fn cell(l: &Option<Vec<i64>>) -> String { match l { None => "-".into(), Some(l) if l.is_empty() => ".".into(), Some(l) => l.iter().map(i64::to_string).collect::<Vec<_>>().join("+") } }
fn lists(a: &FilteredTopicsByExperiment) -> [&Option<Vec<i64>>; 6] {
    [&a.unfiltered_topic_ids, &a.curated_v0_topic_ids, &a.curated_v0_v1_topic_ids, &a.post_based_90pct_topic_ids, &a.post_based_75pct_topic_ids, &a.post_based_50pct_topic_ids] }
fn show(look: &Look) -> String { match look { None => "F".into(), Some(None) => "N".into(),
    Some(Some(a)) => { let found: Vec<_> = lists(a).iter().enumerate().filter(|(_, l)| l.is_some()).map(|(i, l)| format!("{}:{}", i + 1, cell(l))).collect();
        if found.is_empty() { "0:.".into() } else { found.join("&") } } } }
fn look(s: &str) -> Look { match s { "F" => None, "N" => Some(None), s => { let mut a = FilteredTopicsByExperiment::default();
    for f in s.split('&') { let (i, l) = f.split_once(':').unwrap(); let l = Some(ids(l)); match i { "1" => a.unfiltered_topic_ids = l, "2" => a.curated_v0_topic_ids = l,
        "3" => a.curated_v0_v1_topic_ids = l, "4" => a.post_based_90pct_topic_ids = l, "5" => a.post_based_75pct_topic_ids = l, "6" => a.post_based_50pct_topic_ids = l, _ => {} } }
    Some(Some(Arc::new(a))) } } }
fn labels(cs: &[PostCandidate]) -> String { cs.iter().map(|c| format!("{}/{}", cell(&c.filtered_topic_ids), cell(&c.unfiltered_topic_ids))).collect::<Vec<_>>().join(";") }
fn tags(cs: &[PostCandidate]) -> String { cs.iter().map(|c| format!("#{}", c.tweet_id)).collect::<Vec<_>>().join(" ") }

fn case(line: &str) -> String {
    let f: Vec<&str> = line.split('\t').collect();
    let [mode, topics, excluded, id, overrides, posts, given] = f[..] else { panic!("columns") };
    let mut q = ScoredPostsQuery { topic_ids: ids(topics), excluded_topic_ids: ids(excluded), ..Default::default() };
    if id != "?" { q.params.set(params::TopicFilteringId, id.to_string()); }
    if overrides != "?" { q.params.set(params::TopicFilteringOverrides, overrides.to_string()); }
    let mut answers = HashMap::new();
    let before: Vec<PostCandidate> = posts.split(';').map(|p| { let f: Vec<&str> = p.split(',').collect(); let [n, of, a, b, has] = f[..] else { panic!("post") };
        let (n, of): (u64, u64) = (n.parse().unwrap(), of.parse().unwrap());
        answers.insert(of, has.to_string());
        PostCandidate { tweet_id: n, retweeted_tweet_id: (of != n).then_some(of), filtered_topic_ids: list(a), unfiltered_topic_ids: list(b) } }).collect();
    let client = Arc::new(Client { answers, short: mode == "short" });
    let new = || FilteredTopicsHydrator::new(client.clone());

    let looks: Vec<Look> = if mode == "given" { given.split(';').filter(|s| !s.is_empty()).map(look).collect() }
        else { tokio::block_on(<Own as TwoPhaseHydrator<ScoredPostsQuery, PostCandidate>>::fetch(&new(), &q, &before)).unwrap() };
    let fetched = looks.iter().map(show).collect::<Vec<_>>().join(";");
    let mut cs = before.clone();
    <Own as TwoPhaseHydrator<ScoredPostsQuery, PostCandidate>>::apply(&new(), &q, &mut cs, looks);
    if mode != "given" {
        // The two ways in which the engine runs such a hydrator.
        let mut two = before.clone();
        let output = tokio::block_on(<Own as Hydrator<ScoredPostsQuery, PostCandidate>>::fetch_output(&new(), &q, &two, PipelineStage::Hydrator));
        <Own as Hydrator<ScoredPostsQuery, PostCandidate>>::apply_output(&new(), &q, &mut two, output);
        assert_eq!(labels(&two), labels(&cs));
        let mut old = before.clone();
        let output = tokio::block_on(<Own as Hydrator<ScoredPostsQuery, PostCandidate>>::hydrate(&new(), &q, &old));
        <Own as Hydrator<ScoredPostsQuery, PostCandidate>>::update_all(&new(), &mut old, output);
        assert_eq!(labels(&old), labels(&cs));
    }
    // What the map of overrides has for each requested topic, through its public functions.
    let map = TopicFilteringOverrideMap::parse(&q.params.get(params::TopicFilteringOverrides));
    let mut seen: Vec<String> = vec![];
    for &t in &q.topic_ids {
        let (a, b) = (map.resolve(&[t], TopicFilteringExperiment::Unfiltered), map.resolve(&[t], TopicFilteringExperiment::CuratedV0));
        let entry = format!("{t}:{}", a.as_proto_mode());
        if a == b && !seen.contains(&entry) { seen.push(entry); }
    }
    let on = [<Own as TwoPhaseHydrator<ScoredPostsQuery, PostCandidate>>::enable(&new(), &q), <TopicIdsFilter as Filter<ScoredPostsQuery, PostCandidate>>::enable(&TopicIdsFilter, &q)];
    let after = labels(&cs);
    let result = <TopicIdsFilter as Filter<ScoredPostsQuery, PostCandidate>>::filter(&TopicIdsFilter, &q, cs);
    [q.params.get(params::TopicFilteringId), seen.join("+"), format!("{}{}", on[0] as u8, on[1] as u8), fetched, after, tags(&result.kept), tags(&result.removed)].join("\t")
}
fn main() {
    for line in std::io::stdin().lock().lines() { println!("{}", case(&line.unwrap())); }
}
'''
CRATES = ["xai_strato", "thrift"]


def rust_base(up, tmp):
    """The stand-ins and X's candidate-pipeline crate."""
    base = tmp / "base"
    base.mkdir()
    for name, text in (("macros", Delivery.MACROS), ("stubs", Delivery.STUBS + STUBS), ("pipeline", PIPELINE)):
        (base / f"{name}.rs").write_text(text)
    rustc = Delivery.RUSTC
    Delivery.run([*rustc, "--crate-type", "proc-macro", "--crate-name", "macros", "macros.rs"], base)
    (macros,) = (p for p in base.glob("*macros.*") if p.suffix in (".so", ".dylib", ".dll"))
    Delivery.run([*rustc, "--crate-type", "rlib", "--crate-name", "stubs", "--extern", f"macros={macros}", "stubs.rs"], base)
    Delivery.run([*rustc, "-C", "debug-assertions", "--crate-type", "rlib", "-L", base, "--crate-name", "engine", *externs(base), up / "candidate-pipeline/lib.rs"], base)
    Delivery.run([*rustc, "--crate-type", "rlib", "-L", base, "--crate-name", "xai_candidate_pipeline", *externs(base), "--extern", f"engine={base}/libengine.rlib", "pipeline.rs"], base)
    return base


def externs(base):
    return [*Delivery.externs(base), *(x for c in CRATES for x in ("--extern", f"{c}={base}/libstubs.rlib"))]


def rust_binary(up, base, tmp, name, src):
    """The harness around the files in `src`."""
    here = tmp / f"rust-{name}"
    here.mkdir()
    for path in (HYDRATOR, FILTER):
        (here / Path(path).name).write_text(src[path])
    features, candidate, query = src[FEATURES], src[CANDIDATE], src[QUERY]
    # From the enum to the end of the decoder, in one piece.
    start = features.index("#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\npub enum TopicFilteringExperiment {")
    decoder = Filters.item(features, "impl MValCodec for FilteredTopicsByExperiment {")
    fields = lambda d: " ".join(f"pub {k}: {v}," for k, v in d.items())
    helpers = candidate[candidate.index("impl CandidateHelpers for PostCandidate"):]
    parts = {
        "U": up.as_posix(), "HERE": here.as_posix(),
        "CANDIDATE": fields(Filters.struct_fields(candidate, "PostCandidate", ["tweet_id", "retweeted_tweet_id", "filtered_topic_ids", "unfiltered_topic_ids"])),
        "HELPER": Filters.item(helpers, "fn get_original_tweet_id("),
        "FEATURES": features[start:features.index(decoder) + len(decoder)],
        "QUERY": fields(Filters.struct_fields(query, "ScoredPostsQuery", ["params", "topic_ids", "excluded_topic_ids"])),
        "QUERY_FNS": "\n".join(Filters.item(query, f"pub fn {f}(") for f in ("is_topic_request", "is_bulk_topic_request", "has_excluded_topics")),
    }
    text = MAIN
    for key, value in parts.items():
        text = text.replace(f"@{key}@", value)
    (here / "main.rs").write_text(text)
    Delivery.run([*Delivery.RUSTC, "-C", "debug-assertions", "--crate-name", "harness", *externs(base), "--extern", f"xai_candidate_pipeline={base}/libxai_candidate_pipeline.rlib",
                  "-L", base, "main.rs"], here)
    return here / "harness"


def by_rust(binary, name, cases):
    """For each request: experiment id, overrides, `enable`, lookups, labels, kept, removed."""
    lines = Delivery.run([binary], binary.parent, input="\n".join(cases) + "\n").split("\n")[:-1]
    cells = [line.split("\t") for line in lines]
    if len(cells) != len(cases) or any(len(c) != 7 for c in cells):
        fail(f"{name}: Rust gives {len(lines)} answers for {len(cases)} requests")
    return cells


# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""
import TopicFilterProof.Tables
import TopicHydrationProof.Context
namespace TopicHydration.Driver
open Bridge
open TopicFilter (Post postsV published)

@MODEL@

structure Texts where
  enable : Rs
  experiment : Rs
  apply : Rs
  parse : Rs
  labelsFor : Rs
  resolve : Rs

/-- The contexts of `Context.lean`, with these texts in place of the published ones. -/
def feature (t : Rs) : TopicFilter.Linked Unit := callFn (featureCtx fm) "Self" t
def experimentWith (t : Texts) (table : Table) : Ctx Unit := { experimentCtx fm table with
  fns := [("TopicFilteringExperiment::parse", feature t.parse), ("TopicFilteringOverrideMap::parse", overridesFn table)]
  meths := [("is_bulk_topic_request", false, TopicFilter.helper fm TopicFilter.Src.isBulkTopicRequest),
    ("has_excluded_topics", false, TopicFilter.helper fm TopicFilter.Src.hasExcludedTopics), ("resolve", false, callFn (resolveCtx fm) "Self" t.resolve)] }
def applyWith (t : Texts) (table : Table) : Ctx Unit := { applyCtx fm table with
  fns := [("experiment", callFn (experimentWith t table) "Self" t.experiment)]
  meths := [("iter_mut", true, iterMut fm), ("topic_ids_for_experiment", false, feature t.labelsFor)] }
def applied (t : Texts) (table : Table) (q : Request Unit) (cs : List (Post Unit)) (vals : List Look) : Option (Val Unit) :=
  match callFn (applyWith t table) "Self" t.apply [.val selfV, .val q.ask.enc, .val (.ref 0 []), .val (looksV vals)] [("candidates", postsV cs)] with
  | .ok _ s => atLevel 0 s
  | _ => none

/-! ## Reading and writing -/

def kindAt (n : Nat) : Kind := match n with
  | 1 => .curatedV0
  | 2 => .curatedV0V1
  | 3 => .post90
  | 4 => .post75
  | 5 => .post50
  | _ => .unfiltered
def parts (sep s : String) : List String := if s == "" then [] else s.splitOn sep
def list (s : String) : Option (List Int) := if s == "-" then none else if s == "." then some [] else some ((s.splitOn "+").map String.toInt!)
def look (s : String) : Look :=
  if s == "F" then .failed else if s == "N" then .empty else .found <| (s.splitOn "&").foldl (init := ({} : Answer)) fun a f => match f.splitOn ":" with
    | ["1", l] => { a with unfiltered := list l }
    | ["2", l] => { a with curatedV0 := list l }
    | ["3", l] => { a with curatedV0V1 := list l }
    | ["4", l] => { a with post90 := list l }
    | ["5", l] => { a with post75 := list l }
    | ["6", l] => { a with post50 := list l }
    | _ => a
def post (s : String) : Post Unit := match s.splitOn "," with
  | n :: _ :: a :: b :: _ => { filtered := list a, unfiltered := list b, rest := [("tweet_id", .int .i64 n.toInt!)] }
  | _ => { filtered := none, unfiltered := none }
def pair (s : String) : Int × Kind := match s.splitOn ":" with
  | [t, k] => (t.toInt!, kindAt k.toNat!)
  | _ => (0, .unfiltered)

def number : Val Unit → String
  | .int _ n => toString n
  | _ => "?"
def showList : Option (Val Unit) → String
  | some .none => "-"
  | some (.some (.list [])) => "."
  | some (.some (.list vs)) => "+".intercalate (vs.map number)
  | _ => "?"
def showLabels : Val Unit → String
  | .struct _ fs => showList (Bridge.assoc "filtered_topic_ids" fs) ++ "/" ++ showList (Bridge.assoc "unfiltered_topic_ids" fs)
  | _ => "?"
def showTag : Val Unit → String
  | .struct _ fs => "#" ++ ((Bridge.assoc "tweet_id" fs).map number).getD "?"
  | _ => "?"
def each (sep : String) (f : Val Unit → String) : Val Unit → String
  | .list vs => sep.intercalate (vs.map f)
  | _ => "?"
def flag : Option (Val Unit) → String
  | some (.bool b) => if b then "1" else "0"
  | _ => "?"
def line (on on' posts result : Option (Val Unit)) : String := match posts, result with
  | some cs, some (.struct "FilterResult" [("kept", a), ("removed", b)]) =>
    s!"{flag on}{flag on'}|{each ";" showLabels cs}|{each " " showTag a}|{each " " showTag b}"
  | none, _ => "apply is stuck"
  | _, _ => "filter is stuck"

/-- What the texts give, and what the specification gives. -/
def answer (t : Texts) (same : Bool) (text : String) : String := match text.splitOn "\t" with
  | [topics, excluded, id, overrides, seen, posts, looks] =>
    let q : Request Unit := { topics := (list topics).getD [], excluded := (list excluded).getD [], id, overrides }
    let table : Table := fun raw => if raw == overrides then (parts "+" seen).map pair else []
    let cs := (parts ";" posts).map post
    let vals := (parts ";" looks).map look
    let filterOn := TopicFilter.runEnable fm published false TopicFilter.Src.enable q.ask
    let after := applied t table q cs vals
    let byText := fun (stats : Bool) => line (runEnable fm t.enable q) filterOn after
      (after.bind fun posts => run (TopicFilter.ctx fm published stats) TopicFilter.Src.filter [TopicFilter.selfV, q.ask.enc, posts])
    let on : Option (Val Unit) := some (.bool (!q.topics.isEmpty || !q.excluded.isEmpty))
    let hs := hydrated (chosen table q) cs vals
    let spec := line on on (some (postsV hs)) (some (TopicFilter.resultV (TopicFilter.outcome published q.ask hs)))
    let linked := line (runEnable fm Src.enable q) filterOn (runApply fm table Src.apply q cs vals) (runBoth fm table published true Src.apply TopicFilter.Src.filter q cs vals)
    "\t".intercalate ([byText true, byText false] ++ if same then [linked, spec] else [])
  | _ => "no request"

def readText (folder name : String) : IO Rs := do
  let some r := parseItem (← IO.FS.readFile s!"{folder}/{name}") | throw (IO.userError s!"{name} is outside the fragment")
  return r

/-- The requests, the folder of the texts, and whether they have to be those of `Source.lean`. -/
def main (args : List String) : IO Unit := do
  let [cases, folder, same] := args | throw (IO.userError "three arguments")
  let enable ← readText folder "enable"
  let experiment ← readText folder "experiment"
  let apply ← readText folder "apply"
  let parse ← readText folder "parse"
  let labelsFor ← readText folder "labelsFor"
  let resolve ← readText folder "resolve"
  let t : Texts := { enable, experiment, apply, parse, labelsFor, resolve }
  let own := t.enable == Src.enable && t.experiment == Src.experiment && t.apply == Src.apply && t.parse == Src.parse && t.labelsFor == Src.labelsFor && t.resolve == Src.resolve
  if same == "same" && !own then throw (IO.userError "not the trees of Source.lean")
  for c in (← IO.FS.readFile cases).splitOn "\n" do
    IO.println (answer t (same == "same") c)
end TopicHydration.Driver
def main (args : List String) : IO Unit := TopicHydration.Driver.main args
"""


def compile_lean(tmp):
    """What the driver imports, and the driver."""
    lib = tmp / "lib"

    def build(module):
        name = module.replace(".", "/")
        target = lib / f"{name}.olean"
        target.parent.mkdir(parents=True, exist_ok=True)
        done = run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", target, ROOT / f"{name}.lean"], ROOT, LEAN_PATH=str(lib))
        if done.returncode:
            fail(f"{module} does not compile\n{done.stdout[:3000]}")

    order = closure("TopicFilterProof.Tables", closure("TopicHydrationProof.Context", []))
    # Filters.lean is long and imports nothing from here. Only the tables need it.
    with ThreadPoolExecutor(2) as pool:
        long = pool.submit(build, "Filters")
        for module in order:
            if module not in ("Filters", "TopicFilterProof.Tables"):
                build(module)
        long.result()
    build("TopicFilterProof.Tables")
    # The numbers without meaning are those of checks/TopicFilter.py.
    model = TopicFilter.DRIVER[TopicFilter.DRIVER.index("/-- No floating-point"):TopicFilter.DRIVER.index("abbrev Row")]
    (tmp / "Main.lean").write_text(DRIVER.replace("@MODEL@", model.strip()))
    return lib


def by_lean(tmp, lib, name, texts, cases, theirs, same):
    """`enable`, labels, kept and removed for each request. Lean gets the experiment id, the overrides and the lookups from Rust."""
    folder = tmp / f"lean-{name}"
    folder.mkdir()
    for _, own, _ in NAMES:
        (folder / own).write_bytes(texts[own].encode())
    rows = []
    for c, (id, seen, _, looks, *_) in zip(cases, theirs):
        _, topics, excluded, _, overrides, posts, _ = c.split("\t")
        rows.append("\t".join([topics, excluded, id, "" if overrides == "?" else overrides, seen, posts, looks]))

    def part(i):
        some = rows[i::WORKERS]
        if not some:
            return []
        (folder / f"cases{i}").write_text("\n".join(some))
        done = run(["lean", "--run", tmp / "Main.lean", folder / f"cases{i}", folder, "same" if same else "edited"], tmp, LEAN_PATH=str(lib))
        lines = done.stdout.split("\n")[:-1]
        if done.returncode or len(lines) != len(some):
            fail(f"{name}: Lean gives {len(lines)} answers for {len(some)} requests\n{done.stdout[-2000:]}")
        return lines

    with ThreadPoolExecutor(WORKERS) as pool:
        parts = list(pool.map(part, range(WORKERS)))
    out = [parts[i % WORKERS][i // WORKERS].split("\t") for i in range(len(cases))]
    for c, cells in zip(cases, out):
        if len(cells) != (4 if same else 2) or len(set(cells)) != 1:
            fail(f"{name}: the runs with and without a receiver, the linked run or the specification differ\n{c}\n{cells}")
    return [cells[0] for cells in out]


# --- 3. the edits -------------------------------------------------------------------

SKIP = "            let Some(topics) = topics else {\n                continue;\n            };\n"
# Name, file, old text, new text, the request that shows it, and the answer of the edited code to it.
EDITS = [
    ("a failed lookup clears the labels", HYDRATOR, SKIP, "            let Some(topics) = topics else {\n                candidate.filtered_topic_ids = None;\n"
     "                candidate.unfiltered_topic_ids = None;\n                continue;\n            };\n", "old labels", "11|F;N;F;N|-/-;-/-;-/-;-/-||#1 #2 #3 #4"),
    ("no data leaves the old labels", HYDRATOR, SKIP, SKIP + "            if topics.is_none() {\n                continue;\n            }\n", "old labels",
     "11|F;N;F;N|42/-;42/-;42/-;42/-|#1 #2 #3 #4|"),
    ("only the first lookup is used", HYDRATOR, "candidates.iter_mut().zip(values)", "candidates.iter_mut().zip(values.into_iter().take(1))", "old labels",
     "11|F;N;F;N|42/-;42/-;42/-;42/-|#1 #2 #3 #4|"),
    ("unfiltered labels only beside themselves", HYDRATOR, "experiment != TopicFilteringExperiment::Unfiltered", "experiment == TopicFilteringExperiment::Unfiltered",
     "over the supertopic", "11|1:{pop}&6:{music};6:{music}|{music}/-;{music}/-||#1 #2"),
    ("unfiltered labels always", HYDRATOR, "                None\n            };", "                topic_ids(TopicFilteringExperiment::Unfiltered)\n            };",
     "an excluded topic changes the list", "11|1:44&6:42;1:42&6:44|44/44;42/42|#2|#1"),
    ("more than six topics keep the experiment", HYDRATOR, "query.is_bulk_topic_request() || query.has_excluded_topics()", "query.has_excluded_topics()", "seven topics",
     "11|1:{politics}&6:99;F;N;F|99/{politics};-/-;-/-;{politics}/-|#1 #2 #3|#4"),
    ("excluded topics keep the experiment", HYDRATOR, "query.is_bulk_topic_request() || query.has_excluded_topics()", "query.is_bulk_topic_request()",
     "an excluded topic changes the list", "11|1:44&6:42;1:42&6:44|42/44;44/42|#1|#2"),
    ("overrides are not used", FILTER, "return exp;", "return default;", "two overrides", "11|2:99&5:42|-/-||#1"),
    ("only the first topic has an override", FILTER, "                return exp;\n            }\n        }", "                return exp;\n            }\n            return default;\n        }",
     "an override for the second topic", "11|5:42|-/-||#1"),
    ("an unknown name is the default experiment", FEATURES, "_ => Self::Unfiltered,", "_ => Self::PostBased50Pct,", "an unknown experiment", "11|1:42&6:44|44/42||#1"),
    ("one experiment reads another list", FEATURES, "PostBased75Pct => self.post_based_75pct_topic_ids", "PostBased75Pct => self.post_based_50pct_topic_ids", "two overrides",
     "11|2:99&5:42|-/-||#1"),
    ("on only with both kinds of topics", HYDRATOR, "query.is_topic_request() || query.has_excluded_topics()", "query.is_topic_request() && query.has_excluded_topics()",
     "old labels", "01|F;N;F;N|42/-;-/-;42/-;-/-|#1 #3|#2 #4"),
    ("empty bytes are a failure", HYDRATOR, "Ok(_) => Some(None),", "Ok(_) => None,", "old labels", "11|F;F;F;N|42/-;42/-;42/-;-/-|#1 #2 #3|#4"),
    ("an error of the client is no data", HYDRATOR, 'fetch error: {}", e);\n            None', 'fetch error: {}", e);\n            Some(None)', "old labels",
     "11|N;N;F;N|-/-;-/-;42/-;-/-|#3|#1 #2 #4"),
]


def edited(src, texts):
    """For each edit all sources and the six texts after it."""
    out = []
    for name, path, old, new, _, _ in EDITS:
        # An edit may name text that a second item of the file repeats, so it is made inside its own item if there is one.
        homes = [own for p, own, _ in NAMES if p == path and texts[own].count(old) == 1]
        if len(homes) > 1:
            fail(f"{name}: the edit fits {homes}")
        if homes:
            changed = {**texts, homes[0]: once(texts[homes[0]], old, new)}
            file = once(src[path], texts[homes[0]], changed[homes[0]])
        else:
            changed, file = texts, once(src[path], old, new)
        out.append(({**src, path: file}, changed))
    return out


# --- all of it ----------------------------------------------------------------------

def load(up):
    """The files that are compiled or quoted, with their pinned digests."""
    digests = {HYDRATOR: OWN_DIGEST}
    digests |= {p: d for p, d in Delivery.COMPILED.items() if p.startswith(("candidate-pipeline/", "home-mixer/params/"))}
    digests |= {p: Filters.DIGESTS[p] for p in (FEATURES, FILTER, CANDIDATE, QUERY)}
    src = {}
    for path, digest in digests.items():
        data = (up / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            fail(f"unexpected source for {path}")
        src[path] = data.decode()
    return src


def shown(cells):
    """The part of an answer of Rust that the named requests state."""
    return "|".join(cells[2:])


def differ(name, cases, theirs, ours):
    for c, a, b in zip(cases, theirs, ours):
        if "|".join([a[2], *a[4:]]) != b:
            fail(f"{name}\n{c}\nRust {a}\nLean {b}")


def tally(some, answers):
    """What compiled Rust did with each post, by its lookup."""
    seen = Counter()
    turned = 0
    for (_, c), (_, _, _, looks, after, kept, gone) in zip(some, answers):
        posts = [p.split(",") for p in c.split("\t")[5].split(";")]
        looks = looks.split(";") if looks else []
        order = [int(t[1:]) for t in gone.split()]
        turned += order != sorted(order)
        for i, (p, now) in enumerate(zip(posts, after.split(";"))):
            old = f"{p[2]}/{p[3]}"
            state = "no lookup" if i >= len(looks) else {"F": "failed", "N": "no data"}.get(looks[i], "found")
            if state in ("failed", "no lookup") and now != old or state == "no data" and now != "-/-":
                fail(f"a post with {state} goes from {old} to {now}\n{c}")
            seen[state, "kept" if f"#{p[0]}" in kept.split() else "removed"] += 1
            seen[state, "labels changed"] += now != old
        seen["lookups without a post"] += max(0, len(looks) - len(posts))
    for state in ("failed", "no lookup", "no data", "found"):
        if not seen[state, "kept"] or not seen[state, "removed"]:
            fail(f"{state}: {seen[state, 'kept']} kept and {seen[state, 'removed']} removed")
    if not turned or not seen["lookups without a post"] or not seen["no data", "labels changed"]:
        fail("the random requests miss a case")
    return seen, turned


def main():
    if not 2 <= len(sys.argv) <= 3 or sys.argv[2:] not in ([], ["--text"]):
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    src = load(up)
    texts, altered = check_text(src)
    changes = edited(src, texts)
    print(f"ok    6 texts and {len(DECLS)} declarations match upstream, and {altered} altered copies do not", flush=True)
    if sys.argv[2:]:
        print("PASS for the texts only. Lean and Rust did not run")
        return
    k = TopicFilter.constants(src[FILTER])
    fixed, some = named(k), drawn(k)
    cases = [c for c, _ in fixed.values()] + [c for _, c in some]
    with TemporaryDirectory(prefix="topic-hydration-") as folder:
        tmp = Path(folder).resolve()

        def rust():
            base = rust_base(up, tmp)
            return base, rust_binary(up, base, tmp, "published", src)
        with ThreadPoolExecutor(2) as pool:
            first, lean = pool.submit(rust), pool.submit(compile_lean, tmp)
            (base, binary), lib = first.result(), lean.result()

        theirs = by_rust(binary, "published", cases)
        for (name, (c, expected)), cells in zip(fixed.items(), theirs):
            if shown(cells) != expected:
                fail(f"{name}: Rust gives {shown(cells)} and not {expected}\n{c}")
        differ("published", cases, theirs, by_lean(tmp, lib, "published", texts, cases, theirs, True))
        seen, turned = tally(some, theirs[len(fixed):])
        print(f"ok    compiled Rust, the texts run in Lean and the specification agree on {len(cases)} requests, in order. {turned} of the random ones remove posts out of order", flush=True)
        for state in ("failed", "no lookup", "no data", "found"):
            print(f"      {state}: {seen[state, 'kept']} kept, {seen[state, 'removed']} removed, labels changed on {seen[state, 'labels changed']}", flush=True)

        # A few random requests of each kind beside the named ones.
        few = [c for c, _ in fixed.values()] + [c for i, (_, c) in enumerate(some) if i % 15 == 0]
        before = dict(zip(cases, map(shown, theirs)))
        parsed = {c: a[1] for c, a in zip(cases, theirs)}
        with ThreadPoolExecutor(WORKERS) as pool:
            binaries = list(pool.map(lambda i: rust_binary(up, base, tmp, f"edit{i}", changes[i][0]), range(len(EDITS))))
        ids = {"pop": k["XAI_POP"], "music": k["XAI_MUSIC"], "politics": k["XAI_POLITICS"]}
        for i, (name, path, _, _, at, expected) in enumerate(EDITS):
            now = by_rust(binaries[i], name, few)
            for key, value in ids.items():
                expected = expected.replace(f"{{{key}}}", str(value))
            got = shown(now[few.index(fixed[at][0])])
            if got != expected or got == fixed[at][1]:
                fail(f"{name}: the edited Rust gives {got} for {at!r}, not {expected}")
            # An edited `resolve` would hide the overrides from Lean, which then agrees whatever its text says.
            told = [[a[0], parsed[c], *a[2:]] for c, a in zip(few, now)] if path == FILTER else now
            differ(name, few, now, by_lean(tmp, lib, f"edit{i}", changes[i][1], few, told, False))
            print(f"ok    {name}: {sum(shown(a) != before[c] for c, a in zip(few, now))} of {len(few)} answers change, and Lean gives the same ones", flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
