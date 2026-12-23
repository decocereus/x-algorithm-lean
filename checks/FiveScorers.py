#!/usr/bin/env python3
"""Check FiveScorers.lean and FiveProof/ against an upstream checkout.

    python3 -B checks/FiveScorers.py /path/to/x-algorithm

FiveProof/ embeds no text of its own. It runs the texts of AttachProof/, OutcomeProof/, PageProof/, TopKProof/ and StageProof/.

1. Those texts, and what the theorems take from the text around them, must equal upstream. This uses the comparisons of the checks of those folders.
2. Upstream's five scorer files, author_cold_start.rs, both files of candidate-pipeline/ with the traits, top_k_score_selector.rs, video_carousel.rs
   and the parameters are compiled whole. The pipeline's own `score` and `select` and the constructor's list of scorers are cut from their files. What
   the program gets from outside is a stand-in that a request scripts. The same requests go through `Outer.stage5` and `Outer.selectorRun`, which the
   theorems are about, on binary64. After the five scorers every post must agree, with its predictions, slot, score and probability. So must the
   lists `selected` and `non_selected`, the carousel score of each post, the outside calls with their arguments and order, and how the request ends.
3. The requests of FiveProof/Examples.lean, the page of 51 posts of FiveProof/Level.lean and larger pages go through the same program. The posts and the order
   must be those of the theorems. Rust also reports which `score` bodies it entered. In "all five run" these must be all five.
4. The same with edits of the texts and of the order of the scorers. Compiled Rust must change, and Lean must follow it.

NaN: the library may panic or give any order if the comparison of a sort is not consistent. The model has only the panic. So those requests cannot be compared to
the end, and they do not count as agreement. `agree` finds them by comparing the scores that Rust gave to that sort, and not by looking for a NaN. Their number
must be OPEN. Up to the sort they must be equal, Lean must stop at it, and Rust may only have dealt the scores again or stopped too. Every other request, with a
NaN or without, must be equal to the last bit. `test_agree` has made-up differences that must be refused.

The sign of a NaN carousel score: `CarouselScoring::score` can be 0 * infinity. Rust leaves the sign of that NaN open, x86-64 and ARM64 differ in it, and `total_cmp`
sorts by it. So such a request has one right answer for each choice of signs. The theorems have `score` as a parameter and cover each choice. Rust prints the bits
of all its carousel scores. Lean works out every score itself and must get the same bits. Only where it gets a NaN too does it take the sign from Rust, and it stops
if a sign is missing or is given for a number. With these signs the answers must be equal, as for all other requests. `ruled` also sorts the extras in Python by the
bits that Rust printed. Lean must then give the right answer for both signs, whichever of them this machine has.

It does not compile the proofs. Needs lean and rustc on PATH, and the Python standard library. Work happens in a temporary folder. FIVE_WORKERS is the
number of programs that run at the same time, 3 if it is not set.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import sys
import time
from struct import pack, unpack

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import PageRerank as Page
import PredictionAttach as Attach
import RankerOutcome
import RunnerComposition
import StageRunner
import TopKSelection as Top
from PredictionAttach import answer, post, scores
from RankerOutcome import INF, NAN, RUSTC, fl, gave, opt, row, seq
from Reranking import READER

ROOT = Path(__file__).resolve().parent.parent
RUNNER, PIPELINE, SELECTOR, CONFIG = Attach.RUNNER, Attach.PIPELINE, "candidate-pipeline/selector.rs", "home-mixer/params/config.rs"
fail, need, run = RunnerComposition.fail, RunnerComposition.need, RunnerComposition.run
CASES, EDIT_CASES, LARGE, NANS, ODD, WORKERS = 900, 150, 3, 150, 100, int(os.environ.get("FIVE_WORKERS", 3))
# Where each file goes in the crate.
PLACES = {
    "scorer": Attach.SCORER, "selector": SELECTOR, "params/mod": "home-mixer/params/mod.rs", "params/config": CONFIG, "params/param": Attach.PARAMS,
    **{f"scorers/{Path(f).stem}": f for f in (Attach.PHOENIX, Attach.VIDEO, Attach.RANKER, Attach.COLD, Page.DECODE, Page.EXPLORE)},
    "selectors/top_k_score_selector": Top.TOP_K, "util/video_carousel": Top.CAROUSEL,
}
FIXED = {PIPELINE: ["        let selector = TopKScoreSelector;", "    selector: TopKScoreSelector,"]}
BUILT = re.compile(r"        let scorers: Vec<Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>> = (vec!\[\n.*?\n        \]);", re.S)


# --- Rust ---------------------------------------------------------------------------

def between(text, a, b):
    return text[text.index(a):text.index(b)]


# The program of checks/PredictionAttach.py stops after three scorers and has stand-ins for the rest. These replace each of them by upstream's file, and add
# what the two scorers and the selector read.
M = Attach.MAIN
SWAPS = [
    ("extern crate self as xai_candidate_pipeline;", "extern crate self as xai_candidate_pipeline; extern crate self as xai_home_mixer_proto; extern crate self as xai_value_model;"),
    ("pub mod scorer;\n", """pub mod scorer;
pub mod selector;
pub mod selectors { pub mod top_k_score_selector; }
pub mod field { pub struct Empty; } pub struct Span; impl Span { pub fn current() -> Self { Self } pub fn record<T>(&self, _: &str, _: T) {} }
#[derive(Clone, Copy, Debug, PartialEq)] pub enum ServedType { ForYouInNetwork, ForYouPhoenixRetrievalPopularVideo, ForYouPhoenixRetrievalMoe }
pub const VALUE_MODEL_MULTIPLICATIVE: i32 = 1;
#[derive(Clone, Debug, Default)] pub struct ValueModelWeights { pub multiplicative: bool, pub cont_dwell_time: f64, pub video_continuation: f64 }
impl ValueModelWeights { pub fn set_multiplicative(&mut self, _: i32, _: f64, _: f64, _: f64) {} }
#[derive(Clone, Debug, Default)] pub struct PageDecodeParams { pub pool_n: u32, pub steps: u32, pub reward_head: Option<u32>, pub ranking_score_weights: Option<RankingScoreWeights>, @DECODE_PARAMS@ }
#[derive(Clone, Debug, Default)] pub struct RankingScoreWeights { @DECODE_WEIGHTS@ }
pub enum HistogramBuckets { Bucket0To50 }
pub mod sources { pub mod sid_source { use crate::{models::query::ScoredPostsQuery, params::EnableSidSource};
@SID@
} }
"""),
    ("pub fn finish_with_results<T>(self, _: &[T]) {} } }", "pub fn finish_with_results<T>(self, _: &[T]) {} pub fn finish_with_input(self, _: usize) {} } }"),
    ("pub enum PipelineStage { Scorer }", """pub enum PipelineStage { Scorer, Selector }
    impl PipelineStage { pub fn stat_labels(self, c: &'static str, r: &'static str) -> [(&'static str, &'static str); 2] { [("component", c), ("requests", r)] } }"""),
    ("use crate::{models::{candidate::PostCandidate as C, query::ScoredPostsQuery as Q}, scorer::Scorer, scorers::*};",
     "use crate::{models::{candidate::PostCandidate as C, query::ScoredPostsQuery as Q}, scorer::Scorer, scorers::*, selector::{SelectResult, Selector}, selectors::top_k_score_selector::TopKScoreSelector};"),
    ("V(vm_ranker::VMRanker) }", "V(vm_ranker::VMRanker), D(PageDecodeRerankScorer), E(PageRlExplorationScorer) }"),
    # What each scorer that runs gets. This is in the stand-in for `dyn Scorer`, outside of upstream's text.
    ("-> Vec<Result<C, String>> { each!(self, x => x.run(q, cs, s).await) }", """-> Vec<Result<C, String>> {
        let name = match self { Any::P(_) => "phoenix", Any::I(_) => "immersive", Any::V(_) => "ranker", Any::D(_) => "decode", Any::E(_) => "explore" };
        crate::enter(name, if matches!(self, Any::D(_) | Any::E(_)) { cs } else { &[] }); each!(self, x => x.run(q, cs, s).await) }"""),
    ("fn log(s: String) { now(|n| n.log.push(s)) }", """fn log(s: String) { now(|n| n.log.push(s)) }
pub fn enter<'a>(name: &str, cs: impl IntoIterator<Item = &'a PostCandidate>) { let cs = cs.into_iter().map(show).collect::<Vec<_>>().join(","); now(|n| n.entered.push(format!("{name}>{cs}"))) }"""),
    ("pub struct Now { log: Vec<String>,", "pub struct Now { entered: Vec<String>, log: Vec<String>,"),
    ("*n = Now { log: vec![],", "*n = Now { entered: vec![], log: vec![],"),
    ('format!("{out} | {}", now(|n| n.log.join("; "))) }', 'format!("{out} | {} | {}", now(|n| n.log.join("; ")), now(|n| n.entered.join(";"))) }'),
    ("Any::V($x) => $e } } }", """Any::V($x) => $e, Any::D($x) => $e, Any::E($x) => $e } } }
    use page_decode_rerank_scorer::PageDecodeRerankScorer; use page_rl_exploration_scorer::PageRlExplorationScorer;
    impl From<PageDecodeRerankScorer> for Any { fn from(x: PageDecodeRerankScorer) -> Self { Self::D(x) } } impl From<PageRlExplorationScorer> for Any { fn from(x: PageRlExplorationScorer) -> Self { Self::E(x) } }
    struct Box; impl Box { fn new<T: Into<Any>>(x: T) -> Any { x.into() } }
    /// The list of the constructor. `Box::new` makes the enum.
    pub fn built(phoenix_scorer: Any, immersive_video_scorer: Any, vm_ranker: Any) -> Vec<Any> { @BUILT@ }"""),
    ("        pub async fn stage(&self,", """        fn selector(&self) -> &TopKScoreSelector { &TopKScoreSelector } pub fn pick(&self, q: &Q, cs: Vec<C>) -> SelectResult<C> {
            // Those for the 50 places, by upstream's own two functions.
            let moe = crate::util::video_carousel::moe_source_is_carousel_only(q);
            crate::enter("select", cs.iter().filter(|c| !crate::util::video_carousel::is_carousel_only(c, moe))); self.select(q, cs) }
@SELECT@
        pub async fn stage(&self,"""),
    ("pub struct R; impl R {", "pub struct R; impl R { pub fn observe(&self, _: &str, _: &[(&str, &str)], _: f64, _: HistogramBuckets) {}"),
    ('"VMRanker.ranker_vm_rank" => log(format!("vm:{tag}")),', '"VMRanker.ranker_vm_rank" => log(format!("vm:{tag}")), "PageDecodeRerank.requests_sent" => log("decode:sent".into()), "PageDecodeRerank.picks_returned" => log(format!("decode:{n}")),'),
    ("pub home_future_time_5m_secs: Option<f64>, pub other: Option<f64> }", "pub home_future_time_5m_secs: Option<f64>, pub other: Option<f64>, pub vqv_score: Option<f64>, pub dwell_time: Option<f64>, pub not_interested_score: Option<f64> }"),
    ("pub page_decode: Option<u64>", "pub page_decode: Option<PageDecodeParams>"),
    ("r.page_decode.map_or(\"-\".into(), |x| x.to_string())", "r.page_decode.map_or(\"-\".into(), |x| x.pool_n.to_string())"),
    ("page_decode: r.opt(Read::n), ..Default::default() });", "page_decode: r.opt(|r| PageDecodeParams { pool_n: r.n() as u32, ..Default::default() }), ..Default::default() });"),
    (between(M, "    pub mod video_carousel { use super::*;", "    pub mod post_engagers {"), """    pub mod video_carousel;
    pub mod video_carousel_ctr_model { #[derive(Debug)] pub struct CtrModel; impl CtrModel { pub fn score(&self, _: f64, _: Option<&[f32]>) -> f64 { unreachable!() } } }
"""),
    (between(M, "    pub mod page_decode_rerank_scorer {", "    pub mod value_model {"), "    pub mod page_decode_rerank_scorer; pub mod page_rl_exploration_scorer;\n"),
    ("pub struct Weights { pub multiplicative: bool } pub fn weights_for(_: &super::ScoredPostsQuery) -> Weights { Weights { multiplicative: false } }",
     "use crate::ValueModelWeights as Weights; pub fn weights_for(_: &super::ScoredPostsQuery) -> Weights { Weights::default() }"),
    ("pub has_video: Option<bool>, pub media_count: Option<i32> }", """pub has_video: Option<bool>, pub media_count: Option<i32>, pub page_rl_exploration_prob: Option<f64>, pub carousel_only: bool, pub video_carousel_extra: bool,
            pub retrieval_sources: Vec<RetrievalSource>, pub video_embedding: Option<Vec<f32>>, pub video_media_id: Option<u64>, pub video_md5_hashes: Option<Vec<String>>, pub video_aspect_ratio: Option<f32>, pub quoted_tweet_id: Option<u64> }
        #[derive(Clone, Debug)] pub struct RetrievalSource { pub served_type: crate::ServedType }"""),
    ("pub trait CandidateHelpers { fn get_original_tweet_id(&self) -> u64; } impl CandidateHelpers for PostCandidate {",
     """pub trait CandidateHelpers { fn get_original_tweet_id(&self) -> u64; fn get_original_author_id(&self) -> u64; fn semantic_id_prefix(&self, _: usize) -> Option<&[i32]>; } impl CandidateHelpers for PostCandidate {
            fn get_original_author_id(&self) -> u64 { unreachable!() } fn semantic_id_prefix(&self, _: usize) -> Option<&[i32]> { unreachable!() }"""),
    ("pub video_carousel_hidden: bool, pub video_carousel_eligible: bool }", """pub video_carousel_hidden: bool, pub video_carousel_eligible: bool, pub seen_carousel_video_ids: std::collections::HashSet<u64>,
            pub video_carousel_ctr_model: std::sync::Arc<std::sync::OnceLock<std::sync::Arc<crate::util::video_carousel_ctr_model::CtrModel>>> }
        impl std::fmt::Debug for ScoredPostsQuery { fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { Ok(()) } }"""),
    ("n(c.retweeted_tweet_id)].join(\"=\") }", "n(c.retweeted_tweet_id), o(c.page_rl_exploration_prob, bits), (c.carousel_only as u8).to_string(), (c.video_carousel_extra as u8).to_string()].join(\"=\") }"),
    ("continuous_values: r.list(|r| (r.i() as i32, r.f() as f32)).into_iter().collect(), other: r.opt(Read::f) } }", "continuous_values: r.list(|r| (r.i() as i32, r.f() as f32)).into_iter().collect(), other: r.opt(Read::f), ..Default::default() } }"),
    ("let cs = r.list(post);\n", """let mut cs = r.list(post);
    let pool = q.prediction_id + 1; set(&mut q, PageDecodePoolN, Some(pool.to_string())); set(&mut q, EnablePageRlExploration, r.opt(b)); set(&mut q, PageRlExplorationTemperature, r.opt(fl)); set(&mut q, PageRlExplorationTopK, r.opt(s));
    set(&mut q, EnableVideoCarouselMoeSource, r.opt(b)); set(&mut q, EnablePhoenixMOESource, r.opt(b)); set(&mut q, EnableSidSource, r.opt(b)); set(&mut q, EnableVideoCarouselMoeOnly, r.opt(b)); set(&mut q, EnableVideoCarouselPopularOnly, r.opt(b));
    set(&mut q, VideoCarouselExtraCandidates, r.opt(s)); set(&mut q, VideoCarouselVideoOpenWeight, r.opt(fl)); set(&mut q, VideoCarouselWeightedScoreWeight, r.opt(fl));
    let draws = r.list(Read::f); script::with(|s| { s.tick = 0; s.draws = draws; }); q.seen_carousel_video_ids = r.list(Read::n).into_iter().collect();
    for c in &mut cs { c.carousel_only = r.b(); c.video_carousel_extra = r.b(); c.page_rl_exploration_prob = r.opt(Read::f);
        c.retrieval_sources = r.list(|r| RetrievalSource { served_type: [ServedType::ForYouInNetwork, ServedType::ForYouPhoenixRetrievalPopularVideo, ServedType::ForYouPhoenixRetrievalMoe][r.u()] }); }
    assert!(r.0.next().is_none(), "the request is longer");
"""),
    (between(M, "    let mut all = vec![Any::P(", "    // One poll is enough"), """    assert!(ranking);
    let pipeline = Pipeline(built(Any::P(scorers::phoenix_scorer::PhoenixScorer { dispatch: D }), Any::I(scorers::immersive_video_scorer::ImmersiveVideoScorer { dispatch: D }),
        Any::V(scorers::vm_ranker::VMRanker { client: Arc::new(clients::vm_ranker_client::Client), xds_client: None, phoenix_dispatch: None,
        author_cold_start: scorers::author_cold_start::AuthorColdStart { author_rules: Arc::new(xai_feature_switches::AuthorRulesEvaluator) }, strato_client: Arc::new(Nobody), safety_label_client: Arc::new(Nobody) })));
"""),
    ("    let out = match how { Ok(Some(x)) => format!(\"ok {}\", x.iter().map(show).collect::<Vec<_>>().join(\",\")),", """    let all = |x: &[PostCandidate]| x.iter().map(show).collect::<Vec<_>>().join(",");
    use util::video_carousel as carousel;
    let numbers = |x: &[PostCandidate]| { let scoring = carousel::CarouselScoring::from_query(&q); x.iter().map(|c| scoring.score(c).to_bits().to_string()).collect::<Vec<_>>().join(" ") };
    let out = match how { Ok(Some(x)) => { let memory = all(&x); let numbers = numbers(&x); match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| pipeline.pick(&q, x))) {
            Ok(r) => {
                // Those that `rank` compares, by upstream's own functions: place in `non_selected`, carousel score and `video_open_score`.
                if carousel::is_enabled(&q) { let (allowed, scoring) = (carousel::allowed_source(&q), carousel::CarouselScoring::from_query(&q)); let count: usize = q.params.get(VideoCarouselExtraCandidates);
                    let rivals = r.non_selected.iter().enumerate().filter(|&(_, c)| allowed(c) && carousel::is_carousel_video(c) && !carousel::was_seen(&q.seen_carousel_video_ids, c))
                        .map(|(i, c)| format!("{i}={}={}", scoring.score(c).to_bits(), c.phoenix_scores.video_open_score.unwrap().to_bits())).collect::<Vec<_>>().join(",");
                    now(|n| n.entered.push(format!("carousel>{count}:{rivals}"))); }
                format!("ok {memory} # {} # {} # {numbers}", all(&r.selected), all(&r.non_selected)) } Err(_) => format!("late {memory}") } }"""),
    ("fn main() {", """fn main() { if std::env::args().nth(1).as_deref() == Some("size") { println!("{}", std::mem::size_of::<PostCandidate>()); return; }
    // The order that `total_cmp` has on the bits. Lean and Python have it too.
    let ladder = [@LADDER@].map(f64::from_bits); for (i, a) in ladder.iter().enumerate() { for (j, b) in ladder.iter().enumerate() { assert_eq!(a.total_cmp(b), i.cmp(&j)); } }""".replace("@LADDER@", ", ".join(f"{b}u64" for b in Top.LADDER))),
]
# `rand` with the scripted numbers for `random`. The other file is as in checks/ColdStartSelection.py.
RAND = """
use std::ops::Range;
pub struct Thread; pub fn rng() -> Thread { Thread }
pub trait Draw { fn from(x: f64) -> Self; } impl Draw for f64 { fn from(x: f64) -> f64 { x } }
pub trait Rng { fn random<T: Draw>(&mut self) -> T { let t = script::tick() as usize; T::from(script::with(|s| s.draws[t])) } fn random_range(&mut self, r: Range<usize>) -> usize { unreachable!() } }
impl Rng for Thread {}
"""


def main_rs(files):
    text = M
    for old, new in SWAPS:
        need(text.count(old) == 1, f"checks/PredictionAttach.py has another program: {old[:80]!r} occurs {text.count(old)} times")
        text = text.replace(old, new)
    fields = {}
    for mark, fn, ty, known in (("DECODE_PARAMS", "page_decode_params", "Option<f32>", ("pool_n", "steps", "reward_head", "ranking_score_weights")), ("DECODE_WEIGHTS", "ranking_score_weights", "f32", ())):
        body = files[Page.DECODE].split(f"fn {fn}(")[1].split("\n}\n")[0]
        fields[mark] = ", ".join(f"pub {n}: {'f32' if n == 'temperature' else ty}" for n in re.findall(r"^        (\w+):", body, re.M) if n not in known)
    query = "\n".join(Attach.grab(files[Attach.QUERY], s) for s in ("    pub fn is_topic_request(", "    pub fn reuses_cached_scores("))
    built = BUILT.findall(files[PIPELINE])
    need(len([b for b in built if "PageRlExplorationScorer" in b]) == 1 and files[RUNNER].count("    fn select(&self, query: &Q, candidates: Vec<C>) -> SelectResult<C> {") == 1, "the constructor or the pipeline's `select` has changed")
    for mark, part in {**fields, "PIPELINE": Attach.grab(files[RUNNER], "    async fn score("), "SELECT": Attach.grab(files[RUNNER], "    fn select("), "BUILT": next(b for b in built if "PageRlExplorationScorer" in b),
                       "SID": Attach.grab(files[Top.SID], "pub fn sid_source_enabled("), "ORIGINAL": Attach.grab(files[Attach.CANDIDATE], "    fn get_original_tweet_id(&self) -> u64 {"), "QUERY": query, "READER": READER[:READER.index("fn run<")]}.items():
        need(text.count(f"@{mark}@") == 1, f"no place for {mark}")
        text = text.replace(f"@{mark}@", part)
    return text


def stubs(lib):
    """Those of checks/RankerOutcome.py. The two crates of random numbers are made again, with `random`."""
    RankerOutcome.stubs(lib)
    beta = (lib / "rand_distr.rs").read_text()
    for name, body, deps in (("rand", RAND, ["script"]), ("rand_distr", beta, ["rand", "script"])):
        (lib / f"{name}.rs").write_text(body)
        run([*RUSTC, "--crate-type=rlib", "--crate-name", name, "-L", lib, "--out-dir", lib, f"{name}.rs", *(x for d in deps for x in ("--extern", d))], lib)
    return lib


def build(lib, out, files):
    for name, f in PLACES.items():
        (out / name).parent.mkdir(parents=True, exist_ok=True)
        (out / f"{name}.rs").write_text(files[f])
    (out / "main.rs").write_text(main_rs(files))
    run([*RUSTC, "-L", lib, *(x for d in ("script", "rand", "rand_distr", "xai_feature_switches", "identity") for x in ("--extern", d)), "main.rs", "-o", "run"], out)
    return out / "run"


# --- Lean ---------------------------------------------------------------------------

# The numbers of the driver. Lean's `Float` has one NaN, and `total_cmp` tells NaNs apart by their sign. So here a number is its bits, as in
# checks/TopKSelection.py. The arithmetic is that of `Arithmetic.f64`, whose NaN is the positive one.
NUMBERS = r"""structure Bits64 where
  bits : UInt64
def Bits64.val (x : Bits64) : Float := Float.ofBits x.bits
def asBits (x : Float) : Bits64 := ⟨x.toBits⟩
def Bits64.isNaN (x : Bits64) : Bool := x.val.isNaN
def Bits64.toBits (x : Bits64) : UInt64 := x.bits
def Bits64.toFloat32 (x : Bits64) : Float32 := x.val.toFloat32
def Bits64.toUInt64 (x : Bits64) : UInt64 := x.val.toUInt64
def Bits64.key (x : Bits64) : Int :=
  let b := x.bits.toNat
  if b < 2^63 then (b : Int) else -((b - 2^63 : Nat) : Int) - 1
instance (k : Nat) : OfNat Bits64 k := ⟨asBits (Float.ofNat k)⟩
instance : OfScientific Bits64 := ⟨fun m neg e => asBits (Float.ofScientific m neg e)⟩
instance : Add Bits64 := ⟨fun x y => asBits (x.val + y.val)⟩
instance : Mul Bits64 := ⟨fun x y => asBits (x.val * y.val)⟩
def machine : FloatModel Float := Arithmetic.f64 fun x _ => x
def fm : FloatModel Bits64 where
  lit m e := asBits (machine.lit m e)
  add x y := asBits (machine.add x.val y.val)
  sub x y := asBits (machine.sub x.val y.val)
  mul x y := asBits (machine.mul x.val y.val)
  div x y := asBits (machine.div x.val y.val)
  neg x := asBits (machine.neg x.val)
  lt x y := machine.lt x.val y.val
  le x y := machine.le x.val y.val
  eq x y := machine.eq x.val y.val
  max x y := asBits (machine.max x.val y.val)
  min x y := asBits (machine.min x.val y.val)
  powf x y := asBits (machine.powf x.val y.val)
  finite x := machine.finite x.val
  nan x := machine.nan x.val
  negInf := asBits machine.negInf
  ofInt z := asBits (machine.ofInt z)
  total x y := compare x.key y.key
  sum0 := asBits machine.sum0
def ladder : List UInt64 := [@LADDER@]
#guard ladder.zipIdx.all fun (a, i) => ladder.zipIdx.all fun (b, j) => fm.total ⟨a⟩ ⟨b⟩ == compare i j
""".replace("@LADDER@", ", ".join(map(str, Top.LADDER)))
# In place of the end of the driver of checks/PredictionAttach.py.
TAIL = r"""  let on' := fun k (d : Bool) => do return (k, (Val.bool ((← opt b).getD d) : V))
  let explore ← on' "EnablePageRlExploration" false; let temperature := (← opt f).getD 0.2; let topK := (← opt n).getD 64
  let moe ← on' "EnableVideoCarouselMoeSource" false; let phoenixMoe ← on' "EnablePhoenixMOESource" false; let sid ← on' "EnableSidSource" false
  let moeOnly ← on' "EnableVideoCarouselMoeOnly" false; let popularOnly ← on' "EnableVideoCarouselPopularOnly" false
  let extra := (← opt n).getD 30; let openWeight := (← opt f).getD 1; let weightedWeight := (← opt f).getD 0; let draws := (← list f).toArray; let ids' ← list n
  let ws : List (FiveProof.Whole Float) ← ps.zipIdx.mapM fun (p, k) => do
    let only ← b; let more ← b; let prob ← opt f
    let sources ← list do return ({ served := ["ServedType::ForYouInNetwork", TopKProof.popular, TopKProof.moe].getD (← n) "?" } : Bridge.Source Float)
    let value := match assoc "value" p.post.rest with | some (.flt x) => x | _ => 0
    return { post := { p with post := { p.post with rest := [("value", .flt value), ("carousel_nan", optV .flt (nans.getD k none))] } }, more := { prob, only, extra := more, sources } }
  let table := [explore, ("PageRlExplorationTemperature", .flt temperature), ("PageRlExplorationTopK", Bridge.usz topK), moe, phoenixMoe, sid, moeOnly, popularOnly, ("VideoCarouselExtraCandidates", Bridge.usz extra)] ++ table
"""
END = r"""  let q := { q with req := { q.req with base := { q.req.base with rest := [("seen_carousel_video_ids", .set (ids'.map Bridge.u64))] } } }
  let order := fun (c : V → V → Option Ordering) (l : List V) => l.mergeSort fun a b => c a b != some .gt
  let weight := fun k => match assoc k table with | some (.some (.flt x)) => x | _ => 0
  -- `CarouselScoring::score`. If it is a NaN, the request says which one. It must say nothing about a number.
  let carousel : V → Option Float := fun c =>
    let open_ := get "video_open_score" (field "phoenix_scores" c)
    let x : Float := openWeight * open_ + weight "VideoCarouselImmersiveVqvWeight" * 0 + weight "VideoCarouselOpenTimesImmersiveDwellWeight" * open_ * 0 + weightedWeight * get "weighted_score" c
      + 0 * open_ * get "home_video_continuation_secs" (field "phoenix_scores" c) + 0 * 0 + 0
    match x.isNaN, fieldOf "carousel_nan" c with
    | false, some .none => some x
    | true, some (.some (.flt y)) => if y.isNaN then some y else none
    | _, _ => none
  let numbers := fun (cs : List V) => " ".intercalate (cs.map fun c => (carousel c).elim "?" fun x => toString x.toBits.toNat)
  let X : FiveProof.Outer Float := {
    A, exp := fun x => asBits x.val.exp, draw := fun i => draws.getD i 0, stable := fun c l => if Bridge.totalOn c l then some (order c l) else none
    -- Sorts that keep their contracts and nothing more.
    unstable := fun c l => if Bridge.totalOn c l then some (order c l.reverse) else none
    nth := fun c k l => if Bridge.totalOn c l then some (((order c l).take k).reverse ++ ((order c l).drop k).reverse) else none
    fuel := ws.length + 1, size, receiver := some (some []), incr := fun _ _ _ => some (), scoring := fun _ => .unit
    carouselScore := fun | [.val _, .val c], s => (match carousel c with | some x => .ok (.flt x) s | none => .stuck "sign of a NaN")
                         | _, _ => .stuck "carousel score"
    probes := ⟨fun _ => some "TopKScoreSelector", fun _ => some "TopKScoreSelector", fun _ => some [], fun _ => some (), fun _ => some [], fun _ => some (), fun _ => some none, fun _ => some [], fun _ => some (), fun _ => some ()⟩ }
  let calls := fun (h : Past Float) => s!" | {"; ".intercalate (h.calls.filterMap called)}"
  -- If a sort of the page scorers stopped, which one, and the posts that went into it. The list of scorers is cut before each of the two.
  let upto := fun (names : List String) => AttachProof.stagedFn X.A AttachProof.published X.lastThree
    [AttachProof.pipelineV (names.filterMap (built.lookup ·)), q.enc, .list (ws.map Whole.enc)] {}
  let stop := fun (_ : Unit) => if e.first.isSome || !e.page.isEmpty || e.order.isSome then "" else match upto ["VMRanker"], upto ["VMRanker", "PageDecodeRerankScorer"] with
    | .ok (.list vs) _, .panic _ => s!"decode>{all vs}" | .ok _ _, .ok (.list vs) _ => s!"explore>{all vs}" | _, _ => ""
  return match e.scored X q ws {} with
    | .ok (.list vs) h => match e.picked X q (.list vs) h with
      | .ok r h => match fieldOf "selected" r, fieldOf "non_selected" r with
        | some (.list a), some (.list b) => s!"ok {all vs} # {all a} # {all b} # {numbers vs}" ++ calls h ++ " | "
        | _, _ => "?"
      | .panic h => s!"late {all vs}" ++ calls h ++ " | select" | .never _ => "?" | .stuck w => "stuck in select: " ++ w
    | .ok _ _ => "?" | .panic h => "panic " ++ calls h ++ " | " ++ stop () | .never h => "never " ++ calls h ++ " | " | .stuck w => "stuck " ++ w
end Attach

def main (args : List String) : IO Unit := do
  let file :: size :: names := args | throw (.userError "arguments")
  let mut e : Attach.Edits := {}
  for a in names do
    let [name, path] := a.splitOn "=" | throw (.userError a)
    if name == "order" then e := { e with order := some (path.splitOn ",") } else
    let text ← IO.FS.readFile path
    if name ∈ Attach.pageTexts then
      let some tree := (if name == "select" then TopKProof.parseItem else PageProof.parseItem) text | throw (.userError s!"{path} does not parse")
      e := { e with page := (name, tree) :: e.page }
    else
      let some tree := OutcomeProof.parseItem text | throw (.userError s!"{path} does not parse")
      e := { e with first := some ((e.first.getD AttachProof.published).swap name tree) }
  for l in ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "") do IO.println ((Attach.case e size.toNat!).run (l.splitOn " ")).1
"""
BEFORE = r"""def all (vs : List V) : String := commas (vs.map shown)
def get (f : String) (v : V) : Float := match fieldOf f v with | some (.some (.flt x)) => x | _ => 0

/-- What is not as published: the texts of the first two scorers and the loop, the texts below, and the scorers after the first two by name. -/
structure Edits where
  first : Option Texts := none
  page : List (String × Bridge.Rs) := []
  order : Option (List String) := none
def pageTexts := ["decodeScore", "decodedOnTop", "exploreTopK", "exploreScore", "decodeUpdate", "exploreUpdate", "select"]
open FiveProof (Outer Whole)
open PageProof (asScore)
def built : List (String × V) := [("VMRanker", Built.enc ⟨false, false⟩), ("PageDecodeRerankScorer", PageProof.decoder), ("PageRlExplorationScorer", PageProof.explorer)]
/-- `Outer.lastThree` with other texts. The functions are linked as in PageProof/Context.lean. -/
def Edits.lastThree (e : Edits) (X : Outer Float) : List (String × AttachProof.Scorer Float) :=
  let t := fun n (d : Bridge.Rs) => (e.page.lookup n).getD d
  let W := X.page
  let explore := Bridge.callFn { fm := W.fm, consts := PageProof.const W.fm "MIN_TEMPERATURE" PageProof.Src.minTemperature, fns := [("top_k_by_score", W.topK), ("sample_plackett_luce", W.sample)] }
    "Self" (PageProof.norm (t "exploreTopK" PageProof.Src.exploreTopK))
  let score := Bridge.callFn { fm := W.fm, fns := [("explore_top_k", PageProof.lending explore), ("rand::rng", PageProof.rngFn), ("record_request", W.recordRequest), ("Ok", PageProof.okFn), ("Default::default", W.defaults)] }
    "Self" (PageProof.norm (t "exploreScore" PageProof.Src.exploreScore))
  let on := fun text => asScore (Bridge.callFn { fm := X.fm } "Self" text)
  [("VMRanker", AttachProof.ranker X.A),
   ("PageDecodeRerankScorer", AttachProof.scorer X.A (on PageProof.Src.decodeEnable) (asScore (W.decodeScoreWith (t "decodeScore" PageProof.Src.decodeScore) (t "decodedOnTop" PageProof.Src.decodedOnTop)))
      (updateFn X.A.out (t "decodeUpdate" Src.decodeUpdate))),
   ("PageRlExplorationScorer", AttachProof.scorer X.A (on PageProof.Src.exploreEnable) (asScore score) (updateFn X.A.out (t "exploreUpdate" Src.exploreUpdate)))]
/-- Without an edit this is `Outer.stage5`, the one of the theorems. -/
def Edits.scored (e : Edits) (X : Outer Float) (q : AttachProof.Query Float) (ws : List (Whole Float)) : M Float V :=
  if e.first.isNone && e.page.isEmpty && e.order.isNone then X.stage5 ⟨false, false⟩ q ws else
    AttachProof.stagedFn X.A (e.first.getD AttachProof.published) (e.lastThree X) [AttachProof.pipelineV ((e.order.getD (built.map (·.1))).filterMap (built.lookup ·)), q.enc, .list (ws.map Whole.enc)]
/-- `Outer.selectorRun` on what the scorers gave. An edited `select` is linked as in TopKProof/Context.lean. -/
def Edits.picked (e : Edits) (X : Outer Float) (q : AttachProof.Query Float) (scored : V) : M Float V :=
  let W := X.top
  let args : List V := [SelectorProof.me, q.enc, scored, Bridge.ctorV FiveProof.selectorStage]
  match e.page.lookup "select" with
  | none => X.selectorRun args
  | some text => asScore (X.probes.run X.fm (Bridge.callFn
      { fm := W.sel.fm, consts := TopKProof.limitConst W.sel.fm
        fns := [("video_carousel::moe_source_is_carousel_only", TopKProof.moeFn W.sel.fm), ("video_carousel::is_carousel_only", TopKProof.isCarouselOnlyFn W.sel.fm), ("video_carousel::is_enabled", TopKProof.isEnabledFn W.sel.fm),
                (TopKProof.allowedName, TopKProof.allowedFn W.sel.fm), ("allowed_source", TopKProof.allowedCall W.sel.fm), ("video_carousel::top_videos_by_carousel_score", W.top), ("CarouselScoring::from_query", TopKProof.fromQueryFn W)]
        meths := [("sort", false, W.sel.sort)] } "Self" text)) args

"""


def driver():
    text = Attach.driver()
    swap = lambda text, old, new: text.replace(old, new) if text.count(old) == 1 else fail(f"checks/PredictionAttach.py has another driver: {old[:80]!r} occurs {text.count(old)} times")
    text = text[:text.index("  let posts : V := .list (ps.map AttachProof.Post.enc)\n")] + END
    for old, new in (("import AttachProof.Texts\nimport AttachProof.Ids", "import AttachProof.Texts\nimport FiveProof.World"),
                     ("def case (t : Texts) (edited : Option Bridge.Rs) : R String := do\n", BEFORE + "def case (e : Edits) (size : Nat) : R String := do\n"),
                     ('let ranking ← b; let hasCached', 'let nans ← list (opt f); let _ ← b; let hasCached'),
                     ("let ps ← list post\n", "let ps ← list post\n" + TAIL),
                     ("empty := { tweet_id := 0, author_id := 0, rest := [", 'empty := { tweet_id := 0, author_id := 0, rest := [("page_rl_exploration_prob", .none), '),
                     ('o (g "retweeted_tweet_id")]', 'o (g "retweeted_tweet_id"), o (g "page_rl_exploration_prob"), flag (g "carousel_only"), flag (g "video_carousel_extra")]'),
                     ("def shown (v : V) : String :=\n", 'def flag : Option V → String | some (.bool x) => bit x | _ => "?"\ndef shown (v : V) : String :=\n')):
        text = swap(text, old, new)
    # What comes after the arithmetic has numbers of the type `Bits64`.
    start = "def fm : FloatModel Float := Arithmetic.f64 fun x _ => x\n"
    swap(text, start, "")
    arithmetic, text = text.split(start)
    for old, new in (("return Float.ofBits (← n).toUInt64", "return Bits64.mk (← n).toUInt64"), ("=> l.length.toFloat |", "=> asBits l.length.toFloat |")):
        text = swap(text, old, new)
    text = re.sub(r"\bFloat\b", "Bits64", text)
    need(not (left := re.findall(r"\bBits64\.(?!mk\b)\w+", text)), f"the driver has functions of Float that `NUMBERS` does not replace: {left}")
    return arithmetic + NUMBERS + text


# --- Edits --------------------------------------------------------------------------

BUILT_ORDER = ["VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"]
LINES = {"VMRanker": "            vm_ranker,\n", "PageDecodeRerankScorer": "            Box::new(PageDecodeRerankScorer),\n", "PageRlExplorationScorer": "            Box::new(PageRlExplorationScorer),\n"}
# Name: the order of the scorers after the first two. To swap the last two changes nothing: the exploration does nothing if there is a slot, and the page
# decode does nothing if there is none.
ORDERS = {"rankerAfterDecode": ["PageDecodeRerankScorer", "VMRanker", "PageRlExplorationScorer"], "rankerLast": ["PageDecodeRerankScorer", "PageRlExplorationScorer", "VMRanker"],
          "noDecode": ["VMRanker", "PageRlExplorationScorer"]}
# Name: item, file, old, new. `ownId` is the edit of `Examples.journey_changed`.
EDITS = {
    "ownId": ("phoenixScore", Attach.PHOENIX, None, None),
    "allScorers": ("pipelineScore", RUNNER, ".filter(|s| s.enable(query))", ""),
    "ignoreSlots": ("decodedOnTop", Page.DECODE, *Page.EDITS["ignoreSlots"][1:]),
    "keepScores": ("decodedOnTop", Page.DECODE, *Page.EDITS["keepScores"][1:]),
    "noGuard": ("exploreScore", Page.EXPLORE, *Page.EDITS["noGuard"][1:]),
    "wrongPlace": ("exploreTopK", Page.EXPLORE, *Page.EDITS["wrongPlace"][1:]),
    "loseDecode": ("decodeUpdate", Page.DECODE, "        candidate.score = scored.score;\n", ""),
    "loseProb": ("exploreUpdate", Page.EXPLORE, "        candidate.page_rl_exploration_prob = scored.page_rl_exploration_prob;\n", ""),
    "keepCarouselScore": ("select", Top.TOP_K, "            score: None,\n", ""),
    "turned": ("select", Top.TOP_K, "            selected,\n            non_selected,\n", "            selected: non_selected,\n            non_selected: selected,\n"),
}


def edits_of(files):
    """name: (files of the edited crate, arguments for the Lean driver, text or None)."""
    page, top = dict(Page.ENTRY.findall((ROOT / Page.MINE).read_text())), {**dict(Page.ENTRY.findall((ROOT / Page.UPDATES).read_text()))}
    first, out = Attach.texts_of(), {}
    for name, (item, file, old, new) in EDITS.items():
        if name == "ownId":
            text, edited = first[item], Attach.edits_of(first)[name][1]
        else:
            text = {**top, **page, **first}[item] if item != "select" else Top.cut(files[file], "    fn select(", file)
            need(text.count(old) == 1, f"{name}: {old!r} occurs {text.count(old)} times")
            edited = text.replace(old, new)
        need(files[file].count(text) == 1, f"{name}: the text of {item} is not in {file} once")
        out[name] = ({**files, file: files[file].replace(text, edited)}, item, edited)
    whole = "".join(LINES[n] for n in BUILT_ORDER)
    need(files[PIPELINE].count(whole) == 1, "the constructor has another order")
    for name, order in ORDERS.items():
        out[name] = ({**files, PIPELINE: files[PIPELINE].replace(whole, "".join(LINES[n] for n in order))}, "order", ",".join(order))
    return out


# --- Requests -----------------------------------------------------------------------

def tail(posts=(), explore=None, temperature=None, top_k=None, moe=None, phoenix_moe=None, sid=None, moe_only=None, popular_only=None, extra=None, open_weight=None, weighted_weight=None, draws=None, seen=()):
    """What the last two scorers and the selector read. posts: carousel_only, video_carousel_extra, probability and sources of each."""
    f = lambda x: opt(None if x is None else fl(x))
    draws = [.5] * len(posts) if draws is None else draws
    row = [*opt(explore), *f(temperature), *opt(top_k), *opt(moe), *opt(phoenix_moe), *opt(sid), *opt(moe_only), *opt(popular_only), *opt(extra), *f(open_weight), *f(weighted_weight), *seq([[fl(x)] for x in draws]), *seq(list(seen))]
    for only, more, prob, sources in posts:
        row += [only, more, *f(prob), *seq(list(sources))]
    return " " + " ".join(str(int(x) if isinstance(x, bool) else x) for x in row)


def request(posts, more=None, last=None, **first):
    return Attach.request(posts, ranking=1, **first) + tail(more or [(0, 0, None, [])] * len(posts), **(last or {}))


def requests(r, count, sizes, nans=False, odd=False):
    """nans: a NaN for one or two posts in the rankings. odd: a NaN in many of the other numbers. Most of those never get to a sort."""
    p = lambda x: int(r.random() < x)
    maybe = lambda x, f: f() if r.random() < x else None
    number = lambda: r.choice([0.0, -0.0, -1.5, INF, -INF, 5e-324, 1e300]) if r.random() < .08 else r.randrange(1, 40) / 8
    small = lambda: r.randrange(9)
    other = lambda: NAN if odd and p(.3) else number()
    some = lambda: scores(maybe(.7, other), maybe(.3, other), maybe(.3, other), None, None, [], maybe(.5, other))
    waits = lambda good: [0] if (x := r.random()) < good else [1] if x < good + (1 - good) * .8 else [2] if x < good + (1 - good) * .93 else [3]
    out = []
    for _ in range(count):
        size = r.choice(sizes)
        pool = [r.randrange(1, 14) for _ in range(size)] if size < 12 and p(.1) else r.sample(range(1, max(20, size + 5)), size)
        of = [maybe(.3, lambda: r.choice(pool + [500, 501])) for _ in pool]
        ids = sorted({*pool, *(x for x in of if x)}) or [1]
        video = lambda: maybe(.8, lambda: p(.75))
        flat = p(.12)  # one score for all
        score = lambda: 2.0 if flat else number()
        bad = set(r.sample(ids, min(len(ids), r.randint(1, 2)))) if nans else set()
        posts = [post(i, small(), o, maybe(.08, small), video(), maybe(.5, lambda: r.choice([0, 1, 1, 1, 2])), maybe(.4, other), maybe(.3, number), score(), maybe(.3, small),
                      *((some(), None, None, maybe(.7, small), maybe(.7, small), None, maybe(.4, small), maybe(.4, other)) if p(.4) else ((),)), immersive=maybe(.15, some)) for i, o in zip(pool, of)]
        them = [i for i in ids if p(.85)]
        r.shuffle(them)
        picks = [(r.choice(ids + [600]), other()) for _ in range(r.choice([0, 1, 2, 3, 6]))]
        says = lambda: answer([(i, some(), None, maybe(.3, small)) for i in them], picks, maybe(.75, lambda: (p(.08), [1] * p(.93), [r.randrange(256) for _ in range(r.randrange(3))])), [], [])
        # Rows by the id of the post, and some by the id of the original.
        rows = lambda: [row(i, NAN if i in bad else score(), maybe(.5, other)) for i in ids if p(.85)]
        carousel = p(.5)
        out.append(request(
            posts, more=[(p(.12), p(.05), maybe(.2, other), r.choice([[], [], [0], [1], [2], [1, 2], [0, 2]])) for _ in pool],
            last=dict(explore=maybe(.85, lambda: p(.6)), temperature=maybe(.6, lambda: r.choice([1.0, 2.5, 0.0, -1.0, 40.0])), top_k=maybe(.6, lambda: r.choice([0, 1, 2, 3, 5, 100])), moe=maybe(.5, lambda: p(.5)), phoenix_moe=maybe(.3, lambda: p(.4)),
                      sid=maybe(.3, lambda: p(.4)), moe_only=maybe(.4, lambda: p(.5)), popular_only=maybe(.4, lambda: p(.5)), extra=maybe(.5, lambda: r.choice([0, 1, 2, 4])), open_weight=maybe(.3, lambda: r.choice([0.0, -1.0, 2.0])),
                      weighted_weight=maybe(.3, lambda: r.choice([1.0, -0.5])), draws=[r.random() for _ in pool], seen=[i for i in ids if p(.1)]),
            has=p(.12), rescore=p(.5), decider=[Attach.KILL] if p(.05) else [], sequence=p(.95), network=p(.3), kind=0 if p(.92) else r.randrange(5), hidden=p(.05), bottom=p(.05), eligible=p(.92), columns=p(.9), prediction=r.randrange(1000),
            decode=maybe(.9, lambda: p(.65)), vm=maybe(.9, lambda: p(.8)), carousel=1 if carousel else maybe(.4, lambda: 0), vqv=maybe(.4, lambda: 1.5), dwell=maybe(.2, lambda: 0.5), on=maybe(.4, lambda: p(.85)), phoenix=waits(.9), immersive=waits(.85),
            home=says(), video=says(), decoded=maybe(.93, rows), dns=gave(rows()) if (d := waits(.85)) == [0] else d))
    return out


# The requests of FiveProof/Examples.lean. After the five scorers: id, `video_open_score`, slot, `score`, whether there is a probability. Then the ids of both lists.
S = scores
THREE = [post(2), post(9, of=1), post(3)]
HOME = lambda vm=True: answer([(1, S(.5), None, None), (2, S(.25), None, None), (3, S(.125), None, None), (9, S(.75), None, None)], [(1, .5), (3, .4)], (0, [1], []) if vm else None)
JOURNEY = dict(posts=THREE, vm=1, decode=1, home=HOME(), decoded=[row(2, 4), row(9, 1), row(3, 2)])
TIED = {**JOURNEY, "posts": [post(9, of=1), post(2), post(3)], "home": answer([(1, S(.5), None, None), (2, S(.25), None, None), (3, S(.125), None, None)], [(2, .5), (1, .4)], (0, [1], [])), "decoded": [row(2, 3), row(9, 3), row(3, 1)]}
UNDECODED = [(2, .25, None, 4, 0), (9, .5, 0, 1, 0), (3, .125, 1, 2, 0)]
JOURNEYED = [(2, .25, None, 1, 0), (9, .5, 0, 4, 0), (3, .125, 1, 2, 0)]
# With the real `exp`, the first draw takes 3 only near its end. 2 and 3 have the logits 20 and 10.
DRAWN = {**JOURNEY, "decode": 0, "last": dict(explore=1, top_k=2, draws=[.99999, .5, .5])}
LEVEL = dict(posts=[post(i) for i in range(1, 52)], vm=1, decode=1, home=answer([], [(51, .9)], (0, [1], [])), decoded=[row(i, 1) for i in range(1, 52)])
# All five are on. 3 is a video and gets an immersive score, the ranker gives the scores, and each post comes with an old probability. `Examples.everyone`.
EVERYONE = dict(posts=[post(2), post(9, of=1), post(3, video=1, media=1)], decode=1, carousel=1, vqv=1.0, video=answer([(3, S(.875), None, None)]), dns=gave([row(2, 4), row(9, 1), row(3, 2)]),
                home=answer([(1, S(.5), None, None), (2, S(.25), None, None), (3, S(.125), None, None)], [(1, .5), (3, .4)]), more=[(0, 0, .5, [])] * 3, last=dict(explore=1, top_k=2, extra=0, draws=[.99999, .5, .5]))
UNPICKED = {**EVERYONE, "home": answer([(1, S(.5), None, None), (2, S(.25), None, None), (3, S(.125), None, None)])}
ALL_FIVE = ["phoenix", "immersive", "ranker", "decode", "explore"]
EXAMPLES = {
    "journey": (request(**JOURNEY), JOURNEYED, [9, 3, 2], []),
    "journey, no page decode": (request(**{**JOURNEY, "decode": 0}), UNDECODED, [2, 3, 9], []),
    "tie": (request(**TIED), [(9, .5, 1, 3, 0), (2, .25, 0, 3, 0), (3, .125, None, 1, 0)], [9, 2, 3], []),
    "exploration": (request(**DRAWN), [(2, .25, None, 2, 1), (9, .5, 0, 1, 0), (3, .125, 1, 4, 1)], [3, 2, 9], []),
    "exploration after a page decode": (request(**{**DRAWN, "decode": 1}), JOURNEYED, [9, 3, 2], []),
    "carousel only": (request(**JOURNEY, more=[(0, 0, None, []), (1, 0, None, []), (0, 0, None, [])]), JOURNEYED, [3, 2], [9]),
    # The only source of 9 is the popular videos. The carousel is off, and 9 still gets no place.
    "carousel only by its source": (request(**JOURNEY, more=[(0, 0, None, []), (0, 0, None, [1]), (0, 0, None, [])]), JOURNEYED, [3, 2], [9]),
    "all five run, with a slot": (request(**EVERYONE), JOURNEYED, [9, 3, 2], []),
    "all five run, without a slot": (request(**UNPICKED), [(2, .25, None, 2, 1), (9, .5, None, 1, 0), (3, .125, None, 4, 1)], [3, 2, 9], []),
    "all five, Phoenix off": (request(**EVERYONE, decider=[Attach.KILL]), [(2, None, None, 2, 1), (9, None, None, 1, 0), (3, None, None, 4, 1)], [3, 2, 9], []),
    "all five, carousel off": (request(**{**EVERYONE, "carousel": 0}), JOURNEYED, [9, 3, 2], []),
    "all five, ranking off": (request(**EVERYONE, on=0), [(2, .25, None, None, 0), (9, .5, 0, None, 0), (3, .125, 1, None, 0)], [2, 9, 3], []),
    "all five, page decode off": (request(**{**EVERYONE, "decode": 0}), [(2, .25, None, 2, 1), (9, .5, 0, 1, 0), (3, .125, 1, 4, 1)], [3, 2, 9], []),
    "all five, exploration off": (request(**{**EVERYONE, "last": {**EVERYONE["last"], "explore": 0}}), [(i, x, k, y, 1) for i, x, k, y, _ in JOURNEYED], [9, 3, 2], []),
    "Phoenix fails": (request(**{**JOURNEY, "phoenix": [1], "dns": gave([row(9, 9)])}), [(2, None, None, 7, 0), (9, None, None, 9, 0), (3, None, None, 7, 0)], [9, 2, 3], []),
    # `first_pick_left_out`: the first pick of the page gets no place.
    "51 posts with one score": (request(**LEVEL), [(i, None, 0 if i == 51 else None, 1, 0) for i in range(1, 52)], list(range(1, 51)), [51]),
}
SILENT = request(**{**JOURNEY, "phoenix": [2]})
NAN_RUN = request(**{**JOURNEY, "decoded": [row(2, 4), row(9, NAN), row(3, 2)]})


# --- Comparing ----------------------------------------------------------------------

SCORE, PROB, SLOT, PLACES_50 = 11, 16, 7, 50


# How many requests below have such a sort. It follows from the seed and not from what either program does at it.
OPEN = 69


def is_nan(b):
    return b & 2 ** 63 - 1 > fl(INF)


def numbers(line):
    """The bits of the carousel scores of all posts, in the order of memory. Only a request that returned has them."""
    return [int(x) for x in line.split(" | ")[0].split(" # ")[3].split()] if line.startswith("ok ") else []


def rivals(line):
    """`VideoCarouselExtraCandidates`, and (place in `non_selected`, carousel score, `video_open_score`) of each post that `rank` compares, from a line of
    the Rust program. None if the carousel is off."""
    for x in line.rpartition(" | ")[2].split(";"):
        if x.startswith("carousel>"):
            count, _, posts = x.removeprefix("carousel>").partition(":")
            return int(count), [tuple(map(int, p.split("="))) for p in posts.split(",") if p]
    return None


def ruled(line, nan=None):
    """A line of the Rust program without its last part. The extras are chosen again: highest carousel score first, then highest `video_open_score`, both by
    `total_cmp`, then by place. With `nan` every NaN among the carousel scores has these bits instead of its own."""
    head, calls, _ = line.split(" | ")
    memory, chosen, others, _ = head.split(" # ")
    count, them = rivals(line) or (0, [])
    new = lambda b: nan if nan is not None and is_nan(b) else b
    best = sorted(them, key=lambda x: (-Top.total(new(x[1])), -Top.total(x[2]), x[0]))[:count]
    chosen, posts = [c for c in chosen.split(",") if c], others.split(",")
    # `video_carousel_extra` is the last field of a post.
    extras = [posts[i].rpartition("=")[0] + "=1" for i, _, _ in best]
    return " # ".join([memory, ",".join(chosen[:len(chosen) - len(best)] + extras), others, " ".join(str(new(b)) for b in numbers(line))]) + " | " + calls


def by_rule(what, cases, rust):
    """Compiled Rust must have chosen the extras by the carousel scores that it printed. This does not ask Lean, so it also covers requests with an open sort."""
    for case, line in zip(cases, rust):
        need(not line.startswith("ok ") or ruled(line) == core(line), f"{what}: the extras are not those of Rust's own carousel scores\n  request {case}\n  rust {line}")


def for_lean(case, nans):
    """A request for the Lean program. nans: for each post the bits of its carousel score if that is a NaN, or None."""
    return " ".join(map(str, seq([opt(x) for x in nans]))) + " " + case


def signs(line, nan=None):
    """What `for_lean` needs from a line of the Rust program: which NaN. Nothing else of what Rust did gets to Lean. With `nan` it is this one each time."""
    return [(b if nan is None else nan) if is_nan(b) else None for b in numbers(line)]


def split(line):
    """How it ended, the three lists of posts, and the calls. A post is a list of fields."""
    left, calls, _ = line.split(" | ")
    how, _, rest = left.partition(" ")
    lists = [[c.split("=") for c in part.split(",") if c] for part in rest.split(" # ")] + [[], []]
    return how, *lists[:3], [c for c in calls.split("; ") if c]


def core(line):
    """Without the last part, which only one of the two programs has in full."""
    return line.rpartition(" | ")[0]


def entered(line):
    """[(scorer or `select`, the posts that it got)] of a line of the Rust program. Only what sorts has posts. For the carousel see `rivals`."""
    return [(name, [c.split("=") for c in posts.split(",") if c]) for name, _, posts in (x.partition(">") for x in line.rpartition(" | ")[2].split(";") if x) if name != "carousel"]


def consistent(posts, by_place):
    """Whether upstream's comparison is a total order on these posts, so that the library promises a result. A missing score is -inf, and what
    `partial_cmp` cannot compare counts as equal. The page scorers then compare the places and the selector does not."""
    xs = [-INF if (t := p[SCORE]) == "-" else NAN if t == "nan" else unpack("<d", pack("<Q", int(t)))[0] for p in posts]
    if not any(x != x for x in xs):
        return True
    le = [[x > y or not x < y and (not by_place or i <= j) for j, y in enumerate(xs)] for i, x in enumerate(xs)]
    n = range(len(xs))
    return all(le[i][k] or not (le[i][j] and le[j][k]) for i in n for j in n for k in n)


def open_sort(steps):
    """The first sort of this run for which the library promises nothing, as an index in steps, or None. This looks at what Rust sorted and not at how
    the two programs ended."""
    decode = any(name == "decode" for name, _ in steps)
    for i, (name, posts) in enumerate(steps):
        slots = any(p[SLOT] != "-" for p in posts)
        sorts = name == "decode" and slots or name == "explore" and not (decode and slots) or name == "select"
        if sorts and not consistent(posts, name != "select"):
            return i
    return None


def unspecified(rust, lean, steps, at):
    """What is wrong with a pair of answers after such a sort, or None. Rust may have panicked there, or have gone on with the same posts in any order."""
    name, posts = steps[at]
    (how, memory, a, b, calls), (how2, memory2, _, _, calls2), stop = split(rust), split(lean), lean.rpartition(" | ")[2]
    show = lambda ps: ["=".join(p) for p in ps]
    fixed = lambda ps: ["=".join(x for i, x in enumerate(p) if i not in (SCORE, PROB)) for p in ps]
    dealt = lambda ps: fixed(ps) == fixed(posts) and sorted(p[SCORE] for p in ps) == sorted(p[SCORE] for p in posts)
    if calls != calls2:
        return "other calls"
    if name == "select":
        if how2 != "late" or stop != "select" or memory2 != memory:
            return "Lean did not stop at the selector with these posts"
    elif how2 != "panic" or stop != f"{name}>{','.join(show(posts))}":
        return f"Lean did not stop at {name} with these posts"
    elif not all(dealt(ps) for n, ps in steps[at + 1:] if n == "explore") or how != "panic" and not dealt(memory):
        return "Rust changed more than the places of the scores"
    if how == "panic":
        return None if name != "select" and steps[-1][0] != "select" else "a panic at another place"
    if how == "late":
        return None if steps[-1][0] == "select" else "a panic at another place"
    if how != "ok" or steps[-1][0] != "select":
        return "another end"
    rivals = show(steps[-1][1])
    top = min(PLACES_50, len(rivals))
    lost = sorted(show(a[:top] + b[:len(rivals) - top])) != sorted(rivals) or [p[0] for p in b[len(rivals) - top:]] != [p[0] for p in memory if "=".join(p) not in rivals]
    return "the selection lost or changed a post" if lost else None


def agree(what, cases, rust, lean):
    """Compare two lists of answers. Lean must have had the signs of Rust's NaN carousel scores. If every sort of a request had a consistent comparison, the answers must be equal. A NaN somewhere in the request is no
    excuse. Returns the others as {place in cases: whether Rust returned}. In those both must have come to the same sort with the same posts."""
    need(len(cases) == len(rust) == len(lean), f"{what}: {len(cases)} requests, {len(rust)} from Rust, {len(lean)} from Lean {lean[-1:]}")
    out = {}
    for i, (case, a, b) in enumerate(zip(cases, rust, lean)):
        steps = entered(a)
        if (at := open_sort(steps)) is None:
            bad = None if core(a) == core(b) else "Rust and Lean differ"
        else:
            bad, out[i] = unspecified(a, b, steps, at), a.startswith("ok ")
        # No NaN of a request has a payload, so the sign is all that Rust leaves open.
        if not bad and (any(is_nan(x) and x not in Top.NANS for x in numbers(a)) or a.startswith("ok ") and len(numbers(a)) != len(split(a)[1])):
            bad = "a NaN carousel score with a payload, or not one score for each post"
        need(not bad, f"{what}: {bad}\n  request {case}\n  rust {a}\n  lean {b}")
    return out


def both_signs(cases, rust, free):
    """The requests that agree and rank a NaN carousel score, those of them whose extras depend on its sign, and what to ask Lean about them: request, sign
    for each NaN, and what Lean must say. None is that it must stop, because a sign is missing or is given for a number."""
    ranks = [i for i, x in enumerate(rust) if x.startswith("ok ") and i not in free and any(is_nan(b) for _, b, _ in (rivals(x) or (0, []))[1])]
    swing = {i for i in ranks if len({ruled(rust[i], nan).split(" # ")[1] for nan in Top.NANS}) > 1}
    mixed = next((i for i in ranks if any(not is_nan(b) for _, b, _ in rivals(rust[i])[1])), None)
    need(swing and mixed is not None, "no request whose extras depend on the sign of a NaN")
    rows = [(cases[i], signs(rust[i], nan), ruled(rust[i], nan)) for i in ranks for nan in Top.NANS]
    missing, more = [None for _ in numbers(rust[mixed])], [x or Top.NANS[0] for x in signs(rust[mixed])]
    return ranks, swing, [*rows, (cases[mixed], missing, None), (cases[mixed], more, None)]


def follows_signs(rows, lean):
    """Compare Lean with the last part of each row of `both_signs`."""
    need(len(lean) == len(rows), f"{len(rows)} requests about signs, {len(lean)} answers of Lean {lean[-1:]}")
    for (case, nans, want), got in zip(rows, lean):
        need(core(got) == want if want else got.startswith("stuck in select"), f"Lean has another answer for these signs of NaN carousel scores: {nans}\n  request {case}\n  want {want or 'a stop in select'}\n  lean {got}")


def test_agree(cases, rust, lean, free, swing):
    """`agree` must refuse each of these pairs, which are made from answers of this run, and `by_rule` the last line. Returns their names. swing: requests
    whose extras depend on the sign of a NaN."""
    def refused(name, i, a, b):
        try:
            by_rule(name, [cases[i]], [a]) if b is None else agree(name, [cases[i]], [a], [b])
        except SystemExit:
            return name
        raise SystemExit(f"FAIL  the comparison accepts {name}")
    first = lambda ok, why: next((i for i in range(len(cases)) if ok(i)), None) if any(ok(i) for i in range(len(cases))) else fail(f"no request for the control: {why}")
    nan = str(fl(NAN))
    has = lambda i: nan in cases[i].split(" ")
    ok = lambda i: rust[i].startswith("ok ")
    halt = lambda i, stop: "late " + rust[i].split(" # ")[0][3:] + " | " + rust[i].split(" | ")[1] + " | " + stop
    other = lambda line, k, f: (lambda parts: " | ".join(parts[:k] + [f(parts[k])] + parts[k + 1:]))(line.split(" | "))
    plain = first(lambda i: ok(i) and not has(i) and len(split(rust[i])[1]) > 1, "no NaN")
    unread = first(lambda i: ok(i) and has(i) and i not in free and all("nan" not in p[SCORE] for p in split(rust[i])[1]), "a NaN that is no score")
    lone = first(lambda i: ok(i) and i not in free and any(p[SCORE] == "nan" for p in split(rust[i])[1]), "a NaN score in a consistent list")
    page = first(lambda i: free.get(i) and lean[i].startswith("panic "), "Rust goes on after a page scorer")
    late = first(lambda i: free.get(i) and lean[i].startswith("late "), "Rust goes on after the selector")
    down = first(lambda i: i in free and rust[i].startswith("panic "), "Rust panics in a page scorer")
    score = lambda part: "=".join([*(f := part.split("="))[:SCORE], "4607182418800017409", *f[SCORE + 1:]])
    fewer = lambda part: (lambda ls: " # ".join([*ls[:2], ls[2].rpartition(",")[0], ls[3]] if "," in ls[2] else [ls[0], ls[1].rpartition(",")[0], *ls[2:]]))(part.split(" # "))
    # Changes of the carousel scores or of the extras in a request that ranks a NaN.
    def number(line, which, new):
        have = numbers(line)
        k = next((k for k, x in enumerate(have) if which(x)), None)
        need(k is not None, "no request for the control: a carousel score that is a NaN, and one that is a number")
        return other(line, 0, lambda x: " # ".join([*x.split(" # ")[:3], " ".join(map(str, [*have[:k], new(have[k]), *have[k + 1:]]))]))
    extras = lambda line, f: other(line, 0, lambda x: (lambda ls: " # ".join([ls[0], ",".join(f(ls[1].split(","))), *ls[2:]]))(x.split(" # ")))
    a_number, turn = lambda x: not is_nan(x), first(lambda i: i in swing and any(not is_nan(x) for x in numbers(rust[i])), "extras that depend on a sign")
    # The extras for the other sign, and the scores that Rust printed. This is what a Lean with one NaN gives on a machine with the other.
    wrong = next(w for w in (ruled(rust[turn], nan).split(" # ")[1] for nan in Top.NANS) if w != rust[turn].split(" # ")[1])
    flipped = lambda line: extras(line, lambda _: wrong.split(","))
    return [refused(*x) for x in (
        ("a stop without a NaN", plain, rust[plain], halt(plain, "select")), ("a stop, and a NaN that is no score", unread, rust[unread], halt(unread, "select")),
        ("a page scorer that stops, and a NaN that is no score", unread, rust[unread], f"panic  | {rust[unread].split(' | ')[1]} | "),
        ("a stop on a consistent list with a NaN score", lone, rust[lone], halt(lone, "select")),
        ("another score", plain, rust[plain], other(lean[plain], 0, lambda x: "ok " + score(x[3:]))), ("another call", plain, rust[plain], other(lean[plain], 1, lambda x: x + "; more")),
        ("a result of Lean after an open sort", page, rust[page], other(rust[page], 2, lambda x: "")), ("another call before an open sort", page, rust[page], other(lean[page], 1, lambda x: x + "; more")),
        ("a stop at another place", page, rust[page], other(lean[page], 2, lambda x: "select")), ("other posts at an open sort", page, rust[page], other(lean[page], 2, lambda x: x.partition(">")[0] + ">" + score(x.partition(">")[2]))),
        ("a new score after an open sort", page, other(rust[page], 0, lambda x: "ok " + score(x[3:])), lean[page]), ("other posts before the selector", late, rust[late], other(lean[late], 0, lambda x: "late " + score(x[5:]))),
        ("a lost post after an open sort", late, other(rust[late], 0, fewer), lean[late]), ("silence at an open sort", down, "never" + rust[down][5:], lean[down]),
        ("the extras for another sign of a NaN", turn, rust[turn], flipped(lean[turn])), ("a missing extra", turn, rust[turn], extras(lean[turn], lambda x: x[:-1])),
        ("another carousel score", turn, rust[turn], number(lean[turn], a_number, lambda x: x ^ 1)), ("a NaN for a carousel score", turn, rust[turn], number(lean[turn], a_number, lambda x: Top.NANS[0])),
        ("a carousel score for a NaN", turn, rust[turn], number(lean[turn], is_nan, lambda x: fl(INF))), ("a NaN with a payload in both", turn, number(rust[turn], is_nan, lambda x: x | 1), number(lean[turn], is_nan, lambda x: x | 1)),
        ("extras that are not those of the printed scores", turn, flipped(rust[turn]), None))]


def seen(line):
    how, memory, a, b, _ = split(line)
    first = lambda s: s.split("/")[0]
    return how, [(int(p[0]), first(p[1]), p[7], p[11], int(p[16] != "-")) for p in memory], [int(p[0]) for p in a], [int(p[0]) for p in b]


def wanted(memory, a, b):
    f = lambda x: "-" if x is None else str(fl(x))
    return "ok", [(i, f(x), "-" if k is None else str(k), f(s), p) for i, x, k, s, p in memory], a, b


def reached(out, plain):
    parts = [split(x) for x in out]
    done = [p for p in parts if p[0] == "ok"]
    asked = lambda t: sum(any(t in c for c in p[4]) for p in parts)
    counts = {"returned": len(done), "never ended": sum(p[0] == "never" for p in parts), "panicked": sum(p[0] == "panic" for p in parts),
              "page decode dealt": sum(any(x[7] != "-" for x in p[1]) for p in done), "exploration drew": sum(any(x[16] != "-" for x in p[1]) for p in done), "an attached ranking": sum(any(x[9] != "-" for x in p[1]) for p in done),
              "the ranker answered": asked("rank:"), "both predictions": sum(sum(c.startswith("predict") for c in p[4]) == 2 for p in parts), "a repost selected": sum(any(x[15] != "-" for x in p[2]) for p in done),
              "a repost first with a slot": sum(bool(p[2]) and p[2][0][15] != "-" and p[2][0][7] != "-" for p in done), "equal scores selected": sum(len({x[11] for x in p[2]}) < len(p[2]) for p in done),
              "not selected": sum(bool(p[3]) for p in done), "more than 50 posts": sum(len(p[1]) > 50 for p in done), "carousel extras": sum(any(x[18] == "1" for x in p[2][min(50, len(p[1])):]) or len(p[2]) + len(p[3]) > len(p[1]) for p in done),
              "all five scorers ran": sum([n for n, _ in entered(x)][:5] == ALL_FIVE for x in out), "all five ran and page decode dealt": sum([n for n, _ in entered(x)][:5] == ALL_FIVE and any(y[7] != "-" for y in p[1]) for x, p in zip(out, parts)),
              "all five ran and exploration drew": sum([n for n, _ in entered(x)][:5] == ALL_FIVE and any(y[16] != "-" for y in p[1]) for x, p in zip(out, parts)),
              "a post without a score": sum(any(x[11] == "-" for x in p[1]) for p in done)}
    need(all(counts.values()), f"never reached: {counts}")
    return counts


def problems(up, files):
    """The comparisons of the folders whose texts FiveProof runs."""
    lean = {str(p.relative_to(ROOT)): p.read_text() for p in [ROOT / "PageRerank.lean", ROOT / Page.UPDATES, *sorted((ROOT / "PageProof").glob("*.lean"))]}
    names = {p.relative_to(up).as_posix() for p in (up / "home-mixer").rglob("*.rs")} | {Attach.SCORER}
    ranker = {n: (up / n).read_bytes().decode() for n in names}
    bad = Attach.problems(files, Attach.texts_of()) + Page.problems(files, lean) + Top.compare(up, ROOT) + StageRunner.compare(up, ROOT)
    bad += RankerOutcome.problems(ranker, RankerOutcome.ReplyContext.items_of(RankerOutcome.MINE))
    bad += [f"{f}: {part!r} is not there once" for f, parts in FIXED.items() for part in parts if files[f].count(part) != 1]
    # `Outer.selectorRun` starts at `run`. The pipeline asks `enable` first, and no implementation may replace either.
    body = files[Top.TOP_K].split("#[cfg(test)]")[0].split("impl Selector<ScoredPostsQuery, PostCandidate> for TopKScoreSelector {\n")[1].split("\n}\n")[0]
    bad += [] if re.findall(r"^    fn (\w+)", body, re.M) == ["select", "score", "size"] else ["TopKScoreSelector has other methods"]
    bad += [] if files[SELECTOR].count("    fn enable(&self, _query: &Q) -> bool {\n        true\n    }\n") == 1 else ["Selector::enable is not `true`"]
    mine = [p for p in (ROOT / "FiveProof").glob("*.lean") if re.search(r"^\s*\w+_items?\s", p.read_text(), re.M)]
    return bad + [f"{p.name} embeds a text, and nothing here compares it" for p in mine]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    names = {*PLACES.values(), *Attach.FILE_OF.values(), *Attach.AROUND, Attach.RANKER, Attach.COLD, Attach.TWICE, Attach.REPOSTS, *(p for _, _, p, _ in Page.ITEMS), *(p for p, _ in Page.FIXED), RUNNER, PIPELINE, Top.SID}
    files = {n: (up / n).read_bytes().decode() for n in sorted(names)}
    need(not (bad := problems(up, files)), "\n".join(bad))
    edits = edits_of(files)
    print("ok    the texts that FiveProof runs equal upstream, and the text around them is as the theorems take it. The altered copies are in the checks of their folders", flush=True)

    os.environ["LEAN_NUM_THREADS"] = "1"
    r = random.Random(20261223)
    cases, large, nans = requests(r, CASES, [0, 1, 2, 3, 3, 4, 5, 6, 8]), [c for size in (51, 55, 66)[:LARGE] for c in requests(r, 1, [size])], requests(r, NANS, [2, 3, 5, 8, 24], nans=True)
    odd = requests(r, ODD, [1, 2, 3, 5, 8], odd=True)
    examples = [x[0] for x in EXAMPLES.values()]
    # A page of more than 50 posts takes the Lean evaluator some seconds, so the edits run without one.
    few = cases[:EDIT_CASES] + [x[0] for n, x in EXAMPLES.items() if not n.startswith("51")]
    with TemporaryDirectory(prefix="five-scorers-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        base = stubs(tmp / "lib")
        rust = pool.submit(build, base, tmp / "published", files)
        for top in ("AttachProof.Texts", "FiveProof.World"):
            RunnerComposition.TOP = top
            found = {**(found if top == "FiveProof.World" else {}), **RunnerComposition.modules()}
        RunnerComposition.modules = lambda: dict(found)
        RunnerComposition.compile_all(pool, lib)
        size = run([rust.result(), "size"], tmp).strip()
        need(int(size) >= 256, "the stand-in for a post is smaller than 256 bytes, so `sort` has one branch only")
        (lib / "Driver.lean").write_text(driver())
        plain = cases + [SILENT, NAN_RUN] + large + nans + odd + examples
        ask = lambda exe, lines: run([exe], tmp, "\n".join(lines) + "\n").splitlines()
        parts = [plain[k::WORKERS] for k in range(WORKERS)]
        # Rust goes first, because Lean gets the signs of its NaN carousel scores.
        reals = [ask(rust.result(), part) for part in parts]
        def hand(name, lines, real):
            need(len(lines) == len(real), f"{name}: {len(lines)} requests, {len(real)} from Rust")
            (lib / name).write_text("\n".join(for_lean(c, signs(x)) for c, x in zip(lines, real)))
        for k, (part, real) in enumerate(zip(parts, reals)):
            hand(f"cases{k}", part, real)
        hand("few", few, few_real := ask(rust.result(), few))
        lean = lambda *args: run(["lean", "--run", "Driver.lean", args[0], size, *args[1:]], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, f"cases{k}") for k in range(WORKERS)]
        def both(name, changed, arg):
            """The answers of the edited crate, and those of Lean with the same edit."""
            got = ask(build(base, tmp / f"edit-{name}", changed), few)
            hand(f"few-{name}", few, got)
            return got, lean(f"few-{name}", arg)
        follow = {}
        for name, (changed, item, text) in edits.items():
            if item != "order":
                (lib / f"{name}.rs").write_text(text)
            follow[name] = pool.submit(both, name, changed, f"{item}={text if item == 'order' else name + '.rs'}")
        # The published list, named as an order: the way that the edits go, without an edit.
        same = pool.submit(lean, "few", "order=" + ",".join(BUILT_ORDER))
        whole, free, trio = {}, {}, ([], [], [])
        for part, real, job in zip(parts, reals, jobs):
            said = job.result()
            by_rule("published", part, real)
            free.update({len(trio[0]) + i: x for i, x in agree("published", part, real, said).items()})
            for l, more in zip(trio, (part, real, said)):
                l += more
            whole.update(zip(part, real))
        with_nan = [i for i, c in enumerate(trio[0]) if str(fl(NAN)) in c.split(" ")]
        need(free.keys() <= set(with_nan) and len(free) < len(with_nan), "every NaN gets to an open sort")
        need(len(free) == OPEN, f"{len(free)} requests have a sort without a promise, and this file and notes/FiveScorers.md say {OPEN}")
        print(f"ok    {len(plain)} requests ran in compiled Rust and in Lean. In {len(plain) - len(free)} of them every sort had a consistent comparison. All of these agree exactly: the posts after the five scorers, `selected`, `non_selected`, the carousel scores, the calls "
              f"and the end. {len(with_nan) - len(free)} of them have a NaN somewhere. Reached in all: " + ", ".join(f"{n} {c}" for n, c in reached([whole[c] for c in plain], plain).items()), flush=True)
        returned = sum(free.values())
        print(f"open  {len(free)} requests are not in that count. A NaN score made the comparison of a sort inconsistent, and the library promises no result. Lean stops there each time. This Rust returned {returned} times, which Lean does not follow, and "
              f"panicked {len(free) - returned} times. Up to that sort both have the same posts and calls, and after it Rust lost no post and changed no score", flush=True)
        # Both signs, whichever this machine has. What Lean must say is what Rust said, with the extras sorted by the other bits.
        ranks, swing, rows = both_signs(trio[0], trio[1], free)
        (lib / "signs").write_text("\n".join(for_lean(c, nans) for c, nans, _ in rows))
        follows_signs(rows, lean("signs"))
        here = sorted({"negative" if b >> 63 else "positive" for i in ranks for _, b, _ in rivals(trio[1][i])[1] if is_nan(b)})
        print(f"ok    {len(ranks)} of the requests that agree rank a NaN carousel score, and in {len(swing)} the extras depend on its sign, which Rust leaves open. Here it was {' or '.join(here)}. Lean has the right answer for both signs in each. "
              f"In all requests that returned, compiled Rust chose the extras by the scores that it printed", flush=True)
        controls = test_agree(*trio, free, swing)
        print(f"ok    the comparison refuses {len(controls)} made-up differences: " + ", ".join(controls), flush=True)
        for name, (line, memory, a, b) in EXAMPLES.items():
            need(seen(whole[line]) == wanted(memory, a, b), f"{name}: Rust gives {seen(whole[line])} and the theorem {wanted(memory, a, b)}")
        for name, (line, *_) in EXAMPLES.items():
            if name.startswith("all five"):
                gone = {"Phoenix off": "phoenix", "carousel off": "immersive", "ranking off": "ranker", "page decode off": "decode", "exploration off": "explore"}.get(name.partition(", ")[2])
                ran = [n for n, _ in entered(whole[line])]
                need(ran == [n for n in ALL_FIVE if n != gone] + ["select"], f"{name}: {ran} ran")
                need([p[10].partition("/")[0] for p in split(whole[line])[1]] == ["-", "-", "-" if gone in ("immersive", "phoenix") else str(fl(.875))], f"{name}: other immersive scores")
        need(split(whole[SILENT])[0] == "never", "Phoenix is silent, and the request ends")
        need(whole[NAN_RUN].startswith("late ") or whole[NAN_RUN].startswith("ok "), "a page scorer stops at the NaN of `nan_run`")
        print(f"ok    {len(EXAMPLES)} requests give the posts and the order that the theorems say: " + ", ".join(EXAMPLES), flush=True)

        need(few_real == [whole[c] for c in few], "Rust gives another answer the second time")
        need(not agree("the published order, given as an edit", few, few_real, same.result()), "an open sort without a NaN")
        counts, journey = {}, few.index(EXAMPLES["journey"][0])
        firsts = {}
        for name in edits:
            got, said = follow[name].result()
            counts[name] = sum(core(whole[c]) != core(x) for c, x in zip(few, got))
            need(counts[name], f"{name}: compiled Rust does not change")
            need(not agree(name, few, got, said), f"{name}: an open sort without a NaN")
            firsts[name] = seen(got[journey])[2]
        need(firsts["ownId"] == [3, 2, 9] and firsts["rankerAfterDecode"] == [2, 3, 9], f"`journey_changed` says something else: {firsts}")
        print(f"ok    {len(edits)} edits of the texts and of the order change answers of compiled Rust, and Lean follows each: " + ", ".join(f"{n} {c}" for n, c in counts.items()) + f" of {len(few)}. "
              f"The journey selects [9, 3, 2], with ownId {firsts['ownId']} and with VMRanker after the page decode {firsts['rankerAfterDecode']}, as `journey_changed` says", flush=True)
    print(f"PASS in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
