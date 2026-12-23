"""How long a For You feed can be, in compiled Rust and in FeedLimit.lean.

    python3 -B checks/FeedLimit.py UPSTREAM

One program has X's real files for: the handlers (server.rs), the server (for_you_server.rs with heads_card.rs, under_the_hood.rs and the URT marshaller), the whole candidate-pipeline crate, BlenderSelector with ads/ and
frames/, and params/. The pipeline asks for `result_size()` with the text of X's constructor. Made up: one source that gives the items of a case, no filter, two query hydrators, one side effect that records what the
pipeline selected, and the services (profile, Jetfuel, switches). Ads and prompts have stand-ins for their marshallers.

1. The numbers and the defaults of the switches are those of params/. No query hydrator of For You writes `params`. VMRanker gives top heads only with a ranking config, which its flag turns off as published.
2. Named requests have the lengths that the theorems of FeedLimitProof/Witness.lean give.
3. Lean runs a grid of requests to the server of FeedLimitProof/Example.lean, from X's texts. Kinds, IDs and order of the items are those of compiled Rust.
4. Random requests obey `request_limits`, and the exact number of rows and frames is what the switches and the replies say.
5. Edits of X's files, each of which must break one of these.
"""

import os
import random
import re
import shutil
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Delivery  # noqa: E402
import Entry  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
import StageRunner  # noqa: E402
from ServerPath import need, once, swap  # noqa: E402

WORKERS, CASES = int(os.environ.get("FEED_LIMIT_WORKERS", 3)), 3000
HM = "home-mixer/"
CONFIG, PARAM, SERVER, HANDLERS, RUNNER = HM + "params/config.rs", HM + "params/param.rs", HM + "for_you_server.rs", HM + "server.rs", "candidate-pipeline/candidate_pipeline.rs"
MORE = ["selectors/mod.rs", "selectors/blender_selector.rs",
        *(f"ads/{n}.rs" for n in ("mod", "drops", "following_ad_blender", "health_metrics", "least_movement_blender", "multi_risk_blender", "neighbours", "partition_organic_blender",
                                  "safe_gap_blender", "slot_spread_blender", "time_gap_blender", "user_load", "util")),
        *(f"frames/{n}.rs" for n in ("mod", "catalog", "placement", "plan", "request", "served"))]
BLENDERS = ["slot_spread", "partition_organic_low_risk", "multi_risk", "safe_gap", "least_movement", "time_gap"]

# What each edit changes, and which of the tests below must notice it.
EDITS = {
    "one slot less for modules": (CONFIG, "FEED_MODULE_SLOTS: usize = 5;", "FEED_MODULE_SLOTS: usize = 4;"),
    "one post more": (CONFIG, "pub const RESULT_SIZE: usize = 35;", "pub const RESULT_SIZE: usize = 36;"),
    "no cut in the pipeline": (RUNNER, "self.result_size_for(&hydrated_query)", "usize::MAX"),
    "a cut after the cards": (SERVER, "        Ok(ForYouFeedOutput {\n            pipeline_trace: rendered", "        items.truncate(params::FOR_YOU_MAX_RESULT_SIZE);\n        Ok(ForYouFeedOutput {\n            pipeline_trace: rendered"),
    "no trace frame": (SERVER, "if let Some(frame) = trace_frame {", "if let Some(frame) = trace_frame.filter(|_| false) {"),
    "cards for test users": (SERVER, "params::TEST_USER_IDS.contains(&query.user_id)", "false"),
    "rows although the frame is on the post": (HM + "util/heads_card.rs", "    if supplementary {\n        for", "    if false {\n        for"),
    "cards although the main switch is off": (HM + "util/heads_card.rs", "query.params.get(EnableUnderTheHood)\n", "true\n"),
    "a longer page of ads": (HM + "ads/time_gap_blender.rs", "items.truncate(RESULT_SIZE);", "items.truncate(99);"),
}

# --- Rust ---------------------------------------------------------------------------

COMPACT = r"""impl P for pb::FeedItem { fn p(&self) -> String { match &self.item {
  Some(Item::Post(p)) => format!("post:{}:{}", p.tweet_id, p.supplementary_frame.is_some() as u8), Some(Item::Ad(a)) => format!("ad:{}", a.post_id),
  Some(Item::Frame(f)) => format!("frame:{}:{}", f.route, f.occurrence), Some(Item::Prompt(m)) => format!("prompt:{}", m.entry),
  Some(Item::PushToHome(p)) => format!("push:{}", p.tweet_id), Some(Item::WhoToFollow(_)) => "wtf".into(), Some(Item::FeedSurvey(_)) => "survey".into(),
  Some(Item::VideoCarousel(c)) => format!("carousel:{}", c.videos.first().map_or(0, |v| v.tweet_id)), None => "unset".into() } } }
"""
SOURCE = r"""  struct All;
  #[helper::boxed] impl Source<Q, C> for All { async fn source(&self, _: &Q) -> Result<Vec<C>, String> { Ok(world(|w| w.items.clone())) } }
"""


def part(start, end):
    """Stand-ins that checks/Delivery.py already has for the ads blenders."""
    return Entry.between(Delivery.STUBS, start, end)


def result_size(files):
    body = Entry.item(files[ServerPath.PIPELINE], "fn result_size(&self) -> usize ")
    return "crate::" + body[body.index("{") + 1:body.rindex("}")].strip()


def program(files):
    """The program of checks/ServerPath.py that has X's runner behind the server, with X's selector in it."""
    ext, main, files = ServerPath.joined_harness(files)
    ext = swap(ext, "  /// Only the entry ID that `marshal_ad` would give.\n  #[derive(Clone, Debug, Default)] pub struct AdIndexInfo { pub entry: String }\n",
               part("#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\npub enum BrandSafetyRiskLevel", "#[derive(Clone, Debug, Default, PartialEq)]\npub struct AdIndexInfo")
               + swap(part("#[derive(Clone, Debug, Default, PartialEq)]\npub struct AdIndexInfo", "// xai_ads_injection_proto"), "{ pub account_id", "{ pub entry: String, pub account_id"))
    ext = swap(ext, "pub mod served_history { #[derive(Clone, Debug)] pub struct ServedHistory; }", part("pub mod served_history {", "pub mod tweet_safety_label"))
    ext = swap(ext, "pub fn observe_expo(", "pub fn observe_vm(&self, _: &str, _: &[(&str, &str)], _: f64) {} pub fn observe_expo(")
    level = "#[derive(Clone, Copy, Debug, PartialEq)] pub struct SubscriptionLevel(pub u64);\n  impl SubscriptionLevel {"
    ext = swap(ext, level, swap(level, "PartialEq", "PartialEq, Eq") + " #![allow(non_upper_case_globals)] pub const Premium: Self = Self(2); pub const PremiumPlus: Self = Self(3);")
    ext = swap(ext, "impl<T> Text for Vec<T> { fn read(_: &str) -> Self { unimplemented!() } }",
               "impl<T: std::str::FromStr> Text for Vec<T> { fn read(s: &str) -> Self { s.split(';').map(|x| x.parse().ok().unwrap()).collect() } }")
    ext = swap(ext, "pub struct UserDemographics;", "pub struct UserDemographics { pub user_state: i32 }")
    kinds = "  #[derive(Clone, Copy, Debug, PartialEq, Eq)] #[repr(i32)] pub enum ServedType {"
    ext = swap(ext, kinds, "  pub use crate::models::brand_safety::BrandSafetyVerdict; pub type Prompt = PromptModule; pub type FeedSurvey = FeedSurveyModule;\n"
               "  impl From<BrandSafetyVerdict> for i32 { fn from(x: BrandSafetyVerdict) -> i32 { x as i32 } }\n"
               "  impl BrandSafetyVerdict { pub fn as_str_name(&self) -> &'static str { \"\" } }\n"
               "  impl ScoredPost { pub fn brand_safety_verdict(&self) -> BrandSafetyVerdict { use BrandSafetyVerdict::*; [Unspecified, Safe, LowRisk, MediumRisk, HighRisk][self.brand_safety_verdict as usize] } }\n" + kinds)
    ext += ("pub mod xai_ads_injection_proto { use super::xai_recsys_proto::AdIndexInfo;\n" + part("pub mod ads_injected_timeline {", "// xai_post_text") + "}\n"
            "pub mod xai_post_text {\n" + part("#[derive(Clone, Debug, Default)] pub struct TokenSequence", "// xai_stats_receiver") + "}\n"
            "pub mod rustc_hash {\n" + part("#[derive(Clone, Copy, Debug, Default)] pub struct FxBuildHasher;", "// xai_core_entities") + "}\n")
    main = swap(main, "pub mod ads { pub mod drops { #[derive(Debug, Default)] pub struct AdDrops; } }", "pub mod ads; pub mod frames; pub mod selectors;")
    main = swap(main, "  impl Selector<Q, C> for Turned", SOURCE + "  impl Selector<Q, C> for Turned")
    main = swap(main, "leak(vec![Box::new(Third(0)), Box::new(Third(1)), Box::new(Third(2))])", "leak(vec![Box::new(All)])")
    main = swap(main, "leak(vec![Box::new(Keep(5, 3, false)), Box::new(Keep(4, 1, true))])", "&[]")
    main = swap(main, "leak(vec![Box::new(Keep(7, 5, false))])", "&[]")
    main = swap(main, "&Turned }", "Box::leak(Box::new(crate::selectors::BlenderSelector::new())) }")
    main = swap(main, "fn result_size(&self) -> usize { 5 }", "fn result_size(&self) -> usize { " + result_size(files) + " }")
    main = swap(main, Entry.between(main, "impl P for pb::FeedItem {", "impl P for pb::PipelineComponentTrace"), COMPACT)
    main = swap(main, "supplementary_frame: self.o(R::frame), ..Default", "supplementary_frame: self.o(R::frame), brand_safety_verdict: self.i() as i32, sfa_score: Some(0.5), ..Default")
    main = swap(main, "Some(Item::Ad(xai_recsys_proto::AdIndexInfo { entry: self.s() }))",
                "Some(Item::Ad(xai_recsys_proto::AdIndexInfo { entry: self.s(), post_id: self.i(), impression_id: 7, author_id: self.i(), insert_position: self.i() as i32,\n"
                "      ad_adjacency_control: Some(xai_recsys_proto::AdAdjacencyControl { brand_safety_risk: self.i() as i32, handles: self.l(R::i), keywords: vec![] }), ..Default::default() }))")
    main = swap(main, "fn query_text(q:", "fn query_text(_: &ScoredPostsQuery) -> String { \"ran\".into() }\nfn whole_query_text(q:")
    # Only the kind of each entry.
    main = swap(main, "a.entries.iter().map(entry_text)", "a.entries.iter().map(|e| entry_text(e)[2..].split(',').nth(1).unwrap().to_string())")
    # `selectors/mod.rs` without the three selectors that For You does not use.
    mods = files[HM + "selectors/mod.rs"]
    for name, kind in (("following_blender_selector", "FollowingBlenderSelector"), ("passthrough_selector", "PassthroughSelector"), ("top_k_score_selector", "TopKScoreSelector")):
        mods = swap(swap(mods, f"mod {name};\n", ""), f"pub use {name}::{kind};\n", "")
    return ext, main, {**files, HM + "selectors/mod.rs": mods}


def build(tmp, files, env, optimize):
    ext, main, files = program(files)
    macros = StageRunner.MACROS[once(StageRunner.MACROS, "#[proc_macro_attribute] pub fn instrument", "MACROS"):]
    helper = Entry.HELPER + "use proc_macro::{Delimiter, Group, TokenTree as T};\n" + swap(swap(macros, "pub fn async_trait(", "pub fn boxed("), " + Send + 'at>>", " + 'at>>")
    tmp.mkdir()
    run = lambda args, *rest: Entry.run([a for a in args if optimize or a != "-O"], *rest)
    # As ServerPath.build_rust: a copy of Entry's function with other templates.
    type(Entry.build_rust)(Entry.build_rust.__code__, {**vars(Entry), "HELPER": helper, "EXT": ext, "MAIN": main, "run": run, "WHOLE": [*Entry.WHOLE, *MORE]})(tmp, files, env)
    return tmp / "pinned"


# --- Requests -----------------------------------------------------------------------

ENDPOINT = {"plain": 2, "urt": 3, "debug": 4, "urtDebug": 5}
HOOD, FRAME, CARD, SUPP, SETTING, ONLY = ("rust_home_mixer_enable_" + x for x in (
    "under_the_hood", "under_the_hood_frame", "post_heads_card", "post_heads_supplementary_frame", "under_the_hood_setting", "ads_only_timeline"))
VIEWERS, BLENDER = "rust_home_mixer_ads_only_timeline_viewer_ids", "rust_home_mixer_ads_blender"
CARDS = {HOOD: "true", FRAME: "true", CARD: "true"}
TRACE_ONLY = {HOOD: "true", FRAME: "true"}
ON_POSTS = {**CARDS, SUPP: "true"}
ONE = 4607182418800017408
YES, NONE, LATE, ERROR, HANGS = ("r", 10, "+", "+", "~CARD"), ("r", 10, "+", "-"), ("r", 301, "+", "+", "~CARD"), ("r", 10, "-"), ("h",)


def post(i, author=None, heads=True, verdict=1):
    return ["post", i, author or 1000 + i, 0, 0, 0, 0, 3, 0, 0, 0, *(["+", "-", "~vm_ranker", 1, "~like", ONE, ONE] if heads else ["-"]), "-", verdict]


def ad(i, author=900, place=0, risk=3, handles=()):
    return ["ad", f"~ad-{i}", i, author, place, risk, len(handles), *handles]


def prompt(i): return ["prompt", 0, f"~{i}"]
def frame(i):
    """X's pinned NFL frame, and then its card that comes again. `frames::plan` drops a frame whose route is not in its catalog."""
    route = "~/cards/nfl/timeline/" + ("card" if i else "pinned")
    return ["frame", "~F", 100, 0, 0, route, max(i - 1, 0), route]
def posts(n, heads=True): return [post(i + 1, heads=heads) for i in range(n)]
def prompts(n): return [prompt(i) for i in range(n)]


class Request:
    def __init__(self, method, items, overrides={}, switches={}, viewer=5, cards=None, trace=YES, context="~", asks=0, polling=0, setting=1, limited=0):
        self.__dict__.update({k: v for k, v in locals().items() if k != "self"})
        self.cards = cards if cards is not None else {i[1]: YES for i in items if i[0] == "post"}

    def but(self, method):
        return Request(**{**self.__dict__, "method": method})

    def line(self):
        pairs = lambda d: [len(d), *(x for k, v in d.items() for x in ("~" + k, "~" + v))]
        query = ["+", self.viewer, 0, "~US", "~en", 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, self.asks, self.polling, "~", self.context, "-", "-"]
        return " ".join(map(str, ["serve", ENDPOINT[self.method], 1, 1, 10**15, 1, *pairs(self.switches), *query, *pairs(self.overrides), "-", 0, "r", 0, "+", 0, 0, "-", "-", 0, "-", "-", "-", "r", 0, "+", "-", *self.trace,
                                  len(self.cards), *(x for k, v in self.cards.items() for x in (k, *v)), self.setting, self.limited, len(self.items), *(x for i in self.items for x in (0, *i)), 0, "-", "-", "-"]))

    def on(self, name):
        """A switch, with the published default. Only the debug methods take overrides."""
        given = {**self.switches, **(self.overrides if "ebug" in self.method else {})}
        return given.get(name, "false") == "true"


def read(out):
    """What a request gave: whether the pipeline ran, what it selected, and the items or the kinds of the entries."""
    ran, answer, _, effects = out.split(" | ")
    listed = lambda t: [] if t == "[]" else t[1:-1].split(",")
    selected = listed(effects.split(" ")[5]) if effects else None
    items = re.fullmatch(r"(\[.*\]) [01]", answer)
    entries = re.search(r"entries(\[[^\]]*\])", answer)
    return ran == "ran", selected, listed(items[1]) if items else None, listed(entries[1]) if entries else None


kind = lambda x: x.split(":")[0]
count = lambda items, k: sum(kind(x) == k for x in items)
bare = lambda items: [re.sub(r"^(post:\d+):1$", r"\1:0", x) for x in items]
ROW, TRACE = "frame:/cards/under_the_hood/heads:", "frame:/cards/under_the_hood/trace:"


def problems(q, out, other):
    """What is wrong with this answer. `other` is the answer of the method with the other response type."""
    ran, selected, items, _ = read(out)
    entries = read(other)[3]
    if items is None or entries is None:
        return ["no feed"]
    wrong = []
    def must(ok, what):
        if not ok:
            wrong.append(what)
    if q.viewer in (123, 234):
        must(not ran and items == [] and entries == ["cursor", "cursor"], "a test user has more than two cursors")
        return wrong
    # The two methods without `_urt` do not read `is_polling` and `request_context`, so these only take the trace frame from a timeline.
    hood = q.on(HOOD) and (not q.on(SETTING) or q.setting)
    card, frame_ = hood and q.on(FRAME) and q.on(CARD) and not q.asks, hood and q.on(FRAME) and not q.limited
    heads = {str(i[1]) for i in q.items if i[0] == "post" and i[11] == "+"}
    shown = [x for x in selected if kind(x) == "post" and x.split(":")[1] in heads and q.cards.get(int(x.split(":")[1]), NONE) == YES] if card else []
    rows, traces = [x for x in items if x.startswith(ROW)], [x for x in items if x.startswith(TRACE)]
    must(len(selected) <= 48, "the pipeline selected more than 48")
    must(count(selected, "post") <= 35, "more than 35 posts")
    must(count(selected, "ad") == 0 or q.on(ONLY) or count(selected, "post") + count(selected, "ad") <= 35, "more than 35 posts and ads")
    must(len(items) == len(selected) + len(rows) + len(traces), "the sum")
    must(bare(x for x in items if not x.startswith((ROW, TRACE))) == bare(selected), "the server changed an item")
    must(len(rows) == (0 if q.on(SUPP) else len(shown)), "the number of rows")
    must(all(kind(items[i - 1]) == "post" for i, x in enumerate(items) if x.startswith(ROW)), "a row that is not below a post")
    must(len(traces) == (1 if frame_ and q.trace == YES else 0) and (not traces or items[0] == traces[0]), "the trace frame")
    must(sum(x.endswith(":1") for x in items if kind(x) == "post") == (len(shown) if q.on(SUPP) else 0), "the cards on posts")
    must(q.on(HOOD) or items == selected, "an addition with the main switch off")
    must(not q.on(SUPP) or len(items) <= 49, "more than 49 with cards on posts")
    must(len(items) <= 84, "more than 84")
    must(2 <= len(entries) <= len(items) + 2 and entries[0] == entries[-1] == "cursor" and count(entries, "cursor") == 2, "the entries")
    return wrong


full = [*posts(35), *prompts(13)]
# 35 posts, the 6 NFL frames that have a slot, one item of each other kind but the carousel, and 4 prompts. This is 48 too.
mixed = [*posts(35), *[frame(i) for i in range(6)], ["wtf", 1], ["push", 77, 0, 0], ["survey"], *prompts(4)]
# Request, and how many items, posts and frames there are, or how many entries. The theorems of FeedLimitProof/Witness.lean, Published.lean and Timelines.lean have the first eleven.
NAMED = {
    "longest": (Request("debug", full, CARDS), (84, 35, 36)),
    "longest timeline": (Request("urtDebug", full, CARDS), 86),
    "as published": (Request("plain", full, CARDS), (48, 35, 0)),
    "timeline as published": (Request("urt", full, CARDS), 50),
    "debug without overrides": (Request("debug", full), (48, 35, 0)),
    "cards on posts": (Request("debug", full, ON_POSTS), (49, 35, 1)),
    "test user": (Request("debug", full, CARDS, viewer=123), (0, 0, 0)),
    "timeline of a test user": (Request("urtDebug", full, CARDS, viewer=123), 2),
    "one prompt more": (Request("debug", [*full, prompt(13)], CARDS), (83, 34, 35)),
    "no modules": (Request("debug", posts(35), CARDS), (71, 35, 36)),
    "only the trace frame": (Request("debug", full, TRACE_ONLY), (49, 35, 1)),
    "no top heads": (Request("debug", [*posts(35, heads=False), *prompts(13)], CARDS), (49, 35, 1)),
    "all kinds of modules": (Request("debug", mixed, CARDS), (84, 35, 42)),
    "without overrides, if X turned the switches on": (Request("plain", full, switches=CARDS), (84, 35, 36)),
    "only the main switch off": (Request("debug", full, {FRAME: "true", CARD: "true"}), (48, 35, 0)),
    "ads only": (Request("debug", [*posts(3), *[ad(100 + i) for i in range(60)]], {ONLY: "true", VIEWERS: "5"}), (48, 0, 0)),
    "Jetfuel is late": (Request("debug", full, CARDS, cards={i: LATE for i in range(1, 36)}, trace=NONE), (48, 35, 0)),
    **{f"ads with {b}": (Request("debug", [*posts(35), *[ad(100 + i, place=1 + 4 * i) for i in range(9)]], {**CARDS, BLENDER: b}), (64, 28, 29)) for b in BLENDERS},
}


def sizes(out):
    _, _, items, entries = read(out)
    return len(entries) if items is None else (len(items), count(items, "post"), count(items, "frame"))


def some_request(r):
    odds = lambda p: int(r.random() < p)
    n = r.choice([0, 1, 5, 14, 30, 34, 35, 35, 35])
    authors, whole = r.choice([5, 60]), odds(.5)
    items = [post(i + 1, r.randint(1, authors), whole or r.random() < .9, r.choice([1, 1, 1, 2, 3, 4])) for i in range(n)]
    items += [ad(100 + i, r.randint(1, 90), r.choice([0, 1 + 4 * i, r.randint(0, 40)]), r.choice([1, 3, 3, 4]), [r.randint(1, authors)] if odds(.2) else []) for i in range(r.choice([0, 0, 0, 1, 3, 8, 14, 40]))]
    items += [frame(i) for i in range(r.choice([0, 0, 1, 8]))] + prompts(r.choice([0, 1, 2, 5, 13, 20]))
    items += [x for x in (["wtf", 1], ["push", 77, 0, 0], ["survey"], ["carousel", 3, *(y for i in (50, 51, 52) for y in post(i)[1:])]) if odds(.4)]
    if odds(.3):
        r.shuffle(items)
    chosen = {k: "true" if odds(p) else "false" for k, p in ((HOOD, .9), (FRAME, .8), (CARD, .9), (SUPP, .2), (SETTING, .3)) if odds(.95)}
    if odds(.6):
        chosen[BLENDER] = r.choice([*BLENDERS, "?"])
    if odds(.04):
        chosen |= {ONLY: "true", VIEWERS: "5"}
    here = r.choice(["overrides", "overrides", "switches"])
    shaky = odds(.5)
    # In ServerPath's program an error for a post whose ID is divisible by 3 is a panic, after which there is no feed.
    cards = {i + 1: r.choice([YES] * 9 + [NONE, LATE, HANGS, ERROR if (i + 1) % 3 else NONE]) if shaky else YES for i in range(n)}
    return Request(r.choice(["plain", "debug", "debug", "debug"]), items, **{here: chosen}, viewer=r.choice([5] * 20 + [123, 234]), cards=cards, trace=r.choice([YES] * 5 + [NONE, ERROR]),
                   context=r.choice(["~"] * 6 + ["~background", "~launch"]), asks=odds(.2), polling=odds(.1), setting=odds(.6), limited=odds(.1))


# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import FeedLimitProof.Example
open FeedLimit.Example PathProof OuterComposition.Example

def text (r : Option (List (String × Int))) : String := match r with
  | some is => " ".intercalate (is.map fun x => s!"{x.1}:{x.2}")
  | none => "none"

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").filterMap String.toNat? with
    | posts :: prompts :: ads :: how :: method :: viewer :: _ =>
      let c : Case := { posts, prompts, ads := (List.range ads).map fun (i : Nat) => ((100 + i : Int), (900 : Int), (1 + 4 * i : Int)) }
      let e := [Method.plain, .debug, .urt, .urtDebug].getD method .plain
      let os := [[], cards, onPosts, traceOnly].getD how []
      out.putStrLn (if e matches .plain | .debug then text (feedOf c e os viewer) else s!"{(entriesOf c e os viewer).map List.length}")
    | _ => out.putStrLn "?"
"""
METHODS = ["plain", "debug", "urt", "urtDebug"]


def compile_lean(pool, lib):
    """As RunnerComposition.compile_all, which makes each proof `sorry`. A few modules need a proof to find a type, so they are compiled as they are. VerifyAll.py checks all proofs."""
    RunnerComposition.TOP = "FeedLimitProof.Example"
    todo, done, running, whole = RunnerComposition.modules(), set(), {}, []
    env = {**os.environ, "LEAN_PATH": str(lib)}

    def one(m):
        file = m.replace(".", "/")
        (lib / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(RunnerComposition.ROOT / f"{file}.lean", lib / f"{file}.lean")
        fast = subprocess.run(["lean", "-Ddebug.byAsSorry=true", "-Ddebug.skipKernelTC=true", "-o", f"{file}.olean", f"{file}.lean"], cwd=lib, env=env, capture_output=True)
        if fast.returncode:
            Entry.run(["lean", "-o", f"{file}.olean", f"{file}.lean"], lib, env)
            whole.append(m)

    while todo or running:
        for m in [m for m, needs in todo.items() if done.issuperset(needs)]:
            running[pool.submit(one, m)] = m
            del todo[m]
        for f in wait(running, return_when=FIRST_COMPLETED).done:
            f.result()
            done.add(running.pop(f))
    return len(done), sorted(whole)


def grid():
    """Requests that both sides have, with Phoenix's posts, ads and prompts."""
    rows = [(p, q, a, how, m, 5) for p, q, a in ((35, 13, 0), (35, 14, 0), (35, 0, 2), (20, 3, 1), (2, 1, 0), (0, 2, 0), (35, 13, 4)) for how, m in ((0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2), (1, 3))]
    rows += [(35, 13, 0, 1, m, 123) for m in range(4)] + [(p, q, 0, how, 1, 5) for p, q, how in ((35, 0, 1), (35, 13, 3), (35, 0, 3))]
    asked = [Request(METHODS[m], [*posts(p), *[ad(100 + i, place=1 + 4 * i) for i in range(a)], *prompts(q)], [{}, CARDS, ON_POSTS, TRACE_ONLY][how], viewer=v) for p, q, a, how, m, v in rows]
    return rows, asked


def as_lean(out):
    """Kind and ID, as `shown` of OuterCompositionProof/Stages.lean gives them. Prompts all have the ID 0 there."""
    _, _, items, entries = read(out)
    if items is None:
        return f"(some {len(entries)})"
    name = {"post": "Post", "ad": "Ad", "frame": "Frame", "prompt": "Prompt"}
    return " ".join(f"Item::{name[kind(x)]}:{0 if kind(x) == 'prompt' else x.split(':')[2 if kind(x) == 'frame' else 1]}" for x in items)


# --- The check ----------------------------------------------------------------------

HYDRATORS, RANKER = HM + "query_hydrators/", "vm-ranker/"
LINE = re.compile(r"query\.(\w+) \|?= hydrated\.\1;|self\.inner\.update\(query, hydrated\);")


def updates(up, swapped={}):
    """What the query hydrators of For You write, by hydrator. Each line of an `update` has to copy one field of the same name, or hand both queries to the hydrator inside. So a write of `params` or of the whole query is
    refused. `swapped` replaces the text of files, for the controls."""
    text = lambda f: swapped.get(f) or (up / f).read_bytes().decode()
    pipeline, written = text(ServerPath.PIPELINE), {}
    build = pipeline[once(pipeline, "    fn build(\n", ServerPath.PIPELINE):]
    names = [n for kind in ("query_hydrators", "dependent_query_hydrators")
             for n in re.findall(r"Box::new\((\w+QueryHydrator)\b", Entry.between(build, f"let {kind}: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> =", "];"))]
    need(len(names) == len(set(names)) == 6, f"For You has the query hydrators {names}")
    while names:
        name = names.pop()
        file = HYDRATORS + re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower() + ".rs"
        body = Entry.item(text(file), "fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) ")
        lines = [x.strip() for x in body[body.index("{") + 1:body.rindex("}")].splitlines() if x.strip()]
        need(lines and all(LINE.fullmatch(x) for x in lines), f"{name} writes more than single fields: {lines}")
        written[name] = {m[1] for m in map(LINE.fullmatch, lines) if m[1]}
        if any("self.inner" in x for x in lines):
            inner = re.findall(r"inner: (\w+QueryHydrator)\b", text(file))
            need(len(set(inner)) == 1, f"{name} has {inner} inside")
            names.append(inner[0])
        need("params" not in written[name], f"{name} writes the switches")
    return written


def check_updates(up):
    written = updates(up)
    file = HYDRATORS + "under_the_hood_setting_query_hydrator.rs"
    old = "        query.under_the_hood_trace_limited = hydrated.under_the_hood_trace_limited;\n"
    text = (up / file).read_bytes().decode()
    for new in ("        query.params = hydrated.params;\n", "        *query = hydrated;\n"):
        try:
            updates(up, {file: swap(text, old, old + new)})
        except SystemExit:
            continue
        need(False, f"nothing notices {new.strip()!r}")
    return written


def check_ranker(up, swapped={}):
    """Without `--config-sync-enabled` VMRanker has no ranking config, so no value model and no top heads. This is read from its text and not run."""
    text = {n: re.sub(r"\s+", " ", swapped.get(n) or (up / RANKER / n).read_bytes().decode()) for n in ("args.rs", "main.rs", "scoring/mod.rs", "scoring/value_model.rs")}
    for name, part in (("main.rs", "let ranking_config = if args.config_sync_enabled {"), ("main.rs", "ranking parameters are not resolved\"); None };"), ("scoring/mod.rs", "let config = config?;"),
                       ("scoring/value_model.rs", "let params = params.ok_or_else(|| Fallback::new(\"no_config\", \"\"))?;"),
                       ("scoring/mod.rs", "top_heads: weighted .and_then(|vm| vm.top_heads.as_ref()) .map(|heads| heads[i].clone()) .unwrap_or_default(),")):
        need(text[name].count(part) == 1, f"{RANKER}{name} does not have {part!r}")
    flag = re.search(r"#\[arg\(([^\]]*)\)\] pub config_sync_enabled: bool,", text["args.rs"])
    need(flag and "default_value_t = true" not in flag[1], "config sync is on as published")


def check_texts(files):
    for name, value in (("RESULT_SIZE", 35), ("FEED_MODULE_SLOTS", 5), ("MAX_JETFUEL_FRAMES_PER_RESPONSE", 8)):
        need(files[CONFIG].count(f"pub const {name}: usize = {value};") == 1, f"{name} is not {value}")
    need("pub const FOR_YOU_MAX_RESULT_SIZE: usize =\n    RESULT_SIZE + FEED_MODULE_SLOTS + MAX_JETFUEL_FRAMES_PER_RESPONSE;" in files[CONFIG], "FOR_YOU_MAX_RESULT_SIZE is another sum")
    need(result_size(files) == "crate::params::FOR_YOU_MAX_RESULT_SIZE", "For You has another result size")
    need("fn result_size_for" not in files[ServerPath.PIPELINE], "For You replaces result_size_for")
    params = re.sub(r"\s+", " ", files[PARAM])
    for name in (HOOD, FRAME, CARD, SUPP, SETTING, ONLY):
        need(len(re.findall(rf'param!\( ?\w+, bool, "{name}", false ?\);', params)) == 1, f"{name} is not off as published")
    need("FOR_YOU_MAX_RESULT_SIZE" not in files[SERVER] and "truncate" not in files[SERVER], "the server has a cut")


def answers(program, tmp, env, requests):
    return Entry.answers([program], tmp, env, [q.line() for q in requests])


PAIR = {"plain": "urt", "debug": "urtDebug"}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    names = [ServerPath.PIPELINE, *(f"candidate-pipeline/{n}.rs" for n in ServerPath.CRATE), *(HM + n for n in MORE)]
    files = {**Entry.read_sources(up), **{f: (up / f).read_bytes().decode() for f in names}}
    check_texts(files)
    print("ok    35, 48 and the defaults of six switches are those of params/, and for_you_server.rs has no cut", flush=True)
    written = check_updates(up)
    print(f"ok    the {len(written)} query hydrators of For You write {len(set().union(*written.values()))} fields and not the switches. A line that writes them is noticed", flush=True)
    check_ranker(up)
    for name, old, new in (("args.rs", "default_value_t = false)]\n    pub config_sync_enabled", "default_value_t = true)]\n    pub config_sync_enabled"),
                           ("scoring/value_model.rs", 'params.ok_or_else(|| Fallback::new("no_config", ""))?', "params.unwrap_or(&DEFAULTS)")):
        try:
            check_ranker(up, {name: swap((up / RANKER / name).read_bytes().decode(), old, new)})
        except SystemExit:
            continue
        need(False, f"nothing notices {new!r}")
    print("ok    VMRanker has top heads only with a ranking config, and its flag for that is off as published", flush=True)
    os.environ["LEAN_NUM_THREADS"] = "1"
    r = random.Random(20261223)
    requests = [some_request(r) for _ in range(CASES)]
    for file, old, _ in EDITS.values():
        once(files[file], old, file)
    with TemporaryDirectory(prefix="feed-limit-") as folder, ThreadPoolExecutor(WORKERS) as pool, ThreadPoolExecutor(1) as beside:
        tmp = Path(folder).resolve()
        env = {**os.environ}
        lib = tmp / "lean"
        lib.mkdir()
        modules = beside.submit(compile_lean, pool, lib)
        built = pool.submit(build, tmp / "published", files, env, True)
        edited = {n: pool.submit(build, tmp / f"edit{i}", {**files, f: files[f].replace(old, new)}, env, False) for i, (n, (f, old, new)) in enumerate(EDITS.items())}
        def verdict(program, requests):
            """The named requests with another length, and the problems of the random ones."""
            named = dict(zip(NAMED, map(sizes, answers(program, tmp, env, [q for q, _ in NAMED.values()]))))
            both = answers(program, tmp, env, [q for x in requests for q in (x, x.but(PAIR[x.method]))])
            found = [problems(q, both[2 * i], both[2 * i + 1]) for i, q in enumerate(requests)]
            return {n: x for n, x in named.items() if x != NAMED[n][1]}, found, both[::2]
        other, found, real = verdict(built.result(), requests)
        need(not other, f"other lengths: {other}")
        print(f"ok    {len(NAMED)} named requests to compiled Rust: " + ", ".join(f"{n} {w if isinstance(w, int) else w[0]}" for n, (_, w) in NAMED.items()), flush=True)
        bad = [(q.line()[:1500], p, a[:1500]) for q, p, a in zip(requests, found, real) if p]
        need(not bad, f"{len(bad)} random requests break the limits: {bad[:1]}")
        long = Counter()
        for q, a in zip(requests, real):
            _, selected, items, _ = read(a)
            long["over 48"] += len(items) > 48
            long["84"] += len(items) == 84
            long["48 from the pipeline"] += selected is not None and len(selected) == 48
            long["test user"] += selected is None
            long["cards on posts"] += any(x.endswith(":1") for x in items if kind(x) == "post")
            long["posts and ads fill 35"] += selected is not None and count(selected, "ad") > 0 and count(selected, "post") + count(selected, "ad") == 35
            long["ads only, over 35"] += selected is not None and count(selected, "ad") > 35
        long["ads only"] = sum(q.on(ONLY) for q in requests)
        need(all(long[k] for k in ("over 48", "84", "48 from the pipeline", "test user", "cards on posts", "posts and ads fill 35", "ads only, over 35", "ads only")), f"never reached: {long}")
        print(f"ok    {CASES} random requests, each to both response types, are within the limits. " + ", ".join(f"{k}: {v}" for k, v in long.items()), flush=True)
        shown = {}
        for name, job in edited.items():
            other, found, _ = verdict(job.result(), requests[:CASES // 5])
            shown[name] = len(other), Counter(x for p in found for x in p)
            need(other, f"no named request notices the edit {name!r}")
            # With a smaller sum the feeds are shorter, and nothing above forbids that.
            need(shown[name][1] or name == "one slot less for modules", f"no random request notices the edit {name!r}")
        print(f"ok    each edit changes named lengths. What the random requests notice:\n" + "\n".join(
            f"        {n}: {k} named, {', '.join(f'{x} ({v})' for x, v in c.most_common(3)) or 'nothing'}" for n, (k, c) in shown.items()), flush=True)
        compiled, whole = modules.result()
        (lib / "Driver.lean").write_text(DRIVER)
        rows, asked = grid()
        ours = Entry.answers(["lean", "--run", "Driver.lean"], lib, {**env, "LEAN_PATH": str(lib)}, [" ".join(map(str, x)) for x in rows])
        RunnerComposition.agree("grid", rows, [as_lean(a) for a in answers(built.result(), tmp, env, asked)], ours)
        print(f"ok    {len(rows)} requests give the same items in the same order, or as many entries, in compiled Rust and in Lean from X's texts. {compiled} modules, {len(whole)} compiled with proofs", flush=True)
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
