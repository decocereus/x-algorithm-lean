#!/usr/bin/env python3
"""Check RetrievalRoutes.lean against an upstream checkout.

    python3 -B checks/RetrievalRoutes.py /path/to/x-algorithm

1. The embedded text must equal upstream byte for byte: the source list of the Phoenix pipeline, the method `source` of
   CachedPostsSource, `update` of the cache hydrator, every `enable`, every helper and every switch that the theorems
   read, and the text of the runner.
2. What Lean assumes around that text must hold. In particular the flag `has_cached_posts` starts as false, and the
   cache hydrator is the only published code that writes it. Altered copies must be noticed.
3. X's candidate-pipeline crate, its cache hydrator and CachedPostsSource are compiled unchanged. The list of sources
   and the ten `enable` functions are compiled from their text. The bodies of the nine other sources, Redis, the clock
   and the decoders are stand-ins. Requests go through `execute_stages`, with every cache failure, lists around 500 posts, all
   switches and all request facts that an `enable` reads. No request may start both routes. Lean runs `composed`, the
   term of the theorems, on the same requests and must give the same flag, sources and candidates.
4. Edits of the Rust text must change what compiled Rust does, so that Lean disagrees.

No proof is checked here. VerifyAll.py does that. This script compiles the definitions with their proofs left out,
because it only runs them. Standard library only, plus `lean` and `rustc`. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools
import os
import random
import re
import shutil
import sys
import time

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "checks"), str(ROOT / "Inventory")]
import inventory  # noqa: E402
import RunnerComposition  # noqa: E402
import StageRunner  # noqa: E402
from RunnerComposition import need, read, run  # noqa: E402

CRATE = "candidate-pipeline/"
MIXER = "home-mixer/"
PIPE = MIXER + "candidate_pipeline/phoenix_candidate_pipeline.rs"
PERF = MIXER + "candidate_pipeline/performance_tests.rs"
HYDRATOR = MIXER + "query_hydrators/cached_posts_query_hydrator.rs"
CACHED = MIXER + "sources/cached_posts_source.rs"
WRITER = MIXER + "side_effects/redis_post_candidate_cache_side_effect.rs"
QUERY = MIXER + "models/query.rs"
PARAMS = MIXER + "params/param.rs"
SERVER = MIXER + "scored_posts_server.rs"
FOR_YOU = MIXER + "candidate_pipeline/for_you_candidate_pipeline.rs"
SOURCES = MIXER + "sources/"
CAROUSEL = MIXER + "util/video_carousel.rs"
SID, SIMCLUSTERS, MOE = SOURCES + "sid_source.rs", SOURCES + "simclusters_source.rs", SOURCES + "phoenix_moe_source.rs"
FILES = {"ThunderSource": "thunder_source", "PopularPostsSource": "popular_posts_source", "TweetMixerSource": "tweet_mixer_source",
         "SimclustersSource": "simclusters_source", "PhoenixSource": "phoenix_source", "PhoenixTopicsSource": "phoenix_topics_source",
         "PhoenixMOESource": "phoenix_moe_source", "PopularVideoSource": "popular_video_source", "SidSource": "sid_source"}
# Every switch that the ten sources and the cache hydrator read, and two that must not matter.
SWITCHES = ["EnableCachedPosts", "SkipCachedPostsOnExplicitRefresh", "EnableTweetMixerSource", "EnablePhoenixMOESource",
            "EnableVideoCarousel", "EnableVideoCarouselMoeSource", "EnableVideoCarouselPopularVideoSource", "EnableSidSource",
            "EnablePhoenixSource", "EnablePopularPostsSource", "EnableSimclustersSource", "RescoreCachedPostsAlways", "EnableCachedCritic"]

# --- Source text ------------------------------------------------------------------


@lru_cache(None)
def parsed(text):
    return inventory.Rust(text)


@lru_cache(None)
def published(text):
    """The text without comments, strings and what only tests compile."""
    mask = parsed(text).mask
    for m in reversed(list(re.finditer(r"#\[cfg\(test\)\]", mask))):
        mask = mask[:m.start()] + mask[parsed(text).item_end(m.end()):]
    return mask


def item(text, pattern, start=0):
    """The exact text of the first item at or after `start` that fits, from the start of its line."""
    m = re.compile(pattern).search(parsed(text).mask, start)
    if not m:
        raise ValueError(f"no {pattern!r}")
    return text[text.rfind("\n", 0, m.start()) + 1:parsed(text).item_end(m.start())]


def method(text, trait, owner, name):
    at = re.search(rf"\bimpl\s+{trait}<[^{{]*?>\s+for\s+{owner}\s*{{", parsed(text).mask)
    if not at:
        raise ValueError(f"no {trait} for {owner}")
    return item(text, rf"(?:async\s+)?\bfn\s+{name}\b", at.end())


def wiring(text):
    """The text that `sourcesText` must hold: from the first source that is built to the end of the list."""
    first, last = "        let phoenix_source = Box::new(PhoenixSource {\n", "        let sources: Vec<"
    if text.count(first) != 1 or text.count(last) != 1:
        raise ValueError("the list of sources has another form")
    return text[text.index(first):text.index("\n        ];", text.index(last)) + len("\n        ];")]


def declaration(params, name):
    found = re.findall(rf"^param!\(\s*{name},.*?\);\n", params, re.S | re.M)
    if len(found) != 1:
        raise ValueError(f"{len(found)} declarations of {name}")
    return found[0]


# Text that must occur exactly once in what is compiled outside tests.
ONCE = {
    PIPE: ["    fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, PostCandidate>>] {\n        &self.sources\n    }\n",
           "    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {\n        &self.query_hydrators\n    }\n",
           "            Box::new(CachedPostsQueryHydrator {\n"],
    CRATE + "candidate_pipeline.rs": [
        "    fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] {\n        &[]\n    }\n",
        # The three wrappers run `execute_stages` once. None of them tries again.
        "    async fn execute(&self, query: Q) -> PipelineResult<Q, C> {\n        self.execute_traced(query).await.0\n    }\n",
        "                self.execute_instrumented(query),\n            ),\n        )\n        .await\n    }\n",
        "    async fn execute_instrumented(&self, query: Q) -> PipelineResult<Q, C> {\n        self.execute_stages(query).await\n    }\n"],
    SERVER: ["            self.phoenix_candidate_pipeline.execute_traced(query).await;\n"],
    HYDRATOR: ["const MIN_CACHED_POSTS_THRESHOLD: usize = 500;\n", "const REDIS_GET_TIMEOUT: Duration = Duration::from_millis(300);\n"],
    WRITER: ["pub(crate) const REDIS_TTL_SECONDS: u64 = 180;\n"],
    QUERY: ["    pub has_cached_posts: bool,\n", "            has_cached_posts: false,\n"],
}
CALLS = {  # What starts the pipeline, its sources or one of them outside tests. Each occurs once.
    CRATE + "candidate_pipeline.rs": ["execute_instrumented(", "execute_stages(", "fetch_candidates(", "s.run(query"],
    CRATE + "source.rs": ["self.source(query"], SERVER: ["phoenix_candidate_pipeline.execute_traced"]}
WRITES = {  # All places outside tests that give the flag a value or a type, or bind its name.
    QUERY: ["pub has_cached_posts: bool,", "has_cached_posts: false,"],
    HYDRATOR: ["let has_cached_posts = cached_posts", "has_cached_posts,", "query.has_cached_posts = hydrated.has_cached_posts;"]}
ENTRY = re.compile(r'^-- (\S+)[^\n]*\n(?:rust|stage)_items? (\w+) r##"(.*?)"##$', re.M | re.S)


def compare(up, root=ROOT):
    """Problems found when comparing the embedded text and what Lean assumes around it with upstream."""
    problems = []

    def check(ok, text):
        if not ok:
            problems.append(text)

    pipe, lean = read(up / PIPE), read(root / "RouteProof/Wiring.lean")
    embedded = {name: text for _, name, text in ENTRY.findall(lean)}
    try:
        check(f'def sourcesText : String := r##"{wiring(pipe)}"##\n' in lean, "the list of sources differs from upstream")
        check(embedded == {"cachedSource": method(read(up / CACHED), "Source", "CachedPostsSource", "source"),
                           "cachedUpdate": method(read(up / HYDRATOR), "QueryHydrator", "CachedPostsQueryHydrator", "update")},
              "CachedPostsSource or `update` differs from upstream")
    except ValueError as e:
        problems.append(str(e))
    for path in [root / "RetrievalRoutes.lean", root / "RouteProof/Reader.lean"]:
        check(not re.search(r"^\s*(read|stage|rust|selector)_items?\b", read(path), re.M), f"{path.name} embeds text")
    # `Activation.lean`. Which component a text belongs to is read here again for those that the theorems name.
    texts = {name: (path, text) for path, name, text in ENTRY.findall(read(root / "Activation.lean"))}
    for name, (path, text) in texts.items():
        path = path.rstrip(",")
        whole = read(up / path) if (up / path).exists() else ""
        parts = re.findall(r"^param!\(.*?\);\n", text, re.S | re.M) if name == "readParams" else [text]
        check(parts and all(whole.count(p) == 1 or (p in whole and "default" in name) for p in parts), f"{name} is not in {path}")
    owners = {**{n: ("Source", f"{SOURCES}{f}.rs") for n, f in FILES.items()}, "CachedPostsSource": ("Source", CACHED),
              "CachedPostsQueryHydrator": ("QueryHydrator", HYDRATOR), "RedisPostCandidateCacheSideEffect": ("SideEffect", WRITER),
              **{n: ("Source", f"{SOURCES}{f}.rs") for n, f in {"AdsSource": "ads_source", "WhoToFollowSource": "who_to_follow_source",
                 "PromptsSource": "prompts_source", "PushToHomeSource": "push_to_home_source", "FeedSurveySource": "feed_survey_source"}.items()}}
    for name, (trait, path) in owners.items():
        try:
            check(texts[name][1] == method(read(up / path), trait, name, "enable"), f"`enable` of {name} differs from upstream")
        except (ValueError, KeyError) as e:
            problems.append(f"{name}: {e}")
    for path, once in ONCE.items():
        text = read(up / path)
        problems += [f"{path}: {t.strip()[:70]!r} occurs {text.count(t)} times" for t in once if text.count(t) != 1]
    # The list goes from the text above to `sources()` unchanged. Only `query_hydrators` touch the query before it.
    body = published(pipe)
    uses = [" ".join(line.split()) for line in body.splitlines() if re.search(r"(?<!crate::)\bsources\b(?!::)", line)]
    check(uses == ["sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>>,",
                   "let sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>> = vec![", "sources,",
                   "fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, PostCandidate>>] {", "&self.sources"],
          f"the pipeline uses its list of sources in another way: {uses}")
    check("fn dependent_query_hydrators" not in body, "the Phoenix pipeline has dependent query hydrators")
    check(re.search(r"#\[derive\([^)]*\bDefault\b[^)]*\)\]\s*pub struct ScoredPostsQuery\b", parsed(read(up / QUERY)).mask),
          "the default of the query is not derived")
    parent = read(up / PERF).splitlines()[0] if (up / PERF).exists() else ""
    module = "".join(read(p) for p in (up / MIXER).rglob("*.rs") if p.name in ("mod.rs", "lib.rs", "main.rs", "phoenix_candidate_pipeline.rs"))
    test_only = parent == "#![cfg(test)]" or re.search(r"#\[cfg\(test\)\]\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\(\w+\))? )?mod performance_tests;", module)
    check(test_only, "performance_tests.rs is not only for tests")
    # Every place outside tests that starts the pipeline, a stage of it or a source, or builds the cached source.
    calls, built = {}, []
    for path in sorted([*(up / MIXER).rglob("*.rs"), *(up / CRATE).rglob("*.rs")]):
        name = path.relative_to(up).as_posix()
        text = read(path)
        if name == PERF or not re.search(r"execute|fetch_candidates|CachedPostsSource|phoenix_candidate_pipeline|\.source\(", text):
            continue
        code = published(text)
        for m in re.finditer(r"\bexecute_(?:stages|instrumented)\s*\(|\bfetch_candidates\s*\(|\bphoenix_candidate_pipeline\s*\.\s*\w+|\bs(?:elf)?\.(?:source|run)\(\s*query\b", code):
            before = code[max(0, m.start() - 4):m.start()]
            if not before.endswith("fn "):
                calls.setdefault(name, []).append(" ".join(m[0].split()))
        built += [name] * len(re.findall(r"(?<!struct )(?<!for )\bCachedPostsSource\b(?!;)", re.sub(r"\buse [^;]*;", "", code)))
    check(calls == CALLS, f"the pipeline or a source is started elsewhere: {calls}")
    check(built == [PIPE], f"CachedPostsSource is used in {built}")
    # No source of the pipeline replaces `run`, which calls `source` once.
    for name, (trait, path) in owners.items():
        text = read(up / path)
        at = re.search(rf"\bimpl\s+Source<[^{{]*?>\s+for\s+{name}\s*{{", parsed(text).mask)
        if trait == "Source" and at:
            body = parsed(text).mask[at.end():inventory.close(parsed(text).mask, at.end() - 1)]
            check(set(re.findall(r"\bfn (\w+)", body)) == {"enable", "source"}, f"{name} replaces a method of Source")
    writes, hydrators, whole = {}, [], []
    for path in sorted((up / MIXER).rglob("*.rs")):
        name = path.relative_to(up).as_posix()
        if name == PERF:
            continue
        text = read(path)
        if not re.search(r"has_cached_posts|CachedPostsQueryHydrator|&mut ScoredPostsQuery|\*\s*query\s*=", text):
            continue
        code = published(text)
        for m in re.finditer(r"[^\n]*(?:\bhas_cached_posts\s*(?:=(?!=)|:|[-+*/|&^]=)|(?<!\.)\bhas_cached_posts\s*[,}]|&mut\s[\w.]*has_cached_posts)[^\n]*", code):
            writes.setdefault(name, []).append(m[0].strip())
        hydrators += [name] * len(re.findall(r"\bCachedPostsQueryHydrator\s*\{\s*\w+", re.sub(r"\b(struct|for)\s+CachedPostsQueryHydrator", "", code)))
        whole += [name for _ in re.finditer(r"\*\s*query\s*=(?!=)|mem::\w+\(\s*(?:&mut\s+\*?)?query\b", code)]
        # An `update` may only touch the fields of the query, one by one.
        for m in re.finditer(r"\bfn update\(\s*&self,\s*query: &mut ScoredPostsQuery,[^{]*\{", code):
            # One hydrator passes the query on to the `update` of another, which is read here too.
            inside = code[m.end():inventory.close(code, m.end() - 1)].replace("self.inner.update(query, hydrated);", "")
            whole += [name for _ in re.finditer(r"\bquery\b(?!\s*\.\s*\w)", inside)]
    check(writes == WRITES, f"the flag is written elsewhere: {writes}")
    check(hydrators == [PIPE], f"the cache hydrator is built in {hydrators}")
    check(not whole, f"the query is replaced as a whole in {whole}")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be noticed. Returns how many there were."""
    root, src = tmp / "repo", tmp / "upstream"
    (root / "RouteProof").mkdir(parents=True)
    for name in ("RetrievalRoutes", "Activation", "RouteProof/Reader", "RouteProof/Wiring"):
        shutil.copy(ROOT / f"{name}.lean", root / f"{name}.lean")
    for folder in (CRATE, MIXER):
        shutil.copytree(up / folder, src / folder, ignore=lambda d, names: [n for n in names if (Path(d) / n).is_file() and not n.endswith(".rs")])
    need(not (problems := compare(src, root)), "\n".join(problems))
    thunder, quote = SOURCES + "thunder_source.rs", '    fn enable(&self, query: &ScoredPostsQuery) -> bool {\n        !query.has_cached_posts\n'
    muted = MIXER + "query_hydrators/muted_user_ids_query_hydrator.rs"
    head = re.search(r"fn update\(&self, query: &mut ScoredPostsQuery, \w+: ScoredPostsQuery\) \{\n", read(src / muted))[0]
    end = "            sid_source,\n            cached_posts_source,\n        ];\n"
    access = ONCE[PIPE][0]
    changes = [
        (root / "RouteProof/Wiring.lean", "            thunder_source,\n", "            thunder_sourcE,\n"),
        (root / "RouteProof/Wiring.lean", "Ok(query.cached_posts.clone())\n", "Ok(query.cached_posts.clonE())\n"),
        (root / "RouteProof/Wiring.lean", "        query.cached_posts = hydrated.cached_posts;\n", ""),
        (root / "RouteProof/Reader.lean", "namespace RouteProof\n", 'namespace RouteProof\nrust_item f r##"fn f() {}"##\n'),
        (root / "Activation.lean", f'rust_item ThunderSource r##"{quote}', 'rust_item ThunderSource r##"' + quote.replace("!", "!!!")),
        (src / PIPE, end, end + "        let sources = reorder(sources);\n"),
        (src / PIPE, end, end.replace("];", "extra_source, ];")),
        (src / PIPE, "Box::new(CachedPostsSource)", "Box::new(ThunderSource)"),
        (src / PIPE, access, access.replace("&self.sources", "&self.sources[1..]")),
        (src / PIPE, access, access + "    fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {\n        &self.query_hydrators\n    }\n"),
        (src / CACHED, "Ok(query.cached_posts.clone())", "Ok(vec![])"),
        (src / thunder, quote, quote.replace("!query.has_cached_posts", "true")),
        (src / HYDRATOR, "THRESHOLD: usize = 500", "THRESHOLD: usize = 50"),
        (src / HYDRATOR, "from_millis(300)", "from_millis(3000)"),
        (src / HYDRATOR, "        query.has_cached_posts = hydrated.has_cached_posts;\n", ""),
        (src / WRITER, "REDIS_TTL_SECONDS: u64 = 180;", "REDIS_TTL_SECONDS: u64 = 18000;"),
        (src / WRITER, "is_prod() && !query.has_cached_posts", "is_prod()"),
        (src / QUERY, "            has_cached_posts: false,\n", "            has_cached_posts: true,\n"),
        *((src / muted, head, head + line) for line in ("        query.has_cached_posts = true;\n", "        *query = ScoredPostsQuery::default();\n",
          "        replace(query);\n", "        std::mem::take(query);\n", "        set(&mut query.has_cached_posts);\n")),
        (src / PARAMS, declaration(read(src / PARAMS), "EnableCachedPosts"), declaration(read(src / PARAMS), "EnableCachedPosts").replace("true", "false")),
        (src / CRATE / "candidate_pipeline.rs", ONCE[CRATE + "candidate_pipeline.rs"][0], ONCE[CRATE + "candidate_pipeline.rs"][0].replace("&[]", "self.query_hydrators()")),
    ]
    execute = "        self.execute_stages(query).await\n"
    attempt = "            self.phoenix_candidate_pipeline.execute_traced(query).await;\n"
    fetch = "        let candidates = self.fetch_candidates(&hydrated_query).await;\n"
    phoenix = "            phoenix_source,\n"
    changes += [
        # A second attempt: in a wrapper, in the server, in the runner, in `Source::run`, in one source.
        (src / CRATE / "candidate_pipeline.rs", execute, "        let first = self.execute_stages(query.clone()).await;\n        if first.selected_candidates.is_empty() {\n    " + execute + "        } else { first }\n"),
        (src / SERVER, attempt, attempt + "        let (pipeline_result, pipeline_trace) =\n" + attempt.replace("query", "pipeline_result.query.as_ref().clone()")),
        (src / CRATE / "candidate_pipeline.rs", fetch, fetch + fetch),
        (src / CRATE / "source.rs", "        match self.source(query).await {\n", "        let _ = self.source(query).await;\n        match self.source(query).await {\n"),
        (src / thunder, quote, "    async fn run(&self, query: &ScoredPostsQuery, _: PipelineStage) -> Result<Vec<PostCandidate>, String> {\n        Ok(query.cached_posts.clone())\n    }\n\n" + quote),
        # The cached posts in another pipeline, and a source of the list that is wrapped or given twice.
        (src / FOR_YOU, "            Box::new(PushToHomeSource", "            Box::new(CachedPostsSource),\n            Box::new(PushToHomeSource"),
        (src / PIPE, phoenix, "            Box::new(AlwaysOn(phoenix_source)),\n"), (src / PIPE, phoenix, phoenix + phoenix),
    ]
    for path, old, new in changes:
        before = read(path)
        need(old != new and before.count(old) == 1, f"cannot alter {path.name}: {old[:70]!r} occurs {before.count(old)} times")
        path.write_bytes(before.replace(old, new).encode())
        need(compare(src, root), f"a change to {path.name} is not noticed: {old[:70]!r} -> {new[:90]!r}")
        path.write_bytes(before.encode())
    return len(changes)


# --- Requests ---------------------------------------------------------------------

LATE = 301
KINDS = ["down", "bad zstd", "bad json", "empty", "posts"]


def requests(count, seed):
    """Numbers per request: kind of answer, latency in ms, usable posts, posts only for the carousel, topics, seven facts
    (in-network only, carousel eligible, hidden, bottom, For You, signals, kill switch), refresh, `join_all` backwards,
    then the switches that are not at their published default."""
    out = []
    plain = [0, 0, 0, 0, 1, 1, 0]
    # The cache alone: every answer, just in time and too late, on both sides of the limit.
    for kind, late, posts, carousel in itertools.product(range(5), (0, 299, LATE), (0, 1, 499, 500, 501), (0, 30)):
        if kind == 4 or (posts, carousel) == (500, 0):
            out.append([kind, late, posts, carousel, 0, *plain, 0, 0])
    # Every switch and every pair of them, each with and without a cache that can be used, and an explicit refresh.
    for some in itertools.chain(itertools.combinations(range(len(SWITCHES)), 1), itertools.combinations(range(len(SWITCHES)), 2)):
        out += [[4, 0, posts, 0, 0, 0, 1, 0, 0, 1, 1, 0, refresh, 0, *some] for posts in (0, 500) for refresh in (0, 1)]
    r = random.Random(seed)
    while len(out) < count:
        facts = [int(r.random() < p) for p in (.25, .7, .2, .2, .8, .6, .3)]
        out.append([r.choice([4, 4, 4, r.randrange(5)]), r.choice([0, 0, 0, 299, LATE]), r.choice([0, 3, 499, 500, 505]), r.choice([0, 0, 1, 30]),
                    r.choice([0, 0, 1, 6, 7]), *facts, r.randrange(2), r.randrange(2), *(i for i in range(len(SWITCHES)) if r.random() < .4)])
    return out


# --- Compiled Rust ----------------------------------------------------------------

PARAM_STUB = r'''
pub trait Param { const NAME: &'static str; const DEFAULT: bool; }
/// The switches in the set have the opposite of their published default.
#[derive(Clone, Default)] pub struct Params(pub std::collections::HashSet<String>);
impl Params { pub fn get<P: Param>(&self, _: P) -> bool { P::DEFAULT != self.0.contains(P::NAME) } }
#[macro_export] macro_rules! param { ($n:ident, bool, $k:literal, $d:expr $(,)?) => { #[derive(Clone, Copy)] pub struct $n;
    impl xai_feature_switches::Param for $n { const NAME: &'static str = stringify!($n); const DEFAULT: bool = $d; } }; }
'''
CLOCK = r'''
thread_local! { pub static LATENCY: std::cell::Cell<u64> = const { std::cell::Cell::new(0) }; }
pub mod time { pub struct Elapsed;
    /// The answer comes after LATENCY ms.
    pub async fn timeout<F: std::future::Future>(limit: std::time::Duration, f: F) -> Result<F::Output, Elapsed> {
        if u128::from(super::LATENCY.get()) < limit.as_millis() { Ok(f.await) } else { Err(Elapsed) } } }
#[macro_export] macro_rules! join { ($a:expr, $b:expr) => {{ let a = $a.await; (a, $b.await) }}; }
'''
MAIN = r'''#![allow(warnings)]
extern crate self as xai_candidate_pipeline; extern crate self as zstd; extern crate self as serde_json;
pub const SPAN_LEVEL: tracing::Level = tracing::Level::INFO;
#[path = "@UP@candidate_pipeline.rs"] pub mod candidate_pipeline;
#[path = "@UP@filter.rs"] pub mod filter;
#[path = "@UP@hydrator.rs"] pub mod hydrator;
#[path = "@UP@pipeline_summary.rs"] pub mod pipeline_summary;
#[path = "@UP@query_hydrator.rs"] pub mod query_hydrator;
#[path = "@UP@scorer.rs"] pub mod scorer;
#[path = "@UP@selector.rs"] pub mod selector;
#[path = "@UP@side_effect.rs"] pub mod side_effect;
#[path = "@UP@source.rs"] pub mod source;
#[path = "@UP@util.rs"] pub mod util;
#[path = "@HYDRATOR@"] pub mod cached_posts_query_hydrator;
#[path = "@CACHED@"] pub mod cached_posts_source;
use candidate_pipeline::*; use filter::*; use hydrator::*; use query_hydrator::*; use scorer::*; use selector::*; use side_effect::*; use source::*;
use cached_posts_query_hydrator::CachedPostsQueryHydrator; use cached_posts_source::CachedPostsSource;
use models::{candidate::PostCandidate, query::*};
use std::{cell::{Cell, RefCell}, collections::HashMap, io::Read, sync::Arc};
pub mod params { use xai_feature_switches::param; @PARAMS@ }
pub mod models {
    pub mod candidate { #[derive(Clone, Default)] pub struct PostCandidate { pub tweet_id: u64, pub carousel_only: bool,
        pub weighted_score: Option<f64>, pub prediction_request_id: Option<u64> } }
    pub mod query { use super::candidate::PostCandidate;
        #[derive(Clone, Copy, Default, PartialEq, Eq)] @REQUEST_TYPE@
        #[derive(Clone, Default)] pub struct ScoredPostsQuery { pub params: xai_feature_switches::Params, pub decider: Option<std::sync::Arc<xai_decider::Decider>>,
            pub user_id: u64, pub topic_ids: Vec<i64>, pub in_network_only: bool, pub exclude_videos: bool, pub request_type: RequestType, pub request_context: String,
            pub video_carousel_eligible: bool, pub video_carousel_hidden: bool, pub is_bottom_request: bool,
            pub explicit_engagement_signals: Option<std::collections::HashMap<u8, Vec<u64>>>, pub implicit_engagement_signals: Option<std::collections::HashMap<u8, Vec<u64>>>,
            pub cached_posts: Vec<PostCandidate>, pub has_cached_posts: bool, pub rescore_cached_posts: bool, pub cached_critic_blob: Option<Vec<u8>> }
        impl ScoredPostsQuery { @TOPIC@ @BULK@ } } }
pub mod scorers { pub mod phoenix_scorer { pub fn record_ranker_vm_rank(_: &str) {} } }
pub mod side_effects { pub mod redis_post_candidate_cache_side_effect { pub fn cached_critic_key(k: &str) -> String { format!("critic {k}") }
    pub fn unpack_cached_critic_entry(_: &[u8]) -> Option<(u64, Vec<u8>)> { Some((7, vec![1])) } } }
pub mod component_library {
    pub mod clients { pub mod redis_client { #[tonic::async_trait] pub trait RedisClient: Send + Sync { async fn get(&self, key: String) -> Result<Vec<u8>, String>; }
        pub fn cached_posts_key(user: u64, topics: &[i64], in_network_only: bool, exclude_videos: bool) -> String { format!("{user} {topics:?} {in_network_only} {exclude_videos}") } } }
    pub mod utils { pub mod client_utils { pub enum RequestContext { PullToRefresh, ManualRefresh, Launch }
        impl RequestContext { pub fn parse(s: &str) -> Self { match s { "ptr" => Self::PullToRefresh, "manual" => Self::ManualRefresh, _ => Self::Launch } } } } } }
impl PipelineQuery for ScoredPostsQuery { fn params(&self) -> &xai_feature_switches::Params { &self.params } fn decider(&self) -> Option<&xai_decider::Decider> { self.decider.as_deref() } }
thread_local! { static CACHE: Cell<(u64, u64, u64)> = const { Cell::new((0, 0, 0)) }; static STARTED: RefCell<Vec<&'static str>> = const { RefCell::new(vec![]) }; }
struct Redis;
#[tonic::async_trait] impl component_library::clients::redis_client::RedisClient for Redis {
    async fn get(&self, key: String) -> Result<Vec<u8>, String> { let (kind, _, _) = CACHE.get();
        if key.starts_with("critic") { return Ok(vec![1]); }
        match kind { 0 => Err("down".into()), 3 => Ok(vec![]), k => Ok(vec![k as u8]) } } }
pub fn decode_all(b: &[u8]) -> Result<Vec<u8>, String> { if b[0] == 1 { Err("zstd".into()) } else { Ok(b.to_vec()) } }
pub fn from_slice(b: &[u8]) -> Result<Vec<PostCandidate>, String> { if b[0] == 2 { return Err("json".into()); } let (_, posts, carousel) = CACHE.get();
    Ok((0..posts).map(|i| (i, false)).chain((0..carousel).map(|i| (1000 + i, true))).map(|(tweet_id, carousel_only)|
        PostCandidate { tweet_id, carousel_only, weighted_score: Some(1.0), prediction_request_id: Some(7) }).collect()) }
pub mod helpers { use crate::{models::query::*, params::*}; @SID_ENABLED@ @SIGNALS@ @KILL@
    pub mod video_carousel { use super::*; @CAROUSEL@ } }
/// The nine sources that retrieve. Each `enable` is X's. The fields are those that the list of sources fills in.
macro_rules! fresh { ($t:ident, $n:literal, [$($f:ident),*], $($enable:tt)*) => {
    pub struct $t { $(pub $f: Arc<()>),* }
    #[tonic::async_trait] impl Source<ScoredPostsQuery, PostCandidate> for $t { $($enable)*
        async fn source(&self, _: &ScoredPostsQuery) -> Result<Vec<PostCandidate>, String> {
            if stringify!($t) == "TweetMixerSource" { return Err("down".into()); } Ok(vec![PostCandidate { tweet_id: 2000 + $n, ..Default::default() }]) } } } }
mod fresh { use crate::{helpers::*, models::{candidate::PostCandidate, query::*}, params::*, source::Source}; use std::sync::Arc; @FRESH@
    impl SimclustersSource { pub fn new(a: Arc<()>, b: Arc<()>, c: Arc<()>) -> Self { Self { a, b, c } } }
    impl SidSource { pub fn new(a: Arc<()>, b: Arc<()>) -> Self { Self { a, b } } }
    pub struct CoreDataCandidateHydrator; impl CoreDataCandidateHydrator { pub async fn new(_: Arc<()>) -> Arc<()> { Arc::new(()) } } }
async fn wired() -> Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>> { use fresh::*; let a = Arc::new(());
    let (phoenix_retrieval_client, popular_posts, thunder_client, thunder_capi_client, tweet_mixer_client, tes_client, simclusters_ann_client, simclusters_ann_cache_client, sid_retrieval_client) =
        (a.clone(), a.clone(), a.clone(), a.clone(), a.clone(), a.clone(), a.clone(), a.clone(), a);
@WIRING@
    sources }
/// Notes that the source was started.
struct Noted(Box<dyn Source<ScoredPostsQuery, PostCandidate>>);
#[tonic::async_trait] impl Source<ScoredPostsQuery, PostCandidate> for Noted {
    fn enable(&self, q: &ScoredPostsQuery) -> bool { self.0.enable(q) }
    async fn source(&self, q: &ScoredPostsQuery) -> Result<Vec<PostCandidate>, String> { STARTED.with(|s| s.borrow_mut().push(self.0.name())); self.0.source(q).await } }
struct Off; impl Selector<ScoredPostsQuery, PostCandidate> for Off { fn enable(&self, _: &ScoredPostsQuery) -> bool { false }
    fn select(&self, _: &ScoredPostsQuery, _: Vec<PostCandidate>) -> SelectResult<PostCandidate> { unreachable!() } fn score(&self, _: &PostCandidate) -> f64 { 0.0 } }
struct Pipe { query: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>>, sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>>, selector: Off }
impl CandidatePipeline<ScoredPostsQuery, PostCandidate> for Pipe {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] { &self.query }
    fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, PostCandidate>>] { &self.sources }
    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] { &[] }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] { &[] }
    fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &[] }
    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &[] }
    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>] { &[] }
    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, PostCandidate> { &self.selector }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, PostCandidate>>>> { Arc::new(vec![]) }
    fn result_size(&self) -> usize { 35 } }
fn main() {
    let sources = tokio::once(wired()).unwrap().into_iter().map(|s| Box::new(Noted(s)) as Box<dyn Source<_, _>>).collect();
    let pipe = Pipe { query: vec![Box::new(CachedPostsQueryHydrator { redis_client: Arc::new(Redis) })], sources, selector: Off };
    let switches = [@SWITCHES@];
    let mut text = String::new(); std::io::stdin().read_to_string(&mut text).unwrap();
    for (row, line) in text.lines().enumerate() { let n: Vec<u64> = line.split(' ').map(|x| x.parse().unwrap()).collect(); let on = |i: usize| n[i] == 1;
        CACHE.set((n[0], n[2], n[3])); tokio::LATENCY.set(n[1]); tokio::REVERSED.set(on(13)); STARTED.with(|s| s.borrow_mut().clear());
        let signals = |yes: bool| Some(HashMap::from([(0, vec![]), (1, if yes { vec![5] } else { vec![] })]));
        // The same fact in different forms.
        let (explicit, implicit) = match (on(10), row % 3) { (true, 0) => (signals(true), None), (true, 1) => (None, signals(true)), (true, _) => (signals(false), signals(true)),
            (false, 0) => (None, None), (false, 1) => (signals(false), None), (false, _) => (Some(HashMap::new()), signals(false)) };
        let decider = match (on(11), row % 2) { (false, 0) => None, (yes, _) => Some(Arc::new(xai_decider::Decider(yes))) };
        let request_context = match (on(12), row % 2) { (false, _) => "launch", (true, 0) => "ptr", _ => "manual" }.to_string();
        let request_type = if on(9) { RequestType::ForYou } else { [RequestType::RankedFollowing, RequestType::Following, RequestType::ScoredPosts, RequestType::PhoenixScores][row % 4] };
        let query = ScoredPostsQuery { user_id: 3, topic_ids: (0..n[4] as i64).collect(), in_network_only: on(5), video_carousel_eligible: on(6), video_carousel_hidden: on(7),
            is_bottom_request: on(8), request_type, request_context, decider, explicit_engagement_signals: explicit, implicit_engagement_signals: implicit,
            params: xai_feature_switches::Params(n[14..].iter().map(|i| switches[*i as usize].to_string()).collect()), ..Default::default() };
        let r = tokio::once(pipe.execute_stages(query)).expect("the request waits");
        let mut started = STARTED.with(|s| s.borrow().clone()); if on(13) { started.reverse(); }
        let ids: Vec<_> = r.retrieved_candidates.iter().map(|c| c.tweet_id).collect();
        println!("{} {} [{}] {} {} {} {}", r.query.has_cached_posts, r.query.cached_posts.len(), started.join(" "), ids.len(), ids.first().unwrap_or(&0), ids.last().unwrap_or(&0), ids.iter().sum::<u64>()); }
}
'''
FIELDS = {"ThunderSource": "thunder_client, thunder_capi_client", "PopularPostsSource": "popular_posts", "TweetMixerSource": "tweet_mixer_client",
          "SimclustersSource": "a, b, c", "SidSource": "a, b"}
# File, text in it, replacement. Each changes a route.
EDITS = [
    (SOURCES + "thunder_source.rs", "        !query.has_cached_posts\n", "        true\n"),
    (SOURCES + "popular_posts_source.rs", "        !query.has_cached_posts\n            && ", "        "),
    (SOURCES + "phoenix_topics_source.rs", "            && !query.has_cached_posts\n", ""),
    (MOE, "            && !query.has_cached_posts\n", ""),
    (CACHED, "        query.has_cached_posts\n", "        !query.cached_posts.is_empty()\n"),
    (HYDRATOR, "            >= MIN_CACHED_POSTS_THRESHOLD", "            > MIN_CACHED_POSTS_THRESHOLD"),
    (HYDRATOR, "            .filter(|post| !post.carousel_only)\n            .count()", "            .count()"),
    (HYDRATOR, "        query.has_cached_posts = hydrated.has_cached_posts;\n", ""),
    (HYDRATOR, "from_millis(300)", "from_millis(299)"),
    (HYDRATOR, "&& is_explicit_refresh(query)", ""),
    (CRATE + "candidate_pipeline.rs", "let sources: Vec<_> = all.iter().filter(|s| s.enable(query)).collect();", "let sources: Vec<_> = all.iter().collect();"),
]


def build_stubs(tmp):
    """The stand-ins of checks/StageRunner.py, with switches, a kill switch and a clock."""
    base = tmp / "stubs"
    base.mkdir()
    stubs = StageRunner.STUBS
    for old, new in [("#[derive(Clone, Default)] pub struct Params;", PARAM_STUB),
                     ("pub struct Decider;", "pub struct Decider(pub bool); impl Decider { pub fn enabled(&self, _: &str) -> bool { self.0 } }")]:
        need(stubs.count(old) == 1, f"checks/StageRunner.py has no {old!r}")
        stubs = stubs.replace(old, new)
    (base / "macros.rs").write_text(StageRunner.MACROS)
    (base / "stubs.rs").write_text(stubs + CLOCK)
    rustc = ["rustc", "--edition", "2024", "-A", "warnings"]
    run([*rustc, "--crate-type", "proc-macro", "macros.rs"], base)
    macros = next(p for p in base.iterdir() if p.name.startswith("libmacros") and p.suffix in (".so", ".dylib"))
    # A crate that is called `xai_feature_switches` inside itself and outside.
    (base / "stubs.rs").write_text((base / "stubs.rs").read_text().replace("\n", "\nextern crate self as xai_feature_switches;\n", 1))
    run([*rustc, "--crate-type", "rlib", "--extern", f"macros={macros}", "stubs.rs"], base)
    return base


def build(up, base, out, edit=None):
    """Compile the real files, with one edit or none."""
    src = up
    if edit:
        src = out / "up"
        for path in {CRATE + p.name for p in (up / CRATE).glob("*.rs")} | {HYDRATOR, CACHED, QUERY, PARAMS, PIPE, CAROUSEL, *(f"{SOURCES}{f}.rs" for f in FILES.values())}:
            (src / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(up / path, src / path)
        path, old, new = edit
        text = read(src / path)
        need(text.count(old) == 1, f"cannot edit {path}: {old!r} occurs {text.count(old)} times")
        (src / path).write_bytes(text.replace(old, new).encode())
    out.mkdir(exist_ok=True)
    text = lambda path: read(src / path)  # noqa: E731
    order = re.findall(r"^            (\w+),$", wiring(text(PIPE)).split("let sources: Vec<")[1], re.M)
    built = dict(re.findall(r"let (\w+) = Box::new\((\w+)", wiring(text(PIPE))))
    names = [built[x] for x in order]
    need(sorted(names) == sorted([*FILES, "CachedPostsSource"]), f"other sources: {names}")
    fresh = "\n".join(f"fresh!({n}, {names.index(n)}, [{FIELDS.get(n, 'phoenix_retrieval_client')}], {method(text(f'{SOURCES}{f}.rs'), 'Source', n, 'enable')});"
                      for n, f in FILES.items())
    parts = {
        "UP": (src / CRATE).as_posix() + "/", "HYDRATOR": (src / HYDRATOR).as_posix(), "CACHED": (src / CACHED).as_posix(),
        "PARAMS": "".join(declaration(text(PARAMS), s) for s in SWITCHES), "REQUEST_TYPE": item(text(QUERY), r"\bpub enum RequestType\b"),
        "TOPIC": item(text(QUERY), r"\bpub fn is_topic_request\b"), "BULK": item(text(QUERY), r"\bpub fn is_bulk_topic_request\b"),
        "SID_ENABLED": item(text(SID), r"\bpub fn sid_source_enabled\b"), "SIGNALS": item(text(SIMCLUSTERS), r"\bpub\(crate\) fn has_post_signals\b"),
        "KILL": item(text(MOE), r"\bpub const PHOENIX_MOE_SOURCE_KILL_SWITCH_DECIDER\b"),
        "CAROUSEL": item(text(CAROUSEL), r"\bpub\(crate\) fn is_enabled\b") + item(text(CAROUSEL), r"\bpub\(crate\) fn is_wanted\b"),
        "FRESH": fresh, "WIRING": wiring(text(PIPE)), "SWITCHES": ", ".join(f'"{s}"' for s in SWITCHES)}
    (out / "main.rs").write_text(re.sub(r"@([A-Z_]+)@", lambda m: parts[m[1]], MAIN))
    externs = [x for c in StageRunner.CRATES for x in ("--extern", f"{c}={base}/libstubs.rlib")]
    run(["rustc", "--edition", "2024", "-A", "warnings", "-L", base, *externs, "main.rs"], out)
    return out / "main"


# --- Lean -------------------------------------------------------------------------

DRIVER = r"""import RetrievalRoutes
open Activation RouteProof RetrievalRoutes StageProof StageRunner RunnerProof RunnerComposition

/-- One request. The facts are those of the compiled program. -/
structure Case where
  n : List Nat
  /-- The values of the switches. -/
  switches : List (String × V)
  posts : List Nat := []
  cached : Bool := false

def Case.is (q : Case) (i : Nat) : Bool := q.n.getD i 0 == 1
def Case.store (q : Case) : Store where
  field f := match f with
    | "has_cached_posts" => .ofBool q.cached
    | "topic_ids" => if q.n.getD 4 0 = 0 then .empty else .lit (.arr (.cons (.int 7 "") .nil))
    | "in_network_only" => .ofBool (q.is 5)
    | "video_carousel_eligible" => .ofBool (q.is 6)
    | "video_carousel_hidden" => .ofBool (q.is 7)
    | "is_bottom_request" => .ofBool (q.is 8)
    | _ => .other
  switch p := (q.switches.lookup p).getD .other

/-- What the texts ask apart from fields and switches: `len() > 6`, `== RequestType::ForYou`, the signals, the kill
switch and the kind of refresh. -/
def Case.rest (c : Component) (q : Case) (π : List Nat) : V :=
  let bulk := q.n.getD 4 0 > 6
  .ofBool <| match c.name with
  | "CachedPostsQueryHydrator" => q.is 12
  | "SimclustersSource" | "SidSource" => q.is 10
  | "PhoenixSource" | "PhoenixTopicsSource" => bulk
  | "PopularVideoSource" => q.is 9
  | "PhoenixMOESource" => if π = [0, 1, 0, 0] then q.is 11 else if π = [0, 0, 1, 1, 1, 0, 0, 0, 0, 0] then bulk else q.is 9
  | _ => false

def theReader : Reader Case Nat Component where
  cached := Case.cached
  store := Case.store
  flag _ := rfl
  rest c q _ π := q.rest c π

/-- What Redis answered. An answer after 300 ms counts as a failure. -/
def Case.read (q : Case) : CacheRead Nat :=
  if q.n.getD 1 0 ≥ 300 then .failed else match q.n.getD 0 0 with
  | 3 => .empty
  | 4 => .posts (List.range (q.n.getD 2 0) ++ (List.range (q.n.getD 3 0)).map (1000 + ·))
  | _ => .failed

def theHydrator : HydrationProof.QueryComp Case where
  enable q := theReader.enabled .CachedPostsQueryHydrator q [] == some true
  hydrate q := some (match q.read.result carouselOnly with
    | some (ps, b) => .ok { q with posts := ps, cached := b }
    | none => .error "redis")
  update q r := { q with posts := r.posts, cached := r.cached }

def theAnswers (c : Component) (q : Case) : Option (List Nat) :=
  if c.name = "CachedPostsSource" then some q.posts
  else if c.name = "TweetMixerSource" then none else some [2000 + wired.findIdx (·.name = c.name)]

def Case.show (q : Case) : String :=
  let crew : Crew Case Nat Component := { team := fun _ => { query := [theHydrator] }, sched := fun _ => { unstable := sortKeys } }
  match run (composed quiet (texts theReader theAnswers (q.is 13)) crew) Src.executeStages [.self, .query q] [] with
  | .ok (.struct "PipelineResult" [(_, .cands ids), _, _, (_, .arc (.query r))], []) t =>
    let started := t.flatMap fun e => match e with
      | ⟨.unit, "join_all", [.list vs]⟩ => vs.filterMap fun
        | .fut (.comp .source c) "run" _ => some c.name
        | _ => none
      | _ => []
    s!"{r.cached} {r.posts.length} [{" ".intercalate started}] {ids.length} {ids.head?.getD 0} {ids.getLast?.getD 0} {ids.foldl (· + ·) 0}"
  | _ => "no result"

def main (args : List String) : IO Unit := do
  let [path, names] := args | return
  let defaults := (names.splitOn ",").map fun p => (p, ((published p).map V.truth).getD false)
  for line in ((← IO.FS.readFile path).splitOn "\n").filter (· ≠ "") do
    let ns := (line.splitOn " ").map (·.toNat!)
    let switches := defaults.zipIdx.map fun ((p, b), i) => (p, V.ofBool (b != (ns.drop 14).contains i))
    IO.println (Case.show { n := ns.take 14, switches })
"""


def lean_run(lib, rows, k):
    path = lib / f"requests{k}"
    path.write_text(rows)
    return run(["lean", "--run", "Driver.lean", path, ",".join(SWITCHES)], lib, LEAN_PATH=str(lib)).splitlines()


# --- All of it --------------------------------------------------------------------

def routes(lines):
    """Checks on the compiled program alone. Returns how many requests took each route."""
    cached = fresh = 0
    for line in lines:
        flag, started = line.split()[0], line[line.index("[") + 1:line.index("]")].split()
        if flag == "true":
            need(started == ["CachedPostsSource"], f"a cached request started {started}")
            cached += 1
        else:
            need("ThunderSource" in started and "CachedPostsSource" not in started, f"a fresh request started {started}")
            fresh += 1
    return cached, fresh


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    began, up = time.time(), Path(sys.argv[1]).resolve()
    workers = min(4, os.cpu_count() or 1)
    with TemporaryDirectory() as folder, ThreadPoolExecutor(workers) as pool, ThreadPoolExecutor(2) as side:
        tmp = Path(folder)
        problems = compare(up) + RunnerComposition.compare(up)
        need(not problems, "\n".join(problems))
        noticed = side.submit(test_compare, up, tmp)
        cases = requests(4000, 7)
        lines = [" ".join(map(str, c)) + "\n" for c in cases]
        text = "".join(lines)

        def compiled():
            base = build_stubs(tmp)
            real = run([build(up, base, tmp / "real")], tmp, stdin=text).splitlines()
            edited = [pool.submit(lambda i, e: run([build(up, base, tmp / f"edit{i}", e)], tmp, stdin=text).splitlines(), i, e) for i, e in enumerate(EDITS)]
            return real, [e.result() for e in edited]

        rust = side.submit(compiled)
        lib = tmp / "lib"
        RunnerComposition.TOP = "RetrievalRoutes"
        RunnerComposition.compile_all(pool, lib)
        (lib / "Driver.lean").write_text(DRIVER)
        lean = [x for f in [pool.submit(lean_run, lib, "".join(lines[k::workers]), k) for k in range(workers)] for x in [f.result()]]
        lean = [lean[i % workers][i // workers] for i in range(len(lines))]
        real, edited = rust.result()
        need(len(real) == len(lean) == len(cases), "a request has no result")
        for case, a, b in zip(cases, real, lean):
            need(a == b, f"request {case}\n  Rust {a}\n  Lean {b}")
        cached, fresh = routes(real)
        began_all = {s for line in real for s in line[line.index("[") + 1:line.index("]")].split()}
        need(len(began_all) == 10 and min(cached, fresh) > 100, f"the requests are too much alike: {cached}, {fresh}, {began_all}")
        differ = [sum(a != b for a, b in zip(e, lean)) for e in edited]
        need(all(differ), f"an edit changes nothing: {differ}")
        print(f"The text equals upstream, and {noticed.result()} altered copies were noticed.")
        print(f"{len(cases)} requests: compiled Rust and Lean agree. {cached} took the cache route, {fresh} the fresh one, none both. All ten sources ran.")
        print(f"{len(EDITS)} edits of the Rust text change between {min(differ)} and {max(differ)} of the results.")
        print(f"{time.time() - began:.0f} s")


if __name__ == "__main__":
    main()
