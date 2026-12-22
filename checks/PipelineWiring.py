#!/usr/bin/env python3
"""Check PipelineWiring.lean against an upstream checkout.

    python3 -B checks/PipelineWiring.py /path/to/x-algorithm

1. The embedded constructors, `impl CandidatePipeline` blocks, defaults and constants must equal upstream byte for
   byte. What the theorems take from the text around them must hold: every way to build a pipeline goes through the
   embedded constructor and hands its clients over in order, each name in it means the type whose `enable`
   Activation.lean has, in the folder and file of the import, each limit matches its local or imported constant, and server.rs
   builds each pipeline once and nests them as the theorems say. The fields and switches that WiringProof.Works.Typed
   takes to be Boolean must be declared `bool`, and no embedded condition may name a cell of the query that components
   share. Each of a list of altered copies must be noticed.
2. X's `candidate_pipeline.rs` is compiled unchanged, with the unchanged constructor and `impl` of all six pipelines.
   Components and clients are stand-ins that remember how they were made. What the compiled getters return must be
   what Lean read from the text: each component in order, with what it was made from, the limit and the hooks.
   Inventory/pipelines.json must have the same components in the same stages and order, with the same conditions, and
   for each pipeline the name in its getter with a value that gives the compiled limit, which is also the one in the
   theorem `limits`. Inventory/inventory.py must find what `rustc` finds when names are local, imported, renamed,
   qualified or hidden, and must refuse a name whose meaning is unclear. Each altered copy must be noticed.
3. The same pipelines then handle requests through `execute`. Lean decides from the published text which components
   are on, before and after cached posts are found, and computes the response of `Works.pipeline`. The response and
   the side effects that start must agree.
4. Edits of the published text: other order, lists, constructors, limits and hooks. Compiled Rust must change, and
   Lean must read exactly the same change. Edits that change nothing must change nothing in both.
5. Edits that Rust accepts and Lean does not follow. Lean must refuse them.
6. A forged proof that an altered constructor parses to the published tree, or that another `impl` gives the published
   wiring, must fail when the kernel replays it.

The theorems are not checked here. VerifyAll.py compiles every module, replays it through the kernel and reads its axioms.
This script compiles the same definitions with their proofs left out, because it only runs them. Standard library
only, plus `lean`, `leanchecker` and `rustc`. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import shutil
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import RunnerComposition  # noqa: E402
import StageRunner  # noqa: E402
from RunnerComposition import need, read, run  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "Inventory"))
from inventory import Rust, Source  # noqa: E402
RUNNER = "candidate-pipeline/candidate_pipeline.rs"
CONFIG = "home-mixer/params/config.rs"
PARAMS = "home-mixer/params/mod.rs"
SERVER = "home-mixer/server.rs"
QUERY = "home-mixer/models/query.rs"
SWITCHES = "home-mixer/params/param.rs"
HYDRATOR = "candidate-pipeline/hydrator.rs"
SCORED = "home-mixer/scored_posts_server.rs"
HOME = "home-mixer/candidate_pipeline/"
# Lean name: type, file, how its constructor starts.
PIPES = {
    "forYou": ("ForYouCandidatePipeline", "for_you_candidate_pipeline.rs", "    fn build("),
    "phoenix": ("PhoenixCandidatePipeline", "phoenix_candidate_pipeline.rs", "    pub(crate) async fn build_with_clients("),
    "rankedFollowing": ("RankedFollowingCandidatePipeline", "ranked_following_candidate_pipeline.rs", "    fn build("),
    "following": ("FollowingCandidatePipeline", "following_candidate_pipeline.rs", "    fn build("),
    "reverseChron": ("ReverseChronPostsPipeline", "reverse_chron_posts_pipeline.rs", "    async fn build("),
    "phoenixScores": ("PhoenixScoresPipeline", "phoenix_scores_pipeline.rs", "    pub(crate) async fn build_with_clients("),
}
DEFAULTS = {"dependentDefault": "dependent_query_hydrators", "spawnedDefault": "spawned_hydrators",
            "sizeForDefault": "result_size_for", "finalizeDefault": "finalize", "retainDefault": "retain_retrieved_candidates"}
LIMITS = ["RESULT_SIZE", "FEED_MODULE_SLOTS", "MAX_JETFUEL_FRAMES_PER_RESPONSE", "FOR_YOU_MAX_RESULT_SIZE",
          "RANKED_FOLLOWING_MAX_RESULT_SIZE", "FOLLOWING_MAX_RESULT_SIZE", "FOLLOWING_ADS_TOP_K",
          "FOLLOWING_POST_FETCH_SIZE", "FOLLOWING_PIPELINE_RESULT_SIZE"]
# Text that must occur exactly once in the file, besides its tests.
AROUND = {
    RUNNER: ["pub trait CandidatePipeline<Q, C>: Send + Sync\n",
             "pub type SharedHydrators<Q, C> = Arc<Vec<Box<dyn Hydrator<Q, C>>>>;\n",
             "    fn result_size(&self) -> usize;\n"],
    PARAMS: ["pub use config::*;\n", "pub use param::*;\n"],
    # A component that implements one of the other two hydrator traits is on when that `enable` says so.
    HYDRATOR: ["        TwoPhaseHydrator::enable(self, query)\n", "        CachedHydrator::enable(self, query)\n"],
    # Phoenix once, one server around it, and that server in both outer pipelines that have `ScoredPostsSource`.
    SERVER: ["                    PhoenixCandidatePipeline::prod(\n", "                    PhoenixScoresPipeline::prod(\n",
             "        let scored_posts = Arc::new(ScoredPostsServer::new(\n            query_builder.clone(),\n"
             "            phoenix_candidate_pipeline,\n        ));\n",
             "            ForYouCandidatePipeline::new(\n                Arc::clone(&scored_posts),\n",
             "            RankedFollowingCandidatePipeline::new(Arc::clone(&scored_posts), &datacenter),\n",
             "            FollowingCandidatePipeline::new(&datacenter, xai_vf_client, vf_safety_labels_client),\n"],
    # The source inside For You: skipped for test users, and otherwise one run of Phoenix on the given query.
    SCORED: ["        query: ScoredPostsQuery,\n    ) -> Result<PipelineOutput, Status> {\n"
             "        if params::TEST_USER_IDS.contains(&query.user_id) {\n            return Ok(PipelineOutput {\n"
             "                scored_posts: vec![],\n                video_carousel: None,\n",
             "        Self {\n            phoenix_candidate_pipeline,\n            query_builder,\n        }\n",
             "            self.phoenix_candidate_pipeline.execute_traced(query).await;\n"],
    "home-mixer/sources/scored_posts_source.rs": [
        "    pub scored_posts_server: Arc<ScoredPostsServer>,\n",
        "            .scored_posts_server\n            .run_pipeline(query.clone())\n            .await\n",
        "        Ok(posts.chain(video_carousel).collect())\n"],
    "home-mixer/sources/reverse_chron_posts_source.rs": [
        "        Self { pipeline }\n", "        let result = self.pipeline.execute(query.clone()).await;\n"],
    "home-mixer/for_you_server.rs": ["        let (result, trace) = self.pipeline.execute_traced(query).await;\n"],
}
# A production call that hands over something else than the variable of that name: (pipeline, argument, parameter).
RENAMED = {("PhoenixCandidatePipeline", "flock_socialgraph_client", "socialgraph_client"),
           ("PhoenixCandidatePipeline", "ProdSidRetrievalClient::new(vm_ranker_xds) as Arc<dyn SidRetrievalClient>", "sid_retrieval_client"),
           ("FollowingCandidatePipeline", "Arc::new(reverse_chron_pipeline)", "reverse_chron_pipeline")}
STAGES = """query_hydrators dependent_query_hydrators sources hydrators filters scorers selector post_selection_hydrators
post_selection_filters side_effects""".split()
FOLDERS = {"query_hydrators": "query_hydrators", "dependent_query_hydrators": "query_hydrators", "sources": "sources",
           "hydrators": "candidate_hydrators", "filters": "filters", "scorers": "scorers", "selector": "selectors",
           "post_selection_hydrators": "candidate_hydrators", "post_selection_filters": "filters", "side_effects": "side_effects"}


# --- Source text ------------------------------------------------------------------

def cut(text, first, end="\n    }\n"):
    """The item that starts with `first` at the start of a line, up to `end`."""
    hits = [m.start() for m in re.finditer("^" + re.escape(first), text, re.M)]
    if len(hits) != 1:
        raise ValueError(f"{first.strip()!r} occurs {len(hits)} times")
    return text[hits[0]:text.index(end, hits[0]) + len(end) - 1]


def upstream_items(up):
    """{Lean name: text} of everything that WiringProof/Source.lean embeds, in its order."""
    out = {}
    for name, (_, file, first) in PIPES.items():
        text = read(up / HOME / file)
        out[name + "Build"] = cut(text, first)
        out[name + "Impl"] = cut(text, "impl CandidatePipeline<", "\n}\n")
    text = read(up / RUNNER)
    for name, fn in DEFAULTS.items():
        out[name] = cut(text, f"    fn {fn}(&self", "{}\n" if fn == "finalize" else "\n    }\n")
    text = read(up / CONFIG)
    out |= {name: cut(text, f"pub const {name}:", ";\n") for name in LIMITS}
    out["phoenixScoresSize"] = cut(read(up / HOME / PIPES["phoenixScores"][1]), "const RESULT_SIZE:", ";\n")
    return out


def group(text, at):
    """The bracketed text that opens at `at`, without the brackets, and where it ends."""
    depth = 0
    for i in range(at, len(text)):
        depth += (text[i] in "([{") - (text[i] in ")]}")
        if depth == 0:
            return text[at + 1:i], i + 1
    raise ValueError("unbalanced")


def split(text):
    """Parts between top-level commas. `<` and `>` count as brackets in types only, so not here."""
    parts, depth, now = [], 0, ""
    for c in text:
        depth += (c in "([{") - (c in ")]}")
        if c == "," and depth == 0:
            parts, now = [*parts, now], ""
        else:
            now += c
    return [" ".join(p.split()) for p in [*parts, now] if p.strip()]


def parameters(build):
    """[(name, type)] of a constructor."""
    text, _ = group(build, build.index("(", build.index("fn ")))
    # A comma inside `<..>` separates type arguments.
    parts, now = [], ""
    for p in split(text):
        now += p
        if now.count("<") == now.count(">"):
            parts, now = [*parts, now], ""
        else:
            now += ", "
    return [tuple(p.split(": ", 1)) for p in parts]


def imports(text):
    """{name: path} of the `use` lines."""
    found = {}

    def walk(prefix, rest):
        for part in split(rest):
            if "{" in part:
                head, tail = part.split("{", 1)
                walk(prefix + head, tail.rsplit("}", 1)[0])
            else:
                path, _, name = (prefix + part).partition(" as ")
                found[name or path.split("::")[-1]] = path
    for m in re.finditer(r"^use ([^;]+);", text, re.M):
        walk("", " ".join(m[1].split()))
    return found


# Activation.lean: type, file and embedded `enable` of each component, and the embedded texts.
COMPONENT = re.compile(r'^  ⟨"(\w+)", \.\w+, "(\w+)", Src\.(\w+), ', re.M)
CONDITION = re.compile(r'^rust_item (\w+) r##"(.*?)"##$', re.M | re.S)
# The fields of the query through which components of one request see each other. Everything else is a plain value.
CELLS = {"in_network_replies", "following_pagination_meta", "ad_drops", "video_carousel", "video_carousel_ctr_model",
         "served_post_score_infos"}
SHARED_TYPE = r"\b(?:OnceLock|OnceCell|LazyLock|Mutex|RwLock|RefCell|Cell|Atomic\w+|InNetworkReplies|AdDrops)\b"


def bare(text):
    """Rust without its comments and spaces."""
    return re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", text))


def condition_of(text, kind):
    """The `enable` in the one trait impl of `kind` that can have one, or `default` and the name of the trait."""
    impls = [(t, b) for t, b in re.findall(rf"^impl(?:<[^{{]*?>)? (\w+)<[^{{]*?>\s+for\s+{kind}\b[^{{]*\{{\n(.*?)^\}}", text, re.M | re.S)
             if t != "CachedFetch"]
    if len(impls) != 1:
        return f"{len(impls)} impls"
    own = re.findall(r"^    fn enable\(.*?^    \}$", impls[0][1], re.M | re.S)
    return own[0] if len(own) == 1 else "default" + impls[0][0] if not re.search(r"\bfn\s+enable\b", impls[0][1]) else "unknown"


def booleans(up, root):
    """Problems with what WiringProof.Works.Typed says about types, and with conditions that read shared state."""
    problems = []
    names = re.search(r"^theorem needed_names : needed = \(\[(.*?)\],\s*\[(.*?)\]\)", read(root / "WiringProof/Decided.lean"), re.M | re.S)
    if not names:
        return ["Decided.lean does not list the Booleans"]
    fields, switches = (re.findall(r'"(\w+)"', n) for n in names.groups())
    query = re.search(r"^pub struct ScoredPostsQuery \{\n(.*?)^\}", read(up / QUERY), re.M | re.S)[1]
    declared = dict(re.findall(r"^    pub (\w+):\s*(.*?),\n(?=    (?:pub|#)|\Z)", query, re.M | re.S))
    problems += [f"{QUERY}: {f} is {declared.get(f)}" for f in [*fields, "is_debug_request"] if declared.get(f) != "bool"]
    params = re.findall(r"^param!\(\s*(\w+),\s*(\w+),", read(up / SWITCHES), re.M)
    problems += [f"{SWITCHES}: {s} is {[t for n, t in params if n == s]}" for s in switches if [t for n, t in params if n == s] != ["bool"]]
    if (cells := {f for f, t in declared.items() if re.search(SHARED_TYPE, t)}) != CELLS or len(declared) != len(re.findall(r"^    pub ", query, re.M)):
        problems.append(f"{QUERY}: the shared cells are {sorted(cells)}")
    for name, text in CONDITION.findall(read(root / "Activation.lean")):
        if hits := [c for c in CELLS if re.search(rf"\.\s*{c}\b", text)]:
            problems.append(f"Activation.lean: {name} reads {hits}")
    return problems


GETTER = re.compile(r"fn result_size\(&self\) -> usize \{\n\s*([\w:]+)\n")


def number(value, constants):
    """The number that a sum, difference or product gives. Names are those of params/config.rs."""
    flat = re.sub(r"[A-Z]\w*", lambda m: f"({number(constants[m[0]], constants)})", value)
    if not re.fullmatch(r"[\d_()+* -]+", flat):
        raise ValueError(value)
    return eval(flat)


def limit_problem(text, getter, size, constants):
    """What is wrong with `NAME = value` as the limit of a pipeline whose getter returns `getter`, compiled `size`."""
    name, _, value = str(text).partition(" = ")
    try:
        found = number(value, constants)
    except (KeyError, ValueError, SyntaxError):
        found = "unreadable"
    return None if (name, found) == (getter, size) else f"limit {text!r} gives {found}, and compiled `{getter}` is {size}"


def inventory(data, types, table, limits):
    """Problems with Inventory/pipelines.json, given the types in Lean's wirings, the text of Activation.lean, and
    for each pipeline the name in its getter, the compiled limit and the constants of params/config.rs."""
    problems, texts = [], dict(CONDITION.findall(table))
    conditions = {t: bare(texts[c][texts[c].index("{") + 1:texts[c].rindex("}")]) for t, _, c in COMPONENT.findall(table)}
    if data["stage_order"] != STAGES or sorted(data["pipelines"]) != sorted(kind for kind, *_ in PIPES.values()):
        return ["pipelines.json has other stages or pipelines"]
    for name, (kind, *_) in PIPES.items():
        if wrong := limit_problem(data["pipelines"][kind].get("result_size"), *limits[name]):
            problems.append(f"{kind}: {wrong}")
        stages = types[name].split(" | ")
        if len(stages) != len(STAGES):
            problems.append(f"{kind}: Lean has {len(stages)} stages")
        for stage, lean in zip(STAGES, stages):
            listed = data["pipelines"][kind]["stages"].get(stage, [])
            if [c["name"] for c in listed] != lean.split():
                problems.append(f"{kind}.{stage}: pipelines.json has other components or another order")
            problems += [f"{kind}.{stage}: pipelines.json has another condition for {c['name']}" for c in listed
                         if bare(c["enable"]) != conditions.get(c["name"])]
    return problems


# Wrong limits: pipeline and what pipelines.json says instead. The first is what it said before the resolver knew scopes.
WRONG_LIMITS = [
    ("PhoenixScoresPipeline", "RESULT_SIZE = 35"), ("PhoenixScoresPipeline", "params::RESULT_SIZE = 35"),
    ("PhoenixScoresPipeline", "params::RESULT_SIZE = 2800"), ("PhoenixScoresPipeline", "RESULT_SIZE = 280"),
    ("PhoenixCandidatePipeline", "params::RESULT_SIZE = 2800"), ("PhoenixCandidatePipeline", "RESULT_SIZE = 2800"),
    ("PhoenixCandidatePipeline", "RESULT_SIZE = 35"), ("PhoenixCandidatePipeline", "params::TOP_K_CANDIDATES_TO_SELECT = 35"),
    ("ForYouCandidatePipeline", "params::FOR_YOU_MAX_RESULT_SIZE = RESULT_SIZE + FEED_MODULE_SLOTS"),
    ("ForYouCandidatePipeline", "FOR_YOU_MAX_RESULT_SIZE = RESULT_SIZE + FEED_MODULE_SLOTS + MAX_JETFUEL_FRAMES_PER_RESPONSE"),
    ("RankedFollowingCandidatePipeline", "params::RANKED_FOLLOWING_MAX_RESULT_SIZE = 35"),
    ("FollowingCandidatePipeline", "params::FOLLOWING_PIPELINE_RESULT_SIZE = FOLLOWING_MAX_RESULT_SIZE"),
    ("FollowingCandidatePipeline", "params::FOLLOWING_MAX_RESULT_SIZE = 110"),
    ("ReverseChronPostsPipeline", "FOLLOWING_POST_FETCH_SIZE = FOLLOWING_MAX_RESULT_SIZE + FOLLOWING_ADS_TOP_K"),
    ("ReverseChronPostsPipeline", "params::FOLLOWING_POST_FETCH_SIZE = FOLLOWING_MAX_RESULT_SIZE - FOLLOWING_ADS_TOP_K"),
    ("ReverseChronPostsPipeline", "FOLLOWING_POST_FETCH_SIZE = UNKNOWN"), ("ReverseChronPostsPipeline", "FOLLOWING_POST_FETCH_SIZE"),
    ("ReverseChronPostsPipeline", None)]


def test_inventory(types, limits):
    """pipelines.json must agree, and altered copies must not. Returns how many copies there were."""
    text, table = read(ROOT / "Inventory/pipelines.json"), read(ROOT / "Activation.lean")
    need(not (problems := inventory(json.loads(text), types, table, limits)), "\n".join(problems))
    for kind, wrong in WRONG_LIMITS:
        (data := json.loads(text))["pipelines"][kind]["result_size"] = wrong
        problems = inventory(data, types, table, limits)
        need(len(problems) == 1 and problems[0].startswith(f"{kind}: limit "), f"{kind}: the limit {wrong!r} is not noticed: {problems}")

    def swap(d, kind, stage):
        d[kind]["stages"][stage][:2] = d[kind]["stages"][stage][1::-1]
    changes = [lambda d: swap(d, "ForYouCandidatePipeline", "sources"), lambda d: swap(d, "PhoenixScoresPipeline", "scorers"),
               lambda d: d["PhoenixCandidatePipeline"]["stages"]["filters"].pop(),
               lambda d: d["PhoenixCandidatePipeline"]["stages"]["sources"][0].update(enable="true"),
               lambda d: d["FollowingCandidatePipeline"]["stages"]["selector"][0].update(name="TopKScoreSelector")]
    for i, change in enumerate(changes):
        change((data := json.loads(text))["pipelines"])
        need(inventory(data, types, table, limits), f"change {i} to pipelines.json is not noticed")
    return len(changes) + len(WRONG_LIMITS)


# What PhoenixScoresPipeline would declare instead of its own RESULT_SIZE, and what its getter would return. `rustc`
# says which number that is, and Inventory/inventory.py must find the same one.
LOCAL = "const RESULT_SIZE: usize = 2800;\n"
SCOPES = {
    "a local constant": (LOCAL, "RESULT_SIZE"),
    "a local constant hides a glob import": ("use crate::params::*;\n" + LOCAL, "RESULT_SIZE"),
    "`params::` next to a local constant": ("use crate::params;\n" + LOCAL, "params::RESULT_SIZE"),
    "`crate::params::` next to a local constant": (LOCAL, "crate::params::RESULT_SIZE"),
    "an import": ("use crate::params::RESULT_SIZE;\n", "RESULT_SIZE"),
    "an import with a sum": ("use crate::params::FOR_YOU_MAX_RESULT_SIZE;\n", "FOR_YOU_MAX_RESULT_SIZE"),
    "a group of imports": ("use crate::{\n    params::{self, FOLLOWING_POST_FETCH_SIZE},\n};\n", "FOLLOWING_POST_FETCH_SIZE"),
    "`self` in a group": ("use crate::params::{self};\n" + LOCAL, "params::RESULT_SIZE"),
    "an import under this name": ("use crate::params::FOLLOWING_POST_FETCH_SIZE as RESULT_SIZE;\n", "RESULT_SIZE"),
    "an import under another name": ("use crate::params::RESULT_SIZE as OTHER;\n" + LOCAL, "RESULT_SIZE"),
    "a local product": ("pub(crate) const RESULT_SIZE: usize =\n    28 * 1_00;\n", "RESULT_SIZE"),
    "constants elsewhere": ("// const RESULT_SIZE: usize = 1;\nmod other { pub const RESULT_SIZE: usize = 2; }\n"
                            "struct Other;\nimpl Other { const RESULT_SIZE: usize = 3; }\n"
                            'const TEXT: &str = "const RESULT_SIZE: usize = 4;";\n'
                            "fn other() -> usize { const RESULT_SIZE: usize = 5; RESULT_SIZE }\n" + LOCAL, "RESULT_SIZE"),
    "an import next to constants elsewhere": ("mod other { pub const RESULT_SIZE: usize = 2; }\nuse crate::params::RESULT_SIZE;\n", "RESULT_SIZE"),
}
# The same, where Inventory/inventory.py must refuse.
UNCLEAR = {
    "no declaration": ("", "RESULT_SIZE"),
    "only a glob import": ("use crate::params::*;\n", "RESULT_SIZE"),
    "a constant of another module": ("use crate::other::RESULT_SIZE;\n", "RESULT_SIZE"),
    "only a constant in a nested module": ("mod other { pub const RESULT_SIZE: usize = 2; }\n", "RESULT_SIZE"),
    "a local constant and an import": ("use crate::params::RESULT_SIZE;\n" + LOCAL, "RESULT_SIZE"),
    "two conditional constants": ('#[cfg(feature = "x")]\nconst RESULT_SIZE: usize = 35;\n#[cfg(not(feature = "x"))]\n' + LOCAL, "RESULT_SIZE"),
    "a conditional constant over a glob import": ('use crate::params::*;\n#[cfg(feature = "x")]\n' + LOCAL, "RESULT_SIZE"),
    "a static": ("static RESULT_SIZE: usize = 2800;\n", "RESULT_SIZE"),
    "a local constant made from another": ("const FEED_MODULE_SLOTS: usize = 1;\nconst RESULT_SIZE: usize = FEED_MODULE_SLOTS + 1;\n", "RESULT_SIZE"),
    "a local constant that is computed": ("const RESULT_SIZE: usize = usize::pow(2, 3);\n", "RESULT_SIZE"),
    "`params` without an import": (LOCAL, "params::RESULT_SIZE"),
    "another module `params`": ("use crate::other as params;\n", "params::RESULT_SIZE"),
    "a local module `params`": ("mod params { pub const RESULT_SIZE: usize = 2; }\n", "params::RESULT_SIZE"),
    "a constant that params lacks": ("use crate::params;\n", "params::PHOENIX_RESULT_SIZE"),
    "a constant of the type": (LOCAL, "Self::RESULT_SIZE"),
    "a number": (LOCAL, "2800"),
    "a sum": (LOCAL, "RESULT_SIZE + 1"),
    "a block of its own": (LOCAL, "const RESULT_SIZE: usize = 3;\n        RESULT_SIZE"),
    "a condition": (LOCAL, "if self.filters.is_empty() { 1 } else { RESULT_SIZE }"),
}
# Edits of the files around it, after which the limits of these pipelines are unclear: (file, old, new, Lean name).
UNCLEAR_FILES = [
    (PARAMS, "pub use param::*;\n", "pub use param::*;\npub const RESULT_SIZE: usize = 3;\n", "phoenix"),
    (PARAMS, "pub use config::*;\n", "pub use other::*;\n", "forYou"),
    (PARAMS, "mod config;\n", '#[path = "other.rs"]\nmod config;\n', "reverseChron"),
    (SWITCHES, "use xai_feature_switches::param;\n", "pub const RESULT_SIZE: usize = 3;\nuse xai_feature_switches::param;\n", "phoenix"),
    (CONFIG, "pub const RESULT_SIZE: usize = 35;\n", "pub use super::param::RESULT_SIZE;\n", "phoenix"),
    (CONFIG, "pub const RESULT_SIZE: usize = 35;\n", "pub const RESULT_SIZE: usize = 35;\npub const RESULT_SIZE: usize = 36;\n", "phoenix"),
    (CONFIG, "pub const FEED_MODULE_SLOTS: usize = 5;\n", "", "forYou"),
    (CONFIG, "RANKED_FOLLOWING_MAX_RESULT_SIZE: usize = 38;", "RANKED_FOLLOWING_MAX_RESULT_SIZE: usize = slots();", "rankedFollowing"),
    (HOME + PIPES["following"][1], "    fn result_size(&self) -> usize {\n",
     "    fn result_size_for(&self, _query: &ScoredPostsQuery) -> usize {\n        1\n    }\n\n    fn result_size(&self) -> usize {\n", "following"),
]


def test_resolver(up, tmp, limits, constants):
    """Inventory/inventory.py must read the limits as `rustc` does. Returns how many scopes agree and how many are refused."""
    texts = {p: read(up / p) for p in [PARAMS, CONFIG, SWITCHES, *(HOME + file for _, file, _ in PIPES.values())]}
    listed = json.loads(read(ROOT / "Inventory/pipelines.json"))["pipelines"]

    def found(name, changed):
        """The limit that inventory.py finds after the changes, or None if it refuses."""
        source = Source(up, [])
        source.rust = {p: Rust(t) for p, t in (texts | changed).items()}
        try:
            return source.limit(HOME + PIPES[name][1])
        except ValueError:
            return None

    def replaced(path, *edits):
        text = texts[path]
        for old, new in edits:
            need(text.count(old) == 1, f"{path}: cannot edit {old!r}")
            text = text.replace(old, new)
        return {path: text}

    def scoped(declared, getter):
        return replaced(HOME + PIPES["phoenixScores"][1], (LOCAL, declared), ("        RESULT_SIZE\n", f"        {getter}\n"))

    for name, (kind, *_) in PIPES.items():
        text = found(name, {})
        need(text == listed[kind]["result_size"], f"{kind}: pipelines.json has the limit {listed[kind]['result_size']!r}, inventory.py finds {text!r}")
        need(not (wrong := limit_problem(text, *limits[name])), f"{kind}: inventory.py: {wrong}")
    modules = "".join(f"mod s{i} {{\n{declared}pub fn result_size() -> usize {{ {getter} }}\n}}\n" for i, (declared, getter) in enumerate(SCOPES.values()))
    out = tmp / "scopes"
    out.mkdir()
    (out / "main.rs").write_text("#![allow(warnings)]\npub mod params {\n" + "\n".join(f"pub const {n}: usize = {v};" for n, v in constants.items())
                                 + f"\n}}\n{modules}fn main() {{ {' '.join(f'println!("{{}}", s{i}::result_size());' for i in range(len(SCOPES)))} }}\n")
    run([*RUSTC, "main.rs"], out)
    for (what, (declared, getter)), size in zip(SCOPES.items(), run([out / "main"], out).splitlines(), strict=True):
        text = found("phoenixScores", scoped(declared, getter))
        need(not (wrong := limit_problem(text, getter, int(size), constants)), f"{what}: inventory.py: {wrong}")
    for what, change in UNCLEAR.items():
        need((text := found("phoenixScores", scoped(*change))) is None, f"{what}: inventory.py accepts {text!r}")
    for path, old, new, name in UNCLEAR_FILES:
        need((text := found(name, replaced(path, (old, new)))) is None, f"{path} with {new!r}: inventory.py accepts {text!r}")
    return len(SCOPES), len(UNCLEAR) + len(UNCLEAR_FILES)


def constructed(text, name):
    """[(line, arguments, whether it is a mock)] of the calls of the constructor `name` in the file."""
    calls = []
    for m in re.finditer(rf"\b\w+::{name}\(", text):
        owner = re.findall(r"^    (?:pub(?:\(crate\))? )?(?:async )?fn (\w+)\(", text[:m.start()], re.M)[-1]
        calls.append((text.count("\n", 0, m.start()) + 1, split(group(text, m.end() - 1)[0]), owner == "mock"))
    return calls


ENTRY = re.compile(r'^wiring_item (\w+) r##"(.*?)"##$', re.M | re.S)


def compare(up, root=ROOT):
    """Problems found when comparing the embedded text and what surrounds it with upstream."""
    problems = []
    try:
        items = upstream_items(up)
    except ValueError as e:
        return [str(e)]
    entries = ENTRY.findall(read(root / "WiringProof/Source.lean"))
    if [n for n, _ in entries] != list(items):
        problems.append(f"Source.lean embeds {[n for n, _ in entries]}")
    problems += [f"{n} differs from upstream" for n, text in entries if items.get(n) != text]
    for path in [root / "PipelineWiring.lean", *sorted((root / "WiringProof").glob("*.lean"))]:
        if path.name != "Source.lean" and re.search(r"^\s*(wiring|read|stage|rust|selector)_items? ", read(path), re.M):
            problems.append(f"{path.name} embeds text")
    for path, texts in AROUND.items():
        text = read(up / path).split("#[cfg(test)]\nmod ")[0]
        problems += [f"{path}: {t.strip()[:60]!r} occurs {text.count(t)} times" for t in texts if text.count(t) != 1]

    exported = {t: f for f, t in re.findall(r"^pub use (?:self::)?(\w+)::(\w+);", read(up / "home-mixer/selectors/mod.rs"), re.M)}
    table = read(root / "Activation.lean")
    files, conditions, texts = {}, {}, dict(CONDITION.findall(table))
    for t, f, condition in COMPONENT.findall(table):
        files[t], conditions[t] = f, condition
    problems += booleans(up, root)
    for name, (kind, file, first) in PIPES.items():
        whole = read(up / HOME / file)
        text, build, impl = whole.split("#[cfg(test)]\nmod ")[0], items[name + "Build"], items[name + "Impl"]
        fn = re.search(r"fn (\w+)", first)[1]
        # The only literal of the pipeline is the one in the constructor, and nothing else changes one.
        literal = rf"(?<!-> )(?<!impl )(?<!struct )(?<!for )\b(?:Self|{kind}) \{{"
        if len(re.findall(literal, text)) != 1 or len(re.findall(literal, build)) != 1:
            problems.append(f"{file}: another place builds a {kind}")
        if re.search(r"&mut self|\bmut \w*pipeline", text):
            problems.append(f"{file}: something may change a pipeline")
        if text.count(f"impl {kind} {{") != 1 or len(re.findall(rf"\bfor {kind}\b", text)) != 1:
            problems.append(f"{file}: another impl of {kind}")
        if re.search(r"^\s*#\[", build, re.M) or re.search(r"^\s*#\[", impl, re.M):
            problems.append(f"{file}: an attribute inside the embedded text")
        if f"\n#[async_trait]\n{impl}" not in text:
            problems.append(f"{file}: other attributes on the impl")
        # Clients: every call hands over the variable that has the name of the parameter.
        wanted, calls = [p for p, _ in parameters(build)], constructed(text, fn)
        if sorted(mock for _, _, mock in calls) != [False, True]:
            problems.append(f"{file}: {fn} is called {len(calls)} times")
        for line, args, mock in calls:
            if len(args) != len(wanted):
                problems.append(f"{file}:{line}: {len(args)} arguments")
            for a, p in zip(args, wanted):
                if not mock and a != p and (kind, a, p) not in RENAMED:
                    problems.append(f"{file}:{line}: `{a}` for the parameter {p}")
        # Names: each component of the constructor is the one whose `enable` Activation.lean has.
        use = imports(text)
        used = set(re.findall(r"\b([A-Z]\w+(?:Hydrator|Source|Filter|Scorer|Ranker|Selector|SideEffect))\b", build))
        for t in used - {"QueryHydrator", "Hydrator", "Source", "Filter", "Scorer", "Selector", "SideEffect", "ScoredPostsServer"}:
            path = use.get(t, "?").split("::")
            if t not in files:
                # Built and never returned, so no `enable` is needed.
                if t != "ImpressedPostsQueryHydrator":
                    problems.append(f"{file}: {t} is not in Activation.lean")
            elif path[0] != "crate" or path[1] not in FOLDERS.values() or len(path) not in (3, 4):
                problems.append(f"{file}: {t} is {'::'.join(path)}")
            else:
                # The file that the import names has this type, with the `enable` that Activation.lean has, or none and
                # the default of its trait there.
                own = path[2] if len(path) == 4 else exported.get(t, "?")
                source, wanted = up / "home-mixer" / path[1] / f"{own}.rs", conditions[t]
                found = condition_of(read(source), t) if source.exists() else "no file"
                if found != (wanted if wanted.startswith("default") else texts[wanted].rstrip("\n")):
                    problems.append(f"{file}: {'::'.join(path)} has another `enable` than Activation.lean: {found[:80]!r}")
                if not wanted.startswith("default") and own != files[t]:
                    problems.append(f"{file}: {t} is {'::'.join(path)}, not in {files[t]}.rs")
            if re.search(rf"^(?:pub )?(?:struct|type|enum|fn|const) {t}\b", text, re.M):
                problems.append(f"{file}: {t} is defined here")
        # Constants.
        limit = GETTER.search(impl)[1]
        if limit.startswith("params::"):
            ok = use.get("params") == "crate::params" and limit[8:] in LIMITS
        elif name == "phoenixScores":
            ok = limit == "RESULT_SIZE" and "RESULT_SIZE" not in use
        else:
            ok = use.get(limit) == "crate::params::" + limit and not re.search(rf"^\s*(?:pub )?const {limit}\b", text, re.M)
        if not ok:
            problems.append(f"{file}: {limit} is not the constant that Lean takes")
        if use.get("CandidatePipeline") != "xai_candidate_pipeline::candidate_pipeline::CandidatePipeline":
            problems.append(f"{file}: another trait CandidatePipeline")
        if re.search(r"^use [^;]*\*", text, re.M):
            problems.append(f"{file}: a glob import may bring other names")
    # No constant of params/param.rs has the name of a limit, so the two glob exports do not clash.
    if hits := [n for n in LIMITS if re.search(rf"\b{n}\b", read(up / "home-mixer/params/param.rs"))]:
        problems.append(f"param.rs also names {hits}")
    # Each pipeline is built once.
    calls = {kind: {} for kind, *_ in PIPES.values()}
    build = re.compile(rf"\b({'|'.join(calls)})::(?:new|prod)\(")
    for path in sorted((up / "home-mixer").rglob("*.rs")):
        text = path.read_bytes().decode(errors="replace").split("#[cfg(test)]\nmod ")[0]
        for kind in build.findall(text) if "Pipeline::" in text else []:
            calls[kind].setdefault(path.relative_to(up).as_posix(), []).append(kind)
    for kind, found in calls.items():
        inside = HOME + PIPES["following"][1] if kind == "ReverseChronPostsPipeline" else SERVER
        if found != {inside: [kind]}:
            problems.append(f"{kind} is built in {found}")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be noticed. Returns how many there were."""
    root, src = tmp / "repo", tmp / "upstream"
    shutil.copytree(ROOT / "WiringProof", root / "WiringProof")
    for name in ("PipelineWiring", "Activation"):
        shutil.copy(ROOT / f"{name}.lean", root)
    shutil.copytree(up / "home-mixer", src / "home-mixer")
    (src / RUNNER).parent.mkdir()
    for name in (RUNNER, HYDRATOR):
        shutil.copy(up / name, src / name)
    need(not (problems := compare(src, root)), "\n".join(problems))
    changes = []
    where = {n + s: HOME + p[1] for n, p in PIPES.items() for s in ("Build", "Impl")}
    where |= {n: RUNNER for n in DEFAULTS} | {n: CONFIG for n in LIMITS} | {"phoenixScoresSize": HOME + PIPES["phoenixScores"][1]}
    for name, text in upstream_items(up).items():
        at = next(i for i in range(len(text) // 2, len(text)) if text[i].isalnum())
        other = text[:at] + ("7" if text[at].isdigit() and text[at] != "7" else text[at].swapcase() if text[at].isalpha() else "8") + text[at + 1:]
        changes += [(root / "WiringProof/Source.lean", text, other), (src / where[name], text, other)]
    for path, texts in AROUND.items():
        for t in texts:
            at = next(i for i, c in enumerate(t) if c.isalpha())
            changes.append((src / path, t, t[:at] + t[at].swapcase() + t[at + 1:]))
    phoenix, for_you, scores, chron = (src / HOME / PIPES[n][1] for n in ("phoenix", "forYou", "phoenixScores", "reverseChron"))
    changes += [
        (root / "PipelineWiring.lean", "namespace PipelineWiring\n", 'namespace PipelineWiring\nwiring_item f r##"fn f() {}"##\n'),
        (phoenix, "            strato_vf_client,\n            xai_vf_client,\n            redis_client,\n            phoenix_kafka_client,\n",
         "            xai_vf_client,\n            strato_vf_client,\n            redis_client,\n            phoenix_kafka_client,\n"),
        (phoenix, "use crate::params;\n", "use crate::other as params;\n"),
        (phoenix, "use crate::filters::age_filter::AgeFilter;\n", "use crate::filters::old_age_filter::AgeFilter;\n"),
        (phoenix, "use crate::filters::age_filter::AgeFilter;\n", "struct AgeFilter;\n"),
        # The same file name in another folder.
        (phoenix, "use crate::filters::video_filter::VideoFilter;\n", "use crate::sources::video_filter::VideoFilter;\n"),
        (phoenix, "use crate::filters::age_filter::AgeFilter;\n", "use crate::filters::video_filter::AgeFilter;\n"),
        (src / "home-mixer/sources/thunder_source.rs", "!query.has_cached_posts", "query.has_cached_posts"),
        (src / "home-mixer/filters/age_filter.rs", " for AgeFilter {\n", " for AgeFilter {\n    fn enable(&self, _query: &ScoredPostsQuery) -> bool {\n        false\n    }\n"),
        # Types that `Typed` relies on, and shared state in a condition.
        (src / QUERY, "    pub has_cached_posts: bool,\n", "    pub has_cached_posts: Vec<bool>,\n"),
        (src / QUERY, "    pub is_debug_request: bool,\n", "    pub is_debug_request: Option<bool>,\n"),
        (src / QUERY, "    pub is_polling: bool,\n", "    pub is_polling: Arc<OnceLock<bool>>,\n"),
        (src / SWITCHES, "param!(EnableRanking, bool, ", "param!(EnableRanking, u32, "),
        (root / "WiringProof/Decided.lean", '"exclude_videos", "video_carousel_eligible"]', '"exclude_videos", "topic_ids"]'),
        (root / "Activation.lean", "rust_item ThunderSource r##\"    fn enable(&self, query: &ScoredPostsQuery) -> bool {\n        !query.has_cached_posts\n", "rust_item ThunderSource r##\"    fn enable(&self, query: &ScoredPostsQuery) -> bool {\n        query.video_carousel.get().is_none()\n"),
        (phoenix, "#[async_trait]\nimpl CandidatePipeline", "#[async_trait]\n#[reversed]\nimpl CandidatePipeline"),
        (for_you, "        Self::build(\n            scored_posts_server,\n            strato_client,\n            jetfuel_client,\n"
         "            ad_index_client,\n            ads_injection_logging,\n",
         "        let other = Self { ..old };\n        Self::build(\n            scored_posts_server,\n            strato_client,\n"
         "            jetfuel_client,\n            ad_index_client,\n            ads_injection_logging,\n"),
        (scores, "use crate::selectors::PassthroughSelector;\n", "use crate::selectors::*;\n"),
        (scores, "use crate::models::candidate::PostCandidate;\n", "use crate::models::candidate::PostCandidate;\nuse crate::params::RESULT_SIZE;\n"),
        (chron, "use crate::params::FOLLOWING_POST_FETCH_SIZE;\n", "const FOLLOWING_POST_FETCH_SIZE: usize = 3;\n"),
        (src / SWITCHES, "use xai_feature_switches::param;\n", "pub const RESULT_SIZE: usize = 3;\nuse xai_feature_switches::param;\n"),
        (src / SERVER, "                    PhoenixScoresPipeline::prod(\n", "                    PhoenixCandidatePipeline::prod(\n")]
    for path, old, new in changes:
        before = path.read_bytes()
        text = before.decode()
        need(old != new and text.count(old) == 1, f"cannot alter {path.name}: {old[:60]!r} is there {text.count(old)} times")
        path.write_bytes(text.replace(old, new, 1).encode())
        need(compare(src, root), f"a change to {path.name} is not noticed: {old[:60]!r} -> {new[:80]!r}")
        path.write_bytes(before)
    return len(changes)


# --- Compiled Rust ------------------------------------------------------------------

ENGINE = r"""#![allow(warnings)]
pub const SPAN_LEVEL: tracing::Level = tracing::Level::INFO;
""" + "".join(f'#[path = "@UP@{m}.rs"] pub mod {m};\n' for m in """candidate_pipeline filter hydrator pipeline_summary query_hydrator scorer
selector side_effect source util""".split())

# What all pipelines share: the query, the candidates, clients that know their name, and how a component is shown.
# `Show` writes a value the way that the driver writes a `Built`.
SHARED = r"""#![allow(warnings)]
pub use engine::{candidate_pipeline::*, filter::*, hydrator::*, query_hydrator::*, scorer::*, selector::*, side_effect::*, source::*};
pub use std::{cell::RefCell, sync::Arc};
pub trait Show { fn show(&self) -> String; }
impl<T: Show + ?Sized> Show for Arc<T> { fn show(&self) -> String { (**self).show() } }
impl<T: Show + ?Sized> Show for &T { fn show(&self) -> String { (**self).show() } }
impl<T: Show> Show for Vec<T> { fn show(&self) -> String { format!("[{}]", self.iter().map(|x| x.show()).collect::<Vec<_>>().join(", ")) } }
/// `?x` is the argument `x`, which has the type `Option` itself.
impl<T: Show> Show for Option<T> { fn show(&self) -> String { match self { None => "None".into(), Some(x) => { let s = x.show();
    s.strip_prefix('?').map(String::from).unwrap_or(format!("Some({s})")) } } } }
impl Show for str { fn show(&self) -> String { format!("{self:?}") } }
#[derive(Clone)] pub struct Named(pub String);
impl Show for Named { fn show(&self) -> String { self.0.clone() } }
pub fn shown(name: &str, parts: &[String]) -> String { format!("{name}({})", parts.join(", ")) }
/// A source or a post: where it comes from, and which hydrators and scorers it met.
#[derive(Clone)] pub struct Post(pub String, pub Vec<String>);
/// `on` holds, before and after cached posts are found, the types of the components that are on.
#[derive(Clone)] pub struct ScoredPostsQuery { pub trail: Vec<String>, pub cached: bool, pub found: bool, pub is_debug_request: bool,
    pub count: usize, pub on: Arc<[std::collections::HashSet<String>; 2]>, pub params: xai_feature_switches::Params }
impl PipelineQuery for ScoredPostsQuery { fn params(&self) -> &xai_feature_switches::Params { &self.params } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
impl ScoredPostsQuery { pub fn asks(&self, kind: &str) -> bool { self.on[self.cached as usize].contains(kind) } }
thread_local! { pub static STARTED: RefCell<Vec<String>> = const { RefCell::new(vec![]) }; }
/// `$t` is a stand-in for the component `$n` of one kind. It leaves its type wherever it can.
#[macro_export] macro_rules! component {
    (QueryHydrator, $n:literal, $t:ty, [$($g:ident)*]) => {
    #[tonic::async_trait] impl<$($g: Show + Send + Sync + 'static),*> QueryHydrator<ScoredPostsQuery> for $t {
        fn name(&self) -> &'static str { self.show().leak() }
        fn enable(&self, q: &ScoredPostsQuery) -> bool { q.asks($n) }
        async fn hydrate(&self, q: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> { Ok(q.clone()) }
        fn update(&self, q: &mut ScoredPostsQuery, _: ScoredPostsQuery) { q.trail.push($n.into()); q.cached |= q.found && $n == "CachedPostsQueryHydrator" } } };
    (Hydrator, $n:literal, $t:ty, [$($g:ident)*]) => {
    #[tonic::async_trait] impl<$($g: Show + Send + Sync + 'static),*> Hydrator<ScoredPostsQuery, Post> for $t {
        fn name(&self) -> &'static str { self.show().leak() }
        fn enable(&self, q: &ScoredPostsQuery) -> bool { q.asks($n) }
        async fn hydrate(&self, _: &ScoredPostsQuery, cs: &[Post]) -> Vec<Result<Post, String>> { cs.iter().map(|c| Ok(c.clone())).collect() }
        fn update(&self, c: &mut Post, _: Post) { c.1.push($n.into()) } } };
    (Filter, $n:literal, $t:ty, [$($g:ident)*]) => {
    impl<$($g: Show + Send + Sync + 'static),*> Filter<ScoredPostsQuery, Post> for $t {
        fn name(&self) -> &'static str { self.show().leak() }
        fn enable(&self, q: &ScoredPostsQuery) -> bool { q.asks($n) }
        fn filter(&self, _: &ScoredPostsQuery, cs: Vec<Post>) -> FilterResult<Post> { FilterResult { kept: cs, removed: vec![Post($n.into(), vec![])] } } } };
    (Scorer, $n:literal, $t:ty, [$($g:ident)*]) => {
    #[tonic::async_trait] impl<$($g: Show + Send + Sync + 'static),*> Scorer<ScoredPostsQuery, Post> for $t {
        fn name(&self) -> &'static str { self.show().leak() }
        fn enable(&self, q: &ScoredPostsQuery) -> bool { q.asks($n) }
        async fn score(&self, _: &ScoredPostsQuery, cs: &[Post]) -> Vec<Result<Post, String>> { cs.iter().map(|c| Ok(c.clone())).collect() }
        fn update(&self, c: &mut Post, _: Post) { c.1.push($n.into()) } } };
    (Selector, $n:literal, $t:ty, [$($g:ident)*]) => {
    impl<$($g: Show + Send + Sync + 'static),*> Selector<ScoredPostsQuery, Post> for $t {
        fn name(&self) -> &'static str { self.show().leak() }
        fn enable(&self, q: &ScoredPostsQuery) -> bool { q.asks($n) }
        fn select(&self, _: &ScoredPostsQuery, mut cs: Vec<Post>) -> SelectResult<Post> { cs.reverse(); SelectResult { selected: cs, non_selected: vec![] } }
        fn score(&self, _: &Post) -> f64 { 0.0 } } };
    (Source, $n:literal, $t:ty, [$($g:ident)*]) => {
    #[tonic::async_trait] impl<$($g: Show + Send + Sync + 'static),*> Source<ScoredPostsQuery, Post> for $t {
        fn name(&self) -> &'static str { self.show().leak() }
        fn enable(&self, q: &ScoredPostsQuery) -> bool { q.asks($n) }
        async fn source(&self, q: &ScoredPostsQuery) -> Result<Vec<Post>, String> { Ok(vec![Post($n.into(), vec![]); q.count]) } } };
    (SideEffect, $n:literal, $t:ty, [$($g:ident)*]) => {
    #[tonic::async_trait] impl<$($g: Show + Send + Sync + 'static),*> SideEffect<ScoredPostsQuery, Post> for $t {
        fn name(&self) -> &'static str { self.show().leak() }
        fn enable(&self, q: Arc<ScoredPostsQuery>) -> bool { q.asks($n) }
        async fn side_effect(&self, _: Arc<SideEffectInput<ScoredPostsQuery, Post>>) -> Result<(), String> { STARTED.with(|s| s.borrow_mut().push($n.into())); Ok(()) } } };
}
/// Everything that the getters return.
pub fn wiring(p: &dyn CandidatePipeline<ScoredPostsQuery, Post>) -> String {
    let q = |debug| ScoredPostsQuery { trail: vec![], cached: false, found: false, is_debug_request: debug, count: 0, on: Default::default(), params: Default::default() };
    let mut cs: Vec<Post> = (0..3).map(|i| Post(i.to_string(), vec![])).collect(); p.finalize(&q(true), &mut cs);
    let kept: Vec<String> = cs.into_iter().map(|c| c.0).collect();
    macro_rules! names { ($e:expr) => { $e.iter().map(|x| x.name()).collect::<Vec<_>>().join("; ") } }
    let spawned = |debug| match p.spawned_hydrators(&q(debug)) { None => "None".to_string(), Some(hs) => names!(hs) };
    [names!(p.query_hydrators()), names!(p.dependent_query_hydrators()), names!(p.sources()), names!(p.hydrators()), spawned(false), spawned(true),
     names!(p.filters()), names!(p.scorers()), p.selector().name().to_string(), names!(p.post_selection_hydrators()), names!(p.post_selection_filters()),
     names!(p.side_effects()), format!("{} {}", p.result_size_for(&q(false)), p.result_size_for(&q(true))), kept.join(","),
     format!("{} {}", p.retain_retrieved_candidates(&q(false)), p.retain_retrieved_candidates(&q(true)))].join(" | ")
}
pub fn go<T>(f: impl std::future::Future<Output = T>) -> T { let mut f = std::pin::pin!(f);
    for _ in 0..100 { if let std::task::Poll::Ready(x) = f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) { return x } } panic!("not ready") }
/// One request: found, debug, posts of each source, and the types that are on before and after cached posts are found.
pub fn request(p: &dyn CandidatePipeline<ScoredPostsQuery, Post>, line: &str) -> String {
    let v: Vec<&str> = line.split('|').collect(); let set = |s: &str| s.split(' ').map(String::from).collect();
    STARTED.with(|s| s.borrow_mut().clear()); tokio::SPAWNED.with(|s| s.borrow_mut().clear());
    // Spawned hydrators finish in some other order than they started.
    tokio::PICKS.set(((0..99).map(|i| i * 7 + line.len() as u64).collect(), vec![]));
    let r = go(p.execute(ScoredPostsQuery { trail: vec![], cached: false, found: v[0] == "true", is_debug_request: v[1] == "true", count: v[2].parse().unwrap(),
        on: Arc::new([set(v[3]), set(v[4])]), params: Default::default() }));
    for task in tokio::SPAWNED.with(|s| std::mem::take(&mut *s.borrow_mut())) { go(task) }
    /// Equal neighbours are written once, with their number.
    fn posts(cs: &[Post]) -> String { let mut out: Vec<(String, usize)> = vec![];
        for c in cs { let s = format!("{}:{}", c.0, c.1.join(">")); match out.last_mut() { Some((t, n)) if *t == s => *n += 1, _ => out.push((s, 1)) } }
        out.into_iter().map(|(s, n)| format!("{n} {s}")).collect::<Vec<_>>().join("; ") }
    [r.query.trail.join(" "), posts(&r.retrieved_candidates), posts(&r.filtered_candidates), posts(&r.selected_candidates),
     STARTED.with(|s| s.borrow().join(" "))].join(" | ")
}
"""

KINDS = ["QueryHydrator", "Hydrator", "Filter", "Scorer", "Selector", "Source", "SideEffect"]
KEYWORDS = {"Self", "Vec", "Box", "Arc", "Some", "None", "Option", "Duration", "params"}


def stand_ins(build, struct):
    """Rust items for every name that the constructor uses: components, clients and helpers. They are generic, so
    `rustc` checks that the fields and arguments of the text fit. Paths such as `crate::util::egress::T` are cut to `T`."""
    items, seen, args = [], set(), []
    code = re.sub(r"//[^\n]*", "", build)
    body = code[code.index("{", code.index(") ->")):]
    traits = sorted(set(re.findall(r"dyn (\w+)", code)) - {"QueryHydrator", "Source", "Hydrator", "Filter", "Scorer", "Selector", "SideEffect"})
    items += [f"pub trait {t}: Show + Send + Sync {{}} impl {t} for Named {{}}" for t in traits]

    def component(t, kind, gs):
        """The trait is known from the name. A component in a list of another kind does not compile."""
        if trait := next((k for k in KINDS if t.replace("Ranker", "Scorer").endswith(k)), None):
            items.append(f'component!({trait}, "{t}", {kind}, [{" ".join(gs)}]);')

    def define(t, fields=None, fn=None, arity=0, waits=False):
        """`t { fields }`, `t::fn(..)` or the unit struct `t`."""
        key = (t, fn or "{}" if fields is not None or fn else "")
        if key in seen:
            return
        seen.add(key)
        gs = [f"G{i}" for i in range(len(fields or []))]
        if fields is not None:
            shown = ", ".join(f'format!("{f}: {{}}", self.{f}.show())' for f in fields)
            items.append(f"#[derive(Clone)] pub struct {t}<{', '.join(gs)}> {{ {', '.join(f'pub {f}: {g}' for f, g in zip(fields, gs))} }}\n"
                         f"impl<{', '.join(g + ': Show' for g in gs)}> Show for {t}<{', '.join(gs)}> {{ fn show(&self) -> String {{ shown(\"{t}{{}}\", &[{shown}]) }} }}")
            component(t, f'{t}<{", ".join(gs)}>', gs)
            return
        if t not in {k for k, _ in seen - {key}}:
            if fn:
                items.append(f"#[derive(Clone)] pub struct {t}(pub String); impl Show for {t} {{ fn show(&self) -> String {{ self.0.clone() }} }}")
            else:
                items.append(f"#[derive(Clone)] pub struct {t}; impl Show for {t} {{ fn show(&self) -> String {{ \"{t}\".into() }} }}")
            component(t, t, [])
        if fn and fn != "arg":
            gs = [f"G{i}" for i in range(arity)]
            items.append(f"impl {t} {{ pub {'async ' if waits else ''}fn {fn}<{', '.join(g + ': Show' for g in gs)}>({', '.join(f'x{i}: {g}' for i, g in enumerate(gs))}) -> Self {{ "
                         f"Self(shown(\"{t}::{fn}\", &[{', '.join(f'x{i}.show()' for i in range(arity))}])) }} }}")

    for m in re.finditer(r"\b([A-Z]\w+) \{(?!\})", body):
        inner, _ = group(body, m.end() - 1)
        if m[1] not in KEYWORDS and m[1] != struct:
            define(m[1], fields=[p.split(":")[0].strip() for p in split(inner)])
    for m in re.finditer(r"\b([A-Z]\w+)::(\w+)\(", body):
        inner, end = group(body, m.end() - 1)
        if m[1] not in KEYWORDS:
            define(m[1], fn=m[2], arity=len(split(inner)), waits=bool(re.match(r"\s*\.await", body[end:])))
    for m in re.finditer(r"(?:Box::new\(|= |: )([A-Z]\w+)(?=[),;])", body):
        define(m[1])
    for name, kind in parameters(build):
        if kind.startswith("Option<Arc<dyn "):
            args.append(f'Some(Arc::new(Named("?{name}".into())))')
        elif kind.startswith("Arc<dyn "):
            args.append(f'Arc::new(Named("{name}".into()))')
        else:
            t = re.fullmatch(r"(Arc<|&super::)?(\w+)>?", kind)
            value = f'{t[2]}("{name}".into())'
            if t[1] != "&super::":
                define(t[2], fn="arg")
            args.append({"Arc<": f"Arc::new({value})", "&super::": f"&super::{value}", None: value}[t[1]])
    return items, args


def module(name, kind, struct, build, impl, constants):
    """One pipeline with the text of its constructor and `impl` as it is."""
    items, args = stand_ins(build, kind)
    fn = re.search(r"fn (\w+)", build)[1]
    build = re.sub(r"\b(?:crate::util::egress|crate::scorers::author_cold_start|xai_feature_switches)::(?=[A-Z])", "", build)
    call = f"{kind}::{fn}({', '.join(args)})" + (".await" if "async fn" in build[:build.index("(", build.index("fn "))] else "")
    return f"""pub mod {name} {{
use shared::*; use tonic::async_trait; use crate::params; use crate::Duration;
pub type FeedItem = Post; pub type PostCandidate = Post;
{constants}
{chr(10).join(items)}
{struct}
impl {kind} {{
{build}
}}
#[async_trait]
{impl}
pub async fn make() -> Box<dyn CandidatePipeline<ScoredPostsQuery, Post>> {{ Box::new({call}) }}
}}
"""


CRATE = r"""#![allow(warnings)]
#[macro_use] extern crate shared;
use shared::*;
pub struct Duration; impl Duration { pub fn from_secs<A: Show>(x: A) -> Named { Named(shown("Duration::from_secs", &[x.show()])) } }
pub struct Constant(&'static str); impl Show for Constant { fn show(&self) -> String { self.0.into() } }
pub mod params { use super::Constant; @PARAMS@ }
pub struct VmRankerXdsConfig(pub String); impl Show for VmRankerXdsConfig { fn show(&self) -> String { self.0.clone() } }
pub async fn build_vm_ranker_xds_client<A: Show>(x: A) -> Named { Named(shown("build_vm_ranker_xds_client", &[x.show()])) }
@MODULES@
fn main() {
    let all: Vec<(&str, Box<dyn CandidatePipeline<ScoredPostsQuery, Post>>)> = vec![@ALL@];
    for (n, p) in &all { println!("{n} | {}", wiring(&**p)); }
    if @REQUESTS@ { for line in std::io::stdin().lines() { let line = line.unwrap(); let (n, rest) = line.split_once('|').unwrap();
        println!("{}", request(&*all.iter().find(|x| x.0 == n).unwrap().1, rest)); } }
}
"""


def limits(up, changed=None):
    """The constants of params/config.rs, as they are there."""
    return "\n".join((changed or {}).get(n, cut(read(up / CONFIG), f"pub const {n}:", ";\n")) for n in LIMITS) + \
        '\npub const MAX_POST_AGE: Constant = Constant("MAX_POST_AGE");\n'


def crate(up, base, out, pipes, requests=False, params=None):
    """Compile `pipes`, {module name: (pipeline, constructor, impl, constant or None)}, and return the program."""
    out.mkdir()
    modules = []
    for name, (pipe, build, impl, own) in pipes.items():
        kind, file, _ = PIPES[pipe]
        struct = cut(read(up / HOME / file), f"pub struct {kind} {{", "\n}\n")
        constants = {"phoenixScores": own, "reverseChron": "use crate::params::FOLLOWING_POST_FETCH_SIZE;"}.get(pipe, "")
        modules.append(module(name, kind, struct, build, impl, constants))
    text = CRATE.replace("@PARAMS@", params or limits(up)).replace("@MODULES@", "".join(modules)).replace("@REQUESTS@", str(requests).lower())
    (out / "main.rs").write_text(text.replace("@ALL@", ", ".join(f'("{n}", go({n}::make()))' for n in pipes)))
    run([*RUSTC, "-L", base, *externs(base), "--extern", f"shared={base}/libshared.rlib", "--extern", f"engine={base}/libengine.rlib", "main.rs"], out)
    return out / "main"


RUSTC = ["rustc", "--edition", "2024", "-A", "warnings"]


def externs(base):
    return [x for c in StageRunner.CRATES for x in ("--extern", f"{c}={base}/libstubs.rlib")]


# `execute` keeps its statistics in a task local. The stand-in of checks/StageRunner.py forgets the value.
FORGETS = "pub async fn scope<F: Future>(&'static self, _: T, f: F) -> F::Output { f.await }"
KEEPS = """pub async fn scope<F: Future>(&'static self, v: T, f: F) -> F::Output {
        let old = self.0.with(|c| c.replace(Some(v))); let r = f.await; self.0.with(|c| c.replace(old)); r }"""


def libraries(up, tmp):
    """X's runner, unchanged, and the stand-ins."""
    need(StageRunner.STUBS.count(FORGETS) == 1, "the stand-in for LocalKey is another one")
    StageRunner.STUBS = StageRunner.STUBS.replace(FORGETS, KEEPS)
    base = RunnerComposition.build_stubs(tmp)
    (base / "engine.rs").write_text(ENGINE.replace("@UP@", (up / "candidate-pipeline").as_posix() + "/"))
    (base / "shared.rs").write_text(SHARED)
    run([*RUSTC, "--crate-type", "rlib", "-L", base, *externs(base), "engine.rs"], base)
    run([*RUSTC, "--crate-type", "rlib", "-L", base, *externs(base), "--extern", f"engine={base}/libengine.rlib", "shared.rs"], base)
    return base

# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import WiringProof.Published
open WiringProof RouteProof Delivery

/-! What `Show` and `wiring` write in the compiled program, for a `Built` and a `Wiring`. -/

partial def write : Built → String
  | .arg x _ => x
  | .made t "" _ => t
  | .made t "{}" ps => s!"{t}\{}({all ps})"
  | .made t how ps => s!"{t}::{how}({all ps})"
  | .named f v => s!"{f}: {write v}"
  | .call f as => s!"{(splitPath f).2}({all as})"
  | .vec vs => s!"[{all vs}]"
  | .some v => s!"Some({write v})"
  | .none => "None"
  | .lit (.str s) => s.quote
  | .const p => (splitPath p).2
  | _ => "?"
where all (vs : Built) : String := ", ".intercalate ((vs.list.getD []).map write)

def namesOf (ks : List Built) : String := "; ".intercalate (ks.map write)
def writeWiring (w : Wiring) : String :=
  let spawned := (w.spawned.map namesOf).getD "None"
  " | ".intercalate [namesOf w.query, namesOf w.dependent, namesOf w.sources, namesOf w.hydrators, spawned, spawned, namesOf w.filters,
    namesOf w.scorers, write w.selector, namesOf w.post, namesOf w.postFilters, namesOf w.effects, s!"{w.size} {w.size}", "0,1,2",
    match w.retain with | .always => "true true" | .field "is_debug_request" => "false true" | _ => "?"]

/-! Requests. Fields, switches and everything else that a condition reads come from the seed. Seed 0 has the published
defaults. -/

structure Q where
  trail : List String := []
  cached : Bool := false
abbrev Seen := String × List String
structure Case where
  seed : Nat
  found : Bool
  debug : Bool
  count : Nat

def Case.coin (c : Case) (s : String) (n : Nat) : Bool := (mixHash (hash s) (hash c.seed)).toNat / 16 % n == 0
def Case.store (c : Case) (cached : Bool) : Store where
  field f := .ofBool (if f = "has_cached_posts" then cached else if f = "is_debug_request" then c.debug else c.coin f 2)
  switch p := match Activation.published p with
    | some (.lit (.bool b)) => .ofBool (if c.seed ≠ 0 && c.coin p 3 then !b else b)
    | some v => v
    | none => .ofBool (c.coin p 2)
def Case.other (c : Case) (type : String) (π : List Nat) : Activation.V := .ofBool (c.coin (type ++ toString π) 2)

/-- What the text of `enable` says for a component of this type. -/
def Case.says (c : Case) (cached : Bool) (type : String) : Option Bool :=
  (components.find? (·.name == type)).bind ((c.store cached).enabled (c.other type))

/-- Some values of `f`. The text of a condition takes a while to run, so each is run once. -/
structure Memo (f : String → Option Bool) where
  list : List (String × Option Bool)
  right : ∀ x v, list.lookup x = some v → v = f x

theorem lookup_map (f : String → Option Bool) (x : String) (v : Option Bool) : ∀ ts : List String,
    (ts.map fun t => (t, f t)).lookup x = some v → v = f x
  | [], h => by cases h
  | t :: ts, h => by
    rw [List.map_cons, List.lookup_cons] at h
    split at h
    · rename_i e; rw [eq_of_beq e]; exact (Option.some.inj h).symm
    · exact lookup_map f x v ts h

def Memo.of (f : String → Option Bool) (ts : List String) : Memo f := ⟨ts.map fun t => (t, f t), fun x v => lookup_map f x v ts⟩
def Memo.get {f : String → Option Bool} (m : Memo f) (x : String) : Option Bool := (m.list.lookup x).getD (f x)
theorem Memo.get_eq {f : String → Option Bool} (m : Memo f) (x : String) : m.get x = f x := by
  unfold Memo.get
  cases h : m.list.lookup x with
  | none => rfl
  | some v => exact m.right x v h

def Case.works (c : Case) (off : Memo (c.says false)) (on : Memo (c.says true)) : Works Q Seen where
  store q := c.store q.cached
  other k _ := c.other k.type
  on k q := ((if q.cached then on.get k.type else off.get k.type)).getD false
  on_text k x q b h e := by
    have s : c.says q.cached k.type = some b := by
      show (condition k).bind _ = _
      rw [h]; exact e
    cases q with | mk trail cached => cases cached <;> simp_all [Memo.get_eq]
  flag f q := (c.store q.cached).field f == .ofBool true
  flag_store f q b h := by rw [h]; cases b <;> rfl
  query k := { hydrate := fun q => some (.ok q), update := fun acc _ =>
    { trail := acc.trail ++ [k.type], cached := acc.cached || (c.found && k.type == "CachedPostsQueryHydrator") } }
  part k := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun x _ => (x.1, x.2 ++ [k.type]) }
  source k _ := some (List.replicate c.count (k.type, []))
  filter k _ cs := (cs, [(k.type, [])])
  score _ _ cs := cs.map some
  update k x _ := (x.1, x.2 ++ [k.type])
  select _ _ cs := (cs.reverse, [])

def posts (cs : List Seen) : String :=
  let go := fun (out : List (String × Nat)) (c : Seen) =>
    let s := s!"{c.1}:{">".intercalate c.2}"
    match out with | (t, n) :: r => if t = s then (t, n + 1) :: r else (s, 1) :: out | [] => [(s, 1)]
  "; ".intercalate ((cs.foldl go []).reverse.map fun (s, n) => s!"{n} {s}")

def Case.run (c : Case) (w : Wiring) : IO Unit := do
  let types := (w.stages.flatMap (·.2)).map (·.type)
  let types := types.foldr (fun t r => if r.contains t then r else t :: r) []
  let (off, on) := (Memo.of (c.says false) types, Memo.of (c.says true) types)
  let W := c.works off on
  let r := (W.pipeline w).execute {}
  let line := fun b => " ".intercalate ((if b then on.list else off.list).filterMap fun (t, x) => if x.getD false then some t else none)
  IO.println s!"{c.found}|{c.debug}|{c.count}|{line false}|{line true}"
  IO.println <| " | ".intercalate [" ".intercalate r.query.trail, posts r.retrieved, posts r.filtered, posts r.selected,
    " ".intercalate ((w.effects.filter (W.on · r.query)).map (·.type))]
  let all := off.list ++ on.list
  IO.println s!"{(all.filter (·.2.isSome)).length} {all.length} {r.query.cached && off.list != on.list}"

def named : List (String × Text × Wiring) := [("forYou", forYouText, forYou), ("phoenix", phoenixText, phoenix),
  ("rankedFollowing", rankedFollowingText, rankedFollowing), ("following", followingText, following),
  ("reverseChron", reverseChronText, reverseChron), ("phoenixScores", phoenixScoresText, phoenixScores)]

/-- `show`: the six wirings. `types`: the type of each component, stage by stage. `run FILE`: requests. `read FILE`: other texts, each with a pipeline, a constructor, an
`impl`, and the name and text of a constant or two empty parts. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["show"] => for (n, _, w) in named do IO.println s!"{n} | {writeWiring w}"
  | ["types"] => for (n, _, w) in named do
      IO.println s!"{n} | {" | ".intercalate (w.stages.map fun s => " ".intercalate (s.2.map (·.type)))}"
  | ["run", f] =>
    for l in (← IO.FS.readFile f).splitOn "\n" do
      if let [n, seed, found, debug, count] := l.splitOn " " then
        if let some (_, w) := named.lookup n then Case.run ⟨seed.toNat!, found == "1", debug == "1", count.toNat!⟩ w
  | ["read", f] =>
    for t in (← IO.FS.readFile f).splitOn "\x01" do
      if let [n, build, impl, name, value] := t.splitOn "\x02" then
        let some (t, _) := named.lookup n | throw (.userError n)
        let scope := match parseItem value with | some e => (name, e) :: t.scope | none => t.scope
        match parseItem build, parseItem impl with
        | some b, some i => IO.println (match wire { t with build := b, impl := i, scope } with | some w => writeWiring w | none => "refused")
        | _, _ => IO.println "refused"
  | _ => throw (.userError "arguments")
"""


# Two theorems that skip the kernel: `text` parses to the published constructor, and `wire` gives the published wiring.
FORGED = r"""import WiringProof.Published
import Lean
open Lean Elab Command WiringProof
namespace Forged
def text : String := @TEXT@
def wired : Text := { forYouText with impl := @IMPL@ }
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let claim := fun (n : Name) (t : Name) (value left right : Expr) => do
    let ty := mkConst t
    let some' := mkApp2 (mkConst ``Option.some [0]) ty right
    let opt := mkApp (mkConst ``Option [0]) ty
    addDecl <| .thmDecl { name := n, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) opt (mkApp value left) some'
                          value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
  claim `Forged.parses ``Bridge.Rs (mkConst ``parseItem) (mkConst ``text) (mkConst ``WiringProof.Src.rankedFollowingBuild)
  claim `Forged.wires ``Wiring (mkConst ``wire) (mkConst ``wired) (mkConst ``forYou)
end Forged
"""


def replay_forged(lib, build):
    """The kernel must accept both theorems about the published text, and reject each about another text."""
    was = "OrganicSameAuthorAdFilter"
    need(build.count(was) == 1, "cannot forge a constructor with another filter")
    mine, other = "WiringProof.Src.forYouImpl", "WiringProof.Src.rankedFollowingImpl"
    for name, text, impl, bad in [("Real", build, mine, None), ("OtherText", build.replace(was, "AgeFilter"), mine, "Forged.parses"),
                                  ("OtherImpl", build, other, "Forged.wires")]:
        (lib / f"Forged{name}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{build if bad is None else text}"##').replace("@IMPL@", impl))
        run(["lean", "-o", f"Forged{name}.olean", f"Forged{name}.lean"], lib, LEAN_PATH=str(lib))
        done = StageRunner.run(["leanchecker", f"Forged{name}"], lib, ok=False, LEAN_PATH=str(lib))
        need((done.returncode == 0) == (bad is None) and (bad or "") in done.stdout, f"kernel replay of Forged{name}: exit {done.returncode}\n{done.stdout[-2000:]}")


def driver(lib, *args):
    return run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()


# --- Edits ----------------------------------------------------------------------------

LET = "        let {}: Vec<Box<dyn {}<ScoredPostsQuery, PostCandidate>>> = vec!["
# What the edit does: (pipeline, [(old, new)]). Each `old` occurs once in the constructor, the `impl` or the constant.
EDITS = {
    "two sources change places": ("forYou", [
        ("            Box::new(AdsSource { ad_index_client }),\n            Box::new(WhoToFollowSource {\n                who_to_follow_client,\n            }),\n",
         "            Box::new(WhoToFollowSource {\n                who_to_follow_client,\n            }),\n            Box::new(AdsSource { ad_index_client }),\n")]),
    "a filter is missing": ("forYou", [("            Box::new(PushToHomeDedupFilter),\n", "")]),
    "a filter is there twice": ("forYou", [("            Box::new(PushToHomeDedupFilter),\n", "            Box::new(PushToHomeDedupFilter),\n" * 2)]),
    "two side effects change places": ("forYou", [("Box::new(ads_injection_logging),", "Box::new(@),"), ("Box::new(funnel_trace),", "Box::new(ads_injection_logging),"),
                                                  ("Box::new(@),", "Box::new(funnel_trace),")]),
    "the late filters run early": ("forYou", [("        &self.filters\n", "        &self.post_selection_filters\n")]),
    "no dependent query hydrators": ("forYou", [("        &self.dependent_query_hydrators\n", "        &[]\n")]),
    "another limit": ("forYou", [("        params::FOR_YOU_MAX_RESULT_SIZE\n", "        params::RESULT_SIZE\n")]),
    "a limit for the query": ("forYou", [("    fn result_size(&self) -> usize {\n",
        "    fn result_size_for(&self, _query: &ScoredPostsQuery) -> usize {\n        params::RESULT_SIZE\n    }\n\n    fn result_size(&self) -> usize {\n")]),
    "two named sources change places": ("phoenix", [("            thunder_source,\n            popular_posts_source,\n", "            popular_posts_source,\n            thunder_source,\n")]),
    "a named source is missing": ("phoenix", [("            sid_source,\n", "")]),
    "a filter moves to the end": ("phoenix", [("            Box::new(DropDuplicatesFilter),\n", ""), ("            Box::new(FairShareRankingFilter),\n",
        "            Box::new(FairShareRankingFilter),\n            Box::new(DropDuplicatesFilter),\n")]),
    "a filter runs after selection": ("phoenix", [("            Box::new(VideoFilter),\n", ""), ("            Box::new(VFFilter),\n", "            Box::new(VideoFilter),\n            Box::new(VFFilter),\n")]),
    "another client": ("phoenix", [("            Box::new(MutedUserIdsQueryHydrator {\n                socialgraph_client: socialgraph_client.clone(),\n",
                                    "            Box::new(MutedUserIdsQueryHydrator {\n                socialgraph_client: strato_client.clone(),\n")]),
    "clients in another order": ("phoenix", [("VFCandidateHydrator::new(strato_vf_client.clone(), xai_vf_client.clone())", "VFCandidateHydrator::new(xai_vf_client.clone(), strato_vf_client.clone())")]),
    "the unused hydrator is used": ("phoenix", [("        let _impressed_posts_hydrator = ImpressedPostsQueryHydrator {\n            client: impressed_posts_client,\n        };\n",
        "        let query_hydrators: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> = vec![Box::new(ImpressedPostsQueryHydrator {\n            client: impressed_posts_client,\n        })];\n")]),
    "hydrators are not spawned": ("phoenix", [("        Some(Arc::clone(&self.hydrators))\n", "        None\n")]),
    "retrieved posts are always kept": ("phoenix", [("        query.is_debug_request\n", "        true\n")]),
    "early hydrators run late": ("phoenix", [("        &self.post_selection_hydrators\n", "        &self.hydrators\n")]),
    "query hydrators run again": ("phoenix", [("    fn sources(&self)", "    fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {\n        &self.query_hydrators\n    }\n\n    fn sources(&self)")]),
    "fields change places": ("rankedFollowing", [("            filters,\n", "            filters: post_selection_filters,\n"), ("            post_selection_filters,\n", "            post_selection_filters: filters,\n")]),
    "another value of the limit": ("rankedFollowing", [("RANKED_FOLLOWING_MAX_RESULT_SIZE: usize = 38;", "RANKED_FOLLOWING_MAX_RESULT_SIZE: usize = 4;")]),
    "the constant of params": ("phoenixScores", [("const RESULT_SIZE: usize = 2800;", "const RESULT_SIZE: usize = 28;")]),
    "another constructor": ("phoenixScores", [("InNetworkCandidateHydrator)", "InNetworkCandidateHydrator::new(tes_client.clone()))")]),
    "no sources": ("reverseChron", [("        &self.sources\n", "        &[]\n")]),
}
# Edits after which the pipeline is the same.
SAME = {
    "another variable": ("phoenix", [("        let thunder_source = Box", "        let other = Box"), ("            thunder_source,\n", "            other,\n")]),
    "boxed later": ("phoenix", [("        let popular_posts_source = Box::new(PopularPostsSource { popular_posts });\n", "        let popular_posts_source = PopularPostsSource { popular_posts };\n"),
                                ("            popular_posts_source,\n", "            Box::new(popular_posts_source),\n")]),
    "fields in another order": ("phoenix", [("            filters,\n            sources,\n", "            sources,\n            filters,\n")]),
}
# Edits that Rust accepts and Lean must refuse.
REFUSED = {
    "a list that is reversed": ("phoenix", [("        let selector = TopKScoreSelector;\n", "        let mut filters = filters;\n        filters.reverse();\n        let selector = TopKScoreSelector;\n")]),
    "`push`": ("forYou", [("        let sources: Vec", "        let mut query_hydrators = query_hydrators;\n        query_hydrators.pop();\n        let sources: Vec")]),
    "`if`": ("phoenix", [("            filters,\n            sources,\n", "            filters: if thunder_on { filters } else { vec![] },\n            sources,\n"),
                         ("        let selector = TopKScoreSelector;\n", "        let thunder_on = false;\n        let selector = TopKScoreSelector;\n")]),
    "an iterator": ("phoenix", [("            filters,\n            sources,\n", "            filters: filters.into_iter().rev().collect(),\n            sources,\n")]),
    "a statement that is compiled away": ("phoenix", [("        let selector = TopKScoreSelector;\n", "        #[cfg(any())]\n        let filters = vec![];\n        let selector = TopKScoreSelector;\n")]),
    "part of a list": ("phoenix", [("        &self.filters\n", "        &self.filters[1..]\n")]),
    "a getter with a condition": ("phoenix", [("        Some(Arc::clone(&self.hydrators))\n", "        if _query.is_debug_request { None } else { Some(Arc::clone(&self.hydrators)) }\n")]),
    "a limit from the query": ("phoenix", [("    fn result_size(&self) -> usize {\n", "    fn result_size_for(&self, query: &ScoredPostsQuery) -> usize {\n        query.count\n    }\n\n    fn result_size(&self) -> usize {\n")]),
    "`finalize`": ("forYou", [("    fn result_size(&self) -> usize {\n", "    fn finalize(&self, _query: &ScoredPostsQuery, items: &mut Vec<FeedItem>) {\n        items.reverse();\n    }\n\n    fn result_size(&self) -> usize {\n")]),
    "`execute` of its own": ("forYou", [("    fn result_size(&self) -> usize {\n", "    async fn execute(&self, query: ScoredPostsQuery) -> PipelineResult<ScoredPostsQuery, FeedItem> {\n        let mut r = self.execute_stages(query).await;\n        r.selected_candidates.clear();\n        r\n    }\n\n    fn result_size(&self) -> usize {\n")]),
}


def edited(items, pipe, edits):
    """(constructor, impl, name of the constant, constant) after the edits."""
    name = "RANKED_FOLLOWING_MAX_RESULT_SIZE" if pipe == "rankedFollowing" else "phoenixScoresSize" if pipe == "phoenixScores" else ""
    parts = [items[pipe + "Build"], items[pipe + "Impl"], items.get(name, "")]
    for old, new in edits:
        need(sum(p.count(old) for p in parts) == 1, f"{pipe}: cannot edit {old!r}")
        parts = [p.replace(old, new) for p in parts]
    return parts[0], parts[1], "RESULT_SIZE" if pipe == "phoenixScores" else name and "params::" + name, parts[2]


def changed_wirings(up, base, out, items, edits):
    """What compiled Rust says of the pipelines after these edits, one after another. Edits of a constant in
    params/config.rs get a program of their own, because the modules of a program share the constants."""
    groups = {"": {}, "params": {}}
    texts = [edited(items, *e) for e in edits]
    for i, ((pipe, _), t) in enumerate(zip(edits, texts)):
        groups["params" if t[3] and pipe == "rankedFollowing" and t[3] != items["RANKED_FOLLOWING_MAX_RESULT_SIZE"] else ""][f"e{i}"] = (pipe, t[0], t[1], t[3])
    found = {}
    for g, pipes in groups.items():
        if pipes:
            own = {"RANKED_FOLLOWING_MAX_RESULT_SIZE": next(iter(pipes.values()))[3]} if g else None
            program = crate(up, base, out.with_name(out.name + g), pipes, params=limits(up, own))
            found |= dict(l.split(" | ", 1) for l in run([program], base).splitlines())
    return [found[f"e{i}"] for i in range(len(edits))], texts


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    need(not (problems := compare(up)), "\n".join(problems))
    items = upstream_items(up)
    with TemporaryDirectory(prefix="pipeline-wiring-") as folder:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        RunnerComposition.TOP = "WiringProof.Published"
        edits, same, refused = (list(e.values()) for e in (EDITS, SAME, REFUSED))
        # Four processes at most, one thread each.
        with ThreadPoolExecutor(3) as pool, ThreadPoolExecutor(2) as other:
            altered = other.submit(test_compare, up, tmp / "altered")
            compiled = other.submit(RunnerComposition.compile_all, pool, lib)
            base = libraries(up, tmp)
            pipes = {n: (n, items[n + "Build"], items[n + "Impl"], items["phoenixScoresSize"]) for n in PIPES}
            program = crate(up, base, tmp / "published", pipes, requests=True)
            rust_edits, texts = changed_wirings(up, base, tmp / "edits", items, edits + same)
            rust_refused, refused_texts = changed_wirings(up, base, tmp / "refused", items, refused)
            compiled.result()
            (lib / "Driver.lean").write_text(DRIVER)
            lines = [f"{p} {seed} {int(seed % 3 != 1)} {seed % 2} {[1, 20, 7][seed % 3]}" for p in PIPES for seed in range(SEEDS)]
            (tmp / "texts").write_text("\x01".join("\x02".join([e[0], *t]) for e, t in zip(edits + same + refused, texts + refused_texts)))
            for i in range(2):
                (tmp / f"requests{i}").write_text("\n".join(lines[i::2]))
            jobs = [pool.submit(driver, lib, "show"), pool.submit(driver, lib, "types"), pool.submit(driver, lib, "read", tmp / "texts"),
                    *[pool.submit(driver, lib, "run", tmp / f"requests{i}") for i in range(2)]]
            forged = pool.submit(replay_forged, lib, items["rankedFollowingBuild"])
            shown, types, texts_read, *ran = [j.result() for j in jobs]
            forged.result()
            altered = altered.result()
        # The limits of compiled Rust, which must be those of the theorem.
        sizes = {l.split(" | ")[0]: set(l.split(" | ")[13].split()) for l in run([program], tmp, "").splitlines()}
        need(all(len(s) == 1 for s in sizes.values()), f"a limit depends on the query: {sizes}")
        sizes = {n: int(*s) for n, s in sizes.items()}
        proved = re.search(r"^theorem limits : .*? = \[(.*?)\] := by$", read(ROOT / "WiringProof/Published.lean"), re.M | re.S)
        need(proved and re.findall(r'\("(\w+)", (\d+)\)', proved[1]) == [(k, str(sizes[n])) for n, (k, *_) in PIPES.items()],
             f"the theorem `limits` does not have the compiled limits {sizes}")
        constants = {n: " ".join(items[n].split(" =", 1)[1].rstrip("; \n").split()) for n in LIMITS}
        known_limits = {n: (GETTER.search(items[n + "Impl"])[1], sizes[n], constants) for n in PIPES}
        scopes, unclear = test_resolver(up, tmp, known_limits, constants)
        print(f"ok    the embedded text equals upstream. Constructors, clients, names, constants and server.rs fit. {altered} altered copies are noticed")

        wirings = dict(l.split(" | ", 1) for l in shown)
        requests = []
        for half, answers in zip((lines[0::2], lines[1::2]), ran):
            need(len(answers) == 3 * len(half), f"{len(half)} requests, {len(answers)} lines from Lean")
            requests += [(l, *answers[3 * i:3 * i + 3]) for i, l in enumerate(half)]
        output = run([program], tmp, "".join(f"{l.split()[0]}|{r}\n" for l, r, _, _ in requests)).splitlines()
        published = dict(l.split(" | ", 1) for l in output[:6])
        for name in PIPES:
            need(published[name] == wirings[name], f"{name}: the wiring differs\n  rust {published[name]}\n  lean {wirings[name]}")
        count = sum(len(w.split(";")) for l in published.values() for i, w in enumerate(l.split(" | ")) if i < 12 and i not in (4, 5) and w.strip())
        print(f"ok    six pipelines have the same {count} components in compiled Rust and in Lean, made from the same clients, with the same limits and hooks")

        listed = test_inventory(dict(l.split(" | ", 1) for l in types), known_limits)
        print(f"ok    Inventory/pipelines.json has these components in this order, with the conditions of Activation.lean. {listed} altered copies are noticed")
        print(f"ok    its limits are the compiled and proved ones: {', '.join(str(sizes[n]) for n in PIPES)}. In {scopes} other scopes inventory.py finds the "
              f"limit that rustc finds, and it refuses {unclear} unclear ones")

        need(len(output) == 6 + len(requests), f"{len(output) - 6} answers for {len(requests)} requests")
        for (line, _, lean, _), rust in zip(requests, output[6:]):
            need(rust == lean, f"request {line}\n  rust {rust}\n  lean {lean}")
        # The same requests with the conditions of the moment before. A model that asks once per request would do this.
        frozen = run([program], tmp, "".join(f"{l.split()[0]}|{r.rsplit('|', 1)[0]}|{r.split('|')[3]}\n" for l, r, _, _ in requests)).splitlines()[6:]
        early = sum(a != b for a, b in zip(output[6:], frozen))
        need(early, "it does not matter when a condition is asked")
        known, asked = (sum(int(s.split()[i]) for *_, s in requests) for i in (0, 1))
        moved = sum(s.endswith("true") for *_, s in requests)
        need(moved and known == asked, f"{moved} requests in which conditions move, {known} of {asked} conditions decided")
        print(f"ok    {len(requests)} requests give the same response and start the same side effects. {known} of {asked} conditions were decided "
              f"by their text. In {moved} requests some of them change once cached posts are found, and {early} responses would differ without that")

        n, m = len(edits), len(edits) + len(same)
        for what, (pipe, _), rust, lean in zip([*EDITS, *SAME], edits + same, rust_edits, texts_read):
            need(rust == lean, f"{what}: Rust and Lean differ\n  rust {rust}\n  lean {lean}")
            need((rust != published[pipe]) == (what in EDITS), f"{what}: the wiring of {pipe} {'does not change' if what in EDITS else 'changes'}")
        print(f"ok    {n} edits change the wiring in Rust, and Lean reads the same change. {len(same)} edits change nothing in both")
        for what, lean in zip(REFUSED, texts_read[m:]):
            need(lean == "refused", f"{what}: Lean accepts it: {lean}")
        visible = sum(r != published[p] for (p, _), r in zip(refused, rust_refused))
        print(f"ok    {len(refused)} edits that Rust accepts are refused by Lean. {visible} of them change what the getters return")
        need(len(texts_read) == m + len(refused), "a text was not read")
        print("ok    the kernel accepts the claims of WiringProof about the published text, and rejects the same claims about another constructor or impl")
    print(f"PASS  {time.monotonic() - start:.0f} s")


SEEDS = 100

if __name__ == "__main__":
    main()
