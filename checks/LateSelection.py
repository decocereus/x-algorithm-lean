#!/usr/bin/env python3
"""Check LateSelection.lean against an upstream checkout.

    python3 -B checks/LateSelection.py /path/to/x-algorithm

1. The Rust that the late part of the proof embeds or reuses must equal upstream byte for byte: the five filters and what they call, `Filter::run`, the selector, the
   runner, the constructor and the late hydrators. Altered copies must fail. The texts of the five scorers are compared by checks/FiveScorers.py.
2. Upstream's five filter files, top_k_score_selector.rs, video_carousel.rs, selector.rs, filter.rs and the params are compiled unchanged. The pipeline's own `select`,
   `run_filters`, `filter_post_selection`, the constructor's list of late filters and the lines of `execute_stages` from the selection to the cut are cut from their
   files. Stand-ins replace the rest: the feature table, statistics, enums of other crates, and one hydrator that writes what the case says.
   The tests of these files are run, except those of video_carousel.rs.
3. Each case goes through that program and through the parsed texts in Lean, on binary64. They must agree on both lists of the selection, on the counts of each
   filter that ran, in order, on the kept and removed posts, on the result, on the left-over posts and on the videos in the query. Lean gets one thing from Rust: which
   posts `select_videos` picked. It gets the arguments too, and stops if its own are not the same.
4. The made-up requests of LateSelection.lean must give in Rust what the theorems say. Upstream's drop_duplicates_filter.rs and retweet_deduplication_filter.rs, which run before
   the scorers, are compiled unchanged too. They must keep all posts of the request with 51 different posts, and must remove one of the other 51.
5. Each edit of the Rust must change what the program does. The edited text must break the proof about it, and the parsed edited text must give what edited Rust gives.

NaN: `select` may panic or give any order then, so no case has a NaN before the selection. Cases that start after the selection have some.
The proofs are not compiled here as a whole. VerifyAll.py does that. Needs lean and rustc on PATH, and the Python standard library. Work happens in a temporary folder.
LATE_WORKERS is the number of programs that run at the same time, 3 if it is not set.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import shutil
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Hydration
import PipelineWiring
import StageRunner
import TopKSelection as Top
from TopKSelection import INF, NAN, SWITCHES, bits, fail, read, run

ROOT = Path(__file__).resolve().parent.parent
WORKERS = int(os.environ.get("LATE_WORKERS", 3))
FILTERS = "home-mixer/filters/"
FILES = {n: f"{FILTERS}{n}.rs" for n in ["vf_filter", "ancillary_vf_filter", "ancestor_video_filter", "dedup_conversation_filter", "video_carousel_filter"]}
# The two filters before the scorers that remove copies. They are run on the examples with 51 posts and are no part of the late stage.
EARLY = {n: f"{FILTERS}{n}.rs" for n in ["drop_duplicates_filter", "retweet_deduplication_filter"]}
FILTER, RUNNER = "candidate-pipeline/filter.rs", StageRunner.RUNNER
PIPELINE = "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"
SAFETY, QUERY, PARAM = "home-mixer/models/brand_safety.rs", Top.QUERY, "home-mixer/params/param.rs"
OWN, SHARED = "LateSelectionProof/Source.lean", "Bridge/SourceFilters.lean"
# Lean file, lean name, upstream file, start of the item
ITEMS = [
    (OWN, "filterRun", FILTER, "    fn run("),
    (OWN, "filterStat", FILTER, "    fn stat("),
    (OWN, "alwaysOn", FILTER, "    fn enable("),
    (OWN, "ancestorOn", FILES["ancestor_video_filter"], "    fn enable("),
    (OWN, "carouselOn", FILES["video_carousel_filter"], "    fn enable("),
    (OWN, "carouselFilter", FILES["video_carousel_filter"], "    fn filter("),
    (OWN, "showsCarouselVideo", Top.CAROUSEL, "pub(crate) fn shows_carousel_video("),
    (OWN, "md5Hashes", Top.CAROUSEL, "fn md5_hashes("),
    (OWN, "resultSize", Top.CONFIG, "pub const RESULT_SIZE"),
    (SHARED, "vfFilter", FILES["vf_filter"], "    fn filter("),
    (SHARED, "shouldDropAction", FILES["vf_filter"], "pub(crate) fn should_drop_action("),
    (SHARED, "ancillaryVfFilter", FILES["ancillary_vf_filter"], "    fn filter("),
    (SHARED, "ancestorVideoFilter", FILES["ancestor_video_filter"], "    fn filter("),
    (SHARED, "dedupConversationFilter", FILES["dedup_conversation_filter"], "    fn filter("),
    (SHARED, "getConversationId", FILES["dedup_conversation_filter"], "fn get_conversation_id("),
    (SHARED, "dropDuplicatesFilter", EARLY["drop_duplicates_filter"], "    fn filter("),
    (SHARED, "deduplicate", EARLY["drop_duplicates_filter"], "pub(crate) fn deduplicate("),
    (SHARED, "retweetDedupFilter", EARLY["retweet_deduplication_filter"], "    fn filter("),
]
PLACE = {name: (path, first) for _, name, path, first in ITEMS}
PLACE["topKCandidates"] = (Top.CONFIG, "pub const TOP_K_CANDIDATES_TO_SELECT")
# Text that no item holds and the proofs rely on. Each occurs once in its file, not counting tests.
FIXED = [
    (FILTER, "pub struct FilterResult<C> {\n    pub kept: Vec<C>,\n    pub removed: Vec<C>,\n}\n"),
    (FILES["vf_filter"], "impl Filter<ScoredPostsQuery, PostCandidate> for VFFilter {\n    fn filter(\n"),
    (FILES["ancillary_vf_filter"], "impl Filter<ScoredPostsQuery, PostCandidate> for AncillaryVFFilter {\n    fn filter(\n"),
    (FILES["dedup_conversation_filter"], "impl Filter<ScoredPostsQuery, PostCandidate> for DedupConversationFilter {\n    fn filter(\n"),
    (FILES["ancestor_video_filter"], "impl Filter<ScoredPostsQuery, PostCandidate> for AncestorVideoFilter {\n    fn enable("),
    (FILES["video_carousel_filter"], "impl Filter<ScoredPostsQuery, PostCandidate> for VideoCarouselFilter {\n    fn enable("),
    # The two that remove copies have no `enable` of their own, and the constructor lists them among the first filters.
    (EARLY["drop_duplicates_filter"], "impl Filter<ScoredPostsQuery, PostCandidate> for DropDuplicatesFilter {\n    fn filter(\n"),
    (EARLY["retweet_deduplication_filter"], "impl Filter<ScoredPostsQuery, PostCandidate> for RetweetDeduplicationFilter {\n    fn filter(\n"),
    (PIPELINE, "        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![\n            Box::new(DropDuplicatesFilter),\n"),
    (PIPELINE, "            Box::new(OONNsfwSimclustersFilter),\n            Box::new(RetweetDeduplicationFilter),\n            Box::new(IneligibleSubscriptionFilter),\n"),
    # `==` on a verdict is the derived one, and `get` of a cell gives what `set` put there.
    (SAFETY, "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]\n#[repr(i32)]\npub enum BrandSafetyVerdict {\n"
             "    #[default]\n    Unspecified = 0,\n    Safe = 1,\n    LowRisk = 2,\n    MediumRisk = 3,\n    HighRisk = 4,\n}\n"),
    (QUERY, "    pub video_carousel: Arc<OnceLock<Vec<PostCandidate>>>,\n"),
    (QUERY, "            video_carousel: Arc::new(OnceLock::new()),\n"),
]
# The published values that notes/LateSelection.md names.
DEFAULTS = {"EnableVideoCarousel": "false", "EnableVideoCarouselTakeFromFeed": "false", "VideoCarouselPosition": "6", "VideoCarouselExtraCandidates": "30",
            "EnableVideoCarouselHighRiskFilter": "true", "EnableVideoCarouselMediumRiskFilter": "true", "EnableVideoCarouselAuthorDedupe": "true",
            "VideoCarouselSemanticIdDedupeLevels": "3", "EnableVideoCarouselEmbeddingDedupe": "true", "VideoCarouselEmbeddingDedupeThreshold": "0.75",
            "VideoCarouselExcludedSafetyLabels": "[]"}
LIST = re.compile(r"        let post_selection_filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = (vec!\[\n.*?\n        \]);\n", re.S)
NAMES = ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"]


# --- Source text ------------------------------------------------------------------

ENTRY = re.compile(r'^(?:late|rust)_item (\w+) r##"(.*?)"##$', re.M | re.S)


def shipped(text):
    return text.split("#[cfg(test)]")[0]


def writers(up, root):
    """The late hydrators that Response.lean lists, and upstream's: the type and the name of the function that writes to a post."""
    lists = read(root / "LateSelectionProof/Response.lean")
    named = re.findall(r'\("(\w+)", (\w+), (update|apply)Writes (\w+)\)', lists[lists.index("def lateWriters"):lists.index("def selectionFields")])
    found = {}
    for path in sorted((up / Hydration.PUBLISHED).glob("*.rs")):
        for trait, name, body in Hydration.impls(Hydration.shipped(path)):
            if trait in ("Hydrator", "TwoPhaseHydrator"):
                fn = "update" if trait == "Hydrator" else "apply"
                found[re.sub(r"<.*", "", name)] = (Hydration.camel(path.stem, fn), fn)
    return [f"the late hydrator {t} is read as {a}" for t, a, kind, b in named if a != b or found.get(t) != (a, kind)] + ([] if len(named) == 12 else ["not 12 late hydrators"])


def compare(up, root):
    """Problems found when comparing the embedded text with upstream."""
    problems = []
    for file, name, path, first in ITEMS:
        try:
            if [t for n, t in ENTRY.findall(read(root / file)) if n == name] != [Top.cut(read(up / path), first, path)]:
                problems.append(f"{name} differs from {path}")
        except (OSError, ValueError) as e:
            problems.append(str(e))
    for path, text in FIXED:
        if shipped(read(up / path)).count(text) != 1:
            problems.append(f"{path} does not have {text.strip().splitlines()[0]!r}")
    known = [name for file, name, _, _ in ITEMS if file == OWN]
    for path in [root / "LateSelection.lean", *sorted((root / "LateSelectionProof").glob("*.lean"))]:
        names = re.findall(r"^\s*\w+_items?\s+(\w+)", read(path), re.M)
        if names != (known if path.name == "Source.lean" else []):
            problems.append(f"{path.name} embeds {names}")
    if (listed := LIST.findall(read(up / PIPELINE))) and re.findall(r"Box::new\((\w+)\)", listed[0]) != NAMES or len(listed) != 1:
        problems.append("the constructor lists other late filters")
    return problems + writers(up, root)


def test_compare(up, tmp):
    """Every altered copy must be rejected. Returns how many there were."""
    root, src, count = tmp / "repo", tmp / "upstream", 0
    shutil.copytree(ROOT / "LateSelectionProof", root / "LateSelectionProof")
    (root / "Bridge").mkdir()
    for file in ["LateSelection.lean", SHARED]:
        shutil.copy(ROOT / file, root / file)
    shutil.copytree(up / Hydration.PUBLISHED, src / Hydration.PUBLISHED)
    for path in {p for _, _, p, _ in ITEMS} | {p for p, _ in FIXED} | {PIPELINE}:
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    if problems := compare(src, root):
        fail(problems[0])

    def other(text):
        middle = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        return text[:middle] + text[middle].swapcase() + text[middle + 1:]

    vf, ads = '("VFCandidateHydrator", vfUpdate, updateWrites vfUpdate)', '("AncestorVideoHydrator", ancestorVideoUpdate, updateWrites ancestorVideoUpdate)'
    changes = [(root / "LateSelection.lean", "namespace LateSelection\n", 'namespace LateSelection\nrust_item own r##"fn f() {}"##\n'),
               (src / PIPELINE, "            Box::new(VFFilter),\n            Box::new(AncillaryVFFilter),\n", "            Box::new(AncillaryVFFilter),\n            Box::new(VFFilter),\n"),
               (root / "LateSelectionProof/Response.lean", ads, ads.replace("ancestorVideoUpdate", "vfUpdate")),
               (root / "LateSelectionProof/Response.lean", vf, vf.replace("VFCandidateHydrator", "VideoMediaHydrator"))]
    changes += [(src / path, text, other(text)) for path, text in FIXED]
    for file, name, path, first in ITEMS:
        text = Top.cut(read(up / path), first, path)
        # Some texts occur in several files, and `enable` of the trait is short.
        where = lambda t: f'{name} r##"{t}"##'
        changes += [(root / file, where(text), where(other(text))), (src / path, text, other(text))]
        if "\n" in text:
            changes.append((root / file, where(text), where(text.replace("\n", "\r\n"))))
    for path, old, new in changes:
        before = path.read_bytes()
        if before.decode().count(old) != 1 or old == new:
            fail(f"cannot alter {path.name}: {old[:60]!r}")
        path.write_bytes(before.decode().replace(old, new).encode())
        if not compare(src, root):
            fail(f"a change to {path.name} is not noticed: {old[:60]!r}")
        path.write_bytes(before)
        count += 1
    return count


# --- Cases ------------------------------------------------------------------------

LATE = ["no_videos", "feed", "high", "medium", "author", "embed", "direct"]
ON = dict(for_you=True, eligible=True, on=True)
ACTIONS = ["-", "Allow", "Interstitial", "Avoid", "Downrank", "Drop", "Tombstone", "NotEvaluated"]
VERDICTS = ["-", "Unspecified", "Safe", "LowRisk", "MediumRisk", "HighRisk"]


def request(**more):
    """A request with the published values, except that `ON` switches the carousel on. `direct` starts after the selection."""
    return {**dict.fromkeys(SWITCHES + LATE, False), "for_you": True, "high": True, "medium": True, "author": True, "embed": True, "extras": 30, "weights": (1.0, 0.0),
            "seen": [], "position": 6, "levels": 3, "threshold": 0.75, "excluded": [], **more}


def post(id, score=None, **more):
    return {**Top.post(id, score), "ancestors": [], "vertical": True, "author": id, "media_id": None, "hashes": None, "action": "-", "ancillary": None, "above": None,
            "verdict": "Safe", "labels": [], **more}


def video(id, score, open=0.5, **more):
    return post(id, score, has_video=True, open=open, **more)


def fifty_one(score):
    """`rows51` of LateSelectionProof/Examples.lean. For the late stage only: 2 and 30 repost one post, so `RetweetDeduplicationFilter` would remove 30."""
    rows = [post(i, score(i), ancestors=[i - 10, 1] if i in (11, 21, 31) else [40] if i in (42, 44) else [7] if i == 17 else [], retweet=900 if i in (2, 30) else None,
                 action="Drop" if i in (3, 7) else "Tombstone" if i in (12, 20) else "NotEvaluated" if i in (33, 41) else "Allow" if i == 5 else "-",
                 ancillary=True if i in (8, 9, 22, 34) else False if i == 6 else None, above=True if i in (15, 25, 35) else False if i == 16 else None) for i in range(1, 52)]
    for i in range(0, 48, 2):
        rows[i], rows[i + 1] = rows[i + 1], rows[i]
    return rows


def distinct():
    """`distinct51` of LateSelectionProof/Examples.lean: 51 posts with different ids and originals. None is a repost or a reply."""
    rows = [post(i, 100.0 - i, action="Drop" if i in HIDDEN else "-") for i in range(1, 52)]
    for i in range(0, 50, 2):
        rows[i], rows[i + 1] = rows[i + 1], rows[i]
    return rows


HIDDEN = list(range(2, 39, 2))
SEEN = [i for i in range(1, 51) if i not in HIDDEN]
GONE = [3, 7, 12, 20, 33, 41, 8, 9, 22, 34, 15, 25, 35, 11, 21, 30, 31, 42, 44]
STAY = [i for i in range(1, 51) if i not in GONE]
# The same if only the visibility hydrator ran, so that no post is known to have a video above it.
GONE_VF = [i for i in GONE if i not in (15, 25, 35)]
STAY_VF = [i for i in range(1, 51) if i not in GONE_VF]
SHADOW = [post(1, -1.0), video(2, 9.0, ancestors=[1], only=True), post(3, -2.0)]
FEED = [video(1, 9.0), video(2, 8.0), video(3, 7.0, media_id=77), video(4, 6.0, verdict="HighRisk"), video(5, 5.0, labels=[2]), video(6, 4.0), video(7, 3.0, media_id=77)]
# Requests of LateSelectionProof/Examples.lean: selected, non_selected, kept, removed, result.
EXAMPLES = {
    # The published switches, and posts that the filters which remove copies would all keep.
    "no_refill_distinct": (request(), distinct(), [list(range(1, 51)), [51], SEEN, HIDDEN, SEEN]),
    # Three requests for the late stage only.
    "fifty_one_posts": (request(no_videos=True), fifty_one(lambda i: 50.0 if i == 51 else 100.0 - i), [list(range(1, 51)), [51], STAY, GONE, STAY]),
    "fifty_one_posts, three without a score": (request(no_videos=True), fifty_one(lambda i: 100.0 - i if i < 49 else None), [list(range(1, 51)), [51], STAY, GONE, STAY]),
    "fifty_one_through_the_pipeline": (request(no_videos=True), [{**p, "above": None} for p in fifty_one(lambda i: 100.0 - i if i < 49 else None)],
                                       [list(range(1, 51)), [51], STAY_VF, GONE_VF, STAY_VF]),
    "missing_score_wins": (request(), [post(1, -1.0), post(2, ancestors=[1]), post(3, -2.0)], [[1, 3, 2], [], [2, 3], [1], [2, 3]]),
    "copy_removes_conversation, on": (request(extras=3, **ON), SHADOW, [[1, 3, 2], [2], [3], [1, 2], [3]]),
    "copy_removes_conversation, off": (request(extras=3), SHADOW, [[1, 3], [2], [1, 3], [], [1, 3]]),
    "flag_from_before, on": (request(extras=0, **ON), [post(1, 5.0, extra=True), post(2, 4.0)], [[1, 2], [], [2], [1], [2]]),
    "flag_from_before, off": (request(extras=0), [post(1, 5.0, extra=True), post(2, 4.0)], [[1, 2], [], [1, 2], [], [1, 2]]),
    "feed_gets_shorter": (request(feed=True, position=2, excluded=[2], extras=0, **ON), FEED, [[1, 2, 3, 4, 5, 6, 7], [], [1, 4, 5], [2, 3, 6, 7], [1, 4, 5]]),
    "feed_gets_shorter, off": (request(position=2, excluded=[2], extras=0, **ON), FEED, [[1, 2, 3, 4, 5, 6, 7], [], [1, 2, 3, 4, 5, 6, 7], [], [1, 2, 3, 4, 5, 6, 7]]),
    "order_of_filters": (request(), [post(1, 5.0, action="Drop"), post(2, 4.0, ancestors=[1])], [[1, 2], [], [2], [1], [2]]),
}


def cases():
    """[(request, posts)]"""
    r = random.Random(706805)
    out = [(q, posts) for q, posts, _ in EXAMPLES.values()]
    # The conditions of each post on its own, and equal, zero and missing scores in one conversation.
    out += [(request(direct=True, no_videos=n), [post(i, 1.0, action=a) for i, a in enumerate(ACTIONS)] + [post(20 + i, 1.0, ancillary=x, above=y) for i, (x, y) in
            enumerate((x, y) for x in (None, False, True) for y in (None, False, True))]) for n in (False, True)]
    pairs = [None, 0.0, -0.0, 1.0, -1.0, INF, -INF, NAN]
    out += [(request(direct=True), [p for i, (a, b) in enumerate((a, b) for a in pairs for b in pairs) for p in (post(2 * i, a, ancestors=[1000 + i]), post(2 * i + 1, b, ancestors=[5000, 1000 + i]))])]
    # Exactly 34, 35 and 36 posts are kept, and 50 are selected of 60.
    out += [(request(), [post(i, float(i % 7), action="Drop" if i % 60 >= 60 - k else "-") for i in range(50)]) for k in (24, 25, 26)]
    out += [(request(), [post(i, float((i * 7) % 11), ancillary=i % 3 == 0) for i in range(60)])]
    # A pool that starts at the place of the carousel or after 35 posts, with 38 videos in the feed.
    feed = [video(i, 100.0 - i, open=i / 64, media_id=i % 30, hashes=[f"h{i % 11}", "x" + str(i)] if i % 4 == 0 else None, author=i % 13, verdict=VERDICTS[i % 6], labels=[i % 5] if i % 3 == 0 else [])
            for i in range(38)]
    more = [video(100 + i, 1.0 - i, open=i / 9, only=i % 2 == 0, sources="PMO"[i % 3]) for i in range(20)]
    for q in [{}, {"feed": True}, {"feed": True, "position": 0}, {"feed": True, "position": 1}, {"feed": True, "position": 40}, {"feed": True, "high": False}, {"feed": True, "medium": False},
              {"high": False, "medium": False}, {"feed": True, "high": False, "medium": False, "author": False}, {"excluded": [0, 3], "feed": True}, {"embed": False, "levels": 1, "feed": True},
              {"moe_only": True}, {"popular_only": True, "feed": True}, {"moe_only": True, "sid": True}, {"seen": [101, 7, 103], "feed": True}, {"extras": 2}, {"extras": 0},
              {"bottom": True}, {"hidden": True}, {"eligible": False}, {"for_you": False}, {"on": False}]:
        out.append((request(**{**ON, **q}), feed + more))
    for n in range(90):
        size = r.choice([3, 6, 12, 40, 55, 64, 75])
        direct = n % 6 == 0
        q = request(direct=direct, extras=r.choice([0, 2, 5, 30]), seen=r.sample(range(80), 5), position=r.choice([0, 1, 2, 6, 6, 50]), excluded=r.sample(range(5), r.choice([0, 0, 1, 2])),
                    levels=r.choice([0, 1, 3]), threshold=r.choice([0.75, 0.0, 1.0]), weights=r.choice([(1.0, 0.0), (0.0, 0.0), (0.5, 0.25)]),
                    **{k: r.random() < (0.85 if k in ON else 0.2) for k in SWITCHES}, **{k: r.random() < 0.5 for k in LATE[:-1]})
        ids = r.sample(range(80), size)
        scores = [None, 0.0, -0.0, INF, -INF, *([NAN] if direct else [])]
        out.append((q, [post(i, r.choice(scores + [float(r.randrange(-4, 5))] * 6 + [r.random()] * 3), retweet=r.choice([None] * 4 + [r.randrange(80)]), reply=r.choice([None] * 7 + [4]),
                             has_video=r.random() < .7, media=r.choice([None, 1, 1, 2]), only=r.random() < .15, extra=r.random() < (.4 if direct else .05),
                             sources="".join(r.choices("PMO", k=r.choice([0, 0, 1, 1, 2]))), open=r.choice([None, r.random(), r.random(), 0.5]), weighted=r.choice([None, r.random()]),
                             ancestors=r.choices(range(80), k=r.choice([0, 0, 1, 2, 3])) if r.random() < .5 else [], vertical=r.random() < .85, author=r.randrange(40),
                             media_id=r.choice([None, r.randrange(20)]), hashes=r.choice([None, [], [f"h{r.randrange(9)}"], [f"h{r.randrange(9)}", f"h{r.randrange(9)}"]]),
                             action=r.choice(ACTIONS + ["-"] * 9), ancillary=r.choice([None, None, None, False, True]), above=r.choice([None, None, None, False, True]),
                             verdict=r.choice(VERDICTS + ["Safe"] * 8), labels=r.choices(range(5), k=r.choice([0, 0, 0, 1, 2]))) for i in ids]))
    return out


def encode(items):
    num, opt = (lambda x: "-" if x is None else str(bits(x))), (lambda x: "-" if x is None else str(int(x)))
    many = lambda xs: "-" if xs is None else ",".join(map(str, xs)) or "+"
    lines = []
    for q, posts in items:
        head = ["".join(str(int(q[k])) for k in SWITCHES + LATE), str(q["extras"]), num(q["weights"][0]), num(q["weights"][1]), many(q["seen"]), str(q["position"]), str(q["levels"]),
                num(q["threshold"]), many(q["excluded"])]
        lines.append(";".join([" ".join(head)] + [" ".join([
            str(c["id"]), opt(c["retweet"]), opt(c["reply"]), num(c["score"]), opt(c["has_video"]), opt(c["media"]), opt(c["only"]), opt(c["extra"]), c["sources"] or "-", num(c["open"]),
            num(c["weighted"]), many(c["ancestors"]), opt(c["vertical"]), str(c["author"]), opt(c["media_id"]), many(c["hashes"]), c["action"], opt(c["ancillary"]), opt(c["above"]), c["verdict"],
            many(c["labels"])]) for c in posts]))
    return "\n".join(lines) + "\n"


# --- Compiled Rust ------------------------------------------------------------------

ATTRIBUTES = Top.ATTRIBUTES
# Upstream's tests of the carousel filter also name a source that no compiled filter names.
SERVED = "ForYouPhoenixRetrievalMoe }"
if Top.CRATES["xai_home_mixer_proto"].count(SERVED) != 1:
    fail("the sources of TopKSelection.py have changed")
CRATES = {
    **Top.CRATES,
    "xai_home_mixer_proto": Top.CRATES["xai_home_mixer_proto"].replace(SERVED, "ForYouPhoenixRetrievalMoe, ForYouPhoenixRetrieval }"),
    "rustc_hash": """pub type FxHashMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<std::collections::hash_map::DefaultHasher>>;
""",
    "xai_visibility_filtering": """pub mod models {
    #[derive(Clone, Debug, PartialEq)] pub struct DropReason {}
    #[derive(Clone, Debug, PartialEq)] pub enum Action { Allow, Interstitial, Avoid, Downrank, Drop(DropReason), Tombstone, NotEvaluated }
}
""",
    "xai_x_thrift": "pub mod tweet_safety_label { #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct SafetyLabelType(pub i32); }\n",
}
LABELS = """pub mod types {
    use xai_x_thrift::tweet_safety_label::SafetyLabelType;
    pub struct Meta { pub ident: &'static str, pub label_type: SafetyLabelType }
    static METAS: [Meta; 5] = [Meta { ident: "L0", label_type: SafetyLabelType(0) }, Meta { ident: "L1", label_type: SafetyLabelType(1) }, Meta { ident: "L2", label_type: SafetyLabelType(2) },
        Meta { ident: "L3", label_type: SafetyLabelType(3) }, Meta { ident: "L4", label_type: SafetyLabelType(4) }];
    pub fn safety_label_metas() -> &'static [Meta] { &METAS }
}
"""
# The crate of the pipeline. SELECT, RUNFILTERS and LATEFILTERS are upstream's methods, and STAGES are its lines from the selection to the cut.
CRATE = (Top.PIPELINE
         .replace("pub enum PipelineStage { Selector }", "pub enum PipelineStage { Selector, PostSelectionFilter }")
         .replace("pub fn finish_with_input(self, n: usize)", "pub fn finish_filter(self, a: usize, b: usize) { calls::log(format!(\"finish {a} {b}\")) }\n        pub fn finish_with_input(self, n: usize)")
         .replace("pub struct ComponentStats;", """pub struct StageStats;
    impl StageStats {
        pub fn begin(_: crate::candidate_pipeline::PipelineStage) -> Self { Self }
        pub fn record_components(&self, all: usize, on: usize) { calls::log(format!("components {all} {on}")) }
        pub fn finish_with_size(self, _: usize) {}
        pub fn finish_filters(self, _: usize, _: usize) {}
    }
    pub struct ComponentStats;""") + """
#[path = "FILTER"] pub mod filter;
pub mod late {
    use crate::{candidate_pipeline::*, filter::Filter, pipeline_summary::StageStats, selector::{Selector, SelectResult}};
    pub trait Late<Q: PipelineQuery, C: PipelineCandidate> {
        fn selector(&self) -> &dyn Selector<Q, C>;
        fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>];
        fn result_size(&self) -> usize;
        fn result_size_for(&self, _query: &Q) -> usize {
            self.result_size()
        }
        fn hydrate_post_selection(&self, query: &Q, candidates: Vec<C>) -> Vec<C>;
SELECT
RUNFILTERS
LATEFILTERS
        /// What the lines leave: the selection, the result, the removed posts and the others.
        fn from_the_selection(&self, hydrated_query: Q, scored_candidates: Vec<C>, direct: bool) -> (SelectResult<C>, Vec<C>, Vec<C>, Vec<C>, Vec<C>, Q) {
            let mut filtered_candidates: Vec<C> = Vec::new();
            let seen = if direct { SelectResult { selected: scored_candidates.clone(), non_selected: vec![] } } else { self.select(&hydrated_query, scored_candidates.clone()) };
            calls::SEEN.with(|v| v.borrow_mut().clear());
            let select = |q: &Q, cs: Vec<C>| if direct { SelectResult { selected: cs, non_selected: vec![] } } else { self.select(q, cs) };
STAGES
            (seen, all_kept, final_candidates, filtered_candidates, non_selected_candidates, hydrated_query)
        }
    }
}
""")
EXTRA_FIELDS = """pub visibility_action: Option<xai_visibility_filtering::models::Action>, pub drop_ancillary_posts: Option<bool>,
            pub ancestor_has_video: Option<bool>, pub brand_safety_verdict: Option<crate::models::brand_safety::BrandSafetyVerdict>, pub safety_labels: Vec<SafetyLabelInfo>,
            pub video_carousel_extra: bool,"""
HOME = (Top.HOME
        .replace("pub video_carousel_extra: bool,", EXTRA_FIELDS)
        .replace("        #[derive(Clone, Copy, Debug, PartialEq)] pub struct RetrievalSource",
                 "        #[derive(Clone, Debug)] pub struct SafetyLabelInfo { pub label_type: xai_x_thrift::tweet_safety_label::SafetyLabelType }\n"
                 "        #[derive(Clone, Copy, Debug, PartialEq)] pub struct RetrievalSource")
        .replace("pub mod models {\n", "pub mod models {\n    pub mod brand_safety {\nVERDICT\n    }\n", 1)
        .replace("pub video_carousel_ctr_model:", "pub exclude_videos: bool, pub video_carousel: Arc<OnceLock<Vec<crate::models::candidate::PostCandidate>>>,\n            pub video_carousel_ctr_model:")
        # The filter calls `select_videos` here, which calls upstream's function and notes the arguments and the answer.
        .replace('#[path = "CAROUSEL"] pub mod video_carousel;', '''#[path = "CAROUSEL"] pub mod upstream_carousel;
    pub mod video_carousel {
        use crate::models::candidate::PostCandidate;
        pub(crate) use super::upstream_carousel::*;
        pub(crate) fn select_videos<'a>(candidates: impl IntoIterator<Item = &'a PostCandidate>, main_feed: &'a [PostCandidate], scoring: &CarouselScoring, authors: bool,
            levels: usize, threshold: Option<f64>) -> Vec<PostCandidate> {
            let pool: Vec<&PostCandidate> = candidates.into_iter().collect();
            let ids = |cs: Vec<&PostCandidate>| cs.iter().map(|c| format!("{}:{}", c.tweet_text, c.video_carousel_extra as u8)).collect::<Vec<_>>().join(" ");
            crate::ARGUMENTS.with(|v| *v.borrow_mut() = format!("{}/{}/{} {levels} {}", ids(pool.clone()), ids(main_feed.iter().collect()), authors as u8,
                threshold.map_or("-".into(), |x| x.to_bits().to_string())));
            let picked = super::upstream_carousel::select_videos(pool, main_feed, scoring, authors, levels, threshold);
            crate::PICKED.with(|v| *v.borrow_mut() = ids(picked.iter().collect()));
            picked
        }
    }''')
        + "thread_local! { pub static ARGUMENTS: std::cell::RefCell<String> = Default::default(); pub static PICKED: std::cell::RefCell<String> = Default::default(); }\n"
        + "pub mod filters {\n" + "\n".join(f'    #[path = "{n.upper()}"] pub mod {n};' for n in [*FILES, *EARLY]) + "\n}\n")
DRIVER = """
use filters::{ancestor_video_filter::AncestorVideoFilter, ancillary_vf_filter::AncillaryVFFilter, dedup_conversation_filter::DedupConversationFilter, vf_filter::VFFilter, video_carousel_filter::VideoCarouselFilter};
use filters::{drop_duplicates_filter::DropDuplicatesFilter, retweet_deduplication_filter::RetweetDeduplicationFilter};
use models::{brand_safety::BrandSafetyVerdict, candidate::*, query::*};
use xai_candidate_pipeline::{filter::Filter, late::Late, selector::Selector};
use xai_home_mixer_proto::ServedType::*;
use xai_visibility_filtering::models::{Action, DropReason};
fn opt<T: std::str::FromStr>(s: &str) -> Option<T> { if s == "-" { None } else { s.parse().ok().or_else(|| panic!("{s}")) } }
fn num(s: &str) -> Option<f64> { opt::<u64>(s).map(f64::from_bits) }
fn yes(s: &str) -> Option<bool> { opt::<u8>(s).map(|x| x == 1) }
fn many(s: &str) -> Option<Vec<String>> { match s { "-" => None, "+" => Some(vec![]), _ => Some(s.split(',').map(String::from).collect()) } }
fn numbers<T: std::str::FromStr>(s: &str) -> Vec<T> { many(s).unwrap_or_default().iter().filter_map(|x| opt(x)).collect() }
/// The posts before the selection, and what the late hydrators write to each.
struct Phoenix { selector: top_k::TopKScoreSelector, filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>>, found: Vec<PostCandidate> }
fn hydrated(c: &PostCandidate, f: &PostCandidate) -> PostCandidate {
    PostCandidate { visibility_action: f.visibility_action.clone(), drop_ancillary_posts: f.drop_ancillary_posts, ancestor_has_video: f.ancestor_has_video, brand_safety_verdict: f.brand_safety_verdict,
        safety_labels: f.safety_labels.clone(), video_media_id: f.video_media_id, video_md5_hashes: f.video_md5_hashes.clone(), ..c.clone() }
}
impl Late<ScoredPostsQuery, PostCandidate> for Phoenix {
    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, PostCandidate> { &self.selector }
    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] { &self.filters }
RESULTSIZE
    fn hydrate_post_selection(&self, _: &ScoredPostsQuery, cs: Vec<PostCandidate>) -> Vec<PostCandidate> {
        cs.iter().map(|c| hydrated(c, &self.found[c.tweet_text.parse::<usize>().unwrap()])).collect()
    }
}
/// With `early`, what the two filters that remove copies do with the posts as they come to `select` here. Each gets all of them.
fn one(line: &str, early: bool) -> String {
    let mut parts = line.split(';');
    let w: Vec<&str> = parts.next().unwrap().split(' ').collect();
    let s: Vec<bool> = w[0].chars().map(|c| c == '1').collect();
    let mut r = xai_feature_switches::Results::default();
    for (key, on) in [("enable_video_carousel", s[4]), ("enable_video_carousel_moe_source", s[5]), ("enable_phoenix_moe_source", s[6]), ("enable_sid_source", s[7]),
        ("enable_video_carousel_moe_only", s[8]), ("enable_video_carousel_popular_only", s[9]), ("enable_video_carousel_take_from_feed", s[11]), ("enable_video_carousel_high_risk_filter", s[12]),
        ("enable_video_carousel_medium_risk_filter", s[13]), ("enable_video_carousel_author_dedupe", s[14]), ("enable_video_carousel_embedding_dedupe", s[15])] {
        r.override_fs(format!("rust_home_mixer_{key}"), &on.to_string());
    }
    for (key, x) in [("video_open_weight", num(w[2]).unwrap()), ("weighted_score_weight", num(w[3]).unwrap()), ("immersive_vqv_weight", 0.0), ("open_times_immersive_dwell_weight", 0.0),
        ("video_continuation_weight", 0.0), ("not_interested_weight", 0.0), ("value_model_weight", 0.0), ("embedding_dedupe_threshold", num(w[7]).unwrap())] {
        r.override_fs(format!("rust_home_mixer_video_carousel_{key}"), &x.to_string());
    }
    for (key, x) in [("extra_candidates", w[1]), ("position", w[5]), ("semantic_id_dedupe_levels", w[6])] { r.override_fs(format!("rust_home_mixer_video_carousel_{key}"), x); }
    let labels = numbers::<i32>(w[8]).iter().map(|n| format!("L{n}")).collect::<Vec<_>>().join(",");
    if !labels.is_empty() { r.override_fs("rust_home_mixer_video_carousel_excluded_safety_labels".into(), &labels); }
    let q = ScoredPostsQuery {
        params: r.into(), request_type: if s[0] { RequestType::ForYou } else { RequestType::RankedFollowing }, video_carousel_eligible: s[1], video_carousel_hidden: s[2],
        is_bottom_request: s[3], exclude_videos: s[10], seen_carousel_video_ids: numbers(w[4]).into_iter().collect(), ..Default::default()
    };
    let (mut posts, mut found) = (vec![], vec![]);
    for (i, p) in parts.enumerate() {
        let w: Vec<&str> = p.split(' ').collect();
        posts.push(PostCandidate {
            tweet_text: i.to_string(), author_id: opt(w[13]).unwrap(), ancestors: numbers(w[11]), tweet_id: opt(w[0]).unwrap(), retweeted_tweet_id: opt(w[1]), in_reply_to_tweet_id: opt(w[2]),
            score: num(w[3]), has_video: yes(w[4]), media_count: opt(w[5]), carousel_only: yes(w[6]).unwrap(), video_carousel_extra: yes(w[7]).unwrap(),
            retrieval_sources: w[8].chars().filter(|c| *c != '-').map(|c| RetrievalSource { served_type: match c {
                'P' => ForYouPhoenixRetrievalPopularVideo, 'M' => ForYouPhoenixRetrievalMoe, _ => ForYouInNetwork } }).collect(),
            phoenix_scores: PhoenixScores { video_open_score: num(w[9]), ..Default::default() }, weighted_score: num(w[10]),
            video_aspect_ratio: Some(if yes(w[12]).unwrap() { 0.5 } else { 1.5 }), ..Default::default()
        });
        found.push(PostCandidate {
            video_media_id: opt(w[14]), video_md5_hashes: many(w[15]), drop_ancillary_posts: yes(w[17]), ancestor_has_video: yes(w[18]),
            visibility_action: match w[16] { "-" => None, "Allow" => Some(Action::Allow), "Interstitial" => Some(Action::Interstitial), "Avoid" => Some(Action::Avoid), "Downrank" => Some(Action::Downrank),
                "Drop" => Some(Action::Drop(DropReason {})), "Tombstone" => Some(Action::Tombstone), "NotEvaluated" => Some(Action::NotEvaluated), x => panic!("{x}") },
            brand_safety_verdict: match w[19] { "-" => None, "Unspecified" => Some(BrandSafetyVerdict::Unspecified), "Safe" => Some(BrandSafetyVerdict::Safe), "LowRisk" => Some(BrandSafetyVerdict::LowRisk),
                "MediumRisk" => Some(BrandSafetyVerdict::MediumRisk), "HighRisk" => Some(BrandSafetyVerdict::HighRisk), x => panic!("{x}") },
            safety_labels: numbers(w[20]).into_iter().map(|n| SafetyLabelInfo { label_type: xai_x_thrift::tweet_safety_label::SafetyLabelType(n) }).collect(), ..Default::default()
        });
    }
    if early {
        let places = |cs: &[PostCandidate]| cs.iter().map(|c| c.tweet_text.clone()).collect::<Vec<_>>().join(" ");
        let (by_id, by_original) = (DropDuplicatesFilter.filter(&q, posts.clone()), RetweetDeduplicationFilter.filter(&q, posts.clone()));
        return format!("{}|{}|{}|{}", places(&by_id.kept), places(&by_id.removed), places(&by_original.kept), places(&by_original.removed));
    }
    let post_selection_filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = LATELIST;
    let pipeline = Phoenix { selector: top_k::TopKScoreSelector, filters: post_selection_filters, found };
    ARGUMENTS.with(|v| v.borrow_mut().clear());
    PICKED.with(|v| v.borrow_mut().clear());
    let (sel, kept, result, removed, left, q) = pipeline.from_the_selection(q, posts.clone(), s[16]);
    let counts = calls::SEEN.with(|v| v.borrow().iter().filter_map(|s| s.strip_prefix("incr ").map(String::from)).filter(|s| !s.starts_with("TopK")).collect::<Vec<_>>());
    let show = |cs: &[PostCandidate], late: bool| cs.iter().map(|c| {
        // Nothing but these three fields and the late ones may change.
        let i: usize = c.tweet_text.parse().unwrap();
        let before = if late { hydrated(&posts[i], &pipeline.found[i]) } else { posts[i].clone() };
        let same = PostCandidate { score: c.score, carousel_only: c.carousel_only, video_carousel_extra: c.video_carousel_extra, ..before };
        assert_eq!(format!("{same:?}"), format!("{c:?}"));
        let score = c.score.map_or("-".into(), |x| if x.is_nan() { "nan".into() } else { x.to_bits().to_string() });
        format!("{i}:{score}:{}{}", c.carousel_only as u8, c.video_carousel_extra as u8)
    }).collect::<Vec<_>>().join(" ");
    let n = sel.non_selected.len();
    format!("{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}", show(&sel.selected, false), show(&sel.non_selected, false), counts.join(","), show(&kept, true), show(&removed, true), show(&result, true),
        show(&left[..n], false), show(&left[n..], true), q.video_carousel.get().map_or("-".into(), |v| format!("[{}]", show(v, true))), ARGUMENTS.with(|v| v.borrow().clone()),
        PICKED.with(|v| v.borrow().clone()))
}
fn main() {
    // `sort` takes its other branch for candidates this large in lists of 64 or more.
    assert!(std::mem::size_of::<PostCandidate>() >= 256);
    let mode = std::env::args().nth(1);
    if mode.as_deref() == Some("defaults") {
        let p = xai_feature_switches::Params::default();
SHOWDEFAULTS
        return;
    }
    std::panic::set_hook(Box::new(|_| {}));
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        println!("{}", std::panic::catch_unwind(|| one(&line, mode.is_some())).unwrap_or_else(|_| "panic".into()));
    }
}
"""


def method(text, first):
    return StageRunner.cut(text, first)


def stages(text):
    """The lines of `execute_stages` from the selection to the cut. `.await` goes with the stand-in for the hydrators, which waits for nothing, and `select` is asked
    through a closure, for the cases that start after it."""
    body = method(text, "async fn execute_stages(")
    a, b = "        let SelectResult {\n", "        non_selected_candidates.extend(truncated_candidates);\n"
    body = body[body.index(a):body.index(b) + len(b)]
    for old, new in [("\n            .await;", ";"), ("self.select(&hydrated_query, scored_candidates)", "select(&hydrated_query, scored_candidates)"),
                     ("        let truncated_candidates", "        let all_kept = final_candidates.clone();\n        let truncated_candidates")]:
        if body.count(old) != 1:
            fail(f"execute_stages has no {old!r}")
        body = body.replace(old, new)
    return body


def libraries(base):
    base.mkdir()
    Top.rustc(base, "xai_stats_macro", ATTRIBUTES, "--crate-type", "proc-macro")
    for name, text in {**CRATES, "xai_safety_label_store": LABELS}.items():
        before = ["xai_stats_macro", *(["calls"] if name != "calls" else []), *(["xai_x_thrift"] if name == "xai_safety_label_store" else [])]
        Top.rustc(base, name, text, "--crate-type", "rlib", "-L", base, *(x for n in before for x in ["--extern", n]))
    return base


def build(up, base, out, edit=None, tests=False):
    """The driver over upstream's files, of which one may have an edit: (file, old, new)."""
    out.mkdir()
    texts = {p: read(up / p) for p in [Top.SELECTOR, Top.TOP_K, Top.CAROUSEL, FILTER, RUNNER, PIPELINE, Top.CONFIG, *FILES.values(), *EARLY.values()]}
    if edit:
        path, old, new = edit
        if shipped(texts[path]).count(old) != 1:
            fail(f"cannot edit {old!r}")
        texts[path] = texts[path].replace(old, new, 1)
    if tests:
        # The tests of these files need more of Home Mixer. Those of the first are about functions that the late filters do not call.
        for path in [Top.CAROUSEL, *EARLY.values()]:
            texts[path] = shipped(texts[path])
        texts[FILES["dedup_conversation_filter"]] = texts[FILES["dedup_conversation_filter"]].replace("#[tokio::test]\n    async fn", "#[test]\n    fn")
    where = {}
    for path in [Top.SELECTOR, Top.TOP_K, Top.CAROUSEL, FILTER, *FILES.values(), *EARLY.values()]:
        where[path] = out / "src" / path
        where[path].parent.mkdir(parents=True, exist_ok=True)
        where[path].write_text(texts[path])
    (out / "src/params").mkdir()
    for name in ["mod", "param"]:
        shutil.copy(up / f"home-mixer/params/{name}.rs", out / f"src/params/{name}.rs")
    (out / "src/params/config.rs").write_text(texts[Top.CONFIG])
    link = ["-L", base, "-L", out] + [x for name in ["xai_stats_macro", "xai_safety_label_store", *CRATES] for x in ["--extern", name]]
    crate = (CRATE.replace("RUNFILTERS", method(texts[RUNNER], "fn run_filters(")).replace("LATEFILTERS", method(texts[RUNNER], "fn filter_post_selection("))
             .replace("SELECTOR", str(where[Top.SELECTOR])).replace("SELECT\n", method(texts[RUNNER], "fn select(") + "\n").replace("STAGES", stages(texts[RUNNER]))
             .replace("FILTER\"", f"{where[FILTER]}\"").replace("UPSTREAM", str(up)))
    Top.rustc(out, "xai_candidate_pipeline", crate, "--crate-type", "rlib", "-C", "opt-level=1", *link)
    link += ["--extern", "xai_candidate_pipeline"]
    helpers = "\n".join(Top.cut(read(up / Top.CANDIDATE), f"    fn {n}(&self{more}", Top.CANDIDATE) for n, more in [
        ("get_original_tweet_id", ") -> u64 {"), ("get_original_author_id", ") -> u64 {"), ("semantic_id_prefix", ", levels: usize) -> Option<&[i32]> {")])
    verdict = next(t for p, t in FIXED if p == SAFETY).replace(", serde::Serialize, serde::Deserialize", "")
    home = (HOME.replace("HELPERS", helpers).replace("SIDSOURCE", Top.cut(read(up / Top.SID), "pub fn sid_source_enabled(", Top.SID)).replace("VERDICT", verdict)
            .replace("UPSTREAM/home-mixer/params/mod.rs", str(out / "src/params/mod.rs")).replace('"CAROUSEL"', f'"{where[Top.CAROUSEL]}"').replace('"TOPK"', f'"{where[Top.TOP_K]}"'))
    for name, path in {**FILES, **EARLY}.items():
        home = home.replace(f'"{name.upper()}"', f'"{where[path]}"')
    if tests:
        Top.rustc(out, "home_tests", home, "--test", *link)
        text = shipped(texts[FILTER]).rstrip() + "\n" + texts[FILTER][len(shipped(texts[FILTER])):]
        (out / "src" / FILTER).write_text(text)
        Top.rustc(out, "filter_tests", crate, "--test", *link[:-2])
        return out
    size = method(texts[PIPELINE], "fn result_size(")
    shown = "\n".join(f'        println!("{n} {{:?}}", p.get(params::{n}));' for n in DEFAULTS)
    Top.rustc(out, "driver", home + DRIVER.replace("LATELIST", LIST.findall(texts[PIPELINE])[0]).replace("RESULTSIZE", size).replace("SHOWDEFAULTS", shown), "-C", "debuginfo=0", *link)
    return out / "driver"


def ids(items, line):
    """The ids after each step, from the positions that the program prints."""
    posts = items[1]
    parts = line.split("|")
    return [[posts[int(x.split(":")[0])]["id"] for x in parts[k].split()] for k in (0, 1, 3, 4, 5)]


# --- Lean ---------------------------------------------------------------------------

# The parsed texts on a line of `encode`, followed by `#` and what `select_videos` got and gave in Rust.
CORE = r"""import LateSelectionProof.Examples
namespace LateSelectionProof.Check
open Bridge SelectorProof FiveProof LateSelectionProof.Examples
open TopKProof (Request popular moe)
def nat (s : String) : Option Nat := s.toNat?
def num (s : String) : Option Float := s.toNat?.map fun b => Float.ofBits b.toUInt64
def flag (s : String) : Option Bool := s.toNat?.map (· == 1)
def many (s : String) : Option (List String) := if s == "-" then none else if s == "+" then some [] else some (s.splitOn ",")
def nats (s : String) : List Nat := ((many s).getD []).filterMap nat
/-- Before the selection, and what the hydrators write. -/
def readPost (s : String) (i : Nat) : V × List (String × V) := match s.splitOn " " with
  | [id, rt, re, sc, hv, me_, on, ex, so, op, we, an, _, au, mi, ha, ac, ax, ab, ve, la] =>
    let sources := (so.toList.filter (· != '-')).map fun c =>
      ({ served := if c == 'P' then popular else if c == 'M' then moe else "ServedType::ForYouInNetwork" } : Source Float)
    let w : Whole Float := {
      post := { post := { tweet_id := id.toNat!, author_id := au.toNat!, retweeted_tweet_id := nat rt, in_reply_to_tweet_id := nat re
                          rest := [("ancestors", .list ((nats an).map u64)), ("tweet_text", .str (toString i))] ++ blank }
                score := num sc, weighted := num we, hasVideo := flag hv, media := (nat me_).map Int.ofNat, marks := { scores := { videoOpen := num op } } }
      more := { only := on == "1", extra := ex == "1", sources := sources }
      rest_ok := by simp [blank] }
    (w.enc, [("visibility_action", if ac == "-" then .none else .some (.ctor ("Action::" ++ ac) (if ac == "Drop" then [.struct "DropReason" []] else []))), ("drop_ancillary_posts", optV boolV (flag ax)),
      ("ancestor_has_video", optV boolV (flag ab)), ("brand_safety_verdict", if ve == "-" then .none else .some (ctorV ("BrandSafetyVerdict::" ++ ve))),
      ("safety_labels", .list ((nats la).map fun k => Label.enc ⟨Int.ofNat k, []⟩)), ("video_media_id", optV u64 (nat mi)), ("video_md5_hashes", optV (fun l => .list (l.map .str)) (many ha))])
  | _ => (.unit, [])
def place (v : V) : String := match fieldV "tweet_text" v with | some (.str i) => i | _ => "?"
def bit (f : String) (v : V) : String := match fieldV f v with | some (.bool b) => if b then "1" else "0" | _ => "?"
def showPost (v : V) : String :=
  let score := match fieldV "score" v with | some (.some (.flt x)) => if x.isNaN then "nan" else toString x.toBits | some .none => "-" | _ => "?"
  s!"{place v}:{score}:{bit "carousel_only" v}{bit "video_carousel_extra" v}"
def showPosts (vs : List V) : String := " ".intercalate (vs.map showPost)
def showArgs (vs : List V) : String := " ".intercalate (vs.map fun v => s!"{place v}:{bit "video_carousel_extra" v}")
def flt (f : String) (v : V) : Float := match fieldV f v with | some (.some (.flt x)) => x | _ => 0

/-- What an edit changes: the late filters by name, their order, the cut, and `carouselBody` with its context. -/
structure Texts where
  filter : Picker Float → String → Option (Late.Filter Float)
  names : List String := Examples.names
  size : Nat := 35
  select : Outer Float → OutcomeProof.Fn Float := fun x => x.selectorRun
  carousel : Picker Float → Ctx Float × Rs
def fm : FloatModel Float := Machine.f64 fun a _ => a
def published : Texts := { filter := lateFilter fm, carousel := fun P => (carouselCtx fm P, carouselBody) }

/-- The number that a constant holds. -/
def number : Option V → Nat | some (.int _ n) => n.toNat | _ => 0

def readCase (line : String) (t : Texts) : String := match line.splitOn "#" with
  | [line, args, picked] => match line.splitOn ";" with
    | [] => ""
    | h :: ps => match h.splitOn " " with
      | [sw, n, a, b, seen, pos, lev, thr, exc] =>
        let s := sw.toList.map (· == '1')
        let g := fun i => s.getD i false
        let r : Request Float := {
          request_type := if g 0 then "RequestType::ForYou" else "RequestType::RankedFollowing", video_carousel_eligible := g 1, video_carousel_hidden := g 2, is_bottom_request := g 3
          enable_video_carousel := g 4, enable_video_carousel_moe_source := g 5, enable_phoenix_moe_source := g 6, enable_sid_source := g 7, enable_video_carousel_moe_only := g 8
          enable_video_carousel_popular_only := g 9, video_carousel_extra_candidates := n.toNat!, seen_carousel_video_ids := nats seen
          params_rest := [("EnableVideoCarouselTakeFromFeed", .bool (g 11)), ("VideoCarouselPosition", .int .u32 pos.toNat!), ("EnableVideoCarouselHighRiskFilter", .bool (g 12)),
            ("EnableVideoCarouselMediumRiskFilter", .bool (g 13)), ("EnableVideoCarouselAuthorDedupe", .bool (g 14)), ("VideoCarouselSemanticIdDedupeLevels", .int .u32 lev.toNat!),
            ("EnableVideoCarouselEmbeddingDedupe", .bool (g 15)), ("VideoCarouselEmbeddingDedupeThreshold", .flt ((num thr).getD 0))]
          rest := [("exclude_videos", .bool (g 10)), ("video_carousel", .none)] }
        let q := r.enc
        let rows := (ps.zipIdx.map fun (p, i) => readPost p i).toArray
        let hydrate : V → V := fun v => match v, (place v).toNat?.bind (rows[·]?) with
          | .struct n fs, some (_, new) => .struct n (overlay new fs) | v, _ => v
        let base : Case := { rows := [] }
        let x : Outer Float := { base.outer with
          stable := plainV
          scoring := fun _ => .tup [.flt ((num a).getD 0), .flt ((num b).getD 0)]
          carouselScore := fun as s => match as with
            | [.val (.tup [.flt a, .flt b]), .val v] =>
              let o := match fieldV "phoenix_scores" v with | some p => flt "video_open_score" p | _ => 0
              .ok (.flt (a * o + 0 * 0 + 0 * o * 0 + b * flt "weighted_score" v + 0 * o * 0 + 0 * 0 + 0)) s
            | _ => .stuck "carousel score" }
        let picks := picked.splitOn " "
        -- The arguments must be those of Rust. The answer is Rust's, in its order.
        let P : Picker Float := {
          excluded := fun _ => (nats exc).map Int.ofNat
          scoring := fun _ => .unit
          select := fun as s => match as with
            | [.val (.list pool), .val (.list above), .val .unit, .val (.bool authors), .val (.int .usize levels), .val t] =>
              let shown := s!"{showArgs pool}/{showArgs above}/{if authors then 1 else 0} {levels} {match t with | .some (.flt x) => toString x.toBits | .none => "-" | _ => "?"}"
              if shown == args then .ok (.list (picks.filterMap fun p => pool.find? fun v => showArgs [v] == p)) s else .stuck s!"select_videos got {shown}"
            | _ => .stuck "select_videos" }
        let sel : Except String (List V × List V) := if g 16 then .ok (rows.toList.map (·.1), []) else
          match t.select x [me, q, .list (rows.toList.map (·.1)), ctorV selectorStage] {} with
          | .ok v _ => match PageProof.halves v with | some r => .ok r | none => .error "no result"
          | .panic _ => .error "panic" | .never _ => .error "never" | .stuck w => .error ("stuck " ++ w)
        match sel with
        | .error e => e
        | .ok sel => Id.run do
          let mut t' := (sel.1.map hydrate, ([] : List V))
          let mut counts : List String := []
          let mut written := "-"
          for name in t.names do
            match t.filter P name with
            | none => return s!"no {name}"
            | some f => match f.on [.val me, .val q] [] with
              | .ok (.bool false) _ => pure ()
              | .ok (.bool true) _ =>
                if name == "VideoCarouselFilter" then
                  written := match (queryAfter (t.carousel P).1 (t.carousel P).2 [.val me, .val q, .val (.list t'.1)] []).bind (fieldV "video_carousel") with
                    | some (.some (.list vs)) => s!"[{showPosts vs}]" | some .none => "-" | _ => "?"
                match meters.run fm f.filter [.val me, .val q, .val (.list t'.1), .val (ctorV lateStage)] [] with
                | .ok v _ => match pairOf v with
                  | some (a, b) => t' := (a, t'.2 ++ b); counts := counts ++ [s!"{name}.run kept {a.length}", s!"{name}.run removed {b.length}"]
                  | none => return s!"{name} gives something else"
                | .panic => return "panic"
                | .stuck w => return s!"stuck {name} {w}"
                | _ => return "other"
              | _ => return s!"{name} is neither on nor off"
          return "|".intercalate [showPosts sel.1, showPosts sel.2, ",".intercalate counts, showPosts t'.1, showPosts t'.2, showPosts (t'.1.take t.size), showPosts sel.2, showPosts (t'.1.drop t.size),
            written, args, picked]
      | _ => "bad case"
  | _ => "bad line"
def runAll (t : Texts) (file : String) (tag : String := "") : IO Unit := do
  for l in (← IO.FS.readFile file).splitOn "\n" do
    if l != "" then IO.println (tag ++ readCase l t)
end LateSelectionProof.Check
"""

# --- Edits --------------------------------------------------------------------------

# How the proof about an item is stated again: the definitions that read its text, the theorem about them, and the table with them. If a theorem uses a lemma about
# one of these definitions, the lemma is stated again too: the one in the library is about the definition there, and does not apply to the copy.
LATE_FILES = {"C": "LateSelectionProof/Context", "F": "LateSelectionProof/Filters", "R": "LateSelectionProof/Run", "K": "LateSelectionProof/Carousel", "B": "Bridge/Filters2"}
VF = ['def shouldDropFn (fm : FloatModel F) := callFn { fm } "Self" Bridge.Src.shouldDropAction',
      'def vfFn (fm : FloatModel F) := callFn (pctx fm [("should_drop_action", shouldDropFn fm)]) "Self" Bridge.Src.vfFilter']
CONVO = ['def convoFn (fm : FloatModel F) := callFn { fm, meths := [("get_original_tweet_id", false, originalFn fm)] } "Self" Bridge.Src.getConversationId', ("C", "dedupFn")]
ASKED = "variable {fs ps : List (String × Val F)} {r : Request F} {noVideos : Bool} {k : Tuning F} {cell : Option (Val F)}"
SWITCH = "variable (fm : FloatModel F) (a : Asks fs ps r noVideos k cell) (s : Env F)\ninclude a"
LISTS = "variable (fm : FloatModel F) (fs : List (String × Val F)) (cs : List (Late F)) (s : Env F)"
FORMS = "read_forms carouselBody Src.carouselFilter"
CAROUSEL = [("C", "carouselCtx"), FORMS, ("C", "carouselFn")]
SHOWS = [("C", "md5Fn"), ("C", "showsFn"), *CAROUSEL]
PROOFS = {  # definitions, what the theorem needs in scope, the theorem, the filter that changes and its entry. Without a filter the entry is the selection.
    "vf": (VF, LISTS, [("B", "shouldDrop_eq"), ("F", "vf_run")], "VFFilter", "⟨alwaysFn Check.fm, vfFn Check.fm⟩"),
    "ancillary": ([("C", "ancillaryFn")], LISTS, [("F", "ancillary_run")], "AncillaryVFFilter", "⟨alwaysFn Check.fm, ancillaryFn Check.fm⟩"),
    "ancestor": ([("C", "ancestorFn")], LISTS, [("F", "ancestor_run")], "AncestorVideoFilter", "⟨ancestorOnFn Check.fm, ancestorFn Check.fm⟩"),
    "ancestorOn": ([("C", "ancestorOnFn")], ASKED + "\n" + SWITCH, [("R", "ancestorOn_run")], "AncestorVideoFilter", "⟨ancestorOnFn Check.fm, ancestorFn Check.fm⟩"),
    "dedup": ([("C", "dedupFn")], "", [("F", "dedup_run")], "DedupConversationFilter", "⟨alwaysFn Check.fm, dedupFn Check.fm⟩"),
    "convo": (CONVO, "", [("F", "late_convo")], "DedupConversationFilter", "⟨alwaysFn Check.fm, dedupFn Check.fm⟩"),
    "carousel": (CAROUSEL, ASKED, [("K", "carousel_body")], "VideoCarouselFilter", "⟨carouselOnFn Check.fm, carouselFn Check.fm P⟩"),
    "shows": (SHOWS, "", [("K", "md5_run"), ("K", "shows_run")], "VideoCarouselFilter", "⟨carouselOnFn Check.fm, carouselFn Check.fm P⟩"),
    "carouselOn": (['def carouselOnFn (fm : FloatModel F) := callFn { fm, fns := [("video_carousel::is_enabled", TopKProof.isEnabledFn fm), ("video_carousel::is_wanted", TopKProof.isWantedFn fm)] } '
                    '"Self" Src.carouselOn'], ASKED + "\n" + SWITCH, [("R", "carouselOn_run")], "VideoCarouselFilter", "⟨carouselOnFn Check.fm, carouselFn Check.fm P⟩"),
    "size": ([("C", "lateConsts"), *CAROUSEL], "", [("C", "lateConsts_eq")], "VideoCarouselFilter", "⟨carouselOnFn Check.fm, carouselFn Check.fm P⟩"),
    "top": ([], "", ["theorem limit (fm : FloatModel F) : constV fm Bridge.Src.topKCandidates = some (usz 50) := rfl"], None,
            "fun x => Examples.placesRun x (Check.number (constV Check.fm Bridge.Src.topKCandidates))"),
}
# Item, text, replacement, proof. Each text occurs once in the item.
EDITS = [
    ("shouldDropAction", "Action::Drop(_) | Action::Tombstone | Action::NotEvaluated => true", "Action::Drop(_) | Action::Tombstone => true,\n        Action::NotEvaluated => false", "vf"),
    ("vfFilter", "let (removed, kept)", "let (kept, removed)", "vf"),
    ("ancillaryVfFilter", "unwrap_or(false)", "unwrap_or(true)", "ancillary"),
    ("ancestorVideoFilter", "== Some(true)", "!= Some(false)", "ancestor"),
    ("ancestorOn", "query.exclude_videos", "!query.exclude_videos", "ancestorOn"),
    ("dedupConversationFilter", "score > *best_score", "score >= *best_score", "dedup"),
    ("dedupConversationFilter", "unwrap_or(0.0)", "unwrap_or(-1.0)", "dedup"),
    ("dedupConversationFilter", "removed.push(previous);", "", "dedup"),
    ("getConversationId", ".iter()\n        .copied()\n        .min()", ".first()\n        .copied()", "convo"),
    ("carouselOn", "is_enabled", "is_wanted", "carouselOn"),
    ("carouselFilter", ".partition(|candidate| candidate.video_carousel_extra)", ".partition(|candidate| !candidate.video_carousel_extra)", "carousel"),
    ("carouselFilter", ".saturating_sub(1)", ".saturating_sub(0)", "carousel"),
    ("carouselFilter", "            RESULT_SIZE\n", "            0usize\n", "carousel"),
    ("carouselFilter", "Some(BrandSafetyVerdict::MediumRisk) => !drop_medium_risk", "Some(BrandSafetyVerdict::MediumRisk) => !drop_high_risk", "carousel"),
    ("carouselFilter", "None => !drop_high_risk && !drop_medium_risk", "None => !drop_high_risk || !drop_medium_risk", "carousel"),
    ("carouselFilter", "                .filter(|candidate| allowed_source(candidate))\n", "", "carousel"),
    ("carouselFilter", "                    !candidate\n", "                    candidate\n", "carousel"),
    ("carouselFilter", "            removed.extend(taken);\n", "", "carousel"),
    ("carouselFilter", "        let _ = query.video_carousel.set(carousel);\n", "", "carousel"),
    ("showsCarouselVideo", "video.tweet_id == post.tweet_id", "video.tweet_id != post.tweet_id", "shows"),
    ("showsCarouselVideo", "other == hash", "other != hash", "shows"),
    ("resultSize", "35", "36", "size"),
    ("topKCandidates", "50", "51", "top"),
]
# The order of the filters, and the runner. These are texts of other modules, which StageRunner.py and PipelineWiring.py edit too.
SWAP = ("            Box::new(DedupConversationFilter),\n            Box::new(VideoCarouselFilter),\n", "            Box::new(VideoCarouselFilter),\n            Box::new(DedupConversationFilter),\n")
FIRST = ("            Box::new(VFFilter),\n            Box::new(AncillaryVFFilter),\n            Box::new(AncestorVideoFilter),\n            Box::new(DedupConversationFilter),\n",
         "            Box::new(DedupConversationFilter),\n            Box::new(VFFilter),\n            Box::new(AncillaryVFFilter),\n            Box::new(AncestorVideoFilter),\n")
ORDERS = [(PIPELINE, *SWAP), (PIPELINE, *FIRST)]
RUST_ONLY = [(RUNNER, "\n                .min(final_candidates.len())", ""), (RUNNER, "            candidates = result.kept;\n            all_removed.extend(result.removed);\n",
                                                                               "            candidates = result.removed;\n            all_removed.extend(result.kept);\n")]


def declaration(name):
    """The text of one definition or theorem, up to the next line that starts another."""
    file, name = name
    text = read(ROOT / f"{LATE_FILES[file]}.lean")
    m = re.search(rf"^(?:@\[rust\] )?(?:def|theorem) {re.escape(name)}\b.*\n(?:(?:[ \t].*)?\n)*", text, re.M)
    if not m:
        fail(f"no {name} in {LATE_FILES[file]}.lean")
    # Bridge/Filters2.lean opens `Src`. Here the text of the copy must be meant.
    return m[0].rstrip().replace(" shouldDropAction,", " Bridge.Src.shouldDropAction,") if file == "B" else m[0].rstrip()


def edited(up, proofs):
    """A Lean file with the definitions of each edit, on its text and, first, on the text as it is. With `proofs` it has the theorems and nothing to run.
    Also [(name, edited or not, first line, first line of the theorem, line after)]."""
    lines = ["import LateCheck" if not proofs else "import LateSelectionProof.Run", "set_option maxRecDepth 100000", "set_option linter.unusedVariables false"]
    spans, tables = [], []
    plain = {p: name for name, _, _, p in reversed(EDITS)}
    for k, (name, old, new, proof) in enumerate([(plain[p], "", "", p) for p in PROOFS] + EDITS):
        start = len(lines) + 1
        path, first = PLACE[name]
        text = Top.cut(read(up / path), first, path)
        if old and text.count(old) != 1:
            fail(f"cannot edit {old!r}")
        mine = name in {n for f, n, _, _ in ITEMS if f == OWN}
        defs, scope, theorems, which, entry = PROOFS[proof]
        lines += [f"namespace LateSelectionProof.Edit{k}", "open Bridge SelectorProof", "open PageProof (queryV)", "open TopKProof (Request popular moe allowed seen allowedName)", "variable {F : Type}",
                  "set_option linter.unusedSimpArgs false", f"namespace {'Src' if mine else 'Bridge.Src'}"]
        # `late_item` takes functions only. Source.lean and SourceFilters.lean read a constant with `rust_item` too.
        kind = "rust_item" if "const " in first else "late_item"
        lines += f'{kind} {name} r##"{text.replace(old, new) if old else text}"##'.split("\n") + [f"end {'Src' if mine else 'Bridge.Src'}"]
        lines += "\n".join(d if isinstance(d, str) else declaration(d) for d in defs).split("\n")
        middle = len(lines) + 1
        if proofs:
            lines += (scope + "\n" + "\n".join(d if isinstance(d, str) else declaration(d) for d in theorems)).split("\n")
        elif which is None:
            lines += [f"def texts : Check.Texts := {{ Check.published with select := {entry} }}"]
            tables.append(f"Edit{k}.texts")
        else:
            body = "(carouselCtx Check.fm P, carouselBody)"
            lines += [f'def texts : Check.Texts := {{ filter := fun P n => if n = "{which}" then some {entry} else lateFilter Check.fm P n, carousel := fun P => {body}'
                      + (", size := Check.number (constV Check.fm Src.resultSize)" if proof == "size" else "") + " }"]
            tables.append(f"Edit{k}.texts")
        lines += [f"end LateSelectionProof.Edit{k}"]
        spans.append((f"{old!r} to {new!r} in {name}" if old else f"the text of {name}", bool(old), start, middle, len(lines) + 1))
    return lines, spans, tables


def orders(up, proofs):
    """The constructor with the edits of the order. Lean reads the names from the edited text."""
    text = Top.cut(read(up / PIPELINE), "    pub(crate) async fn build_with_clients(", PIPELINE)
    lines, spans, tables = [], [], []
    for k, (_, old, new) in enumerate([(None, "", ""), *ORDERS]):
        if old and text.count(old) != 1:
            fail(f"cannot edit {old!r}")
        start = len(lines) + 1
        lines += [f"namespace LateSelectionProof.Order{k}", "open WiringProof"] + f'wiring_item built r##"{text.replace(old, new) if old else text}"##'.split("\n")
        lines += ["def names : Option (List String) := (wire { phoenixText with build := built }).map fun w => w.postFilters.map (·.type)"]
        middle = len(lines) + 1
        if proofs:
            lines += ['theorem listed : names = some ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"] := by decide +kernel']
        else:
            lines += ["def texts : Check.Texts := { Check.published with names := names.getD [] }"]
            tables.append(f"Order{k}.texts")
        lines += [f"end LateSelectionProof.Order{k}"]
        spans.append((f"edit {k} of the order" if old else "the published order", bool(old), start, middle, len(lines) + 1))
    return lines, spans, tables


class Lean:
    """The modules that the texts need, compiled in a folder."""

    def __init__(self, tmp, pool):
        self.lib, self.jobs, self.pool = tmp / "lean", {}, pool
        self.lib.mkdir()
        for module in ["LateSelectionProof.Examples"]:
            self.visit(module)

    def visit(self, module):
        """Compile a module when what it imports is done. Later ones are asked first, so the order of the list is enough."""
        if module in self.jobs:
            return
        for m in Top.imports(ROOT / f"{module.replace('.', '/')}.lean"):
            self.visit(m)
        self.jobs[module] = None

    def compile(self, path, name, root):
        target = self.lib / f"{name.replace('.', '/')}.olean"
        target.parent.mkdir(parents=True, exist_ok=True)
        return run(["lean", "-R", root, "-DwarningAsError=true", "-o", target, path], root, timeout=900, LEAN_NUM_THREADS="1", LEAN_PATH=str(self.lib))

    def compile_all(self):
        """As many at the same time as there are workers. A module waits for those that it imports."""
        needs = {m: [i for i in Top.imports(ROOT / f"{m.replace('.', '/')}.lean")] for m in self.jobs}
        done, running = set(), {}
        while len(done) < len(needs):
            for m in needs:
                if m not in done and m not in running and all(i in done for i in needs[m]):
                    running[m] = self.pool.submit(self.compile, ROOT / f"{m.replace('.', '/')}.lean", m, ROOT)
            ready = [m for m, f in running.items() if f.done()]
            if not ready:
                time.sleep(.02)
            for m in ready:
                if (r := running.pop(m).result()).returncode:
                    fail(f"{m} does not compile\n{r.stdout[:3000]}")
                done.add(m)
        return len(done)


def check_proofs(name, lines, spans, lean, tmp):
    """Each unedited copy must compile. In each edited one the text must parse and the theorem must fail."""
    (tmp / f"{name}.lean").write_text("\n".join(lines) + "\n")
    out = lean.compile(tmp / f"{name}.lean", name, tmp).stdout
    errors = [int(n) for n in re.findall(rf"^\S*{name}\.lean:(\d+):\d+: error", out, re.M)]
    for what, changed, start, middle, end in spans:
        if any(start <= n < middle for n in errors):
            fail(f"{what}: this no longer parses, so it tests nothing\n{out[:3000]}")
        if any(middle <= n < end for n in errors) != changed:
            fail(f"{what}: " + ("the proof still compiles" if changed else f"the copy does not compile\n{out[:3000]}"))
    if any(not any(s[3] <= n < s[4] for s in spans) for n in errors):
        fail(f"an error outside the proofs\n{out[:3000]}")


def with_answers(text, lines):
    """The cases, each with the arguments and the answer of `select_videos` in Rust."""
    return "\n".join("#".join([c, *(l.split("|")[-2:] if "|" in l else ["", ""])]) for c, l in zip(text.splitlines(), lines)) + "\n"


def reached(items, lines):
    """What the cases reach. None of these may be zero."""
    rows = [(q, posts, l.split("|")) for (q, posts), l in zip(items, lines) if l != "panic"]
    found = {
        "result of 35": sum(len(p[5].split()) == 35 for *_, p in rows), "shorter after removals": sum(len(p[5].split()) < 35 <= len(p[0].split()) for *_, p in rows),
        "kept posts after the 35th": sum(bool(p[7]) for *_, p in rows), "posts after the 50th place": sum(bool(p[1]) for *_, p in rows),
        "all five filters ran": sum(p[2].count(" kept ") == 5 for *_, p in rows), "copies for the carousel": sum(":01" in p[0] or ":11" in p[0] for *_, p in rows),
        "videos in the query": sum(p[8] not in ("-", "[]") for *_, p in rows), "an empty carousel": sum(p[8] == "[]" for *_, p in rows),
        "taken from the feed": sum(q["feed"] and any(x.endswith("0") and x in p[8] for x in p[4].split()) for q, _, p in rows),
        "a post better than the first of its conversation": sum([x for x in p[0].split() if x in p[3].split()] != p[3].split() for *_, p in rows),
        "NaN in the late filters": sum("nan" in p[0] for *_, p in rows),
    }
    if not all(found.values()):
        fail(f"never reached: {found}")
    return found


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, clock = Path(sys.argv[1]).resolve(), time.monotonic()
    if problems := compare(up, ROOT) + Top.compare(up, ROOT) + StageRunner.compare(up, ROOT) + PipelineWiring.compare(up) + Hydration.compare(up, ROOT):
        fail("; ".join(problems))
    items = cases()
    text = encode(items)
    # The edits run on the cases with a name, on the 30 after them and on every third of the rest.
    few = [c for k, c in enumerate(items) if k < len(EXAMPLES) + 30 or (k - len(EXAMPLES)) % 3 == 2]
    with TemporaryDirectory(prefix="late-selection-") as folder, ThreadPoolExecutor(WORKERS) as pool, ThreadPoolExecutor(1) as lead:
        tmp = Path(folder).resolve()
        (tmp / "drift").mkdir()
        print(f"ok    {len(ITEMS)} items of the late filters and of the two that remove copies match upstream, {test_compare(up, tmp / 'drift')} altered copies do not. So do the texts of the selector, the runner, the constructor and the hydrators", flush=True)
        base = libraries(tmp / "crates")
        lean = Lean(tmp, pool)
        rust, tests = pool.submit(build, up, base, tmp / "published"), pool.submit(build, up, base, tmp / "tests", None, True)
        compiled = lead.submit(lean.compile_all)
        driver, folder = rust.result(), tests.result()
        if (got := dict(l.split(" ", 1) for l in run([driver, "defaults"], tmp).stdout.splitlines())) != DEFAULTS:
            fail(f"other published values: {got}")
        count = 0
        for name, files in [("home_tests", [Top.TOP_K, *FILES.values()]), ("filter_tests", [FILTER, Top.SELECTOR])]:
            done = run([folder / name, "--test-threads=2"], tmp)
            passed, want = re.search(r"(\d+) passed; 0 failed", done.stdout), sum(len(re.findall(r"#\[(?:tokio::)?test\]", read(up / f))) for f in files)
            if done.returncode or not passed or int(passed[1]) != want:
                fail(f"upstream's tests: {want} wanted\n{done.stdout[-3000:]}")
            count += want
        lines = Top.results(driver, text, len(items))
        if "panic" in lines:
            fail("the published program panics")
        for (name, (q, posts, want)), line in zip(EXAMPLES.items(), lines):
            if ids((q, posts), line) != want:
                fail(f"{name}: Rust gives {ids((q, posts), line)}")
        # `feed` of Examples.lean has a made-up `select_videos`. Upstream's must pick the same: 4 and 5 are not in the pool, and 7 has the media of 3, which comes first.
        cell = lines[list(EXAMPLES).index("feed_gets_shorter")].split("|")[8]
        if (picked := [FEED[int(x.split(":")[0])]["id"] for x in cell[1:-1].split()]) != [2, 3, 6]:
            fail(f"feed_gets_shorter: select_videos picks {picked} in Rust")
        # The late filters that ran on the posts of `no_refill_distinct`: those that need no switch.
        ran = re.findall(r"(\w+)\.run kept", lines[list(EXAMPLES).index("no_refill_distinct")].split("|")[2])
        if ran != ["VFFilter", "AncillaryVFFilter", "DedupConversationFilter"]:
            fail(f"no_refill_distinct: these late filters ran in Rust: {ran}")
        # What `distinct_posts_pass_dedup` says, in Rust. All ids are different in both.
        for name, lost in [("no_refill_distinct", []), ("fifty_one_posts", [30])]:
            q, posts, _ = EXAMPLES[name]
            every = [p["id"] for p in posts]
            got = [[every[int(i)] for i in part.split()] for part in Top.results(driver, encode([(q, posts)]), 1, "early")[0].split("|")]
            if len(set(every)) != 51 or got != [every, [], [i for i in every if i not in lost], lost]:
                fail(f"{name}: the filters that remove copies give {got} in Rust")
        print(f"ok    upstream's files compile, their {count} tests pass and the published values are as written. {len(EXAMPLES)} named requests give in Rust what the theorems say. "
              f"51 different posts, which DropDuplicatesFilter and RetweetDeduplicationFilter all keep: {len(SEEN)} in the result, and 51 is not", flush=True)
        jobs = []
        texts = [(PLACE[n][0], old, new) for n, old, new, _ in EDITS]
        # An edit is made inside its item. A short text can occur elsewhere in the file.
        for n, (item, old, new, _) in enumerate(EDITS):
            whole = Top.cut(read(up / PLACE[item][0]), PLACE[item][1], PLACE[item][0])
            texts[n] = (PLACE[item][0], whole, whole.replace(old, new))
        for k, edit in enumerate(texts + ORDERS + RUST_ONLY):
            jobs.append(pool.submit(build, up, base, tmp / f"edit{k}", edit))
        part = encode(few)
        plain = Top.results(driver, part, len(few))
        modules = compiled.result()
        (tmp / "LateCheck.lean").write_text(CORE)
        if (done := lean.compile(tmp / "LateCheck.lean", "LateCheck", tmp)).returncode:
            fail(f"the driver in Lean\n{done.stdout[:3000]}")
        proofs = [pool.submit(check_proofs, name, *made, lean, tmp) for name, made in [
            ("LateEdits", edited(up, True)[:2]),
            ("LateOrders", (["import WiringProof.Published", *orders(up, True)[0]], [(w, c, a + 1, b + 1, e + 1) for w, c, a, b, e in orders(up, True)[1]]))]]

        def ask(name, body, file, stdin):
            (tmp / file).write_text(stdin)
            (tmp / f"{name}.lean").write_text(body)
            done = run(["lean", "--run", tmp / f"{name}.lean"], tmp, timeout=900, LEAN_NUM_THREADS="1", LEAN_PATH=str(lean.lib))
            if done.returncode:
                fail(f"{name}\n{done.stdout[:3000]}")
            return done.stdout.split("\n")[:-1]

        def agree(what, items, said, real):
            if len(said) != len(real):
                fail(f"{what}: {len(said)} answers for {len(real)} cases\n{said[:3]}")
            for (q, posts), a, b in zip(items, said, real):
                if a != b:
                    fail(f"{what}\n{q}\n{len(posts)} posts\nLean {a}\nRust {b}")

        whole = with_answers(text, lines).splitlines()
        main_ = 'import LateCheck\ndef main : IO Unit := LateSelectionProof.Check.runAll LateSelectionProof.Check.published "{}"\n'
        shares = [pool.submit(ask, f"Main{k}", main_.format(f"cases{k}"), f"cases{k}", "\n".join(whole[k::WORKERS]) + "\n") for k in range(WORKERS)]
        for k, job in enumerate(shares):
            agree("the published texts", items[k::WORKERS], job.result(), lines[k::WORKERS])
        print(f"ok    {len(items)} requests agree in compiled Rust and in Lean, with {modules} modules compiled: both lists of the selection, the counts of each filter, the kept, removed and left-over posts, "
              f"the result, the videos in the query and the arguments of select_videos. Reached: " + ", ".join(f"{k} {v}" for k, v in reached(items, lines).items()), flush=True)
        [p.result() for p in proofs]
        answers, changed = [], []
        for k, job in enumerate(jobs):
            got = Top.results(job.result(), part, len(few))
            changed.append(sum(a != b for a, b in zip(got, plain)))
            if not changed[-1]:
                fail(f"edit {k} changes nothing in compiled Rust: {(EDITS + ORDERS + RUST_ONLY)[k]}")
            answers.append(got)
        lines_, spans, tables = edited(up, False)
        more, ordered, named = orders(up, False)
        # The copies of the unedited texts come first.
        todo = [(t, plain if i < len(PROOFS) else answers[i - len(PROOFS)]) for i, t in enumerate(tables)]
        todo += [(t, plain if i == 0 else answers[len(EDITS) + i - 1]) for i, t in enumerate(named)]
        for i, (t, real) in enumerate(todo):
            (tmp / f"asked{i}").write_text(with_answers(part, real))
        body = [lines_[0], "import WiringProof.Published", *lines_[1:], *more]
        (tmp / "LateFollow.lean").write_text("\n".join(body) + "\n")
        if (done := lean.compile(tmp / "LateFollow.lean", "LateFollow", tmp)).returncode:
            fail(f"the edited texts in Lean\n{done.stdout[:3000]}")

        def follow(k):
            calls = "\n".join(f'  LateSelectionProof.Check.runAll LateSelectionProof.{t} "asked{i}" "{i}\\t"' for i, (t, _) in enumerate(todo) if i % WORKERS == k)
            return ask(f"Follow{k}", f"import LateFollow\ndef main : IO Unit := do\n{calls}\n", f"unused{k}", "")

        said = [l.split("\t", 1) for job in [pool.submit(follow, k) for k in range(WORKERS)] for l in job.result()]
        whats = [s[0] for s in spans + ordered]
        given = [[l for n, l in said if n == str(i)] for i in range(len(todo))]
        for (t, real), what, mine in zip(todo, whats, given):
            if other := [a for a, b in zip(mine, real) if a != b]:
                print(f"differs in {len(other)} of {len(few)} requests: {t}, {what}. Lean {other[0][:200]}", flush=True)
        for (t, real), what, mine in zip(todo, whats, given):
            agree(f"{t}, {what}", few, mine, real)
        k = next(i for i, e in enumerate(EDITS) if e[0] == "topKCandidates")
        own, late = (list(EXAMPLES).index(n) for n in ("no_refill_distinct", "fifty_one_posts"))
        back = ids(few[late], answers[k][late])
        if 51 not in back[0] or 51 not in back[4]:
            fail("with 51 places post 51 is selected")
        # `no_refill_distinct` says the same of Lean. Only the number of places differs from the published run above.
        if (back := ids(few[own], answers[k][own])) != [list(range(1, 52)), [], [*SEEN, 51], HIDDEN, [*SEEN, 51]]:
            fail(f"no_refill_distinct with 51 places: Rust gives {back}")
        print(f"ok    {len(EDITS)} edits of the texts and {len(ORDERS)} of the order change what compiled Rust does, in {min(changed)} to {max(changed)} of {len(few)} requests. Each breaks its proof, and "
              f"{len(PROOFS) + 1} copies of the unedited texts compile. Lean gives what Rust gives for all {len(EDITS) + len(ORDERS)}. {len(RUST_ONLY)} edits of the runner change Rust too. With 51 places, post 51 is in the result of both requests", flush=True)
    print(f"PASS in {time.monotonic() - clock:.0f} s")


if __name__ == "__main__":
    main()
