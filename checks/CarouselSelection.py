#!/usr/bin/env python3
"""Check CarouselSelection.lean against an upstream checkout.

    python3 -B checks/CarouselSelection.py /path/to/x-algorithm
    python3 -B checks/CarouselSelection.py --text /path/to/x-algorithm     only step 1, without Lean and Rust

1. The Rust that the proof embeds or reuses must equal upstream byte for byte: `select_videos`, `take_distinct` and what they call. Altered copies must fail.
2. Upstream's video_carousel.rs, video_carousel_filter.rs and params are compiled unchanged, with the stand-ins of checks/LateSelection.py for the rest of Home Mixer. Ten of the eleven tests of
   video_carousel.rs are run. The other one is about the value model, which is a stand-in here.
3. Made-up pools go through the compiled `select_videos`. Its answer must be that of a rule written in Python, which reads neither Lean nor Rust. The carousel scores must be the
   exact numbers, and a NaN where one is due.
4. The parsed `select_videos`, run by Lean on the bits of f64 with the scores of Rust and with Lean's square root, must give the same answers.
5. The posts of CarouselSelectionProof/Examples.lean are read from that file and must give in Rust what its theorems say. Two of them go through the compiled `VideoCarouselFilter`.
6. Each edit of the Rust must change what compiled Rust does. The parsed edited text, run by Lean, must give what edited Rust gives. The theorem about the text must fail for it.

Standard library only, plus `lean` and `rustc`. Work happens in a temporary folder. CAROUSEL_WORKERS says how many commands run at the same time.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import math
import os
import random
import re
import shutil
import struct
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import LateSelection as Late
import TopKSelection as Top
from TopKSelection import INF, NAN, NEG_NAN, bits, fail, read, run, total

ROOT = Path(__file__).resolve().parent.parent
WORKERS = int(os.environ.get("CAROUSEL_WORKERS", 3))
CAROUSEL, CONFIG, CANDIDATE = Top.CAROUSEL, Top.CONFIG, Top.CANDIDATE
OWN, TOPK, LATE = "CarouselSelectionProof/Source.lean", "TopKProof/Source.lean", "LateSelectionProof/Source.lean"
# Lean file, lean name, upstream file, start of the item
ITEMS = [
    (OWN, "maxAspectRatio", CAROUSEL, "const MAX_VERTICAL_ASPECT_RATIO"),
    (OWN, "maxVideos", CONFIG, "pub const VIDEO_CAROUSEL_MAX_VIDEOS"),
    (OWN, "minVideos", CONFIG, "pub const VIDEO_CAROUSEL_MIN_VIDEOS"),
    (OWN, "selectVideos", CAROUSEL, "pub(crate) fn select_videos<"),
    (OWN, "takeDistinct", CAROUSEL, "fn take_distinct<"),
    (OWN, "cosineSimilarity", CAROUSEL, "fn cosine_similarity("),
    (OWN, "isVertical", CAROUSEL, "fn is_vertical("),
    (OWN, "originalAuthor", CANDIDATE, "    fn get_original_author_id(&self) -> u64 {"),
    (OWN, "semanticIdPrefix", CANDIDATE, "    fn semantic_id_prefix(&self, levels: usize) -> Option<&[i32]> {"),
    (TOPK, "isCarouselVideo", CAROUSEL, "pub(crate) fn is_carousel_video("),
    (TOPK, "videoOpenScore", CAROUSEL, "fn video_open_score("),
    (TOPK, "rank", CAROUSEL, "    pub(crate) fn rank("),
    (LATE, "md5Hashes", CAROUSEL, "fn md5_hashes("),
]
PLACE = {name: (path, first) for _, name, path, first in ITEMS}
# Text that no item holds and the proofs rely on: the types of the fields, whose `clone` and `==` are the library's, and which `HashSet` it is.
FIXED = [(CANDIDATE, f"    pub {field},\n") for field in [
    "author_id: u64", "in_reply_to_tweet_id: Option<u64>", "retweeted_user_id: Option<u64>", "quoted_tweet_id: Option<u64>", "video_embedding: Option<Vec<f32>>", "has_video: Option<bool>",
    "video_aspect_ratio: Option<f32>", "video_media_id: Option<u64>", "video_md5_hashes: Option<Vec<String>>", "media_count: Option<i32>", "semantic_ids: Option<Vec<i32>>",
    "phoenix_scores: PhoenixScores"]] + [
    (CANDIDATE, "impl CandidateHelpers for PostCandidate {\n"),
    (CANDIDATE, "#[derive(Clone, Debug, Default, Serialize, Deserialize)]\npub struct PostCandidate {\n"),
    (CAROUSEL, "use std::collections::HashSet;\n"),
    (CAROUSEL, "    pub(crate) fn score(&self, candidate: &PostCandidate) -> f64 {\n"),
    # The one call of `select_videos`, and where its answer goes.
    (Late.FILES["video_carousel_filter"], "        let carousel = video_carousel::select_videos(\n"),
    (Late.FILES["video_carousel_filter"], "        let _ = query.video_carousel.set(carousel);\n"),
]
NOT_RUN = "    #[test]\n    fn value_model_weight_ranks_by_skip_engage_time() {\n"
# Item, text, replacement. Each text occurs once in the item.
EDITS = [
    ("maxVideos", "= 5", "= 6"),
    ("minVideos", "= 3", "= 2"),
    ("maxAspectRatio", "1.0", "2.0"),
    ("isVertical", "ratio < MAX", "ratio <= MAX"),
    ("isCarouselVideo", "count <= 1", "count < 1"),
    ("isCarouselVideo", "        && candidate.in_reply_to_tweet_id.is_none()\n", ""),
    ("rank", "self.score(b)", "self.score(a)"),
    ("rank", "video_open_score(b).total_cmp(&video_open_score(a))", "video_open_score(a).total_cmp(&video_open_score(b))"),
    ("selectVideos", " && is_vertical(candidate)", ""),
    ("selectVideos", "scoring.rank(a, b)", "scoring.rank(b, a)"),
    ("selectVideos", "videos.len() < VIDEO", "videos.len() <= VIDEO"),
    ("takeDistinct", "|| md5_hashes(video)", "&& md5_hashes(video)"),
    ("takeDistinct", "main_feed.iter().flat_map(md5_hashes).collect()", "HashSet::new()"),
    ("takeDistinct", "filter_map(|post| post.video_media_id)", "filter_map(|post| post.quoted_tweet_id)"),
    ("takeDistinct", "dedupe_by_author && authors", "authors"),
    ("takeDistinct", " if video.quoted_tweet_id.is_none() =>", " =>"),
    ("takeDistinct", ">= threshold", "> threshold"),
    ("takeDistinct", "authors.insert(author)", "authors.insert(video.author_id)"),
    ("takeDistinct", "        prefixes.extend(prefix);\n", ""),
    ("takeDistinct", "        embeddings.extend(embedding);\n", ""),
    ("takeDistinct", "        media_ids.extend(video.video_media_id);\n", ""),
    ("takeDistinct", "        hashes.extend(md5_hashes(video));\n", ""),
    ("cosineSimilarity", "norm_a == 0.0 || norm_b", "norm_a == 0.0 && norm_b"),
    ("cosineSimilarity", "na + x * x", "na + x * y"),
    ("cosineSimilarity", "norm_a.sqrt() * norm_b.sqrt()", "norm_a * norm_b"),
    ("originalAuthor", "self.retweeted_user_id.unwrap_or(self.author_id)", "self.author_id"),
    ("semanticIdPrefix", "codes.len() >= levels", "codes.len() > levels"),
    ("semanticIdPrefix", " && levels > 0", ""),
]


# --- Source text ------------------------------------------------------------------

ENTRY = re.compile(r'^(?:carousel|late|rust|topk)_item (\w+) r##"(.*?)"##$', re.M | re.S)


def item(up, name):
    path, first = PLACE[name]
    return Top.cut(read(up / path), first, path)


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
        if Late.shipped(read(up / path)).count(text) != 1:
            problems.append(f"{path} does not have {text.strip().splitlines()[0]!r}")
    known = [name for file, name, _, _ in ITEMS if file == OWN]
    for path in [root / "CarouselSelection.lean", *sorted((root / "CarouselSelectionProof").glob("*.lean"))]:
        names = re.findall(r"^\s*\w+_items?\s+(\w+)", read(path), re.M)
        if names != (known if path.name == "Source.lean" else []):
            problems.append(f"{path.name} embeds {names}")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be rejected. Returns how many there were."""
    root, src, count = tmp / "repo", tmp / "upstream", 0
    shutil.copytree(ROOT / "CarouselSelectionProof", root / "CarouselSelectionProof")
    for file in ["CarouselSelection.lean", TOPK, LATE]:
        (root / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / file, root / file)
    for path in {p for _, _, p, _ in ITEMS} | {p for p, _ in FIXED}:
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    if problems := compare(src, root):
        fail(problems[0])

    def other(text):
        middle = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        return text[:middle] + text[middle].swapcase() + text[middle + 1:]

    changes = [(root / "CarouselSelection.lean", "namespace CarouselSelection\n", 'namespace CarouselSelection\nrust_item own r##"fn f() {}"##\n')]
    changes += [(src / path, text, other(text)) for path, text in FIXED]
    for file, name, path, first in ITEMS:
        text = item(up, name)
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
    for name, old, new in EDITS:
        if item(up, name).count(old) != 1 or old == new:
            fail(f"cannot edit {old!r} in {name}")
    return count


# --- Cases ------------------------------------------------------------------------

def f32(x):
    """The nearest f32, as the f64 with the same value."""
    return struct.unpack("<f", struct.pack("<f", x))[0]


BELOW_ONE, ABOVE_ONE = f32(1 - 2 ** -24), f32(1 + 2 ** -23)


def request(**more):
    """The arguments of `select_videos` besides the posts. `weights` are those of the video-open prediction and of the weighted score."""
    return {"author": True, "levels": 0, "threshold": None, "weights": (1.0, 0.0), **more}


def post(id, open=0.5, **more):
    """A vertical video of its own author, unlike any other."""
    return {"id": id, "open": open, "weighted": None, "author": id, "via": None, "reply": None, "quoted": None, "video": True, "count": None, "aspect": 0.5625, "codes": None, "vector": None,
            "media": None, "hashes": None, "verdict": "Safe", "labels": [], **more}


def falling(n, **more):
    return [post(i, 1 - i / 100, **more) for i in range(1, n + 1)]


def cases():
    """[(request, pool, feed above)]"""
    rng = random.Random(706805)
    out = [(request(), [], []), (request(), falling(2), []), (request(), falling(3), []), (request(), falling(5), []), (request(), falling(6), []), (request(), falling(20)[::-1], []),
           # The aspect ratio, next to 1 on both sides.
           (request(), [post(i, 0.5, aspect=a) for i, a in enumerate([1.0, BELOW_ONE, ABOVE_ONE, 0.5, 0.0, -0.0, -1.0, INF, -INF, NAN, NEG_NAN, None])], []),
           (request(), [post(i, 0.5, count=n) for i, n in enumerate([None, 0, 1, 2, -1, 2 ** 31 - 1, -2 ** 31])], []),
           (request(), [post(i, 0.5, video=v) for i, v in enumerate([True, False, None, True, True])], []),
           # Every prediction, with the score off: ties of the score, and `total_cmp` on the second key.
           (request(weights=(0.0, 0.0)), [post(i, x) for i, x in enumerate([0.0, -0.0, 5e-324, 0.25, 0.5, 0.25])], []),
           (request(), [post(i, x) for i, x in enumerate([NAN, 1.0, NEG_NAN, INF, -INF, 0.5])], []),
           (request(weights=(0.0, 1.0)), [post(i, 0.5, weighted=x) for i, x in enumerate([NAN, None, 2.0, INF, -INF, -3.0])], []),
           (request(), falling(40), [post(90 + i, media=i, hashes=[str(i)]) for i in range(3)])]
    unit = lambda *v: [f32(x) for x in v]
    # Similarities at, below and above the threshold, vectors of other lengths, zeros, infinities and NaN.
    for threshold in [0.75, 1.0, 0.0, -0.0, -1.0, NAN, INF, -INF, 0.6, 0.8]:
        for author in [True, False]:
            out.append((request(threshold=threshold, author=author), [post(i, 1 - i / 20, vector=v, quoted=q) for i, (v, q) in enumerate([
                (unit(1, 0), None), (unit(1, 0), None), (unit(0.99, 0.1), 7), (unit(3, 4), None), (unit(0, 0), None), (unit(0, 1), None), (unit(1), None), ([], None), (None, None),
                (unit(1, 0, 9), None), (unit(-1, 0), None), (unit(INF, 0), None), (unit(NAN, 1), None), (unit(1, 0), 8), (unit(3e38, 3e38), None), (unit(1e-45, 0), None)])], []))
    for levels in [0, 1, 2, 3, 4, 2 ** 32 - 1]:
        out.append((request(levels=levels), [post(i, 1 - i / 20, codes=c) for i, c in enumerate([[1, 2, 3], [1, 2, 9], [1, 5, 3], None, [], [1], [1, 2, 3, 4], [1, 2, 3], [-1, 2, 3], [2, 1, 3]])], []))
    hashes = "abcdefghij"
    for _ in range(1500):
        q = request(author=rng.random() < .6, levels=rng.choice([0, 1, 2, 3, 3]), threshold=rng.choice([None, .75, .75, .75, 0.0, 1.0, .9, NAN, -1.0]), weights=rng.choice([(1.0, 0.0)] * 3 + [(0.0, 0.0), (0.5, 0.25), (0.0, 1.0)]))
        many = rng.choice([4, 8, 40])

        def one(i):
            pick = rng.choice
            return post(i, pick([None, 0.0, -0.0, NAN, 0.5, 0.5] + [rng.random() for _ in range(9)]), weighted=pick([None, 1.0, 1.0, INF, rng.random()]), author=rng.randrange(many),
                        via=pick([None, None, rng.randrange(many)]), reply=pick([None] * 11 + [3]), quoted=pick([None, None, rng.randrange(5)]), video=pick([True] * 9 + [False, None]),
                        count=pick([None, 0, 1, 1, 1, 1, 2]), aspect=pick([None, .5, .5625, .75, BELOW_ONE, 1.0, 1.5, NAN, .5, .5]),
                        codes=pick([None, [], [rng.randrange(4)], [1, 2, rng.randrange(3)], [rng.randrange(many) for _ in range(4)]]),
                        vector=pick([None, None, [], unit(0, 0), unit(1, 0), unit(.99, .1), unit(0, 1), unit(*[rng.gauss(0, 1) for _ in range(pick([2, 2, 3, 8]))])]),
                        media=pick([None, None, rng.randrange(many)]), hashes=pick([None, None, None, [], [pick(hashes)], [pick(hashes), pick(hashes)]]))

        out.append((q, [one(i) for i in range(rng.choice([0, 2, 3, 5, 9, 14, 25, 40]))], [one(100 + i) for i in range(rng.choice([0, 0, 1, 5, 35]))]))
    return out


# --- The rule -----------------------------------------------------------------------

def root(x):
    return math.sqrt(x) if x >= 0 else NAN


def similarity(a, b):
    dot = left = right = 0.0
    for x, y in zip(a, b):
        dot, left, right = dot + x * y, left + x * x, right + y * y
    return 0.0 if left == 0 or right == 0 else dot / (root(left) * root(right))


def rule(q, pool, above, scores):
    """(positions of the videos in the pool, why the others are out). `scores` are the bits of the carousel scores."""
    why = Counter()
    good = [i for i, p in enumerate(pool) if p["video"] is True and (p["count"] or 0) <= 1 and p["reply"] is None and p["open"] is not None and p["aspect"] is not None and p["aspect"] < 1]
    why["not eligible"] = len(pool) - len(good)
    good.sort(key=lambda i: (-total(scores[i]), -total(bits(pool[i]["open"]))))
    kept, n = [], q["levels"]
    author = lambda p: p["author"] if p["via"] is None else p["via"]
    code = lambda p: p["codes"][:n] if p["codes"] is not None and 0 < n <= len(p["codes"]) else None
    vector = lambda p: p["vector"] if q["threshold"] is not None and p["quoted"] is None else None
    media = lambda p, ps: p["media"] is not None and any(o["media"] == p["media"] for o in ps)
    digest = lambda p, ps: any(h in (o["hashes"] or []) for h in p["hashes"] or [] for o in ps)
    for i in good:
        p, before = pool[i], [pool[j] for j in kept]
        reason = ("full" if len(kept) == 5 else "media above" if media(p, above) else "media id" if media(p, before) else "hash above" if digest(p, above) else "hash" if digest(p, before) else
                  "author" if q["author"] and author(p) in map(author, before) else "codes" if code(p) is not None and code(p) in map(code, before) else
                  "embedding" if vector(p) is not None and any(vector(o) is not None and similarity(vector(o), vector(p)) >= q["threshold"] for o in before) else None)
        if reason is None:
            kept.append(i)
        else:
            why[reason] += 1
    if 0 < len(kept) < 3:
        why["emptied by a duplicate" if len(good) >= 3 else "too few posts"] += 1
    if len(kept) >= 3:
        why["a carousel"] += 1
    return (kept if len(kept) >= 3 else []), why


def encode(items, scores=None):
    """A line for each case: the request, the pool and the feed above. For Lean each post has the bits of its carousel score too. An f32 is written as the f64 with its value."""
    num, opt = (lambda x: "-" if x is None else str(bits(x))), (lambda x: "-" if x is None else str(int(x)))
    many = lambda xs, f=str: "-" if xs is None else ",".join(map(f, xs)) or "+"
    lines = []
    for k, (q, pool, above) in enumerate(items):
        def row(p, score):
            return " ".join([str(p["id"]), opt(p["author"]), opt(p["via"]), opt(p["reply"]), opt(p["quoted"]), opt(p["video"]), opt(p["count"]), num(p["aspect"]), num(p["open"]), num(p["weighted"]),
                             many(p["codes"]), many(p["vector"], num), opt(p["media"]), many(p["hashes"]), p["verdict"], many(p["labels"]), str(score)])
        head = " ".join([opt(q["author"]), str(q["levels"]), num(q["threshold"]), *map(num, q["weights"])])
        lines.append("#".join([head, ";".join(row(p, scores[k][i] if scores else 0) for i, p in enumerate(pool)), ";".join(row(p, 0) for p in above)]))
    return "\n".join(lines) + "\n"


# --- Compiled Rust ------------------------------------------------------------------

DRIVER = """
use filters::video_carousel_filter::VideoCarouselFilter;
use models::{brand_safety::BrandSafetyVerdict, candidate::*, query::*};
use util::upstream_carousel::{select_videos, CarouselScoring};
use xai_candidate_pipeline::filter::Filter;
fn opt<T: std::str::FromStr>(s: &str) -> Option<T> { if s == "-" { None } else { s.parse().ok().or_else(|| panic!("{s}")) } }
fn num(s: &str) -> Option<f64> { opt::<u64>(s).map(f64::from_bits) }
fn many(s: &str) -> Option<Vec<String>> { match s { "-" => None, "+" => Some(vec![]), _ => Some(s.split(',').map(String::from).collect()) } }
fn small(s: &str) -> f32 { let x = num(s).unwrap(); let y = x as f32; assert!(x.is_nan() || f64::from(y).to_bits() == x.to_bits()); y }
fn read(rows: &str, tag: &str) -> Vec<PostCandidate> {
    rows.split(';').filter(|r| !r.is_empty()).enumerate().map(|(i, r)| {
        let w: Vec<&str> = r.split(' ').collect();
        PostCandidate {
            tweet_text: format!("{tag}{i}"), tweet_id: opt(w[0]).unwrap(), author_id: opt(w[1]).unwrap(), retweeted_user_id: opt(w[2]), in_reply_to_tweet_id: opt(w[3]), quoted_tweet_id: opt(w[4]),
            has_video: opt::<u8>(w[5]).map(|x| x == 1), media_count: opt(w[6]), video_aspect_ratio: (w[7] != "-").then(|| small(w[7])),
            phoenix_scores: PhoenixScores { video_open_score: num(w[8]), ..Default::default() }, weighted_score: num(w[9]),
            semantic_ids: many(w[10]).map(|v| v.iter().map(|x| x.parse().unwrap()).collect()), video_embedding: many(w[11]).map(|v| v.iter().map(|x| small(x)).collect()),
            video_media_id: opt(w[12]), video_md5_hashes: many(w[13]),
            brand_safety_verdict: Some(match w[14] { "Safe" => BrandSafetyVerdict::Safe, "HighRisk" => BrandSafetyVerdict::HighRisk, x => panic!("{x}") }),
            safety_labels: many(w[15]).unwrap_or_default().iter().map(|n| SafetyLabelInfo { label_type: xai_x_thrift::tweet_safety_label::SafetyLabelType(n.parse().unwrap()) }).collect(),
            ..Default::default()
        }
    }).collect()
}
fn one(line: &str, filter: bool) -> String {
    let parts: Vec<&str> = line.split('#').collect();
    let w: Vec<&str> = parts[0].split(' ').collect();
    let (pool, above) = (read(parts[1], ""), read(parts[2], "a"));
    let mut r = xai_feature_switches::Results::default();
    for (key, x) in [("video_open_weight", num(w[3]).unwrap()), ("weighted_score_weight", num(w[4]).unwrap()), ("immersive_vqv_weight", 0.0), ("open_times_immersive_dwell_weight", 0.0),
        ("video_continuation_weight", 0.0), ("not_interested_weight", 0.0), ("value_model_weight", 0.0)] {
        r.override_fs(format!("rust_home_mixer_video_carousel_{key}"), &x.to_string());
    }
    if filter {
        // The request of `filter_example`. The other switches keep the published values.
        for (key, x) in [("enable_video_carousel", "true"), ("enable_video_carousel_take_from_feed", "true"), ("video_carousel_position", "2"), ("video_carousel_excluded_safety_labels", "L2")] {
            r.override_fs(format!("rust_home_mixer_{key}"), x);
        }
    }
    let q = ScoredPostsQuery { params: r.into(), video_carousel_eligible: true, ..Default::default() };
    // A picked post is one of the pool, unchanged.
    let show = |cs: &[PostCandidate]| cs.iter().map(|c| {
        assert_eq!(format!("{:?}", pool[c.tweet_text.parse::<usize>().unwrap()]), format!("{c:?}"));
        c.tweet_text.clone()
    }).collect::<Vec<_>>().join(" ");
    if filter {
        assert!(VideoCarouselFilter.enable(&q));
        let r = VideoCarouselFilter.filter(&q, pool.clone());
        return format!("{}|{}|{}", show(&r.kept), show(&r.removed), show(q.video_carousel.get().unwrap()));
    }
    let scoring = CarouselScoring::from_query(&q);
    let scores = || pool.iter().map(|c| scoring.score(c).to_bits().to_string()).collect::<Vec<_>>().join(" ");
    let before = scores();
    let picked = select_videos(&pool, &above, &scoring, w[0] == "1", w[1].parse().unwrap(), num(w[2]));
    assert_eq!(before, scores());
    format!("{}|{before}", show(&picked))
}
fn main() {
    let filter = std::env::args().nth(1).is_some();
    for line in std::io::stdin().lines() { println!("{}", one(&line.unwrap(), filter)); }
}
"""


def link(base):
    return ["-L", base] + [x for name in ["xai_stats_macro", "xai_safety_label_store", *Late.CRATES] for x in ["--extern", name]]


def libraries(up, base):
    """The stand-ins, and the crate of the pipeline with upstream's selector and `Filter`."""
    Late.libraries(base)
    runner = read(up / Late.RUNNER)
    crate = (Late.CRATE.replace("RUNFILTERS", Late.method(runner, "fn run_filters(")).replace("LATEFILTERS", Late.method(runner, "fn filter_post_selection("))
             .replace("SELECTOR", str(up / Top.SELECTOR)).replace("SELECT\n", Late.method(runner, "fn select(") + "\n").replace("STAGES", Late.stages(runner))
             .replace('FILTER"', f'{up / Late.FILTER}"').replace("UPSTREAM", str(up)))
    Top.rustc(base, "xai_candidate_pipeline", crate, "--crate-type", "rlib", "-C", "opt-level=1", *link(base))
    return base


def build(up, base, out, edit=None, tests=False):
    """The driver over upstream's files, with at most one edit: (item, old, new). With `tests`, the tests of video_carousel.rs."""
    out.mkdir()
    texts = {p: read(up / p) for p in [CAROUSEL, CONFIG, CANDIDATE]}
    if edit:
        name, old, new = edit
        path, whole = PLACE[name][0], item(up, name)
        if texts[path].count(whole) != 1:
            fail(f"cannot edit {name}")
        texts[path] = texts[path].replace(whole, whole.replace(old, new))
    if tests:
        a = texts[CAROUSEL].index(NOT_RUN)
        texts[CAROUSEL] = texts[CAROUSEL][:a] + texts[CAROUSEL][texts[CAROUSEL].index("\n    }\n", a) + 7:]
    (out / "params").mkdir()
    for name in ["mod", "param"]:
        shutil.copy(up / f"home-mixer/params/{name}.rs", out / f"params/{name}.rs")
    (out / "params/config.rs").write_text(texts[CONFIG])
    (out / "video_carousel.rs").write_text(texts[CAROUSEL])
    helpers = "\n".join(Top.cut(texts[CANDIDATE], f"    fn {n}(&self{more}", CANDIDATE) for n, more in [
        ("get_original_tweet_id", ") -> u64 {"), ("get_original_author_id", ") -> u64 {"), ("semantic_id_prefix", ", levels: usize) -> Option<&[i32]> {")])
    verdict = next(t for p, t in Late.FIXED if p == Late.SAFETY).replace(", serde::Serialize, serde::Deserialize", "")
    home = ((Top.HOME if tests else Late.HOME).replace("HELPERS", helpers).replace("SIDSOURCE", Top.cut(read(up / Top.SID), "pub fn sid_source_enabled(", Top.SID)).replace("VERDICT", verdict)
            .replace("UPSTREAM/home-mixer/params/mod.rs", str(out / "params/mod.rs")).replace('"CAROUSEL"', f'"{out / "video_carousel.rs"}"').replace('"TOPK"', f'"{up / Top.TOP_K}"'))
    for name, path in {**Late.FILES, **Late.EARLY}.items():
        home = home.replace(f'"{name.upper()}"', f'"{up / path}"')
    extern = [*link(base), "--extern", "xai_candidate_pipeline"]
    if tests:
        Top.rustc(out, "tests", home, "--test", *extern)
        return out / "tests"
    Top.rustc(out, "driver", home + DRIVER, "-C", "debuginfo=0", *extern)
    return out / "driver"


def answers(driver, items):
    """[(positions, bits of the scores)] from compiled Rust."""
    out = []
    for line in Top.results(driver, encode(items), len(items)):
        picked, scores = line.split("|")
        out.append(([int(x) for x in picked.split()], [int(x) for x in scores.split()]))
    return out


# --- The posts of Examples.lean -------------------------------------------------------

EXAMPLES = "CarouselSelectionProof/Examples.lean"
NAMES = {"opening": "open", "author": "author", "via": "via", "replyTo": "reply", "quoted": "quoted", "count": "count", "aspect": "aspect", "codes": "codes", "vector": "vector", "media": "media",
         "hashes": "hashes", "labels": "labels"}


def rows(text):
    """The posts `{ id := .., .. }` in a piece of Lean text."""
    out = []
    for r in re.findall(r"\{ (id := .*?) \}", text):
        p = {}
        for field, value in re.findall(r'(\w+) := (some \[.*?\]|\[.*?\]|some [\d.]+|"[^"]*"|\w+)', r):
            value = value.removeprefix("some ")
            if field == "id":
                p["id"] = int(value)
            elif field == "verdict":
                p["verdict"] = value.strip('"').split("::")[1]
            else:
                p[NAMES[field]] = None if value == "none" else eval(value, {"__builtins__": {}})
        out.append(post(**p))
    return out


def examples():
    """[(what, case, ids that the theorem states)]"""
    text = read(ROOT / EXAMPLES)

    def case(name):
        """The pool and the feed above of a `def`."""
        body = re.search(rf"^def {name}\b.*?(?=\n(?:/--|def|theorem|\n))", text, re.M | re.S)[0]
        pool, _, above = body.partition("above := ")
        return rows(pool), rows(above)

    out = []

    def add(what, pool, above, want, **q):
        if f"some {want}" not in text:
            fail(f"{EXAMPLES} does not say {want}")
        out.append((what, (request(**q), pool, above), want))

    add("three", *case("three"), [1, 2, 3])
    for name in ["sameAuthor", "sameOriginal", "sameMedia", "sameHash", "seenAbove"]:
        add(name, *case(name), [])
    for name, want in [("sameAuthor", [1, 2, 3]), ("sameOriginal", [1, 2, 3]), ("sameMedia", [])]:
        add(f"{name}, no author switch", *case(name), want, author=False)
    fourth = rows(re.search(r"^theorem next_fills.*", text, re.M)[0])
    add("a fourth", case("sameAuthor")[0] + fourth, [], [1, 3, 4])
    best, *rest = case("greedy")[0]
    add("greedy false", rest, [], [2, 3, 4])
    add("greedy true", [best, *rest], [], [])
    add("eight", *case("eight"), [1, 4, 5, 6, 7])
    add("eight, no author switch", *case("eight"), [1, 2, 3, 4, 5], author=False)
    add("mixed", *case("mixed"), [8, 7, 1])
    for levels, want in [(2, [1, 3, 4, 5]), (1, []), (3, [1, 2, 3, 4, 5]), (0, [1, 2, 3, 4, 5])]:
        add(f"codes, {levels} levels", *case("coded5"), want, levels=levels)
    for threshold, want in [(.75, [1, 3, 4, 5]), (1.0, [1, 3, 4, 5]), (None, [1, 2, 3, 4, 5])]:
        add(f"embeddings, threshold {threshold}", *case("embedded"), want, threshold=threshold)
    body = re.search(r"^def feed \(author : Nat\).*?\n\n?(?=/--)", text, re.M | re.S)[0].replace("some 0.4, author }", "some 0.4 }")
    feed, filtered = rows(body), []
    if [len(p) for p, _ in map(case, ["three", "greedy", "eight", "mixed", "coded5", "embedded"])] != [3, 4, 8, 8, 5, 5] or len(feed) != 7:
        fail(f"the posts of {EXAMPLES} are read wrong")
    for author, want in [(6, ([1, 4, 5], [2, 3, 6, 7], [2, 3, 6])), (2, ([1, 2, 3, 4, 5, 6, 7], [], []))]:
        if f"filtered (feed {author}) = some ({', '.join(map(str, want))})" not in text:
            fail(f"{EXAMPLES} does not say {want} for the filter")
        filtered.append(((request(), [{**p, "author": author} if p["id"] == 6 else p for p in feed], []), want))
    return out, filtered


# --- Lean ---------------------------------------------------------------------------

def bits64():
    """`Bits64` and its `FloatModel`, from the runner of checks/TopKSelection.py: numbers are bits there, because Lean's `Float` has one NaN."""
    a, b = "structure Bits64 where\n", "def order (l : List (Val Bits64))"
    if Top.RUNNER.count(a) != 1 or Top.RUNNER.count(b) != 1:
        fail("the runner of TopKSelection.py has changed")
    return Top.RUNNER[Top.RUNNER.index(a):Top.RUNNER.index(b)]


CORE = """import CarouselSelectionProof.Select
namespace CarouselSelectionProof.Check
open Bridge SelectorProof
BITS64
abbrev B := Val Bits64
def nat (s : String) : Option Nat := s.toNat?
def num (s : String) : Option Bits64 := s.toNat?.map fun b => ⟨b.toUInt64⟩
def many (s : String) : Option (List String) := if s == "-" then none else if s == "+" then some [] else some (s.splitOn ",")
def readPost (tag : String) (s : String) (i : Nat) : B := match s.splitOn " " with
  | [id, au, vi, re, qu, hv, co, ar, op, _, cs, ve, me, ha, _, _, sc] => .struct "PostCandidate" [
      ("tweet_text", .str (tag ++ toString i)), ("tweet_id", u64 id.toNat!), ("author_id", u64 au.toNat!), ("retweeted_user_id", optV u64 (nat vi)), ("in_reply_to_tweet_id", optV u64 (nat re)),
      ("quoted_tweet_id", optV u64 (nat qu)), ("has_video", optV boolV ((nat hv).map (· == 1))), ("media_count", optV i32V co.toInt?), ("video_aspect_ratio", optV .flt (num ar)),
      ("phoenix_scores", .struct "PhoenixScores" [("video_open_score", optV .flt (num op))]), ("semantic_ids", optV codesV ((many cs).map (·.filterMap String.toInt?))),
      ("video_embedding", optV vectorV ((many ve).map (·.filterMap num))), ("video_media_id", optV u64 (nat me)), ("video_md5_hashes", optV (fun l => .list (l.map .str)) (many ha)),
      ("rust_score", optV .flt (num sc))]
  | _ => .unit
def parts : Parts Bits64 where
  fm := fm
  root x := asBits x.val.sqrt
  stable c l := some (l.mergeSort fun a b => c a b != some .gt)
  score as s := match as with
    | [.val .unit, .val v] => match fieldV "rust_score" v with
      | some (.some (.flt x)) => .ok (.flt x) s
      | _ => .stuck "score"
    | _ => .stuck "score"
def place (v : B) : String := match fieldV "tweet_text" v with | some (.str i) => i | _ => "?"
def posts (tag s : String) : List B := ((s.splitOn ";").filter (· != "")).zipIdx.map fun (p, i) => readPost tag p i
def one (select : List (Arg Bits64) → Env Bits64 → Res Bits64 B) (line : String) : String := match line.splitOn "#" with
  | [head, pool, above] => match head.splitOn " " with
    | [au, le, th, _, _] =>
      match select [.val (.list (posts "" pool)), .val (.list (posts "a" above)), .val .unit, .val (.bool (au == "1")), .val (usz le.toNat!), .val (optV .flt (num th))] [] with
      | .ok (.list vs) [] => " ".intercalate (vs.map place)
      | .stuck w => "stuck " ++ w
      | _ => "other"
    | _ => "bad request"
  | _ => "bad case"
def runAll (select : List (Arg Bits64) → Env Bits64 → Res Bits64 B) (file : String) (tag : String := "") : IO Unit := do
  for l in (← IO.FS.readFile file).splitOn "\\n" do
    if l != "" then IO.println (tag ++ one select l)
end CarouselSelectionProof.Check
"""
SCOPE = "variable (fm : FloatModel F) (c : Clip F) (s : Env F)"
# The theorems about an item, with what they need in scope. `X_shape` says which tree the text has, and the proof about the function is about that tree.
PROOFS = {
    "maxVideos": ("", [("Context", "most_source")]), "minVideos": ("", [("Context", "least_source")]), "maxAspectRatio": ("", [("Context", "ratio_source")]),
    "isVertical": (SCOPE, [("Leaves", "vertical_run")]), "isCarouselVideo": (SCOPE, [("Leaves", "video_run")]), "originalAuthor": (SCOPE, [("Leaves", "author_run")]),
    "rank": ("", [("Leaves", "rank_run")]), "semanticIdPrefix": ("", [("Leaves", "code_run")]), "cosineSimilarity": ("", [("Leaves", "cosine_shape")]),
    "takeDistinct": ("", [("Take", "take_shape")]), "selectVideos": ("", [("Select", "select_shape")]),
}
OPENS = ["open Bridge SelectorProof", "open LateSelectionProof (Late encs joinLists md5Fn md5_run prefixName prefixFn prefix_run)", "variable {F : Type}"]


def declaration(file, name):
    m = re.search(rf"^theorem {re.escape(name)}\b.*\n(?:[ \t].*\n)*", read(ROOT / f"CarouselSelectionProof/{file}.lean"), re.M)
    if not m:
        fail(f"no {name} in {file}.lean")
    return m[0]


def linking(name):
    """The part of Context.lean that links the functions, once more, for an edited `name`."""
    text = read(ROOT / "CarouselSelectionProof/Context.lean")
    a, b = "section\nvariable (fm : FloatModel F) (root : F → F)\n", "/-- `sv` is a value"
    if text.count(a) != 1 or text.count(b) != 1:
        fail("Context.lean has another form")
    text = text[text.index(a):text.index(b)]
    if name == "semanticIdPrefix":
        text = "read_forms codeBody Src.semanticIdPrefix\n" + text
    if name == "isCarouselVideo":
        video = 'def isVideoFn (fm : FloatModel F) := callFn (TopKProof.plain fm) "Self" Src.isCarouselVideo\n'
        if read(ROOT / "TopKProof/Context.lean").count(video.replace("TopKProof.", "")) != 1:
            fail("TopKProof/Context.lean links is_carousel_video in another way")
        text = video + text
    return redirect(text, name)


def redirect(text, name):
    """The names of the copy instead of those of the published text."""
    text = re.sub(r"\bP\.(rank|ctx|select)\b", r"(Parts.\1 P)", text)
    if name in ("rank", "isCarouselVideo"):
        text = text.replace(f"TopKProof.Src.{name}", f"Src.{name}").replace("TopKProof.isVideoFn", "isVideoFn" if name == "isCarouselVideo" else "TopKProof.isVideoFn")
    return text


def edited(up, proofs):
    """A Lean file with the functions linked again around the text of an item: first each item as it is, then each edit. With `proofs` it has the theorems and nothing to run.
    Also [(what, edited or not, first line, first line of the theorem, line after)]. A warning is no error in this file, so that a linter cannot make an edit count as noticed."""
    lines = ["import CarouselSelectionProof.Select" if proofs else "import CarouselCheck", "set_option maxRecDepth 100000"]
    if proofs:
        # Only the negative controls require actual proof errors. Keep the generated execution driver strict.
        lines.append("set_option warningAsError false")
    spans = []
    for k, (name, old, new) in enumerate([(n, "", "") for n in PROOFS] + EDITS):
        start, text = len(lines) + 1, item(up, name)
        kind = "rust_item" if "const " in text and "f32" not in text else "carousel_item"
        lines += [f"namespace CarouselSelectionProof.Edit{k}", *OPENS, "namespace Src"] + f'{kind} {name} r##"{text.replace(old, new) if old else text}"##'.split("\n") + ["end Src"]
        lines += linking(name).split("\n")
        middle = len(lines) + 1
        if proofs:
            scope, theorems = PROOFS[name]
            lines += (scope + "\n" + redirect("\n".join(declaration(*t) for t in theorems), name)).split("\n")
        lines += [f"end CarouselSelectionProof.Edit{k}"]
        spans.append((f"{old!r} to {new!r} in {name}" if old else f"the text of {name}", bool(old), start, middle, len(lines) + 1))
    return lines, spans


class Lean(Late.Lean):
    """The modules that `select_videos` needs, compiled in a folder."""

    def __init__(self, tmp, pool):
        self.lib, self.jobs, self.pool = tmp / "lean", {}, pool
        self.lib.mkdir()
        self.visit("CarouselSelectionProof.Select")


# --- The check ------------------------------------------------------------------------

def main():
    args = sys.argv[1:]
    only_text = args[:1] == ["--text"]
    if len(args) != 1 + only_text:
        raise SystemExit(__doc__)
    up, clock = Path(args[-1]).resolve(), time.monotonic()
    if problems := compare(up, ROOT):
        fail("; ".join(problems))
    named, filtered = examples()
    items = [c for _, c, _ in named] + cases()
    with TemporaryDirectory(prefix="carousel-selection-") as folder, ThreadPoolExecutor(WORKERS) as pool, ThreadPoolExecutor(1) as lead:
        tmp = Path(folder).resolve()
        (tmp / "drift").mkdir()
        print(f"ok    {len(ITEMS)} items match upstream, {test_compare(up, tmp / 'drift')} altered copies do not", flush=True)
        if only_text:
            return
        lean = Lean(tmp, pool)
        compiled = lead.submit(lean.compile_all)
        base = libraries(up, tmp / "crates")
        rust, tests = pool.submit(build, up, base, tmp / "published"), pool.submit(build, up, base, tmp / "tests", None, True)
        driver = rust.result()
        done = run([tests.result(), "util::video_carousel::", "--test-threads=2"], tmp)
        passed, there = re.search(r"(\d+) passed; 0 failed", done.stdout), read(up / CAROUSEL).count("#[test]")
        if done.returncode or not passed or int(passed[1]) != there - 1:
            fail(f"the tests of {CAROUSEL}: {there - 1} wanted\n{done.stdout[-3000:]}")

        # Rust and the rule.
        real, why = answers(driver, items), Counter()
        for (q, posts, above), (picked, scores) in zip(items, real):
            if len(scores) != len(posts):
                fail(f"{len(scores)} scores for {len(posts)} posts")
            for p, got in zip(posts, scores):
                due = Top.score_bits(q, p)
                if got not in (Top.NANS if due is None else (due,)):
                    fail(f"the carousel score of {p} is {got:#x}")
            want, reasons = rule(q, posts, above, scores)
            if picked != want:
                fail(f"select_videos picks {picked}, the rule {want}\n{q}\n{posts}\n{above}")
            why += reasons
            sizes = Counter({f"{len(picked)} videos": 1})
            why += sizes
        for (what, (_, posts, _), want), (picked, _) in zip(named, real):
            if [posts[i]["id"] for i in picked] != want:
                fail(f"{what}: Rust gives {[posts[i]['id'] for i in picked]} and Examples.lean says {want}")
        for ((q, posts, _), want), line in zip(filtered, Top.results(driver, encode([c for c, _ in filtered]), len(filtered), "filter")):
            if (got := tuple([posts[int(i)]["id"] for i in part.split()] for part in line.split("|"))) != want:
                fail(f"filter_example: Rust gives {got} and Examples.lean says {want}")
        reach = ["not eligible", "full", "media above", "media id", "hash above", "hash", "author", "codes", "embedding", "emptied by a duplicate", "a carousel", "0 videos", "3 videos", "4 videos", "5 videos"]
        if missing := [r for r in reach if not why[r]]:
            fail(f"never reached: {missing}")
        print(f"ok    upstream's files compile and {there - 1} of the {there} tests of video_carousel.rs pass. Compiled select_videos follows the rule on {len(items)} pools. "
              f"{len(named)} examples and {len(filtered)} runs of VideoCarouselFilter give in Rust what the theorems say. Reached: " + ", ".join(f"{r} {why[r]}" for r in reach), flush=True)

        # The edits run on the examples, on the cases written by hand and on a part of the random ones.
        few = items[:len(items) - 1500 + 400]
        jobs = [pool.submit(build, up, base, tmp / f"edit{k}", e) for k, e in enumerate(EDITS)]
        modules = compiled.result()

        def ask(name, body):
            (tmp / f"{name}.lean").write_text(body)
            done = run(["lean", "--run", tmp / f"{name}.lean"], tmp, timeout=1800, LEAN_NUM_THREADS="1", LEAN_PATH=str(lean.lib))
            if done.returncode:
                fail(f"{name}\n{done.stdout[:3000]}")
            return done.stdout.split("\n")[:-1]

        def agree(what, items, said, real):
            if len(said) != len(real):
                fail(f"{what}: {len(said)} answers for {len(real)} pools\n{said[:3]}")
            for (q, posts, above), a, (b, _) in zip(items, said, real):
                if a != " ".join(map(str, b)):
                    fail(f"{what}\n{q}\n{posts}\n{above}\nLean {a}\nRust {b}")

        (tmp / "CarouselCheck.lean").write_text(CORE.replace("BITS64", bits64()))
        if (done := lean.compile(tmp / "CarouselCheck.lean", "CarouselCheck", tmp)).returncode:
            fail(f"the driver in Lean\n{done.stdout[:3000]}")
        proofs = pool.submit(Late.check_proofs, "CarouselEdits", *edited(up, True), lean, tmp)
        whole = encode(items, [s for _, s in real]).splitlines()
        for k in range(WORKERS):
            (tmp / f"cases{k}").write_text("\n".join(whole[k::WORKERS]) + "\n")
        shares = [pool.submit(ask, f"Main{k}", f'import CarouselCheck\ndef main : IO Unit := CarouselSelectionProof.Check.runAll CarouselSelectionProof.Check.parts.select "cases{k}"\n') for k in range(WORKERS)]
        for k, job in enumerate(shares):
            agree("the published texts", items[k::WORKERS], job.result(), real[k::WORKERS])
        print(f"ok    the parsed select_videos, run by Lean on the bits of f64, picks the same on all {len(items)} pools, with {modules} modules compiled", flush=True)

        changed, given = [], []
        for edit, job in zip(EDITS, jobs):
            given.append(answers(job.result(), few))
            # Rust leaves the sign of a NaN score open. A pool where another build has another sign is no evidence.
            changed.append(sum(a != b for (a, s), (b, t) in zip(given[-1], real) if s == t))
            if not changed[-1]:
                fail(f"the edit {edit[1]!r} to {edit[2]!r} in {edit[0]} changes nothing in compiled Rust")
        proofs.result()
        lines, spans = edited(up, False)
        todo = [real[:len(few)]] * len(PROOFS) + given
        (tmp / "CarouselFollow.lean").write_text("\n".join(lines) + "\n")
        if (done := lean.compile(tmp / "CarouselFollow.lean", "CarouselFollow", tmp)).returncode:
            fail(f"the edited texts in Lean\n{done.stdout[:3000]}")
        for i, want in enumerate(todo):
            (tmp / f"few{i}").write_text(encode(few, [s for _, s in want]))

        def follow(k):
            calls = "\n".join(f'  CarouselSelectionProof.Check.runAll (CarouselSelectionProof.Edit{i}.Parts.select CarouselSelectionProof.Check.parts) "few{i}" "{i}\\t"' for i in range(len(todo)) if i % WORKERS == k)
            return ask(f"Follow{k}", f"import CarouselFollow\ndef main : IO Unit := do\n{calls}\n")

        said = [l.split("\t", 1) for job in [pool.submit(follow, k) for k in range(WORKERS)] for l in job.result()]
        for i, ((what, *_), want) in enumerate(zip(spans, todo)):
            agree(what, few, [l for n, l in said if n == str(i)], want)
        print(f"ok    each of {len(EDITS)} edits changes what compiled Rust picks, in {min(changed)} to {max(changed)} of {len(few)} pools. The parsed edited text picks the same as edited Rust in all of them, "
              f"and the theorem about the text fails. {len(PROOFS)} copies of the unedited texts compile", flush=True)
    print(f"PASS in {time.monotonic() - clock:.0f} s")


if __name__ == "__main__":
    main()
