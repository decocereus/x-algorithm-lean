"""Check ScoreComposition.lean and run its examples through the pinned Rust.

usage: python3 -B checks/ScoreComposition.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. It reuses the
build and the stand-in crates of checks/Scoring.py. Each page takes the whole
path at published defaults: Home Mixer's local scores and request, vm-ranker's
rank(), and Home Mixer's merge. Everything is built in a private temporary
directory.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import random
import re
import sys

import Scoring as S

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
HM = "home-mixer/"
# Files that decide which paths compute the session-time term. Read, not run.
PATHS = {
    HM + "scorers/phoenix_scorer.rs":
        "729b9f45e80590e79db7fd09a7b5ddc3b83a10cb9d148aa55e209799ce56bdeb",
    HM + "filters/drop_duplicates_filter.rs":
        "5cd6847edb55c5e7288d11743a8e85ba54b2d14c240cde00ada7cf9a6f6c48cb",
    HM + "candidate_pipeline/phoenix_candidate_pipeline.rs":
        "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
    HM + "query_hydrators/cached_posts_query_hydrator.rs":
        "11893f8bd5bde8dc3238d22b6671a56552c8b5c67a0de2a5df38fb467469b917",
    HM + "side_effects/redis_post_candidate_cache_side_effect.rs":
        "c81beba066a49a371f974493450017f7b25f63f1b1c61424eb39495590136dac",
    HM + "models/query.rs":
        "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
}

# One default scoring pass. Prints final scores, then the locally computed ones.
RUST_PAGE = """
fn page(t: &mut T) -> String {
  let posts = t.v(post);
  let query = ScoredPostsQuery::default();
  let weighted = fallback::weighted(&query, &posts);
  let scored: Vec<PostCandidate> = weighted.iter().map(|&x| PostCandidate {
    weighted_score: Some(x), score: Some(x), ..Default::default() }).collect();
  let shape = fallback::Shape { omit_cached_weighted_score: query.params.get(home_mixer::params::ValueModelMode) == "multiplicative" };
  let req = pb::RankRequest { viewer_id: 7, value_model_id: "dpp".into(), compute_value_model: true,
    candidates: posts.iter().zip(&scored).map(|(c, l)| shape.candidate(c, l)).collect(),
    viewer: Some(pb::ViewerContext { user_id: 7, now_ms: 1_800_000_000_000, ..Default::default() }), ..Default::default() };
  let config = Some(Arc::new(ranking_config::RankingConfig::from_yaml("").unwrap()));
  let rows = wait(scoring::rank(req, scoring::RankContext { config, ..Default::default() })).unwrap();
  assert!(rows.iter().map(|r| r.tweet_id).eq(posts.iter().map(|p| p.tweet_id)), "one reply row per post, in order");
  let done = fallback::merge(fallback::Response { candidates: rows }, &posts, scored);
  ws(&done.iter().map(|d| d.score.unwrap()).collect::<Vec<_>>()) + " ; " + &ws(&weighted)
}
fn main() {"""

LEAN_PAGE = """
def runPage : R String := do
  let posts ← vec (do return ({ tweet_id := ← nat, author_id := ← nat, in_network := ← opt flag, in_reply_to := ← opt nat,
    retweeted := ← opt nat, mutual_follow := ← opt flag, min_video_duration_ms := ← opt int, quoted_video_duration_ms := ← opt int,
    weighted_score := ← opt (num exact), phoenix_scores := ← heads exact } : Post' Rat))
  let small := fun c => localWeighted exact.lib (localWeights defaults "weighted" 0 0 0) false c
  return nums exact (ForYou.ScoreComposition.homeScores exact.lib (fun _ => 0) none none small posts) ++ " ; " ++ nums exact (posts.map small)

def runLine"""


def check_proofs(tmp, env, text):
    if re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|^\s*axiom\b", text, re.M):
        raise SystemExit("ScoreComposition.lean uses a construct this check forbids")
    for name in ("Ranking", "Scoring", "ScoreComposition"):
        (tmp / f"{name}.lean").write_text((ROOT / f"{name}.lean").read_text())
        S.run(["lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], tmp, env)
    names = re.findall(r"^theorem ([\w.']+)", text, re.M)
    (tmp / "Audit.lean").write_text("import ScoreComposition\n" + "".join(
        f"#print axioms ForYou.ScoreComposition.{n}\n" for n in names))
    out = S.run(["lean", "Audit.lean"], tmp, env)
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    if not names or used - S.ALLOWED_AXIOMS or out.count("'ForYou.ScoreComposition.") != len(names):
        raise SystemExit(out)
    return f"proofs: {len(names)} theorems, axioms {sorted(used)}"


def check_settings(text, vm):
    """Every field of `published` against vm-ranker/params.rs."""
    block = text.split("def published : VmParams Rat where", 1)[1].split("\n\n", 1)[0]
    ours = dict(re.findall(r"(\w+) := ([^\s{,}]+)", block))
    assert ours.pop("weights") == "defaults"
    fields = {f.replace("ctx.", ""): p for f, p in S.EXTRA}
    if set(ours) != set(fields):
        raise SystemExit(f"published: fields {set(ours) ^ set(fields)}")
    for field, param in fields.items():
        a, b = ours[field].strip('"'), vm[param][2].strip('"').replace("_", "")
        if (a != b) if vm[param][0] in ("bool", "String") else Fraction(a) != Fraction(b):
            raise SystemExit(f"published: {field} is {ours[field]}, source {vm[param][2]}")
    print(f"settings: {len(fields)} ranker settings equal the published defaults")


def check_paths(upstream, files):
    """Which paths can compute the term, as facts about the pinned text."""
    text = dict(files)
    for path, digest in PATHS.items():
        data = (upstream / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"{path} is not the pinned file")
        text[path] = data.decode()
    flat = {p: re.sub(r"\s+", " ", t) for p, t in text.items()}

    def has(path, *parts):
        for part in parts:
            if part not in flat[path]:
                raise SystemExit(f"{path} lacks {part!r}")

    # The only writer of the prediction, and when it is off.
    has(HM + "scorers/phoenix_scorer.rs", "const HOME_FUTURE_TIME_5M_INDEX: usize = 4;",
        "const HOME_FUTURE_TIME_5M_SCALE_SECS: f64 = 300.0;",
        "if query.reuses_cached_scores() { return false; }", "if query.scoring_sequence.is_none()")
    has(HM + "models/query.rs", "self.has_cached_posts && !self.rescore_cached_posts")
    has(HM + "query_hydrators/cached_posts_query_hydrator.rs", "const MIN_CACHED_POSTS_THRESHOLD: usize = 500;",
        "if rescore { for post in &mut cached_posts { post.weighted_score = None; } }")
    has(HM + "side_effects/redis_post_candidate_cache_side_effect.rs", "REDIS_TTL_SECONDS: u64 = 180;",
        ".filter(|c| c.weighted_score.is_some_and(|s| s > 0.0))")
    # The local scorer has no such term. The ranker centers after its candidate list is built.
    has(HM + "scorers/value_model.rs", "future_time_5m: 0.0,", "future_time_5m_centered_secs: None,")
    has("vm-ranker/scoring/value_model.rs",
        "let mut inputs = candidate_inputs(req, params, &weights); if weights.future_time_5m != 0.0 { "
        "set_future_time_5m_centered_secs(&mut inputs); }",
        "&& req.viewer_following_count >= NEW_USER_MIN_FOLLOWING")
    # One request entry per candidate, one reply row per entry, distinct ids.
    request = HM + "scorers/vm_ranker_request.rs"
    has(request, "candidates .iter() .zip(local) .enumerate() .map(|(i, (c, local))|", "compute_value_model: true,",
        "..Default::default()")
    if "viewer_following_count" in text[request]:
        raise SystemExit("the request sets viewer_following_count")
    has("vm-ranker/scoring/mod.rs", "req.candidates .iter() .zip(final_scores) .enumerate() .map(|(i, (c, score))| "
        "RankedCandidate { tweet_id: c.tweet_id,")
    has(HM + "candidate_pipeline/phoenix_candidate_pipeline.rs",
        "let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![ Box::new(DropDuplicatesFilter),")
    drop = flat[HM + "filters/drop_duplicates_filter.rs"].split("#[cfg(test)]")[0]
    if "fn enable" in drop or "|candidate| candidate.tweet_id" not in drop:
        raise SystemExit("DropDuplicatesFilter changed")
    home = S.params(text[HM + "params/param.rs"])
    want = {"EnableRanking": "true", "EnableCachedPosts": "true", "RescoreCachedPostsAlways": "false",
            "EnableRankerVmRank": "false", "EnableCachedCritic": "false", "PageDecodeEta": "0.0",
            "MaxPostsToCache": "750"}
    for name, value in want.items():
        if home[name][2] != value:
            raise SystemExit(f"{name} defaults to {home[name][2]}")
    print(f"paths: {len(PATHS)} more digests, {len(want)} Home Mixer defaults, reachability text found")


# ---------------------------------------------------------------- pages

class Pages:
    def __init__(self, fields):
        self.fields = [n for n, _ in fields]

    def post(self, id, network=True, scores=None, reply=None, repost=None, mutual=None, cache=None, author=None):
        o = lambda x: ["-"] if x is None else ["+", str(int(x))]
        b = lambda x: ["-"] if x is None else ["+", S.bits(float(x))]
        out = [str(id), str(id if author is None else author), *o(network), *o(reply), *o(repost), *o(mutual),
               "-", "-", *b(cache)]
        if set(scores or {}) - set(self.fields):
            raise SystemExit("unknown prediction")
        for name in self.fields:
            out += b((scores or {}).get(name))
        return out


def page(posts):
    return ["page", str(len(posts)), *(t for p in posts for t in p)]


def shared(text, name):
    """The predictions of an example post, read from the Lean file."""
    block = text.split(f"def {name} ", 1)[1].split("\n\n", 1)[0].split("phoenix_scores := {", 1)[1]
    return {k: float(v) for k, v in re.findall(r"(\w+) := some ([\d.]+)", block)}


def example(P, text, n, secs, cache=(None, None, None)):
    own, found, weak = (shared(text, x) for x in ("ownPost", "foundPost", "weakPost"))
    at = lambda s: {**weak, "home_future_time_5m_secs": s}
    return page([P.post(1, True, own, cache=cache[0]), P.post(2, False, found, cache=cache[1]),
                 P.post(3, True, at(secs), cache=cache[2])] +
                [P.post(k + 4, True, at(0.0), cache=cache[2]) for k in range(n)])


def original(P, secs):
    s = "home_future_time_5m_secs"
    return page([P.post(1, True, {"retweet_score": 0.5, s: 0.0}), P.post(2, False, {"retweet_score": 0.66, s: 0.0}),
                 P.post(3, True, {s: secs})])


RATES = {"favorite_score": 0.05, "reply_score": 0.004, "retweet_score": 0.006, "share_score": 0.002, "click_score": 0.05,
         "quote_score": 0.0005, "photo_expand_score": 0.05, "follow_author_score": 0.001, "not_interested_score": 0.0005,
         "report_score": 0.00001}


def ordinary(r):
    s = {k: min(1.0, r.expovariate(1 / v)) for k, v in RATES.items() if r.random() < 0.95}
    s.update(dwell_score=r.random(), dwell_time=r.expovariate(0.1), not_dwelled_score=r.random())
    if r.random() < 0.9:
        s["home_future_time_5m_secs"] = r.uniform(-150, 150)
    return s


def random_page(r, P):
    cached = r.choice([0, 0, 0.3, 1])
    return page([P.post(i + 1, r.choice([True, False, None]) if not (m := r.random() < 0.15) else True, ordinary(r),
                        9 if r.random() < 0.2 else None, 900 + r.randrange(40) if r.random() < 0.15 else None, m or None,
                        r.uniform(0, 1) if r.random() < cached else None, r.randrange(1, 12))
                 for i in range(r.randrange(1, 25))])


def tuned(r, P):
    """A pool whose first two posts nearly tie, before and after a third changes."""
    s = "home_future_time_5m_secs"
    n = r.randrange(1, 40)
    base = lambda: {"favorite_score": r.uniform(0.2, 0.4), s: r.uniform(-100, 100)}
    a, b = base(), base()
    x, y = r.uniform(-150, 150), r.uniform(-150, 150)
    na, nb = r.choice([(True, False), (True, False), (False, True), (True, True)])
    others = [r.uniform(-100, 100) for _ in range(n - 1)]
    mean = (a[s] + b[s] + x + sum(others)) / (n + 2)
    fa, fb = (1 if na else 0.75), (1 if nb else 0.75)
    goal = r.uniform(-1.5, 1.5) * 0.00005625 * abs(y - x) / (n + 2)
    b["favorite_score"] = (((a["favorite_score"] * 0.708 + 0.000225 * (a[s] - mean) + 0.001) * fa - goal) / fb
                           - 0.001 - 0.000225 * (b[s] - mean)) / 0.708
    rest = [P.post(i + 4, True, {"favorite_score": 0.1, s: z}) for i, z in enumerate(others)]
    both = [page([P.post(1, na, a), P.post(2, nb, b), P.post(3, True, {s: z}), *rest]) for z in (x, y)]
    return both, 0.000225 * (fa - fb) * (y - x) / (n + 2)


def compare(tmp, env, P, text):
    r = random.Random(SEED)
    sizes = [0, 97, 597, 1497]
    cases, names = [], []

    def add(name, case):
        names.append(name)
        cases.append(case)
    for n in sizes:
        for secs in (-150.0, 150.0):
            add(("live", n, secs), example(P, text, n, secs))
    for secs in (0.0, 300.0):
        add(("original", 0, secs), original(P, secs))
    for secs in (-150.0, 150.0):
        add(("cached", 0, secs), example(P, text, 0, secs, (0.131, 0.17, 0.02)))
    randoms = [random_page(r, P) for _ in range(400)]
    for i, c in enumerate(randoms):
        add(("random", i, 0), c)
    pairs = [tuned(r, P) for _ in range(3000)]
    for i, (both, _) in enumerate(pairs):
        for j, c in enumerate(both):
            add(("pair", i, j), c)

    (tmp / "pages.txt").write_text("\n".join(map(" ".join, cases)) + "\n")
    rows = S.run(["./score", "pages.txt"], tmp).splitlines()
    assert len(rows) == len(cases)
    got = {k: [[S.flt(x) for x in part.split()] for part in row.split(" ; ")] for k, row in zip(names, rows)}

    # Exact Lean composition against Rust, on every page except the tuned pairs.
    keep = [i for i, k in enumerate(names) if k[0] != "pair"]
    (tmp / "exact.txt").write_text("\n".join(" ".join(cases[i]) for i in keep) + "\n")
    lean = S.run(["lean", "--run", "Drive.lean", "exact", "exact.txt"], tmp, env).splitlines()
    assert len(lean) == len(keep)
    worst = max(S.nearly(rows[i], row) for i, row in zip(keep, lean))
    if worst > 1e-12:
        raise SystemExit(f"composition: error {worst}")
    print(f"compare: {len(keep)} whole pages, homeScores against pinned Rust, max error {worst:.2g}")

    for n in sizes:
        (before, local0), (after, local1) = got["live", n, -150.0], got["live", n, 150.0]
        if not (before[0] > before[1] > max(before[2:]) and after[1] > after[0] > max(after[2:])):
            raise SystemExit(f"example with {n + 3} posts does not swap in Rust")
        if local0 != local1:
            raise SystemExit("the local scores read session time")
        print(f"example: {n + 3} posts, third at -150 s: {before[0]:.7f} > {before[1]:.7f}, "
              f"at 150 s: {after[0]:.7f} < {after[1]:.7f}, best other {max(before[2:] + after[2:]):.4f}")
    (x, _), (y, _) = got["original", 0, 0.0], got["original", 0, 300.0]
    if not (x[0] > x[1] > x[2] and y[1] > y[0] > y[2]):
        raise SystemExit("the original example does not swap in Rust")
    print("example: original three posts", " ".join(f"{v:.6f}" for v in x), "then", " ".join(f"{v:.6f}" for v in y))
    if got["cached", 0, -150.0] != got["cached", 0, 150.0]:
        raise SystemExit("a cached page read session time")
    print("example: no change on a cached page or in the local scores")

    swaps = same = 0
    for i, (_, bound) in enumerate(pairs):
        (x, _), (y, _) = got["pair", i, 0], got["pair", i, 1]
        gap = x[0] - x[1]
        if min(abs(gap), abs(gap - bound)) < 1e-12:
            continue
        # reversal_iff, applied to the lead of either post.
        predicted = 0 < gap < bound or bound < gap < 0
        if predicted != ((x[0] > x[1]) != (y[0] > y[1])):
            raise SystemExit(f"pair {i}: gap {gap}, bound {bound}")
        swaps, same = swaps + predicted, same + (not predicted)
    if min(swaps, same) < 500:
        raise SystemExit("the tuned pairs do not test both outcomes")
    print(f"condition: {swaps} swaps and {same} non-swaps in pinned Rust, all as reversal_iff says")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    upstream = Path(sys.argv[1]).resolve()
    files = S.load(upstream)
    with TemporaryDirectory(prefix="composition-check-") as directory:
        tmp = Path(directory)
        env = {**os.environ, "LEAN_PATH": str(tmp)}
        text = (ROOT / "ScoreComposition.lean").read_text()
        vm = S.params(files["vm-ranker/params.rs"])
        check_settings(text, vm)
        check_paths(upstream, files)
        mapping, keys = S.wire_params(files, vm)
        S.MAIN = S.MAIN.replace("fn main() {", RUST_PAGE).replace('"viewer" => viewer(&mut t)',
                                                                  '"page" => page(&mut t), "viewer" => viewer(&mut t)')
        # The proofs and the Rust build share no files.
        with ThreadPoolExecutor(1) as side:
            proofs = side.submit(check_proofs, tmp, env, text)
            ws, ps, cs = S.build_rust(tmp, files, keys)
            print(proofs.result())
        drive, _ = S.lean_driver(ws, ps, cs, mapping, vm, files)
        drive = drive.replace("import Scoring\n", "import ScoreComposition\n").replace("\ndef runLine", LEAN_PAGE)
        # Records must stay on one line, as in the shared driver.
        drive = re.sub(r",\n +", ", ", drive).replace("    | _ => runViewer", '    | "page" => runPage\n    | _ => runViewer')
        (tmp / "Drive.lean").write_text(drive)
        compare(tmp, env, Pages(ps), text)
    print("ok")


if __name__ == "__main__":
    main()
