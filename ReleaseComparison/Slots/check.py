#!/usr/bin/env python3
"""Run BlenderSelector of two releases of xai-org/x-algorithm on the same posts, ads and requests, at the declared defaults of each.

    python3 -B ReleaseComparison/Slots/check.py OLD_ROOT NEW_ROOT [--compiled DIR]

OLD_ROOT is a copy of 706805eb64838b32149655d53aad106794f71122 and NEW_ROOT one of 7e15606a396122627075f34345461fa9090c8ac2. Needs rustc on PATH and the Python standard library.
With --compiled it also needs lean, and DIR has to hold the compiled modules that ReleaseComparison.Slots.Example imports, and that module. Without it the last part is left out, and the output says so.

files     Each upstream file that is compiled has its known digest in both releases. All are the same in both but for five, and the newer release has one more.
text      The functions of the selector and its blenders in Lean are the published ones in both releases. Only user_load.rs and param.rs name the three changed switches.
pages     The selector of each release, compiled with its own params/ and with no switch set, gives the lists that the theorems of Example.lean state.
random    Made-up requests, each with the same posts and ads in both releases. Where the settings did not change the lists must be equal. Where they did, the lists must be as Early.lean and SlotSpread say.
controls  The three defaults are swapped between the releases, together and one at a time. Then single lines are edited. The lists may change only for the predicted requests, and for some they must.
lean      The pages and some of the random requests in Lean, from the text of the selector and of for_request, against the compiled Rust: each position, kind and ID, and how much is left out.

What it does not show: which values X has set, which state a viewer has, which ads are offered, or what a screen shows. The posts and ads are made up, and so are the shares of each kind of request, so the counts say nothing of
real feeds. The program is built with the stand-ins of checks/Delivery.py for X's private crates and for the query. The random requests are a sample and not a proof.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import importlib.util
import os
import random
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "checks"))
import BlenderPath as path  # noqa: E402
import Delivery as base  # noqa: E402

spec = importlib.util.spec_from_file_location("ads_check", ROOT / "ReleaseComparison/Ads/check.py")
ads = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ads)  # The settings that the theorems of ReleaseComparison/Ads give for a request.

need, once, told = ads.need, ads.once, path.told
SEED, RANDOM, IN_LEAN = 20261224, 6000, 120
NO_SUBSCRIPTION, BASIC, PREMIUM, PLUS = range(4)
# Compiled files that are not the same in both releases: the digest in the newer one.
CHANGED = {
    "candidate-pipeline/lib.rs": "645e31af906dedaf84262167bb49e5acec7af7af1462edec5f213f8c490a46ce",
    "candidate-pipeline/selector.rs": "5b08a92ffd8f35c85ba0d49ba7cd0f12a1cc6f6c7703ad593903502fd8370bd5",
    "home-mixer/models/candidate.rs": "a654fe591042ae597569cdc9aa801a2e350ecca440b868a4899e78ce8d2ef18d",
    "home-mixer/params/config.rs": "8689e9f9e06d1ac56fe7a668d55ecac00cd750c46524a95bb286426f3a553e94",
    "home-mixer/params/param.rs": "8582d39d2ef3bef434fd95766fc5f4b81af92f6a7f55b037334374abf37faffb",
}
ADDED = {"candidate-pipeline/module_pipeline.rs": "2de0ce346103a1de597c0defec057a0e9369516761ccbb07968f2df25a526031"}


# --- files and text -----------------------------------------------------------------

def check_files(old, new):
    digest = lambda root, file: sha256((root / file).read_bytes()).hexdigest()
    need(set(CHANGED) <= set(base.COMPILED), "checks/Delivery.py compiles other files")
    for file, want in base.COMPILED.items():
        need(digest(old, file) == want, f"{file} is not the file of the older release")
        need(digest(new, file) == CHANGED.get(file, want), f"{file} is not the file of the newer release")
    for file, want in ADDED.items():
        need(not (old / file).exists() and digest(new, file) == want, f"{file} is not a new file of the newer release")
    print(f"ok    files: {len(base.COMPILED) - len(CHANGED)} of the {len(base.COMPILED)} compiled files are the same in both releases. The other {len(CHANGED)} and {len(ADDED)} new one are those of their release", flush=True)


def check_text(old, new):
    count = 0
    for root in (old, new):
        read = lambda file: (root / file).read_text()
        need(not path.compare_texts(read), f"not the published text: {path.compare_texts(read)}")
        count = len(list(path.sources(read)))
        named = {p.relative_to(root).as_posix() for p in root.rglob("*.rs") if any(s in p.read_text(errors="replace") for s in ads.STATES)}
        need(named == {ads.LOAD, ads.PARAM}, f"the three switches are named in {sorted(named)}")
    print(f"ok    text: {count} functions and constants in Lean are the published ones in both releases, and only user_load.rs and param.rs name the three switches", flush=True)


# --- rust ---------------------------------------------------------------------------

# A request with no switch set, so that each answers the default declared by its release.
RUST = r'''
fn slots_run(r: &mut In) -> String {
    use xai_core_entities::entities::SubscriptionLevel as Level; let mut q = ScoredPostsQuery::default();
    q.request_type = [RequestType::ForYou, RequestType::RankedFollowing, RequestType::Following, RequestType::ScoredPosts, RequestType::PhoenixScores][r.u() as usize]; q.is_bottom_request = r.b();
    q.subscription_level = [None, Some(Level::Basic), Some(Level::Premium), Some(Level::PremiumPlus)][r.u() as usize];
    q.user_demographics = match r.0.next().unwrap() { "-" => None, s => Some(Demographics { user_state: s.parse().unwrap() }) }; q.request_id = r.0.next().unwrap().parse().unwrap();
    let n = r.i(); let xs: Vec<_> = (0..n).map(|_| FeedItem { position: r.i() as i32, item: (r.i() != 0).then(|| blend_item(r)) }).collect();
    let load = format!("{:?}", ads::user_load::UserAdLoad::for_request(&q)); let setting = q.params.get(AdsBlenderType);
    let out = selectors::BlenderSelector::new().run(&q, xs, PipelineStage::Selector); let list = |xs: &[FeedItem]| xs.iter().map(blend_show).collect::<Vec<_>>().join(" ");
    format!("{} | {} | {load} | {setting}", list(&out.selected), list(&out.non_selected)) }
'''


class Request:
    """`case` is (kind, bottom, level, state, request ID), as in ReleaseComparison/Ads/check.py. `verdicts` has one number for each post, and `offers` a place and a risk for each ad. Post 1 is the first post, and ad 100 the first ad."""

    def __init__(self, case, verdicts, offers):
        self.case, self.verdicts, self.offers = case, list(verdicts), list(offers)

    def rust(self):
        items = [[0, 1, 0, i, 0, 0, 0, 0, 0, v, 0, -1, -1, 0, 0, 0] for i, v in enumerate(self.verdicts, 1)] + [path.wish(100 + i, *offer) for i, offer in enumerate(self.offers)]
        return f"Z {ads.line(self.case)} {len(items)} {' '.join(str(x) for item in items for x in item)}"

    def lean(self):
        return f"{ads.line(self.case)}|{' '.join(map(str, self.verdicts))}|{' '.join(f'{place} {risk}' for place, risk in self.offers)}"

    def moved(self):
        """Whether the settings for places differ between the releases."""
        return ads.expected(self.case, True)[:3] != ads.expected(self.case, False)[:3]


class Answer:
    def __init__(self, text):
        need(text != "PANIC", "a request panics")
        chosen, left, self.load, self.setting = text.split(" | ")
        self.lines = [(int(at), *item.split(":")[:2]) for at, item in (x.split("=", 1) for x in chosen.split())]
        self.items, self.left = [x[1:] for x in self.lines], len(left.split())
        self.posts, self.ads = [int(i) for kind, i in self.items if kind == "post"], [int(i) for kind, i in self.items if kind == "Ad"]
        need(len(self.posts) + len(self.ads) == len(self.items), "the list has items that did not come")

    def same_as(self, other):
        return (self.lines, self.left) == (other.lines, other.left)

    def tally(self):
        return len(self.posts), len(self.ads)

    def before_first_ad(self):
        kinds = [kind for kind, _ in self.items]
        return kinds.index("Ad") if "Ad" in kinds else None


def ask(program, requests):
    rows = [Answer(x) for x in base.rust(program, "".join(q.rust() + "\n" for q in requests))]
    need(len(rows) == len(requests), "a request has no answer")
    return rows


def edited(root, tree, crates, edits):
    """The program of a release with edited files. The engine is that of `crates`."""
    files = {file: (root / file).read_text() for file in base.COMPILED if (root / file).exists()}
    for file, old, new in edits:
        files[file] = once(files[file], old, new)
    for file, text in files.items():
        (tree / "x" / file).parent.mkdir(parents=True, exist_ok=True)
        (tree / "x" / file).write_text(text)
    base.build_main(tree / "x", crates, crates, tree)
    return tree / "harness"


# --- pages --------------------------------------------------------------------------

def viewer(state, number, level=NO_SUBSCRIPTION, bottom=False):
    return 0, bottom, level, state, number


def offered(count, step):
    """Ads that wish for the places 1, 1 + step and so on."""
    return [(1 + step * i, 3) for i in range(count)]


def list_of(*ads_after, last):
    """The posts 1 to `last` in order, with an ad after each of the posts named."""
    out, post = [], 1
    for i, at in enumerate(ads_after):
        out += told(f"{post}-{at}", f"ad{100 + i}")
        post = at + 1
    return out + told(f"{post}-{last}")


FULL = list_of(1, 4, 7, 10, 13, 16, 19, 22, 25, last=26)
LIGHT = list_of(5, 8, 11, 14, 17, 20, 24, last=28)
THINNED = list_of(1, 7, 10, 13, 16, 22, 25, last=28)
SPREAD = list_of(1, 6, 11, 16, 21, 27, last=29)
# The theorem, the request, the number of posts, the ads, and what the older and the newer release give: a list, or how many posts and ads.
PAGES = [
    ("light_page", viewer(1, 4), 35, offered(12, 3), FULL, LIGHT),
    ("light_counts", viewer(1, 4), 35, offered(12, 3), (26, 9), (28, 7)),
    ("premium_page", viewer(1, 4, PREMIUM), 35, offered(12, 3), FULL, FULL),
    ("premium_page with Premium+", viewer(1, 4, PLUS), 35, offered(12, 3), FULL, FULL),
    ("light_page with Basic", viewer(1, 4, BASIC), 35, offered(12, 3), FULL, LIGHT),
    ("later_page", viewer(1, 4, bottom=True), 35, offered(12, 3), FULL, FULL),
    ("new_viewer, state 0", viewer(0, 4), 35, offered(12, 3), FULL, FULL),
    ("new_viewer, no state", viewer(None, 4), 35, offered(12, 3), FULL, FULL),
    ("one_ad", viewer(1, 4), 35, offered(1, 3), list_of(1, last=34), list_of(5, last=34)),
    ("eight_ads", viewer(1, 4), 35, offered(8, 3), (27, 8), list_of(5, 8, 11, 14, 17, 20, 23, 26, last=27)),
    ("short_page", viewer(1, 4), 26, offered(12, 3), (26, 9), (26, 7)),
    ("heavy_fewer", viewer(6, 4), 35, offered(12, 3), FULL, THINNED),
    ("heavy_more", viewer(6, 4), 35, offered(12, 5), SPREAD, THINNED),
    ("heavy_same", viewer(6, 15), 35, offered(12, 3), FULL, FULL),
    ("heavy_most", viewer(6, 15), 35, offered(12, 5), SPREAD, FULL),
    ("heavy_premium", viewer(6, 4, PREMIUM), 35, offered(12, 3), FULL, FULL),
    ("heavy_premium with wide", viewer(6, 4, PREMIUM), 35, offered(12, 5), SPREAD, SPREAD),
] + [(f"light_page with state {state}", viewer(state, 4), 35, offered(12, 3), FULL, LIGHT) for state in (2, 3, 4, 5)] + [
    ("heavy_fewer with state 7", viewer(7, 4), 35, offered(12, 3), FULL, THINNED),
]


def page_requests():
    return [Request(case, [1] * posts, offers) for _, case, posts, offers, _, _ in PAGES]


def check_pages(before, after):
    for (name, _, _, _, *wants), *answers in zip(PAGES, before, after, strict=True):
        for release, want, got in zip(("older", "newer"), wants, answers, strict=True):
            have = got.items if isinstance(want, list) else got.tally()
            need(have == want, f"{name}, {release} release\n  Rust  {have}\n  Lean  {want}")
    gained = sorted(set(after[0].posts) - set(before[0].posts))
    need(gained == [27, 28] and set(before[0].posts) <= set(after[0].posts), f"light_difference: the added posts are {gained}")
    print(f"ok    pages: {len(PAGES)} pages give the lists or counts of the theorems in both releases. On the first the newer one has the posts 27 and 28 as well, and two ads fewer", flush=True)


# --- random requests ----------------------------------------------------------------

def random_requests():
    r = random.Random(SEED)
    for _ in range(RANDOM):
        kind = r.choice([0] * 9 + [1, 2, 3, 4])
        case = kind, r.random() < .2, r.choice([NO_SUBSCRIPTION] * 4 + [BASIC, PREMIUM, PLUS]), r.choice([None, *range(8), 1, 3, 5, 6, 6, 7, 7, -1, 8, -2**31]), r.choice([r.randrange(2**64), r.randrange(100)])
        mix = r.choice([[1], [1], [1, 2, 3, 4], [1, 1, 1, 4], [3, 4], [4]])
        verdicts = [r.choice(mix) for _ in range(r.choice([0, 3, 5, 6, 12, 20, 26, 27, 30, 33, 34, 35, 35, 35, 35]))]
        step = r.choice([3, 3, 4, 5, 8])
        yield Request(case, verdicts, [(r.choice([1 + step * i, 1 + step * i, r.randint(0, 40)]), r.choice([3, 3, 1, 2, 4])) for i in range(r.randint(0, 14))])


def check_random(requests, before, after):
    seen = dict.fromkeys(("equal settings", "states 1 to 5", "states 6 and 7", "more posts, 1 to 5", "fewer posts, 1 to 5", "more posts, 6 and 7", "fewer posts, 6 and 7", "other list, 1 to 5", "other list, 6 and 7"), 0)
    for q, a, b in zip(requests, before, after, strict=True):
        n, where = len(q.verdicts), f"request {q.lean()}"
        for newer, x in ((False, a), (True, b)):
            need(x.load == ads.shown(ads.expected(q.case, newer)) and x.setting == "slot_spread", f"{where}: another load or blender: {x.load} {x.setting}")
            posts, placed = x.tally()
            need(n - posts == max(0, n + placed - 35), f"{where}: {n - posts} posts are lost with {placed} ads (lost_exactly)")
            need(len(set(x.posts)) == posts and set(x.posts) <= set(range(1, n + 1)) and x.ads == sorted(set(x.ads)) and placed <= 9, f"{where}: not a list that SlotSpread describes: {x.items}")
            need(x.left == n - posts + len(q.offers) - placed, f"{where}: {x.left} items are reported as left out")
        if not q.moved():
            need(a.same_as(b), f"{where}: the settings did not change, but the list did")
            seen["equal settings"] += 1
            continue
        group = "6 and 7" if q.case[3] in (6, 7) else "1 to 5"
        seen["states " + group] += 1
        seen["other list, " + group] += not a.same_as(b)
        seen["more posts, " + group] += len(b.posts) > len(a.posts)
        seen["fewer posts, " + group] += len(b.posts) < len(a.posts)
        if group == "1 to 5":
            need(b.before_first_ad() is None or b.before_first_ad() >= 5, f"{where}: an ad before post 5 (five_before)")
            need(len(b.ads) <= 8 and len(b.posts) >= min(n, 27), f"{where}: {b.tally()} posts and ads (at_most_eight, most_stay)")
    for name in ("equal settings", "more posts, 1 to 5", "more posts, 6 and 7", "fewer posts, 6 and 7"):
        need(seen[name] >= 20, f"too few random requests with {name}: {seen[name]}")
    print(f"ok    random: {len(requests)} made-up requests are as the theorems for every page say. Counts of test cases: {', '.join(f'{name} {n}' for name, n in seen.items())}", flush=True)


# --- controls -----------------------------------------------------------------------

def check_controls(old, new, tmp, crates, pool, requests, before, after):
    swap = lambda source, target, names: [(ads.PARAM, ads.default_of(source, n), ads.default_of(target, n)) for n in names]
    heavy, light = ads.state_is(6, 7), ads.on_page(False, 1, 2, 3, 4, 5)
    edits = {
        "the keep rates are empty again": (swap(new, old, [ads.KEEP]), heavy),
        "the spacings are empty again": (swap(new, old, [ads.SPACING]), heavy),
        "the first ads are empty again": (swap(new, old, [ads.FIRST]), light),
        "the first slot is not one less than the posts": ([(ads.LOAD, "(posts_before_first_ad as usize).saturating_sub(1)", "posts_before_first_ad as usize")], light),
        "a larger smallest keep rate": ([(ads.LOAD, "const MIN_KEEP_PCT: u64 = 50;", "const MIN_KEEP_PCT: u64 = 90;")], heavy),
        "Premium+ does not return early": ([(ads.LOAD, ads.LEVELS, "Some(SubscriptionLevel::Premium)")], lambda c: c[0] == 0 and c[2] == PLUS),
    }
    build = lambda number, root, release, edit: pool.submit(edited, root, tmp / f"edit{number}", crates[release], edit)
    jobs = [build(k, new, "new", edit) for k, (edit, _) in enumerate(edits.values())]
    new_with_old, old_with_new = build("a", new, "new", swap(new, old, ads.STATES)), build("b", old, "old", swap(old, new, ads.STATES))
    for program, want, text in ((new_with_old, before, "the newer release with the three older defaults"), (old_with_new, after, "the older release with the three newer defaults")):
        rows = ask(program.result(), requests)
        wrong = [q.lean() for q, x, y in zip(requests, rows, want, strict=True) if not x.same_as(y) or x.load != y.load]
        need(not wrong, f"{text} gives other lists than the other release, on {len(wrong)} requests: {wrong[:1]}")
    print("ok    controls: the three defaults, put into the other release, give every list of the release that they come from", flush=True)
    seen = []
    for (what, (_, may)), job in zip(edits.items(), jobs, strict=True):
        changed = [q for q, x, y in zip(requests, ask(job.result(), requests), after, strict=True) if not x.same_as(y)]
        need(changed, f"no list changes with the edit {what!r}")
        wrong = [q.lean() for q in changed if not may(q.case)]
        need(not wrong, f"the edit {what!r} changes a list that it should not: {wrong[:1]}")
        seen.append(f"{what} {len(changed)}")
    print(f"ok    controls: {len(seen)} edits change lists, and only for the predicted requests: {', '.join(seen)}", flush=True)


# --- lean ---------------------------------------------------------------------------

DRIVER = r'''import ReleaseComparison.Slots.Example
open ReleaseComparison.Ads (dec18 dec23 Case)
def kinds : List ForYou.Entry.RequestType := [.forYou, .rankedFollowing, .following, .scoredPosts, .phoenixScores]
def levels : List (Option String) := [none, some "SubscriptionLevel::Basic", some "SubscriptionLevel::Premium", some "SubscriptionLevel::PremiumPlus"]
def risks : List String := ["BsrUnknown", "BsrLow", "BsrIas", "BsrNormal", "BsrHigh"]
def numbers (s : String) : List Int := ((s.splitOn " ").filter (· ≠ "")).map String.toInt!
def offers : Nat → List Int → List BlenderProof.Small.I
  | k, place :: risk :: rest => BlenderProof.Small.ad (100+k) place (risks.getD risk.toNat "BsrUnknown") :: offers (k+1) rest
  | _, _ => []
def answer (ds : Bridge.Rs) (c : Case) (cs : List BlenderProof.Small.I) : String := match ReleaseComparison.Slots.run ds c cs with
  | .ok r => " ".intercalate (r.1.map fun x => s!"{x.1}={x.2.1}:{x.2.2}") ++ s!" | {r.2}"
  | .error e => s!"no answer: {repr e}"
def row (line : String) : String := match line.splitOn "|" with
  | [request, verdicts, ads] => match request.splitOn " " with
    | [kind, bottom, level, state, id] =>
      let c : Case := ⟨kinds.getD kind.toNat! .forYou, bottom == "1", id.toNat!, levels.getD level.toNat! none, if state == "-" then none else some state.toInt!⟩
      let cs := ((numbers verdicts).zipIdx.map fun p => BlenderProof.Small.post (p.2+1) p.1) ++ offers 0 (numbers ads)
      s!"{answer dec18 c cs}#{answer dec23 c cs}"
    | _ => "a line that is not a request"
  | _ => "a line that is not a request"
def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  for l in ← IO.FS.lines args[0]! do out.putStrLn (row l)
'''


def as_lean(x):
    return " ".join(f"{at}={'Post' if kind == 'post' else kind}:{i}" for at, kind, i in x.lines) + f" | {x.left}"


def check_lean(tmp, compiled, pool, requests, before, after):
    need((compiled / "ReleaseComparison/Slots/Example.olean").exists(), "the folder of --compiled has no ReleaseComparison/Slots/Example.olean")
    (tmp / "Driver.lean").write_text(DRIVER)
    rows = list(zip(requests, before, after, strict=True))
    # The pages, and then random requests, those with changed settings first.
    chosen = rows[:len(PAGES)] + sorted(rows[len(PAGES):], key=lambda x: not x[0].moved())[:IN_LEAN // 2] + [x for x in rows[len(PAGES):] if not x[0].moved()][:IN_LEAN // 2]
    parts = [chosen[k::3] for k in range(3)]

    def run(k):
        (tmp / f"cases{k}").write_text("".join(q.lean() + "\n" for q, _, _ in parts[k]))
        return ads.run(["lean", "--run", "Driver.lean", f"cases{k}"], tmp, 1800, env={**os.environ, "LEAN_PATH": str(compiled)}).splitlines()
    for part, answers in zip(parts, pool.map(run, range(3)), strict=True):
        for (q, a, b), got in zip(part, answers, strict=True):
            want = f"{as_lean(a)}#{as_lean(b)}"
            need(got == want, f"request {q.lean()}\n  Lean  {got}\n  Rust  {want}")
    print(f"ok    lean: {len(chosen)} requests, {len(PAGES)} of them the pages, get the same lists from the text in Lean as from the compiled Rust, in both releases", flush=True)


def main():
    args, compiled = sys.argv[1:], None
    if "--compiled" in args:
        at = args.index("--compiled")
        need(at + 1 < len(args), "--compiled needs a folder")
        compiled = Path(args[at + 1]).resolve()
        del args[at:at + 2]
    if len(args) != 2 or any(a.startswith("-") for a in args):
        raise SystemExit(__doc__)
    old, new = (Path(a).resolve() for a in args)
    check_files(old, new)
    check_text(old, new)
    base.MAIN = once(base.MAIN, '"T" => toy::run(r),', '"Z" => slots_run(r), "T" => toy::run(r),') + path.RUST + RUST
    base.COMPILED = base.COMPILED | ADDED  # `build_base` allows no other file.
    with TemporaryDirectory(prefix="release-slots-") as folder, ThreadPoolExecutor(3) as pool:
        tmp = Path(folder).resolve()
        for release in ("old", "new"):
            (tmp / release).mkdir()
        jobs = {release: pool.submit(base.build_base, root, tmp / release) for release, root in (("old", old), ("new", new))}
        crates = {release: job.result() for release, job in jobs.items()}
        pages, others = page_requests(), list(random_requests())
        requests = pages + others
        before, after = (ask(crates[release] / "harness", requests) for release in ("old", "new"))
        check_pages(before[:len(pages)], after[:len(pages)])
        check_random(requests, before, after)
        check_controls(old, new, tmp, crates, pool, requests, before, after)
        if compiled:
            check_lean(tmp, compiled, pool, requests, before, after)
        else:
            print("left out  lean: no --compiled folder was given", flush=True)


if __name__ == "__main__":
    main()
