"""Check SlotSpread.lean, then hold its results against the published ads blender in compiled Rust.

usage: python3 -B checks/SlotSpread.py UPSTREAM_ROOT [COMPILED]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. COMPILED is a folder with compiled modules of this repository. With it only
SlotSpread.lean and SlotProof/ are compiled again, which is quicker.

1. The texts in BlenderProof/Source*.lean are the published ones, byte for byte, and the changed texts in SlotProof/Changed.lean differ from them in the one
   place that this check also changes in Rust. The defaults that `UserAdLoad` reads are the published ones.
2. SlotSpread.lean and SlotProof/ compile without warnings, use only the standard axioms, and pass the kernel again in leanchecker.
3. The pages of the theorems run in Rust with no switch set, and give the feeds that the theorems state. So do the pages with changed texts, with the same change in Rust.
4. `BlenderSelector` in Rust answers random pages of 0 to 60 posts with 0 to 14 ads, and all pages of 5 and 6 posts with every mix of four verdicts. Each answer must
   have every property of `SlotSpread.Blended` and the counts that follow from it. Posts are compared with all fields that the program has. The rule on which posts
   an ad may stand next to is written a second time here (`allowed`), from the fields of the ad and the post. One thing cannot be seen from outside: `Blended.posts`
   counts exchanges in the order before the cut. The check sees the returned posts only and counts there, as in `SlotSpread.places_changed`.
5. The text in Lean and Rust give the same list for random pages, item by item.
6. X's rules are changed one at a time. Step 4 must notice each change. Two more changes give other lists and still have every property. They change which of the
   allowed posts an ad gets, which the theorems do not state.

Pages with `even_spread` or page tiers are outside of the theorems. Step 4 runs them too and says so. The Rust side is that of checks/BlenderPath.py and
checks/Delivery.py, which are not changed. Everything is built in a private temporary directory.
"""
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import random
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import BlenderPath as path  # noqa: E402  the sibling checks
import Delivery as base  # noqa: E402

ROOT, need, run = base.ROOT, base.need, base.run
SEED, PAGES, COMPARED, JOBS = 20261224, 6000, 240, 3
SLOT, NEAR, LOAD = path.SLOT, path.NEAR, path.LOAD
# The changed texts of SlotProof/Changed.lean: name, function, the published words and the changed ones.
TEXTS = [
    ("cutEarly", "blend", "assemble(scored_posts, ads, &organic, &ad_before, RESULT_SIZE, drops)", "assemble(scored_posts, ads, &organic, &ad_before, RESULT_SIZE - 1, drops)"),
    ("cutAlways", "blend", "placed.is_empty()", "placed.len() > RESULT_SIZE"),
    ("adFirst", "blend", "(slots[k] + 1, ad)", "(slots[k], ad)"),
    ("tight", "spread_slots", "spacing + per_gap + usize::from(k >= slots - remainder)", "2"),
    ("copied", "assign", "organic.swap(above, first)", "organic[above] = organic[first]"),
    ("twice", "pick", "!exclude.contains(&position)", "true"),
]
# More changes, made in Rust only.
CHANGES = [(SLOT, old, new) for _, _, old, new in TEXTS] + [
    (SLOT, "organic.swap(below, second)", "organic[below] = organic[second]"),
    (SLOT, "placed.push(j)", "placed.insert(0, j)"),
    (SLOT, "n.min(RESULT_SIZE - slot_count)", "n"),
    (SLOT, "slots.min(room / MIN_REQUESTED_GAP + 1)", "slots.min(room + 1)"),
    (NEAR, "posts[post].take()", "posts[order[0]].clone()"),
    (NEAR, "ad_at[index].and_then(|ad| ads[ad].take())", "ad_at[index].and_then(|_| ads[0].clone())"),
    (NEAR, "Some(ad)", "Some(0)"),
    (path.SELECTOR, "input_post_count.saturating_sub(output_post_count)", "0"),
]
# Changes that only the rule on neighbours notices: one for each reason that `fit` has, and one that hands out other posts than were checked.
RULES = [
    (NEAR, "posts[post].take()", "posts[index].take()"),
    (NEAR, "is_high_risk(candidate)", "false"),
    (NEAR, "(is_medium_risk(candidate) && !rules.bsr_high)", "false"),
    (NEAR, "low_risk_block(rules.ad, Some(candidate), None)", "None::<Block>"),
    (NEAR, "handle_block(rules.ad, Some(candidate), None)", "None::<Block>"),
    (NEAR, "keywords.first_match(tokens)", "keywords.first_match(tokens).filter(|_| false)"),
    (path.UTIL, "is_bsr_ias_ad(ad)", "false"),
]
CHANGES += RULES
# Changes that the results allow. They show where the results end: an ad may get other posts than the nearest, also if the posts at its slot are allowed ones, and
# low-risk posts need not be spent first.
SILENT = [(SLOT, "usable(index)", "index > len && usable(index)"), (SLOT, "if prefer_low { &[true, false] } else { &[false] }", "&[false]")]
# What Rust reports for `UserAdLoad::for_request` with no switch set. `SlotSpread.published_load` assumes this value.
DEFAULT = "UserAdLoad{keep_rate:1.0,spacing:None,even_spread:false,first_slot:0,protect_first:false,seed:0,state:None,page:None}"


# --- 1. The texts

def check_texts(up):
    read = lambda name: (up / name).read_text()
    need(not path.compare_texts(read), f"not the published text: {path.compare_texts(read)}")
    lean = (ROOT / "SlotProof/Changed.lean").read_text()
    changed = dict(re.findall(r'^blender_item (\w+) r##"(.*?)"##$', lean, re.M | re.S))
    need(set(changed) == {t[0] for t in TEXTS}, "SlotProof/Changed.lean has other texts than the check")
    for name, function, old, new in TEXTS:
        text = path.published(read(SLOT), function, 0)
        need(text.count(old) == 1 and changed[name] == text.replace(old, new), f"{name} is not {function} with one change")
    params = re.sub(r"\s+", "", read("home-mixer/params/param.rs"))
    for name, kind, value in (("AdsBlenderType", "String", '"slot_spread"'), ("AdsUserStateKeepPct", "Vec<u64>", "vec![]"), ("AdsUserStateSpacing", "Vec<u64>", "vec![]"),
                              ("AdsUserStateFirstAdAfterPosts", "Vec<u64>", "vec![]"), ("AdsPageScoreKeepPct", "Vec<u64>", "vec![]"), ("AdsPageScoreSpacing", "Vec<u64>", "vec![]"),
                              ("AdsUserLoadEvenSpread", "bool", "false"), ("AdsTopFirstAdAfterPosts", "u32", "0"), ("AdsLaterKeepPct", "u64", "100")):
        need(re.search(rf'param!\({name},{re.escape(kind)},"\w+",{re.escape(value)}\)', params), f"the default of {name} changed")
    default = re.sub(r"\s+", "", read(LOAD).split("impl Default for UserAdLoad")[1].split("#[derive")[0])
    need("keep_rate:1.0,spacing:None,even_spread:false,first_slot:0,protect_first:false,seed:0,state:None,page:None," in default, "UserAdLoad::default has changed")
    # Phoenix hands over at most 35 posts: `result_size` of the pipeline that ScoredPostsSource runs.
    need("fn result_size(&self) -> usize { params::RESULT_SIZE }" in re.sub(r"\s+", " ", read("home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs")), "another result size")
    # `Named`: the ID by which the selector finds an ad again is an integer.
    need("int64 impression_id" in read("phoenix/crates/serving/xai-recsys-proto/proto/recsys.proto"), "impression_id is no int64")


# --- 2. The Lean side

def build_lean(tmp, compiled):
    lib = compiled or tmp
    env = {**os.environ, "LEAN_PATH": f"{tmp}:{lib}", "LEAN_NUM_THREADS": "2"}
    deps = {}
    def visit(module):
        file = ROOT / (module.replace(".", "/") + ".lean")
        if module not in deps and file.exists():
            deps[module] = [d for d in re.findall(r"^(?:public |meta )*import (?:all )?(\S+)", file.read_text(), re.M) if (ROOT / (d.replace(".", "/") + ".lean")).exists()]
            for d in deps[module]:
                visit(d)
    visit("SlotSpread")
    own = [m for m in deps if m.split(".")[0] in ("SlotSpread", "SlotProof")]
    need({f"SlotProof.{p.stem}" for p in (ROOT / "SlotProof").glob("*.lean")} == set(own) - {"SlotSpread"}, "SlotSpread.lean does not import every module of SlotProof/")
    for module in own:
        text = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        plain = re.sub(r'r##".*?"##|/-.*?-/|--[^\n]*', " ", text, flags=re.S)
        need(not re.search(base.FORBIDDEN, plain), f"{module} uses a forbidden word")
    def compile_(module):
        out = tmp / (module.replace(".", "/") + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", out, ROOT / (module.replace(".", "/") + ".lean")], ROOT, 1200, env=env)
    left, running = {m: ds for m, ds in deps.items() if not compiled or m in own}, {}
    with ThreadPoolExecutor(JOBS) as pool:
        while left or running:
            for module in [m for m, ds in left.items() if not any(d in left or d in running.values() for d in ds)]:
                running[pool.submit(compile_, module)] = module
                del left[module]
            for job in wait(running, return_when=FIRST_COMPLETED).done:
                job.result()
                del running[job]
    local = [m for m in deps if m.split(".")[0] == "BlenderProof"]
    audit = json.loads(run(["lean", "--run", ROOT / "Inventory/Audit.lean", "SlotSpread", *own, *local], ROOT, 900, env=env))
    need(not audit["forbidden"] and not audit["swapped"] and set(audit["axioms"]) <= base.ALLOWED_AXIOMS,
         f"axioms {audit['axioms']}, forbidden {audit['forbidden']}, swapped {audit['swapped']}")
    claims = json.loads((ROOT / "Inventory/claims/SlotSpread.json").read_text())
    named = {t for c in claims for t in c["theorems"]}
    need(named and named <= set(audit["theorems"]), f"the audit does not list {sorted(named - set(audit['theorems']))}")
    with ThreadPoolExecutor(JOBS) as pool:
        list(pool.map(lambda m: run(["leanchecker", m], tmp, 900, env=env), own))
    need(path.DRIVER.startswith("import BlenderPath\n"), "checks/BlenderPath.py has another driver")
    (tmp / "Driver.lean").write_text(path.DRIVER.replace("import BlenderPath\n", "import SlotSpread\n", 1))
    return len(own), len(audit["theorems"]), env["LEAN_PATH"]


# --- 3. The pages of the theorems

page, wish, told = path.page, path.wish, path.told
TWELVE = [wish(100 + i, 1 + 3 * i) for i in range(12)]
FULL = told("1", *(x for i in range(8) for x in (f"ad{100 + i}", f"{3 * i + 2}-{3 * i + 4}")), "ad108", "26")
BY_SEVEN = [[*x[:4], 7, *x[5:]] for x in page(36)] + [[0, 1, 1, 100, 1, 3, 1, 7, 0]]
TWO_RISKY = page(6, lambda i: 4 if i <= 2 else 1) + [wish(100, 1)]
LAST_MEDIUM = page(5, lambda i: 3 if i == 5 else 1) + [wish(100, 1, 4), wish(101, 4)]
FAR = [wish(100, 0), wish(101, 5), wish(102, 10), wish(103, 15), wish(104, -2**31)]
WITNESSES = [
    (page(35) + TWELVE, (FULL, 12)), (page(26) + TWELVE, (FULL, 3)), (TWO_RISKY, (told("3", "ad100", "4", "1", "2", "5-6"), 0)),
    (page(36) + [wish(100, 1)], (told("1", "ad100", "2-34"), 2)), (BY_SEVEN, (told("1-36"), 1)), (page(35) + [wish(100, 1)], (told("1", "ad100", "2-34"), 1)),
    (LAST_MEDIUM, (told("1", "ad100", "2", "5", "4", "ad101", "3"), 0)),
    # Only the first four wishes are subtracted. A fifth may be anywhere.
    (page(9) + FAR, None),
    # The widest pair that `Request` admits.
    (page(9) + [wish(100, 0), wish(101, 2**31 - 1)], None),
]
# One more, and `compute_spacing` overflows an i32. The harness is built with overflow checks, and panics.
TOO_FAR = [page(9) + [wish(100, a), wish(101, b)] for a, b in ((-1, 2**31 - 1), (-2**31, 0), (-2**31, 2**31 - 1))]
# The page and the feed of each changed text, in the order of TEXTS. The last has only its posts in the theorem.
SPOILED = [(page(35) + [wish(100, 1)], lambda got: got[1] == 2), (BY_SEVEN, lambda got: got[0] == told("1-35")), (page(6) + [wish(100, 1)], lambda got: got[0] == told("ad100", "1-6")),
           (page(9) + [wish(100, 1), wish(101, 4)], lambda got: got[0] == told("1", "ad100", "2-3", "ad101", "4-9")), (TWO_RISKY, lambda got: [i for kind, i in got[0] if kind == "post"] == ["3", "4", "2", "5", "6"]),
           (LAST_MEDIUM, lambda got: got[0] == told("1", "ad100", "2-3", "5", "ad101", "4"))]


def check_witnesses(binary, changed):
    for program in (binary, changed):
        for (items, want), got in zip(WITNESSES, path.plain(program, [("-", x[0]) for x in WITNESSES]), strict=True):
            need(got is not None and (want is None or got == want), f"another feed for {items}\n  Rust {got}\n  Lean {want}")
        need(path.plain(program, [("-", x) for x in TOO_FAR]) == [None] * len(TOO_FAR), "wishes 2^31 apart or more no longer panic")
    for k, (items, shows) in enumerate(SPOILED):
        got = path.plain(changed, [("-", items)], k)[0]
        need(got and shows(got), f"{TEXTS[k][0]} gives another feed in Rust: {got}")


# --- 4. Pages in Rust

def pages(seed, count, outside=False):
    """Head, posts, ads and other items. Half of the pages have no switch set, except those outside of the theorems."""
    r = random.Random(seed)
    odds = lambda p: int(r.random() < p)
    for k in range(count):
        n = r.choice([0, 1, 4, 5, 6, 9, 14, 20, 26, 27, 30, 32, 33, 34, 35, 35, 35, 35, 36, 40, 60])
        mix = r.choice([[1], [1, 2, 3, 4], [1, 1, 1, 4], [3, 4, 4, 1], [4], [2], [0, 1, 2]])
        posts = [[r.randint(-3, 9), 1, 0, i, r.randint(1, 12), 0, 0, r.choice([0, 0, r.randint(1, 12)]), 0, r.choice(mix), path.f32(r.randint(-8, 40) / 4), r.choice([-1, path.f32(2), path.f32(.5)]), -1,
                  0, 0, *([1, r.randint(1, 9)] if odds(.4) else [0])] for i in range(1, n + 1)]
        if n > 5 and odds(.15):
            posts[r.randrange(n)] = list(posts[r.randrange(n)])
        step, ads = r.choice([0, 1, 3, 3, 4, 5, 9]), []
        for j in range(r.choice([0, 1, 1, 2, 3, 5, 9, 12, 14])):
            lst = lambda hi: (lambda xs: [len(xs), *xs])([r.randint(1, hi) for _ in range(r.choice([0, 0, 0, 1, 3]))])
            ads.append([0, 1, 1, 100 + (j if odds(.95) else 0), 1 + step * j if odds(.8) else r.randint(-5, 50), r.choice([3, 3, 3, 1, 2, 4, 0, -1]), *lst(12), *lst(9)])
        rest = [[0, 1, 2, 1]] * odds(.2) + [[0, 1, 3, 1], [0, 1, 3, 2]] * odds(.2) + [[0, 1, 4, 1]] * odds(.2) + [[0, 1, 6, 1]] * odds(.2) + [[0, 1, 7, 1]] * odds(.2)
        tuned, paged = [0, 0, 100, 0, 0, 0], [0, 0, 0, 0]
        if outside or k % 2:
            tuned = [r.choice([0, 0, 1, 4, 7, 40]), r.choice([0, 0, 1, 3, 9, 30, 50]), r.choice([100, 50, 73, 90]), 0, odds(.5), r.getrandbits(62)]
        if outside:
            tuned[3] = odds(.6)
            paged = [3, *(r.choice([40, 60, 85, 100]) for _ in range(3)), 3, *(r.choice([0, 1, 4, 6]) for _ in range(3)), 12, 20] if odds(.6) or not tuned[3] else paged
        yield ["slot_spread", 0, *tuned, *paged, 3, 6], posts, ads, rest


def small_pages():
    """Every page of 5 and 6 posts with any of four verdicts, and one or two ads."""
    head = ["slot_spread", 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 3, 6]
    for n in (5, 6):
        for verdicts in product((1, 2, 3, 4), repeat=n):
            for ads in ([wish(100, 1)], [wish(100, 1, 4), wish(101, 4)]):
                yield head, page(n, lambda i: verdicts[i - 1]), ads, []


def answers(binary, asked, change=None):
    batch = [(head, [y for x in posts + ads + rest for y in x], len(posts) + len(ads) + len(rest), None) for head, posts, ads, rest in asked]
    out = path.rust(binary, batch, change)
    need(len(out) == len(batch), "answers are missing")
    return out


def allowed(ad, post):
    """X's rule on neighbours, written from the fields: the verdict, the authors and the words of the post, and the risk level, handles and keywords of the ad."""
    _, _, author, _, reposted, quoted, _, verdict, _, sfa, _, _, ancestors, words = post.split(":")
    risk, handles, keywords = ad[5], ad[7:7 + ad[6]], ad[8 + ad[6]:]
    if risk < 0:  # no `ad_adjacency_control`
        handles = keywords = []
    if verdict == "4" or verdict == "3" and risk != 4 or verdict == "2" and risk in (1, 2):
        return False
    if risk == 2 and sfa != "-1" and not struct.unpack("<f", struct.pack("<I", int(sfa)))[0] >= 1:
        return False
    people = {int(x) for x in (author, reposted, quoted, *filter(None, ancestors.split(",")))} - {0}
    return not people & set(handles) and not {f"w{k}" for k in keywords} & set(words.split(","))


def broken(came, wanted, answer):
    """The first property of `SlotSpread.Blended` that the answer lacks. `came` has the posts of the same page without ads, `wanted` its ads."""
    if answer == "PANIC":
        return "comes_back"
    feed, left, _ = answer.split(" | ")
    feed, left = ([x.partition("=")[2] for x in part.split()] for part in (feed, left))
    line = [x for x in feed if x.startswith(("post:", "Ad:"))]
    posts, ads = [x for x in line if x[0] == "p"], [x for x in line if x[0] == "A"]
    n, k, asked = len(came), len(ads), [f"Ad:{x[3]}" for x in wanted]
    if posts != came if not k else len(posts) != min(n, 35 - k):
        return "posts_shown"
    if n <= 35 and n - len(posts) != max(n + k - 35, 0) or n > 35 and k and n - len(posts) != n - 35 + k:
        return "lost_exactly"
    if Counter(posts) - Counter(came) or sum(a != b for a, b in zip(posts, came)) > 4 * k:
        return "posts"
    rest = iter(asked)
    if not all(x in rest for x in ads):
        return "ads"
    if k > 9:
        return "nine"
    at = [i for i, x in enumerate(line) if x[0] == "A"]
    if any(i == 0 or i + 1 == len(line) for i in at) or any(b - a < 4 for a, b in zip(at, at[1:])):
        return "spaced"
    blank = [x for x in left if x.startswith("post:0:")]
    if len(blank) != n - len(posts) or Counter(left) - Counter(blank) != Counter(asked) - Counter(ads):
        return "left"
    # Two ads can have the same ID. Then one of them must be allowed.
    if not all(any(f"Ad:{x[3]}" == line[i] and allowed(x, line[i - 1]) and allowed(x, line[i + 1]) for x in wanted) for i in at):
        return "allowed"
    return None


def check_laws(binary, changed, asked):
    alone = [a.split(" | ")[0].split() for a in answers(binary, [(head, posts, [], []) for head, posts, _, _ in asked])]
    came = [[x.partition("=")[2] for x in a] for a in alone]
    need(all(len(a) == len(q[1]) for a, q in zip(came, asked)), "a page without ads loses a post")
    wanted = [q[2] for q in asked]
    got = answers(binary, asked)
    for q, c, w, a in zip(asked, came, wanted, got):
        need(not broken(c, w, a), f"{broken(c, w, a)} fails\n  page {q}\n  Rust {a[:3000]}")
    if not changed:
        return came, got, []
    need(answers(changed, asked) == got, "the changeable program differs with nothing changed")
    with ThreadPoolExecutor(3) as pool:
        noticed = list(pool.map(lambda i: Counter(filter(None, (broken(c, w, a) for c, w, a in zip(came, wanted, answers(changed, asked, i))))), range(len(CHANGES))))
    missed = [CHANGES[i][1:] for i, x in enumerate(noticed) if not x]
    need(not missed, f"no property notices these changes: {missed}")
    need(all(set(noticed[i]) == {"allowed"} for i in range(len(CHANGES)) if CHANGES[i] in RULES or CHANGES[i][1].startswith("!exclude")), "another property notices a change to the rule on neighbours")
    silent = []
    for i in range(len(CHANGES), len(CHANGES) + len(SILENT)):
        now = answers(changed, asked, i)
        need(not any(broken(c, w, a) for c, w, a in zip(came, wanted, now)), f"a property does notice {SILENT[i - len(CHANGES)][1:]}")
        silent.append(sum(a != b for a, b in zip(now, got)))
    need(all(silent), "a silent change changes no list")
    return came, got, (noticed, silent)


def variety(came, got):
    """The pages must reach the bounds and every branch of the results."""
    seen = Counter()
    for c, a in zip(came, got):
        feed = [x.partition("=")[2] for x in a.split(" | ")[0].split()]
        posts, k = [x for x in feed if x.startswith("post:")], sum(x.startswith("Ad:") for x in feed)
        moved = sum(a != b for a, b in zip(posts, c))
        seen.update({"pages with ads in the feed": k > 0, "that lose posts": len(posts) < len(c), "with nine ads": k == 9, "with nine posts lost of 35": k == 9 and len(c) - len(posts) == 9 and len(c) == 35,
                     "that move four posts for one ad": k == 1 and moved == 4, "over 35 posts with ads": k > 0 and len(c) > 35, "over 35 posts without": k == 0 and len(c) > 35 and "Ad:" in a})
    need(all(n >= 5 for n in seen.values()), f"too few pages of a kind: {dict(seen)}")
    return seen


def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    up, compiled = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None
    base.check_source(up)
    check_texts(up)
    print(f"source: the published texts and defaults, and {len(TEXTS)} texts with one change each")
    need('"T" => toy::run(r),' in base.MAIN, "checks/Delivery.py has changed its command table")
    base.MAIN = base.MAIN.replace('"T" => toy::run(r),', '"B" => blend_run(r), "D" => plain_run(r), "T" => toy::run(r),') + path.RUST
    base.CHANGES = CHANGES + SILENT
    with TemporaryDirectory(prefix="slot-spread-") as name, ThreadPoolExecutor(3) as pool:
        tmp = Path(name).resolve()
        (tmp / "lean").mkdir()
        proofs = pool.submit(build_lean, tmp / "lean", compiled)
        crates = base.build_base(up, tmp)
        changed, binary = base.build_changed(up, crates, tmp), crates / "harness"
        check_witnesses(binary, changed)
        print(f"rust: {len(WITNESSES)} pages with no switch set and {len(SPOILED)} with a changed text come out as in the theorems, and {len(TOO_FAR)} with wishes too far apart panic")
        asked, small, outside = list(pages(SEED, PAGES)), list(small_pages()), list(pages(SEED + 1, PAGES // 3, True))
        rest = pool.submit(lambda: (check_laws(binary, None, small), check_laws(binary, None, outside)))
        came, got, (noticed, silent) = check_laws(binary, changed, asked)
        loads = {a.rpartition(" | ")[2].split(" ")[0] for a in got[::2]}
        need(loads == {DEFAULT}, f"another load with no switch set: {loads}")
        rest.result()
        print(f"rust: {len(asked)} random pages and all {len(small)} small ones have every property of Blended")
        print("variety: " + ", ".join(f"{n} {k}" for k, n in variety(came, got).items()))
        print(f"sensitivity: all {len(CHANGES)} changed rules break a property, the rarest on {min(sum(x.values()) for x in noticed)} pages")
        for (_, old, _), x in zip(CHANGES, noticed):
            print(f"  {old[:60]}: " + ", ".join(f"{k} {n}" for k, n in x.most_common()))
        print(f"load: all {len(got[::2])} random pages with no switch set report UserAdLoad::default()")
        print(f"not stated: {len(SILENT)} changes to which of the allowed posts an ad gets change {' and '.join(map(str, silent))} lists and break no property")
        print(f"not proved, only seen: {len(outside)} pages with even_spread or page tiers have these properties too")
        modules, theorems, lean_path = proofs.result()
        print(f"lean: {modules} modules, {theorems} theorems in SlotSpread, standard axioms only, checked again by leanchecker")
        some = asked[:COMPARED]
        rows = [(head, [y for x in posts + ads + rest for y in x], len(posts) + len(ads) + len(rest), None) for head, posts, ads, rest in some]
        lines = [path.lean_line(q, a.rpartition(" | ")[2]) for q, a in zip(rows, got)]
        part = lambda some: run(["lean", "--run", "Driver.lean"], tmp / "lean", 900, input="\n".join(some) + "\n", env={**os.environ, "LEAN_PATH": lean_path, "LEAN_NUM_THREADS": "1"}).splitlines()
        theirs = [x for xs in pool.map(part, (lines[i:i + 80] for i in range(0, len(lines), 80))) for x in xs]
        need(len(theirs) == len(some), "Lean answers are missing")
        for q, a, b in zip(some, got, theirs):
            need(a.rpartition(" | ")[0] == b, f"Rust and Lean differ\n  page {q}\n  rust {a[:2500]}\n  lean {b[:2500]}")
        print(f"lean: the text gives the feed of Rust for {len(some)} pages, item by item, and the same report of what is left out")


if __name__ == "__main__":
    main()
