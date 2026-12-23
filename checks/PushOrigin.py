"""Follow the push items of For You through X's compiled code and through its texts in Lean.

usage: python3 -B checks/PushOrigin.py UPSTREAM_ROOT [OLEANS]

Needs lean and rustc on PATH, plus the Python standard library. Without OLEANS the proofs are left out: Lean only compiles the definitions that the comparison runs. VerifyAll.py compiles every proof, audits
its axioms and replays it. With OLEANS, a directory with a build of this repository or an empty one, this check does so for PushOrigin.lean and PushProof/ too. That also needs leanchecker, and more than
VerifyAll.py's 900 s if the directory is empty.

1. The texts of the selector in BlenderProof/ are the published ones, byte for byte (checks/BlenderPath.py), and so are those of the source and the filter (checks/OuterComposition.py). Outside its tests X's
   server builds a push item in two places only, the source and `pin_push_to_home`. No function that the theorems take as given can hand over a feed item, by its published return type.
2. The selector alone. X's `PushToHomeDedupFilter` and `BlenderSelector::new().run`, compiled, and their texts in Lean answer the same random requests, for each ads blender and for ads only. Zero to three
   made-up push items come in, more than the source ever gives. The feeds must be equal, and what stands inside the push items of the evaluator's value must be the push items of Rust's answer.
3. In each Rust answer every push item came in as one, a timeline with ads only has none, and a post whose lookup gave nothing is there neither as a push item nor as an ordinary copy.
4. X's rules are changed one at a time. The comparison must notice each change, and the rules of step 3 must fail for each change that forges a push item.
5. Three changed texts of PushProof/Changed.lean run in Lean, and the same changes in Rust. Both give the same push items.
6. The whole way. X's eight sources with `PushToHomeSource`, its filters and `BlenderSelector` are one program, run by X's `execute_stages` (checks/OuterComposition.py). The lookup finds the post, finds
   nothing, answers without it or for another post, or fails. The response must have a push item exactly if the lookup found the post and the timeline is not for ads only, with all that the lookup said. Lean
   must give the same response, with the same push items in the evaluator's value.
7. The same program with a fault: a selector that fills in a push item with the right ID when it got none, one that changes the payload, and a source that makes an item for a post it did not find. Each must
   break the rule of step 6.

The clients and generated types are stand-ins, and this tests the reading of Rust and does not prove it. Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import random
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import BlenderPath as blend  # noqa: E402  the sibling checks
import Delivery as base  # noqa: E402
import OuterComposition as whole  # noqa: E402

ROOT, need, run = base.ROOT, base.need, base.run
SEED, CHUNKS, MOST = 20261224, 3, 260
WHOLE, WHOLE_LEAN = 1500, 360  # requests of step 6 in Rust, and how many of them Lean runs too
SELECTOR, ONLY, SOURCE, FILTER = blend.SELECTOR, "home-mixer/selectors/mod.rs", "home-mixer/sources/push_to_home_source.rs", "home-mixer/filters/push_to_home_dedup_filter.rs"


def once(text, old, new):
    need(text.count(old) == 1, f"a sibling check has changed: {old[:80]}")
    return text.replace(old, new)


# --- 1. X's text -------------------------------------------------------------------

# Where the functions are that BlenderProof/Library.lean takes from outside, with the start of what each returns.
OUTSIDE = {
    "tokenize_tweet_text": ("home-mixer/ads/util.rs", "TokenSequence"), "tokenize_ad_keywords": ("home-mixer/ads/util.rs", "Option<Vec<TokenSequence>>"),
    "ad_keywords": ("home-mixer/ads/util.rs", "Option<Vec<(&str, TokenSequence)>>"), "tokens_match_any_keyword": ("home-mixer/ads/util.rs", "bool"),
    "UserAdLoad::for_request": ("home-mixer/ads/user_load.rs", "Self"), "unit_hash": ("home-mixer/ads/user_load.rs", "f64"), "frames::plan": ("home-mixer/frames/plan.rs", "Vec<(usize, Frame)>"),
    "serving_limitation": ("home-mixer/ads/health_metrics.rs", "&'static str"), "dropped_ad": ("home-mixer/ads/drops.rs", "DroppedAd"), "adjacency_drop": ("home-mixer/ads/drops.rs", "DroppedAd"),
}


# Methods outside that are published. The types of the others are not in the release: `get` of the settings, `brand_safety_verdict`, `brand_safety_risk`, `contains_keyword_sequence` and `name`.
METHODS = {"keywords": ("home-mixer/ads/neighbours.rs", "Option<&KeywordIndex<'a>>"), "first_match": ("home-mixer/ads/neighbours.rs", "Option<&'a str>"), "is_ads_only_timeline": ("home-mixer/models/query.rs", "bool")}


def plain(text):
    """Rust without its test modules and comments."""
    return re.sub(r"//[^\n]*", "", re.split(r"#\[cfg\(test\)\]\s*(?:#\[[^\]]*\]\s*)*mod \w+ \{", text)[0])


def built(up):
    """The places outside tests that may make a push item, under any name of the enum. Left out are patterns: `PushToHome(_)`, and `Some(..::PushToHome(x)) =>`."""
    out = []
    for path in sorted((up / "home-mixer").rglob("*.rs")):
        text = plain(path.read_text())
        for m in re.finditer(r"::PushToHome\b|\bPushToHomePost\s*(?:\{|::)|\bPushToHomePost as\b", text):
            if not re.match(r"\s*\(\s*(?:_\s*\)|\w+\s*\)\s*\)?\s*=>)", text[m.end():]):
                out.append((path.relative_to(up).as_posix(), text[text.rfind("\n", 0, m.start()) + 1:text.find("\n", m.end())].strip()))
    return out


def check_text(up):
    texts = whole.check_texts(up)
    want = [(SELECTOR, "item: Some(feed_item::Item::PushToHome(pth)),"), (SOURCE, "let pth_post = PushToHomePost {"), (SOURCE, "item: Some(feed_item::Item::PushToHome(pth_post)),")]
    need(built(up) == want, f"push items are made elsewhere: {built(up)}")
    library = (ROOT / "BlenderProof/Library.lean").read_text()
    named = set(re.findall(r'f = "([\w:]+)"', library[library.index("def outsideFunction"):library.index("def telemetryFunction")]))
    need(named == set(OUTSIDE), f"the functions outside have changed: {sorted(named ^ set(OUTSIDE))}")
    for name, (path, kind) in OUTSIDE.items():
        found = re.findall(rf"\bfn {name.split('::')[-1]}(?:<[^>]*>)?\((.*?)\)\s*->\s*(.*?)\s*\{{", plain((up / path).read_text()), re.S)
        need(len(found) == 1 and found[0][1] == kind, f"{name} returns something else: {found}")
        need("&mut" not in found[0][0], f"{name} can write into what it is given")
    for name, (path, kind) in METHODS.items():
        need(re.findall(rf"\bfn {name}\(&self[^)]*\)\s*->\s*(.*?)\s*\{{", plain((up / path).read_text())) == [kind], f"{name} returns something else")
    load = re.search(r"struct UserAdLoad \{(.*?)\n\}", (up / OUTSIDE["UserAdLoad::for_request"][0]).read_text(), re.S).group(1)
    need(not re.search("Item|Push", load), "the load of a user has items")
    # The filter in Rust of step 2 is the one of the theorems.
    need("query.push_to_home_post_id.is_some()" in (up / FILTER).read_text(), "the filter has another condition")
    return texts


# --- 2 to 5. The selector -------------------------------------------------------------------

# `blend_run` of the sibling check, with the filter of the pushed post before the selector. -1 is no pushed post.
RUN = blend.RUST[blend.RUST.index("fn blend_run("):blend.RUST.index("\nfn plain_run(")]
RUST = blend.RUST + once(once(RUN,
    "fn blend_run(r: &mut In) -> String {\n    let mut q = ScoredPostsQuery::default();", "fn push_run(r: &mut In) -> String {\n    let mut q = ScoredPostsQuery::default(); let pushed = r.i(); q.push_to_home_post_id = (pushed >= 0).then_some(pushed as u64);"),
    "    let frames: Vec<_>", "    let xs = if q.push_to_home_post_id.is_some() { filters::push::PushToHomeDedupFilter.filter(&q, xs).kept } else { xs };\n    let frames: Vec<_>")

# One line of X's code each, and whether the change forges a push item. 9999 is an ID that no item has.
AD = """FeedItem {
            position: position as i32,
            item: Some(feed_item::Item::Ad(ad)),
        }"""
CHANGES = [
    (SELECTOR, "feed_item::Item::PushToHome(pth)", "feed_item::Item::PushToHome(PushToHomePost { id: 9999 })", True),
    (SELECTOR, "pin_push_to_home(&mut blended, push_to_home)", "pin_push_to_home(&mut blended, push_to_home.or(Some(PushToHomePost { id: 9999 })))", True),
    (SELECTOR, "feed_item::Item::FeedSurvey(survey)", "feed_item::Item::PushToHome(PushToHomePost { id: survey.id })", True),
    (SELECTOR, "feed_item::Item::WhoToFollow(wtf)", "feed_item::Item::PushToHome(PushToHomePost { id: wtf.id })", True),
    (SELECTOR, "feed_item::Item::Prompt(prompt)", "feed_item::Item::PushToHome(PushToHomePost { id: prompt.id })", True),
    (ONLY, AD, AD.replace("Ad(ad)", "PushToHome(xai_home_mixer_proto::PushToHomePost { id: ad.impression_id as u64 })"), True),
    (SELECTOR, "query.is_ads_only_timeline()", "false", True),
    (SELECTOR, "push_to_home = Some(pth)", "push_to_home = push_to_home.or(Some(pth))", False),
    (SELECTOR, "push_to_home = Some(pth)", "push_to_home = None", False),
    (SELECTOR, "pin_push_to_home(&mut blended, push_to_home)", "blended.push(FeedItem { position: 0, item: push_to_home.map(feed_item::Item::PushToHome) })", False),
    # After the others at this place, since its new text has the old one in it.
    (SELECTOR, "pin_push_to_home(&mut blended, push_to_home)", "{ pin_push_to_home(&mut blended, push_to_home.clone()); pin_push_to_home(&mut blended, push_to_home) }", False),
    (FILTER, "post.tweet_id != push_to_home_id", "true", True),
    (FILTER, "post.retweeted_tweet_id != push_to_home_id", "true", True),
]


def driver():
    """The Lean driver of the sibling check, with the filter and with what the evaluator's value has as push items."""
    text = once(blend.DRIVER, "import BlenderPath\n", "import OuterFilterProof.Model\nimport PushProof.Origin\nimport PushProof.Changed\n")
    text = once(text, "def answer : R String := do\n", '''def inside : List Value → String
  | [.load t] => s!"{t.kind}:{t.id}" | _ => "made"
open PushProof.Changed BlenderProof.Changed in
def texts : Nat → Texts
  | 1 => with_ "pin_push_to_home" pinAlways | 2 => with_ "insert_feed_survey" surveyPushed | 3 => with_ "select_ads_only" adPushed | _ => published

def answer : R String := do
  let text ← natural; let pushed ← int
''')
    a = text.index("  match runSelector published (reads"); b = text.index("def main : IO Unit")
    return text[:a] + '''  let o : Outside := { blender, adsOnly, minGap, carousel, gap, load, len, plan }
  let q : Query Thing := { request with pushToHomePostId := if pushed < 0 then none else some pushed.toNat }
  let items := if pushed < 0 then items else (OuterFilter.push_ q items).1
  let raw := match result (runM (texts text) (reads o) 100000 q items) with
    | .ok v => " ".intercalate ((PushProof.pushArgs v).map inside)
    | .error w => s!"no value: {repr w}"
  if text ≠ 0 then return raw
  match runSelector published (reads o) 100000 q items with
  | .ok r => return s!"{" ".intercalate (r.items.map shown)} | {" ".intercalate (r.left.map leftOver)} | {raw}"
  | .error w => return s!"no answer: {repr w}"

''' + text[b:]


def requests(routes, seed):
    """The pushed post, how its lookup went, the push items, and a request as in the sibling check. Each kind of item has its own IDs, so that a forged push item shows."""
    r = random.Random(seed)
    for k, (head, *_) in enumerate(blend.requests(routes, seed)):
        if k == MOST:
            return
        head = [head[0], int(r.random() < .2), *head[2:]]
        count = r.choice([0, 1, 4, 5, 6, 8, 12, 20, 35])
        posts, ids = [], r.sample(range(1, 61), count)
        risky = r.choice([[1], [1, 1, 2], [1, 1, 3, 4]])
        for i in ids:
            posts.append([0, i, r.randint(1, 40), r.choice([0, 0, 0, r.choice(ids)]), 0, 0, r.choice([0, 0, r.choice(ids)]), r.choice(risky), blend.f32(r.randint(0, 40) / 4), -1, -1, 0, 0, 0])
        look = r.choice(["not asked", "found", "found", "gone"])
        pushed = -1 if look == "not asked" else r.choice(ids or [61])
        pushes = [pushed] if look == "found" else []
        # The source gives at most one. The selector must do with any number, also when nobody asked.
        if look != "gone":
            pushes += r.sample(range(70, 100), r.choice([0, 0, 0, 1, 2]))
        rest = [[1, 100 + i, r.choice([0, 3 * i, 5 * i]), 3, 0, 0] for i in range(r.choice([0, 1, 2, 5]))]
        rest += [[kind, 200 + 100 * kind + i] for kind in (2, 3, 6, 7) for i in range(r.choice([0, 1, 2]))] + [[5, r.choice(routes), r.randint(0, 5), 900 + i] for i in range(r.choice([0, 0, 2]))]
        items = posts + rest
        if r.random() < .3:
            r.shuffle(items)
        for p in pushes:
            items.insert(r.randint(0, len(items)), [4, p])
        # Of the push items the last one counts, so their order is part of the request.
        order = [x[1] for x in items if x[0] == 4]
        yield {"pushed": pushed, "look": look, "pushes": order, "ads_only": head[1], "blender": head[0], "surveys": [x[1] for x in items if x[0] == 6], "ads": [x[1] for x in items if x[0] == 1],
               "request": (head, [y for x in items for y in [r.randint(-3, 9), 1, *x]], len(items), None)}


def rust(binary, batch, change=None):
    env = {**os.environ, **({} if change is None else {"CHANGE": str(change)})}
    lines = "".join(f"PUSH {q['pushed']} {' '.join(map(str, [*q['request'][0], q['request'][2], *q['request'][1]]))}\n" for q in batch)
    out = run([binary], binary.parent, input=lines, env=env).splitlines()
    need(len(out) == len(batch) and "PANIC" not in out, "a request panics in Rust, or has no answer")
    return out


def push_ids(answer):
    return [int(x.rpartition(":")[2]) for x in " ".join(answer.split(" | ")[:2]).split() if "=PushToHome:" in x]


def broken(q, answer):
    """Which of the rules of step 3 this answer breaks."""
    out = push_ids(answer)
    copies = [x for x in answer.split(" | ")[0].split() if "=post:" in x and q["pushed"] >= 0 and str(q["pushed"]) in (x.split(":")[1], x.split(":")[3])]
    return [name for name, bad in (("a push item came in as one", not set(out) <= set(q["pushes"])), ("ads only has none", q["ads_only"] and out),
                                   ("a lost post is no push item", q["look"] == "gone" and out), ("no ordinary copy", copies)) if bad]


# --- 6 and 7. The whole way ------------------------------------------------------------

LOOKS = ["not asked", "found", "found", "found, an answer", "nothing", "not in the answer", "another post", "failed"]
NOTHING = "            Some(Ok(None)) => return Ok(vec![]),\n"
FOUND_NOT = """            Some(Ok(None)) => {
                return Ok(vec![FeedItem {
                    position: 0,
                    item: Some(feed_item::Item::PushToHome(PushToHomePost {
                        tweet_id: focal_tweet_id,
                        author_id: 0,
                        in_reply_to_tweet_id: 0,
                        conversation_id: 0,
                        facepile_user_ids: vec![],
                        served_type: ServedType::ForYouPushToHome as i32,
                    })),
                }])
            }
"""
PINNED = "pin_push_to_home(&mut blended, push_to_home)"
# What is wrong: the edit of X's file, and what Lean runs for it, if it does.
FAULTS = {
    "the selector fills in a lost post": ((SELECTOR, "", PINNED, PINNED.replace("home)", "home.or(query.push_to_home_post_id.map(|tweet_id| PushToHomePost { tweet_id, ..Default::default() })))")), None),
    "the selector always has a push item for post 6": ((SELECTOR, "", PINNED, PINNED.replace("home)", "home.or(Some(PushToHomePost { tweet_id: 6, ..Default::default() })))")), "pinAlways"),
    "the selector drops the author": ((SELECTOR, "", "feed_item::Item::PushToHome(pth)),", "feed_item::Item::PushToHome(PushToHomePost { author_id: 0, ..pth })),"), None),
    "the source makes an item for a post it did not find": ((SOURCE, "", NOTHING, FOUND_NOT), "pushSource"),
}
AUTHOR = "H{},{},{},{}\", m.tweet_id, "


def whole_program():
    """The program and the driver of checks/OuterComposition.py, which also print the author of a push item. The driver adds the push items of the evaluator's value, and can run `pinAlways`."""
    whole.TAIL = once(whole.TAIL, AUTHOR, AUTHOR.replace("{}\"", "{},{}\"") + "m.author_id, ")
    text = once(whole.DRIVER, "import OuterCompositionProof.Reads\n", "import OuterCompositionProof.Reads\nimport PushProof.Origin\nimport PushProof.Changed\n")
    text = once(text, 's!"H{number x "tweet_id"},', 's!"H{number x "tweet_id"},{number x "author_id"},')
    text = once(text, "/-- An edited text: its name and tree.", """def inside : List Value → String
  | [.load x] => s!"{number x "tweet_id"}" | [.struct "PushToHomePost" (("tweet_id", .int n _) :: _)] => s!"made:{n}" | _ => "?"

/-- An edited text: its name and tree.""")
    text = once(text, "    let filter (on : Bool)", """    let texts := if e.name == "pinAlways" then BlenderProof.Changed.with_ "pin_push_to_home" PushProof.Changed.pinAlways else texts
    let filter (on : Bool)""")
    text = once(text, "    match runSelector texts w.blender 100000 q b.1 with\n", """    let raw := match result (runM texts w.blender 100000 q b.1) with
      | .ok v => " ".intercalate ((PushProof.pushArgs v).map inside)
      | .error x => s!"no value: {repr x}"
    if e.name == "pinAlways" then return raw
    match runSelector texts w.blender 100000 q b.1 with
""")
    text = once(text, "r.left.map itemOf", "r.left.map _root_.itemOf")
    text = once(text, 'if same then "" else " | THE FUNCTIONS OF THE THEOREM DIFFER"', '(if same then "" else " | THE FUNCTIONS OF THE THEOREM DIFFER") ++ s!" | {raw}"')
    text = once(text, "    | _ => throw (.userError \"usage\")", "    | [n] => pure { name := n }\n    | _ => throw (.userError \"usage\")")
    text = once(text, "@FLOATS@", whole.slice_(blend.DRIVER, "def f64 (x : Float)", "def words (s"))
    return once(text, "@HASH@", whole.slice_(blend.DRIVER, "/-- `unit_hash`, which", "def function (o"))


def whole_requests(seed):
    """A request of checks/OuterComposition.py, and the push item that the response must have, if any. No client panics, since then there is no response."""
    r = random.Random(seed)
    for _ in range(WHOLE):
        look, count, ads_only = r.choice(LOOKS), r.choice([3, 6, 9, 14, 35]), int(r.random() < .12)
        pushed = None if look == "not asked" else r.choice([0, 6, 6, r.randint(1, count + 1), r.randint(1, count + 1)])
        author, parent, thread = r.randint(1, 9), r.randint(1, 60) if look == "found, an answer" else None, r.choice([None, r.randint(1, 60)])
        some = lambda x: [0, 0] if x is None else [1, x]
        entry = lambda i, kind: [i, kind, author, *some(parent), *some(thread)]
        core = {"not asked": [entry(6, 1)], "found": [entry(pushed, 1)], "found, an answer": [entry(pushed, 1)], "nothing": [entry(pushed, 0)], "not in the answer": [], "another post": [entry((pushed or 0) + 1, 1)],
                "failed": [entry(pushed, 2)]}[look]
        replies, down = [[int(r.random() < .8), r.randint(1, 9)] for _ in range(r.randint(0, 6))], int(r.random() < .2)
        faces = [] if down or parent is not None else [i for known, i in replies if known and i != author][:3]
        line = whole.case(r, count=count, pushed=pushed, core=core, how=[0, 0, 0, 0, down], replies=replies, ads_only=ads_only, phoenix=0, fetches=[[0, 1, 1, 80]], prompts=[[1, 0]])
        push = f"H{pushed},{author},{parent or 0},{thread or 0},{','.join(map(str, faces))}"
        yield line, {"pushed": pushed, "look": look, "ads_only": ads_only, "faces": len(faces), "want": [push] if look.startswith("found") and not ads_only else []}


def items_of(row):
    answer = row.split(" | ")[2]
    need(" > " in answer, f"a request of the whole way has no response: {answer}")
    return [x.split(":", 1)[1] for x in answer.split(" > ")[0].split()]


def wrong(q, row):
    """Whether the response has another push item than the lookup gives, or an ordinary copy or plain repost of the pushed post."""
    items = items_of(row)
    copies = [x for x in items if x[0] == "P" and str(q["pushed"]) in (x[1:].split(",")[0], x.split(",")[2])]
    return [x for x in items if x[0] == "H"] != q["want"] or bool(copies)


def whole_way(up, tmp, pool, oleans):
    script = tmp / "Whole.lean"
    script.write_text(whole_program())
    crates = whole.build_base(up, tmp / "whole")
    builds = [pool.submit(whole.build, up, crates, tmp / "whole" / f"build{i}", e) for i, e in enumerate([None, *(e for e, _ in FAULTS.values())])]
    lines, asked = zip(*whole_requests(SEED))
    ask = lambda k: run([builds[k].result()], tmp, input="\n".join(lines) + "\n").splitlines()
    rows = ask(0)
    need(len(rows) == len(lines), "a request of the whole way has no answer")
    for line, q, row in zip(lines, asked, rows):
        need(not wrong(q, row), f"another push item than the lookup gives\n  {q}\n  {line}\n  {row}")
    counts = {f"lookup: {k}": sum(q["look"] == k for q in asked) for k in dict.fromkeys(LOOKS)}
    counts |= {"with a push item": sum(bool(q["want"]) for q in asked), "found, for ads only": sum(q["look"].startswith("found") and q["ads_only"] for q in asked), "with three faces": sum(bool(q["want"]) and q["faces"] == 3 for q in asked),
               "ID 0": sum(q["pushed"] == 0 for q in asked)}
    # A copy that the filter took out, in a request whose lookup did not find the post: Phoenix had it, and nothing of it is left.
    counts["a lost post that Phoenix had"] = sum(not q["look"].startswith(("found", "not asked")) and any(x[0] == "P" and x[1:].split(",")[0] == str(q["pushed"]) for x in (y.split(":", 1)[1] for y in row.split(" | ")[2].split(" > ")[1].split()))
                                               for q, row in zip(asked, rows))
    need(min(counts.values()) >= 15, f"too few whole requests of a kind: {counts}")
    print(f"whole way: {len(rows)} requests through X's sources, filters and selector have the push item of the lookup and no other. " + ", ".join(f"{k} {n}" for k, n in counts.items()), flush=True)

    def ours(name, k, answers, *args):
        cases, tables = tmp / f"{name}{k}.cases", tmp / f"{name}{k}.tables"
        cases.write_text("\n".join(lines[:WHOLE_LEAN][k::3]))
        tables.write_text("\n".join(map(whole.outside, answers[:WHOLE_LEAN][k::3])))
        return lean(oleans, script, [], cases, tables, *args)
    def compare(name, answers, *args):
        parts = list(pool.map(lambda k: ours(name, k, answers, *args), range(3)))
        for k, part in enumerate(parts):
            for q, row, got in zip(asked[:WHOLE_LEAN][k::3], answers[:WHOLE_LEAN][k::3], part, strict=True):
                ids = [x[1:].split(",")[0] for x in items_of(row) if x[0] == "H"]
                if name == "pinAlways":  # The decoder refuses the feed, so only the push items of the value are compared.
                    need(got.split() == [i if q["want"] else f"made:{i}" for i in ids], f"{name} forges otherwise\n  {q}\n  rust {row}\n  lean {got}")
                else:
                    need(got == row.split(" | ", 2)[2] + " | " + " ".join(ids), f"{name}: Rust and Lean differ on the whole way\n  {q}\n  rust {row}\n  lean {got}")
    compare("published", rows)
    broke = {}
    for i, (what, (_, text)) in enumerate(FAULTS.items(), 1):
        after = ask(i)
        broke[what] = sum(wrong(q, row) for q, row in zip(asked, after))
        need(broke[what] >= 15, f"the rule holds although {what}: {broke}")
        if text == "pinAlways":
            compare(text, after, text)
        elif text:
            edited = tmp / "edited.rs"
            edited.write_text(once(dict(whole.OuterSources.embedded())[text], NOTHING, FOUND_NOT))
            compare(text, after, text, edited)
    print(f"whole way: Lean gives the same {WHOLE_LEAN} responses and push items, also with two of the {len(FAULTS)} faults. Requests in which each fault breaks the rule: " + ", ".join(f"{k} {n}" for k, n in broke.items()), flush=True)


# --- Lean ---------------------------------------------------------------------------

def build_lean(out, proofs):
    """PushOrigin.lean and what it imports, two at a time. Without `proofs` only what the drivers import, and every `by` that proves something becomes `sorry`."""
    env = {**os.environ, "LEAN_PATH": str(out), "LEAN_NUM_THREADS": "2"}
    found = {}
    def visit(module):
        path = ROOT / (module.replace(".", "/") + ".lean")
        if module not in found and path.exists():
            found[module] = [d for d in re.findall(r"^(?:public |meta )*import (?:all )?(\S+)", path.read_text(), re.M) if (ROOT / (d.replace(".", "/") + ".lean")).exists()]
            for d in found[module]:
                visit(d)
    for module in ["PushOrigin"] if proofs else ["PushProof.Origin", "PushProof.Changed", "OuterCompositionProof.Reads"]:
        visit(module)
    own = [m for m in found if m.split(".")[0] in ("PushOrigin", "PushProof")]
    need(not proofs or set(own) == {"PushOrigin", *(f"PushProof.{p.stem}" for p in (ROOT / "PushProof").glob("*.lean"))}, "a file of PushProof/ is imported by none")
    for module in own:
        text = re.sub(r'r##".*?"##|/-.*?-/|--[^\n]*', " ", (ROOT / (module.replace(".", "/") + ".lean")).read_text(), flags=re.S)
        need(not re.search(base.FORBIDDEN, text), f"{module} uses a forbidden word")
    fresh = set()
    def build(module):
        src, to = ROOT / (module.replace(".", "/") + ".lean"), out / (module.replace(".", "/") + ".olean")
        if to.exists() and to.stat().st_mtime > src.stat().st_mtime and not fresh & set(found[module]):
            return
        fresh.add(module)
        to.parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-R", ROOT, *(["-DwarningAsError=true"] if proofs else ["-Ddebug.byAsSorry=true", "-Ddebug.skipKernelTC=true"]), "-o", to, src], ROOT, 1800, env=env)
    left, jobs = dict(found), {}
    with ThreadPoolExecutor(2) as pool:
        while left or jobs:
            for module in [m for m, ds in left.items() if not any(d in left or d in jobs for d in ds)]:
                jobs[module] = pool.submit(build, module)
                del left[module]
            first = next((m for m, j in jobs.items() if j.done()), next(iter(jobs)))
            jobs.pop(first).result()
        if not proofs:
            return len(found), None
        audit = json.loads(run(["lean", "--run", ROOT / "Inventory/Audit.lean", "PushOrigin", *own], ROOT, 900, env=env))
        need(not audit["forbidden"] and not audit["swapped"] and set(audit["axioms"]) <= base.ALLOWED_AXIOMS, f"axioms {audit['axioms']}, forbidden {audit['forbidden']}, swapped {audit['swapped']}")
        claims = json.loads((ROOT / "Inventory/claims/PushOrigin.json").read_text())
        named = {t for c in claims for t in c["theorems"]}
        need(named and named <= set(audit["theorems"]), f"the audit does not list {sorted(named - set(audit['theorems']))}")
        need({c["id"]: c["level"] for c in claims} == {"push-origin-in-selector": "source", "push-origin-in-a-request": "differential"} and not any("discharges" in c for c in claims), "a claim says more than was reviewed")
        run(["leanchecker", *own], ROOT, 1800, env=env)  # In one call, so that the imports are loaded once.
    return len(own), len(audit["theorems"])


def lean(oleans, script, lines, *args):
    return run(["lean", "--run", script, *args], script.parent, 900, input="\n".join(lines) + "\n", env={**os.environ, "LEAN_PATH": str(oleans), "LEAN_NUM_THREADS": "1"}).splitlines()


def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, texts = base.check_source(up), check_text(up)
    print(f"source: {files} pinned files, {texts} texts as published. Push items are made in two places. {len(OUTSIDE)} functions outside return no feed item", flush=True)
    catalog = (up / "home-mixer/frames/catalog.rs").read_text().split("#[cfg(test)]")[0]
    routes = sorted(set(re.findall(r'"(/[^"]+)"', catalog))) + ["/unknown"]
    base.MAIN = once(base.MAIN, '"T" => toy::run(r),', '"PUSH" => push_run(r), "T" => toy::run(r),') + RUST
    base.CHANGES = [c[:3] for c in CHANGES]
    with TemporaryDirectory(prefix="push-origin-") as name, ThreadPoolExecutor(3) as pool:
        tmp = Path(name).resolve()
        oleans = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else tmp / "oleans"
        with_proofs = len(sys.argv) == 3
        proofs = pool.submit(build_lean, oleans, with_proofs)
        crates = base.build_base(up, tmp)
        changed = base.build_changed(up, crates, tmp)
        batches = [list(requests(routes, SEED + k)) for k in range(CHUNKS)]
        theirs = [rust(crates / "harness", b) for b in batches]
        rows = [(q, a) for b, x in zip(batches, theirs) for q, a in zip(b, x)]
        for q, a in rows:
            need(not broken(q, a), f"{broken(q, a)}\n  {q}\n  {a}")
        # A push item is there whenever one came in, but for ads only: so the rules above are not true of empty feeds alone.
        need(all(push_ids(a) == ([] if q["ads_only"] else q["pushes"][-1:]) for q, a in rows), "the last push item is not the one in the feed")
        seen = {"with a push item": sum(bool(push_ids(a)) for _, a in rows), "with one that came in and is left out": sum(len(q["pushes"]) > len(push_ids(a)) for q, a in rows),
                "with a lost post": sum(q["look"] == "gone" for q, _ in rows), "for ads only, with a push item in": sum(bool(q["ads_only"] and q["pushes"]) for q, _ in rows)}
        for blender in set(blend.BLENDERS):
            seen[f"with a push item under {blender}"] = sum(bool(push_ids(a)) and q["blender"] == blender for q, a in rows)
        need(min(seen.values()) >= 15, f"too few answers of a kind: {seen}")
        print(f"rust: {len(rows)} answers keep the rules: " + ", ".join(f"{n} {k}" for k, n in list(seen.items())[:4]), flush=True)
        need([rust(changed, b) for b in batches] == theirs, "the changeable program differs with nothing changed")
        rarest = []
        for i, (path, old, new, forges) in enumerate(CHANGES):
            other = [a for b in batches for a in rust(changed, b, i)]
            differ = sum(a.rpartition(" | ")[0] != x.rpartition(" | ")[0] for a, (_, x) in zip(other, rows))
            breaks = sum(bool(broken(q, a)) for a, (q, _) in zip(other, rows))
            need(differ, f"the comparison did not notice {new}")
            need(bool(breaks) == forges, f"{new} breaks the rules in {breaks} answers")
            rarest.append(differ)
        print(f"sensitivity: all {len(CHANGES)} changed rules were noticed, the rarest in {min(rarest)} answers. {sum(c[3] for c in CHANGES)} break a rule of push items, and the others do not", flush=True)
        modules, theorems = proofs.result()
        print(f"lean: {modules} modules, {theorems} theorems, standard axioms only, replayed by leanchecker" if with_proofs else f"lean: the definitions of {modules} modules. The proofs are not checked here", flush=True)
        script = tmp / "Driver.lean"
        script.write_text(driver())
        line = lambda text, q, a: f"{text} {q['pushed']} {blend.lean_line(q['request'], a.rpartition(' | ')[2])}"
        ours = list(pool.map(lambda x: lean(oleans, script, [line(0, q, a) for q, a in zip(*x)]), zip(batches, theirs)))
        for (q, a), got in zip(rows, [y for x in ours for y in x], strict=True):
            feed, _, raw = got.rpartition(" | ")
            need(feed == a.rpartition(" | ")[0], f"Rust and Lean differ\n  {q}\n  rust {a[:2500]}\n  lean {got[:2500]}")
            need(raw.split() == [f"PushToHome:{i}" for i in push_ids(a)], f"other push items in the value\n  {q}\n  rust {a[:2500]}\n  lean {raw}")
        print(f"agreement: {len(rows)} feeds and their push items are equal in Rust and Lean")
        # The changed texts of the controls, and changes 1, 2 and 5 above.
        short = [(q, a) for q, a in rows if len(q["request"][1]) < 200][:240]
        total = 0
        for text, change, kind in ((1, 1, "made"), (2, 2, "FeedSurvey"), (3, 5, "Ad")):
            asked = [(q, a) for q, a in short if kind != "Ad" or q["ads_only"]]
            forged = rust(changed, [q for q, _ in asked], change)
            own = lambda i: "made" if i == 9999 else f"{kind if i in (q['surveys'] if kind == 'FeedSurvey' else q['ads'] if kind == 'Ad' else []) else 'PushToHome'}:{i}"
            hits = 0
            # A forged item makes the feed longer, so the plan of the frames is the one of the changed program.
            for (q, _), a, got in zip(asked, forged, lean(oleans, script, [line(text, q, a) for (q, _), a in zip(asked, forged)]), strict=True):
                want = [own(i) for i in push_ids(a)]
                need(got.split() == want, f"text {text} forges otherwise\n  {q}\n  rust {want}\n  lean {got}")
                hits += any(not x.startswith("PushToHome") for x in want)
            need(hits >= 5, f"text {text} forged only {hits} times")
            total += hits
        print(f"controls: the 3 changed texts forge the same push items in Rust and Lean, {total} times", flush=True)
        (tmp / "whole").mkdir()
        whole_way(up, tmp, pool, oleans)
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
