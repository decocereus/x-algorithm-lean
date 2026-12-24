#!/usr/bin/env python3
"""Check EarlySelection.lean against an upstream checkout.

    python3 -B checks/EarlySelection.py /path/to/x-algorithm

1. The Rust that the proofs run must equal upstream byte for byte: `DropDuplicatesFilter`, `OONRetweetReplyFilter`, `RetweetDeduplicationFilter`, the functions that they
   call, `AuthorSocialgraphFilter`, `Filter::enable`, the runner and the constructor. Altered copies must fail.
2. The other 19 filters before the scorers may only leave posts out. Their texts are searched for anything else that is done with the list. Altered texts must be refused.
3. Upstream's 36 filter files and the loop `run_filters` are compiled unmodified by checks/Filters.py, with its stand-ins for crates that are not published.
   Each of the 19 runs on random posts, and must give back some of them, in order and with the same sources. All 22 run together in the order of the constructor.
   No id and no original may be left twice.
4. The made-up requests of EarlySelection.lean must give in Rust what the theorems say. They and random ones go through compiled Rust and through the parsed texts in
   Lean. The kept posts, the removed posts and the retrieval sources of both must be the same.
5. Each edit of the Rust must change what the compiled filters do. The edited text must break the proof about it, and Lean must follow the edit.

The proofs are not compiled here as a whole. VerifyAll.py does that. Needs lean and rustc on PATH, and the Python standard library. Work happens in a temporary folder.
EARLY_WORKERS is the number of programs that run at the same time, 3 if it is not set.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import contextlib
import io
import os
import random
import re
import shutil
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Filters
import PipelineWiring
import StageRunner
import TopKSelection as Top
from TopKSelection import fail, read, run

ROOT = Path(__file__).resolve().parent.parent
WORKERS = int(os.environ.get("EARLY_WORKERS", 3))
SEED = 20261224
HOME = "home-mixer/filters/"
DROP, OON, RETWEET, GRAPH = (HOME + f"{n}_filter.rs" for n in ("drop_duplicates", "oon_retweet_reply", "retweet_deduplication", "author_socialgraph"))
ANCESTORS = "home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs"
FILTER, PARAM = "candidate-pipeline/filter.rs", "home-mixer/params/param.rs"
PIPELINE = "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"
SHARED, TABLE = "Bridge/SourceFilters.lean", "Activation.lean"
# Lean file, lean name, upstream file, start of the item
ITEMS = [
    (SHARED, "dropDuplicatesFilter", DROP, "    fn filter("),
    (SHARED, "deduplicate", DROP, "pub(crate) fn deduplicate("),
    (SHARED, "retweetDedupFilter", RETWEET, "    fn filter("),
    (SHARED, "oonRetweetReplyFilter", OON, "    fn filter("),
    (SHARED, "isPhoenixHomeRetrieval", ANCESTORS, "pub fn is_phoenix_home_retrieval("),
    (SHARED, "socialgraphFilter", GRAPH, "    fn filter("),
    (SHARED, "filterResultPartition", FILTER, "    pub fn partition("),
    (TABLE, "defaultFilter", FILTER, "    fn enable("),
]
PLACE = {name: (path, first) for _, name, path, first in ITEMS}
# Text that no item holds and the proofs rely on. Each occurs once in its file, not counting tests. `fn filter` comes right after `impl`, so none of these has its own `enable`.
IMPL = "impl Filter<ScoredPostsQuery, PostCandidate> for {} {{\n    fn filter(\n"
FIXED = [
    *((path, IMPL.format(name)) for path, name in [(DROP, "DropDuplicatesFilter"), (OON, "OONRetweetReplyFilter"), (RETWEET, "RetweetDeduplicationFilter"), (GRAPH, "AuthorSocialgraphFilter")]),
    (FILTER, "pub struct FilterResult<C> {\n    pub kept: Vec<C>,\n    pub removed: Vec<C>,\n}\n"),
    (RETWEET, "use crate::filters::drop_duplicates_filter::deduplicate;\n"),
    (OON, "use crate::candidate_hydrators::phoenix_reply_ancestors_hydrator::is_phoenix_home_retrieval;\n"),
    (PARAM, '    EnablePhoenixOonReplies,\n    bool,\n    "rust_home_mixer_enable_phoenix_oon_replies",\n    false\n'),
    (PARAM, '    PhoenixOonRepliesRootOnly,\n    bool,\n    "rust_home_mixer_phoenix_oon_replies_root_only",\n    false\n'),
]
THREE = ["DropDuplicatesFilter", "OONRetweetReplyFilter", "RetweetDeduplicationFilter"]
SOCIAL = "AuthorSocialgraphFilter"
KNOWN = [*THREE, SOCIAL]


def shipped(text):
    return text.split("#[cfg(test)]")[0]


# --- Source text ------------------------------------------------------------------

def compare(up, root):
    """Problems found when comparing the embedded text with upstream."""
    problems = []
    for file, name, path, first in ITEMS:
        try:
            if [t for n, t in Top.ENTRY.findall(read(root / file)) if n == name] != [Top.cut(read(up / path), first, path)]:
                problems.append(f"{name} differs from {path}")
        except (OSError, ValueError) as e:
            problems.append(str(e))
    for path, text in FIXED:
        if shipped(read(up / path)).count(text) != 1:
            problems.append(f"{path} does not have {text.strip().splitlines()[0]!r}")
    for path in [root / "EarlySelection.lean", *sorted((root / "EarlySelectionProof").glob("*.lean"))]:
        if re.search(r"^\s*\w+_items?\s+\w+", read(path), re.M):
            problems.append(f"{path.name} embeds text")
    listed = Filters.boxed(read(up / PIPELINE), "filters")
    if [n for n in listed if n in KNOWN] != KNOWN or len(listed) != 22 or listed[0] != THREE[0]:
        problems.append(f"the constructor lists {listed}")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be rejected. Returns how many there were."""
    root, src, count = tmp / "repo", tmp / "upstream", 0
    shutil.copytree(ROOT / "EarlySelectionProof", root / "EarlySelectionProof")
    (root / "Bridge").mkdir()
    for file in ["EarlySelection.lean", SHARED, TABLE]:
        shutil.copy(ROOT / file, root / file)
    for path in {p for _, _, p, _ in ITEMS} | {p for p, _ in FIXED} | {PIPELINE}:
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    if problems := compare(src, root):
        fail(problems[0])

    def other(text):
        middle = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        return text[:middle] + text[middle].swapcase() + text[middle + 1:]

    changes = [(root / "EarlySelection.lean", "namespace EarlySelection\n", 'namespace EarlySelection\nrust_item own r##"fn f() {}"##\n')]
    changes += [(src / PIPELINE, old, new) for old, new in ORDERS]
    changes += [(src / path, text, other(text)) for path, text in FIXED]
    for file, name, path, first in ITEMS:
        text = Top.cut(read(up / path), first, path)
        # A short text such as that of `enable` occurs several times in the table.
        where = lambda t: f'{name} r##"{t}"##'
        changes += [(root / file, where(text), where(other(text))), (src / path, text, other(text)), (root / file, where(text), where(text.replace("\n", "\r\n")))]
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


# What a filter may do with the list: split it by a question about one post, give it back, or look at it. The question gets `&C`, so it cannot write to the post.
ALLOWED = [r"candidates: Vec<PostCandidate>,", r"candidates: &\[PostCandidate\]", r"FilterResult::partition\(candidates, \|", r"\bcandidates\s*\.into_iter\(\)\s*\.partition\(\|",
           r"\bkept: candidates,", r"\(candidates, vec!\[\]\)", r"&candidates\b", r"\bcandidates\.(?:len|iter)\(\)", r"\bgroup_by_served_type\(candidates\)"]
KEEPS = [r"\bkept\.into_iter\(\)\.partition\(\|", r"\bkept\.len\(\)", r"\bkept = new_kept;"]


def only_leaves_out(text):
    """What a filter's text does with its list, or with what it keeps, that is not one of the forms above."""
    found, rest = [], shipped(text)
    if rest.count("fn filter(") != 1 or not re.search(r"FilterResult::partition\(candidates, \||\.partition\(\|", rest):
        found.append("no partition")
    kept = rest
    for form in ALLOWED:
        rest = re.sub(form, "", rest)
    for form in KEEPS:
        kept = re.sub(form, "", kept)
    found += re.findall(r".*\bcandidates\b.*", rest) + re.findall(r".*\b(?:new_)?kept(?:\.| = |\[).*", kept)
    found += re.findall(r".*(?:&mut (?:c|candidate|kept|candidates)\b|\bunsafe\b|\btransmute\b|\bRefCell\b|\b(?:c|candidate)\.\w+(?:\.\w+)* [-+*/|&]?= ).*", kept)
    # A split must come back with the kept posts first.
    return found + re.findall(r".*let \((?:mut )?(?:new_)?removed, .*", kept)


def check_others(up, src):
    """The texts of the other filters, and altered ones. Returns their names and how many altered texts were refused."""
    kinds = {n: f"{HOME}{module}.rs" for n, (module, _) in Filters.filter_types(src).items()}
    names = [n for n in Filters.boxed(src[PIPELINE], "filters") if n not in THREE]
    count = 0
    for name in names:
        text = read(up / kinds[name])
        if problems := only_leaves_out(text):
            fail(f"{name} does something else with its posts: {problems[0].strip()}")
        plain = shipped(text)
        whole = "FilterResult::partition(candidates, |"
        changes = [(whole, "candidates.reverse();\n        " + whole), (whole, "FilterResult::partition(candidates.repeat(2), |")] if whole in plain else [
            ("FilterResult { kept, removed }", "kept.extend(removed.clone());\n        FilterResult { kept, removed }"), ("(kept, removed): (Vec<_>, Vec<_>)", "(removed, kept): (Vec<_>, Vec<_>)")]
        for old, new in changes:
            if old not in plain:
                fail(f"cannot alter {name}")
            if not only_leaves_out(plain.replace(old, new, 1)):
                fail(f"an altered {name} is not noticed: {new!r}")
            count += 1
    if len(names) != 19:
        fail(f"{len(names)} other filters")
    return names, count


# --- Requests -----------------------------------------------------------------------

def post(id, **more):
    return {"id": id, **more}


def request(posts, names=THREE, muted=(), allow=False, root_only=False):
    return {"posts": posts, "names": list(names), "muted": list(muted), "allow": allow, "root_only": root_only}


def encode(q):
    """A request in the form that the program of checks/Filters.py reads. The text of a post is its place, and the program prints it."""
    lines = ["\t".join(["post", *q["names"]]), "\t".join(["q", "muted=" + "".join(f";{m}" for m in q["muted"]), f"p.EnablePhoenixOonReplies={str(q['allow']).lower()}",
             f"p.PhoenixOonRepliesRootOnly={str(q['root_only']).lower()}"])]
    for i, p in enumerate(q["posts"]):
        cells = [f"{k}=" + ("".join(f";{x}" for x in v) if isinstance(v, (list, tuple)) else str(v).lower() if isinstance(v, bool) else str(v)) for k, v in p.items()]
        lines.append("\t".join(["c", f"text=#{i}", *([] if "author" in p else ["author=1"]), *cells]))
    return "\n".join(lines)


OUT, IN = {"inNetwork": False}, {"inNetwork": True}
PHOENIX = 1  # The place of ForYouPhoenixRetrieval in `Filters.SERVED`.
COPIES = [post(2, retweetOf=900, sources=[0]), post(1, sources=[1]), post(30, retweetOf=900, sources=[2]), post(1, sources=[3, 4])]
OUTSIDE = [post(1, retweetOf=11, **OUT), post(2, replyTo=21, served=PHOENIX, conversation=21, ancestors=[21], **OUT), post(3, replyTo=32, served=PHOENIX, conversation=31, ancestors=[32, 31], **OUT),
           post(4, **OUT), post(5, retweetOf=51, **IN), post(6, retweetOf=61), post(7, replyTo=71, **IN)]
CROSSED = [post(40, retweetOf=900, **OUT), post(2, retweetOf=900, **IN)]
MUTED = [post(40, retweetOf=900, author=7), post(2, retweetOf=900, author=5)]
ROWS51 = [post(n) for n in range(1, 52)]
PAIRED51 = [post(n, **({"retweetOf": 900} if n in (2, 30) else {})) for n in range(1, 52)]
GUEST52 = [post(99, retweetOf=900, author=7), *ROWS51]
UP51 = list(range(1, 52))
# Name, request, ids kept, ids removed. These are the requests of EarlySelectionProof/Examples.lean and what the theorems there say.
EXAMPLES = [
    ("two_reposts, by id", request(COPIES, THREE[:1]), [2, 1, 30], [1]),
    ("two_reposts, by original", request(COPIES, THREE[2:]), [2, 1], [30, 1]),
    ("two_reposts", request(COPIES), [2, 1], [1, 30]),
    ("repost_of_a_repost", request([post(9, retweetOf=1), post(5, retweetOf=9)]), [9, 5], []),
    ("outside_the_network", request(OUTSIDE, THREE[1:2]), [4, 5, 6], [1, 2, 3, 7]),
    ("outside_the_network, replies", request(OUTSIDE, THREE[1:2], allow=True), [2, 3, 4, 5, 6], [1, 7]),
    ("outside_the_network, replies to the root", request(OUTSIDE, THREE[1:2], allow=True, root_only=True), [2, 4, 5, 6], [1, 3, 7]),
    ("order_matters", request(CROSSED), [2], [40]),
    ("order_matters, other order", request(CROSSED, [THREE[0], THREE[2], THREE[1]]), [], [2, 40]),
    ("muted_repost", request(MUTED, KNOWN, muted=[7]), [], [2, 40]),
    ("muted_repost, other first", request(MUTED[::-1], KNOWN, muted=[7]), [2], [40]),
    ("muted_repost, mute first", request(MUTED, [SOCIAL, *THREE], muted=[7]), [2], [40]),
    ("fifty_one_posts, all different", request(ROWS51), UP51, []),
    ("fifty_one_posts, 2 and 30 repost one", request(PAIRED51), [n for n in UP51 if n != 30], [30]),
    ("fifty_one_posts, a repost by a muted author", request(GUEST52, muted=[7]), [99, *UP51], []),
    ("fifty_one_posts, after the mute", request(GUEST52, KNOWN, muted=[7]), UP51, [99]),
]
IDS = [*range(1, 12), 2**63 + 1, 2**64 - 1]


def random_requests(count):
    r = random.Random(SEED)
    out = []
    for i in range(count):
        posts = []
        for _ in range(r.choice([0, 1, 2, 5, 9, 14, 24])):
            p = post(r.choice(IDS), author=r.randint(1, 5))
            put = lambda k, chance, v: p.__setitem__(k, v) if r.random() < chance else None
            put("retweetOf", .4, r.choice(IDS))
            put("replyTo", .35, r.choice(IDS))
            put("inNetwork", .8, r.random() < .6)
            put("served", .9, r.choice([1, 1, 2, 0, 6, 11]))
            put("conversation", .7, p.get("replyTo", 3) if r.random() < .6 else r.choice(IDS))
            put("ancestors", .8 if "replyTo" in p else .2, [r.choice(IDS) for _ in range(r.randint(1, 3))])
            put("sources", .8, [r.randrange(13) for _ in range(r.randint(0, 3))])
            posts.append(p)
        # Most of them have the published order. The others start from any of the four.
        names = KNOWN if i % 5 < 3 else [KNOWN[i // 5 % 4]] if i % 5 == 3 else r.sample(KNOWN, 4)
        out.append(request(posts, names, r.sample(range(1, 6), r.randint(0, 2)), r.random() < .6, r.random() < .5))
    return out


def parts(line):
    """The four cells of an answer: the switches, the kept and the removed posts with their sources, and the carousel."""
    on, kept, removed, _ = line.split("|")
    return on, kept.split(), removed.split()


def ids(q, line):
    return tuple([q["posts"][int(x[1:].split(".")[0])]["id"] for x in part] for part in parts(line)[1:])


def rows_of(case):
    """{text of a post: (its fields, how the program prints it)} for a case of checks/Filters.py, in order."""
    out = {}
    for line in case.split("\n")[2:]:
        cells = dict(c.split("=", 1) for c in line.split("\t")[1:])
        tag = cells["text"].split(" ")[0]
        out[tag] = cells, tag + "".join("." + s for s in cells.get("sources", "").split(";")[1:])
    return out


def in_order(some, all_):
    """`some` is a sublist of `all_`."""
    rest = iter(all_)
    return all(x in rest for x in some)


def repeated(rows, kept):
    """How many ids and how many originals the kept posts repeat."""
    posts = [rows[x.split(".")[0]][0] for x in kept]
    own, first = [p["id"] for p in posts], [p.get("retweetOf", p["id"]) for p in posts]
    return len(own) - len(set(own)), len(first) - len(set(first))


# --- Rust ---------------------------------------------------------------------------

def load(up):
    """The files that checks/Filters.py compiles, with their pinned digests."""
    src = {}
    for path, digest in Filters.DIGESTS.items():
        data = (up / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            fail(f"unexpected source for {path}")
        src[path] = data.decode()
    return src


def build(src, out, edit=None):
    """The program of checks/Filters.py over upstream's files, of which one may have an edit: (file, old, new)."""
    out.mkdir()
    if edit:
        path, old, new = edit
        if shipped(src[path]).count(old) != 1 or old == new:
            fail(f"cannot edit {old!r}")
        src = {**src, path: src[path].replace(old, new, 1)}
    return Filters.build_rust(out, src)


def answers(driver, cases, tmp, name):
    file = tmp / f"{name}.txt"
    file.write_text("\n\n".join(cases) + "\n\n")
    done = run([driver, file], tmp)
    lines = done.stdout.split("\n")[:-1]
    if done.returncode or len(lines) != len(cases):
        fail(f"{name}: {len(lines)} answers for {len(cases)} requests\n{done.stdout[-2000:]}")
    return lines


def check_published(up, src, driver, others, tmp):
    """The 19 other filters alone and all 22 together, in compiled Rust, on the random requests of checks/Filters.py."""
    with contextlib.redirect_stdout(io.StringIO()):
        topics = Filters.check_topics(src, read(ROOT / "Filters.lean"))
    _, switches = Filters.lean_program(tmp, read(ROOT / "Filters.lean"))
    made = Filters.Cases(src, topics, switches).build(Filters.source_orders(src), Filters.topic_groups(src, topics))
    alone = [(k, c) for k, c in made if k in others]
    whole = [c for k, c in made if k == "phoenixPre"]
    ran, removed = dict.fromkeys(others, 0), dict.fromkeys(others, 0)
    for (name, case), line in zip(alone, answers(driver, [c for _, c in alone], tmp, "alone")):
        on, kept, gone = parts(line)
        given = [x for _, x in rows_of(case).values()]
        if not in_order(kept, given) or sorted(kept + gone) != sorted(given):
            fail(f"{name} does not only leave posts out\n{case}\n{line}")
        ran[name] += on == "1"
        removed[name] += bool(gone)
    if weak := [n for n in others if ran[n] < 10 or removed[n] < 10]:
        fail(f"these filters hardly ran or removed anything: {weak}")
    names, busy, some, full = Filters.boxed(src[PIPELINE], "filters"), 0, 0, 0
    for case, line in zip(whole, answers(driver, whole, tmp, "whole")):
        on, kept, gone = parts(line)
        rows = rows_of(case)
        if case.split("\n")[0].split("\t")[1:] != names:
            fail("not the order of the constructor")
        if not in_order([x.split(".")[0] for x in kept], list(rows)) or len(kept) + len(gone) != len(rows) or repeated(rows, kept) != (0, 0):
            fail(f"after the 22 filters\n{case}\n{line}")
        busy += min(repeated(rows, rows)) > 0
        some += bool(kept)
        full += len(kept) > 1
    # checks/Filters.py wants a tenth of these requests to keep a post.
    if busy < 50 or some <= len(whole) // 10 or not full:
        fail(f"only {busy} of {len(whole)} requests had copies, {some} kept a post and {full} kept two")
    return len(alone), len(whole), busy, full


# --- Lean ---------------------------------------------------------------------------

# The parsed texts on the requests of `encode`, in the form that the program of checks/Filters.py prints.
CORE = r"""import EarlySelectionProof.Examples
namespace EarlySelectionProof.Check
open Bridge SelectorProof EarlySelectionProof.Examples

/-- The parsed `filter` for a name. -/
abbrev Table := FloatModel Float → String → Option (List (Arg Float) → Env Float → Res Float V)
def published : Table := filterOf
def types : List String := [SERVED]

def cell (line k : String) : Option String := ((line.splitOn "\t").drop 1).findSome? fun c => match c.splitOn "=" with
  | [a, b] => if a == k then some b else none
  | _ => none
def cells (line k : String) : List String := (((cell line k).getD "").splitOn ";").drop 1
def number (line k : String) : Option Nat := (cell line k).map String.toNat!
def flag (line k : String) : Option Bool := (cell line k).map (· == "true")

def row (line : String) : Row where
  id := (number line "id").getD 0
  repost := number line "retweetOf"
  reply := number line "replyTo"
  author := (number line "author").getD 0
  kind := {
    conversation_id := number line "conversation"
    in_network := flag line "inNetwork"
    served_type := (number line "served").map fun i => "ServedType::" ++ types[i]!
    ancestors := (cells line "ancestors").map String.toNat! }
  sources := cells line "sources"

/-- The value of a post, with its place as one more field at the end. No text reads that field. -/
def marked (line : String) (i : Nat) : V := match (row line).whole.enc with
  | .struct n fs => .struct n (fs ++ [("place", u64 i)])
  | v => v
def showPost (v : V) : String := (match fieldV "place" v with | some (.int _ n) => s!"#{n}" | _ => "?") ++ String.join ((sourcesOf v).map ("." ++ ·))
def showPosts (vs : List V) : String := " ".intercalate (vs.map showPost)

def answer (t : Table) (block : String) : String := match (block.splitOn "\n").filter (· != "") with
  | names :: q :: posts => Id.run do
    let c : Case := { rows := [], muted := (cells q "muted").map String.toInt!, allow := (flag q "p.EnablePhoenixOonReplies").getD false
                      rootOnly := (flag q "p.PhoenixOonRepliesRootOnly").getD false }
    let fm := c.outer.fm
    let mut kept := posts.zipIdx.map fun (p, i) => marked p i
    let mut gone : List V := []
    let mut on := ""
    for name in (names.splitOn "\t").drop 1 do
      let some f := t fm name | return s!"no {name}"
      match alwaysFn fm [.val me, .val c.query.enc] [] with
      | .ok (.bool true) _ => on := on ++ "1"
      | _ => return s!"{name} is not on"
      match f [.val me, .val c.query.enc, .val (.list kept)] [] with
      | .ok v _ => match pairOf v with
        | some (a, b) => kept := a; gone := gone ++ b
        | none => return s!"{name} gives something else"
      | .panic => return "panic"
      | .stuck w => return s!"stuck in {name}: {w}"
      | _ => return "other"
    return s!"{on}|{showPosts kept}|{showPosts gone}|-"
  | _ => "bad request"
def runAll (t : Table) (file : String) : IO Unit := do
  for block in (← IO.FS.readFile file).splitOn "\n\n" do
    if block != "" then IO.println (answer t block)
end EarlySelectionProof.Check
""".replace("SERVED", ", ".join(f'"{s}"' for s in Filters.SERVED))

# How the proof about an item is stated again: the definitions that read its text, those that call them, and the theorem. If a definition is stated again, the names in the
# others mean the copy.
DEDUP = 'def dedupFn (fm : FloatModel F) := callFn (pctx fm) "Self" Bridge.Src.deduplicate'
RETRIEVAL = 'def phoenixFn (fm : FloatModel F) := callFn { fm } "Self" Bridge.Src.isPhoenixHomeRetrieval'
LISTS = "variable (fm : FloatModel F) (fs : List (String × Val F)) (cs : List (Early F)) (s : Env F)"
PROOFS = {
    "dropDuplicatesFilter": (["dropFn"], LISTS, ("Filters", "drop_run")),
    "retweetDedupFilter": (["retweetFn"], LISTS, ("Filters", "retweet_run")),
    "deduplicate": ([DEDUP, "dropFn", "retweetFn"], "", ("Dedup", "deduplicate_run")),
    "oonRetweetReplyFilter": (["oonFn"], "", ("Filters", "oon_run")),
    "isPhoenixHomeRetrieval": ([RETRIEVAL, "oonFn"], "", ("Filters", "home_run")),
}
# Item, text, replacement. Each text occurs once in the item.
EDITS = [
    ("dropDuplicatesFilter", "candidate.tweet_id", "candidate.author_id"),
    ("retweetDedupFilter", "candidate.retweeted_tweet_id.unwrap_or(candidate.tweet_id)", "candidate.tweet_id"),
    ("deduplicate", "keep.push(false);", "keep.push(true);"),
    ("deduplicate", "                head[*entry.get()]\n                    .retrieval_sources\n                    .append(&mut tail[0].retrieval_sources);\n", ""),
    ("deduplicate", "keep.next().unwrap_or(true)", "!keep.next().unwrap_or(true)"),
    ("oonRetweetReplyFilter", "c.in_network == Some(false)", "c.in_network != Some(true)"),
    ("oonRetweetReplyFilter", "(is_reply && c.ancestors.is_empty())", "(is_retweet && c.ancestors.is_empty())"),
    ("oonRetweetReplyFilter", "!root_only ||", "root_only ||"),
    ("oonRetweetReplyFilter", "query.params.get(EnablePhoenixOonReplies)", "query.params.get(PhoenixOonRepliesRootOnly)"),
    ("oonRetweetReplyFilter", "&& is_phoenix_home_retrieval(c)", "&& !is_phoenix_home_retrieval(c)"),
    ("isPhoenixHomeRetrieval", " | pb::ServedType::ForYouPhoenixRetrievalCold", ""),
]
# Edits after which posts with one id, or with one original, must reach the end in some request.
LETS_COPIES_THROUGH = [0, 1, 2]
LINE = "            Box::new({}),\n"
# The constructor: originals compared before the network is looked at, and not compared at all.
ORDERS = [("".join(map(LINE.format, ["OONRetweetReplyFilter", "OONNsfwSimclustersFilter", "RetweetDeduplicationFilter"])),
           "".join(map(LINE.format, ["RetweetDeduplicationFilter", "OONRetweetReplyFilter", "OONNsfwSimclustersFilter"]))),
          (LINE.format("RetweetDeduplicationFilter"), "")]


def declaration(file, name):
    """The text of one definition or theorem, up to the next line that starts another."""
    m = re.search(rf"^(?:@\[rust\] )?(?:def|theorem) {re.escape(name)}\b.*\n(?:(?:[ \t].*)?\n)*", read(ROOT / f"EarlySelectionProof/{file}.lean"), re.M)
    if not m:
        fail(f"no {name} in {file}.lean")
    return m[0].rstrip()


def restated(up, k, item, old, new):
    """Two Lean files: the text with an edit and what reads it, and the theorem about that. `rust_item` does not let its own file unfold the text, so the theorem needs another file."""
    path, first = PLACE[item]
    text = Top.cut(read(up / path), first, path)
    if old and (text.count(old) != 1 or old == new):
        fail(f"cannot edit {old!r}")
    defs, scope, theorem = PROOFS[item]
    own = lambda t: t.replace(f"Bridge.Src.{item}", f"Own.{item}")
    head = ["set_option maxRecDepth 100000", "set_option linter.unusedVariables false", "set_option linter.unusedSimpArgs false", f"namespace EarlySelectionProof.Edit{k}", "open Bridge SelectorProof",
            "open PageProof (queryV)", "open FiveProof (Whole queryFields)", "variable {F : Type}"]
    tail = f"end EarlySelectionProof.Edit{k}"
    texts = ["import EarlyCheck", *head, "namespace Own", f'rust_item {item} r##"{text.replace(old, new) if old else text}"##', "end Own",
             *(own(d if " " in d else declaration("Filters", d)) for d in defs),
             "def table : Check.Table := fun fm n => if n = dropName then some (dropFn fm) else if n = oonName then some (oonFn fm) else if n = retweetName then some (retweetFn fm)",
             "  else Check.published fm n", tail]
    proofs = [f"import EarlyText{k}", *head, scope, own(declaration(*theorem)), tail]
    return "\n".join(texts) + "\n", "\n".join(proofs) + "\n"


def reordered(up, k, old, new):
    """The same for the constructor. Lean reads the names from the edited text."""
    text = PipelineWiring.upstream_items(up)["phoenixBuild"]
    if old and text.count(old) != 1:
        fail(f"cannot edit {old!r}")
    three = ", ".join(f'"{n}"' for n in THREE)
    texts = f"""import WiringProof.Published
set_option maxRecDepth 100000
namespace EarlySelectionProof.Order{k}
open WiringProof
wiring_item built r##"{text.replace(old, new) if old else text}"##
def names : List String := ((wire {{ phoenixText with build := built }}).map fun w => w.filters.map (·.type)).getD []
end EarlySelectionProof.Order{k}
"""
    proofs = f"""import EarlyOrder{k}
namespace EarlySelectionProof.Order{k}
theorem listed : names.filter (· ∈ [{three}]) = [{three}] ∧ names.length = 22 ∧ names.head? = some "{THREE[0]}" := by decide +kernel
end EarlySelectionProof.Order{k}
"""
    return texts, proofs


class Lean:
    """The modules that the texts need, compiled in a folder."""

    def __init__(self, tmp):
        self.tmp, self.lib = tmp, tmp / "lean"
        self.lib.mkdir()

    def compile(self, path, name, root):
        target = self.lib / f"{name.replace('.', '/')}.olean"
        target.parent.mkdir(parents=True, exist_ok=True)
        return run(["lean", "-R", root, "-DwarningAsError=true", "-o", target, path], root, timeout=900, LEAN_NUM_THREADS="1", LEAN_PATH=str(self.lib))

    def library(self, top):
        """Compile a module after what it imports, as many at the same time as there are workers. Returns how many there were."""
        needs = {}

        def visit(module):
            if module not in needs:
                needs[module] = Top.imports(ROOT / f"{module.replace('.', '/')}.lean")
                for m in needs[module]:
                    visit(m)

        visit(top)
        done, running = set(), {}
        with ThreadPoolExecutor(WORKERS) as pool:
            while len(done) < len(needs):
                for m in needs:
                    if m not in done and m not in running.values() and all(i in done for i in needs[m]):
                        running[pool.submit(self.compile, ROOT / f"{m.replace('.', '/')}.lean", m, ROOT)] = m
                for job in wait(running, return_when=FIRST_COMPLETED).done:
                    m = running.pop(job)
                    if job.result().returncode:
                        fail(f"{m} does not compile\n{job.result().stdout[:3000]}")
                    done.add(m)
        return len(done)

    def own(self, name, text):
        (self.tmp / f"{name}.lean").write_text(text)
        return self.compile(self.tmp / f"{name}.lean", name, self.tmp)

    def must(self, name, text, what):
        if (done := self.own(name, text)).returncode:
            fail(f"{what}\n{done.stdout[:3000]}")

    def ask(self, name, body):
        (self.tmp / f"{name}.lean").write_text(body)
        done = run(["lean", "--run", self.tmp / f"{name}.lean"], self.tmp, timeout=900, LEAN_NUM_THREADS="1", LEAN_PATH=str(self.lib))
        if done.returncode:
            fail(f"{name}\n{done.stdout[:3000]}")
        return done.stdout.split("\n")[:-1]


def agree(what, cases, said, real):
    if not len(said) == len(real) == len(cases):
        fail(f"{what}: {len(said)} answers in Lean and {len(real)} in Rust for {len(cases)} requests\n{said[:3]}")
    for case, a, b in zip(cases, said, real):
        if a != b:
            fail(f"{what}\n{case}\nLean {a}\nRust {b}")


def check_edit(lean, k, texts, edited, what):
    """The text must be read, and the theorem must hold for a copy of the published text and fail for an edited one."""
    name, (first, second) = texts
    lean.must(f"Early{name}{k}", first, f"{what}: this is no longer read, so it tests nothing")
    done = lean.own(f"EarlyProof{name}{k}", second)
    if edited and not done.returncode:
        fail(f"{what}: the proof still compiles")
    if edited and ": error" not in done.stdout:
        fail(f"{what}: Lean stopped without an error of the proof\n{done.stdout[:3000]}")
    if not edited and done.returncode:
        fail(f"{what}: the copy does not compile\n{done.stdout[:3000]}")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, clock = Path(sys.argv[1]).resolve(), time.monotonic()
    if problems := compare(up, ROOT) + StageRunner.compare(up, ROOT) + PipelineWiring.compare(up):
        fail("; ".join(problems))
    src = load(up)
    others, refused = check_others(up, src)
    items = [q for _, q, _, _ in EXAMPLES] + random_requests(400)
    cases = [encode(q) for q in items]
    with TemporaryDirectory(prefix="early-selection-") as folder, ThreadPoolExecutor(WORKERS) as pool, ThreadPoolExecutor(1) as lead:
        tmp = Path(folder).resolve()
        (tmp / "drift").mkdir()
        print(f"ok    {len(ITEMS)} items, the runner and the constructor match upstream, and {test_compare(up, tmp / 'drift')} altered copies do not. The texts of the other {len(others)} filters only split "
              f"their list or give it back, and {refused} altered ones are refused", flush=True)
        lean = Lean(tmp)
        compiled = lead.submit(lean.library, "EarlySelectionProof.Examples")
        driver = build(src, tmp / "published")
        alone, whole, busy, full = check_published(up, src, driver, others, tmp)
        print(f"ok    in compiled Rust each of the {len(others)} only leaves posts out, on {alone} requests. After all 22 no id and no original is there twice, on {whole} requests, of which {busy} "
              f"had both kinds of copies and {full} kept more than one post", flush=True)
        plain = answers(driver, cases, tmp, "cases")
        for (name, q, kept, removed), line in zip(EXAMPLES, plain):
            if ids(q, line) != (kept, removed):
                fail(f"{name}: Rust gives {ids(q, line)}")
        # `two_reposts` has the sources too: the kept posts have those of the removed ones.
        if parts(plain[2])[1:] != (["#0.0.2", "#1.1.3.4"], ["#3", "#2"]):
            fail(f"two_reposts: Rust gives {plain[2]}")
        for q, case, line in zip(items, cases, plain):
            if q["names"] == KNOWN and repeated(rows_of(case), parts(line)[1]) != (0, 0):
                fail(f"copies are left\n{case}\n{line}")
        print(f"ok    {len(EXAMPLES)} named requests give in Rust what the theorems say", flush=True)

        texts = []
        for item, old, new in EDITS:
            # An edit is made inside its item. A short text can occur elsewhere in the file.
            text = Top.cut(src[PLACE[item][0]], PLACE[item][1], PLACE[item][0])
            texts.append((PLACE[item][0], text, text.replace(old, new)))
        jobs = [pool.submit(build, src, tmp / f"edit{k}", edit) for k, edit in enumerate(texts)]
        changed, theirs = [], []
        for k, job in enumerate(jobs):
            theirs.append(answers(job.result(), cases, tmp, f"edit{k}"))
            changed.append(sum(a != b for a, b in zip(theirs[k], plain)))
            if not changed[k]:
                fail(f"this edit changes nothing in compiled Rust: {EDITS[k]}")
            left = [repeated(rows_of(c), parts(l)[1]) for q, c, l in zip(items, cases, theirs[k]) if q["names"] == KNOWN]
            if k in LETS_COPIES_THROUGH and not any(map(any, left)):
                fail(f"after this edit no copy is left in any request: {EDITS[k]}")
        # The program takes the names from the request, so another constructor is another list of names.
        lists, moved = [Filters.boxed(src[PIPELINE].replace(old, new), "filters") for old, new in ORDERS], []
        for k, names in enumerate(lists):
            again = [encode({**q, "names": [n for n in names if n in KNOWN]}) for q in items if q["names"] == KNOWN]
            lines = answers(driver, again, tmp, f"order{k}")
            old = [parts(l)[1:] for q, l in zip(items, plain) if q["names"] == KNOWN]
            moved.append((again, lines, sum(parts(a)[1:] != b for a, b in zip(lines, old))))
            if not moved[k][2]:
                fail(f"another constructor changes nothing: {names}")
        if not any(repeated(rows_of(c), parts(l)[1])[1] for c, l in zip(*moved[1][:2])):
            fail("without RetweetDeduplicationFilter no original is left twice")

        modules = compiled.result()
        lean.must("EarlyCheck", CORE, "the driver in Lean")
        main_ = 'import {}\ndef main : IO Unit := EarlySelectionProof.Check.runAll EarlySelectionProof.{} "{}.txt"\n'
        agree("the published texts", cases, lean.ask("Main", main_.format("EarlyCheck", "Check.published", "cases")), plain)
        for k, (again, lines, _) in enumerate(moved):
            agree(f"order {k}", again, lean.ask(f"MainOrder{k}", main_.format("EarlyCheck", "Check.published", f"order{k}")), lines)
        print(f"ok    {len(cases)} requests agree in compiled Rust and in Lean, with {modules} modules compiled: the kept and the removed posts and their retrieval sources", flush=True)

        def edit(k, item, old, new, real):
            what = f"{old!r} to {new!r} in {item}" if old else f"the text of {item}"
            check_edit(lean, k, ("Text", restated(up, k, item, old, new)), bool(old), what)
            agree(what, cases, lean.ask(f"MainEdit{k}", main_.format(f"EarlyText{k}", f"Edit{k}.table", "cases")), real)

        def order(k, old, new, names):
            what = "another constructor" if old else "the constructor"
            check_edit(lean, k, ("Order", reordered(up, k, old, new)), bool(old), what)
            if (got := lean.ask(f"MainList{k}", f"import EarlyOrder{k}\ndef main : IO Unit := EarlySelectionProof.Order{k}.names.forM IO.println\n")) != names:
                fail(f"{what}: Lean reads {got}")

        # A copy of each unedited text comes first.
        todo = [(item, "", "", plain) for item in PROOFS] + [(*e, real) for e, real in zip(EDITS, theirs)]
        jobs = [pool.submit(edit, k, *each) for k, each in enumerate(todo)]
        jobs += [pool.submit(order, k, *each) for k, each in enumerate([("", "", Filters.boxed(src[PIPELINE], "filters")), *((*o, names) for o, names in zip(ORDERS, lists))])]
        [job.result() for job in jobs]
        print(f"ok    {len(EDITS)} edits of the texts change what compiled Rust does, in {min(changed)} to {max(changed)} of {len(cases)} requests, and {len(ORDERS)} edits of the constructor in "
              f"{min(m[2] for m in moved)} to {max(m[2] for m in moved)} of {len(moved[0][0])}. Each breaks its proof, {len(PROOFS) + 1} copies of the unedited texts compile, and Lean gives what Rust gives", flush=True)
    print(f"PASS in {time.monotonic() - clock:.0f} s")


if __name__ == "__main__":
    main()
