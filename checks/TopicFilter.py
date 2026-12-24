#!/usr/bin/env python3
"""Check TopicFilter.lean against an upstream checkout.

    python3 -B checks/TopicFilter.py /path/to/x-algorithm [--text]

1. The five texts of TopicFilterProof/Source.lean must equal upstream byte for byte. `enable` and `filter` must be all of `impl Filter<..> for TopicIdsFilter`. Altered
   copies must fail.
2. Upstream's filter is compiled unmodified by checks/Filters.py, with its stand-ins for crates that are not published. On requests with and without topics and excluded
   topics, and posts whose filtered labels are absent, empty or available, Lean must give the same answer for `enable` and the same two lists in the same order. Lean runs
   the text with `Bridge.eval`, with and without a receiver for the metric, and also computes the specification `outcome`. The counts per kind of request and of labels
   must show what the theorems say about absent and empty labels.
3. Eleven edited texts are compiled as well. Each must change the answer to a named request as stated, and Lean must give what the edited Rust gives.

`--text` stops after step 1, which needs neither Lean nor Rust. Otherwise lean and rustc must be on PATH. Work happens in a temporary folder.
The proofs are not compiled here. VerifyAll.py does that.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Filters

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "TopicFilterProof/Source.lean"
FILTER = "home-mixer/filters/topic_ids_filter.rs"
QUERY = "home-mixer/models/query.rs"
MOD = "home-mixer/filters/mod.rs"
HEAD = "impl Filter<ScoredPostsQuery, PostCandidate> for TopicIdsFilter {\n"
METRIC = 'const EXCLUDED_TOPIC_METRIC: &str = "TopicIdsFilter.excluded_topic_id";\n'
NAMES = [(QUERY, "isTopicRequest", "pub fn is_topic_request("), (QUERY, "isBulkTopicRequest", "pub fn is_bulk_topic_request("),
         (QUERY, "hasExcludedTopics", "pub fn has_excluded_topics("), (FILTER, "enable", "fn enable("), (FILTER, "filter", "fn filter(\n")]
ENTRY = re.compile(r'^topic_item (\w+) r##"(.*?)"##$', re.M | re.S)
WORKERS = 4


def fail(message):
    raise SystemExit(f"FAILED: {message}")


def run(args, cwd, **env):
    return subprocess.run([str(a) for a in args], cwd=cwd, env={**os.environ, **env}, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=850)


# --- 1. the texts -------------------------------------------------------------------

def compare(source, files):
    """What is wrong with the texts in Lean, given the two upstream files."""
    found = ENTRY.findall(source)
    if [n for n, _ in found] != [n for _, n, _ in NAMES] or source.count("topic_item ") != len(NAMES):
        return ["other names than expected"]
    text = dict(found)
    wrong = []
    for path, name, head in NAMES:
        if not text[name].startswith(head) or files[path].count(text[name]) != 1:
            wrong.append(f"{name} is not in {path} once")
    if files[FILTER].count(HEAD + f"    {text['enable']}\n\n    {text['filter']}\n}}\n") != 1:
        wrong.append("the two functions are not the whole block")
    if files[FILTER].count(METRIC) != 1 or '"TopicIdsFilter.excluded_topic_id"' not in (ROOT / "TopicFilterProof/Context.lean").read_text():
        wrong.append("the constant differs")
    return wrong


def check_text(files):
    source = SOURCE.read_text()
    if wrong := compare(source, files):
        fail("; ".join(wrong))
    text = dict(ENTRY.findall(source))
    missed = []
    altered = 0
    for path, name, _ in NAMES:
        # One character upstream, one character in Lean, the text twice, and the text left out in Lean.
        at = files[path].index(text[name]) + len(text[name]) // 2
        half = source.index(text[name]) + len(text[name]) // 2
        entry = f'topic_item {name} r##"{text[name]}"##\n'
        for kind, s, f in [("changed upstream", source, files[path][:at] + "~" + files[path][at + 1:]), ("changed in Lean", source[:half] + "~" + source[half + 1:], files[path]),
                           ("twice upstream", source, files[path] + text[name]), ("missing in Lean", source.replace(entry, ""), files[path])]:
            altered += 1
            if not compare(s, {**files, path: f}):
                missed.append(f"{name} {kind}")
    more = files[FILTER].replace(HEAD, HEAD + "    fn name(&self) -> &'static str {\n        \"other\"\n    }\n\n")
    altered += 1
    if not compare(source, {**files, FILTER: more}):
        missed.append("a third function in the block")
    if missed:
        fail(f"these altered copies pass: {missed}")
    return text, altered


# --- the requests -------------------------------------------------------------------

def cell(key, values):
    """A list as checks/Filters.py writes it. `None` leaves it out, and an empty list is not left out."""
    return "" if values is None else f"\t{key}={''.join(f';{v}' for v in values)}"


def case(topics, excluded, posts):
    rows = ["post\tTopicIdsFilter", "q\thasSequence=true" + cell("topics", topics) + cell("excludedTopics", excluded)]
    return "\n".join(rows + [f"c\tid={i}\ttext=#{i}{cell('topics', a)}{cell('rawTopics', b)}" for i, (a, b) in enumerate(posts, 1)])


def constants(text):
    return {k: int(v) for k, v in re.findall(r"const (\w+): i64 = (\d+);", text.split("#[cfg(test)]")[0])}


def named(k):
    """Requests with the answer that the unmodified filter must give: whether it is on, what it keeps and what it removes."""
    seven, six = list(range(1, 8)), list(range(1, 7))
    return {
        "standard, absent, empty and available": (case([], [], [(None, None), ([], None), ([42], None)]), "0|#1 #2 #3|"),
        "one topic, absent and empty with a matching unfiltered label": (case([42], [], [(None, [42]), ([], [42])]), "1||#1 #2"),
        "one topic, available": (case([42], [], [([42], None)]), "1|#1|"),
        "one topic, another label": (case([42], [], [([44], None)]), "1||#1"),
        "one topic, unfiltered label without the supertopic": (case([42], [], [([99], [42])]), "1||#1"),
        "the supertopic with and without the unfiltered label": (case([k["XAI_POP"]], [], [([k["XAI_MUSIC"]], [k["XAI_POP"]]), ([k["XAI_MUSIC"]], None)]), "1|#1|#2"),
        "six topics, absent": (case(six, [], [(None, None)]), "1||#1"),
        "seven topics, absent": (case(seven, [], [(None, None)]), "1|#1|"),
        "seven topics, empty": (case(seven, [], [([], None)]), "1|#1|"),
        "seven topics, one label that is not published": (case(seven, [], [([k["XAI_POLITICS"], 99], None)]), "1|#1|"),
        "seven topics, only a published label that was not asked for": (case(seven, [], [([k["XAI_POLITICS"]], None)]), "1||#1"),
        "excluded topic, absent": (case([], [43], [(None, None)]), "1||#1"),
        "excluded topic, empty": (case([], [43], [([], None)]), "1||#1"),
        "excluded topic, available": (case([], [43], [([42], None), ([42, 43], None)]), "1|#1|#2"),
        "excluded umbrella topic as a label": (case([], [k["SPORTS"]], [([k["SPORTS"]], None), ([k["XAI_NBA"]], None)]), "1||#1 #2"),
        "seven topics and an excluded one, absent": (case(seven, [43], [(None, None)]), "1||#1"),
        "one topic and an excluded one, removed out of order": (case([42], [43], [([42, 43], None), ([44], None), ([42], None)]), "1|#3|#2 #1"),
    }


KINDS = {"standard": 12, "one to six topics": 90, "more than six topics": 60, "excluded topics": 60, "one to six and excluded": 40, "more than six and excluded": 30}


def drawn(k):
    """Random requests by kind, with their posts. The same ones every time."""
    r = random.Random(20261224)
    pool = [*k.values(), 42, 43, 44, 99]
    pairs = [("XAI_POP", "XAI_MUSIC"), ("XAI_AI", "XAI_TECHNOLOGY"), ("XAI_NBA", "XAI_BASKETBALL"), ("XAI_CATS", "XAI_PETS")]
    out = []
    for kind, count in KINDS.items():
        for _ in range(count):
            asked = r.sample(pool, r.randint(1, 6)) if "one to six" in kind else r.sample(pool, r.randint(7, 9)) if "more than six" in kind else []
            pair = [k[n] for n in r.choice(pairs)]
            if "one to six" in kind and r.random() < .5:
                asked = asked[:5] + [pair[0]]
            excluded = r.sample(pool, r.randint(1, 3)) if "excluded" in kind else []
            near = [*asked, *asked, *excluded, *pair, *r.sample(pool, 4)]
            some = lambda absent, empty: None if (x := r.random()) < absent else [] if x < absent + empty else r.sample(near, r.randint(1, 3))
            posts = [(some(.2, .2), some(.3, .1)) for _ in range(7)]
            out.append((kind, posts, case(asked, excluded, posts)))
    return out


# --- 2. Rust and Lean ---------------------------------------------------------------

DRIVER = r"""
import TopicFilterProof.Tables
namespace TopicFilter.Driver
open Bridge

/-- No floating-point number occurs in these texts. -/
def fm : FloatModel Unit where
  lit _ _ := ()
  add _ _ := ()
  sub _ _ := ()
  mul _ _ := ()
  div _ _ := ()
  neg _ := ()
  lt _ _ := false
  le _ _ := false
  eq _ _ := false
  max _ _ := ()
  min _ _ := ()
  powf _ _ := ()
  finite _ := false
  nan _ := false
  negInf := ()
  ofInt _ := ()
  total _ _ := .eq
  sum0 := ()

abbrev Row := List (String × String)
def row (line : String) : Row := ((line.splitOn "\t").drop 1).map fun f => match f.splitOn "=" with
  | k :: v => (k, "=".intercalate v)
  | [] => ("", "")
def ints (r : Row) (k : String) : Option (List Int) := (r.lookup k).map fun s => ((s.splitOn ";").drop 1).map String.toInt!
def readPost (r : Row) : Post Unit := { filtered := ints r "topics", unfiltered := ints r "rawTopics", rest := [("tweet_text", .str ((r.lookup "text").getD "?"))] }
def readAsk (r : Row) : Ask Unit := { topics := (ints r "topics").getD [], excluded := (ints r "excludedTopics").getD [] }

def tag : Val Unit → String
  | .struct _ fs => match Bridge.assoc "tweet_text" fs with
    | .some (.str s) => s
    | _ => "?"
  | _ => "?"
def tags : Val Unit → String
  | .list vs => " ".intercalate (vs.map tag)
  | _ => "?"
def line (on : Option (Val Unit)) (cs : List (Post Unit)) (result : Unit → Option (Val Unit)) : String := match on with
  | .some (.bool false) => s!"0|{tags (postsV cs)}|"
  | .some (.bool true) => match result () with
    | .some (.struct "FilterResult" [("kept", a), ("removed", b)]) => s!"1|{tags a}|{tags b}"
    | _ => "filter is stuck"
  | _ => "enable is stuck"

def answer (e f : Rs) (text : String) : String := match text.splitOn "\n" with
  | _ :: q :: posts =>
    let q := readAsk (row q)
    let cs := posts.map fun p => readPost (row p)
    let byText := fun stats => line (runEnable fm published stats e q) cs fun _ => runFilter fm published stats f q cs
    let spec := line (.some (.bool (!q.topics.isEmpty || !q.excluded.isEmpty))) cs fun _ => .some (resultV (outcome published q cs))
    "\t".intercalate [byText true, byText false, spec]
  | _ => "no request"

/-- The requests, the texts of `enable` and `filter`, and whether they have to be those of `Source.lean`. -/
def main (args : List String) : IO Unit := do
  let [cases, enable, filter, same] := args | throw (IO.userError "four arguments")
  let .some e := TopicFilter.parseItem (← IO.FS.readFile enable) | throw (IO.userError "enable is outside the fragment")
  let .some f := TopicFilter.parseItem (← IO.FS.readFile filter) | throw (IO.userError "filter is outside the fragment")
  if same == "same" && !(e == Src.enable && f == Src.filter) then throw (IO.userError "not the trees of Source.lean")
  for c in ((← IO.FS.readFile cases).splitOn "\n\n").filter (· != "") do
    IO.println (answer e f c)
end TopicFilter.Driver
def main (args : List String) : IO Unit := TopicFilter.Driver.main args
"""


def closure(module, seen):
    """`module` and what it imports from this repository, imports first."""
    file = ROOT / f"{module.replace('.', '/')}.lean"
    if module not in seen and file.exists():
        for name in re.findall(r"^import ([\w.]+)$", file.read_text(), re.M):
            closure(name, seen)
        seen.append(module)
    return seen


def compile_lean(tmp):
    lib = tmp / "lib"

    def build(module):
        name = module.replace(".", "/")
        target = lib / f"{name}.olean"
        target.parent.mkdir(parents=True, exist_ok=True)
        done = run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", target, ROOT / f"{name}.lean"], ROOT, LEAN_PATH=str(lib))
        if done.returncode:
            fail(f"{module} does not compile\n{done.stdout[:3000]}")

    order = closure("TopicFilterProof.Tables", [])
    # Filters.lean is long and imports nothing from here.
    with ThreadPoolExecutor(2) as pool:
        long = pool.submit(build, "Filters")
        for module in order[:-1]:
            if module != "Filters":
                build(module)
        long.result()
    build(order[-1])
    (tmp / "Main.lean").write_text(DRIVER)
    return lib


def by_lean(tmp, lib, name, texts, cases, same):
    """What Lean gives for each request, without the part that must not matter."""
    folder = tmp / f"lean-{name}"
    folder.mkdir()
    for own in ("enable", "filter"):
        (folder / own).write_bytes(texts[own].encode())

    def part(i):
        some = cases[i::WORKERS]
        if not some:
            return []
        (folder / f"cases{i}").write_text("\n\n".join(some))
        done = run(["lean", "--run", tmp / "Main.lean", folder / f"cases{i}", folder / "enable", folder / "filter", "same" if same else "edited"], tmp, LEAN_PATH=str(lib))
        lines = done.stdout.split("\n")[:-1]
        if done.returncode or len(lines) != len(some):
            fail(f"{name}: Lean gives {len(lines)} answers for {len(some)} requests\n{done.stdout[-2000:]}")
        return lines

    with ThreadPoolExecutor(WORKERS) as pool:
        parts = list(pool.map(part, range(WORKERS)))
    out = [parts[i % WORKERS][i // WORKERS].split("\t") for i in range(len(cases))]
    for c, cells in zip(cases, out):
        if len(cells) != 3 or cells[0] != cells[1] or same and cells[0] != cells[2]:
            fail(f"{name}: the runs with and without a receiver, or the specification, differ\n{c}\n{cells}")
    return [cells[0] for cells in out]


def load(up):
    """The files that checks/Filters.py compiles, with their pinned digests."""
    src = {}
    for path, digest in Filters.DIGESTS.items():
        data = (up / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            fail(f"unexpected source for {path}")
        src[path] = data.decode()
    return src


def once(text, old, new):
    if text.count(old) != 1:
        fail(f"an edit does not fit: {old!r} occurs {text.count(old)} times")
    return text.replace(old, new)


GUARD = "Some(candidate_topics) if !candidate_topics.is_empty() => {\n"
# Name, old text, new text, the request that shows it, and the answer of the edited filter to it.
EDITS = [
    ("bulk removes missing labels", "_ => true,", "_ => false,", "seven topics, absent", "1||#1"),
    ("bulk reads empty labels", GUARD + "                                !candidate_topics.iter().all", "Some(candidate_topics) => {\n                                !candidate_topics.iter().all",
     "seven topics, empty", "1||#1"),
    ("bulk needs every label", ".all(|tid| excluded.contains(tid))", ".any(|tid| excluded.contains(tid))", "seven topics, one label that is not published", "1||#1"),
    ("a sixth topic is bulk", "if query.is_bulk_topic_request() {", "if query.topic_ids.len() > 5 {", "six topics, absent", "1|#1|"),
    ("ordinary drops a direct match", "return true;", "return false;", "one topic, available", "1||#1"),
    ("ordinary takes an unfiltered label alone", "unf_has_topic && exp_has_supertopic", "unf_has_topic || exp_has_supertopic", "one topic, unfiltered label without the supertopic", "1|#1|"),
    ("exclusion keeps missing labels", "_ => false,", "_ => true,", "excluded topic, absent", "1|#1|"),
    ("exclusion reads empty labels", None, None, "excluded topic, empty", "1|#1|"),
    ("exclusion forgets the topic itself", "excluded_expanded.extend(&excluded_ids);", "", "excluded umbrella topic as a label", "1|#1|#2"),
    ("removed in the other order", "removed.extend(new_removed);", "let mut turned = new_removed;\n            turned.extend(removed);\n            removed = turned;",
     "one topic and an excluded one, removed out of order", "1|#3|#1 #2"),
    ("off without excluded topics", "query.is_topic_request() || query.has_excluded_topics()", "query.is_topic_request() && query.has_excluded_topics()", "one topic, another label", "0|#1|"),
]


def edit(texts, old, new):
    """The two texts after one edit."""
    if old is None:
        # The second of the two guards.
        at = texts["filter"].rindex(" if !candidate_topics.is_empty()")
        rest = texts["filter"][at:].removeprefix(" if !candidate_topics.is_empty()")
        return {**texts, "filter": texts["filter"][:at] + rest}
    own = "enable" if old in texts["enable"] else "filter"
    return {**texts, own: once(texts[own], old, new)}


def with_edits(src, texts):
    """The sources with one more filter file for each edit, and the texts of each."""
    out, made = dict(src), []
    for i, (_, old, new, _, _) in enumerate(EDITS):
        changed = edit(texts, old, new)
        file = src[FILTER]
        for own in ("enable", "filter"):
            file = once(file, texts[own], changed[own])
        file = once(file, "pub struct TopicIdsFilter;", f"pub struct TopicIdsFilterV{i};")
        out[f"home-mixer/filters/topic_v{i}.rs"] = once(file, "for TopicIdsFilter {", f"for TopicIdsFilterV{i} {{")
        made.append(changed)
    out[MOD] += "".join(f"pub mod topic_v{i};\n" for i in range(len(EDITS)))
    return out, made


def by_rust(binary, tmp, name, own, cases):
    file = tmp / f"{name}.txt"
    file.write_text("\n\n".join(c.replace("post\tTopicIdsFilter\n", f"post\t{own}\n", 1) for c in cases) + "\n\n")
    done = run([binary, file], tmp)
    lines = done.stdout.split("\n")[:-1]
    if done.returncode or len(lines) != len(cases) or not all(line.endswith("|-") for line in lines):
        fail(f"{name}: Rust gives {len(lines)} answers for {len(cases)} requests\n{done.stdout[-2000:]}")
    return [line.removesuffix("|-") for line in lines]


def tally(some, answers):
    """How many posts were kept and removed, by kind of request and state of the filtered labels."""
    seen = Counter()
    turned = 0
    for (kind, posts, _), line in zip(some, answers):
        _, kept, gone = line.split("|")
        order = [int(t[1:]) for t in gone.split()]
        turned += order != sorted(order)
        for tag in kept.split() + gone.split():
            labels = posts[int(tag[1:]) - 1][0]
            seen[kind, "absent" if labels is None else "available" if labels else "empty", "kept" if tag in kept.split() else "removed"] += 1
    for kind in KINDS:
        stays = kind in ("standard", "more than six topics")
        for state in ("absent", "empty"):
            if not seen[kind, state, "kept" if stays else "removed"] or seen[kind, state, "removed" if stays else "kept"]:
                fail(f"posts with {state} labels, {kind}: {seen[kind, state, 'kept']} kept and {seen[kind, state, 'removed']} removed")
        if not seen[kind, "available", "kept"] or bool(seen[kind, "available", "removed"]) == (kind == "standard"):
            fail(f"posts with labels, {kind}: {seen[kind, 'available', 'kept']} kept and {seen[kind, 'available', 'removed']} removed")
    if not turned:
        fail("no request removes posts out of order")
    return seen, turned


def differ(name, cases, rust, lean):
    for c, a, b in zip(cases, rust, lean):
        if a != b:
            fail(f"{name}\n{c}\nRust {a}\nLean {b}")


def main():
    if not 2 <= len(sys.argv) <= 3 or sys.argv[2:] not in ([], ["--text"]):
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    src = load(up)
    texts, altered = check_text({p: src[p] for p in (FILTER, QUERY)})
    print(f"ok    5 texts match upstream, and {altered} altered copies do not", flush=True)
    more, edited = with_edits(src, texts)
    if sys.argv[2:]:
        print("PASS for the texts only. Lean and Rust did not run")
        return
    k = constants(src[FILTER])
    fixed, some = named(k), drawn(k)
    cases = [c for c, _ in fixed.values()] + [c for _, _, c in some]
    with TemporaryDirectory(prefix="topic-filter-") as folder:
        tmp = Path(folder).resolve()
        with ThreadPoolExecutor(2) as pool:
            rust, lean = pool.submit(Filters.build_rust, tmp, more), pool.submit(compile_lean, tmp)
            binary, lib = rust.result(), lean.result()

        theirs = by_rust(binary, tmp, "published", "TopicIdsFilter", cases)
        for (name, (c, expected)), line in zip(fixed.items(), theirs):
            if line != expected:
                fail(f"{name}: Rust gives {line} and not {expected}\n{c}")
        differ("published", cases, theirs, by_lean(tmp, lib, "published", texts, cases, True))
        seen, turned = tally(some, theirs[len(fixed):])
        print(f"ok    compiled Rust, the text run in Lean and the specification agree on {len(cases)} requests, in order. {turned} of the random ones remove posts out of order", flush=True)
        for kind in KINDS:
            print(f"      {kind}: " + ", ".join(f"{s} {seen[kind, s, 'kept']} kept {seen[kind, s, 'removed']} removed" for s in ("absent", "empty", "available")), flush=True)

        # A few random requests of each kind beside the named ones.
        few = [c for c, _ in fixed.values()] + [c for i, (_, _, c) in enumerate(some) if i % 20 == 0]
        before = dict(zip(cases, theirs))
        for i, ((name, _, _, shown, expected), changed) in enumerate(zip(EDITS, edited)):
            now = by_rust(binary, tmp, f"edited{i}", f"TopicIdsFilterV{i}", few)
            at = few.index(fixed[shown][0])
            if now[at] != expected or now[at] == before[few[at]]:
                fail(f"{name}: the edited Rust gives {now[at]} for {shown!r}, not {expected}")
            differ(name, few, now, by_lean(tmp, lib, f"edited{i}", changed, few, False))
            print(f"ok    {name}: {sum(a != before[c] for c, a in zip(few, now))} of {len(few)} answers change, and Lean gives the same ones", flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
