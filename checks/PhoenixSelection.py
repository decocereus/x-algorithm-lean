#!/usr/bin/env python3
"""Check PhoenixSelection.lean against an upstream checkout.

    python3 -B checks/PhoenixSelection.py /path/to/x-algorithm

1. The texts that the two halves embed must equal upstream, by the comparisons of checks/EarlySelection.py, PartitionFilters.py and LateSelection.py. The names in
   PhoenixSelectionProof/Stack.lean must be those that the constructor lists, in its order, and all 27 must be different. The 50 places and the 35 posts must be upstream's.
   `execute_stages` must call the stages in the order of `Steps` and hand the list of each to the next.
2. The statement of `request_to_response` must speak about one run and one set of components, and must assume exactly what is written in ASSUMED below. A new assumption, for example
   that ids are different, needs a change here.
3. A small copy of the pipeline in Python, for lists of posts, runs the two requests of PhoenixSelectionProof/Cases.lean and must give what the Lean theorems say.
4. Altered copies of the files must fail in 1 and 2, and altered pipelines must give other lists in 3.

This needs neither Lean nor Rust, and it proves nothing. The proofs are compiled by VerifyAll.py. No whole request is compared with compiled Rust here.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import EarlySelection
import Filters
import LateSelection
import PartitionFilters

ROOT = Path(__file__).resolve().parent.parent
PIPELINE = "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"
RUNNER = "candidate-pipeline/candidate_pipeline.rs"
CONFIG = "home-mixer/params/config.rs"
TOP = "PhoenixSelection.lean"
STACK, REQUEST, CASES = (f"PhoenixSelectionProof/{n}.lean" for n in ("Stack", "Request", "Cases"))


def fail(message):
    raise SystemExit(f"FAIL  {message}")


def read(path):
    return path.read_text(encoding="utf-8")


def squash(text):
    return re.sub(r"\s+", " ", text).strip()


def bare(text):
    """Lean without comments. These files have no string with a comment sign in it."""
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))


# --- 1. Upstream ------------------------------------------------------------------

# Each stage of `execute_stages` with the list that it gets and the one that it gives. The spaces are squashed.
STAGES = [
    "let hydrated_candidates = self.hydrate(&hydrated_query, candidates).await;",
    "let (kept_candidates, mut filtered_candidates) = self.filter(&hydrated_query, hydrated_candidates);",
    "let scored_candidates = self.score(&hydrated_query, kept_candidates).await;",
    "let SelectResult { selected: selected_candidates, non_selected: mut non_selected_candidates, } = self.select(&hydrated_query, scored_candidates);",
    "let post_selection_hydrated_candidates = self .hydrate_post_selection(&hydrated_query, selected_candidates) .await;",
    "let (mut final_candidates, post_selection_filtered_candidates) = self.filter_post_selection(&hydrated_query, post_selection_hydrated_candidates);",
    "let truncated_candidates = final_candidates.split_off( self.result_size_for(&hydrated_query) .min(final_candidates.len()), );",
]


def lean_names(text, name):
    found = re.findall(rf"^def {name} : List String := \[(.*?)\]$", text, re.M | re.S)
    return re.findall(r'"(\w+)"', found[0]) if len(found) == 1 else []


def upstream_problems(up, root):
    problems = []
    try:
        early, late = (Filters.boxed(read(up / PIPELINE), n) for n in ("filters", "post_selection_filters"))
    except SystemExit as e:
        return [f"the constructor's lists: {e}"]
    stack = bare(read(root / STACK))
    for name, listed, count in (("earlyNames", early, 22), ("lateNames", late, 5)):
        if lean_names(stack, name) != listed or len(listed) != count:
            problems.append(f"{name} is not what the constructor lists")
    if len(set(early + late)) != len(early + late):
        problems.append("two filters have one name")
    config = read(up / CONFIG)
    for name, value in (("TOP_K_CANDIDATES_TO_SELECT", 50), ("RESULT_SIZE", 35)):
        if re.findall(rf"^pub const {name}: usize = (.*);$", config, re.M) != [str(value)]:
            problems.append(f"{name} is not {value}")
    runner = squash(read(up / RUNNER).split("async fn execute_stages")[-1].split("fn components")[0])
    places = [runner.find(s) for s in STAGES]
    if -1 in places or places != sorted(places) or any(runner.count(s) != 1 for s in STAGES):
        problems.append("execute_stages hands other lists from stage to stage")
    return problems


def peers(up):
    """The texts that the two halves embed. Their own checks alter them."""
    return [f"{m.__name__}: {p}" for m in (EarlySelection, PartitionFilters, LateSelection) for p in m.compare(up, ROOT)]


# --- 2. The statement -------------------------------------------------------------

LIVE = "(X.live b past (stack X.fm wrap inner w P meters L))"
# Every assumption of the theorem, in its order: about the components and the run, about the hydrated posts, and about the selected ones after the late hydrators.
ASSUMED = [
    [f"o : WiringProof.Conditioned on {LIVE} G query part", "selects : ∀ q, on phoenix.selector q = true", "sorts : (phoenix.crew query part sched dropped).Sorts",
     "texts : ∀ h q, Published (on · q) (part h)",
     f"done : StageProof.run (RunnerProof.composed (phoenix.leaves flag {LIVE}) (phoenix.fetches G) (phoenix.crew query part sched dropped)) "
     "StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t"],
    ["hydrated = ws₀.map Whole.enc", "(∀ w ∈ ws₀, Typed w)", "Replies q₂.req.base.params allow rootOnly", "Fits X q₂ k l ids carousel ws₀.length",
     "RankSetting X.A q₂ (ws₀.map Whole.full) s kn", 'assoc "EnableRanking" q₂.req.base.params = some (.bool sw)', "(∀ w ∈ ws₀, w.post.marks.attached = none)"],
    ["post = hs.map Late.enc", "Asks (queryFields q₂) q₂.req.base.params (wanted q₂ k l ids) noVideos tune cell", "Picks P (queryFields q₂) tune pick",
     "R = rules P (queryFields q₂) (wanted q₂ k l ids) noVideos tune pick"],
]
# What is said to exist: the lists of the run, once, and the posts behind them.
EXISTS = ["q₂ hydrated kept removed scored sel post gone retrieved filtered", "ws first second third final order"]
# What it says of them.
SAYS = ["Steps " + LIVE + " on G query part q₀ h t q₂ hydrated kept removed scored sel post gone",
        "v = StageProof.ResponseV { query := q₂, retrieved, filtered, selected := gone.1.take 35, nonSelected := sel.2 ++ gone.1.drop 35 }",
        "kept = ws.map Whole.enc", "Settled ws₀ ws", "Passed X q₂ k l s sw ws first second third final", "scored = final.map Whole.enc", "Selected X (wanted q₂ k l ids) final order",
        "Answered X.fm R carousel ws₀ ws final order hs", "gone = both (R.after X.fm hs)"]
FIELDS = ["places", "length", "nothing_lost", "source", "ids", "originals", "conversations", "after_fifty", "filtered", "carousel_only"]


def split(text, sign):
    """The parts between the signs that are in no bracket."""
    out, depth, start, i = [], 0, 0, 0
    while i < len(text):
        depth += (text[i] in "([{⟨") - (text[i] in ")]}⟩")
        if depth == 0 and text.startswith(sign, i):
            out.append(text[start:i].strip())
            i += len(sign)
            start = i
        else:
            i += 1
    return out + [text[start:].strip()]


def binders(text):
    """The arguments in round brackets before the colon of the statement, and the statement."""
    out, i = [], 0
    while text[i] != ":":
        if text[i] in "({[":
            depth, j = 0, i
            while True:
                depth += (text[j] in "([{⟨") - (text[j] in ")]}⟩")
                j += 1
                if depth == 0:
                    break
            if text[i] != "{":
                out.append(text[i + 1:j - 1].strip())
            i = j
        else:
            i += 1
    return out, text[i + 1:].strip()


def statement(text, name):
    found = re.findall(rf"^theorem {name} (.*?) := (?:by$|PhoenixSelectionProof\.in_request o selects sorts texts done$)", bare(text), re.M | re.S)
    return squash(found[0]) if len(found) == 1 else None


def statement_problems(root):
    top, inner = statement(read(root / TOP), "request_to_response"), statement(read(root / REQUEST), "in_request")
    if not top or top != inner:
        return ["the public statement is not that of the proof"]
    problems = []
    args, body = binders(top)
    if args != ASSUMED[0]:
        problems.append("other assumptions about the run")
    if top.count("StageProof.run ") != 1:
        problems.append("not one run")
    if [squash(x) for x in re.findall(r"∃ ([^,∃∀]*?),", body)] != EXISTS:
        problems.append("other lists are said to exist")
    arrows = []
    for start, stop in ((r"∀ \(ws₀ : List \(Whole F\)\) \(allow rootOnly : Bool\) k l ids carousel s kn sw, ", " → ∃ ws "), (r"∀ \(hs : List \(Late F\)\) noVideos tune cell pick R, ", " → Answered ")):
        parts = re.split(start, body)
        arrows.append(split(parts[1].split(stop)[0], "→") if len(parts) == 2 and stop in parts[1] else [])
    if arrows != ASSUMED[1:] or body.count("→") != len(ASSUMED[1]) + len(ASSUMED[2]):
        problems.append("other assumptions about the posts")
    for says in SAYS:
        if body.count(says) != 1:
            problems.append(f"it does not say once: {says}")
    fields = re.search(r"structure Answered .*? where\n(.*?)\n\n", bare(read(root / "PhoenixSelectionProof/Places.lean")), re.S)
    if not fields or re.findall(r"^  (\w+) :", fields[1], re.M) != FIELDS:
        problems.append("Answered has other fields")
    stack = squash(bare(read(root / STACK)))
    for text in ("earlyLeaves fm wrap (partitionLeaves inner w (lateLeaves fm P meters L))", "theorem names_apart : (earlyNames ++ lateNames).Nodup ∧ ∀ t ∈ lateNames, t ∉ earlyNames :=",
                 "phoenix.filters.map (·.type) = earlyNames ∧ phoenix.postFilters.map (·.type) = lateNames :="):
        if stack.count(text) != 1:
            problems.append(f"Stack.lean does not have {text!r} once")
    for path in [root / TOP, *sorted((root / "PhoenixSelectionProof").glob("*.lean"))]:
        text = bare(read(path))
        if bad := re.findall(r"\b(sorry|admit|native_decide|unsafe|axiom|opaque|partial|implemented_by|extern|csimp)\b|linter\.|debug\.|warningAsError|autoImplicit", text):
            problems.append(f"{path.name} uses {bad}")
        if re.search(r"^\s*\w+_items?\s+\w+", text, re.M):
            problems.append(f"{path.name} embeds text")
    return problems


# --- 3. The two requests ----------------------------------------------------------

EARLY = ["duplicates", "network", "reposts", "graph"]


def rows_of(text):
    """The posts of `copies`, and the muted authors."""
    body = re.search(r"^def copies : Case where\n  muted := \[([\d, ]*)\]\n  rows := \[(.*?)\]\n\n", text, re.M | re.S)
    rows = []
    for row in re.findall(r"\{(.*?)\}", body[2]):
        r = {"id": 0, "score": None, "repost": None, "author": 1, "network": None, "hide": False}
        for item in row.split(","):
            key, value = (x.strip() for x in item.split(":="))
            if key not in r:
                fail(f"the row {row} has {key}")
            r[key] = {"true": True, "false": False}.get(value.removeprefix("some "), None) if key in ("network", "hide") else int(value.removeprefix("some "))
        rows.append(r)
    return rows, [int(x) for x in body[1].split(",")]


def swapped(l):
    return [l[1], l[0]] + swapped(l[2:]) if len(l) > 1 else l


HIDDEN = [2 * (n + 1) for n in range(19)]
DISTINCT = "rows := swapped ((List.range 51).map fun n => { id := n + 1, score := some (100 - (n + 1).toFloat), hide := hidden.contains (n + 1) })"


def fifty_one():
    return swapped([{"id": n, "score": 100 - n, "repost": None, "author": 1, "network": None, "hide": n in HIDDEN} for n in range(1, 52)])


def once(posts, key):
    kept, removed, seen = [], [], set()
    for p in posts:
        (removed if key(p) in seen else kept).append(p)
        seen.add(key(p))
    return kept, removed


def cut(posts, stays):
    return [p for p in posts if stays(p)], [p for p in posts if not stays(p)]


def original(p):
    return p["id"] if p["repost"] is None else p["repost"]


def pipeline(rows, muted, early=EARLY, places=50, size=35, late=("visible", "conversations"), refill=False):
    """The ids of the response, and those that the filters removed. The four early filters are DropDuplicatesFilter, OONRetweetReplyFilter, RetweetDeduplicationFilter and
    AuthorSocialgraphFilter. The other 18 and three of the late ones remove nothing from these requests, so they are left out. The posts come to `conversations` by falling score, so
    the first post of each conversation is the best one."""
    steps = {"duplicates": lambda l: once(l, lambda p: p["id"]), "network": lambda l: cut(l, lambda p: not (p["network"] is False and p["repost"] is not None)),
             "reposts": lambda l: once(l, original), "graph": lambda l: cut(l, lambda p: p["author"] not in muted),
             "visible": lambda l: cut(l, lambda p: not p["hide"]), "conversations": lambda l: once(l, original)}
    posts, removed = rows, []
    for name in early:
        posts, out = steps[name](posts)
        removed = removed + out
    order = sorted(posts, key=lambda p: -float("inf") if p["score"] is None else p["score"], reverse=True)
    posts, rest = order[:places], order[places:]
    for name in late:
        posts, out = steps[name](posts)
        removed = removed + out
        if refill:
            posts, rest = posts + rest[:places - len(posts)], rest[places - len(posts):]
    return [p["id"] for p in posts[:size]], [p["id"] for p in removed]


def case_problems(root):
    """The two requests, by the copy above, against the theorems. Returns the problems and the answers."""
    cases, top = read(root / CASES), squash(bare(read(root / TOP)))
    if squash(cases).count(DISTINCT) != 1:
        return ["the request with 51 posts is another one"], None
    said = re.findall(r"through copies = some \(\[([\d, ]*)\], \[([\d, ]*)\]\)", top)
    if len(said) != 1:
        return ["the theorem about copies does not have two lists"], None
    said = tuple([int(x) for x in l.split(",")] for l in said[0])
    rows, muted = rows_of(cases)
    problems, answers = [], (pipeline(rows, muted), pipeline(fifty_one(), []))
    if answers[0] != said:
        problems.append(f"copies gives {answers[0]}, and the theorem says {said}")
    if top.count("through distinct = some (upTo 1 50 hidden, hidden)") != 1 or answers[1] != ([n for n in range(1, 51) if n not in HIDDEN], HIDDEN):
        problems.append(f"distinct gives {answers[1]}")
    if len(answers[1][0]) != 31 or 51 in answers[1][0] + answers[1][1] or "(upTo 1 50 hidden).length = 31" not in top:
        problems.append("not 31 posts")
    return problems, answers


# --- 4. Controls ------------------------------------------------------------------

def replaced(text, old, new, count=1):
    if text.count(old) != count:
        fail(f"a control needs {old!r} {count} times, and it is there {text.count(old)} times")
    return text.replace(old, new)


def test_files(up, tmp):
    """Every altered copy must be refused, for the reason given with it. Returns how many there were."""
    src, root = tmp / "upstream", tmp / "repo"
    for path in (PIPELINE, RUNNER, CONFIG):
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    shutil.copytree(ROOT / "PhoenixSelectionProof", root / "PhoenixSelectionProof")
    shutil.copy(ROOT / TOP, root / TOP)
    every = lambda: upstream_problems(src, root) + statement_problems(root) + case_problems(root)[0]
    if problems := every():
        fail(problems[0])
    box = "            Box::new({}),\n".format
    both = (TOP, REQUEST)
    listed = "Box::new(VFFilter)"
    edits = [
        # Upstream.
        ("not what the constructor", src, [PIPELINE], box("VideoFilter"), ""),
        ("not what the constructor", src, [PIPELINE], box("CoreDataHydrationFilter"), box("CoreDataHydrationFilter") * 2),
        ("not what the constructor", src, [PIPELINE], box("RetweetDeduplicationFilter") + box("IneligibleSubscriptionFilter"), box("IneligibleSubscriptionFilter") + box("RetweetDeduplicationFilter")),
        ("two filters have one name", src, [PIPELINE], listed, "Box::new(VideoFilter)"),
        ("RESULT_SIZE is not", src, [CONFIG], "pub const RESULT_SIZE: usize = 35;", "pub const RESULT_SIZE: usize = 36;"),
        ("TOP_K_CANDIDATES_TO_SELECT is not", src, [CONFIG], "TO_SELECT: usize = 50;", "TO_SELECT: usize = 51;"),
        ("hands other lists", src, [RUNNER], "self.score(&hydrated_query, kept_candidates)", "self.score(&hydrated_query, hydrated_candidates)"),
        ("hands other lists", src, [RUNNER], "self.select(&hydrated_query, scored_candidates)", "self.select(&hydrated_query, kept_candidates)"),
        ("hands other lists", src, [RUNNER], "            self.filter_post_selection(&hydrated_query, post_selection_hydrated_candidates);", "            self.filter_post_selection(&hydrated_query, selected_candidates);"),
        # The names in Lean.
        ("earlyNames is not", root, [STACK], '"VideoFilter", "TopicIdsFilter"', '"AncestorVideoFilter", "TopicIdsFilter"'),
        ("lateNames is not", root, [STACK], '"AncestorVideoFilter", "DedupConversationFilter"', '"DedupConversationFilter", "AncestorVideoFilter"'),
        ("Stack.lean does not have", root, [STACK], "(earlyNames ++ lateNames).Nodup ∧ ∀ t ∈ lateNames, t ∉ earlyNames", "earlyNames.Nodup ∧ lateNames.Nodup"),
        ("Stack.lean does not have", root, [STACK], "  earlyLeaves fm wrap (partitionLeaves inner w (lateLeaves fm P meters L))\n", "  earlyLeaves fm wrap (partitionLeaves inner w L)\n"),
        # Assumptions that would make the theorem weaker. The first four are what the early stage must prove.
        *[("assumptions about the posts", root, both, "(∀ w ∈ ws₀, Typed w) →", f"(∀ w ∈ ws₀, Typed w) → {more} →") for more in
          ("(ws₀.map Whole.id).Nodup", "(ws₀.map Whole.original).Nodup", "kept = ws₀.map Whole.enc", "Settled ws₀ ws₀", "removed = []", "(∀ R, Answered X.fm R carousel ws₀ ws₀ ws₀ ws₀ [])")],
        *[("assumptions about the posts", root, both, "→ Asks (queryFields q₂)", f"→ {more} → Asks (queryFields q₂)") for more in
          ("(hs.map Late.id).Nodup", "hs.length ≤ 35", "gone = both (R.after X.fm hs)", "hs.map Late.brief = sel.1.map Whole.brief")],
        *[("assumptions about the run", root, both, "(texts : ∀ h q, Published (on · q) (part h))", f"(texts : ∀ h q, Published (on · q) (part h)) ({more})") for more in
          ("thin : EarlySelectionProof.Thins X.fm L", "quiet : ∀ k q, on k q = false", "h0 : False")],
        ("assumptions about the run", root, both, "(selects : ∀ q, on phoenix.selector q = true)", "[Fact (v = v)] (selects : ∀ q, on phoenix.selector q = true)"),
        # Two histories, and lists that nothing ties together.
        ("not one run", root, both, "(done : StageProof.run ", "(again : StageProof.run (RunnerProof.composed (phoenix.leaves flag L) (phoenix.fetches G) (phoenix.crew query part sched dropped)) "
         "StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t) (done : StageProof.run "),
        ("assumptions about the run", root, both, "(phoenix.leaves flag (X.live b past (stack X.fm wrap inner w P meters L)))", "(phoenix.leaves flag (X.live b past (base X.fm wrap inner w L)))"),
        ("other lists are said", root, both, "∃ ws first second third final order, kept", "∃ kept ws first second third final order, kept"),
        ("other lists are said", root, both, "∃ ws first second third final order, kept", "∃ ws first second third final order post gone sel, kept"),
        ("does not say once: Steps", root, both, "q₂ hydrated kept removed scored sel post gone ∧", "q₂ hydrated hydrated removed scored sel post gone ∧"),
        # Conclusions that are gone or weaker.
        ("does not say once: Settled", root, both, "Settled ws₀ ws ∧ ", ""),
        ("does not say once: scored", root, both, "scored = final.map Whole.enc ∧", "True ∧"),
        ("does not say once: v =", root, both, "gone.1.take 35, nonSelected", "gone.1.take 50, nonSelected"),
        ("does not say once: Answered", root, both, "Answered X.fm R carousel ws₀ ws final order hs", "Answered X.fm R carousel ws ws final order hs"),
        ("not that of the proof", root, [TOP], "Settled ws₀ ws ∧ ", ""),
        ("other fields", root, ["PhoenixSelectionProof/Places.lean"], "  originals : ((R.result fm hs).map Late.original).Nodup\n", ""),
        # Shortcuts.
        ("uses ['sorry']", root, ["PhoenixSelectionProof/Fifty.lean"], ":= by decide +kernel", ":= by sorry"),
        ("uses ['native_decide']", root, ["PhoenixSelectionProof/Copies.lean"], ":= by decide +kernel", ":= by native_decide"),
        ("uses ['axiom']", root, ["PhoenixSelectionProof/Counts.lean"], "theorem small", "axiom small"),
        # The requests.
        ("copies gives", root, [CASES], "{ id := 30, repost := some 900, score := some 9 }", "{ id := 30, repost := some 901, score := some 9 }"),
        ("copies gives", root, [CASES], "  muted := [7]\n", "  muted := [8]\n"),
        ("copies gives", root, [TOP], "some ([1, 2], [1, 5, 30, 6, 4])", "some ([30, 1], [1, 5, 2, 6, 4])"),
        ("51 posts is another", root, [CASES], "(List.range 51)", "(List.range 50)"),
        ("not 31 posts", root, [TOP], "(upTo 1 50 hidden).length = 31", "(upTo 1 50 hidden).length = 32"),
    ]
    for reason, base, files, old, new in edits:
        saved = {f: read(base / f) for f in files}
        for f, text in saved.items():
            (base / f).write_text(replaced(text, old, new), encoding="utf-8")
        found = every()
        if not any(reason in p for p in found):
            fail(f"an altered copy passed or failed for another reason. {old!r} to {new!r}: wanted {reason!r}, found {found}")
        for f, text in saved.items():
            (base / f).write_text(text, encoding="utf-8")
    if problems := every():
        fail(f"after the controls: {problems[0]}")
    return len(edits)


def test_pipelines(answers):
    """Each altered pipeline must give another answer to one of the requests. Returns how many there were."""
    rows, muted = rows_of(read(ROOT / CASES))
    without = lambda name: [n for n in EARLY if n != name]
    altered = {
        "no DropDuplicatesFilter": ({"early": without("duplicates")}, {}), "no OONRetweetReplyFilter": ({"early": without("network")}, {}),
        "no RetweetDeduplicationFilter": ({"early": without("reposts")}, {}), "no AuthorSocialgraphFilter": ({"early": without("graph")}, {}),
        "no VFFilter": ({"late": ["conversations"]}, {"late": ["conversations"]}), "a refill": (None, {"refill": True}), "51 places": (None, {"places": 51}),
        "49 places": (None, {"places": 49}), "30 posts": (None, {"size": 30}), "VFFilter before the selection": (None, {"early": [*EARLY, "visible"]}),
    }
    for name, changes in altered.items():
        for change, given, answer in zip(changes, ((rows, muted), (fifty_one(), [])), answers):
            if change is not None and change != {} and pipeline(*given, **change) == answer:
                fail(f"with {name} the request gives the same")
    # Without the early filter the late one for conversations removes a repost, and then the better score wins. So the example needs the early one.
    if pipeline(rows, muted, early=without("reposts"))[0] != [30, 1]:
        fail("without RetweetDeduplicationFilter 30 should come back")
    if len(pipeline(fifty_one(), [], refill=True)[0]) != 32 or 51 not in pipeline(fifty_one(), [], refill=True)[0]:
        fail("with a refill 51 should be in the response")
    return len(altered)


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    if problems := peers(up) + upstream_problems(up, ROOT) + statement_problems(ROOT):
        fail("; ".join(problems))
    print("ok    the texts of both halves match upstream. 22 and 5 filters are listed, with 27 names, and there are 50 places and 35 posts", flush=True)
    print(f"ok    the statement is about one run and one set of components. It assumes the {sum(map(len, ASSUMED))} things that are written here", flush=True)
    problems, answers = case_problems(ROOT)
    if problems:
        fail("; ".join(problems))
    print(f"ok    the copy in Python gives what the theorems say: {answers[0][0]} with {answers[0][1]} removed, and {len(answers[1][0])} of 51 with {len(answers[1][1])} removed", flush=True)
    with TemporaryDirectory(prefix="phoenix-selection-") as folder:
        print(f"ok    {test_files(up, Path(folder).resolve())} altered copies are refused, each for its reason", flush=True)
    print(f"ok    {test_pipelines(answers)} altered pipelines give something else", flush=True)
    print("PASS for the texts and the examples in Python. Lean and Rust did not run")


if __name__ == "__main__":
    main()
