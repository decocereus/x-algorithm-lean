#!/usr/bin/env python3
"""Check ActivePhoenix.lean against an upstream checkout.

    python3 -B checks/ActivePhoenix.py /path/to/x-algorithm
    python3 -B checks/ActivePhoenix.py --text /path/to/x-algorithm

`--text` stops after step 4, which needs neither Lean nor Rust. Otherwise rustc must be on PATH. Work happens in a temporary folder.

1. The texts that the run uses must equal upstream, by the comparisons of the folders that embed them. The five scorers must be the constructor's, in its order. The switches must have the
   published values, except the one for the cold start, which this file names.
2. The Lean files must say what is written here: the requests, six reports, no assumption besides a finished run and room for the posts, and no score in a request.
3. A small copy of the pipeline in Python, written apart from the Lean, runs the six requests. The calls, the posts before and after each scorer, the response and the removed posts must be those of
   the theorems.
4. Altered copies of the files must fail in 1 to 3, and altered pipelines must give another report.
5. Upstream's own files in compiled Rust, in three programs one after the other: the filters before the scorers (built by checks/EarlySelection.py), the five scorers and the selector (by
   checks/FiveScorers.py), and the selector with the five late filters and the cut (by checks/LateSelection.py). For each of the six requests the reports must be those of the theorems. Edited Rust must not
   give them.

What step 5 is not: a whole request in one Rust program. This file hands the list of one program to the next, so `execute_stages` does not run in Rust. Only the four early filters that these requests
are about run in Rust, and for the other 18 the Lean example has written answers. Phoenix, the ranker, the visibility service and the value model are stand-ins that say what the request says. Nothing here
runs Lean, and nothing proves anything.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import EarlySelection as Early
import FiveScorers as Five
import LateSelection as Late
import PartitionFilters
import PhoenixSelection as Whole
from PhoenixSelection import bare, binders, fail, read, replaced, split, squash

ROOT = Path(__file__).resolve().parent.parent
Attach, PIPELINE, PARAM = Five.Attach, Whole.PIPELINE, "home-mixer/params/param.rs"
FOLDER = "ActivePhoenixProof"
TOP, CASES, RUN, CONTROLS, ASKED, MET = "ActivePhoenix.lean", *(f"{FOLDER}/{n}.lean" for n in ("Cases", "Run", "Controls", "Asked", "Met"))
NAMES = ["active", "predictedMore", "rankedLess", "rankerDown", "rankingOff", "bothOff"]
SCORERS = ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"]
SELECTOR, REQUEST = "TopKScoreSelector", 77


# --- 1. Upstream ------------------------------------------------------------------

# The published values that decide which scorers run and how. The request has them, with one exception.
DEFAULTS = {"EnableRanking": "true", "EnableRankerVmRank": "false", "EnableCachedCritic": "false", "EnablePageDecodeRerank": "false", "EnablePageRlExploration": "false",
            "EnableVideoCarousel": "false", "VideoCarouselExtraCandidates": "30", "VMRankerEnableFallback": "false", "EnableHomeExcursionScores": "true", "PageDecodeEta": "0.0",
            "PageDecodePriorTau": "0.2", "EnablePhoenixOonReplies": "false", "PhoenixOonRepliesRootOnly": "false", "EnableViewerColdStart": "true"}
OTHER = {"EnableViewerColdStart"}


def upstream_problems(up):
    problems = []
    table = {n: v.strip() for n, v in re.findall(r'param!\(\s*(\w+),\s*[\w<>]+,\s*"\w+",\s*([^;]*?),?\s*\);', read(up / PARAM))}
    problems += [f"{n} is published as {table.get(n)}" for n, v in DEFAULTS.items() if table.get(n) != v]
    named = {"phoenix_scorer": SCORERS[0], "immersive_video_scorer": SCORERS[1], "vm_ranker": SCORERS[2]}
    built = [b for b in Five.BUILT.findall(read(up / PIPELINE)) if SCORERS[4] in b]
    listed = [named.get(x, x) for x in re.findall(r"^            (?:Box::new\()?(\w+)\)?,$", built[0], re.M)] if len(built) == 1 else []
    return problems + ([] if listed == SCORERS else [f"the constructor lists the scorers {listed}"])


def texts(up):
    """The files that the program of checks/FiveScorers.py is made of."""
    names = {*Five.PLACES.values(), *Attach.FILE_OF.values(), *Attach.AROUND, Attach.RANKER, Attach.COLD, Attach.TWICE, Attach.REPOSTS, *(p for _, _, p, _ in Five.Page.ITEMS),
             *(p for p, _ in Five.Page.FIXED), Five.RUNNER, Five.PIPELINE, Five.Top.SID}
    return {n: (up / n).read_bytes().decode() for n in sorted(names)}


def peers(up, files):
    """The texts of the run, and the theorem that the request is about. Their own checks alter them."""
    found = [f"{m.__name__}: {p}" for m in (Early, PartitionFilters, Late) for p in m.compare(up, ROOT)]
    return found + [f"FiveScorers: {p}" for p in Five.problems(up, files)] + [f"PhoenixSelection: {p}" for p in Whole.upstream_problems(up, ROOT) + Whole.statement_problems(ROOT)]


# --- 2. The Lean files ------------------------------------------------------------

def numbers(text):
    return [int(x) for x in re.findall(r"\d+", text)]


def pairs(text):
    return [(int(a), float(b)) for a, b in re.findall(r"\((\d+), ([\d.]+)\)", text)]


def cases_of(root):
    """The six requests, from Cases.lean. A field that this does not know is an error."""
    text = squash(bare(read(root / CASES)))
    first = re.search(r"def active : Case where rows := \[(.*?)\] predicted := (\[.*?\]) ranked := (\[.*?\]) def ", text)
    if not first:
        fail("Cases.lean has another `active`")
    rows = []
    for row in re.findall(r"\{(.*?)\}", first[1]):
        r = {"id": 0, "repost": None, "reply": None, "ancestors": [], "author": 1, "network": None, "hide": False}
        for item in row.split(", "):
            key, value = (x.strip() for x in item.split(":="))
            if key not in r:
                fail(f"a post has the field {key}")
            value = value.removeprefix("some ")
            r[key] = numbers(value) if key == "ancestors" else value == "true" if key in ("network", "hide") else int(value)
        rows.append(r)
    out = {"active": {"rows": rows, "predicted": pairs(first[2]), "ranked": pairs(first[3]), "down": False, "phoenixOn": True, "rankerOn": True}}
    for name, changes in re.findall(r"def (\w+) : Case := \{ active with (.*?) \}", text):
        case = dict(out["active"])
        for item in split(changes, ","):
            key, value = (x.strip() for x in item.split(":="))
            if key not in case or key == "rows":
                fail(f"{name} changes {key}")
            case[key] = pairs(value) if key in ("predicted", "ranked") else value == "true"
        out[name] = case
    if list(out) != NAMES:
        fail(f"the requests are {list(out)}")
    return out


# A post is (id, prediction, request, score), and a call is (type, method, posts, which results are `Ok`). These four are the abbreviations at the end of Cases.lean.
SAYS = {
    "bare": lambda ids: [(i, None, None, None) for i in ids],
    "predictions": lambda ps: [(i, p, REQUEST, None) for i, p in ps],
    "scores": lambda ps: [(i, p, REQUEST, s) for i, p, s in ps],
    "turn": lambda who, got: [(who, "run", got, []), (who, "update_all", got, [True] * len(got))],
    "choice": lambda got: [(SELECTOR, "run", got, [])],
}
MEANS = """def bare (ids : List Nat) : List Seen := ids.map fun i => { id := i }
def predictions (ps : List (Nat × Float)) : List Seen := ps.map fun p => { id := p.1, predicted := AttachProof.Examples.bits p.2, request := some 77 }
def scores (ps : List (Nat × Float × Float)) : List Seen := ps.map fun p => { id := p.1, predicted := AttachProof.Examples.bits p.2.1, request := some 77, score := AttachProof.Examples.bits p.2.2 }
def turn (who : String) (got : List Seen) : List Turn := [{ who, method := "run", posts := got }, { who, method := "update_all", posts := got, oks := got.map fun _ => true }]
def choice (got : List Seen) : List Turn := [{ who := "TopKScoreSelector", method := "run", posts := got }]"""


def value(text):
    """A list of calls or of posts, as the theorems write it. The names are those of SAYS and nothing else."""
    text = re.sub(r"\b(bare|predictions|scores) (\[[^\]]*\])", r"\1(\2)", text)
    text = re.sub(r'\bturn ("\w+") \(((?:bare|predictions|scores)\(\[[^\]]*\]\))\)', r"turn(\1, \2)", text).replace("choice (", "choice(").replace(" ++ ", " + ")
    try:
        return eval(text, {"__builtins__": {}}, SAYS)
    except Exception as e:
        fail(f"cannot read {text!r}: {e}")


def reports_of(text):
    """{request: (calls, response, removed)} from the theorems of a file."""
    found = re.findall(r"report (\w+) = some \{ calls := (.*?),? response := (.*?),? removed := \[([\d, ]*)\] \}", squash(bare(text)))
    return [(name, (value(calls), value(response), numbers(removed))) for name, calls, response, removed in found]


def ids_of(report):
    return [p[0] for p in report[1]], report[2]


FORBIDDEN = r"\b(?:sorry|admit|native_decide|unsafe|axiom|opaque|partial|implemented_by|extern|csimp|reduceBool|ofReduceBool)\b|linter\.|debug\.|warningAsError|autoImplicit|set_option"
# What a theorem about a run may assume. Everything else that the public statements have is shown and not assumed.
ASSUMED = ["c : Case", "room : c.rows.length < 999"]
ENDS = ["Settled (c.rows.map Row.whole) ws", "Passed c.outer c.query (dials c) (later c) (switches c) c.rankerOn ws first second third final", "Selected c.outer c.rules.request final order",
        "Answered c.outer.fm c.rules (fun _ => 0) (c.rows.map Row.whole) ws final order hs", "(c.rules.result c.outer.fm hs).map (fun p => see p.enc) = r.response",
        "(c.rules.result c.outer.fm hs).map Late.id = r.ids.1", "ran_ c = .ok (v, outs) t", "turns t = r.calls",
        "Steps (live c) (on c) (fetches c) (query c) (part c) c.query [] t c.query hydrated kept removed scored sel post gone"]
# Definitions of Cases.lean that say where the numbers come from.
DEFINED = [
    "structure Row where id : Nat repost : Option Nat := none reply : Option Nat := none ancestors : List Nat := [] author : Nat := 1 network : Option Bool := none hide : Bool := false def ",
    "post := { post := { tweet_id := r.id, author_id := r.author, retweeted_tweet_id := r.repost, in_reply_to_tweet_id := r.reply, rest := r.rest } marks := { scores := {} } } rest_ok",
    '("conversation_id", optV u64 r.reply) :: ("in_network", optV boolV r.network) :: ("served_type", .none) :: ("ancestors", .list (r.ancestors.map u64)) :: blank',
    'def opened (post : V) : Float := match (OutcomeProof.fieldOf "phoenix_scores" post).bind (OutcomeProof.fieldOf "video_open_score") with | some (.some (.flt x)) => x | _ => 0',
    "first := { posts := [], killed := !c.phoenixOn, home := c.predicted, dns := c.ranked.map fun r => ⟨r.1, r.2, none, []⟩ } ranking := c.rankerOn",
    "value := fun _ post => opened post dns := fun vs h => if c.down then OutcomeProof.Examples.down else X.A.core.dns vs h",
    'params := ("EnableRanking", .bool c.rankerOn) :: ',
    "def world : PartitionFilterProof.Worlds Float := fun _ _ _ _ _ => ⟨false, fun _ _ => true, none⟩",
    "def ran_ := StageProof.run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (live c)) (phoenix.fetches (fetches c)) (crew c)) StageProof.Src.executeStages [.self, .query c.query] []",
    "def live : Components Float := c.outer.live ⟨false, false⟩ (fun _ => {}) (stack c.outer.fm passing passing world c.late.picker (fun _ => meters) (others c))",
    "def report (c : Case) : Option Report := match ran_ c with | .ok (.struct _ fs, _) t => match assoc \"selected_candidates\" fs, assoc \"filtered_candidates\" fs with "
    "| some (.cands a), some (.cands b) => some ⟨turns t, a.map see, b.map idOf⟩",
    "def through (c : Case) : Option (List Nat × List Nat) := (report c).map Report.ids",
]


def lean_problems(root):
    """What the Lean files say. This reads text and proves nothing."""
    problems, top, cases = [], squash(bare(read(root / TOP))), squash(bare(read(root / CASES)))
    problems += [f"Cases.lean does not have {x[:70]!r} once" for x in [*DEFINED, *MEANS.splitlines()] if cases.count(x) != 1]
    said = reports_of(read(root / TOP))
    reports = dict(said)
    if sorted(reports) != sorted(["active", "predictedMore", "rankedLess", "rankingOff", "bothOff"]) or len(said) != 5:
        problems.append(f"the public reports are those of {[n for n, _ in said]}")
    inner = dict(reports_of(read(root / RUN)) + reports_of(read(root / CONTROLS)))
    if list(inner) != NAMES:
        problems.append(f"the runs are those of {list(inner)}")
    problems += [f"the public report of {n} is another one" for n, r in reports.items() if inner.get(n) != r]
    ids = {n: (numbers(a), numbers(b)) for n, a, b in re.findall(r"through (\w+) = some \(\[([\d, ]*)\], \[([\d, ]*)\]\)", top)}
    if ids != {n: ids_of(r) for n, r in inner.items()}:
        problems.append("one_input_changed has other ids than the reports")
    for path in (RUN, CONTROLS, ASKED):
        text = bare(read(root / path))
        if len(re.findall(r"^theorem ", text, re.M)) != text.count(":= by decide +kernel"):
            problems.append(f"{path} has a theorem that the kernel does not run")
    asked = re.search(r"^theorem services_asked : (.*?) := active_asked$", bare(read(root / TOP)), re.M | re.S)
    asked = re.findall(r"(\w+)\.asked = some \((\w+ \[.*?\]), \[([.\w, ]*)\]\)", squash(asked[1])) if asked else []
    want = {"active": [".home", ".ranker"], "rankingOff": [".home"], "bothOff": []}
    if {n: ([p for _, _, p, _ in inner[n][0]][-1:], who.split(", ") if who else []) for n, _, who in asked if n in inner} != {n: ([value(v) for m, v, _ in asked if m == n][:1], w) for n, w in want.items()}:
        problems.append("services_asked has other posts than the selector, or other services")
    for name in ("conditions_hold", "this_request"):
        found = re.search(rf"^theorem {name} (.*?) := (?:by|holds c room run)$", bare(read(root / TOP)), re.M | re.S)
        if not found:
            problems.append(f"{name} is not there")
            continue
        text = squash(found[1])
        args, body = binders(text)
        if args != (ASSUMED + ["run : report c = some r"] if name == "conditions_hold" else []) or "→" in body:
            problems.append(f"{name} assumes something else")
        ends = ENDS if name == "conditions_hold" else [e.replace("c.rankerOn", "true").replace("(switches c)", "(switches active)") for e in ENDS[:4]]
        plain = lambda t: re.sub(r"\bactive\b", "c", t)
        problems += [f"{name} does not say {e[:60]!r}" for e in ends if plain(body).count(plain(e)) != 1]
        if name == "this_request":
            got = re.search(r"turns t = (.*?) ∧ ∃ ", body)
            last = re.search(r"see p\.enc\) = (scores \[.*?\]) ∧ .*?\.map Late\.id = \[([\d, ]*)\]$", body)
            if not got or not last or (value(got[1]), value(last[1]), numbers(last[2])) != (inner["active"][0], inner["active"][1], ids_of(inner["active"])[0]):
                problems.append("this_request is about other calls or another response")
    for path in [root / TOP, *sorted((root / FOLDER).glob("*.lean"))]:
        text = bare(read(path))
        if bad := re.findall(FORBIDDEN, text):
            problems.append(f"{path.name} uses {bad}")
        if re.search(r"^\s*\w+_items?\s+\w+", text, re.M):
            problems.append(f"{path.name} embeds text")
    return problems, inner


# --- 3. The pipeline in Python ----------------------------------------------------

def original(p):
    return p["id"] if p["repost"] is None else p["repost"]


def once(posts, key):
    kept, removed, seen = [], [], set()
    for p in posts:
        (removed if key(p) in seen else kept).append(p)
        seen.add(key(p))
    return kept, removed


def cut(posts, stays):
    return [p for p in posts if stays(p)], [p for p in posts if not stays(p)]


def in_network_or_plain(p):
    """`OONRetweetReplyFilter` with both switches off."""
    linked = p["repost"] is not None or p["reply"] is not None
    return not (p["network"] is False and linked) and not (p["reply"] is not None and not p["ancestors"])


def conversations(posts):
    """`DedupConversationFilter`: a later post takes the place of the first one only with a higher score. A missing score is 0."""
    kept, removed, place = [], [], {}
    for p in posts:
        key, score = min(p["ancestors"], default=original(p)), p["score"] or 0.0
        if key not in place:
            place[key] = len(kept)
            kept.append(p)
        elif score > (kept[place[key]]["score"] or 0.0):
            removed.append(kept[place[key]])
            kept[place[key]] = p
        else:
            removed.append(p)
    return kept, removed


EARLY, LATE = ["duplicates", "network", "reposts"], ["visible", "conversations"]


def pipeline(case, early=EARLY, late=LATE, scorers=("PhoenixScorer", "VMRanker"), looks=original, rows=lambda p: p["id"], local=lambda p: p["predicted"] or 0.0, writes=True, falling=True):
    """The report of a request. What removes nothing here is left out: 19 of the early filters, and of the late ones the filter for ancillary posts."""
    see = lambda posts: [(p["id"], p["predicted"], p["request"], p["score"]) for p in posts]
    steps = {"duplicates": lambda l: once(l, lambda p: p["id"]), "network": lambda l: cut(l, in_network_or_plain), "reposts": lambda l: once(l, original),
             "visible": lambda l: cut(l, lambda p: not p["hide"]), "conversations": conversations}
    posts, removed, calls = [{**r, "predicted": None, "request": None, "score": None} for r in case["rows"]], [], []
    for name in early:
        posts, out = steps[name](posts)
        removed += out
    for name in scorers:
        if not case["phoenixOn" if name == "PhoenixScorer" else "rankerOn"]:
            continue
        got = see(posts)
        calls += [(name, "run", got, []), (name, "update_all", got, [True] * len(got))]
        if name == "PhoenixScorer":
            table = dict(case["predicted"])
            posts = [{**p, "predicted": table.get(looks(p)) if writes else None, "request": REQUEST} for p in posts]
        else:
            table = {} if case["down"] else dict(case["ranked"])
            posts = [{**p, "score": table.get(rows(p), local(p))} for p in posts]
    calls.append((SELECTOR, "run", see(posts), []))
    posts = sorted(posts, key=lambda p: -float("inf") if p["score"] is None else p["score"], reverse=falling)[:50]
    for name in late:
        posts, out = steps[name](posts)
        removed += out
    return calls, see(posts[:35]), [p["id"] for p in removed]


def case_problems(cases, inner):
    return [f"{n} gives {pipeline(c)}, and the theorem says {inner.get(n)}" for n, c in cases.items() if pipeline(c) != inner.get(n)]


# --- 4. Controls ------------------------------------------------------------------

def test_files(up, tmp):
    """Every altered copy must be refused, for the reason given with it. Returns how many there were."""
    src, root = tmp / "upstream", tmp / "repo"
    for path in (PIPELINE, PARAM):
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    shutil.copytree(ROOT / FOLDER, root / FOLDER)
    shutil.copy(ROOT / TOP, root / TOP)

    def every():
        try:
            problems, inner = lean_problems(root)
            return upstream_problems(src) + problems + case_problems(cases_of(root), inner)
        except SystemExit as e:
            return [str(e)]
    if problems := every():
        fail(problems[0])
    ranking = 'param!(EnableRanking, bool, "rust_home_mixer_enable_ranking", true);'
    first, third = "response := scores [(3, 0.0625, 0.875), (2, 0.125, 0.5)]", "{ id := 3, reply := some 1, ancestors := [1], author := 16, network := some true }"
    edits = [
        # Upstream.
        ("EnableRanking is published", src, [PARAM], ranking, ranking.replace("true", "false")),
        ("the constructor lists the scorers", src, [PIPELINE], Five.LINES["VMRanker"] + Five.LINES["PageDecodeRerankScorer"], Five.LINES["PageDecodeRerankScorer"] + Five.LINES["VMRanker"]),
        # The request.
        ("a post has the field score", root, [CASES], "{ id := 2, repost := some 900,", "{ id := 2, score := some 9, repost := some 900,"),
        ("active gives", root, [CASES], "predicted := [(1, 0.25), (900, 0.125), (3, 0.0625), (4, 0.5)]\n  ranked", "predicted := [(1, 0.25), (2, 0.125), (3, 0.0625), (4, 0.5)]\n  ranked"),
        ("active gives", root, [CASES], "ranked := [(3, 0.875), (4, 0.75), (2, 0.5)]\n", "ranked := [(3, 0.875), (4, 0.75), (900, 0.5)]\n"),
        ("active gives", root, [CASES], third, third.replace("ancestors := [1], ", "")),
        ("active gives", root, [CASES], "network := some false, hide := true", "network := some false"),
        ("rankingOff gives", root, [CASES], "def rankingOff : Case := { active with rankerOn := false }", "def rankingOff : Case := { active with rankerOn := true }"),
        # Where the numbers come from.
        ("does not have", root, [CASES], "  | some (.some (.flt x)) => x\n  | _ => 0", "  | some (.some (.flt x)) => x\n  | _ => 7"),
        ("does not have", root, [CASES], "marks := { scores := {} } }", "score := some 9, marks := { scores := {} } }"),
        ("does not have", root, [CASES], "home := c.predicted", "home := active.predicted"),
        ("does not have", root, [CASES], "⟨turns t, a.map see, b.map idOf⟩", "⟨turns [], a.map see, b.map idOf⟩"),
        ("does not have", root, [CASES], "oks := got.map fun _ => true", "oks := got.map fun _ => false"),
        ("does not have", root, [CASES], ' (live c)) (phoenix.fetches (fetches c)) (crew c))', ' (others c)) (phoenix.fetches (fetches c)) (crew c))'),
        # The theorems.
        ("active gives", root, [TOP, RUN], first, "response := scores [(2, 0.125, 0.5), (3, 0.0625, 0.875)]"),
        ("the public report of active", root, [TOP], first, "response := scores [(3, 0.0625, 0.875), (2, 0.125, 0.25)]"),
        ("active gives", root, [TOP, RUN], first + "\n    removed := [1, 5, 30, 4, 1] }", first + "\n    removed := [1, 30, 5, 4, 1] }"),
        ("one_input_changed", root, [TOP], "through rankerDown = some ([1, 2]", "through rankerDown = some ([2, 1]"),
        ("the public reports", root, [TOP], "report bothOff = some {", "report bothOff ≠ some {"),
        ("services_asked", root, [TOP], "[.home, .ranker]) ∧", "[.home]) ∧"),
        ("services_asked", root, [TOP], "rankingOff.asked = some (predictions [(2, 0.125)", "rankingOff.asked = some (predictions [(2, 0.25)"),
        ("conditions_hold assumes", root, [TOP], "(room : c.rows.length < 999)", "(room : c.rows.length < 999) (sorted : ∀ r, report c = some r → r.ids.1.Nodup)"),
        ("conditions_hold assumes", root, [TOP], "∃ v outs t, ran_ c =", "c.rankerOn = false → ∃ v outs t, ran_ c ="),
        ("conditions_hold does not say", root, [TOP], "Selected c.outer c.rules.request final order ∧ Answered c.outer.fm", "Answered c.outer.fm"),
        ("conditions_hold does not say", root, [TOP], "turns t = r.calls ∧", "True ∧"),
        ("this_request does not say", root, [TOP], "(switches active) true ws", "(switches active) false ws"),
        ("this_request is about", root, [TOP], "(active.rules.result active.outer.fm hs).map Late.id = [3, 2]", "(active.rules.result active.outer.fm hs).map Late.id = [2, 3]"),
        ("this_request assumes", root, [TOP], "theorem this_request : ∃", "theorem this_request (order : through active = some ([3, 2], [1, 5, 30, 4, 1])) : ∃"),
        # Shortcuts.
        ("does not run", root, [RUN], ":= by decide +kernel", ":= given"),
        ("uses ['sorry'", root, [MET], "  exact ⟨rfl, rfl, rfl, rfl⟩\n", "  sorry\n"),
        ("uses ['native_decide'", root, [ASKED], "bothOff.asked = some (bare [2, 1, 3, 4], []) := by decide +kernel", "bothOff.asked = some (bare [2, 1, 3, 4], []) := by native_decide"),
        ("uses ['axiom'", root, [MET], "theorem new :", "axiom new :"),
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


# Altered pipelines: what is changed, and exactly the requests whose response or removed posts then have other ids. Where `active` is not among them, `active` alone does not show that step in its ids: with the
# lowest score first it gives the same response, because the conversation filter puts post 3 where post 1 was. `predictedMore` and `rankedLess` do show it.
LOCAL = ["predictedMore", "rankedLess", "rankerDown"]
ALTERED = {
    "Phoenix looks a repost up by its own id": ({"looks": lambda p: p["id"]}, []),
    "Phoenix's predictions are not written": ({"writes": False}, LOCAL),
    "VMRanker looks a repost up by the original": ({"rows": original}, ["rankedLess"]),
    "VMRanker before Phoenix": ({"scorers": ("VMRanker", "PhoenixScorer")}, LOCAL),
    "no local score": ({"local": lambda p: None}, LOCAL),
    "no Phoenix": ({"scorers": ("VMRanker",)}, LOCAL),
    "no VMRanker": ({"scorers": ("PhoenixScorer",)}, ["active", "predictedMore", "rankerDown"]),
    "lowest score first": ({"falling": False}, ["predictedMore", "rankedLess"]),
    "no DropDuplicatesFilter": ({"early": ["network", "reposts"]}, NAMES),
    "no OONRetweetReplyFilter": ({"early": ["duplicates", "reposts"]}, NAMES),
    "no RetweetDeduplicationFilter": ({"early": ["duplicates", "network"]}, NAMES),
    "no VFFilter": ({"late": ["conversations"]}, NAMES),
    "no DedupConversationFilter": ({"late": ["visible"]}, NAMES),
}


def test_pipelines(cases):
    """Each altered pipeline must give other reports, with other ids for exactly the requests named above. Returns how many there were."""
    plain = {n: pipeline(c) for n, c in cases.items()}
    for name, (change, moved) in ALTERED.items():
        other = {n: pipeline(c, **change) for n, c in cases.items()}
        if other == plain or [n for n in NAMES if ids_of(other[n]) != ids_of(plain[n])] != moved:
            fail(f"with {name} other requests change than expected: {[n for n in NAMES if ids_of(other[n]) != ids_of(plain[n])]}")
    # Each control changes one input, and its response or its removed posts are not those of `active`.
    if [n for n in NAMES[1:] if ids_of(plain[n]) == ids_of(plain["active"])]:
        fail("a control gives the response of `active`")
    return len(ALTERED)


# --- 5. Compiled Rust -------------------------------------------------------------

# The program of checks/FiveScorers.py, with three changes in its stand-ins and none in upstream's text. The value model is `opened` of Cases.lean. The program tells which posts each scorer got, in `run`
# and in `update_all`, and which results were `Ok`.
VALUE = ("{ c.value + c.ranker_vm_rank.as_ref().map_or(0.0, |r| r.critic_cache_blob.len() as f64) }", "{ c.phoenix_scores.video_open_score.unwrap_or(0.0) }")
GOT = ("crate::enter(name, if matches!(self, Any::D(_) | Any::E(_)) { cs } else { &[] });", "crate::enter(&format!(\"{name}.run.\"), cs);")
WROTE = ("fn update_all(&self, cs: &mut [C], r: Vec<Result<C, String>>) { each!(self, x => x.update_all(cs, r)) }", """fn update_all(&self, cs: &mut [C], r: Vec<Result<C, String>>) {
            let name = match self { Any::P(_) => "phoenix", Any::I(_) => "immersive", Any::V(_) => "ranker", Any::D(_) => "decode", Any::E(_) => "explore" };
            let oks: String = r.iter().map(|x| if x.is_ok() { '1' } else { '0' }).collect();
            crate::enter(&format!("{name}.update_all.{oks}"), &*cs); each!(self, x => x.update_all(cs, r)) }""")
RUST_NAMES = dict(zip(("phoenix", "immersive", "ranker", "decode", "explore"), SCORERS))


def scorer_main(files, plain=Five.main_rs):
    text = plain(files)
    for old, new in (VALUE, GOT, WROTE):
        text = replaced(text, old, new)
    return text


def build_scorers(base, out, files):
    """`FiveScorers.build` with the text of `scorer_main`."""
    saved, Five.main_rs = Five.main_rs, scorer_main
    try:
        return Five.build(base, out, files)
    finally:
        Five.main_rs = saved


def early_line(case, names):
    keys = {"repost": "retweetOf", "reply": "replyTo", "network": "inNetwork"}
    posts = [Early.post(r["id"], author=r["author"], **{k: r[f] for f, k in keys.items() if r[f] is not None}, **({"conversation": r["reply"]} if r["reply"] is not None else {}),
                        **({"ancestors": r["ancestors"]} if r["ancestors"] else {})) for r in case["rows"]]
    return Early.encode(Early.request(posts, names))


def scorer_line(case, rows):
    S = Attach.scores
    return Five.request([Attach.post(r["id"], r["author"], r["repost"], r["reply"]) for r in rows], home=Attach.answer([(i, S(p), None, None) for i, p in case["predicted"]]), prediction=REQUEST,
                        dns=(1,) if case["down"] else Five.gave([Five.row(i, s) for i, s in case["ranked"]]), decider=[] if case["phoenixOn"] else [Attach.KILL], on=int(case["rankerOn"]))


def late_item(rows, seen):
    return Late.request(), [Late.post(r["id"], s, retweet=r["repost"], reply=r["reply"], ancestors=r["ancestors"], author=r["author"], open=p, action="Drop" if r["hide"] else "-")
                            for r, (_, p, _, s) in zip(rows, seen, strict=True)]


def number(cell):
    return None if cell == "-" else Five.unpack("<d", Five.pack("<Q", int(cell)))[0]


def seen(post):
    """The fields of a post that the scorer program prints, as in SAYS."""
    return int(post[0]), number(post[1].split("/")[0]), None if post[4] == "-" else int(post[4]), number(post[Five.SCORE])


def rust_calls(line):
    out = []
    for name, posts in Five.entered(line):
        who, method, oks = (SELECTOR, "run", "") if name == "select" else (RUST_NAMES[name.split(".")[0]], *name.split(".")[1:])
        out.append((who, method, [seen(p) for p in posts], [c == "1" for c in oks]))
    return out


def chain(programs, cases, tmp, name, names):
    """The six requests through the three programs, one after the other. What one gives is the input of the next. Returns {request: (calls, response, removed)} and who was asked."""
    early, scorers, late = programs
    whole = list(cases.values())
    lines = Early.answers(early, [early_line(c, names) for c in whole], tmp, name)
    parts = [[[int(x[1:].split(".")[0]) for x in part] for part in Early.parts(l)[1:]] for l in lines]
    rows = [[c["rows"][i] for i in kept] for c, (kept, _) in zip(whole, parts)]
    second = Five.run([scorers], tmp, "\n".join(scorer_line(c, r) for c, r in zip(whole, rows)) + "\n").splitlines()
    if len(second) != len(whole) or any(not l.startswith("ok ") for l in second):
        fail(f"{name}: the scorer program gives {second[:2]}")
    ends = [Five.split(l) for l in second]
    items = [late_item(r, [seen(p) for p in memory]) for r, (_, memory, *_) in zip(rows, ends)]
    third = Late.Top.results(late, Late.encode(items), len(whole))
    out, asked = {}, {}
    for case, key, (_, gone), line, (_, memory, chosen, _, calls), item, last in zip(whole, cases, parts, second, ends, items, third, strict=True):
        after = [seen(p) for p in memory]
        selected, _, _, removed, result = Late.ids(item, last)
        if selected != [int(p[0]) for p in chosen]:
            fail(f"{name}, {key}: the two programs with the selector select {selected} and {[int(p[0]) for p in chosen]}")
        places = [int(x.split(":")[0]) for x in last.split("|")[5].split()]
        if [number(x.split(":")[1]) for x in last.split("|")[5].split()] != [after[i][3] for i in places] or [after[i][0] for i in places] != result:
            fail(f"{name}, {key}: a late filter changed a score")
        out[key] = rust_calls(line), [after[i] for i in places], [case["rows"][i]["id"] for i in gone] + removed
        asked[key] = [k for c in calls for k, word in ((".home", "predict:"), (".ranker", "rank:")) if c.startswith(word)]
    return out, asked


# Where `PhoenixScorer` looks up the scores of a post, for both values of EnableHomeExcursionScores. `ownId` of checks/FiveScorers.py changes the lookup of the slot of the page decode alone, which is off here.
LOOKUP = """                    with_home_excursion_heads(&predictions, c.get_original_tweet_id())
                } else {
                    predictions.candidate_scores(&c.get_original_tweet_id())
"""


def cut_line(files, path, line, new=""):
    return {**files, path: replaced(files[path], line, new)}


def check_rust(up, files, cases, inner):
    with TemporaryDirectory(prefix="active-phoenix-") as folder:
        tmp = Path(folder).resolve()
        source, order = Early.load(up), Early.THREE
        base, crates = Five.stubs(tmp / "lib"), Late.libraries(tmp / "crates")
        early, scorers, late = Early.build(source, tmp / "early"), build_scorers(base, tmp / "scorers", files), Late.build(up, crates, tmp / "late")
        plain, asked = chain((early, scorers, late), cases, tmp, "published", Early.KNOWN)
        for name, want in inner.items():
            if plain[name] != want:
                fail(f"{name}: compiled Rust gives {plain[name]}, and the theorem says {want}")
        if (asked["active"], asked["rankingOff"], asked["bothOff"]) != ([".home", ".ranker"], [".home"], []):
            fail(f"in Rust these were asked: {asked}")
        print(f"ok    {len(cases)} requests in compiled Rust give the reports of the theorems: the posts that each scorer and the selector got, with their predictions and scores, the response and the removed posts. "
              "Phoenix and the ranker were asked as `services_asked` says", flush=True)
        # Edits of upstream's text: the program that is built again, and a request that must change.
        own = cut_line(files, Attach.PHOENIX, LOOKUP, LOOKUP.replace("c.get_original_tweet_id()", "c.tweet_id"))
        loses = cut_line(files, Attach.PHOENIX, "        candidate.phoenix_scores = scored.phoenix_scores;\n"), cut_line(files, Attach.RANKER, "        candidate.score = scored.score;\n")
        edited = {
            "Phoenix's scorer looks a repost up by its own id": ((early, build_scorers(base, tmp / "own", own), late), Early.KNOWN, "active"),
            "PhoenixScorer::update loses the predictions": ((early, build_scorers(base, tmp / "loses0", loses[0]), late), Early.KNOWN, "predictedMore"),
            "VMRanker::update loses the score": ((early, build_scorers(base, tmp / "loses1", loses[1]), late), Early.KNOWN, "active"),
            "VFFilter keeps what it should remove": ((early, scorers, Late.build(up, crates, tmp / "vf", (Late.FILES["vf_filter"], "let (removed, kept)", "let (kept, removed)"))), Early.KNOWN, "active"),
            "DedupConversationFilter prefers the later of two equal scores": (
                (early, scorers, Late.build(up, crates, tmp / "convo", (Late.FILES["dedup_conversation_filter"], "score > *best_score", "score >= *best_score"))), Early.KNOWN, "rankingOff"),
            "no RetweetDeduplicationFilter": ((early, scorers, late), [n for n in Early.KNOWN if n != order[2]], "active"),
        }
        same = []
        for k, (what, (programs, names, name)) in enumerate(edited.items()):
            other, _ = chain(programs, cases, tmp, f"edited{k}", names)
            if other[name] == plain[name]:
                same.append(f"{what} ({name})")
        if same:
            fail("these edits of the Rust change nothing for the request in brackets: " + "; ".join(same))
        print(f"ok    {len(edited)} edits of the Rust give another report: " + ", ".join(edited), flush=True)


def main():
    args = sys.argv[1:]
    text = args[:1] == ["--text"]
    if len(args) != 1 + text:
        raise SystemExit(__doc__)
    up = Path(args[-1]).resolve()
    files = texts(up)
    if problems := peers(up, files) + upstream_problems(up):
        fail("; ".join(problems))
    print(f"ok    the texts of the run match upstream. The constructor lists {', '.join(SCORERS)}. {len(DEFAULTS)} switches are published as written here, and the request has another value for "
          f"{', '.join(OTHER)} only", flush=True)
    problems, inner = lean_problems(ROOT)
    if problems:
        fail("; ".join(problems))
    cases = cases_of(ROOT)
    if problems := case_problems(cases, inner):
        fail("; ".join(problems))
    print("ok    the copy in Python gives the six reports of the theorems. Responses: " + ", ".join(f"{n} {ids_of(r)[0]}" for n, r in inner.items()), flush=True)
    with TemporaryDirectory(prefix="active-phoenix-") as folder:
        print(f"ok    {test_files(up, Path(folder).resolve())} altered copies are refused, each for its reason", flush=True)
    print(f"ok    {test_pipelines(cases)} altered pipelines give another report", flush=True)
    if text:
        print("PASS for the texts and the examples in Python. Lean and Rust did not run")
        return
    check_rust(up, files, cases, inner)
    print("PASS. Lean did not run")


if __name__ == "__main__":
    main()
