#!/usr/bin/env python3
"""Check ViewerToFeed.lean and ViewerToFeedProof/ against an upstream checkout. Text and Python only.

    python3 -B checks/ViewerToFeed.py /path/to/x-algorithm

1. The three parsed texts that are new behind a For You feed here, `hydrate` and `update` of MutedUserIdsQueryHydrator and `filter` of AuthorSocialgraphFilter, must be in upstream byte for byte. The lines
   that carry `viewer_id` to `query.user_id` must be there, and no other file of home-mixer may assign `muted_user_ids`. Phoenix must have the hydrator and For You must not.
2. `viewer_reaches_phoenix` must be about one call of a method, must assume exactly what is written in ASSUMED, and must end with the viewer of the message. `Keeps` and `Fresh` must have the fields that are
   written here. `enter` must read the query of the server, and the filter must get the query and the posts of the run. No premise may speak of a finished run, a mute or a post.
3. The feeds, the removed posts and the mutes in the theorems must be what a small copy in Python gives for the posts of `copies` and the table in the Lean file.
4. Altered copies of the Lean and Rust files must fail in 1 to 3, each for its reason, and altered pipelines must give other feeds.

This needs neither Lean nor Rust, imports no other check, and proves nothing. The proofs are compiled by VerifyAll.py. The other texts that the theorems reach are compared by checks/FullPostFeed.py.
**No request is compared with compiled Rust here**, neither a whole one nor a part.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parent.parent
TOP, FOLDER = "ViewerToFeed.lean", "ViewerToFeedProof"
CARRIED, LOOKUP, PHOENIX, EXAMPLE, RUNS, VIEWERS, OTHERS, CHANGED = (f"{FOLDER}/{n}.lean" for n in ("Carried", "Lookup", "Phoenix", "Example", "Runs", "Viewers", "Others", "Changed"))
CASES = "PhoenixSelectionProof/Cases.lean"
MIXER = "home-mixer"
SERVER, QUERY, FEATURES = f"{MIXER}/server.rs", f"{MIXER}/models/query.rs", f"{MIXER}/models/user_features.rs"
HYDRATOR, FILTER = f"{MIXER}/query_hydrators/muted_user_ids_query_hydrator.rs", f"{MIXER}/filters/author_socialgraph_filter.rs"
INNER, OUTER = f"{MIXER}/candidate_pipeline/phoenix_candidate_pipeline.rs", f"{MIXER}/candidate_pipeline/for_you_candidate_pipeline.rs"
TRAITS = ("candidate-pipeline/query_hydrator.rs", "candidate-pipeline/filter.rs")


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

# The Lean file with the text, its name there, and the upstream file.
EMBEDDED = [("FieldProof/Source.lean", "mutedUserIdsQueryHydrator", HYDRATOR), ("NetworkProof/Source.lean", "mutedUserIdsQueryHydrator", HYDRATOR), ("Bridge/SourceFilters.lean", "socialgraphFilter", FILTER)]
# Each is in its file once, after the spaces are squashed.
WAY = {
    SERVER: ["ScoredPostsQuery::new( proto_query.viewer_id,"],
    QUERY: ["pub fn new( user_id: u64,", "-> Self { Self { user_id,", "user_features: UserFeatures { muted_keywords, follower_count, ..Default::default() },"],
    TRAITS[0]: ["fn enable(&self, _query: &Q) -> bool { true }"],
    TRAITS[1]: ["fn enable(&self, _query: &Q) -> bool { true }"],
}


def embedded(text, name):
    found = re.findall(rf'^\w+_item {name} r##"(.*?)"##$', text, re.M | re.S)
    return found[0] if len(found) == 1 else None


def listed(text, name):
    """The types in the first list `name` of a constructor."""
    found = re.search(rf"let {name}: [^=]*=\s*vec!\[(.*?)\];", text, re.S)
    return re.findall(r"Box::new\((\w+)", found[1]) if found else []


def upstream_problems(up, root):
    problems = []
    for path, name, source in EMBEDDED:
        text = embedded(read(root / path), name)
        if text is None or read(up / source).count(text) != 1:
            problems.append(f"{path}: {name} is not once in {source}")
    for path, texts in WAY.items():
        have = squash(read(up / path))
        problems += [f"{path} does not have once: {text}" for text in texts if have.count(text) != 1]
    for path in (HYDRATOR, FILTER):
        if "fn enable" in read(up / path):
            problems.append(f"{path} has its own enable")
    inner, outer = read(up / INNER), read(up / OUTER)
    if listed(inner, "query_hydrators").count("MutedUserIdsQueryHydrator") != 1 or listed(inner, "filters").count("AuthorSocialgraphFilter") != 1:
        problems.append("Phoenix does not have the hydrator and the filter once each")
    if len(listed(outer, "query_hydrators")) != 5 or "MutedUserIds" in outer:
        problems.append("For You has other query hydrators, or looks up mutes itself")
    writes = sorted(str(p.relative_to(up)) for p in (up / MIXER).rglob("*.rs") if re.search(r"\.muted_user_ids\s*=[^=]", read(p).split("#[cfg(test)]")[0]))
    if writes != [HYDRATOR]:
        problems.append(f"muted_user_ids is assigned in {writes}")
    return problems


# --- 2. The statement -------------------------------------------------------------

ASSUMED = [
    "U : Rest A", "c : Full Q C A", "link : Links U s", "d : Sound c.stages s", "T : OuterComposition.FromTexts D W s", "keep : Keeps s", "e : Method", "n : Nat", "meta_ : Held A",
    "p : Option Entry.ProtoQuery", "os : List (String × String)",
    "done : OuterComposition.ends U e h (ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, ServerProof.requestV meta_ p (e.given os)] h) = .ok (v, outs) t",
]
SAYS = ("(∃ err, v = .err (ServerProof.statusV err) ∧ ServerProof.Refused p err t) ∨ ∃ p' q₀ f t₀ t₁ t₂, Got s.server e meta_ p os h t v p' q₀ f t₀ t₁ t₂ ∧ "
        "(tweets f.items = [] ∨ ∃ q r₀, FromRun U c s (h ++ t₀) t₁ f q r₀ ∧ Fresh p'.viewerId q)")
KEEPS = {
    "user": "∀ h u, ∀ k ∈ forYou.query ++ forYou.dependent, ∀ a r, ((s.outerQuery h u k).update a r).userId = a.userId",
    "muted": "∀ h u, ∀ k ∈ forYou.query ++ forYou.dependent, ∀ a r, ((s.outerQuery h u k).update a r).userFeatures.mutedUserIds = a.userFeatures.mutedUserIds",
}
FRESH = {"user": "q.userId = n", "muted": "q.userFeatures.mutedUserIds = .list []"}
# Definitions that the statements rest on, each once in its file.
TEXTS = {
    LOOKUP: [
        "| [.nat n] => some (pure (replied (muted n)))",
        "match FieldProof.hydrated (service blank muted) FieldProof.Src.mutedUserIdsQueryHydrator \"socialgraph_client\" { blank with userId := n } with",
        "(NetworkProof.applied \"MutedUserIdsQueryHydrator\" (queryV (holding old)) (queryV (holding new))).bind mutedIn",
    ],
    PHOENIX: [
        "enter _ q := entered c q.userId (OutputProof.ints q.userFeatures.mutedUserIds)",
        "rest := (\"user_id\", u64 n) :: (\"user_features\", features ids) :: q.req.base.rest",
        "enable _ := g.asked && k.type == \"MutedUserIdsQueryHydrator\"", "hydrate q := (looked g.muted (viewerOf q)).map fun r => r.map (withMuted q)",
        "update q r := withMuted q ((written (mutedOf q) (mutedOf r)).getD (mutedOf q))",
        "if k.type = \"AuthorSocialgraphFilter\" then EarlySelectionProof.answer (Bridge.callFn (Bridge.pctx c.outer.fm) \"Self\" Bridge.Src.socialgraphFilter "
        "[.val SelectorProof.me, .val q.enc, .val (.list cs)] []) EarlySelectionProof.pairOf else (live c).filterRun k q cs stage",
        "query _ := lookups g", "leaves _ := leaves c", "read := FullPostFeed.Example.seen",
        "(viewed g c).run h q = runOn g c (entered c q.userId (OutputProof.ints q.userFeatures.mutedUserIds)) := rfl",
    ],
    EXAMPLE: [
        "def silent : Case := { copies with muted := [] }", "def asks (v : Nat) : ForYou.Entry.ProtoQuery := { message 0 with viewerId := v }",
        "[(server P).server.server, ServerProof.requestV caller (some (asks v)) (Method.plain.given [])] [])",
        "∃ h t₁ q r₀, FromRun U (viewed g c) (server (viewed g c).stages) h t₁ f q r₀ ∧ q.userId = v ∧ q.userFeatures.mutedUserIds = .list [] ∧ r₀.selected.map idOf = ids ∧ "
        "r₀.filtered.map idOf = removed ∧ viewerOf r₀.query = v ∧ mutedOf r₀.query = muted",
    ],
    CHANGED: ["{ viewed table silent with enter := fun _ _ => entered silent 5 [] }", "{ table with asked := false }"],
}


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
            if text[i] == "(":
                out.append(text[i + 1:j - 1].strip())
            i = j
        else:
            i += 1
    return out, text[i + 1:].strip()


def fields(text, name):
    found = re.findall(rf"^structure {re.escape(name)} .*? where\n(.*?)(?=^\S)", bare(text), re.M | re.S)
    parts = re.split(r"^  (\w+) :", found[0], flags=re.M) if len(found) == 1 else [""]
    return {k: squash(v) for k, v in zip(parts[1::2], parts[2::2])}


def statement(text, name):
    """Without the longer names that the two files use for the same things."""
    found = re.findall(rf"^theorem {name} (.*?) :=\s", bare(text), re.M | re.S)
    return squash(found[0]).replace("ForYou.Entry.", "Entry.").replace("PathProof.Got", "Got") if len(found) == 1 else ""


def statement_problems(root):
    said, inner = statement(read(root / TOP), "viewer_reaches_phoenix"), statement(read(root / CARRIED), "request_carried")
    if not said or not inner:
        return ["the general theorem is not there once"]
    problems = []
    args, body = binders(said)
    if args != ASSUMED or binders(inner)[0] != ASSUMED:
        problems.append("other assumptions about the request")
    if body != SAYS or binders(inner)[1] != SAYS:
        problems.append("it does not end with the viewer of the message")
    for name, wanted in (("Keeps", KEEPS), ("Fresh", FRESH)):
        if fields(read(root / CARRIED), name) != wanted:
            problems.append(f"{name} has other fields")
    for path, texts in TEXTS.items():
        have = squash(bare(read(root / path)))
        problems += [f"{path} does not have once: {text}" for text in texts if have.count(text) != 1]
    for path in [root / TOP, *sorted((root / FOLDER).glob("*.lean"))]:
        text = bare(read(path))
        if bad := re.findall(r"\b(sorry|admit|native_decide|unsafe|axiom|opaque|partial|implemented_by|extern|csimp)\b|linter\.|debug\.|warningAsError|autoImplicit", text):
            problems.append(f"{path.name} uses {bad}")
        if re.search(r"^\s*\w+_items?\s+\w+", text, re.M):
            problems.append(f"{path.name} embeds text")
    return problems


# --- 3. The feeds -----------------------------------------------------------------

def numbers(text):
    return [int(x) for x in re.findall(r"\d+", text)]


def rows_of(text):
    """The posts of `copies`."""
    body = re.search(r"^def copies : Case where\n  muted := \[[\d, ]*\]\n  rows := \[(.*?)\]\n\n", text, re.M | re.S)
    rows = []
    for row in re.findall(r"\{(.*?)\}", body[1]):
        r = {"id": 0, "score": None, "repost": None, "author": 1, "network": None, "hide": False}
        for item in row.split(","):
            key, value = (x.strip() for x in item.split(":="))
            r[key] = {"true": True, "false": False}[value.removeprefix("some ")] if key in ("network", "hide") else int(value.removeprefix("some "))
        rows.append(r)
    return rows


def table_of(text, name):
    """What the service says to each viewer: a list, or None for an error. The key None is everyone else."""
    body = re.search(rf"^def {name} : Graph (?:where\n  muted n :=|:= \{{ muted := fun n =>)(.*)$", text, re.M)[1]
    said = {int(n): None if a.startswith(".error") else numbers(a) for n, a in re.findall(r'if n = (\d+) then (\.ok \[[\d, ]*\]|\.error "\w+")', body)}
    said[None] = numbers(re.search(r"else (\.ok \[[\d, ]*\])", body)[1])
    return said


def once(posts, key):
    kept, removed, seen = [], [], set()
    for p in posts:
        (removed if key(p) in seen else kept).append(p)
        seen.add(key(p))
    return kept, removed


def cut(posts, stays):
    return [p for p in posts if stays(p)], [p for p in posts if not stays(p)]


def request(rows, table, viewer, enter=lambda v: v, asked=True, failed=(), graph=lambda p, muted: p["author"] not in muted, first=False):
    """The feed, the removed posts, and the mutes in the query of the response. `enter` gives the viewer that Phoenix sees. Filters that remove nothing here are left out."""
    n = enter(viewer)
    answer = table.get(n, table[None])
    muted = ([] if not asked else list(failed) if answer is None else answer)
    original = lambda p: p["id"] if p["repost"] is None else p["repost"]
    steps = [lambda l: once(l, lambda p: p["id"]), lambda l: cut(l, lambda p: not (p["network"] is False and p["repost"] is not None)), lambda l: once(l, original)]
    steps.insert(0 if first else 3, lambda l: cut(l, lambda p: graph(p, muted)))
    posts, removed = rows, []
    for step in steps:
        posts, out = step(posts)
        removed = removed + out
    posts = sorted(posts, key=lambda p: p["score"], reverse=True)[:50]
    for step in (lambda l: cut(l, lambda p: not p["hide"]), lambda l: once(l, original)):
        posts, out = step(posts)
        removed = removed + out
    return [p["id"] for p in posts[:35]], [p["id"] for p in removed], n, muted


ORDER = {5: VIEWERS, 9: VIEWERS, 8: OTHERS, 10: OTHERS}
CONTROLS = {"fixed": "feedOf fixed.stages 9", "unasked": "feedOf (viewed unasked silent).stages 5", "changed": "feedOf (viewed changed silent).stages 5"}


def answers(root, **how):
    rows, text, more = rows_of(read(root / CASES)), read(root / EXAMPLE), read(root / CHANGED)
    table = table_of(text, "table")
    out = {v: request(rows, table, v, **how) for v in ORDER}
    return out, {"fixed": request(rows, table, 9, **{**how, "enter": lambda v: 5})[0], "unasked": request(rows, table, 5, **{**how, "asked": False})[0],
                 "changed": request(rows, table_of(more, "changed"), 5, **how)[0]}


def feed_problems(root):
    top, runs, changed = (squash(bare(read(root / p))) for p in (TOP, RUNS, CHANGED))
    found, controls = answers(root)
    problems = []
    for v, path in ORDER.items():
        feed, removed, viewer, muted = found[v]
        proof, call = squash(bare(read(root / path))), f"feedOf (viewed table silent).stages {v}"
        shown = f"Shown table silent {v} {feed} {removed} {muted}"
        run = f"report (runOn table silent (entered silent {v} [])) = some ({feed}, {removed}, {viewer}, {muted}) :="
        said = lambda text: set(re.findall(re.escape(call) + r" = some (\[[\d, ]*\])", text))
        if said(proof) != {str(feed)} or said(top) != {str(feed)} or runs.count(run) != 1 or proof.count(shown + " :=") != 1 or top.count(shown) != 1:
            problems.append(f"viewer {v}: Python gives {found[v]}, and the theorems say something else")
    for name, call in CONTROLS.items():
        if any(re.findall(re.escape(call) + r" = some (\[[\d, ]*\])", text) != [str(controls[name])] for text in (top, changed)):
            problems.append(f"the control {name}: Python gives {controls[name]}, and the theorems say something else")
    return problems


# --- 4. Controls ------------------------------------------------------------------

def test_pipelines():
    """Each altered pipeline must change the answers of these viewers, and of no other. Returns how many there were."""
    right = answers(ROOT)[0]
    wanted = [
        ("the filter does not look at mutes", {"graph": lambda p, muted: True}, {5, 9}),
        ("the filter keeps only muted authors", {"graph": lambda p, muted: p["author"] in muted}, {5, 8, 9, 10}),
        ("the filter reads the post id", {"graph": lambda p, muted: p["id"] not in muted}, {5, 9}),
        ("nobody asks the table", {"asked": False}, {5, 9}),
        ("the query is always for 5", {"enter": lambda v: 5}, {8, 9, 10}),
        ("a failed lookup mutes 7", {"failed": [7]}, {10}),
        # The filter is after the one for reposts. Before it, the removed posts come in another order.
        ("the mutes are looked at first", {"first": True}, {5, 9}),
    ]
    for name, how, changed in wanted:
        now = answers(ROOT, **how)[0]
        if (found := {v for v in ORDER if now[v] != right[v]}) != changed:
            fail(f"{name}: wanted other answers for {sorted(changed)}, found {sorted(found)}")
    return len(wanted)


def test_files(up, tmp):
    """Every altered copy must be refused, for the reason given with it. Returns how many there were."""
    src, root = tmp / "upstream", tmp / "repo"
    for base, target, paths in ((up, src, [*WAY, HYDRATOR, FILTER, INNER, OUTER, FEATURES]), (ROOT, root, [TOP, CASES, *(p for p, _, _ in EMBEDDED)])):
        for path in paths:
            (target / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(base / path, target / path)
    shutil.copytree(ROOT / FOLDER, root / FOLDER)
    every = lambda: upstream_problems(src, root) + statement_problems(root) + feed_problems(root)
    if problems := every():
        fail(problems[0])
    edits = [
        # Upstream: another id, another field, a second writer, a hydrator that is off or in the other pipeline.
        ("is not once in", src, HYDRATOR, ".get_muted_user_ids(query.user_id)", ".get_muted_user_ids(0)"),
        ("is not once in", src, HYDRATOR, "query.user_features.muted_user_ids = hydrated.user_features.muted_user_ids;", "query.user_features.muted_user_ids.extend(hydrated.user_features.muted_user_ids);"),
        ("is not once in", src, FILTER, "!(muted\n", "!(false\n"),
        ("server.rs does not", src, SERVER, "ScoredPostsQuery::new(\n            proto_query.viewer_id,", "ScoredPostsQuery::new(\n            0,"),
        ("query.rs does not", src, QUERY, "                muted_keywords,\n                follower_count,\n", "                muted_keywords,\n                muted_user_ids: vec![7],\n                follower_count,\n"),
        ("has its own enable", src, HYDRATOR, "    fn update(", "    fn enable(&self, _query: &ScoredPostsQuery) -> bool {\n        false\n    }\n\n    fn update("),
        ("Phoenix does not have", src, INNER, "            Box::new(AuthorSocialgraphFilter),\n", ""),
        ("For You has other", src, OUTER, "            Box::new(FrameDismissalQueryHydrator {", "            Box::new(MutedUserIdsQueryHydrator {\n                socialgraph_client,\n            }),\n            Box::new(FrameDismissalQueryHydrator {"),
        ("is assigned in", src, FEATURES, "", "\nfn more(f: &mut UserFeatures) {\n    f.muted_user_ids = vec![];\n}\n"),
        # Premises that would give the goal away, and a weaker conclusion.
        *[("assumptions about the request", root, TOP, "(keep : Keeps s) (e : Method)", f"(keep : Keeps s) ({more}) (e : Method)")
          for more in ("no : False", "ran : ∀ h q, ∃ r t, c.run h q = .ok (StageProof.ResponseV r, []) t", "same : ∀ h q, c.enter h q = c.enter [] q")],
        ("assumptions about the request", root, CARRIED, "(keep : Keeps s) (e : Method)", "(keep : Keeps s) (no : False) (e : Method)"),
        ("does not end with the viewer", root, TOP, "∧ Fresh p'.viewerId q) :=", "∧ Fresh q.userId q) :="),
        ("Keeps has other fields", root, CARRIED, "structure Keeps (s : Live X) : Prop where\n", "structure Keeps (s : Live X) : Prop where\n  none_ : ∀ q : Query X, q.userId ≠ 8\n"),
        ("Fresh has other fields", root, CARRIED, "  user : q.userId = n\n", ""),
        # An `enter` that ignores the request, a service that ignores the viewer, a filter on another query, mutes in the case, messages that differ in more.
        ("Phoenix.lean does not", root, PHOENIX, "enter _ q := entered c q.userId", "enter _ _ := entered c 5"),
        ("Phoenix.lean does not", root, PHOENIX, "(looked g.muted (viewerOf q))", "(looked g.muted 5)"),
        ("Lookup.lean does not", root, LOOKUP, "(replied (muted n))", "(replied (muted 5))"),
        ("Phoenix.lean does not", root, PHOENIX, ".val q.enc, .val (.list cs)]", ".val c.query.enc, .val (.list cs)]"),
        ("Example.lean does not", root, EXAMPLE, "{ copies with muted := [] }", "{ copies with muted := [7] }"),
        ("Example.lean does not", root, EXAMPLE, "{ message 0 with viewerId := v }", "{ message v with viewerId := v }"),
        # Feeds, mutes and posts that do not belong together.
        ("viewer 5:", root, VIEWERS, "stages 5 = some [1, 2]", "stages 5 = some [6, 1, 2]"),
        ("viewer 9:", root, RUNS, "some ([6], [1, 5, 30, 2, 1, 4], 9, [1])", "some ([6], [1, 5, 30, 2, 1, 4], 5, [1])"),
        ("viewer 10:", root, TOP, "Shown table silent 10 [6, 1, 2] [1, 5, 30, 4] []", "Shown table silent 10 [6, 1, 2] [1, 5, 30, 4] [7]"),
        ("viewer 9:", root, EXAMPLE, "if n = 9 then .ok [1]", "if n = 9 then .ok [7]"),
        ("viewer 5:", root, CASES, "{ id := 6, author := 7, score := some 7 }", "{ id := 6, author := 3, score := some 7 }"),
        ("the control fixed", root, TOP, "feedOf fixed.stages 9 = some [1, 2]", "feedOf fixed.stages 9 = some [6]"),
        ("the control changed", root, CHANGED, "if n = 5 then .ok [1]", "if n = 5 then .ok [7]"),
        # Shortcuts.
        ("uses ['sorry']", root, RUNS, "5, [7]) := by decide +kernel", "5, [7]) := by sorry"),
        ("uses ['native_decide']", root, OTHERS, "stages 8 = some [6, 1, 2] := by decide +kernel", "stages 8 = some [6, 1, 2] := by native_decide"),
        ("uses ['axiom']", root, CARRIED, "theorem who_looks_up", "axiom who_looks_up"),
    ]
    for reason, base, path, old, new in edits:
        saved = read(base / path)
        if old and saved.count(old) != 1:
            fail(f"{path} does not have once {old!r}")
        (base / path).write_text(saved.replace(old, new) if old else saved + new, encoding="utf-8")
        found = every()
        if not any(reason in p for p in found):
            fail(f"an altered copy passed or failed for another reason. {old!r} to {new!r}: wanted {reason!r}, found {found}")
        (base / path).write_text(saved, encoding="utf-8")
    if problems := every():
        fail(f"after the controls: {problems[0]}")
    return len(edits)


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    if problems := upstream_problems(up, ROOT):
        fail("; ".join(problems))
    print(f"ok    {len(EMBEDDED)} parsed texts match upstream, and so do the {sum(map(len, WAY.values()))} places on the way of the viewer. Only the hydrator assigns muted_user_ids", flush=True)
    if problems := statement_problems(ROOT):
        fail("; ".join(problems))
    print("ok    the statement is about one call of a method and assumes what is written here. No premise speaks of a finished run, a mute or a post", flush=True)
    if problems := feed_problems(ROOT):
        fail("; ".join(problems))
    found, controls = answers(ROOT)
    print("ok    the theorems say what Python gives: " + "; ".join(f"viewer {v} {feed}, removed {removed}, mutes {muted}" for v, (feed, removed, _, muted) in found.items()), flush=True)
    print("ok    and so do the controls: " + "; ".join(f"{name} {feed}" for name, feed in controls.items()), flush=True)
    with TemporaryDirectory(prefix="viewer-to-feed-") as folder:
        print(f"ok    {test_files(up, Path(folder).resolve())} altered copies are refused, each for its reason", flush=True)
    print(f"ok    {test_pipelines()} altered pipelines change the answers that they should", flush=True)
    print("PASS for the texts and the examples in Python. Lean and Rust did not run, and no request was compared with compiled Rust")


if __name__ == "__main__":
    main()
