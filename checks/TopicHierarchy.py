#!/usr/bin/env python3
"""Check TopicHierarchy.lean against an upstream checkout.

    python3 -B checks/TopicHierarchy.py /path/to/x-algorithm [--text | --rust]

1. The seven texts of TopicHierarchyProof/Source.lean, joined by blank space alone, must be all of `impl TopicIdExpansion`. Altered copies must fail.
2. Upstream's hydrator, filter and candidate-pipeline crate are compiled unmodified, by the functions of checks/TopicHydration.py. Compiled Rust gives the category, the
   supertopic, its expansion and `resolve_first` of every constant and of some other numbers, the expansion of sets, and the published topics. These must be what a separate
   reading of the declaration in Python gives. The named requests go from the client through the hydrator and the filter, and have answers written here beforehand.
3. Lean runs the parsed texts with `Bridge.eval` on the same numbers, sets and requests, with loops that visit a set forwards and backwards. In the filter the four topic
   functions are the texts. Lean must give what Rust gives, and so must the tables of Filters.lean.
4. Nine edited files are compiled as well. Each must change a named answer as stated, and Lean must give what the edited Rust gives.

`--text` stops after step 1, which needs neither Lean nor Rust. `--rust` leaves Lean out: step 2, and the named answers of step 4. Otherwise lean and rustc must be on
PATH. Work happens in a temporary folder. The proofs are not compiled here. VerifyAll.py does that.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import random
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Delivery
import TopicFilter
import TopicHydration
from TopicFilter import ROOT, WORKERS, closure, fail, once, run
from TopicHydration import answer, case, cell

SOURCE = ROOT / "TopicHierarchyProof/Source.lean"
FILTER = "home-mixer/filters/topic_ids_filter.rs"
HEAD = "impl TopicIdExpansion {\n"
NAMES = [("constants", "const SCIENCE_TECHNOLOGY: i64 = "), ("category", "pub fn category_ids(topic_id: i64) -> Option<&'static [i64]> {\n"),
         ("expand", "pub fn expand(topic_ids: &HashSet<i64>) -> HashSet<i64> {\n"), ("production", "pub fn all_production_topic_ids() -> HashSet<i64> {\n"),
         ("resolveFirst", "pub fn resolve_first(topic_id: i64) -> i64 {\n"), ("supertopic", "pub fn supertopic(topic_id: i64) -> i64 {\n"),
         ("expandSupertopic", "pub fn expand_supertopic(topic_id: i64) -> HashSet<i64> {\n")]
ENTRY = re.compile(r'^hierarchy_items? (\w+) r##"(.*?)"##$', re.M | re.S)
# Numbers that are no constant of the block.
UNKNOWN = [0, 1, 42, 43, 99, -1, 1000000000000000000, 1000000000000000005, 1925953013547450369, 2**63 - 1, -2**63]
GROUPS = ["SCIENCE_TECHNOLOGY", "ENTERTAINMENT", "BUSINESS_FINANCE", "SPORTS"]


# --- 1. the texts -------------------------------------------------------------------

def compare(source, upstream):
    """What is wrong with the texts in Lean, given the upstream file."""
    found = ENTRY.findall(source)
    if [n for n, _ in found] != [n for n, _ in NAMES] or len(re.findall(r"^\s*hierarchy_item", source, re.M)) != len(NAMES):
        return ["other names than expected"]
    text = dict(found)
    wrong = [f"{name} begins differently" for name, head in NAMES if not text[name].startswith(head)]
    if len(re.findall(r"\bimpl\b[^{;]*\bTopicIdExpansion\b", upstream)) != 1 or upstream.count(HEAD) != 1 or upstream.count("pub struct TopicIdExpansion;\n") != 1:
        return [*wrong, "TopicIdExpansion is declared differently"]
    rest = upstream.split(HEAD, 1)[1]
    for name, _ in NAMES:
        rest = rest.lstrip()
        if not rest.startswith(text[name]):
            return [*wrong, f"{name} is not the next text of the block"]
        rest = rest[len(text[name]):]
    if not re.match(r"\s*\n}\n", rest):
        wrong.append("the block has more in it")
    return wrong


def check_text(upstream):
    source = SOURCE.read_text()
    if wrong := compare(source, upstream):
        fail("; ".join(wrong))
    text = dict(ENTRY.findall(source))
    missed, altered = [], 0

    def alter(what, s, u):
        nonlocal altered
        altered += 1
        if (s, u) == (source, upstream) or not compare(s, u):
            missed.append(what)
    for name, _ in NAMES:
        at = upstream.index(text[name]) + len(text[name]) // 2
        half = source.index(text[name]) + len(text[name]) // 2
        entry = next(m[0] for m in ENTRY.finditer(source) if m[1] == name)
        alter(f"{name} changed upstream", source, upstream[:at] + "~" + upstream[at + 1:])
        alter(f"{name} changed in Lean", source[:half] + "~" + source[half + 1:], upstream)
        alter(f"{name} missing in Lean", source.replace(entry, ""), upstream)
        alter(f"{name} missing upstream", source, once(upstream, text[name], ""))
        alter(f"an attribute before {name}", source, once(upstream, text[name], "#[cfg(test)]\n    " + text[name]))
    alter("a function at the end", source, once(upstream, text["expandSupertopic"], text["expandSupertopic"] + "\n    fn other() {}"))
    alter("a second block", source, upstream + "\nimpl TopicIdExpansion {}\n")
    # One digit, one name and one arm.
    alter("a digit", source, once(upstream, "const XAI_AI: i64 = 1925953013547450368;", "const XAI_AI: i64 = 1925953013547450369;"))
    alter("a name", source, once(upstream, "Self::XAI_STREAMING => Self::XAI_MOVIES_TV,", "Self::XAI_STREAMING => Self::XAI_MUSIC,"))
    alter("an arm", source, once(upstream, "            Self::XAI_ESPORTS => Self::XAI_GAMING,\n", ""))
    if missed:
        fail(f"these altered copies pass: {missed}")
    return text, altered


# --- the declaration, read in Python ------------------------------------------------

class Tables:
    """`TopicIdExpansion` once more, from the same texts by regular expressions. It shares no code with the Lean reader."""

    def __init__(self, text):
        lines = [line.strip() for line in text["constants"].splitlines() if line.strip()]
        found = [re.fullmatch(r"(?:pub )?const (\w+): i64 = (\d+);", line) for line in lines]
        if not all(found) or len({m[1] for m in found}) != len(found) or len({m[2] for m in found}) != len(found):
            fail("the constants are not as expected")
        self.ids = {m[1]: int(m[2]) for m in found}
        value = lambda s: [self.ids[n] for n in re.findall(r"Self::(\w+)", s)]
        keys = r"((?:\|?\s*Self::\w+\s*)+)=>\s*"
        self.category, self.parent = {}, {}
        for m in re.finditer(keys + r"(?:\{\s*)?Some\(&\[(.*?)\]\)", text["category"], re.S):
            for t in value(m[1]):
                self.category.setdefault(t, value(m[2]))
        for m in re.finditer(keys + r"(?:\{\s*)?(Self::\w+)", text["supertopic"]):
            for t in value(m[1]):
                self.parent.setdefault(t, value(m[2])[0])
        self.asked = value(text["production"].split(".into()")[0])
        if (len(self.ids), len(self.category), len(self.parent), len(self.asked)) != (119, 90, 83, 84):
            fail("the tables have other sizes than expected")

    def members(self, t):
        return self.category.get(t, [t])

    def topic(self, t):
        parent = self.parent.get(t, t)
        return f"{cell(self.category.get(t))}/{parent}/{cell(sorted(self.members(parent)))}/{t}"

    def expand(self, topics):
        return cell(sorted({x for t in topics for x in self.members(t)}))

    def questions(self):
        """Lines for the harness with the answers of the tables."""
        every = [*self.ids.values(), *UNKNOWN]
        r = random.Random(20261224)
        some = [[], *([self.ids[g]] for g in GROUPS), [self.ids[g] for g in GROUPS], [42, 42], every, [*every, *reversed(every)]]
        some += [[r.choice(every) for _ in range(r.randint(1, 12))] for _ in range(40)]
        out = [("T\t" + cell(part := every[i:i + 10]), ";".join(map(self.topic, part))) for i in range(0, len(every), 10)]
        out += [("S\t" + cell(l), self.expand(l)) for l in some]
        return out + [("P\t", self.expand(self.asked))]


# --- the requests -------------------------------------------------------------------

def one(topics, excluded, chosen, every, kept):
    """One post without old labels. The client has `chosen` for PostBased50Pct, the default experiment, and `every` as the unfiltered labels."""
    wire = answer(f1=every, f6=chosen)
    labels = f"{cell(every)}/-" if len(topics) > 6 or excluded else f"{cell(chosen)}/{cell(every)}"
    return case(topics, excluded, [(None, None, wire)]), f"11|{wire}|{labels}|{'#1|' if kept else '|#1'}"


def named(k):
    """Lines with the answers that the unmodified code must give. The last argument of `one` says whether the post is kept."""
    ai, tech, soft, sports, nba, soccer = (k[n] for n in ("XAI_AI", "XAI_TECHNOLOGY", "XAI_SOFTWARE_DEVELOPMENT", "SPORTS", "XAI_NBA", "XAI_SOCCER"))
    premier, champions, politics = k["XAI_PREMIER_LEAGUE"], k["XAI_UEFA_CL"], k["XAI_POLITICS"]
    seven = [k[f"XAI_{n}"] for n in ("NEWS", "AI", "GAMING", "MOVIES_TV", "MUSIC", "CRYPTOCURRENCY", "NBA")]
    return {
        "AI over its supertopic": one([ai], [], [tech], [ai], True),
        "software is no supertopic of AI": one([ai], [], [soft], [ai], False),
        "the supertopic without AI": one([ai], [], [tech], [soft], False),
        "WNBA for NBA": one([nba], [], [k["XAI_WNBA"]], [nba], True),
        "sports for NBA": one([nba], [], [k["XAI_SPORTS_REAL"]], [nba], False),
        "AI in the chosen list": one([ai], [], [ai], [soft], True),
        "AI in the chosen list, sports excluded": one([ai], [sports], [ai], [soft], False),
        "AI in the unfiltered list, sports excluded": one([ai], [sports], [soft], [ai], True),
        "soccer excluded, Champions League": one([], [soccer], [42], [champions], False),
        "soccer excluded, Premier League": one([], [soccer], [42], [premier], True),
        "sports excluded, Premier League": one([], [sports], [42], [premier], False),
        "a group as the only label": one([sports], [], [sports], [sports], False),
        "an excluded group as the only label": one([], [sports], [sports], [sports], False),
        "an unknown topic": one([42], [], [42], [ai], True),
        "an unknown topic in the unfiltered list alone": one([42], [], [ai], [42], False),
        "seven topics, politics": one(seven, [], [ai], [politics], False),
        "seven topics, politics and an unknown label": one(seven, [], [politics], [politics, 42], True),
        "seven topics, a group as a label": one(seven, [], [politics], [sports], True),
        "seven topics, NBA": one(seven, [], [politics], [nba], True),
        "the lookups of AI": (f"T\t{ai}", f"{ai}/{tech}/{tech}/{ai}"),
        "the lookups of 42": ("T\t42", "-/42/42/42"),
        "soccer and 42 twice": (f"S\t{soccer}+42+{soccer}+42",
                                cell(sorted([42, soccer, champions, *(k[f"XAI_{n}"] for n in ("BUNDESLIGA", "LA_LIGA", "LIGUE1", "UEFA_EL", "UEFA_ECL"))]))),
    }


SIZES = {"one to six topics": 70, "more than six topics": 40, "excluded topics": 40, "one to six and excluded": 30, "more than six and excluded": 20}


def drawn(tables):
    """Random requests by kind, with labels near the topics. The same ones every time."""
    r = random.Random(706805)
    every = [*tables.ids.values(), 42, 43]
    out = []
    for kind, count in SIZES.items():
        for _ in range(count):
            asked = r.sample(every, r.randint(1, 6)) if "one to six" in kind else r.sample(every, r.randint(7, 9)) if "more than six" in kind else []
            excluded = r.sample(every, r.randint(1, 3)) if "excluded" in kind else []
            near = [*asked, *excluded]
            for t in [*asked, *excluded]:
                parent = tables.parent.get(t, t)
                near += [parent, r.choice(tables.members(t)), r.choice(tables.members(parent)), r.choice(tables.members(parent))]
            if not asked:
                near += r.sample(every, 8)
            labels = lambda: None if (x := r.random()) < .1 else [] if x < .15 else r.sample(near, r.randint(1, 2)) + ([r.choice(every)] if r.random() < .3 else [])
            posts = []
            for _ in range(5):
                lists = {f: l for f in ("f1", "f5", "f6") if (l := labels()) is not None}
                old = r.choice([None, None, [r.choice(near)]])
                posts.append((old, None, r.choice([TopicHydration.LOST, TopicHydration.NOTHING]) if r.random() < .1 else answer(**lists)))
            out.append((kind, case(asked, excluded, posts, id=r.choice(["?", "?", "PostBased75Pct", "Unfiltered"]))))
    return out


# --- 2. Rust ------------------------------------------------------------------------

ASK = r'''
type Topic = filters::topic_ids_filter::TopicIdExpansion;
fn sorted(s: std::collections::HashSet<i64>) -> String { let mut v: Vec<i64> = s.into_iter().collect(); v.sort(); cell(&Some(v)) }
/// Category, supertopic, `expand_supertopic` and `resolve_first` of one number.
fn topic(t: i64) -> String {
    format!("{}/{}/{}/{}", cell(&Topic::category_ids(t).map(|l| l.to_vec())), Topic::supertopic(t), sorted(Topic::expand_supertopic(t)), Topic::resolve_first(t)) }
fn any(line: &str) -> String {
    match line.split_once('\t') {
        Some(("T", l)) => ids(l).into_iter().map(topic).collect::<Vec<_>>().join(";"),
        Some(("S", l)) => sorted(Topic::expand(&ids(l).into_iter().collect())),
        Some(("P", _)) => sorted(Topic::all_production_topic_ids()),
        _ => case(line),
    }
}
'''


def harness():
    """The harness of checks/TopicHydration.py, which also answers questions about topics."""
    text = once(TopicHydration.MAIN, "fn main() {\n", ASK + "fn main() {\n")
    return once(text, 'println!("{}", case(&line.unwrap()));', 'println!("{}", any(&line.unwrap()));')


def by_rust(binary, name, lines):
    out = Delivery.run([binary], binary.parent, input="\n".join(lines) + "\n").split("\n")[:-1]
    if len(out) != len(lines) or any(len(a.split("\t")) != (7 if is_request(c) else 1) for c, a in zip(lines, out)):
        fail(f"{name}: Rust gives {len(out)} answers for {len(lines)} lines, or other columns")
    return out


def is_request(line):
    return line[:2] not in ("T\t", "S\t", "P\t")


def shown(line):
    """What the named answers state of an answer of Rust. For a request that is `enable`, the lookups, the labels, and the kept and the removed posts."""
    cells = line.split("\t")
    return "|".join(cells[2:]) if len(cells) == 7 else line


# --- 3. Lean ------------------------------------------------------------------------

DRIVER = r"""
import TopicFilterProof.Tables
import TopicHydrationProof.Context
import TopicHierarchyProof.Context
namespace TopicHierarchy.Driver
open Bridge
open TopicFilter (Post postsV published)
open TopicHydration (Request Kind Answer Look Table hydrated chosen)

@MODEL@

/-- The constants with their values, and the trees of the six functions. -/
structure Texts where
  consts : List (String × Val Unit)
  category : Rs
  expand : Rs
  production : Rs
  resolveFirst : Rs
  supertopic : Rs
  expandSupertopic : Rs

/-! ## The functions, by these texts

The contexts of `Context.lean`, but an edited text may call `category_ids` and `supertopic` also where the published one does not. -/

def small (t : Texts) : Ctx Unit := { fm := fm, consts := t.consts }
def more (t : Texts) : Ctx Unit := { small t with
  fns := [("Self::category_ids", callFn (small t) "Self" t.category), ("Self::supertopic", callFn (small t) "Self" t.supertopic)]
  meths := [("into", false, into)] }
def expandBy (t : Texts) (order : List Int → List Int) : TopicFilter.Linked Unit :=
  callFn { more t with meths := [("visited'", false, visited order)] } "Self" t.expand
def productionBy (t : Texts) (order : List Int → List Int) : TopicFilter.Linked Unit := callFn { more t with fns := [("Self::expand", expandBy t order)] } "Self" t.production
/-- What the filter is linked against, with the topic functions by their texts. -/
def filterBy (t : Texts) (order : List Int → List Int) (stats : Bool) : Ctx Unit := { TopicFilter.ctx fm published stats with
  fns := [("TopicIdExpansion::expand", expandBy t order), ("TopicIdExpansion::all_production_topic_ids", productionBy t order),
    ("TopicIdExpansion::expand_supertopic", callFn (more t) "Self" t.expandSupertopic), ("TopicIdExpansion::category_ids", callFn (small t) "Self" t.category),
    ("slice::from_ref", TopicFilter.fromRef), ("global_stats_receiver", TopicFilter.statsFn stats)] }

/-! ## Reading and writing -/
@CELLS@

def text : List Int → String
  | [] => "."
  | l => "+".intercalate (l.map toString)
def sorted (l : List Int) : List Int := (l.toArray.qsort fun a b => decide (a < b)).toList
/-- A list keeps its order. A set is sorted, and a member that is in it twice is written twice. -/
def ids : Option (Val Unit) → String
  | some .none => "-"
  | some (.some (.list vs)) => ((TopicFilter.idsOf vs).map text).getD "?"
  | some (.set vs) => ((TopicFilter.idsOf vs).map fun l => text (sorted l)).getD "?"
  | some (.int .i64 n) => toString n
  | _ => "stuck"
def topic (f : Int → List (Option (Val Unit))) (s : String) : String :=
  ";".intercalate (((list s).getD []).map fun n => "/".intercalate ((f n).map ids))
def setOf (l : List Int) : Option (Val Unit) := some (TopicFilter.setV l.eraseDups)
def idV (n : Int) : Val Unit := TopicFilter.idV n

/-- The runs, all of which must agree. With `same` these are the texts of `Source.lean`, and the last ones are the runs in the theorems and the tables of `Filters.lean`. -/
def answer (t : Texts) (same : Bool) (line' : String) : String := match line'.splitOn "\t" with
  | ["T", s] => "\t".intercalate <|
    [topic (fun n => [run (small t) t.category [idV n], run (small t) t.supertopic [idV n], run (more t) t.expandSupertopic [idV n], run (more t) t.resolveFirst [idV n]]) s] ++
    if same then
      [topic (fun n => [run (tableCtx fm) Src.category [idV n], run (tableCtx fm) Src.supertopic [idV n], run (expandSupertopicCtx fm) Src.expandSupertopic [idV n],
          run (tableCtx fm) Src.resolveFirst [idV n]]) s,
        topic (fun n => [some (optV TopicFilter.idsV (XFilters.categoryIds n)), some (idV (XFilters.supertopic n)), setOf (XFilters.expandSupertopic n), some (idV n)]) s]
    else []
  | ["S", s] =>
    let l := (list s).getD []
    let set : Val Unit := TopicFilter.setV l
    "\t".intercalate <| [ids (runBy (expandBy t id) set), ids (runBy (expandBy t List.reverse) set)] ++
      if same then [ids (run (expandCtx fm List.reverse) Src.expand [set]), ids (setOf (XFilters.expand l))] else []
  | ["P", _] => "\t".intercalate <| [ids (runNone (productionBy t id)), ids (runNone (productionBy t List.reverse))] ++
      if same then [ids (run (productionCtx fm List.reverse) Src.production []), ids (setOf XFilters.allProduction)] else []
  | [topics, excluded, id', overrides, seen, posts, looks] =>
    let q : Request Unit := { topics := (list topics).getD [], excluded := (list excluded).getD [], id := id', overrides }
    let table : Table := fun raw => if raw == overrides then (parts "+" seen).map pair else []
    let cs := (parts ";" posts).map post
    let vals := (parts ";" looks).map look
    let after := TopicHydration.runApply fm table TopicHydration.Src.apply q cs vals
    let on := TopicHydration.runEnable fm TopicHydration.Src.enable q
    let on' := TopicFilter.runEnable fm published false TopicFilter.Src.enable q.ask
    let byText := fun (order : List Int → List Int) (stats : Bool) => line on on' after
      (after.bind fun posts => run (filterBy t order stats) TopicFilter.Src.filter [TopicFilter.selfV, q.ask.enc, posts])
    let hs := hydrated (chosen table q) cs vals
    "\t".intercalate <| [byText id true, byText List.reverse false] ++
      if same then [line on on' after (TopicHydration.runBoth fm table (fromText List.reverse) true TopicHydration.Src.apply TopicFilter.Src.filter q cs vals),
        line on on' (some (postsV hs)) (some (TopicFilter.resultV (TopicFilter.outcome published q.ask hs)))] else []
  | _ => "no request"
where
  runBy (f : TopicFilter.Linked Unit) (v : Val Unit) : Option (Val Unit) := match f [.val v] [] with
    | .ok r _ => some r
    | _ => none
  runNone (f : TopicFilter.Linked Unit) : Option (Val Unit) := match f [] [] with
    | .ok r _ => some r
    | _ => none

/-- The lines, the folder of the texts, and whether they have to be those of `Source.lean`. -/
def main (args : List String) : IO Unit := do
  let [cases, folder, same] := args | throw (IO.userError "three arguments")
  let read (name : String) (parse : String → Option Rs) : IO Rs := do
    let some r := parse (← IO.FS.readFile s!"{folder}/{name}") | throw (IO.userError s!"{name} is outside the fragment")
    return r
  let constants ← read "constants" parseItems
  let category ← read "category" parseItem
  let expand ← read "expand" parseItem
  let production ← read "production" parseItem
  let resolveFirst ← read "resolveFirst" parseItem
  let supertopic ← read "supertopic" parseItem
  let expandSupertopic ← read "expandSupertopic" parseItem
  let own := constants == Src.constants && category == Src.category && expand == Src.expand && production == Src.production && resolveFirst == Src.resolveFirst &&
    supertopic == Src.supertopic && expandSupertopic == Src.expandSupertopic
  if same == "same" && !own then throw (IO.userError "not the trees of Source.lean")
  let t : Texts := { consts := (constantRows constants).map constantV, category, expand, production, resolveFirst, supertopic, expandSupertopic }
  for c in (← IO.FS.readFile cases).splitOn "\n" do
    IO.println (answer t (same == "same") c)
end TopicHierarchy.Driver
def main (args : List String) : IO Unit := TopicHierarchy.Driver.main args
"""


def compile_lean(tmp):
    """What the driver imports, and the driver."""
    lib = tmp / "lib"

    def build(module):
        name = module.replace(".", "/")
        target = lib / f"{name}.olean"
        target.parent.mkdir(parents=True, exist_ok=True)
        done = run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", target, ROOT / f"{name}.lean"], ROOT, LEAN_PATH=str(lib))
        if done.returncode:
            fail(f"{module} does not compile\n{done.stdout[:3000]}")

    order = []
    for module in ("TopicHydrationProof.Context", "TopicHierarchyProof.Context", "TopicFilterProof.Tables"):
        closure(module, order)
    # Filters.lean is long and imports nothing from here. Only the tables need it.
    with ThreadPoolExecutor(2) as pool:
        long = pool.submit(build, "Filters")
        for module in order:
            if module not in ("Filters", "TopicFilterProof.Tables"):
                build(module)
        long.result()
    build("TopicFilterProof.Tables")
    # The numbers without meaning are those of checks/TopicFilter.py, and the cells are those of checks/TopicHydration.py.
    model = TopicFilter.DRIVER[TopicFilter.DRIVER.index("/-- No floating-point"):TopicFilter.DRIVER.index("abbrev Row")]
    cells = TopicHydration.DRIVER[TopicHydration.DRIVER.index("def kindAt"):TopicHydration.DRIVER.index("/-- What the texts give")]
    (tmp / "Main.lean").write_text(DRIVER.replace("@MODEL@", model.strip()).replace("@CELLS@", cells.strip()))
    return lib


def by_lean(tmp, lib, name, texts, lines, theirs, same):
    """The same for Lean. For a request it gets the experiment id, the overrides and the lookups from Rust, and not the labels or the two lists."""
    folder = tmp / f"lean-{name}"
    folder.mkdir()
    for own, _ in NAMES:
        (folder / own).write_bytes(texts[own].encode())
    rows = []
    for c, a in zip(lines, theirs):
        if is_request(c):
            _, topics, excluded, _, overrides, posts, _ = c.split("\t")
            id, seen, _, looks, *_ = a.split("\t")
            c = "\t".join([topics, excluded, id, "" if overrides == "?" else overrides, seen, posts, looks])
        rows.append(c)

    def part(i):
        some = rows[i::WORKERS]
        if not some:
            return []
        (folder / f"cases{i}").write_text("\n".join(some))
        done = run(["lean", "--run", tmp / "Main.lean", folder / f"cases{i}", folder, "same" if same else "edited"], tmp, LEAN_PATH=str(lib))
        out = done.stdout.split("\n")[:-1]
        if done.returncode or len(out) != len(some):
            fail(f"{name}: Lean gives {len(out)} answers for {len(some)} lines\n{done.stdout[-2000:]}")
        return out

    with ThreadPoolExecutor(WORKERS) as pool:
        parts = list(pool.map(part, range(WORKERS)))
    out = [parts[i % WORKERS][i // WORKERS].split("\t") for i in range(len(lines))]
    for c, cells in zip(lines, out):
        if len(cells) != (1 + 2 * same if c.startswith("T\t") else 2 + 2 * same) or len(set(cells)) != 1:
            fail(f"{name}: the runs in Lean differ\n{c}\n{cells}")
    return [cells[0] for cells in out]


def differ(name, lines, theirs, ours):
    for c, a, b in zip(lines, theirs, ours):
        cells = a.split("\t")
        if ("|".join([cells[2], *cells[4:]]) if is_request(c) else a) != b:
            fail(f"{name}\n{c}\nRust {a}\nLean {b}")


# --- 4. the edits -------------------------------------------------------------------

# Name, text, old, new, the line that shows it, and the answer of the edited code to it: whether the post is kept, or the answer itself.
EDITS = [
    ("AI has the number 42", "constants", "const XAI_AI: i64 = 1925953013547450368;", "const XAI_AI: i64 = 42;", "the lookups of 42", "42/{tech}/{tech}/42"),
    ("soccer has the Premier League", "category", "Self::XAI_SOCCER => Some(&[\n", "Self::XAI_SOCCER => Some(&[\n                Self::XAI_PREMIER_LEAGUE,\n",
     "soccer excluded, Premier League", False),
    ("AI has no supertopic", "supertopic", "Self::XAI_AI\n            | Self::XAI_SOFTWARE_DEVELOPMENT", "Self::XAI_SOFTWARE_DEVELOPMENT", "AI over its supertopic", False),
    ("a topic without a category is replaced", "expand", "expanded.insert(topic_id);", "expanded.insert(Self::XAI_AI);", "seven topics, NBA", False),
    ("a group is in its own expansion", "expand", "Some(ids) => {\n", "Some(ids) => {\n                    expanded.insert(topic_id);\n", "seven topics, a group as a label", False),
    ("politics is not published", "production", "            Self::XAI_POLITICS,\n", "", "seven topics, politics", True),
    ("the topic instead of its supertopic", "expandSupertopic", "Self::category_ids(st)", "Self::category_ids(topic_id)", "AI over its supertopic", False),
    ("two steps up", "expandSupertopic", "Self::supertopic(topic_id)", "Self::supertopic(Self::supertopic(topic_id))", "sports for NBA", True),
    ("resolve_first gives the supertopic", "resolveFirst", "{\n        topic_id\n", "{\n        Self::supertopic(topic_id)\n", "the lookups of AI", "{ai}/{tech}/{tech}/{tech}"),
]


def edited(upstream, texts):
    """For each edit the upstream file and the seven texts after it."""
    out = []
    for _, own, old, new, _, _ in EDITS:
        changed = once(texts[own], old, new)
        out.append((once(upstream, texts[own], changed), {**texts, own: changed}))
    return out


def turned(line, kept):
    """The named answer to a request with one post, after the decision on the post is turned."""
    head = line.rsplit("|", 2)[0]
    if line != f"{head}|{'|#1' if kept else '#1|'}":
        fail(f"an edit does not turn {line}")
    return f"{head}|{'#1|' if kept else '|#1'}"


# --- all of it ----------------------------------------------------------------------

def tally(some, answers):
    """Kept and removed posts by kind of request."""
    seen = Counter()
    for (kind, _), a in zip(some, answers):
        *_, kept, gone = a.split("\t")
        seen[kind, "kept"] += len(kept.split())
        seen[kind, "removed"] += len(gone.split())
    for kind in SIZES:
        if min(seen[kind, "kept"], seen[kind, "removed"]) < 5:
            fail(f"{kind}: {seen[kind, 'kept']} kept and {seen[kind, 'removed']} removed")
    return seen


def main():
    if not 2 <= len(sys.argv) <= 3 or sys.argv[2:] not in ([], ["--text"], ["--rust"]):
        raise SystemExit(__doc__)
    mode = "".join(sys.argv[2:])
    up = Path(sys.argv[1]).resolve()
    # Every file that is compiled has its pinned digest there.
    src = TopicHydration.load(up)
    upstream = (up / FILTER).read_text()
    if upstream != src[FILTER]:
        fail(f"{FILTER} changed while it was read")
    texts, altered = check_text(upstream)
    tables, changes = Tables(texts), edited(upstream, texts)
    print(f"ok    7 texts are the whole block upstream, and {altered} altered copies are not", flush=True)
    if mode == "--text":
        print("PASS for the texts only. Lean and Rust did not run")
        return
    k = tables.ids
    fixed, asked, some = named(k), tables.questions(), drawn(tables)
    lines = [c for c, _ in fixed.values()] + [c for c, _ in asked] + [c for _, c in some]
    TopicHydration.MAIN = harness()
    with TemporaryDirectory(prefix="topic-hierarchy-") as folder:
        tmp = Path(folder).resolve()

        def rust():
            base = TopicHydration.rust_base(up, tmp)
            return base, TopicHydration.rust_binary(up, base, tmp, "published", src)
        with ThreadPoolExecutor(2) as pool:
            first, lean = pool.submit(rust), None if mode else pool.submit(compile_lean, tmp)
            (base, binary), lib = first.result(), lean and lean.result()

        theirs = by_rust(binary, "published", lines)
        for (name, (c, expected)), a in zip(fixed.items(), theirs):
            if shown(a) != expected:
                fail(f"{name}: Rust gives {shown(a)} and not {expected}\n{c}")
        for (c, expected), a in zip(asked, theirs[len(fixed):]):
            if a != expected:
                fail(f"the tables read in Python differ from Rust\n{c}\nRust   {a}\nPython {expected}")
        seen = tally(some, theirs[len(fixed) + len(asked):])
        print(f"ok    compiled Rust gives the {len(fixed)} named answers, and the tables of the text for {len(k)} constants, {len(UNKNOWN)} other numbers and "
              f"{sum(c.startswith('S') for c, _ in asked)} sets", flush=True)
        if lib:
            differ("published", lines, theirs, by_lean(tmp, lib, "published", texts, lines, theirs, True))
            print(f"ok    the texts run in Lean, forwards and backwards, and the tables of Filters.lean agree with Rust on all of these and on {len(some)} random requests", flush=True)
        for kind in SIZES:
            print(f"      {kind}: {seen[kind, 'kept']} posts kept, {seen[kind, 'removed']} removed", flush=True)

        # The numbers, a few sets and a few random requests of each kind beside the named lines.
        few = [c for c, _ in fixed.values()] + [c for i, (c, _) in enumerate(asked) if c[0] != "S" or i % 8 == 0] + [c for i, (_, c) in enumerate(some) if i % 20 == 0]
        before = dict(zip(lines, map(shown, theirs)))
        with ThreadPoolExecutor(WORKERS) as pool:
            binaries = list(pool.map(lambda i: TopicHydration.rust_binary(up, base, tmp, f"edit{i}", {**src, FILTER: changes[i][0]}), range(len(EDITS))))
        for i, (name, _, _, _, at, expected) in enumerate(EDITS):
            line, old = fixed[at]
            expected = turned(old, expected) if isinstance(expected, bool) else expected.format(ai=k["XAI_AI"], tech=k["XAI_TECHNOLOGY"])
            now = by_rust(binaries[i], name, few)
            got = shown(now[few.index(line)])
            if got != expected or got == old:
                fail(f"{name}: the edited Rust gives {got} for {at!r}, not {expected}")
            if lib:
                differ(name, few, now, by_lean(tmp, lib, f"edit{i}", changes[i][1], few, now, False))
            print(f"ok    {name}: {sum(shown(a) != before[c] for c, a in zip(few, now))} of {len(few)} answers change{', and Lean gives the same ones' if lib else ''}", flush=True)
    print("PASS for Rust only. Lean did not run" if mode else "PASS")


if __name__ == "__main__":
    main()
