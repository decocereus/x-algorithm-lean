#!/usr/bin/env python3
"""Regression tests for `source` evidence about Python and Scala. See notes/SourceEvidence.md.

    python3 -B Inventory/test_source_evidence.py                 rules only, a second
    python3 -B Inventory/test_source_evidence.py --lean          also compile and audit fixtures, minutes
    python3 -B Inventory/test_source_evidence.py --lean --source DIR   also check the registered claims

Fixtures go through the same functions as a full run: compile, kernel replay, audit, claim check.
Everything is written to a temporary directory.
"""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import shutil
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(ROOT), str(ROOT / "Inventory")]
import VerifyAll  # noqa: E402
import inventory  # noqa: E402

SOURCE = None
PY = '''import math

LIMIT = 3


def helper(x):
    return x + LIMIT


def score(x):
    return helper(x) * 2


class Box:
    """A box."""

    def __init__(self, x):
        self.x = x

    def forward(self, y):
        return self.x + y


class Other:
    size = 1

    def forward(self, y):
        return y
'''
SCALA = '''package a

trait Rule {
  def apply(x: Int, y: Map[Int, Int] = Map.empty): Int
}

object First extends Rule {
  val Limit = 10

  // def helper(x: Int): Int = { 0 }
  private def helper(x: Int): Int = {
    x + Limit
  }

  override def apply(x: Int, y: Map[Int, Int]): Int = {
    val note = "def helper(x: Int)"
    helper(x) + Tools.twice(x)
  }

  def long(x: Int): Int = x
    .max(3)
}
'''
TOOLS = '''package a

object Tools {
  def twice(x: Int): Int = {
    x * 2
  }

  def unused(x: Int): Int = {
    x
  }
}
'''


def part(text, first, last):
    """Whole lines of text from the one starting with first to the next one equal to last."""
    lines = text.splitlines(keepends=True)
    start = next(i for i, line in enumerate(lines) if line.startswith(first))
    return "".join(lines[start:next(i for i in range(start, len(lines)) if lines[i] == last + "\n") + 1])


HELPER, SCORE = part(PY, "def helper", "    return x + LIMIT"), part(PY, "def score", "    return helper(x) * 2")
APPLY, PRIVATE = part(SCALA, "  override def apply", "  }"), part(SCALA, "  private def helper", "  }")
TWICE, UNUSED = part(TOOLS, "  def twice", "  }"), part(TOOLS, "  def unused", "  }")


class Rules(unittest.TestCase):
    """The claim check on made-up audit reports and a made-up source tree."""

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.write("m.py", PY)
        self.write("First.scala", SCALA)
        self.write("Tools.scala", TOOLS)
        self.write("rules.strato", "def f(x: Int): Int = x\n")

    def write(self, name, text):
        (self.root / name).write_bytes(text.encode())

    def check(self, runs, sources, texts, language="python", passes=True, parsed=None, **claim):
        """(problems, evidence, discharged) of one claim whose theorems have these runs."""
        theorems = {f"t{i}": {"sources": [], "runs": [{"language": language, **r} for r in rs]} for i, rs in enumerate(runs)}
        parsed = {n: {"language": language, "text": t} for n, t in texts.items()} if parsed is None else parsed
        lean = {"M": {"errors": [], "local": ["M"], "theorems": theorems, "embedded": {}, "parsed": parsed}}
        claim = {"id": "c", "level": "source", "theorems": list(theorems), "sources": sources,
                 "says": "x", "gaps": "x", "check": "checks/M.py", "discharges": ["o"], **claim}
        claim = {k: v for k, v in claim.items() if v is not None}
        checks = {"checks/M.py": {"ok": passes, "opened": sorted(sources)}}
        review = {"module": "M", "claim": "c", "check": "checks/M.py", "theorems": list(theorems), "sources": sources}
        evidence, problems, _, done = VerifyAll.check_claims(
            {"M": [claim]}, lean, checks, inventory.Source(self.root, []), {"o"}, {"o": review})
        return problems, evidence, done

    def accepts(self, *args, **kw):
        problems, evidence, done = self.check(*args, **kw)
        self.assertEqual(problems, [])
        self.assertEqual(set(evidence.values()), {"source"})
        self.assertEqual(done, {"o"})

    def rejects(self, message, *args, **kw):
        problems, evidence, done = self.check(*args, **kw)
        self.assertIn(message, " ".join(problems))
        self.assertEqual((evidence, done), ({}, set()))

    # Python.

    def score(self, texts, items=("score",), call="score", **kw):
        return [[{"call": call, "texts": list(texts)}]], {"m.py": list(items)}, texts

    def test_python_accepts(self):
        self.accepts(*self.score({"all": PY}))
        self.accepts(*self.score({"h": HELPER, "s": SCORE}))

    def test_python_reach_is_not_a_run(self):
        self.rejects("runs the exact source of helper", *self.score({"all": PY}, ("score", "helper")))
        self.rejects("t0 does not run", *self.score({"all": PY}, ("helper",)))
        self.rejects("t0 does not run", [[]], {"m.py": ["score"]}, {"all": PY})
        runs, sources, texts = self.score({"all": PY})
        self.rejects("t1 does not run", runs + [[]], sources, texts)

    def test_python_text_must_be_exact(self):
        for text in (SCORE.replace("* 2", "* 3"), SCORE.rstrip("\n")[:-1], SCORE[1:], SCORE + "\n\nx = 1\n",
                     "\n".join(SCORE.split("\n")[1:]), "", "\n"):
            self.rejects("t0 does not run", *self.score({"s": text}))
        self.rejects("t0 does not run", *self.score({"p": "class Other:\n    size = 1\n", "s": SCORE}))
        self.rejects("t0 does not run", *self.score({"s": SCORE, "p": "    size = 1\n    return y\n"}))

    def test_python_rejects_substitutes(self):
        self.rejects("t0 does not run", *self.score({"h": "def helper(x):\n    return 0\n", "s": SCORE}))
        self.rejects("t0 does not run", *self.score({"s": SCORE, "h": HELPER}))  # Out of order.
        self.rejects("t0 does not run", *self.score({"s": SCORE, "again": SCORE}))
        self.rejects("t0 does not run", *self.score({"h": HELPER}))  # The text does not define it.
        runs, sources, texts = self.score({"s": SCORE})
        self.rejects("t0 does not run", runs, sources, texts, parsed={})
        self.rejects("t0 does not run", runs, sources, texts, parsed={"s": {"language": "scala", "text": SCORE}})

    def test_python_stale_source(self):
        self.write("m.py", PY.replace("* 2", "* 3"))
        self.rejects("t0 does not run", *self.score({"all": PY}))
        self.write("m.py", PY.replace("\n", "\r\n"))
        self.rejects("t0 does not run", *self.score({"all": PY}))
        self.write("m.py", PY + "score = helper\n")
        self.rejects("t0 does not run", *self.score({"s": SCORE}))
        self.write("m.py", PY + "\n\n" + SCORE)
        self.rejects("t0 does not run", *self.score({"s": SCORE}))
        self.write("m.py", PY + "x = (\n")
        self.rejects("t0 does not run", *self.score({"s": SCORE}))
        (self.root / "m.py").unlink()
        self.rejects("no upstream file", *self.score({"s": SCORE}))

    def test_python_classes(self):
        init, forward = ({"call": f"Box.{m}", "texts": ["all"]} for m in ("__init__", "forward"))
        self.accepts([[init], [forward]], {"m.py": ["Box"]}, {"all": PY})
        self.rejects("runs the exact source of Box", [[forward]], {"m.py": ["Box"]}, {"all": PY})
        self.rejects("t0 does not run", [[forward]], {"m.py": ["forward"]}, {"all": PY})  # Whose?
        self.rejects("t0 does not run", [[{"call": "Other.forward", "texts": ["all"]}]], {"m.py": ["Other"]}, {"all": PY})
        self.rejects("t0 does not run", [[{"call": "Box.missing", "texts": ["all"]}]], {"m.py": ["Box"]}, {"all": PY})

    # Scala.

    def apply(self, texts, sources=None, call="apply", linked=None):
        linked = [n for n in texts if n != call] if linked is None else linked
        return [[{"call": call, "texts": linked}]], sources or {"First.scala": ["apply"]}, texts, "scala"

    def test_scala_accepts(self):
        self.accepts(*self.apply({"apply": APPLY}))
        self.accepts(*self.apply({"apply": APPLY, "h": PRIVATE, "l": "  val Limit = 10\n", "t": TWICE, "u": UNUSED},
                                 {"First.scala": ["apply", "helper", "Limit"], "Tools.scala": ["twice"]}))

    def test_scala_link_must_be_used(self):
        self.rejects("runs the exact source of unused", *self.apply(
            {"apply": APPLY, "u": UNUSED}, {"First.scala": ["apply"], "Tools.scala": ["unused"]}))
        self.rejects("runs the exact source of twice", *self.apply(
            {"apply": APPLY}, {"First.scala": ["apply"], "Tools.scala": ["twice"]}))

    def test_scala_link_with_two_definitions(self):
        self.write("Tools.scala", TOOLS + "object More {\n  def twice(x: Int): Int = {\n    0\n  }\n}\n")
        texts = {"apply": APPLY, "t": TWICE}
        self.accepts(*self.apply(texts))
        self.rejects("runs the exact source of twice", *self.apply(texts, {"First.scala": ["apply"], "Tools.scala": ["twice"]}))

    def test_scala_rejects_substitutes(self):
        self.rejects("t0 does not run", *self.apply({"apply": APPLY, "h": PRIVATE.replace("+", "-")}))
        self.rejects("t0 does not run", *self.apply({"apply": APPLY, "t": TWICE.replace("* 2", "* 3")}))
        self.rejects("t0 does not run", *self.apply({"apply": APPLY.replace("+", "-")}))
        self.rejects("t0 does not run", *self.apply({"apply": APPLY}, linked=["gone"]))

    def test_scala_text_must_be_a_whole_member(self):
        self.rejects("t0 does not run", *self.apply({"apply": "  def long(x: Int): Int = x\n"}, {"First.scala": ["long"]}))
        self.rejects("t0 does not run", *self.apply({"apply": APPLY[2:]}))
        self.rejects("t0 does not run", *self.apply({"apply": APPLY + PRIVATE}))
        self.write("First.scala", SCALA.replace(PRIVATE, "").replace("  // def helper(x: Int): Int = { 0 }\n", f"/*\n{PRIVATE}*/\n"))
        self.rejects("t0 does not run", *self.apply({"apply": PRIVATE}, {"First.scala": ["helper"]}))

    def test_scala_stale_or_ambiguous_source(self):
        self.write("First.scala", SCALA.replace("helper(x) +", "helper(x) -"))
        self.rejects("t0 does not run", *self.apply({"apply": APPLY}))
        self.write("First.scala", SCALA + "object Second {\n  def apply(x: Int): Int = x\n}\n")
        self.rejects("t0 does not run", *self.apply({"apply": APPLY}))

    # Any language.

    def test_other_languages(self):
        self.rejects("t0 does not run", [[{"call": "f", "texts": ["f"]}]], {"rules.strato": ["f"]},
                     {"f": "def f(x: Int): Int = x\n"}, "strato")
        self.rejects("one language", [[{"call": "score", "texts": ["all"]}]],
                     {"m.py": ["score"], "First.scala": ["apply"]}, {"all": PY})

    def test_claim_needs_items_and_a_check(self):
        runs, _, texts = self.score({"all": PY})
        self.rejects("names no item", runs, {"m.py": []}, texts)
        self.rejects("no check None", *self.score({"all": PY}), check=None)
        self.rejects("no check checks/Other.py", *self.score({"all": PY}), check="checks/Other.py")
        problems, evidence, done = self.check(*self.score({"all": PY}), passes=False)
        self.assertEqual((problems, set(evidence.values()), done), ([], {"model"}, set()))


class Stub:
    """A source in which every claimed item exists. The text of a file is its path."""

    def __init__(self, paths):
        self.paths = sorted(paths)

    def text(self, path):
        return path

    def defines(self, path, item):
        return True

    def spans(self, path, item):
        return [path]


class Reviews(unittest.TestCase):
    """The committed claims and reviews. Audit, comparisons and source are stand-ins that find nothing wrong,
    so only the rule under test can stop a target from being closed."""

    def setUp(self):
        self.claims = VerifyAll.read_claims(ROOT)
        areas = json.loads((ROOT / "Inventory/areas.json").read_text())
        self.targets = {name: text for area in areas for name, text in area["obligations"].items()}
        self.reviewed, problems = VerifyAll.read_reviewed(ROOT)
        self.assertEqual(problems, [])
        listed = [(m, c) for m, cs in self.claims.items() for c in cs]
        self.source = Stub({p for _, c in listed for p in c["sources"]})
        self.checks = {c["check"]: {"ok": True, "opened": self.source.paths} for _, c in listed if "check" in c}
        self.lean = {m: {"errors": [], "local": [m], "embedded": {p: p for p in self.source.paths}, "parsed": {},
                         "theorems": {t: {"sources": self.source.paths, "runs": []} for c in cs for t in c["theorems"]}}
                     for m, cs in self.claims.items()}

    def claim(self, target):
        """The claim that was reviewed for this target. Edits to it stay in this test."""
        review = self.reviewed[target]
        return next(c for c in self.claims[review["module"]] if c["id"] == review["claim"])

    def judge(self, modules=None, **kw):
        """(problems, discharged) of the claims of these modules, or of those with a review."""
        modules = modules or {r["module"] for r in self.reviewed.values()}
        args = {"lean": self.lean, "checks": self.checks, "source": self.source, "obligations": set(self.targets), **kw}
        _, problems, _, done = VerifyAll.check_claims({m: self.claims[m] for m in modules}, **args)
        return problems, done

    def stays_open(self, target, message="", **kw):
        """Only this target is lost."""
        problems, done = self.judge(**kw)
        self.assertEqual(done, self.reviewed.keys() - {target})
        self.assertIn(message, " ".join(problems))
        self.assertTrue(problems or not message)

    def test_released_targets(self):
        self.assertEqual(set(self.reviewed), {"entry-1", "pipeline-wiring-1", "framework-1", "framework-3", "sources-2",
                                              "candidate-hydration-2", "visibility-rules-2", "home-scoring-2", "home-scoring-3"})
        # No reviewed claim closes more than its target, and no other claim closes anything.
        found = {(m, c["id"]): c["discharges"] for m, cs in self.claims.items() for c in cs if c.get("discharges")}
        self.assertEqual(found, {(r["module"], r["claim"]): [t] for t, r in self.reviewed.items()})
        self.assertEqual(self.judge(), ([], set(self.reviewed)))
        self.assertEqual(self.judge(reviewed=self.reviewed), ([], set(self.reviewed)))
        self.assertEqual(self.judge(reviewed={})[1], set())

    def test_part_of_the_claims(self):
        for target, review in self.reviewed.items():
            with self.subTest(target):
                self.assertEqual(self.judge([review["module"]]), ([], {target}))
        self.assertEqual(self.judge(["ForYouPath"]), ([], set()))

    def test_stray_discharge(self):
        """No target can be closed by an unrelated source claim, reviewed target or not."""
        claim = self.claims["ForYouPath"][0]
        self.assertEqual(claim["level"], "source")
        for target in self.targets:
            with self.subTest(target):
                claim["discharges"] = [target]
                problems, done = self.judge(["ForYouPath"])
                self.assertEqual(done, set())
                self.assertIn(f"cannot close {target}", " ".join(problems))
        # Next to the right claim it changes nothing.
        claim["discharges"] = ["entry-1", "end-to-end-1"]
        problems, done = self.judge(["ForYouPath", "HandlerQueries"])
        self.assertEqual((len(problems), done), (2, {"entry-1"}))

    def test_target_on_another_reviewed_claim(self):
        for target in self.reviewed:
            for other in [*(self.reviewed.keys() - {target}), "end-to-end-1"]:
                with self.subTest(target, other=other):
                    claim = self.claim(target)
                    claim["discharges"] = [other]
                    self.stays_open(target, f"cannot close {other}")
                    claim["discharges"] = [target, other]
                    self.stays_open(target, f"cannot close {other}")
                    claim["discharges"] = [target]

    def test_same_id_in_another_module(self):
        for target, review in self.reviewed.items():
            with self.subTest(target):
                self.claims["Copy"], self.lean["Copy"] = [self.claim(target)], self.lean[review["module"]]
                problems, done = self.judge(["Copy"])
                self.assertEqual(done, set())
                self.assertIn(f"the review is of {review['module']}.json", " ".join(problems))

    def test_required_theorem(self):
        for target, review in self.reviewed.items():
            claim, names = self.claim(target), self.claim(target)["theorems"]
            for theorem in review["theorems"]:
                with self.subTest(theorem):
                    claim["theorems"] = [t for t in names if t != theorem]
                    self.stays_open(target, theorem)
                    # A real theorem about the same text does not take its place.
                    self.lean[review["module"]]["theorems"]["Other.fact"] = {"sources": self.source.paths, "runs": []}
                    claim["theorems"] = ["Other.fact" if t == theorem else t for t in names]
                    self.stays_open(target, theorem)
                    claim["theorems"] = names
                    kept = self.lean[review["module"]]["theorems"].pop(theorem)
                    self.stays_open(target, f"no theorem {theorem}")
                    self.lean[review["module"]]["theorems"][theorem] = kept

    def test_repeats(self):
        for target, review in self.reviewed.items():
            with self.subTest(target):
                claim, entries = self.claim(target), self.claims[review["module"]]
                claim["discharges"] = [target, target]
                self.stays_open(target, "repeats an obligation")
                claim["discharges"] = [target]
                entries.append(deepcopy(claim))
                self.stays_open(target, "another claim has the same id")
                entries[-1]["id"] = "copy"
                problems, done = self.judge()
                self.assertEqual((len(problems), done), (1, set(self.reviewed)))  # The copy is refused, the claim stands.
                entries.pop()

    def test_comparison(self):
        for target, review in self.reviewed.items():
            with self.subTest(target):
                claim, check = self.claim(target), self.checks[review["check"]]
                check["ok"] = False
                self.assertEqual(self.judge()[1], self.reviewed.keys() - {target})
                del claim["check"]  # Rust claims need none, so this would hide the failure.
                self.stays_open(target, review["check"])
                check["ok"] = True
                self.stays_open(target, review["check"])
                claim["check"] = next(c for c in self.checks if c != review["check"])
                self.stays_open(target, review["check"])
                claim["check"] = review["check"]
                self.checks[review["check"]] = {"ok": True, "opened": []}
                self.stays_open(target, "never opened")
                del self.checks[review["check"]]
                self.stays_open(target, "no check")
                self.checks[review["check"]] = check

    def test_required_source(self):
        for target, review in self.reviewed.items():
            claim, cited = self.claim(target), self.claim(target)["sources"]
            for path, items in review["sources"].items():
                with self.subTest(target, path=path):
                    claim["sources"] = {**cited, path: [i for i in cited[path] if i != items[0]] or ["other"]}
                    self.stays_open(target, f"{items[0]} in {path}")
                    claim["sources"] = {p: i for p, i in cited.items() if p != path} or {"other.rs": ["other"]}
                    self.stays_open(target, f"{items[0]} in {path}")
                    claim["sources"] = cited
                    self.assertNotIn(target, self.judge(source=Stub(set(self.source.paths) - {path}))[1])
                    self.lean[review["module"]]["embedded"][path] = "edited"
                    self.stays_open(target, "no theorem statement reaches")
                    self.lean[review["module"]]["embedded"][path] = path
        self.assertEqual(self.judge(source=None), ([], set()))

    def test_cold_start_needs_reading_and_draw(self):
        """home-scoring-2 needs the post's own clock reading and the number that was drawn. Weaker statements and the
        final place do not close it. See notes/ColdStartTrace.md, The review."""
        target, module = "home-scoring-2", "ColdStartTrace"
        review, claim, facts = self.reviewed[target], self.claim(target), self.lean[module]["theorems"]
        # What each required theorem could be confused with: an age from any tick of the call, two examples,
        # a rank that is only in the range, and a statement about returned posts that have a rank.
        weaker = {"ColdStartTrace.readings": "ColdStartClosure.in_call",
                  "ColdStartTrace.one_reading_one_post": "ColdStartTrace.own_reading_decides",
                  "ColdStartTrace.first_draw": "ColdStartClosure.recorded_rank",
                  "ColdStartTrace.cold_start_trace": "ColdStartTrace.returned_trace"}
        # The other tests take the review as it is, so a shorter one has to fail here.
        self.assertEqual(set(review["theorems"]), set(weaker))
        self.assertLessEqual({"apply_cold_start", "cold_start_target", "pick_by_score", "pick_thompson", "lift_to_rank"},
                             set(review["sources"]["home-mixer/scorers/author_cold_start.rs"]))
        names = claim["theorems"]
        for theorem, other in weaker.items():
            with self.subTest(theorem, instead=other):
                facts.setdefault(other, {"sources": self.source.paths, "runs": []})  # A real theorem, so only the review objects.
                claim["theorems"] = [other if t == theorem else t for t in names]
                self.stays_open(target, f"cannot close {target}: the review relies on {theorem}")
        claim["theorems"] = names
        self.assertEqual(self.judge(), ([], set(self.reviewed)))

        # The refuted reading stays registered and named, and no other cold-start claim can close the target.
        refuted = "ColdStartTrace.rank_is_not_a_place"
        self.assertIn(refuted, review["note"])
        self.assertEqual([c["level"] for c in self.claims[module] if refuted in c["theorems"]], ["source"])
        del claim["discharges"]
        for name in ("ColdStartSelection", "ColdStartClosure", module):
            for other in (c for c in self.claims[name] if c is not claim):
                with self.subTest(name, claim=other["id"]):
                    other["discharges"] = [target]
                    problems, done = self.judge({r["module"] for r in self.reviewed.values()} | {name})
                    self.assertEqual(done, self.reviewed.keys() - {target})
                    self.assertIn(f"cannot close {target}: the review is of {module}.json lift-traced", " ".join(problems))
                    del other["discharges"]

    def test_level_and_module(self):
        for target, review in self.reviewed.items():
            with self.subTest(target):
                claim = self.claim(target)
                claim["level"] = "differential"
                self.stays_open(target, "only source-level claims")
                claim["level"] = "source"
                self.lean[review["module"]]["errors"] = ["x"]
                self.assertEqual(self.judge()[1], self.reviewed.keys() - {target})
                self.lean[review["module"]]["errors"] = []

    def test_reviews_that_do_not_apply(self):
        text = (ROOT / "Inventory/reviewed.json").read_text()

        def read(change=None, text=text):
            reviews = json.loads(text)
            if change:
                change(reviews)
                text = json.dumps(reviews)
            with TemporaryDirectory() as directory:
                (Path(directory) / "Inventory").mkdir()
                shutil.copy(ROOT / "Inventory/areas.json", Path(directory) / "Inventory")
                (Path(directory) / "Inventory/reviewed.json").write_text(text)
                return VerifyAll.read_reviewed(Path(directory))
        self.assertEqual(read(), (self.reviewed, []))
        changes = {f"no {k}": lambda r, k=k: r["entry-1"].pop(k) for k in self.reviewed["entry-1"]}
        changes["empty theorems"] = lambda r: r["entry-1"].update(theorems=[])
        changes["another text"] = lambda r: r["entry-1"].update(target=self.targets["entry-2"])
        changes["unknown target"] = lambda r: r.update({"entry-99": r.pop("entry-1")})
        for name, change in changes.items():
            with self.subTest(name):
                reviewed, problems = read(change)
                self.assertEqual((set(reviewed), len(problems)), (self.reviewed.keys() - {"entry-1"}, 1))
                self.stays_open("entry-1", "cannot close entry-1", reviewed=reviewed)
        with self.assertRaisesRegex(ValueError, "repeats a key"):
            read(text=text.replace('"pipeline-wiring-1"', '"entry-1"'))


FIXTURE_PYTHON = r"""
import PythonBridge
namespace EvidencePython
open PythonBridge MediaModels
abbrev avg := [Src.clipGetAvg.src]
def renamed := Calls
variable (L : Lib)

theorem good (a x : Rat) (k : Nat) : Calls avg L (.glob "get_avg") [.e (.q a), .e (.q x), .e (.q (k : Rat))]
    fun r => r = .ok (.e (.q (getAvg a x k))) := get_avg L a x k
theorem two (a x : Rat) (k : Nat) : (1 : Nat) = 1 ∧ Calls avg L (.glob "get_avg") [.e (.q a), .e (.q x), .e (.q (k : Rat))]
    fun r => r = .ok (.e (.q (getAvg a x k))) := ⟨rfl, get_avg L a x k⟩

theorem loaded : load avg = some Src.clipGetAvg.toList := (load_cons Src.clipGetAvg.parses rfl).trans (by rw [List.append_nil])
theorem ignores : Calls avg L (.glob "get_avg") [] fun _ => True := ⟨_, loaded, fun _ _ => trivial⟩
theorem same : Calls avg L (.glob "get_avg") [] fun r => r = r := ⟨_, loaded, fun _ _ => rfl⟩
theorem something : Calls avg L (.glob "get_avg") [] fun r => ∃ v, r = v := ⟨_, loaded, fun _ _ => ⟨_, rfl⟩⟩
theorem noAnswer : Calls avg L (.glob "missing") [] fun r => r = stuck :=
  calls 1 (by decide) loaded fun _ => rfl
theorem hypothesis (_ : Calls avg L (.glob "get_avg") [] fun r => r = .ok .none) : (1 : Nat) + 1 = 2 := rfl
theorem mentions : avg.length = 1 := rfl
theorem parsesOnly : parseModule Src.clipGetAvg.src = some Src.clipGetAvg := Src.clipGetAvg.parses
theorem hidden (a x : Rat) (k : Nat) : renamed avg L (.glob "get_avg") [.e (.q a), .e (.q x), .e (.q (k : Rat))]
    fun r => r = .ok (.e (.q (getAvg a x k))) := get_avg L a x k
end EvidencePython
"""
FIXTURE_SCALA = r"""
import SimClusters
namespace EvidenceScala
open ScalaSource SimClusters
abbrev result := run (annCtx ratWorld 100) 60 100 annOriginal [] (annArgs rat exSource (some 7) exConfig exIndex [])

theorem good : outOf (run (annCtx ratWorld 100) 60 100 annOriginal [] (annArgs rat exSource (some 7) exConfig exIndex [])) =
    .ok (replyV [(2, 24/25)]) := identical_post_dropped
theorem same : outOf (run (annCtx ratWorld 100) 60 100 annOriginal [] []) =
    outOf (run (annCtx ratWorld 100) 60 100 annOriginal [] []) := rfl
theorem something : ∃ r, outOf (run (annCtx ratWorld 100) 60 100 annOriginal [] []) = r := ⟨_, rfl⟩
theorem noAnswer : run (annCtx ratWorld 100) 60 100 annOriginal [] [] = .stuck 12 := by rfl
theorem hypothesis (_ : outOf (run (annCtx ratWorld 100) 60 100 annOriginal [] []) = .throw) : (1 : Nat) + 1 = 2 := rfl
theorem parsesOnly : parseItem annOriginal.src = some annOriginal := annOriginal.parses
theorem ownTree : outOf (run (annCtx ratWorld 100) 60 100 (.member 1 .nil .nil .unit) [] []) = .ok .unit := rfl
end EvidenceScala
"""
# A parser that accepts anything, under a registered name. {i} keeps two of one namespace apart.
# The names are right and every theorem is true.
FAKE_PARSER = """
namespace {space}
inductive Tree{i} | any
def {name} (_ : String) : Option Tree{i} := some .any
def x{i}.src : String := "text {i}"
def x{i} : Tree{i} := .any
theorem x{i}.parses : {name} x{i}.src = some x{i} := rfl
end {space}
"""


def registered_parsers():
    """[(parser, module that must define it, language)] as Inventory/Audit.lean lists them."""
    text = (ROOT / "Inventory/Audit.lean").read_text()
    body = re.search(r"^def parsers\b.*?:=\n(.*?)\n\n", text, re.M | re.S)[1]
    found = re.findall(r'\(`([\w.]+),\s*`([\w.]+),\s*"(\w+)"\)', body)
    # An entry written in another way must stop the test, not go untested.
    if not found or 2 * len(found) != body.count("`") or len({p for p, _, _ in found}) != len(found):
        raise AssertionError("cannot read the list of parsers in Inventory/Audit.lean")
    return found


# Real parser and evaluator, but `Calls` or `load` says less than it should.
WEAK = r"""
import PythonSource.Text
import PythonSource.Semantics
namespace PythonBridge
def load : List String → Option (List Py)
  | [] => some []
  | s :: r => LOAD
abbrev Extern := List String → List Val → Option Val
def noExtern : Extern := fun _ _ => none
def Calls (texts : List String) (L : Lib) (f : Val) (xs : List Val) (post : M Val → Prop) (ext : Extern := noExtern) : Prop :=
  ∃ mod, load texts = some mod ∧ BODY post (apply { mod := mod, lib := L, extern := ext } N f xs [])
theorem claim (L : Lib) : Calls [Src.clipGetAvg.src] L (.glob "get_avg") [] fun r => r ≠ .ok .none := PROOF
end PythonBridge
"""
WEAKENED = {
    "never applied": WEAK.replace("LOAD", "(parseModule s).bind fun m => (load r).map (m.toList ++ ·)").replace(
        "BODY", "∀ N, N < 0 →").replace(
        "PROOF", "⟨_, by rw [load, Src.clipGetAvg.parses]; rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩"),
    "text dropped": WEAK.replace("| s :: r => LOAD", "| _ :: r => load r").replace("BODY", "∀ N, 200 ≤ N →").replace(
        "PROOF", "⟨[], rfl, fun N h => by\n    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h\n    intro h; cases h⟩"),
}


def copy_modules(folder, wanted):
    """Copy these modules and what they import, with the audit script."""
    paths, todo, seen = VerifyAll.lean_modules(ROOT), list(wanted), set()
    while todo:
        module = todo.pop()
        if module not in seen:
            seen.add(module)
            target = folder / paths[module].relative_to(ROOT)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(paths[module], target)
            todo += [m for m in VerifyAll.imports(paths[module].read_text()) if m in paths]
    (folder / "Inventory").mkdir(exist_ok=True)
    shutil.copy(ROOT / "Inventory/Audit.lean", folder / "Inventory")


class Lean(unittest.TestCase):
    """Fixtures through the real compile, replay and audit."""

    def audit(self, modules, **files):
        with TemporaryDirectory() as directory:
            tmp = Path(directory).resolve()
            (tmp / "repo").mkdir()
            (tmp / "build").mkdir()
            copy_modules(tmp / "repo", modules)
            for name, text in files.items():
                path = tmp / "repo" / f"{name.replace('.', '/')}.lean"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text.lstrip())
            result = VerifyAll.check_lean(tmp / "repo", tmp / "build", 900, 1)
        self.assertEqual({m: r["errors"] for m, r in result.items() if r["errors"]}, {})
        return result

    def ran(self, report):
        return {n.rsplit(".", 1)[1] for n, t in report["theorems"].items() if t["runs"]}

    def test_statements(self):
        lean = self.audit(["PythonBridge", "SimClusters", "AccountEvents", "Bridge.Dedup"],
                          EvidencePython=FIXTURE_PYTHON, EvidenceScala=FIXTURE_SCALA)
        self.assertEqual(self.ran(lean["EvidencePython"]), {"good", "two"})
        self.assertEqual(self.ran(lean["EvidenceScala"]), {"good"})
        self.assertEqual(lean["EvidencePython"]["theorems"]["EvidencePython.good"]["runs"],
                         [{"language": "python", "call": "get_avg", "texts": ["PythonBridge.Src.clipGetAvg"]}])
        # Strato has a parser here but is not accepted as source evidence.
        for module in ("AccountRules", "AccountEvents"):
            self.assertEqual((self.ran(lean[module]), lean[module]["parsed"], lean[module]["embedded"]), (set(), {}, {}))
        # Rust evidence is reported as before.
        self.assertIn("Bridge.Src.deduplicate", lean["Bridge.SourceFilters"]["embedded"])
        self.assertIn("Bridge.Src.deduplicate", lean["Bridge.Dedup"]["theorems"]["Bridge.dedup_eq"]["sources"])
        if SOURCE:
            self.registered(lean)

    def test_fake_parsers(self):
        """Every registered parser counts only when its own module defines it."""
        parsers = registered_parsers()
        modules = sorted({module for _, module, _ in parsers})
        following = dict(zip(modules, modules[1:] + modules[:1]))

        def accepted(place):
            """The parsers whose texts are reported when place(module) defines them instead of module."""
            files, tree = {}, {}
            for i, (parser, module, language) in enumerate(parsers):
                space, name = parser.rsplit(".", 1)
                where, tree[parser] = place(module), f"{space}.x{i}"
                files[where] = files.get(where, "") + FAKE_PARSER.format(space=space, name=name, i=i)
            lean = self.audit([], **files)
            stated = {n for r in lean.values() for n in r["theorems"]}
            self.assertEqual({f"{x}.parses" for x in tree.values()} - stated, set())
            texts = {n: "rust" for r in lean.values() for n in r["embedded"]}
            texts |= {n: t["language"] for r in lean.values() for n, t in r["parsed"].items()}
            return {parser: texts[x] for parser, x in tree.items() if x in texts}

        # The same text in the right module counts, so below only the module can be the reason.
        self.assertEqual(accepted(lambda module: module), {p: language for p, _, language in parsers})
        for place, wrong in (("unregistered module", accepted(lambda _: "Fake")),
                             ("module of another parser", accepted(following.get))):
            for parser, _, _ in parsers:
                with self.subTest(parser, defined_in=place):
                    self.assertNotIn(parser, wrong)

    def test_weakened_calls(self):
        for name, text in WEAKENED.items():
            with self.subTest(name):
                self.assertEqual(self.ran(self.audit(["PythonSource.Text", "PythonSource.Semantics"], PythonBridge=text)["PythonBridge"]), set())

    def registered(self, lean):
        """The registered claims hold for the real source, and fail for changed source, text or claims."""
        source = inventory.Source(SOURCE, [])
        modules = ["PythonBridge", "SimClusters", "AccountRules", "AccountEvents", "Bridge.Dedup"]
        claims = {m: json.loads((ROOT / f"Inventory/claims/{m}.json").read_text()) for m in modules}
        checks = {f"checks/{m}.py": {"ok": True, "opened": source.paths} for m in modules}

        def problems(claims=claims, lean=lean, source=source):
            return VerifyAll.check_claims(claims, lean, checks, source, set())
        evidence, bad, notes, done = problems()
        self.assertEqual((bad, notes, done), ([], [], set()))
        levels = {n: {e for (p, _), e in evidence.items() if p.endswith(n)} for n in (".py", ".scala", ".strato", ".rs")}
        self.assertEqual(levels, {".py": {"source", "differential"}, ".scala": {"source", "model"}, ".strato": {"model"}, ".rs": {"source"}})

        # Every source claim depends on every file that it names.
        for module in ("PythonBridge", "SimClusters"):
            for claim in (c for c in claims[module] if c["level"] == "source"):
                for path in claim["sources"]:
                    with self.subTest(claim["id"], path=path), TemporaryDirectory() as directory:
                        # Linked Scala members can live in files that the claim does not name.
                        for p in [*claim["sources"], *(p for p in source.paths if p.endswith(".scala")
                                                       and p.startswith("simclusters/") and module == "SimClusters")]:
                            (Path(directory) / p).parent.mkdir(parents=True, exist_ok=True)
                            shutil.copy(source.root / p, Path(directory) / p)
                        self.assertEqual(problems({module: [claim]}, source=inventory.Source(directory, []))[1], [])
                        item = claim["sources"][path][0]
                        text = (Path(directory) / path).read_text()
                        # The last one, because an abstract member can come before the definition.
                        *_, found = re.finditer(rf"\b(?:def|val|class)\s+{item}\b", text)
                        at = text.index("\n", found.start())
                        (Path(directory) / path).write_text(text[:at] + " " + text[at:])
                        self.assertNotEqual(problems({module: [claim]}, source=inventory.Source(directory, []))[1], [])
        # Promoting any claim that is not registered as source fails.
        for module in ("PythonBridge", "SimClusters", "AccountRules", "AccountEvents"):
            for claim in (c for c in claims[module] if c["level"] != "source"):
                with self.subTest(claim["id"]):
                    changed = {**deepcopy(claim), "level": "source", "check": f"checks/{module}.py"}
                    self.assertNotEqual(problems({module: [changed]})[1], [])


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("--lean", action="store_true", help="compile and audit Lean fixtures")
    options.add_argument("--source", type=Path, help="unpacked copy of the pinned commit")
    args, rest = options.parse_known_args()
    if args.source and not args.lean:
        options.error("--source needs --lean")
    if args.source:
        SOURCE = args.source.resolve()
        VerifyAll.require_tree(SOURCE)
    for limit in ("LEAN_NUM_THREADS", "PYTHON_CPU_COUNT"):
        os.environ.setdefault(limit, "2")
    if not args.lean:
        del Lean
    unittest.main(argv=[sys.argv[0], *rest])
