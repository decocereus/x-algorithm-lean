#!/usr/bin/env python3
"""Compare the conversion of VisibilityTransfer with that of checks/FilterMissingRust.py and with compiled Rust.

    python3 -B checks/VisibilityTransfer.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. The posts, the Rust program and the Lean runner are those of checks/FilterMissingRust.py.

1. Lean checks that `toBridge` there is `VisibilityTransfer.checkerForm` with its two readers, for every value.
2. The readers print a value and look it up. Lean cannot unfold the printer in a proof. The runner evaluates both premises of `checker_agrees`: eight actions and three flags.
   They have no variables, so nothing is left out, but the compiled program is trusted here and not the kernel.
3. For every page, the parsed hydrators run, both conversions read each post, and `VisibilityTransfer.late` gives what the two parsed filters keep and remove. The result must be
   that of the compiled Rust.

1 and 2 are the premises of a theorem. 3 is a test on samples.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import FilterMissingRust as test
from FilterMissingRust import need, run

ANSWER = r"""
def base (v : Val) : Bridge.Cand Unit := { tweet_id := 0, author_id := 0, rest := [("row", .str (row v))] }
theorem actB_eq : (actB : Act → String × List BV) = FilterMissing.actV := funext fun a => by cases a <;> rfl
/-- The conversion of the other check is the one that `checker_agrees` speaks about. -/
theorem toBridge_eq (v : Val) : toBridge v = VisibilityTransfer.checkerForm base actOf flagOf v := by
  cases v <;> first
    | rfl
    | (unfold toBridge VisibilityTransfer.checkerForm; rw [actB_eq]; try rfl)

/-- The two premises of `checker_agrees`, evaluated. -/
def readersKnow : Bool :=
  ((none :: acts.toList.map some).all fun a => decide (actOf (optAct a) = some a)) &&
    [none, some false, some true].all fun d => decide (flagOf (optBool d) = some d)
/-- `acts` leaves out no action. -/
theorem acts_all (a : Act) : a ∈ acts.toList := by cases a <;> decide

def visible (b : Bridge.Cand Unit) : Option (String × Nat) × Option Bool := (b.visibility_action.map fun a => (a.1, a.2.length), b.drop_ancillary_posts)
def answer (p : Page) : String := match lookedUp p with
  | some (failed, new) =>
    if !readersKnow then "a reader does not know an encoded value"
    else if new.any fun v => (VisibilityTransfer.convert base v).isNone then "the conversion refused a post"
    else if new.any fun v => decide ((toBridge v).map visible ≠ (VisibilityTransfer.convert base v).map visible) then "the two conversions differ"
    else match VisibilityTransfer.late base fm { user_id := 9 } new with
      | some (k, r) => String.ofList (failed.map fun f => if f then 'F' else '.') ++ " | " ++ rows new ++ " | " ++ tags k ++ " | " ++ tags r ++ " # " ++
          " ".intercalate (new.map alone)
      | none => "stuck in a filter"
  | none => "stuck in a hydrator"
"""


def main():
    need(len(sys.argv) == 2, "usage: checks/VisibilityTransfer.py UPSTREAM_ROOT")
    for tool in ("lean", "rustc"):
        need(shutil.which(tool), f"{tool} is not on PATH")
    root, src = Path(sys.argv[1]).resolve(), {}
    for path, digest in test.DIGESTS.items():
        data = (root / path).read_bytes()
        need(sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        src[path] = data.decode()
    test.flow.check_text(src)
    need(test.TEXT.count("def answer (p : Page)") == 1, "the runner of checks/FilterMissingRust.py has changed")
    answer = test.TEXT[:test.TEXT.index("def answer (p : Page)")] + ANSWER
    imports = ["VisibilityTransferProof.Filters", *test.BASE]
    singles, pages = test.grid(), test.pages()
    lines = [line for _, line in singles + pages]
    text = test.Visibility.text(lines)
    with TemporaryDirectory(prefix="visibility-transfer-") as temp, ThreadPoolExecutor(3) as pool:
        work = Path(temp)
        program = pool.submit(test.build_flow, work / "flow", src)
        modules = test.Modules(work / "modules", pool)
        lean = modules.program(work / "lean", test.flow_runner(imports, answer), imports, text)
        rust = run([program.result()], text).splitlines()
    test.differ("conversion", lines, rust, lean)
    print(f"PASS  the readers know all 8 actions and 3 flags. On {len(singles)} single posts and {len(pages)} pages, both conversions read every post alike, "
          "and the filters after the conversion of VisibilityTransfer keep and remove what the compiled Rust does. The posts are samples.")


if __name__ == "__main__":
    main()
