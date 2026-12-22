#!/usr/bin/env python3
"""Check every Lean module, its axioms, its source comparisons and the coverage manifest.

    python3 -B VerifyAll.py                  download the pinned source, then check
    python3 -B VerifyAll.py --source DIR     use a local copy, no network
    python3 -B VerifyAll.py --no-source      Lean only

--jobs Lean commands and --check-jobs comparisons run at the same time. A comparison
can start several processes of its own. LEAN_NUM_THREADS limits the threads of each
Lean process and PYTHON_CPU_COUNT the workers a comparison derives from the CPU
count. Both default to 2 here.

A passing run means the listed theorems hold and the manifest is accurate. It
does not mean the algorithm is verified. See VERIFICATION.md.
"""
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import argparse
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import time

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "Inventory"))
import inventory  # noqa: E402

LEVELS = ["model", "differential", "source"]  # Weakest first.
# check.py takes --source. Files in checks/ take the source root as their only argument.
LEGACY_CHECK = "check.py"
# Records which upstream files a check opens. Python loads it at startup from PYTHONPATH.
TRACE = """
import os, sys
_log, _root = os.environ["VERIFY_TRACE"], os.environ["VERIFY_SOURCE"] + os.sep
def _hook(event, args):
    if event == "open" and isinstance(args[0], (str, bytes)):
        path = os.path.realpath(os.fsdecode(args[0]))
        if path.startswith(_root):
            fd = os.open(_log, os.O_WRONLY | os.O_APPEND | os.O_CREAT)
            os.write(fd, (path[len(_root):] + "\\n").encode())
            os.close(fd)
sys.addaudithook(_hook)
"""


RUNNING, STOPPED = set(), []  # Live commands, and the signal that ended the run.


def kill(process):
    """End a command and everything it started, such as a comparison's own compilers."""
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def stop(number, _frame):
    """Leave no compiler behind. The temporary folder is removed on the way out."""
    STOPPED.append(number)
    for process in list(RUNNING):
        kill(process)
    raise SystemExit(128 + number)


def run(args, cwd, timeout, **env):
    """(ok, combined output). Never raises for a failing command."""
    if STOPPED:
        return False, "interrupted"
    try:
        process = subprocess.Popen([str(a) for a in args], cwd=cwd, text=True, errors="replace",
                                   env={**os.environ, **{k: str(v) for k, v in env.items()}},
                                   stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, start_new_session=True)
    except OSError as error:
        return False, str(error)
    RUNNING.add(process)
    if STOPPED:  # The signal arrived while this command was starting.
        kill(process)
    try:
        out, _ = process.communicate(timeout=timeout)
        return process.returncode == 0, out
    except subprocess.TimeoutExpired:
        kill(process)
        out, _ = process.communicate()
        return False, out + f"\ntimed out after {timeout} s"
    finally:
        RUNNING.discard(process)


def progress(text):
    print(f"{time.strftime('%H:%M:%S')}  {text}", file=sys.stderr, flush=True)


# --- Lean ---------------------------------------------------------------------

def lean_modules(root):
    """Every .lean file outside Inventory/ and hidden folders, by module name."""
    found = {}
    for path in sorted(root.rglob("*.lean")):
        parts = path.relative_to(root).with_suffix("").parts
        if parts[0] != "Inventory" and not any(p.startswith(".") for p in parts):
            found[".".join(parts)] = path
    return found


def imports(text):
    """Module names in the header, ignoring comments."""
    text = re.sub(r"/-.*?-/|--[^\n]*", " ", text, flags=re.S)
    words, out = iter(text.split()), []
    for word in words:
        if word in ("module", "prelude", "public", "meta"):
            continue
        if word != "import":
            break
        name = next(words, "")
        out.append(next(words, "") if name == "all" else name)
    return out


def how_stated(text, theorems):
    """Count kernel-checked names by how the file states them.

    `written` follows the word theorem or lemma in the file. `generated` comes from
    another command, such as a macro that states one lemma per case, or an instance.
    `closed` counts written ones that quantify over nothing: mostly examples and facts
    about constants.
    """
    lines, count = text.split("\n"), Counter(written=0, generated=0, closed=0)
    for theorem in theorems.values():
        line, column = theorem.pop("at")
        closed = theorem.pop("closed")
        before = "\n".join([*lines[max(0, line - 3):line - 1], lines[line - 1][:column]])
        written = re.search(r"\b(theorem|lemma)\s+$", before)
        count["written" if written else "generated"] += 1
        count["closed"] += bool(written and closed)
    return dict(count)


def check_lean(snap, build, timeout, workers):
    """Compile in dependency order, then replay and audit each module. {module: result}."""
    paths = lean_modules(snap)
    deps = {m: [i for i in imports(p.read_text()) if i in paths] for m, p in paths.items()}
    results = {}

    def closure(module):
        seen, todo = [], [module]
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.append(m)
                todo += deps[m]
        return seen

    def check(module):
        started = time.monotonic()
        out = build / (module.replace(".", "/") + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        result = {"sha256": sha256(paths[module].read_bytes()).hexdigest(), "errors": []}
        # The build folder is outside the snapshot, so stale .olean files cannot be used.
        ok, text = run(["lean", "-R", snap, "-DwarningAsError=true", "-o", out, paths[module]],
                       snap, timeout, LEAN_PATH=build)
        if not ok or not out.exists():
            result["errors"].append("does not compile:\n" + text.strip())
        result["seconds"] = time.monotonic() - started
        return result

    def audit(module):
        ok, text = run(["lean", "--run", snap / "Inventory/Audit.lean", *closure(module)],
                       snap, timeout, LEAN_PATH=build)
        if not ok:
            return {}, ["audit failed:\n" + text.strip()]
        try:
            report = json.loads(text)
        except ValueError:
            return {}, ["audit printed something other than its report:\n" + text.strip()]
        report["stated"] = {**how_stated(paths[module].read_text(), report["theorems"]),
                            "private": report.pop("private_theorems")}
        errors = [f"forbidden axiom in {x}" for x in report["forbidden"]]
        errors += [f"compiled code replaced in {x}" for x in report["swapped"]]
        errors += [f"{n} states only True" for n, t in report["theorems"].items() if t["true"]]
        return report, errors

    def replay(module):
        ok, text = run(["leanchecker", module], snap, timeout, LEAN_PATH=build)
        return {}, [] if ok else ["kernel replay failed:\n" + text.strip()]

    waiting, running = set(paths), {}
    with ThreadPoolExecutor(workers) as pool:
        while waiting or running:
            for module in sorted(waiting):
                failed = [d for d in deps[module] if results.get(d, {}).get("skip")]
                if failed:
                    results[module] = {"errors": [f"skipped: {failed[0]} failed"], "skip": True}
                elif all(results.get(d, {}).get("compiled") for d in deps[module]):
                    running[pool.submit(check, module)] = module
                else:
                    continue
                waiting.discard(module)
                break
            else:
                if not running:
                    for module in waiting:
                        results[module] = {"errors": ["import cycle"], "skip": True}
                    break
                for future in wait(running, return_when=FIRST_COMPLETED).done:
                    module, value = running.pop(future), future.result()
                    if isinstance(value, dict):
                        progress(f"{'FAIL' if value['errors'] else 'ok  '} {module} in {value['seconds']:.0f} s")
                        results[module] = value
                        value["skip"] = bool(value["errors"])
                        value["compiled"] = not value["errors"]
                        if value["compiled"]:
                            running[pool.submit(audit, module)] = module
                            running[pool.submit(replay, module)] = module
                    else:
                        report, errors = value
                        results[module].update(report)
                        results[module]["errors"] += errors
                        for error in errors:
                            progress(f"FAIL {module} {error.splitlines()[0]}")
    # A theorem is only as good as the modules it imports.
    broken = {m for m in paths if results[m]["errors"]}
    for module in paths:
        bad = sorted(broken & set(closure(module)) - {module})
        if bad and not results[module]["errors"]:
            results[module]["errors"].append(f"depends on failing module {bad[0]}")
        results[module]["local"] = closure(module)
    return results


# --- Source -------------------------------------------------------------------

def download(tmp):
    url = f"https://codeload.github.com/xai-org/x-algorithm/tar.gz/{inventory.COMMIT}"
    archive = tmp / "source.tar.gz"
    with urlopen(url, timeout=60) as response, archive.open("wb") as out:
        shutil.copyfileobj(response, out)
    (tmp / "source").mkdir()
    with tarfile.open(archive) as tar:
        tar.extractall(tmp / "source", filter="data")
    (root,) = (tmp / "source").iterdir()
    return root


def require_tree(root):
    found = inventory.git_tree(root)
    if found != inventory.TREE:
        raise SystemExit(f"FAIL  {root} is not commit {inventory.COMMIT}.\n"
                         f"      Git tree {found}, expected {inventory.TREE}.\n"
                         "      Use a clean copy with no build output or local edits.")


def run_checks(snap, tmp, source, timeout, workers=1):
    """Run every comparison. {script: {ok, seconds, output, opened}}."""
    hook = tmp / "hook"
    hook.mkdir()
    (hook / "sitecustomize.py").write_text(TRACE)
    scripts = [LEGACY_CHECK] + sorted(f"checks/{p.name}" for p in (snap / "checks").glob("*.py"))

    def one(script):
        started, log = time.monotonic(), tmp / (script.replace("/", "-") + ".trace")
        option = ["--source"] if script == LEGACY_CHECK else []
        ok, text = run([sys.executable, "-B", snap / script, *option, source], snap, timeout,
                       PYTHONPATH=hook, VERIFY_TRACE=log, VERIFY_SOURCE=os.path.realpath(source))
        opened = sorted(set(log.read_text().splitlines())) if log.exists() else []
        if ok and not opened:  # A comparison that reads no source has compared nothing.
            ok, text = False, text + "\nexited 0 but opened no upstream file"
        progress(f"{'ok  ' if ok else 'FAIL'} {script} in {time.monotonic() - started:.0f} s")
        return {"ok": ok, "seconds": time.monotonic() - started, "output": text.strip(), "opened": opened}
    with ThreadPoolExecutor(workers) as pool:
        return dict(zip(scripts, pool.map(one, scripts)))


# --- Coverage -------------------------------------------------------------------

def read_claims(snap):
    return {p.stem: json.loads(p.read_text()) for p in sorted((snap / "Inventory/claims").glob("*.json"))}


def check_runs(claim, theorems, parsed, source):
    """Problems of a `source` claim about Python or Scala.

    Every theorem must run a claimed item, and every item must be run by a theorem. Reaching
    its text is not enough: one text can hold many functions. A class needs all its methods.
    """
    claimed = {(path, item): source.parts(path, item) for path, items in claim["sources"].items() for item in items}
    wanted, ran, bad = set().union(*claimed.values()), set(), []
    for name in claim["theorems"]:
        runs = theorems[name].get("runs", [])
        found = wanted & {x for run in runs for x in source.items_run(run, parsed, claim["sources"])}
        if not found:
            bad.append(f"{name} does not run the exact source of a claimed item")
        ran |= found
    return bad + [f"no theorem runs the exact source of {item} in {path}" for (path, item), parts in claimed.items()
                  if not parts <= ran]


def read_reviewed(root):
    """({target: review}, problems). A review that no longer fits its target is left out."""
    def unique(pairs):
        if len(dict(pairs)) != len(pairs):
            raise ValueError("Inventory/reviewed.json repeats a key")
        return dict(pairs)
    areas = json.loads((root / "Inventory/areas.json").read_text())
    targets = {name: text for area in areas for name, text in area["obligations"].items()}
    reviewed, problems = {}, []
    for name, review in json.loads((root / "Inventory/reviewed.json").read_text(), object_pairs_hook=unique).items():
        missing = [k for k in ("target", "module", "claim", "check", "theorems", "sources", "note") if not review.get(k)]
        if missing:
            problems.append(f"reviewed.json {name}: needs {', '.join(missing)}")
        elif review["target"] != targets.get(name):
            problems.append(f"reviewed.json {name}: areas.json has no target with this name and text, so review it again")
        else:
            reviewed[name] = review
    return reviewed, problems


def check_discharges(module, claim, reviewed):
    """Problems of the targets that a claim closes. Each needs a review of this claim with this evidence.

    Compares names only. Whether the theorems say what the target says is up to the review.
    """
    names, bad = claim.get("discharges", []), []
    if len(set(names)) != len(names):
        bad.append("repeats an obligation")
    for name in names:
        review = reviewed.get(name)
        if review is None:
            bad.append(f"cannot close {name}: Inventory/reviewed.json has no valid review of it")
        elif (module, claim["id"]) != (review["module"], review["claim"]):
            bad.append(f"cannot close {name}: the review is of {review['module']}.json {review['claim']}")
        else:
            lost = [] if claim.get("check") == review["check"] else [review["check"]]
            lost += [t for t in review["theorems"] if t not in claim["theorems"]]
            lost += [f"{i} in {path}" for path, items in review["sources"].items() for i in items
                     if i not in claim["sources"].get(path, [])]
            bad += [f"cannot close {name}: the review relies on {x}, which the claim does not name" for x in lost]
    return bad


def check_claims(claims, lean, checks, source, obligations, reviewed=None):
    """(evidence {(path, item): level}, problems, notes, discharged). `source` may be None.

    `reviewed` is {target: review}, by default the valid ones of this repository.
    """
    reviewed = read_reviewed(ROOT)[0] if reviewed is None else reviewed
    evidence, problems, notes, discharged = {}, [], [], set()
    for module, entries in claims.items():
        if module not in lean:
            problems.append(f"{module}.json: no module {module}")
            continue
        result = lean[module]
        theorems = result.get("theorems", {})
        embedded = {n: t for m in result["local"] for n, t in lean[m].get("embedded", {}).items()}
        parsed = {n: t for m in result["local"] for n, t in lean[m].get("parsed", {}).items()}
        ids = Counter(claim["id"] for claim in entries)
        for claim in entries:
            label = f"{module}.json {claim['id']}"
            level = claim["level"]
            # Without an audit there is no list to compare with, and the module already failed.
            bad = [f"no theorem {t}" for t in claim["theorems"] if t not in theorems and "theorems" in result]
            bad += [f"needs {k}" for k in ("theorems", "sources", "says", "gaps") if not claim.get(k)]
            if ids[claim["id"]] > 1:
                bad.append("another claim has the same id")
            if level not in LEVELS:
                bad.append(f"unknown level {level}")
            if unknown := set(claim.get("discharges", [])) - obligations:
                bad.append(f"unknown obligations {sorted(unknown)}")
            if claim.get("discharges") and level != "source":
                bad.append("only source-level claims can discharge an obligation")
            if source:
                for path, items in claim["sources"].items():
                    if path not in source.paths:
                        bad.append(f"no upstream file {path}")
                    else:
                        bad += [f"{path} does not define {i}" for i in items if not source.defines(path, i)]
            languages = {inventory.language(path) for path in claim["sources"]}
            if level == "source":
                bad += [f"names no item of {path}" for path, items in claim["sources"].items() if not items]
                if len(languages) > 1:
                    bad.append("a source claim must be about one language")
            # The check behind Python and Scala also tests what the parsed text leaves out.
            needs_check = level == "differential" or level == "source" and ("check" in claim or languages != {"rs"})
            if needs_check and source and not bad:
                check = checks.get(claim.get("check"))
                if check is None:
                    bad.append(f"no check {claim.get('check')}")
                elif not check["ok"]:
                    notes.append(f"{label}: counted as model because {claim['check']} failed")
                    level = "model"
                else:
                    bad += [f"{claim['check']} never opened {p}" for p in claim["sources"] if p not in check["opened"]]
            if level == "source" and languages != {"rs"} and source and theorems and not bad:
                bad += check_runs(claim, theorems, parsed, source)
            elif level == "source" and source and theorems and not bad:
                reached = {s for t in claim["theorems"] for s in theorems[t]["sources"]}
                for path, items in claim["sources"].items():
                    text = source.text(path)
                    here = [embedded[s] for s in reached if s in embedded and embedded[s] in text]
                    bad += [f"no theorem statement reaches the embedded source of {i} in {path}" for i in items
                            if not any(span in t for span in source.spans(path, i) for t in here)]
            bad += check_discharges(module, claim, reviewed)
            problems += [f"{label}: {b}" for b in bad]
            if bad or result["errors"] or not source:
                continue
            if level == "source":  # Not if a failed check lowered it.
                discharged |= set(claim.get("discharges", []))
            for path, items in claim["sources"].items():
                for item in items:
                    old = evidence.get((path, item), "model")
                    evidence[path, item] = max(old, level, key=LEVELS.index)
    return evidence, problems, notes, discharged


def check_source(snap, source, rows, wiring, write):
    """Compare the committed manifest with one recomputed from source."""
    problems = []
    wanted = {"files.tsv": inventory.render_files(rows), "pipelines.json": inventory.render_pipelines(wiring)}
    for name, text in wanted.items():
        path = snap / "Inventory" / name
        if write:
            (ROOT / "Inventory" / name).write_text(text)
        elif not path.exists() or path.read_text() != text:
            problems.append(f"Inventory/{name} does not match the source. Run --write-inventory and review the diff.")
    for area in source.areas:
        for path in area["paths"]:
            if not any(p == path or path.endswith("/") and p.startswith(path) for p in source.paths):
                problems.append(f"areas.json {area['id']}: nothing at {path}")
    for step in json.loads((snap / "Inventory/flow.json").read_text()):
        if error := source.anchor_error(step["path"], step["scope"], step["anchors"]):
            problems.append(f"flow.json {step['id']}: {error} in {step['path']}")
    return problems


# --- Report ----------------------------------------------------------------------

def table(rows, right=()):
    rows = [[str(c) for c in row] for row in rows]
    widths = [max(len(r[i]) for r in rows) for i in range(len(rows[0]))]
    return "\n".join("  " + "  ".join(c.rjust(w) if i in right else c.ljust(w)
                                      for i, (c, w) in enumerate(zip(r, widths))).rstrip() for r in rows)


def indent(text, limit=30):
    lines = text.splitlines()
    if len(lines) > limit:
        lines = ["..."] + lines[-limit:]
    return "\n".join("      " + line for line in lines)


def print_lean(lean, claims):
    print("\nLEAN")
    rows, total = [["module", "result", "written", "closed", "private", "generated", "axioms", "coverage claims"]], Counter()
    for module, r in sorted(lean.items()):
        short = [a.removeprefix("Classical.").removeprefix("Quot.") for a in r.get("axioms", [])]
        stated = r.get("stated", {})
        total.update({} if r["errors"] else stated)
        rows.append([module, "FAIL" if r["errors"] else "ok",
                     *(stated.get(k, "-") for k in ("written", "closed", "private", "generated")),
                     ", ".join(sorted(short)) or "-",
                     len(claims.get(module, [])) or "none, counted as no coverage"])
    print(table(rows, right=(2, 3, 4, 5)))
    print(f"  Modules that passed hold {total['written']} written public theorems. {total['closed']} of those are closed: no"
          "\n  variable or hypothesis, so mostly examples. Not in that count: "
          f"{total['private']} private ones and {total['generated']} generated by other commands.")
    for module, r in sorted(lean.items()):
        for error in r["errors"]:
            print(f"  FAIL {module} {error.splitlines()[0]}")
            if rest := "\n".join(error.splitlines()[1:]):
                print(indent(rest))


def print_checks(checks):
    print("\nSOURCE COMPARISONS")
    for name, r in checks.items():
        print(f"  {'ok  ' if r['ok'] else 'FAIL'} {name}  {r['seconds']:.0f} s, opened {len(r['opened'])} upstream files")
        print(indent(r["output"], 6 if r["ok"] else 30))


def coverage(rows, wiring, areas, evidence):
    """Totals per area, evidence per file and status per wired component."""
    files, per_file = {r["path"]: r for r in rows}, defaultdict(dict)
    for (path, item), level in evidence.items():
        per_file[path][item] = level
    out_areas = []
    for area in areas:
        mine = [r for r in rows if r["area"] == area["id"] and r["kind"] == "code"]
        best = Counter(max(per_file[r["path"]].values(), key=LEVELS.index) for r in mine if per_file.get(r["path"]))
        items = Counter(level for r in mine for level in per_file.get(r["path"], {}).values())
        out_areas.append({"id": area["id"], "role": area["role"], "files": len(mine),
                          "functions": sum(int(r["functions"]) for r in mine if r["functions"] != "-"),
                          "files_with": dict(best), "items_with": dict(items)})
    out_files = {p: {"functions": files[p]["functions"], "items": dict(sorted(i.items()))}
                 for p, i in sorted(per_file.items())}
    components = {name: [{"stage": stage, "name": c["name"], "at_defaults": c["at_defaults"], "file": c["file"],
                          "items": per_file.get(c["file"], {})} for stage, cs in p["stages"].items() for c in cs]
                  for name, p in wiring["pipelines"].items()}
    return out_areas, out_files, components


def print_coverage(areas, files, components, obligations, closed):
    print("\nCOVERAGE  named items with evidence, never whole files")
    rows = [["area", "role", "code files", "functions", "source", "differential", "model", "files with none"]]
    total = Counter()
    for a in areas:
        if not a["files"]:
            continue
        got = [a["items_with"].get(x, 0) for x in reversed(LEVELS)]
        numbers = [a["files"], a["functions"], *got, a["files"] - sum(a["files_with"].values())]
        total.update(dict(enumerate(numbers)))
        rows.append([a["id"], a["role"], *numbers])
    rows.append(["total", "", *(total[i] for i in range(6))])
    print(table(rows, right=range(2, 8)))
    print("\nPIPELINE COMPONENTS at published defaults")
    for name, items in components.items():
        live = [c for c in items if c["at_defaults"] != "off"]
        some = sum(bool(c["items"]) for c in live)
        print(f"  {name}: {len(items)} wired, {len(live)} on or request-dependent, {some} of those have some evidence")
    print(f"\nOPEN OBLIGATIONS  {len(obligations) - len(closed)} of {len(obligations)}. Text in Inventory/areas.json")
    print("  Closed by a review in Inventory/reviewed.json. The run cannot judge the review.")
    for name, claim in closed.items():
        print(f"    {name}: {claim}")


def input_hashes(root):
    """SHA-256 of every file that can change a result."""
    paths = [*lean_modules(root).values(), *(root / "checks").rglob("*.py"), *(root / "Inventory").rglob("*"),
             root / LEGACY_CHECK, root / "VerifyAll.py", root / "lean-toolchain"]
    return {str(p.relative_to(root)): sha256(p.read_bytes()).hexdigest() for p in sorted(paths)
            if p.is_file() and "__pycache__" not in p.parts}


def positive(text):
    if (value := int(text)) < 1:
        raise argparse.ArgumentTypeError(f"{text} is not positive")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--source", type=Path, help="unpacked copy of the pinned commit, used offline")
    group.add_argument("--no-source", action="store_true", help="skip everything that needs upstream source")
    parser.add_argument("--write-inventory", action="store_true", help="regenerate files.tsv and pipelines.json, then stop")
    parser.add_argument("--require-complete", action="store_true", help="also fail while any obligation is open")
    parser.add_argument("--json", type=Path, help="write the full report here")
    parser.add_argument("--jobs", type=positive, default=2, help="Lean commands at once, default 2")
    parser.add_argument("--check-jobs", type=positive, default=1, help="source comparisons at once, default 1")
    parser.add_argument("--timeout", type=positive, default=900, help="seconds allowed for each command")
    args = parser.parse_args()
    if args.write_inventory and args.no_source:
        parser.error("--write-inventory needs source")
    if args.require_complete and args.no_source:
        parser.error("--require-complete needs source")
    if args.json and not args.json.resolve().parent.is_dir():
        parser.error(f"no folder for {args.json}")
    for name in ("LEAN_NUM_THREADS", "PYTHON_CPU_COUNT"):
        os.environ.setdefault(name, "2")
    for number in (signal.SIGINT, signal.SIGTERM):
        signal.signal(number, stop)
    started = time.strftime("%Y-%m-%dT%H:%M:%S%z")

    with TemporaryDirectory() as directory:
        tmp = Path(directory).resolve()
        # Work on a copy. Every result then describes one set of files, even while others edit.
        snap, build = tmp / "repo", tmp / "build"
        shutil.copytree(ROOT, snap, ignore=shutil.ignore_patterns(".git", "__pycache__", ".lake", "*.olean"))
        build.mkdir()
        inputs = input_hashes(snap)
        # Comparisons put their builds here, so nothing is left behind if one is killed.
        (tmp / "work").mkdir()
        os.environ["TMPDIR"] = str(tmp / "work")
        areas = json.loads((snap / "Inventory/areas.json").read_text())
        obligations = {o for a in areas for o in a["obligations"]}
        source = rows = wiring = None
        reviewed, problems = read_reviewed(snap)
        if not args.no_source:
            root = args.source.resolve() if args.source else download(tmp)
            require_tree(root)
            source = inventory.Source(root, areas)
            rows, wiring = source.files(), source.pipelines()
            problems += check_source(snap, source, rows, wiring, args.write_inventory)
            print(f"SOURCE  {inventory.COMMIT}\n  Git tree matches. {len(rows)} files, {len(wiring['pipelines'])} pipelines.")
            if args.write_inventory:
                print("  Wrote Inventory/files.tsv and Inventory/pipelines.json.")
                return report_problems(problems)

        with ThreadPoolExecutor(2) as pool:
            lean = pool.submit(check_lean, snap, build, args.timeout, args.jobs)
            checks = pool.submit(run_checks, snap, tmp, root, args.timeout, args.check_jobs) if source else None
            lean, checks = lean.result(), checks.result() if checks else {}
        claims = read_claims(snap)
        evidence, bad, notes, discharged = check_claims(claims, lean, checks, source, obligations, reviewed)
        problems += bad
        print_lean(lean, claims)
        report = {"commit": inventory.COMMIT, "started": started, "command": sys.argv, "python": sys.version,
                  "limits": {"jobs": args.jobs, "check_jobs": args.check_jobs, "timeout": args.timeout,
                             **{k: os.environ[k] for k in ("LEAN_NUM_THREADS", "PYTHON_CPU_COUNT")}},
                  "inputs": inputs, "lean": lean, "checks": checks}
        if source:
            require_tree(root)  # No check may have changed what the others read.
            print_checks(checks)
            by_area, by_file, components = coverage(rows, wiring, areas, evidence)
            closed = {n: f"{reviewed[n]['module']}.json {reviewed[n]['claim']}" for n in sorted(discharged)}
            print_coverage(by_area, by_file, components, obligations, closed)
            problems += [f"reviewed.json {n}: reviewed, but not closed in this run" for n in sorted(reviewed.keys() - discharged)]
            report.update(areas=by_area, files=by_file, pipelines=components, closed_obligations=closed,
                          open_obligations=sorted(obligations - discharged))
        else:
            print("\nNo source was read, so there is no coverage result.")
        for note in notes:
            print(f"  note {note}")
        problems += [f"Lean module {m}" for m, r in lean.items() if r["errors"]]
        problems += [f"comparison {c}" for c, r in checks.items() if not r["ok"]]
        if args.require_complete and obligations - discharged:
            problems.append(f"{len(obligations - discharged)} obligations are open")
        now = input_hashes(ROOT)
        changed = sorted(p for p in now.keys() | inputs.keys() if now.get(p) != inputs.get(p))
        stale = sorted(m for m, r in lean.items()
                       if any(d.replace(".", "/") + ".lean" in changed for d in r.get("local", [m])))
        report.update(problems=problems, notes=notes, finished=time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                      changed_during_run=changed, stale_modules=stale)
        if args.json:
            args.json.write_text(json.dumps(report, indent=1) + "\n")
        if changed:
            print(f"\nChanged during this run, so check again: {', '.join(changed)}")
            print(f"Lean results that no longer describe the current files: {', '.join(stale) or 'none'}")
    code = report_problems(problems)
    if not code and source:
        print("The whole algorithm is NOT verified. Only the listed theorems and comparisons are.")
    return code


def report_problems(problems):
    print()
    for problem in problems:
        print(f"FAIL  {problem}")
    print(f"{len(problems)} problems." if problems else "All checks passed.")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
