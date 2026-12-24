#!/usr/bin/env python3
"""Run VerifyAll.py, unmodified, with its source comparisons spread over several CI jobs.

    python3 -B split_verify.py shard K N --source DIR --timeout S     in each of N jobs, then
    python3 -B split_verify.py final N   --source DIR --timeout S --jobs J --json FILE

Run from the root of the frozen repository. VerifyAll starts Lean and the comparisons side by
side and joins them only in `check_claims`. The comparisons see a copy of the repository and the
upstream source, never the Lean build. So a shard runs `VerifyAll.run_checks` on part of the list,
and `final` runs `VerifyAll.main`, where only that call is answered from the shards' records.
Everything else, from the Lean build to the claims audit and the exit code, is VerifyAll's own.

`final` stops before Lean unless every comparison was run by exactly the planned shard, in this
workflow run, on the same repository tree, upstream tree, tools and limits.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import base64
import collections
import json
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
import zlib

sys.dont_write_bytecode = True
sys.path.insert(0, os.getcwd())
import VerifyAll as v  # noqa: E402

# Seconds on ubuntu-24.04, the slowest seen. Only for balance: a wrong or missing entry cannot drop a comparison.
SECONDS = {
    "FreshQuotes": 2180, "ContentRoundTrip": 1965, "RankRoundTrip": 1943, "RankReplyPath": 1346, "ContentReply": 1263,
    "SlotSpread": 1243, "BlenderPath": 1237, "RankContentDedup": 1116, "LateSelection": 934, "LocalValue": 913,
    "RankRequestPath": 897, "EarlySelection": 887, "CarouselSelection": 592, "ScoringInputs": 544, "MachineBridge": 338,
    "FiveScorers": 295, "SourceBridge": 265, "TopKSelection": 258, "SelectorOrder": 223, "ColdStartSelection": 213,
    "ServerPath": 197, "FollowingPath": 166, "PostCache": 158, "PushOrigin": 156, "TimelineOutput": 153, "FeedLimit": 152,
    "VisibilityGuards": 150, "SharedTimeline": 147, "OuterComposition": 144, "DecisionEngine": 133,
    "PartitionFilters": 20, "ActivePhoenix": 8, "PhoenixSelection": 2,
}
OTHER = 100
# A job may output 1 MB, counted as UTF-16, and one environment variable holds 128 KiB. This suits both for 8 shards.
LIMIT = 60_000


def scripts(root):
    """The list that VerifyAll.run_checks builds."""
    return [v.LEGACY_CHECK] + sorted(f"checks/{p.name}" for p in (root / "checks").glob("*.py"))


def plan(names, shards):
    """Longest first, each to the emptiest shard. The same in every job."""
    load, out = [0] * shards, [[] for _ in range(shards)]
    cost = {n: SECONDS.get(Path(n).stem, OTHER) for n in names}
    for name in sorted(names, key=lambda n: (-cost[n], n)):
        k = min(range(shards), key=lambda i: (load[i], i))
        load[k] += cost[name]
        out[k].append(name)
    return out


def tool(*args):
    return subprocess.run(args, capture_output=True, text=True, check=True).stdout.strip()


def identity(shards, timeout):
    """What has to be equal in every job for the parts to describe one run."""
    return {
        "repository_tree": v.inventory.git_tree(v.ROOT), "upstream_commit": v.inventory.COMMIT,
        "upstream_tree": v.inventory.TREE, "driver": sha256(Path(__file__).read_bytes()).hexdigest(),
        "lean": tool("lean", "--version"), "rustc": tool("rustc", "-vV"), "python": sys.version,
        "machine": platform.machine(), "shards": shards, "timeout": timeout,
        **{k: os.environ[k] for k in ("LEAN_NUM_THREADS", "PYTHON_CPU_COUNT", "GITHUB_RUN_ID", "GITHUB_SHA")},
    }


def pack(record):
    return base64.b64encode(zlib.compress(json.dumps(record).encode(), 9)).decode()


def unpack(text):
    return json.loads(zlib.decompress(base64.b64decode(text, validate=True)))


class Part(type(Path())):
    """A folder whose listing shows only the comparisons of this shard, so run_checks is used as it is."""
    keep = frozenset()

    def glob(self, pattern, **options):
        return (p for p in super().glob(pattern, **options) if f"checks/{p.name}" in self.keep)


def shard(k, shards, source, timeout):
    """Run one part the way VerifyAll.main runs the whole, and output its records. 1 if a comparison failed."""
    mine = plan(scripts(v.ROOT), shards)[k - 1]
    who = identity(shards, timeout)
    with TemporaryDirectory() as directory:
        tmp = Path(directory).resolve()
        snap = tmp / "repo"
        shutil.copytree(v.ROOT, snap, ignore=shutil.ignore_patterns(".git", "__pycache__", ".lake", "*.olean"))
        (tmp / "work").mkdir()
        os.environ["TMPDIR"] = str(tmp / "work")
        root = source.resolve()
        v.require_tree(root)
        Part.keep = frozenset(mine)
        checks = v.run_checks(Part(snap), tmp, root, timeout, 1)
        v.require_tree(root)
        for place in (v.ROOT, snap):
            if v.inventory.git_tree(place) != who["repository_tree"]:
                raise SystemExit(f"FAIL  {place} changed during this shard")
    # run_checks always starts with check.py. It takes seconds, so every shard runs it and has to pass it.
    if set(checks) != {v.LEGACY_CHECK, *mine}:
        raise SystemExit(f"FAIL  shard {k} ran {sorted(checks)}, not {sorted(mine)}")
    v.print_checks(checks)
    text = pack({"identity": who, "shard": k, "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                 "image": os.environ.get("ImageVersion"), "checks": checks})
    if len(text) > LIMIT:
        raise SystemExit(f"FAIL  the records of shard {k} need {len(text)} characters, more than {LIMIT}. Use more shards.")
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        out.write(f"shard_{k}={text}\n")
    print(f"\nShard {k} of {shards}: {len(checks)} comparisons, record SHA-256 {sha256(text.encode()).hexdigest()}")
    return 0 if all(c["ok"] for c in checks.values()) else 1


def collect(shards, who, names):
    """({script: record} in VerifyAll's order, provenance). Stops the run at the first thing that does not fit."""
    def need(good, text):
        if not good:
            raise SystemExit(f"FAIL  shard {k}: {text}. Lean was not started and there is no result.")
    found, legacy, origin = {}, [], []
    for k, mine in enumerate(plan(names, shards), 1):
        text = os.environ.get(f"SHARD_{k}", "")
        need(text, "no records. The job failed before its end, or its output was not passed on")
        try:
            part = unpack(text)
        except (ValueError, zlib.error) as error:
            need(False, f"unreadable records, {error}")
        need(part.get("shard") == k, "records of another shard")
        for key in sorted(who.keys() | part["identity"].keys()):
            need(part["identity"].get(key) == who.get(key), f"{key} is {part['identity'].get(key)!r}, here {who.get(key)!r}")
        checks = part["checks"]
        need(set(checks) == {v.LEGACY_CHECK, *mine}, "records do not match the planned comparisons")
        for name, c in checks.items():
            need(set(c) == {"ok", "seconds", "output", "opened"} and type(c["ok"]) is bool, f"malformed record of {name}")
            need(not c["ok"] or c["opened"], f"{name} passed without opening upstream source")
        legacy.append(checks[v.LEGACY_CHECK])
        found.update({n: checks[n] for n in mine if n != v.LEGACY_CHECK})
        origin.append({"shard": k, "attempt": part["attempt"], "image": part["image"], "comparisons": sorted(checks),
                       "seconds": sum(c["seconds"] for c in checks.values()), "sha256": sha256(text.encode()).hexdigest()})
    found[v.LEGACY_CHECK] = min(legacy, key=lambda c: c["ok"])  # A failed copy, if there is one.
    k = "all"
    need(sorted(found) == sorted(names), "the shards do not add up to the full list")
    return {n: found[n] for n in names}, origin


def final(shards, source, timeout, jobs, report):
    who, names = identity(shards, timeout), scripts(v.ROOT)
    checks, origin = collect(shards, who, names)
    print(f"COMPARISONS  {len(checks)}, run by {shards} other jobs of workflow run {who['GITHUB_RUN_ID']} on repository tree "
          f"{who['repository_tree']}.\n  Not rerun here. The Lean build, kernel replay, axiom audit and claims audit are.", flush=True)

    def recorded(snap, _tmp, root, limit, _workers):
        if (v.inventory.git_tree(snap), root, limit, scripts(snap)) != (who["repository_tree"], source.resolve(), timeout, names):
            raise SystemExit("FAIL  VerifyAll works on other files or limits than the shards did")
        return checks

    v.run_checks = recorded
    sys.argv = ["VerifyAll.py", "--source", str(source), "--jobs", str(jobs), "--check-jobs", "1",
                "--timeout", str(timeout), "--json", str(report)]
    code = v.main()
    result = json.loads(report.read_text())
    if result["checks"] != checks:
        raise SystemExit("FAIL  the report does not hold the shards' records")
    result["comparison_jobs"] = {"identity": who, "shards": origin}
    report.write_text(json.dumps(result, indent=1) + "\n")
    # VerifyAll reports changed files but leaves the exit code alone. In CI nothing may change.
    return code or int(bool(result["changed_during_run"] or result["stale_modules"]))


# --- Memory log. Reads /proc and decides nothing. ----------------------------------

def watch(stop, peaks, worst, proc=Path("/proc"), every=2):
    """Every 2 s, the anonymous memory of each process and of all together. Mapped .olean files are not in it."""
    def number(text, key):
        found = re.search(rf"^{key}:\s+(\d+) kB", text, re.M)
        return int(found[1]) if found else 0
    while not stop.wait(every):
        total = 0
        for folder in proc.glob("[0-9]*"):
            try:
                status = (folder / "status").read_text()
                size = number(status, "RssAnon")
            except OSError:
                continue  # It ended meanwhile.
            total += size
            if size > 500_000:
                # Report tool names only. Do not log command lines from a public runner.
                label = re.search(r"^Name:\s+(\S+)", status, re.M)
                name = label[1] if label and label[1] in {"lean", "leanchecker", "rustc", "python3", "ld", "cc", "clang"} else "other"
                peaks[name] = max(peaks[name], size)
        info = (proc / "meminfo").read_text()
        worst["all processes"] = max(worst["all processes"], total)
        worst["swap used"] = max(worst["swap used"], number(info, "SwapTotal") - number(info, "SwapFree"))
        worst["least available"] = min(worst.get("least available", 1 << 60), number(info, "MemAvailable"))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parts = parser.add_subparsers(dest="mode", required=True)
    one, all_ = parts.add_parser("shard"), parts.add_parser("final")
    one.add_argument("k", type=v.positive)
    for p in (one, all_):
        p.add_argument("shards", type=v.positive)
        p.add_argument("--source", type=Path, required=True)
        p.add_argument("--timeout", type=v.positive, required=True)
    all_.add_argument("--jobs", type=v.positive, required=True)
    all_.add_argument("--json", type=Path, required=True)
    args = parser.parse_args()
    if args.mode == "shard" and args.k > args.shards:
        parser.error("no such shard")
    for number in (signal.SIGINT, signal.SIGTERM):
        signal.signal(number, v.stop)
    stop, peaks, worst = threading.Event(), collections.Counter(), collections.Counter()
    if Path("/proc/meminfo").exists():
        threading.Thread(target=watch, args=(stop, peaks, worst), daemon=True).start()
    started = time.monotonic()
    try:
        if args.mode == "shard":
            return shard(args.k, args.shards, args.source, args.timeout)
        return final(args.shards, args.source, args.timeout, args.jobs, args.json)
    finally:
        stop.set()
        print(f"\nMEMORY  sampled every 2 s for {time.monotonic() - started:.0f} s, GiB")
        for name, size in [*worst.items(), *peaks.most_common(12)]:
            print(f"  {size / 2**20:6.2f}  {name}")


if __name__ == "__main__":
    sys.exit(main())
