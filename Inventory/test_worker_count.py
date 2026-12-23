#!/usr/bin/env python3
"""HandlerQueries.py and ServerPath.py must finish with one worker, use both of two, and start no more processes than that.

    python3 -B Inventory/test_worker_count.py /path/to/x-algorithm        seconds

Each script's own `main` runs in a new process up to its first request to compiled Rust. Compilers are replaced by short waits,
so this tests how work is scheduled and nothing else. A script that waits for itself is stopped after LIMIT seconds.
"""
from pathlib import Path
import importlib
import json
import os
import subprocess
import sys
import threading
import time
import unittest

ROOT = Path(__file__).resolve().parent.parent
LIMIT = 60
SOURCE = None


class Reached(Exception):
    pass


def schedule(name, source):
    """Run `main` of one script with compilers that only wait. Print what ran."""
    sys.path.insert(0, str(ROOT / "checks"))
    import Entry
    import RunnerComposition
    script = importlib.import_module(name)
    lock, now, peak, compiled, built, asked = threading.Lock(), 0, 0, [], [], []

    def work(log, item, result):
        nonlocal now, peak
        with lock:
            now += 1
            peak = max(peak, now)
            log.append(item)
        time.sleep(0.02)
        with lock:
            now -= 1
        return result

    def reached(*_):
        work(asked, "rust", None)
        raise Reached

    RunnerComposition.run = lambda args, *_, **__: work(compiled, args[-1], "")
    script.build_rust = lambda tmp, *_: work(built, tmp.name, 9)
    if hasattr(script, "patterns"):
        script.patterns = lambda *_: 0
    Entry.run = lambda *_: work(asked, "lean", "")
    Entry.answers = reached
    sys.argv = [name, source]
    try:
        script.main()
    except Reached:
        want = sorted(f"{m.replace('.', '/')}.lean" for m in RunnerComposition.modules())
        print(json.dumps({"workers": script.WORKERS, "peak": peak, "every module once": sorted(compiled) == want, "modules": len(compiled), "built": len(built)}))


class Workers(unittest.TestCase):
    def test_builds_finish(self):
        for name in ("HandlerQueries", "ServerPath"):
            for count in (1, 2):
                with self.subTest(script=name, cpus=count):
                    try:
                        r = subprocess.run([sys.executable, "-B", __file__, "--schedule", name, SOURCE], env={**os.environ, "PYTHON_CPU_COUNT": str(count)},
                                           capture_output=True, text=True, timeout=LIMIT)
                    except subprocess.TimeoutExpired:
                        self.fail(f"{name} waits for itself with {count} workers")
                    self.assertEqual(r.returncode, 0, r.stderr)
                    got = json.loads(r.stdout)
                    print(name, got)
                    self.assertEqual((got["workers"], got["peak"], got["every module once"]), (count, count, True))
                    self.assertGreater(got["built"], 1)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--schedule"]:
        schedule(*sys.argv[2:])
    elif len(sys.argv) != 2:
        raise SystemExit(__doc__)
    else:
        SOURCE = str(Path(sys.argv.pop()).resolve())
        unittest.main()
