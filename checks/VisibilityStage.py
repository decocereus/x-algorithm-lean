#!/usr/bin/env python3
"""Check the table `others` of VisibilityStageProof/Published.lean against an upstream checkout.

    python3 -B checks/VisibilityStage.py /path/to/x-algorithm

The table says by which published text each hydrator after VFCandidateHydrator writes. Lean reads the types from the constructor of
Phoenix, and has the texts from HydrationProof/PublishedSource.lean. That a type has the text next to it is by hand, so it is compared here:

1. Each type must have exactly one implementation of a hydration trait in home-mixer/candidate_hydrators. CachedFetch only supplies data. `.one` must be a Hydrator and `.two` a TwoPhaseHydrator.
2. Its `update` or `apply` must equal the text with that name byte for byte.
3. VFCandidateHydrator must be a Hydrator with the text `vfUpdate`.
4. The table with two texts exchanged, or with one kind changed, must be noticed.

No program is compiled or run. The theorems are not checked here. Standard library only.
"""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Hydration import ENTRY, PUBLISHED, cut, impls, need, read, shipped  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
KINDS = {"one": ("Hydrator", "update"), "two": ("TwoPhaseHydrator", "apply")}


def table(text):
    """[(type, kind, name of the text)]"""
    body = re.search(r"^def others : List \(String × Text\) := \[(.*?)\]$", text, re.M | re.S)
    need(body, "the table was not found")
    rows = re.findall(r'\("(\w+)", \.(one|two) HydrationProof\.Published\.(\w+)\)', body[1])
    need(len(rows) == body[1].count('("') == 11, "the table was not read")
    return rows


def problems(rows, found, texts):
    bad = []
    for who, kind, name in rows:
        trait, fn = KINDS[kind]
        here = found.get(who, [])
        if [t for t, _ in here] != [trait]:
            bad.append(f"{who} is not one {trait}")
        elif name not in texts or cut(here[0][1], fn) != texts[name]:
            bad.append(f"{who} does not write by {name}")
    return bad


def main(up):
    rows = [("VFCandidateHydrator", "one", "vfUpdate"), *table(read(ROOT / "VisibilityStageProof/Published.lean"))]
    texts = dict(ENTRY.findall(read(ROOT / "HydrationProof/PublishedSource.lean")))
    found = {}
    for path in sorted((up / PUBLISHED).glob("*.rs")):
        for trait, who, body in impls(shipped(path)):
            # CachedFetch can accompany a TwoPhaseHydrator. Only the latter applies the fetched data.
            if trait != "CachedFetch":
                found.setdefault(who, []).append((trait, body))
    bad = problems(rows, found, texts)
    need(not bad, "; ".join(bad))
    edits = 0
    for i, (who, kind, name) in enumerate(rows):
        for new in [(who, "two" if kind == "one" else "one", name), (who, kind, rows[i - 1][2])]:
            need(problems([*rows[:i], new, *rows[i + 1:]], found, texts), f"a change to {who} is not noticed")
            edits += 1
    print(f"ok    {len(rows)} hydrators write by the texts of the table, {edits} altered tables are noticed")


if __name__ == "__main__":
    need(len(sys.argv) == 2, "usage: VisibilityStage.py UPSTREAM")
    main(Path(sys.argv[1]).resolve())
