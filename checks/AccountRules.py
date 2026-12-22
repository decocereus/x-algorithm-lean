#!/usr/bin/env python3
"""Check AccountRules.lean against an upstream checkout.

    python3 -B checks/AccountRules.py UPSTREAM_ROOT

1. The rule file embedded in AccountRules.lean is the upstream file, byte for byte.
2. Every function in it has a theorem that states what the function returns.
3. The hand-written processor model still matches the lines it was read from.
4. AccountRules.lean compiles, which runs the parser in the kernel, without extra axioms.

Python standard library and `lean` only. Takes about 20 seconds.
"""
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

MODEL = Path(__file__).resolve().parent.parent / "AccountRules.lean"
RULES = "safety-label-user-agg/postToUserLabelRules.strato"
PROCESSOR = "safety-label-user-agg/safetyLabelToUserLevelAggregationV2Processor.strato"
DIGESTS = {
    RULES: "95c48b943620984a28fe49c54bb68aef341d6f11f9451e9fbc78872a0e355489",
    PROCESSOR: "048b79554aee1a9f372d13c6762f684f090f5fcd791f6621de8ef30f167494b5",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# What `eligible`, `fetched` and `written` were transcribed from, in source order.
PROCESSOR_STEPS = [
    "if actionType == Applied",
    "postToUserLabelRules.parseConfig(postToUserLabelRules.configuredRulesJson())",
    "postToUserLabelRules.validRules(config.rules)",
    "postToUserLabelRules.triggeredRules(validRules, eventLabel, tweetId)",
    "highPageRankOrGreyBadge = isHighPageRank || isGreyBadge",
    "!postToUserLabelRules.isExcluded(rule, userContext)",
    "postToUserLabelRules.maxScanSize(eligibleRules)",
    "postToUserLabelRules.needsMediaLookup(eligibleRules)",
    "if (fetchPostCount > 0)",
    "limit = fetchPostCount",
    "tweetUtil.originalTweetForRetweet(postId)",
    ".fetch(originalPostId, ())",
    "tweetId = postId",
    "postToUserLabelRules.matchingOutputs(eligibleRules, postLabelData)",
    "Some(currentTime + output.ttlDays.days.inMillis)",
    "gizmoduckSetUserLabelsColumn.put(userId, labels)",
]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    root, src = Path(sys.argv[1]), {}
    for path, digest in DIGESTS.items():
        data = (root / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"unexpected source: {path}")
        src[path] = data.decode()

    model = MODEL.read_text()
    if model.count('strato_file prog r##"' + src[RULES] + '"##') != 1:
        raise SystemExit(f"AccountRules.lean does not embed {RULES} exactly")
    print(f"embedded text is {RULES}, {len(src[RULES])} characters")

    functions = re.findall(r"^def (\w+)\(", src[RULES], re.M)
    missing = [f for f in functions if not re.search(rf"^theorem {f}_source\b", model, re.M)]
    if missing or not functions:
        raise SystemExit(f"no theorem for {missing}")
    print(f"all {len(functions)} functions have a source theorem with stated assumptions")

    at = 0
    for step in PROCESSOR_STEPS:
        at = src[PROCESSOR].find(step, at)
        if at < 0:
            raise SystemExit(f"{PROCESSOR}: {step!r} is missing or out of order")
    print(f"{len(PROCESSOR_STEPS)} processor steps found in order")

    names = re.findall(r"^theorem (\w+)", model, re.M)
    with TemporaryDirectory(prefix="account-rules-") as folder:
        file = Path(folder) / "AccountRules.lean"
        file.write_text(model + "".join(f"\n#print axioms AccountRules.{n}" for n in names) + "\n")
        done = subprocess.run(["lean", "-DwarningAsError=true", file.name], cwd=folder, text=True,
                              env={**os.environ, "LEAN_PATH": folder},
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        raise SystemExit(f"lean failed:\n{done.stdout[:6000]}")
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", done.stdout) for a in g.split(",")}
    if used - ALLOWED_AXIOMS or done.stdout.count("'AccountRules.") != len(names):
        raise SystemExit(f"axiom report: {sorted(used)}")
    print(f"{len(names)} theorems checked, axioms used: {', '.join(sorted(used))}")


if __name__ == "__main__":
    main()
