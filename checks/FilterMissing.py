#!/usr/bin/env python3
"""Check the texts of FilterMissing.lean against an upstream checkout.

    python3 -B checks/FilterMissing.py /path/to/x-algorithm

1. Each text in FilterMissingProof/Source*.lean must be in the upstream file that its comment names, byte for byte and once. A copy with one changed character must fail.
2. The enums whose variants the reader turns into strings must derive PartialEq and have variants without data only, and Reader.lean must list the variants that the texts use.
3. Each file with a `filter` here must have one `impl Filter`, for the type that the table in FilterMissingProof/Table.lean lists.

This compares texts. It runs neither Lean nor Rust, so it says nothing about what the texts mean. The proofs are compiled by VerifyAll.py.
"""
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
PROOF = ROOT / "FilterMissingProof"
ENTRY = re.compile(r'^-- (\S+\.rs)\n(?:rust|missing)_item (\w+) r##"(.*?)"##$', re.M | re.S)
ITEMS = 17
# The enums behind `plain` in Reader.lean, with their files.
ENUMS = {
    "PostKind": "home-mixer/filters/inventory_holdout_filter.rs",
    "Metric": "home-mixer/filters/new_user_min_engagement_filter.rs",
    "Mode": "home-mixer/filters/new_user_min_engagement_filter.rs",
}
FILTERS = {
    "home-mixer/filters/previously_seen_posts_filter.rs": "PreviouslySeenPostsFilter",
    "home-mixer/filters/fav_holdout_filter.rs": "FavHoldoutFilter",
    "home-mixer/filters/inventory_holdout_filter.rs": "InventoryHoldoutFilter",
    "home-mixer/filters/following_retweet_deduplication_filter.rs": "FollowingRetweetDeduplicationFilter",
    "home-mixer/filters/viewer_muted_keyword_filter.rs": "ViewerMutedKeywordFilter",
    "home-mixer/filters/following_viewer_muted_keyword_filter.rs": "FollowingViewerMutedKeywordFilter",
}


def fail(message):
    raise SystemExit(f"FAIL  {message}")


def read(path):
    return path.read_bytes().decode()


def entries():
    """[(upstream path, name in Lean, text)] of all Source*.lean files."""
    files = sorted(PROOF.glob("Source*.lean"))
    out = [e for f in files for e in ENTRY.findall(read(f))]
    written = sum(len(re.findall(r"^(?:rust|missing)_item ", read(f), re.M)) for f in files)
    if len(out) != ITEMS or written != ITEMS:
        fail(f"{len(out)} of {written} texts read, expected {ITEMS}")
    if len({name for _, name, _ in out}) != ITEMS:
        fail("two texts have one name")
    return out


def matches(text, source):
    return source.count(text) == 1


def altered(text):
    """The text with one letter or digit near the middle changed."""
    i = min((j for j, c in enumerate(text) if c.isalnum()), key=lambda j: abs(j - len(text) // 2))
    if text[i].isdigit():
        return text[:i] + ("1" if text[i] != "1" else "2") + text[i + 1:]
    return text[:i] + ("a" if text[i] != "a" else "b") + text[i + 1:]


def check_texts(up, found):
    for path, name, text in found:
        source = read(up / path)
        if not matches(text, source):
            fail(f"{name} is not in {path} exactly once")
        if matches(altered(text), source):
            fail(f"an altered {name} is accepted")


def variants(source, enum):
    m = re.search(rf"((?:#\[[^\n]*\]\n)+)(?:pub(?:\([a-z]+\))? )?enum {enum} \{{\n(.*?)\n\}}", source, re.S)
    if not m:
        fail(f"no enum {enum} with attributes")
    if not re.search(r"derive\([^)]*\bPartialEq\b", m[1]):
        fail(f"{enum} does not derive PartialEq")
    lines = [line.strip() for line in m[2].split("\n") if line.strip()]
    if not all(re.fullmatch(r"[A-Z]\w*,", line) for line in lines):
        fail(f"{enum} has a variant with data: {lines}")
    return {f"{enum}::{line[:-1]}" for line in lines}


def check_enums(up):
    m = re.search(r"def plain : List String :=\n(.*?)\]\n", read(PROOF / "Reader.lean"), re.S)
    listed = set(re.findall(r'"(\w+::\w+)"', m[1])) if m else set()
    real = set().union(*(variants(read(up / path), enum) for enum, path in ENUMS.items()))
    if listed != real:
        fail(f"Reader.lean lists {sorted(listed)}, upstream has {sorted(real)}")


def check_filters(up, found):
    table = read(PROOF / "Table.lean")
    for path, name in FILTERS.items():
        if re.findall(r"^impl Filter<\w+, \w+> for (\w+)", read(up / path), re.M) != [name]:
            fail(f"{path} does not implement Filter for {name} alone")
        if not any(p == path and re.match(r"\s*fn filter\(", text) for p, _, text in found):
            fail(f"no text of the filter in {path}")
        if f'⟨"{name}", .stated,' not in table:
            fail(f"{name} is not `stated` in Table.lean")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1])
    found = entries()
    check_texts(up, found)
    check_enums(up)
    check_filters(up, found)
    print(f"ok    {len(found)} texts are upstream's, and each altered copy fails")


if __name__ == "__main__":
    main()
