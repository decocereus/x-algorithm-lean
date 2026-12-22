#!/usr/bin/env python3
"""Check the Rust source-to-Lean bridge against an upstream checkout.

    python3 -B checks/SourceBridge.py /path/to/x-algorithm

1. Every embedded item must equal, byte for byte, the item cut from the upstream
   file it names. Missing, extra, repeated or hand-edited entries fail.
2. The comparison is tested on altered copies. Each altered copy must fail.
3. The bridge is compiled with warnings as errors and its axioms are read.
4. Altered Rust is put in place of the real text. The theorem about that item
   must then stop compiling, which shows that the proof depends on it. As a
   control, the same modules with the real text must compile.

Any failure gives a nonzero exit status. `--compare` runs step 1 only.
`--write` regenerates Bridge/Source*.lean from upstream and does nothing else.
None of this shows that Bridge/Semantics.lean gives Rust its true meaning.
Standard library only, plus `lean`. Work happens in a temporary folder.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
COMMIT = "706805eb64838b32149655d53aad106794f71122"

F = "home-mixer/filters/"
VM = "xai-value-model/"
FILTER = "    fn filter("

# lean name, upstream file, first line of the item (exact, including indentation)
ITEMS = [
    ("filterResultPartition", "candidate-pipeline/filter.rs", "    pub fn partition("),
    ("filterResultDecl", "candidate-pipeline/filter.rs", "pub struct FilterResult<C> {"),
    ("selectorSelect", "candidate-pipeline/selector.rs", "    fn select("),
    ("selfTweetFilter", F + "self_tweet_filter.rs", FILTER),
    ("coreDataFilter", F + "core_data_hydration_filter.rs", FILTER),
    ("ancestorVideoFilter", F + "ancestor_video_filter.rs", FILTER),
    ("ancillaryVfFilter", F + "ancillary_vf_filter.rs", FILTER),
    ("videoFilter", F + "video_filter.rs", FILTER),
    ("hasVideo", F + "video_filter.rs", "fn has_video("),
    ("vfFilter", F + "vf_filter.rs", FILTER),
    ("shouldDropAction", F + "vf_filter.rs", "pub(crate) fn should_drop_action("),
    ("oonNsfwFilter", F + "oon_nsfw_simclusters_filter.rs", FILTER),
    ("softNsfwFilter", F + "non_nsfw_consumer_soft_nsfw_filter.rs", FILTER),
    ("newUserSoftNsfwFilter", F + "new_user_soft_nsfw_filter.rs", FILTER),
    ("isLabeledSoftNsfw", F + "new_user_soft_nsfw_filter.rs",
     "fn is_labeled_soft_nsfw_out_of_network("),
    ("oonRetweetReplyFilter", F + "oon_retweet_reply_filter.rs", FILTER),
    ("isPhoenixHomeRetrieval",
     "home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs",
     "pub fn is_phoenix_home_retrieval("),
    ("subscriptionFilter", F + "ineligible_subscription_filter.rs", FILTER),
    ("socialgraphFilter", F + "author_socialgraph_filter.rs", FILTER),
    ("servedFilter", F + "previously_served_posts_filter.rs", FILTER),
    ("seenBackupFilter", F + "previously_seen_posts_backup_filter.rs", FILTER),
    ("relatedPostIdsIter", "home-mixer/util/candidates_util.rs",
     "pub fn related_post_ids_iter("),
    ("ageFilter", F + "age_filter.rs", FILTER),
    ("resultSizeFilter", F + "result_size_filter.rs", FILTER),
    ("dropDuplicatesFilter", F + "drop_duplicates_filter.rs", FILTER),
    ("deduplicate", F + "drop_duplicates_filter.rs", "pub(crate) fn deduplicate("),
    ("retweetDedupFilter", F + "retweet_deduplication_filter.rs", FILTER),
    ("topicsAuthorDedupFilter", F + "popular_topics_author_dedup_filter.rs", FILTER),
    ("dedupConversationFilter", F + "dedup_conversation_filter.rs", FILTER),
    ("getConversationId", F + "dedup_conversation_filter.rs", "fn get_conversation_id("),
    ("getOriginalTweetId", "home-mixer/models/candidate.rs",
     "    fn get_original_tweet_id(&self) -> u64 {"),
    ("selfReplyChainFilter", F + "self_reply_chain_filter.rs", FILTER),
    ("shouldKeep", F + "self_reply_chain_filter.rs", "fn should_keep("),
    ("fairShareFilter", F + "fair_share_ranking_filter.rs", FILTER),
    ("servedTypeFn", F + "fair_share_ranking_filter.rs", "fn served_type("),
    ("groupByServedType", F + "fair_share_ranking_filter.rs", "fn group_by_served_type("),
    ("fairShareCounts", F + "fair_share_ranking_filter.rs", "fn fair_share_counts("),
    ("selectionMask", F + "fair_share_ranking_filter.rs", "fn selection_mask("),
    ("applyHead", VM + "scoring.rs", "fn apply("),
    ("productHead", VM + "scoring.rs", "fn product("),
    ("futureTimeTerm", VM + "scoring.rs", "fn future_time_5m_term("),
    ("minSkipBase", VM + "scoring.rs", "const MIN_SKIP_BASE:"),
    ("skipScore", VM + "scoring.rs", "fn skip_score("),
    ("engageSum", VM + "scoring.rs", "fn engage_sum("),
    ("timeFactor", VM + "scoring.rs", "fn time_factor("),
    ("multiplicativeScore", VM + "scoring.rs", "fn multiplicative_score("),
    ("fuseHeads", VM + "scoring.rs", "pub fn fuse_heads("),
    ("computeWeightedScore", VM + "scoring.rs", "pub fn compute_weighted_score("),
    ("weightedTerms", VM + "scoring.rs", "pub fn weighted_terms("),
    ("offsetScore", VM + "scoring.rs", "pub fn offset_score("),
    ("unoffsetScore", VM + "scoring.rs", "pub fn unoffset_score("),
    ("diversityMultiplier", VM + "scoring.rs", "pub fn diversity_multiplier("),
    ("authorPoolCounts", VM + "scoring.rs", "pub fn author_pool_counts("),
    ("oonApplies", VM + "scoring.rs", "fn oon_applies("),
    ("classFactorScore", VM + "scoring.rs", "fn class_factor_score("),
    ("postFusionMultipliers", VM + "scoring.rs", "pub fn post_fusion_multipliers("),
    ("multiplierApply", VM + "scoring.rs", "    pub fn apply("),
    ("addExplorationBonus", VM + "scoring.rs", "fn add_exploration_bonus("),
    ("applyColdStart", VM + "scoring.rs", "pub fn apply_cold_start_decisions("),
    ("scoresWithAdjustment", VM + "scoring.rs",
     "pub fn compute_value_scores_with_adjustment<F>("),
    ("computeValueScores", VM + "scoring.rs", "pub fn compute_value_scores("),
    ("contextDecl", VM + "inputs.rs", "pub struct QueryScoringContext {"),
    ("boostEligible", VM + "inputs.rs", "    pub fn bidirectional_boost_eligible("),
    ("positiveSum", VM + "weights.rs", "    fn positive_sum("),
    ("negativeSum", VM + "weights.rs", "    pub fn negative_sum("),
    ("totalSum", VM + "weights.rs", "    pub fn total_sum("),
    ("multNegativeSum", VM + "weights.rs", "    pub fn multiplicative_negative_sum("),
    ("multTotalSum", VM + "weights.rs", "    pub fn multiplicative_total_sum("),
    ("perturbed", VM + "weights.rs", "    pub fn perturbed("),
    ("offsetNegativeSum", VM + "weights.rs", "    pub fn offset_negative_sum("),
    ("offsetTotalSum", VM + "weights.rs", "    pub fn offset_total_sum("),
    ("setMultiplicative", VM + "weights.rs", "    pub fn set_multiplicative("),
    ("replyWeightFor", VM + "weights.rs", "    pub fn reply_weight_for("),
    ("dwellWeightFor", VM + "weights.rs", "    pub fn dwell_weight_for("),
    ("negativeScoresOffset", VM + "weights.rs", "pub const NEGATIVE_SCORES_OFFSET:"),
    ("minNotDwelledOffset", VM + "weights.rs", "pub const MIN_NOT_DWELLED_POWER_OFFSET:"),
    ("vmMultiplicative", VM + "weights.rs", "pub const VALUE_MODEL_MULTIPLICATIVE:"),
    ("weightsDecl", VM + "weights.rs", "pub struct ValueModelWeights {"),
    ("scoresDecl", VM + "phoenix_scores.rs", "pub struct PhoenixScores {"),
    ("inputsDecl", VM + "inputs.rs", "pub struct CandidateScoringInputs {"),
    ("weightsFromParams", "vm-ranker/scoring/value_model.rs", "pub fn weights_from_params("),
    ("topKCandidates", "home-mixer/params/config.rs",
     "pub const TOP_K_CANDIDATES_TO_SELECT:"),
]
PARAMS = "vm-ranker/params.rs"


def read(path):
    """The exact text. `read_text` would hide a change of line endings."""
    return path.read_bytes().decode()


def scan(text, i):
    """Yield (index, char) outside comments and string literals from i."""
    while i < len(text):
        if text.startswith("//", i):
            i = text.index("\n", i)
        elif text[i] == '"':
            i += 1
            while text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        else:
            yield i, text[i]
            i += 1


def cut(text, path, first):
    """The item whose first line starts with `first`, outside test modules."""
    head = text.split("#[cfg(test)]")[0]
    hits = [m.start() for m in re.finditer(r"^" + re.escape(first), head, re.M)]
    if len(hits) != 1:
        raise SystemExit(f"{path}: {first!r} occurs {len(hits)} times")
    depth = 0
    for i, c in scan(head, hits[0]):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0 and c == "}":
                return head[hits[0]:i + 1]
        elif c == ";" and depth == 0:
            return head[hits[0]:i + 1]
    raise SystemExit(f"{path}: unterminated item {first!r}")


def quote(s):
    if '"##' in s:
        raise SystemExit("raw string delimiter in source")
    return 'r##"' + s + '"##'


def module(body):
    return "\n".join([
        "import Bridge.Syntax", "",
        "/-!",
        "GENERATED by `python3 checks/SourceBridge.py --write <upstream>`. Do not edit.",
        f"Verbatim text from xai-org/x-algorithm {COMMIT}",
        "(Apache-2.0). Each `rust_item` keeps the text, parses it in Lean, and proves",
        "that the parser maps that text to the syntax tree used by the theorems.",
        "-/", "namespace Bridge.Src", "set_option maxRecDepth 100000", "",
        *body, "end Bridge.Src", ""])


def generate(up):
    """File name under Bridge/ to contents. Split so the parts compile in parallel."""
    parts = {"SourceFilters": [], "SourceValue": [], "SourceParams": []}
    for name, path, first in ITEMS:
        body = cut(read(up / path), path, first)
        part = "SourceValue" if path.startswith((VM, "vm-ranker/")) else "SourceFilters"
        parts[part] += [f"-- {path}", f"rust_item {name} {quote(body)}", ""]
    text = read(up / PARAMS)
    body = text[text.index("param!("):].rstrip()
    parts["SourceParams"] += [f"-- {PARAMS} (every declaration)",
                              f"rust_items vmParams {quote(body)}", ""]
    return {name: module(body) for name, body in parts.items()}


ENTRY = re.compile(r'^-- ([^\n]*)\n(rust_items?) (\w+) r##"(.*?)"##$', re.M | re.S)


def entries(text):
    """[(lean name, upstream path, Rust text)] of a generated module."""
    return [(m[3], m[1].removesuffix(" (every declaration)"), m[4]) for m in ENTRY.finditer(text)]


def compare(up, root):
    """Problems found when comparing the committed bridge with upstream."""
    problems, seen = [], 0
    try:
        wanted = generate(up)
    except (OSError, SystemExit, ValueError) as e:
        return [f"cannot cut the upstream items: {e}"], 0
    for name, text in wanted.items():
        path = root / "Bridge" / f"{name}.lean"
        if not path.is_file():
            problems.append(f"Bridge/{name}.lean is missing")
            continue
        found = read(path)
        have, want = entries(found), entries(text)
        names = [n for n, _, _ in have]
        for item, source, rust in want:
            hits = [e for e in have if e[0] == item]
            if len(hits) != 1:
                problems.append(f"{item}: {len(hits)} entries, expected 1")
            elif hits[0] != (item, source, rust):
                problems.append(f"{item}: differs from {source}")
            else:
                seen += 1
        problems += [f"{n}: not in ITEMS" for n in names if n not in [w[0] for w in want]]
        if found != text and not problems:
            problems.append(f"Bridge/{name}.lean differs from the generated text")
    # Text embedded anywhere else would escape the comparison above.
    for path in [*sorted((root / "Bridge").rglob("*.lean")), root / "SourceBridge.lean"]:
        if path.stem not in wanted and path.is_file():
            if re.search(r"^\s*rust_items?\s+\w+\s", read(path), re.M):
                problems.append(f"{path.relative_to(root)}: embeds Rust that is not compared")
    return problems, seen


# --- The comparison must notice drift --------------------------------------------

def flip(text):
    """Change one byte in the middle, keeping the length."""
    i = len(text) // 2
    while not (text[i].isascii() and text[i].isalpha()):
        i += 1
    return text[:i] + text[i].swapcase() + text[i + 1:]


def test_compare(up, tmp):
    """Alter one thing at a time in a copy. Returns the number of altered copies."""
    copy, src = tmp / "repo", tmp / "upstream"
    shutil.copytree(ROOT / "Bridge", copy / "Bridge")
    (copy / "checks").mkdir()
    shutil.copy(__file__, copy / "checks")
    for path in {p for _, p, _ in ITEMS} | {PARAMS}:
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    if compare(src, copy)[0]:
        raise SystemExit("FAIL  the unaltered copy does not compare equal")
    count = 0

    def expect(path, old, new, what):
        nonlocal count
        before = path.read_bytes()
        text = before.decode()
        if text.count(old) < 1 or old == new:
            raise SystemExit(f"FAIL  drift test cannot apply: {what}")
        path.write_bytes(text.replace(old, new, 1).encode())
        if not compare(src, copy)[0]:
            raise SystemExit(f"FAIL  drift not noticed: {what}")
        path.write_bytes(before)
        count += 1

    for name in generate(up):
        path = copy / "Bridge" / f"{name}.lean"
        for item, source, rust in entries(read(path)):
            entry = f'-- {source}\nrust_item {item} {quote(rust)}\n'
            expect(path, rust, flip(rust), f"{item} altered in the repository")
            expect(src / source, rust, flip(rust), f"{item} altered upstream")
            if name != "SourceParams":
                expect(path, entry, "", f"{item} deleted")
                expect(path, entry, entry * 2, f"{item} repeated")
        text = read(path)
        expect(path, "end Bridge.Src", '-- x\nrust_item extra r##"fn f() {}"##\n\nend Bridge.Src',
               "entry added")
        expect(path, "\n\n", "\n\n-- a note\n", "comment added")
        expect(path, text, text.replace("\n", "\r\n"), "line endings changed")
        path.rename(tmp / "moved")
        if not compare(src, copy)[0]:
            raise SystemExit("FAIL  a missing module is not noticed")
        (tmp / "moved").rename(path)
        count += 1
    expect(copy / "Bridge/Filters.lean", "namespace Bridge\n",
           'rust_item own r##"fn f() {}"##\nnamespace Bridge\n', "Rust embedded in a proof module")

    # The exit status, through the command line.
    def status():
        return subprocess.run([sys.executable, "-I", "-B", copy / "checks" / Path(__file__).name,
                               "--compare", src], capture_output=True).returncode
    if status() != 0:
        raise SystemExit("FAIL  --compare rejects an unaltered copy")
    target = src / F / "self_tweet_filter.rs"
    target.write_bytes(target.read_bytes().replace(b"c.author_id != viewer_id", b"c.author_id == viewer_id"))
    if status() == 0:
        raise SystemExit("FAIL  --compare exits 0 on drift")
    return count + 1


# --- Lean ------------------------------------------------------------------------

# proof module: [(item, old Rust, new Rust, theorems that must fail)]
MUTANTS = {
    "Filters": [
        ("filterResultPartition", "!keep(candidate)", "keep(candidate)", ["partition_state"]),
        ("filterResultDecl", "removed: Vec<C>", "removed: HashSet<C>", ["partition_fields"]),
        ("selfTweetFilter", "!= viewer_id", "== viewer_id", ["selfTweet_source"]),
        ("coreDataFilter", "!= 0", "!= 1", ["coreData_source"]),
        ("ancestorVideoFilter", "Some(true)", "Some(false)", ["ancestorVideo_source"]),
        ("ancillaryVfFilter", "unwrap_or(false)", "unwrap_or(true)", ["ancillaryVf_source"]),
        ("hasVideo", "||", "&&", ["hasVideo_eq"]),
        ("videoFilter", "!has_video(c)", "has_video(c)", ["video_source"]),
    ],
    "Stateful": [
        ("shouldKeep", "*uid != self_id", "*uid == self_id", ["shouldKeep_eq"]),
        ("selfReplyChainFilter", "allowed.insert(query.user_id);", "", ["selfReplyChain_source"]),
        ("topicsAuthorDedupFilter", "candidate.author_id == 0 ||", "candidate.author_id == 1 ||",
         ["topicsAuthor_source"]),
        ("getConversationId", ".min()", ".next()", ["convo_eq"]),
        ("getOriginalTweetId", "unwrap_or(self.tweet_id)", "unwrap_or(self.author_id)", ["original_eq"]),
        ("dedupConversationFilter", "score > *best_score", "score < *best_score",
         ["dedupConversation_source"]),
    ],
    "Dedup": [
        ("deduplicate", "entry.insert(index);", "entry.insert(0);", ["dedup_eq"]),
        ("dropDuplicatesFilter", "candidate.tweet_id", "candidate.author_id", ["dropDuplicates_source"]),
        ("retweetDedupFilter", "unwrap_or(candidate.tweet_id)", "unwrap_or(0)", ["retweetDedup_source"]),
    ],
    "Quota": [
        ("servedTypeFn", ".first()", ".last()", ["served_eq"]),
        ("groupByServedType", "*seen == key", "*seen != key", ["group_eq"]),
        ("selectionMask", ".take(count)", ".take(budget)", ["mask_eq"]),
        ("fairShareFilter", "budget).into_iter()", "budget + 1).into_iter()", ["fairShareFilter_source"]),
    ],
    "Fusion": [
        ("fuseHeads", "offset_score(compute_weighted_score(weights, candidate), weights)",
         "compute_weighted_score(weights, candidate)", ["fuse_eq"]),
        ("diversityMultiplier", "(1.0 - floor)", "(1.0 + floor)", ["diversity_eq"]),
        ("oonApplies", "Some(false) => true", "Some(false) => false", ["oon_eq"]),
        ("multiplierApply", "* self.oon", "+ self.oon", ["multiplier_eq"]),
    ],
    "Pool": [
        ("authorPoolCounts", "k + 1", "k + 2", ["pool_eq"]),
        ("postFusionMultipliers", "ctx.effective_oon_weight", "0.5", ["multipliers_eq"]),
    ],
    "Scores": [
        ("addExplorationBonus", "bonus == 0.0", "bonus != 0.0", ["bonus_eq"]),
        ("classFactorScore", "ctx.oon_factors?", "ctx.oon_factors.unwrap()", ["class_eq"]),
        ("applyColdStart", "let mut effective = scores.to_vec();", "let mut effective = Vec::new();",
         ["cold_eq"]),
        ("scoresWithAdjustment", "candidates, &adjusted)", "candidates, &base)", ["adjusted_eq"]),
        ("computeValueScores", "apply_cold_start_decisions(scores, candidates)", "Vec::new()",
         ["scores_eq"]),
    ],
    "FairShare": [
        ("fairShareCounts", "right.0.cmp(&left.0)", "left.0.cmp(&right.0)", ["fairShare_eq"]),
    ],
    "Terms": [
        ("computeWeightedScore", ".map(|(_, t)| t)", ".map(|(t, _)| t)",
         ["weightedScore_eq"]),
    ],
}

AXIOMS = """import Lean
import SourceBridge
open Lean
def main : IO Unit := pure ()
#eval show CoreM Unit from do
  let env ← getEnv
  let mut n := 0
  for (c, i) in env.constants.toList do
    if (`Bridge).isPrefixOf c then
      if i matches .axiomInfo _ then throwError "axiom {c}"
      if i matches .thmInfo _ then
        n := n + 1
        for a in ← collectAxioms c do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "{c} uses {a}"
  IO.println s!"AXIOMS {n}"
"""


def mutate(module, edits, real, alter):
    """Two modules: the items under new names, and the proofs about them.

    With `alter` false the items keep the real text. That control must compile,
    or a failure of the altered copy would say nothing.
    """
    kind = "Altered" if alter else "Control"
    proofs, items = read(ROOT / "Bridge" / f"{module}.lean"), []
    for item, old, new, _ in edits:
        if real[item].count(old) != 1:
            raise SystemExit(f"FAIL  cannot alter {item}: {old!r}")
        text = real[item].replace(old, new) if alter else real[item]
        items.append(f"rust_item {item}{kind} {quote(text)}\n")
        # Quoted names are the names Rust callers use, and stay.
        proofs = re.sub(rf'(?<!")\b{item}\b(?!")', f"{item}{kind}", proofs)
    return {f"{kind}.{module}Source": "import Bridge.Syntax\nnamespace Bridge.Src\n"
            "set_option maxRecDepth 100000\n" + "".join(items) + "end Bridge.Src\n",
            f"{kind}.{module}": f"import {kind}.{module}Source\n" + proofs}


def failing(text, output):
    """Names of the theorems in which Lean reported errors."""
    names, name, owner, start = set(), "no theorem", {}, None
    for n, line in enumerate(text.split("\n"), 1):
        if line.startswith("/--"):
            start = n
        if found := re.match(r"(?:@\[[^\]]*\] )?theorem (\S+)", line):
            name = found[1]
            for k in range(start or n, n):  # its documentation comment
                owner[k] = name
        if re.match(r"(?:@\[|theorem |def |abbrev )", line):
            start = None
        owner[n] = name
    for m in re.finditer(r"^[^\n]*?\.lean:(\d+):\d+: error", output, re.M):
        names.add(owner[int(m[1])])
    return names


def run_lean(real, tmp):
    """Compile everything in dependency order, a few modules at a time."""
    src, out = tmp / "src", tmp / "out"
    texts = {"Bridge." + p.stem: read(p) for p in (ROOT / "Bridge").glob("*.lean")}
    for name in ("Ranking", "Pipeline", "SourceBridge"):
        texts[name] = read(ROOT / f"{name}.lean")
    for name, text in texts.items():
        code = re.sub(r'r##".*?"##|/-.*?-/|--[^\n]*', "", text, flags=re.S)
        if name.startswith(("Bridge", "Source")) and re.search(
                r"\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b", code):
            raise SystemExit(f"FAIL  forbidden word in {name}")
    texts["Axioms"] = AXIOMS
    altered, controls = {}, set()
    for m, edits in MUTANTS.items():
        altered["Altered." + m] = (m, edits)
        for alter in (True, False):
            new = mutate(m, edits, real, alter)
            texts.update(new)
            controls |= set(new)
    controls -= set(altered)
    deps = {n: [d for d in re.findall(r"^import (\S+)", t, re.M) if d in texts]
            for n, t in texts.items()}

    def compile_one(name):
        path, olean = (d / (name.replace(".", "/") + e) for d, e in ((src, ".lean"), (out, ".olean")))
        path.parent.mkdir(parents=True, exist_ok=True)
        olean.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(texts[name])
        done = subprocess.run(["lean", "-DwarningAsError=true", "-o", olean, path], cwd=src, text=True,
                              capture_output=True, env={**os.environ, "LEAN_PATH": str(out)}, timeout=600)
        return done.returncode, done.stdout + done.stderr

    done, running, theorems = set(), {}, 0
    waiting = set(texts)
    with ThreadPoolExecutor(5) as pool:
        while waiting or running:
            # Nothing depends on the altered copies, so they go last.
            for name in sorted((n for n in waiting if done.issuperset(deps[n])), key=lambda n: (n in altered or n in controls, n)):
                running[pool.submit(compile_one, name)] = name
                waiting.discard(name)
            if not running:
                raise SystemExit(f"FAIL  import cycle: {sorted(waiting)}")
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                name, (code, output) = running.pop(future), future.result()
                if name in altered:
                    want = {t for e in altered[name][1] for t in e[3]}
                    got = failing(texts[name], output)
                    if got != want:
                        problem = f"altered Rust in {altered[name][0]}: expected errors in {sorted(want)}, got {sorted(got)}"
                        raise SystemExit("FAIL  " + problem)
                elif code:
                    pool.shutdown(cancel_futures=True)
                    raise SystemExit(f"FAIL  {name}\n{output[:4000]}")
                done.add(name)
                if name == "Axioms":
                    theorems = int(re.search(r"AXIOMS (\d+)", output)[1])
    return len(texts) - len(altered) - len(controls) - 1, theorems, sum(map(len, MUTANTS.values()))


def main():
    args = sys.argv[1:]
    flags = {a for a in args if a.startswith("--")}
    args = [a for a in args if a not in flags]
    if len(args) != 1 or len(flags) > 1 or flags - {"--write", "--compare"}:
        raise SystemExit(__doc__)
    up = Path(args[0]).resolve()
    if "--write" in flags:
        for name, text in generate(up).items():
            path = ROOT / "Bridge" / f"{name}.lean"
            if not path.exists() or read(path) != text:
                path.write_bytes(text.encode())
                print(f"wrote Bridge/{name}.lean")
        return
    problems, seen = compare(up, ROOT)
    if problems:
        raise SystemExit("FAIL  the embedded Rust is not the upstream text\n  " + "\n  ".join(problems))
    print(f"ok    {seen} embedded items equal the upstream text")
    if "--compare" in flags:
        return
    with TemporaryDirectory() as directory:
        tmp = Path(directory).resolve()
        real = {n: r for t in generate(up).values() for n, _, r in entries(t)}
        with ThreadPoolExecutor(1) as pool:
            copies = pool.submit(test_compare, up, tmp)
            modules, theorems, altered = run_lean(real, tmp)
        print(f"ok    {copies.result()} altered copies rejected")
    print(f"ok    {modules} modules compile, {theorems} theorems use only standard axioms")
    print(f"ok    {altered} altered functions each break their own theorem")


if __name__ == "__main__":
    main()
