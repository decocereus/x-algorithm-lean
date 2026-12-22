"""Run Lean's kernel checks and optionally compare the pinned Rust arithmetic."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import math
import random
import re
import subprocess
import urllib.request

ROOT = Path(__file__).resolve().parent
SHA = "706805eb64838b32149655d53aad106794f71122"
DIGESTS = {
    "xai-value-model/weights.rs": "cb6f6f30dae7c91d12abe9b0493da6edb51bb19d48f68a590b187a8f98431a26",
    "xai-value-model/scoring.rs": "00c77739a46deef8c9c1622025184a4bf21c5c015c6f535ceadeba0c482222f1",
    "xai-value-model/inputs.rs": "22640a6ce87036cb5eabf047cbc36de774f8eaa840734419c7b36fc459e74cda",
    "xai-value-model/phoenix_scores.rs": "1476bcf38e079c1390836faad21589e944918691ba85bb465e5aa48e4f40a39c",
    "vm-ranker/params.rs": "1938e54e07657731279ddc3c761bd4e0a7be3a47669b36e9337a3b00cd0b2443",
    "vm-ranker/scoring/value_model.rs": "acc1c80fca0b23b57aae5a3f593e1be93d3efd7c8812d93b96f0e72041d7af0e",
}


def run(*args):
    return subprocess.run(args, cwd=ROOT, text=True, check=True,
                          stdout=subprocess.PIPE).stdout


def source_files(local):
    files = {}
    for path, digest in DIGESTS.items():
        if local:
            data = (local / path).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/xai-org/x-algorithm/{SHA}/{path}"
            with urllib.request.urlopen(url, timeout=25) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected source for {path}")
        files[Path(path).stem] = data.decode()
    return files


def check_proofs(tmp, model):
    names = re.findall(r"^theorem (\w+)", model, re.M)
    audit = tmp / "Audit.lean"
    audit.write_text(model + "".join(f"\n#print axioms ForYou.{n}" for n in names))
    out = run("lean", "-DwarningAsError=true", audit)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    used = set()
    for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out):
        used.update(a.strip() for a in group.split(","))
    if used - allowed or out.count("'ForYou.") != len(names) or not names:
        raise ValueError(out)
    print(f"{len(names)} Lean theorems checked. Axioms used: {sorted(used)}")


def compile_rust(tmp, files, fields):
    params = dict(re.findall(r'param!\(\s*(\w+),[^,]+,[^,]+,\s*([^\n)]+)', files["params"]))
    mapping = re.findall(r"(\w+):\s*params\s*\.get\((\w+)\)", files["value_model"].split(
        "let mut weights = ValueModelWeights {")[1].split("..Default")[0])
    expected = set(re.findall(r"pub (\w+):", files["weights"].split("impl ValueModelWeights")[0]))
    mode_fields = {"multiplicative", "not_dwelled_power_exponent", "not_dwelled_power_offset", "engage_bias"}
    assert expected == {k for k,_ in mapping} | mode_fields
    assert params["ValueModelMode"] == '"weighted"' and params["WeightPerturbationSigma"] == "0.0"
    weights = ",\n".join(f"{key}: {params[param]}" for key, param in mapping)
    # No external crates. Only the map implementation changes inside scoring.rs.
    # Perturbation is disabled. Trap if anything tries to invoke its helper.
    files["weights"] = files["weights"].split("pub fn perturbation_sign(")[0] + """
pub fn perturbation_sign(_: &str, _: u64, _: &str) -> f64 { unreachable!() }
"""
    files["scoring"] = files["scoring"].replace("use rustc_hash::FxHashMap;",
        "type FxHashMap<K,V> = std::collections::HashMap<K,V>;")
    for name in ("inputs", "scoring", "weights", "phoenix_scores"):
        (tmp / (name + ".rs")).write_text(files[name])
    scores = []
    extras = []
    for i, field in enumerate(fields):
        if field in ("future_time_5m_centered_secs", "user_video_continuation_secs"):
            extras.append(f"{field}: Some(x[{i}]),")
        else:
            key = field if field.endswith(("_secs", "_time")) else field + "_score"
            scores.append(f"{key}: Some(x[{i}]),")
    main = """
mod inputs; mod scoring; mod weights; mod phoenix_scores;
use inputs::{CandidateScoringInputs, QueryScoringContext};
use phoenix_scores::PhoenixScores;
use weights::ValueModelWeights;
fn main() {
    let w = ValueModelWeights { WEIGHTS, ..Default::default() };
    let ctx = QueryScoringContext { effective_oon_weight: OON, ..Default::default() };
    let data = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    for batch in data.split_terminator("\\n\\n") {
        let mut pool = vec![];
        for row in batch.lines() {
            let v: Vec<f64> = row.split_whitespace().map(|s| s.parse().unwrap()).collect();
            let x = &v[7..];
            pool.push(CandidateScoringInputs {
                author_id: v[0] as u64, in_network: Some(v[1] > 0.0),
                is_mutual_follow_author: v[1] * v[2] > 0.0,
                is_reply: v[3] > 0.0, is_retweet: v[4] > 0.0,
                weighted_score: (v[5] > 0.0).then_some(v[5]),
                cold_start_lift_to_rank: (v[6] > 0.0).then_some(0),
                min_video_duration_ms: Some(45000), vqv_eligible: true, quoted_vqv_eligible: true,
                phoenix_scores: PhoenixScores { SCORES ..Default::default() },
                EXTRAS ..Default::default()
            });
        }
        let result = scoring::compute_value_scores(&w, &ctx, &pool);
        for (i,c) in pool.iter().enumerate() {
            println!("{} {} {}", scoring::compute_weighted_score(&w,c),
                     result.weighted[i], result.scores[i]);
        }
    }
}
"""
    main = main.replace("WEIGHTS", weights).replace("OON", params["OonWeightFactor"])
    main = main.replace("SCORES", "\n".join(scores)).replace("EXTRAS", "\n".join(extras))
    (tmp / "main.rs").write_text(main)
    run("rustc", "--edition=2024", "-Adead_code", tmp / "main.rs", "-o", tmp / "score")


def batches(fields):
    # All values are integers in thousandths, except IDs, flags and cache entries.
    def row(author=1, follows=1, back=0, is_reply=0, repost=0, cache=0, lift=0, **kw):
        return [author, follows, back, is_reply, repost, cache, lift, *(kw.get(k, 0) for k in fields)]
    yield [row()]
    for field in fields:
        yield [row(**{field: 123})]
    # The two-post order theorem, a pair of equal-score authors, and
    # a three-post pool in which a different author overtakes the runner-up.
    yield [row(favorite=200), row(favorite=300)]
    yield [row(author=1, favorite=20), row(author=2, favorite=20, follows=0)]
    yield [row(cache=1), row(author=2, favorite=990), row(cache=2)]
    yield [row(reply=10, back=1), row(author=2, reply=10), row(author=3, reply=10, back=1, is_reply=1)]
    rng = random.Random(20261218)
    for i in range(32):
        batch = []
        for j in range(5):
            xs = [rng.randrange(1001) for _ in fields]
            if i % 2:
                for key in ("report", "not_interested", "block_author", "mute_author"):
                    xs[fields.index(key)] = 0
            xs[fields.index("future_time_5m_centered_secs")] -= 500
            batch.append([j % 2, (i+j) % 2, (i//2+j) % 2, int(j == 2), int(j == 3),
                          2 if j == 1 and i % 3 == 0 else 0, int(j == 4 and i % 4 == 0), *xs])
        yield batch


def compare(tmp, model, files):
    fields = re.findall(r"^  (\w+) : Rat :=", model.split("structure Heads where")[1].split(
        "def mask")[0], re.M)
    assert len(fields) == 32
    compile_rust(tmp, files, fields)
    data = list(batches(fields))
    # The same integer fixtures drive the two implementations.
    rs = tmp / "input.txt"
    rs.write_text("\n\n".join("\n".join(" ".join(map(str, v[:7] + [
        x / 1000 for x in v[7:]])) for v in batch) for batch in data))
    rust = run(tmp / "score", rs).splitlines()
    fill = "\n".join(f"    {k} := get {i}" for i, k in enumerate(fields))
    lean = tmp / "Compare.lean"
    lean.write_text(model + """
open ForYou
def fixture (id : Nat) (v : Array Int) : Post :=
  let get := fun i : Nat => (v[i+7]! : Rat) / 1000
  let heads : Heads := {
FIELDS }
  { id, author := v[0]!.toNat, conversation := id, heads,
    ctx := ⟨v[1]! == 1, v[2]! == 1, v[3]! == 1, v[4]! == 1⟩,
    cache := if v[5]! > 0 then some (v[5]! : Rat) else none }

def main (args : List String) : IO Unit := do
  let mut batch : List (Array Int) := []
  for line in (← IO.FS.readFile args.head!).splitOn "\\n" do
    if line.isEmpty then
      let ps := batch.zipIdx.map fun (v,i) => fixture i v
      let top := (ps.mergeSort before).head?.map strength
      let pool := (ps.zip batch).map fun (p,v) =>
        {p with target := if v[6]! == 1 then top else none}
      for p in pool do
        IO.println s!"{raw p.ctx p.heads} {base p.ctx p.heads p.cache} {value pool p}"
      batch := []
    else
      batch := batch ++ [((line.splitOn " ").map String.toInt!).toArray]
""".replace("FIELDS", fill))
    ints = tmp / "ints.txt"
    ints.write_text("\n\n".join("\n".join(" ".join(map(str, v)) for v in b) for b in data) + "\n")
    exact = run("lean", "--run", lean, ints).splitlines()
    assert len(rust) == len(exact) == sum(map(len, data))
    worst = 0
    for i, (a, b) in enumerate(zip(rust, exact)):
        assert len(a.split()) == len(b.split()) == 3
        for x, y in zip(a.split(), b.split()):
            error = abs(float(x) - float(Fraction(y)))
            if not math.isfinite(error) or error > 1e-10:
                raise ValueError((i, a, b))
            worst = max(worst, error)
    print(f"Rust vs Lean: {len(rust)} candidates, {len(data)} pools, 3 scores each. Max absolute error {worst:.3g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--rust", action="store_true", help="download and check pinned scorer")
    parser.add_argument("--source", type=Path, help="use local checkout for Rust check")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        path = Path(directory)
        model = (ROOT / "Ranking.lean").read_text()
        pipeline = (ROOT / "Pipeline.lean").read_text()
        model += "\n" + pipeline.removeprefix("import Ranking")
        check_proofs(path, model)
        if args.rust or args.source:
            from filter_checks import compare_filters
            compare(path, model, source_files(args.source))
            compare_filters(path, args.source, SHA, model)
