"""Compare Phoenix.lean with the pinned Phoenix source.

    python3 -B checks/Phoenix.py UPSTREAM
    python3 -B checks/Phoenix.py UPSTREAM --model

The first form runs X's own kernel, mask, position and loss functions through a
small pure Python array class, and compares them with values printed by Lean.
The array class replaces JAX, so this checks the source's logic, not GPU
execution or float32 rounding. It needs Lean, rustc and the standard library.

The second form is optional. It uses no array substitute and no Lean. It builds
X's nano ranking model with JAX on CPU, at the QUICKSTART settings, and changes
the other candidates. notes/Phoenix.md gives the packages and the replaced parts.
"""
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import ast
import hashlib
import importlib.machinery
import math
import os
import random
import re
import shutil
import subprocess
import sys
import types

ROOT = Path(__file__).resolve().parent.parent
P = "phoenix/xrex/"
DIGESTS = {
    "phoenix/crates/common/xai-recsys/src/util.rs": "37149cb12288c83d2389c9e84a59406931ee51ce4be3ed8f1c54a32bdfda3eaf",
    "phoenix/xrex/configs/xrecsys.py": "ac49b442efb841e8d5b3973e27e2183f9fed6c34ac26d3b04bd45f44bfb62416",
    "phoenix/xrex/data/recsys/recsys_batch.py": "2cac1c4ef3c8341c81bcbd9f15595ff6048134c45efdcef139279b0a81087d8a",
    "phoenix/xrex/inference/h2d.py": "a967d607aad9fedb9dce83bae572a69ff05952e7fe994b1be06059d75693c35a",
    "phoenix/xrex/inference/launch_inference.py": "d0295494e51326fbb09434417563289984cc07fa2cc93547357280aa40c56065",
    "phoenix/xrex/models/recsys_feature_prep.py": "33df3f00c089caf50772255e68002f9476c63f9d635aa1896d7164290e171a1c",
    "phoenix/xrex/utils/log_util.py": "4e84394cb789270b626d22879d496d0e9ef16ec7298aaaf923d4ddbe9d9191df",
    "phoenix/QUICKSTART.md": "fae2b9793a1a03d7379301cc363a2f85c5b69e46f3b130a6c6e61428e2028a5d",
    "phoenix/xrex/models/attention.py": "2bc25baf61ad518ce205d82e9bad6e03720efb9ac63d1101676eba9f939be60e",
    "phoenix/xrex/models/candidate_set_block.py": "e953139bc003c3e486246b85b5a00f530986cd4c31972f444ff889905938026a",
    "phoenix/xrex/models/layers.py": "b58b881cd6199181e0eae629019ccc7ae807819f607a92dba7f6936348c0953f",
    "phoenix/xrex/models/loss_recsys.py": "778b87a7715c5dc65c6b93bc098b1355ede8324969f5e15fb2a1a22ca1b70f38",
    "phoenix/xrex/models/normalization.py": "c4be901dcda4f792bb8f2592b46ff03223c461d1262b224b9aeeb68107d5d749",
    "phoenix/xrex/models/recsys_attention.py": "9e03cd8a22c38b45ffda61752b525c122b2b0d9a1cb42e5dfa13c231054f45af",
    "phoenix/xrex/models/recsys_model.py": "c712b1b7367179e71c55724f4049ae93ac8bb4b3cde050cf03cfec0e8eec3f5d",
    "phoenix/xrex/models/transformer.py": "8a06d1993b228ecca3ae0dfa73faeaae72ec53200fe2e34a08fc1d87d6830ef0",
    "phoenix/xrex/optimizers/optim.py": "94a7d0177ce9de3a4f1ad042072258b04a7854f60841262fbd162807faf01fbd",
    "phoenix/xrex/optimizers/recsys/rowwise_adagrad.py": "f0402984280c38e23d1c8e745cd9de72ab459bbb5e5c188a949b670f195d1168",
    "phoenix/xrex/pallas/ranker_attention_fa3.py": "db396edb5ed0698f11548ac2e3418a4ef08c519616c36543391c6b94d53a0b09",
    "phoenix/xrex/pallas/ranker_attention_utils.py": "3d7c406e9096147983b6d6046826b9257973705e06b9aca4d94ad21ccc5363d3",
    "phoenix/xrex/pallas/ranker_attention_v2.py": "1ed73803ff4f90d1d336e2440f0226bb1b549fbc25a2015d8723f5eff13d53e9",
    "phoenix/xrex/pallas/ranker_attention_varlen.py": "c5603cb118ff8cb6ac71cbf8ac8513725c5bf34a456961b586c87be7cbdec8fe",
    "phoenix/reference/train_step.py": "892dc4642fa7ad6ab5a8fc5d211c92bc143cbd261c3e0d6ebd57a9847e3c4241",
}


# --- A minimal ndarray ---------------------------------------------------------

def size(shape):
    return math.prod(shape)


class Arr:
    """Row-major array. Elements are Python numbers, so Fractions stay exact."""

    def __init__(self, shape, data):
        self.shape, self.data = tuple(shape), list(data)
        assert size(self.shape) == len(self.data), (shape, len(self.data))

    ndim = property(lambda s: len(s.shape))
    T = property(lambda s: Arr(s.shape[::-1], [s.at_(i[::-1]) for i in indices(s.shape[::-1])]))
    dtype = property(lambda s: None)

    def at_(self, idx):
        n = 0
        for i, d in zip(idx, self.shape):
            n = n * d + i
        return self.data[n]

    def astype(self, dtype):
        conv = {"int": int, "bool": bool}.get(dtype, lambda x: x)
        return Arr(self.shape, map(conv, self.data))

    def reshape(self, *shape):
        shape = list(shape[0] if len(shape) == 1 and isinstance(shape[0], (tuple, list)) else shape)
        if -1 in shape:
            shape[shape.index(-1)] = len(self.data) // -size(shape)
        return Arr(shape, self.data)

    def squeeze(self, axis):
        assert self.shape[axis] == 1
        return self.reshape(self.shape[:axis % self.ndim] + self.shape[axis % self.ndim + 1:])

    def __getitem__(self, key):
        key = key if isinstance(key, tuple) else (key,)
        if Ellipsis in [k for k in key if not isinstance(k, Arr)]:
            at = [k is Ellipsis for k in key].index(True)
            fill = self.ndim - sum(k is not None for k in key) + 1
            key = key[:at] + (slice(None),) * fill + key[at + 1:]
        shape, picks, axis = [], [], 0
        for k in key + (slice(None),) * (self.ndim - sum(k is not None for k in key)):
            if k is None:
                shape.append(1)
                picks.append(None)
                continue
            if isinstance(k, slice):
                r = range(*k.indices(self.shape[axis]))
                shape.append(len(r))
                picks.append(r)
            else:
                picks.append(int(k))
            axis += 1
        out = []
        for idx in indices(shape):
            it, at = iter(idx), []
            for p in picks:
                if p is None:
                    next(it)
                else:
                    at.append(p if isinstance(p, int) else p[next(it)])
            out.append(self.at_(at))
        return Arr(shape, out)

    def _fold(self, f, axis=None, keepdims=False, **_):
        if axis is None:
            return Arr((), [f(self.data)])
        axis %= self.ndim
        rest = self.shape[:axis] + self.shape[axis + 1:]
        out = [f([self.at_(i[:axis] + (j,) + i[axis:]) for j in range(self.shape[axis])])
               for i in indices(rest)]
        return Arr(self.shape[:axis] + (1,) + self.shape[axis + 1:] if keepdims else rest, out)

    def sum(self, axis=None, keepdims=False, dtype=None):
        return self._fold(sum, axis, keepdims)

    def max(self, axis=None):
        return self._fold(max, axis)

    def __int__(self):
        (x,) = self.data
        return int(x)

    def __bool__(self):
        (x,) = self.data
        return bool(x)

    def __invert__(self):
        return Arr(self.shape, [not x for x in self.data])

    def __neg__(self):
        return Arr(self.shape, [-x for x in self.data])


def indices(shape):
    return product(*map(range, shape))


def arr(x):
    if isinstance(x, Arr):
        return x
    if isinstance(x, (list, tuple)):
        parts = [arr(p) for p in x]
        return Arr((len(parts),) + (parts[0].shape if parts else ()), [d for p in parts for d in p.data])
    return Arr((), [x])


def zipped(f, *xs):
    xs = [arr(x) for x in xs]
    n = max(x.ndim for x in xs)
    xs = [x.reshape((1,) * (n - x.ndim) + x.shape) for x in xs]
    shape = [max(ds) if 0 not in ds else 0 for ds in zip(*(x.shape for x in xs))]
    for x in xs:
        assert all(d in (1, s) for d, s in zip(x.shape, shape)), [x.shape for x in xs]
    return Arr(shape, [f(*(x.at_([0 if d == 1 else i for i, d in zip(idx, x.shape)]) for x in xs))
                       for idx in indices(shape)])


def div(a, b):
    return Fraction(a) / b if isinstance(a, (int, Fraction)) and isinstance(b, (int, Fraction)) else a / b


OPS = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b,
       "truediv": div, "floordiv": lambda a, b: a // b, "pow": lambda a, b: a ** b,
       "eq": lambda a, b: a == b, "ne": lambda a, b: a != b, "lt": lambda a, b: a < b,
       "le": lambda a, b: a <= b, "gt": lambda a, b: a > b, "ge": lambda a, b: a >= b,
       "and": lambda a, b: a & b, "or": lambda a, b: a | b, "lshift": lambda a, b: a << b}
for name, op in OPS.items():
    setattr(Arr, f"__{name}__", lambda s, o, op=op: zipped(op, s, o))
    if name not in ("eq", "ne", "lt", "le", "gt", "ge"):
        setattr(Arr, f"__r{name}__", lambda s, o, op=op: zipped(op, o, s))


class Names:
    def __init__(self, **kw):
        self.__dict__.update(kw)


def each(f):
    return lambda x, **_: Arr(arr(x).shape, map(f, arr(x).data))


def matmul(a, b, trans_b=False):
    b = b.T if trans_b else b
    return Arr((a.shape[0], b.shape[1]),
               [sum(a.at_((i, k)) * b.at_((k, j)) for k in range(a.shape[1]))
                for i, j in indices((a.shape[0], b.shape[1]))])


def concatenate(xs, axis=0):
    axis %= xs[0].ndim
    shape = list(xs[0].shape)
    shape[axis] = sum(x.shape[axis] for x in xs)
    out = []
    for idx in indices(shape):
        j = idx[axis]
        for x in xs:
            if j < x.shape[axis]:
                break
            j -= x.shape[axis]
        out.append(x.at_(idx[:axis] + (j,) + idx[axis + 1:]))
    return Arr(shape, out)


def take_clip(x, idx, mode):
    assert mode == "clip"
    return Arr(idx.shape, [x.data[min(max(i, 0), len(x.data) - 1)] for i in idx.data])


jnp = Names(
    float32="float", int32="int", int8="int", bool_="bool", ndarray=Arr,
    asarray=lambda x, dtype=None: arr(x), arange=lambda n, dtype=None: arr(list(range(n))),
    zeros=lambda s, dtype=None: Arr(s if isinstance(s, tuple) else (s,), [0] * size(s if isinstance(s, tuple) else (s,))),
    full=lambda s, v, dtype=None: Arr(s if isinstance(s, tuple) else (s,), [v] * size(s if isinstance(s, tuple) else (s,))),
    where=lambda c, a, b: zipped(lambda c, a, b: a if c else b, c, a, b),
    maximum=lambda a, b: zipped(max, a, b), minimum=lambda a, b: zipped(min, a, b),
    logical_or=lambda a, b: zipped(lambda a, b: bool(a) or bool(b), a, b),
    logical_and=lambda a, b: zipped(lambda a, b: bool(a) and bool(b), a, b),
    logical_not=lambda a: ~arr(a), abs=each(abs), exp=each(math.exp),
    clip=lambda x, lo, hi: zipped(lambda x, a, b: min(max(x, a), b), x, lo, hi),
    sum=lambda x, axis=None, keepdims=False, dtype=None: x.sum(axis, keepdims),
    max=lambda x, axis=None: x.max(axis), any=lambda x, axis=None: x._fold(any, axis),
    mean=lambda x, axis=None: x._fold(lambda v: div(sum(v), len(v)), axis),
    squeeze=lambda x: x.reshape([d for d in x.shape if d != 1]),
    expand_dims=lambda x, axis: x.reshape(x.shape[:axis % (x.ndim + 1)] + (1,) + x.shape[axis % (x.ndim + 1):]),
    concatenate=concatenate, take=take_clip, dtype=lambda x: x, finfo=lambda _: Names(max=3.4028234663852886e38),
    broadcast_to=lambda x, s: zipped(lambda a, _: a, x, Arr(s, [0] * size(s))),
    dot=lambda a, b: (a * b).sum(-1),
)


def fori(lo, hi, body, carry):
    for i in range(int(arr(lo)), int(arr(hi))):
        carry = body(i, carry)
    return carry


lax = Names(fori_loop=fori, div=lambda a, b: zipped(lambda a, b: a // b, a, b), logistic=None)
jax = Names(lax=lax, Array=Arr, nn=None)


class Pallas:
    """Program ids, loads and stores for one kernel block."""

    def __init__(self, *ids):
        self.ids, self.out = ids, {}
        self.cdiv = lambda a, b: -(-a // b)
        self.dot = matmul
        self.ds = self.dslice

    def program_id(self, axis):
        return self.ids[axis]

    @staticmethod
    def dslice(start, length=None):
        if length is None:
            return slice(None) if start is None else (0, start)
        return int(arr(start)), length

    def load(self, ref, idx, mask=None, other=None):
        idx = [i if isinstance(i, (slice, tuple)) else (int(arr(i)), None) for i in idx]
        shape = [r if i == slice(None) else i[1] for i, r in zip(idx, ref.shape) if i == slice(None) or i[1] is not None]
        starts = [0 if i == slice(None) else i[0] for i in idx]
        keep = [i == slice(None) or i[1] is not None for i in idx]
        live = Arr(shape, [True] * size(shape)) if mask is None else jnp.broadcast_to(mask, tuple(shape))
        out = []
        for pos in indices(shape):
            it = iter(pos)
            at = [s + (next(it) if k else 0) for s, k in zip(starts, keep)]
            out.append(ref.at_(at) if live.at_(pos) else other)   # unmasked reads must be in range
        return Arr(shape, out)

    def store(self, ref, idx, val, mask=None):
        base = idx[0][0]
        for r in range(val.shape[0]):
            if mask is None or mask.at_((r,) + (0,) * (mask.ndim - 1)):
                self.out[base + r] = [val.at_((r, c)) for c in range(val.shape[1])]


# --- Loading source functions --------------------------------------------------

class Exact(ast.NodeTransformer):
    """Read float literals as exact decimals."""

    def visit_Constant(self, node):
        if isinstance(node.value, float):
            return ast.copy_location(ast.Call(ast.Name("Fraction", ast.Load()), [ast.Constant(repr(node.value))], []), node)
        return node


def functions(text, names, env, exact=False):
    """Compile the named top-level functions, without decorators or annotations."""
    env = {"jnp": jnp, "lax": lax, "jax": jax, "Fraction": Fraction, "HISTORY_SEGMENT_ID": 1,
           "CANDIDATE_SEGMENT_ID": -1, "PADDING_SEGMENT_ID": 0, **env}
    body = []
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and getattr(node.targets[0], "id", "") == "DEFAULT_MASK_VALUE":
            body.append(node)
        if isinstance(node, ast.FunctionDef) and node.name in names:
            node.decorator_list, node.returns = [], None
            args = node.args
            for a in args.posonlyargs + args.args + args.kwonlyargs:
                a.annotation = None
            body.append(Exact().visit(node) if exact else node)
    module = ast.fix_missing_locations(ast.Module(body, []))
    exec(compile(module, "<upstream>", "exec"), env)
    missing = set(names) - env.keys()
    if missing:
        raise ValueError(f"missing in source: {missing}")
    return Names(env=env, **{n: env[n] for n in names})


KERNELS = ["compute_block_state_metadata", "compute_last_history_block_idx",
           "mha_forward_kernel", "mha_forward_kernel_inference"]


def run_kernel(text, kernel, seg, block, q, k, cap, values=None):
    """Attention weights per query. Values default to the identity, so column j is key j's weight."""
    n, d = len(seg), len(q[0])
    env = {"pl": Pallas(0)}
    fns = functions(text, KERNELS, env)
    segs = Arr((1, n), seg)
    state = fns.compute_block_state_metadata(segs, block).reshape(-1)
    last = fns.compute_last_history_block_idx(segs, block).reshape(-1)
    kw = {"causal": False, "window_len": -1} if kernel == "mha_forward_kernel" else {}
    eye = Arr((n, n), [float(i == j) for i, j in indices((n, n))]) if values is None else values
    out = {}
    for b in range(n // block):
        fns.env["pl"] = pal = Pallas(b)
        getattr(fns, kernel)(
            Arr((n, d), [x for r in q for x in r]), Arr((d, n), [k[j][c] for c, j in indices((d, n))]),
            eye, Arr((n,), [1] * n), Arr((n,), seg), state, last, eye,
            sm_scale=1.0, cap=cap, cap_method="soft_sign", block_q=block, block_d=eye.shape[1], block_k=block, **kw)
        out.update(pal.out)
    return [out[i] for i in range(n)]


def run_packed(text, segs, block, max_len):
    """Two or more users in one row, ranker_attention_varlen's forward kernel."""
    flat = [s for u in segs for s in u]
    n, cu = len(flat), [0]
    for u in segs:
        cu.append(cu[-1] + len(u))
    names = ["_gather_block_segments", "compute_block_state_metadata", "compute_last_history_block_idx", "mha_forward_kernel"]
    fns = functions(text, names, {"pl": Pallas(0, 0)})
    cus = arr(cu)
    state = fns.compute_block_state_metadata(arr(flat), cus, max_len, block)
    last = fns.compute_last_history_block_idx(arr(flat), cus, max_len, block)
    eye = Arr((n, n), [float(i == j) for i, j in indices((n, n))])
    zero = Arr((n, 1), [0.0] * n)
    out = {}
    for u, b in product(range(len(segs)), range(max_len // block)):
        fns.env["pl"] = pal = Pallas(b, u)
        fns.mha_forward_kernel(zero, zero, eye, None, arr(flat), cus, cus, state[u], last[u], eye,
                               sm_scale=1.0, cap=-1.0, cap_method="tanh", causal=False, window_len=-1,
                               block_q=block, block_d=n, block_k=block)
        out.update(pal.out)
    return [out[i] for i in range(n)]


# --- Lean ----------------------------------------------------------------------

RUST = """
struct Info { author_id: u64, tweet_id: u64 }
struct Action { tweet_info: Option<Info> }
struct Table;
impl Table {
    fn hash_author_id(&self, id: i64, _: usize) -> i32 { id as i32 }
    fn hash_item_id(&self, id: i64, _: usize) -> i32 { id as i32 }
}
struct Model { hash_table: Table }
fn place(agg_user_actions: &[Action], history_seq_len: usize) -> Vec<i64> {
    let model_config = Model { hash_table: Table };
    let (num_author_hashes, num_item_hashes) = (1, 1);
    let mut history_auth_hashes = vec![0i32; history_seq_len];
    let mut history_post_hashes = vec![0i32; history_seq_len];
    let mut history_post_ids = vec![0i64; history_seq_len];
%s
                valid_entry_count += 1;
            }
        }
    history_post_ids
}
fn main() {
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let actions: Vec<Action> = line.chars().enumerate().map(|(i, c)| {
            let id = i as u64 + 1;
            Action { tweet_info: match c {
                'x' => Some(Info { author_id: 7, tweet_id: id }),
                'a' => Some(Info { author_id: 0, tweet_id: id }),
                't' => Some(Info { author_id: 7, tweet_id: 0 }),
                _ => None,
            } }
        }).collect();
        println!("{:?}", place(&actions, 128));
    }
}
"""


def packing_cases(rng):
    """Submitted events, oldest first. Only `x` has both IDs."""
    yield from ("", "x" * 126, "x" * 127, "x" * 128, "x" * 1000, "x" * 1000 + "at", "x" * 500 + "." + "x" * 127)
    for _ in range(200):
        yield "".join(rng.choices("xat.", (60, 1, 1, 1), k=rng.randint(100, 400)))


def check_packing(tmp, util, cases):
    """Run the engine's own event loop. Returns the stored count for each case."""
    loop = util[util.index("        let start = agg_user_actions.len().saturating_sub(history_seq_len);"):]
    loop = loop[:loop.index("\n            }\n        }\n") + 1]
    head, stored, rest = loop.partition("                history_post_ids[valid_entry_count] = tweet_id;\n")
    # What is left out copies features at index valid_entry_count and must not move it.
    need(stored and not re.search(r"\b(continue|break|return)\b", rest) and rest.count("valid_entry_count +=") == 1
         and rest.endswith("valid_entry_count += 1;\n"), "event loop changed")
    (tmp / "place.rs").write_text(RUST.replace("%s", head + stored))
    subprocess.run(["rustc", "-A", "warnings", "-o", tmp / "place", tmp / "place.rs"], check=True, cwd=tmp)
    out = subprocess.run([tmp / "place"], input="".join(c + "\n" for c in cases), text=True,
                         stdout=subprocess.PIPE, check=True).stdout.splitlines()
    need(len(out) == len(cases), "packing output length")
    counts = []
    for case, line in zip(cases, out):
        first = max(0, len(case) - 128)
        kept = [i + 1 for i in range(first, len(case)) if case[i] == "x"]
        need(ast.literal_eval(line) == kept + [0] * (128 - len(kept)), ("packing", case))
        counts.append(len(kept))
    return counts


def lean(tmp, *args):
    done = subprocess.run(["lean", *map(str, args)], cwd=tmp, text=True, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env={**os.environ, "LEAN_PATH": str(tmp)})
    return done.returncode == 0, done.stdout


def audit(tmp, model):
    code = re.sub(r"/-.*?-/|--[^\n]*", " ", model, flags=re.S)
    banned = re.findall(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b", code)
    if banned:
        return False, f"banned in Phoenix.lean: {sorted(set(banned))}"
    names, space = [], []
    for kind, name in re.findall(r"^(namespace|end|theorem) (\S+)", code, re.M):
        if kind == "namespace":
            space.append(name)
        elif kind == "end" and space and space[-1] == name:
            space.pop()
        elif kind == "theorem":
            names.append(".".join(space + [name]))
    path = tmp / "PhoenixAudit.lean"
    path.write_text("import Phoenix\n" + "".join(f"#print axioms {n}\n" for n in names))
    ok, out = lean(tmp, path)
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    seen = len(re.findall(r"^'Phoenix\.", out, re.M))
    ok = ok and bool(names) and seen == len(names) and used <= {"propext", "Classical.choice", "Quot.sound"}
    return ok, f"{len(names)} theorems, axioms {sorted(used)}" if ok else out


TABLES = """import Phoenix
open Phoenix
def digits (n k : Nat) : Nat → List Int
  | 0 => []
  | m+1 => (((n / k^m % 3 : Nat) : Int) - 1) :: digits n k m
def seg (xs : List Int) (i : Nat) : Int := xs.getD i 0
def show' (r : Row) : String := toString ((vis r).flatten)
def bit (n i : Nat) : Bool := n.testBit i
def events (s : String) : List Bool := s.toList.map (· == 'x')
def main : IO Unit := do
  for (B, nb) in [(2, 2), (2, 3), (3, 2)] do
    for n in List.range (3^(B*nb)) do
      let s := seg (digits n 3 (B*nb))
      for i in List.range (B*nb) do
        IO.println s!"train {B} {nb} {n} {i} {show' (trainRow s B nb i)}"
        IO.println s!"infer {B} {nb} {n} {i} {show' (inferRow s B nb i)}"
  for a in List.range 27 do
    for b in List.range 81 do
      let s := seg (digits a 3 3 ++ digits b 3 4)
      for r in List.range 3 do
        IO.println s!"pack {a} {b} {r} {show' (packedRow s 0 3 2 2 r)}"
      for r in List.range 4 do
        IO.println s!"pack {a} {b} {3+r} {show' (packedRow s 3 4 2 2 r)}"
  for pre in List.range 3 do
    for hist in List.range 5 do
      for m in List.range 128 do
        let v := bit m
        IO.println s!"pos {pre} {hist} {m} {(List.range 7).map (ropePos v pre (pre+hist))}"
        for p in [false, true] do
          IO.println s!"seg {pre} {hist} {m} {p} {(List.range 7).map (segmentIds v (pre+hist) p)}"
  for n in List.range 600 do IO.println s!"pad {n} {paddedLen n}"
  for start in List.range 7 do
    for q in List.range 6 do
      IO.println s!"mask {start} {q} {(List.range 6).map (fa3Mask start 6 q)}"
"""


def rat(x):
    x = Fraction(x)
    return f"(({x.numerator} : Rat) / {x.denominator})"


def rats(text):
    return [Fraction(x) for x in re.findall(r"-?\d+(?:/\d+)?", text)]


# --- Comparisons ---------------------------------------------------------------

def need(ok, what):
    if not ok:
        raise AssertionError(what)


def digits(n, m):
    return [n // 3 ** e % 3 - 1 for e in reversed(range(m))]


def close(a, b):
    return abs(a - b) <= 1e-9 * max(1, abs(a), abs(b))


def matches(weights, keys, logits=None):
    """Weights must be the softmax over exactly `keys`."""
    e = {j: math.exp(logits[j]) if logits else 1.0 for j in keys}
    total = sum(e.values())
    return len(keys) == len(e) and all(
        close(w, e[j] / total if j in e else 0.0) and (w > 0) == (j in e) for j, w in enumerate(weights))


def soft_sign(c, x):
    return x / (1 + abs(x) / c)


SHAPES = [((2, 2), 1), ((2, 3), 4), ((3, 2), 4)]   # (block, blocks), sampling step


def check_kernels(text, table, rng, stop_at_mismatch=False, shapes=SHAPES):
    count = 0
    for (block, blocks), step in shapes:
        n = block * blocks
        for code in range(rng.randrange(step), 3 ** n, step):
            seg = digits(code, n)
            # Zero logits expose the read set exactly. Random ones test the softmax and cap.
            rand = code % 3 == 0
            q = [[rng.uniform(-9, 9) for _ in range(2)] if rand else [0.0, 0.0] for _ in range(n)]
            k = [[rng.uniform(-9, 9) for _ in range(2)] for _ in range(n)]
            for kind, kernel in (("train", "mha_forward_kernel"), ("infer", "mha_forward_kernel_inference")):
                got = run_kernel(text, kernel, seg, block, q, k, 5.0)
                for i in range(n):
                    keys = table[kind, block, blocks, code, i]
                    logits = [soft_sign(5.0, sum(a * b for a, b in zip(q[i], k[j]))) for j in range(n)]
                    if not matches(got[i], keys if seg[i] else [], logits):
                        if stop_at_mismatch:
                            return -1
                        raise AssertionError((kind, block, seg, i, keys, got[i]))
                    need(seg[i] or keys == [], "padding query reads nothing")
                    count += 1
    return count


MISSING = [("data/recsys/recsys_batch.py", "\nfrom xrex.data.user_debias_feed import ", "user_debias_feed*"),
           ("inference/h2d.py", "\nfrom xrex.inference.worker_shm import ", "worker_shm*"),
           ("utils/log_util.py", "\nfrom xai_logging_utils.structured import ", "xai_logging_utils*")]


def quickstart_weight(text, kernel, events):
    """Weight candidate 130 puts on itself and on the other 15, quickstart shape, equal logits."""
    seg = [1] * (2 + events) + [0] * (128 - events) + [-1] * 16 + [0] * 110
    flat = [[0.0]] * 256
    split = Arr((256, 2), [float(x) for i in range(256) for x in (i == 130, 130 < i < 146)])
    return run_kernel(text, kernel, seg, 128, flat, flat, -1.0, split)[130]


def check_packed(text, table, rng):
    count = 0
    for a in range(27):
        for b in rng.sample(range(81), 9):
            got = run_packed(text, [digits(a, 3), digits(b, 4)], 2, 4)
            for i in range(7):
                need(matches(got[i], table["pack", a, b, i]), ("pack", a, b, i, got[i]))
                count += 1
    return count


def check_layout(text, utils, out):
    fns = functions(text, ["attention_segment_ids", "right_anchored_rope_positions"], {})
    mask = functions(utils, ["history_candidate_mask"], {})
    iota = lambda _, shape, axis: Arr(shape, [i[axis] for i in indices(shape)])
    expr = re.search(r"target_len = (.+)\n", text[text.index("def pad_to_next_128_multiple"):]).group(1)
    count = 0
    for kind, *key, value in out:
        if kind in ("pos", "seg"):
            pre, hist, m = map(int, key[:3])
            v = Arr((1, 7), [bool(m >> i & 1) for i in range(7)])
            if kind == "pos":
                got = fns.right_anchored_rope_positions(v, hist, pre)[..., 0].data
            else:
                got = fns.attention_segment_ids(v, pre + hist, key[3] == "true").data
        elif kind == "pad":
            size_names = {name: int(key[0]) for name in re.findall(r"[a-zA-Z_]\w*", expr)}
            got = [eval(expr, {"__builtins__": {}}, size_names)]
        else:
            start, q = map(int, key)
            got = mask.history_candidate_mask(q, 1, 0, 6, 0, start, start, 6, broadcasted_iota_fn=iota).data
        need([int(x) for x in got] == value, (kind, key, value, got))
        count += 1
    return count


def loss_cases(text, model_text, rng):
    """(label, Lean expression, value from the source), exact rationals throughout."""
    optax = Names(sigmoid_binary_cross_entropy=lambda logits, targets: logits)   # BCE is an input here
    src = functions(text, ["multihot_loss_weights", "multihot_loss_compute", "continuous_loss_weights",
                           "continuous_loss_compute", "request_relative"],
                    {"optax": optax, "P": lambda *a: None,
                     "with_sharding_constraint_unless_manual": lambda x, _: x}, exact=True)
    f = lambda lo=-5, hi=5: Fraction(rng.randint(lo * 12, hi * 12), 12)
    for _ in range(40):
        n, h = rng.randint(1, 4), rng.randint(1, 3)
        real = [rng.randint(0, 1) for _ in range(n)]
        w = [f(0, 3) for _ in range(n)]
        b = [[f() for _ in range(h)] for _ in range(n)]
        on = [[rng.randint(0, 1) for _ in range(h)] for _ in range(n)]
        got = src.multihot_loss_compute(arr([b]), arr([b]), arr([real]), arr([on]), arr([w]))[0]
        rows = ", ".join("⟨%s, %s, [%s]⟩" % (str(bool(real[i])).lower(), rat(w[i]), ", ".join(
            f"({str(bool(on[i][j])).lower()}, {rat(b[i][j])})" for j in range(h))) for i in range(n))
        yield f"multihot [{rows}]", got.data[0]

        s, gt, pred = f(1, 6), [f(-3, 8) for _ in range(n)], [f() for _ in range(n)]
        got = src.continuous_loss_compute(arr([gt]), arr([pred]), arr([[bool(r) for r in real]]),
                                          arr([[False] * n]), s, "huber", True, arr([w]))[0]
        ws = [w[i] * real[i] for i in range(n)]
        pairs = ", ".join(f"(huber ({rat(pred[i])} - clip 0 {rat(s)} {rat(gt[i])} / {rat(s)}), {rat(ws[i])})"
                          for i in range(n))
        yield f"weighted {rat(sum(ws))} [{pairs}]", got.data[0]

        rel, ok = src.request_relative(arr([gt]), arr([[bool(r) for r in real]]), 1)
        xs = "[%s]" % ", ".join(f"({str(bool(real[i])).lower()}, {rat(gt[i])})" for i in range(n))
        yield f"relative {xs} ({str(bool(real[0])).lower()}, {rat(gt[0])})", rel.data[0]
        need(ok.data == [bool(real[i]) and sum(real) > 1 for i in range(n)], "request_relative mask")

    # Two statements of _decode_cread, at the default power and scale.
    tree = next(x for x in ast.walk(ast.parse(model_text))
                if isinstance(x, ast.FunctionDef) and x.name == "_decode_cread")
    body = [x for x in tree.body if isinstance(x, ast.Assign) and getattr(x.targets[0], "id", "") in ("deltas", "restored")]
    code = compile(ast.fix_missing_locations(ast.Module([Exact().visit(x) for x in body], [])), "<cread>", "exec")
    for _ in range(40):
        t = sorted(f(1, 9) for _ in range(4))
        phi = [f(0, 1) for _ in t]
        env = {"jnp": jnp, "Fraction": Fraction, "scale": 1, "power": 1, "thresholds": tuple(t), "phi": arr([phi])}
        exec(code, env)
        yield "cread 0 [%s]" % ", ".join(f"({rat(p)}, {rat(x)})" for p, x in zip(phi, t)), env["restored"].data[0]


def with_pass_in_body(text):
    """recsys_model.py does not parse as published: line 4497 is a `pass` inside a parameter list."""
    try:
        ast.parse(text)
    except SyntaxError as error:
        need(error.lineno == 4497, f"new syntax error: {error}")
    else:
        raise AssertionError("recsys_model.py parses now")
    head, tail = "    def sequence_outputs_hook(\n", "        self,\n        out_embeddings: jax.Array,\n" \
        "        padding_mask: jax.Array | None,\n        candidate_start_offset: int | None,\n    ) -> None:\n"
    need(text.count(head + "        pass\n" + tail) == 1, "misplaced pass")
    print("recsys_model.py: syntax error at line 4497 confirmed, `pass` moved to the body in memory")
    return text.replace(head + "        pass\n" + tail, head + tail + "        pass\n")


def main(upstream):
    text = {}
    for path, digest in DIGESTS.items():
        data = (upstream / path).read_bytes()
        need(hashlib.sha256(data).hexdigest() == digest, f"unexpected source: {path}")
        text[path.removeprefix(P)] = data.decode()
    model = (ROOT / "Phoenix.lean").read_text()
    v2, packed = text["pallas/ranker_attention_v2.py"], text["pallas/ranker_attention_varlen.py"]
    recsys = with_pass_in_body(text["models/recsys_model.py"])

    with TemporaryDirectory(prefix="phoenix-lean-") as name:
        tmp = Path(name)
        (tmp / "Phoenix.lean").write_text(model)
        ok, out = lean(tmp, "-DwarningAsError=true", "-o", tmp / "Phoenix.olean", "Phoenix.lean")
        need(ok, out)
        events = list(packing_cases(random.Random(4)))
        counts = check_packing(tmp, text["phoenix/crates/common/xai-recsys/src/util.rs"], events)
        cases = list(loss_cases(text["models/loss_recsys.py"], recsys, random.Random(3)))
        (tmp / "Tables.lean").write_text(TABLES + "".join(
            f"  IO.println (windowValid 128 (events \"{e}\"))\n" for e in events))
        (tmp / "Losses.lean").write_text("import Phoenix\nopen Phoenix\ndef main : IO Unit := do\n" + "".join(
            f"  IO.println s!\"{{({e} : Rat)}}\"\n" for e, _ in cases))
        with ThreadPoolExecutor(3) as pool:
            jobs = [pool.submit(audit, tmp, model), pool.submit(lean, tmp, "--run", "Tables.lean"),
                    pool.submit(lean, tmp, "--run", "Losses.lean")]
            (ok, note), tables, losses = (j.result() for j in jobs)
        need(ok, note)
        need(tables[0], tables[1])
        need(losses[0], losses[1])
    print("Lean:", note)

    table, layout, stored = {}, [], []
    for line in tables[1].splitlines():
        if line.isdigit():
            stored.append(int(line))
            continue
        kind, *rest = line.replace("[", " [", 1).split(None, 1)[0], *line.split(None, 1)[1].rsplit("[", 1)
        key = rest[0].split()
        if kind == "pad":
            layout.append(("pad", key[0], [int(key[1])]))
            continue
        value = [{"true": 1, "false": 0}.get(x) if x in ("true", "false") else int(x)
                 for x in rest[1].rstrip("]").replace(",", " ").split()]
        if kind in ("train", "infer", "pack"):
            table[(kind, *map(int, key))] = value
        else:
            layout.append((kind, *key, value))

    with ProcessPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        rows = [pool.submit(check_kernels, v2, table, random.Random(i), False, [shape])
                for i, shape in enumerate(SHAPES)]
        pack = pool.submit(check_packed, packed, table, random.Random(2))
        weights = {(k, n): pool.submit(quickstart_weight, v2, k, n) for n in (0, 126, 127, 128)
                   for k in ("mha_forward_kernel", "mha_forward_kernel_inference")}
        print("v2 kernels:", sum(r.result() for r in rows), "query rows match")
        print("packed kernel:", pack.result(), "query rows match")
        weights = {key: w.result() for key, w in weights.items()}
    need(stored == counts, "Lean window count")
    print("history packing:", len(events), "event lists through the engine's Rust loop match windowValid")
    print("layout:", check_layout(recsys, text["pallas/ranker_attention_utils.py"], layout), "cases match")
    values = losses[1].splitlines()
    need(len(values) == len(cases), "loss output length")
    for (expr, want), got in zip(cases, values):
        need(Fraction(got.strip("()")) == want, (expr, want, got))
    print("losses:", len(cases), "exact matches")

    # The comparison must notice a kernel that masks differently.
    for old, new in (("seg_k == HISTORY_SEGMENT_ID", "seg_k != 9"),
                     ("last_history_k_block_idx + 1,", "last_history_k_block_idx,")):
        need(old in v2 and check_kernels(v2.replace(old, new), table, random.Random(1), True) == -1,
             f"mutation not detected: {new}")
    print("mutated kernels: 2 of 2 rejected")

    quick = text["phoenix/QUICKSTART.md"]
    serve = quick[quick.index("attn_impl=pallas_ranker_attn_infer") - 400:]
    grab = lambda key: int(re.search(rf"{key}[ =](\d+)", serve).group(1))
    total, cands, hist = grab("sequence_len"), grab("--candidate_seq_len"), grab("--history_seq_len")
    need((total, cands, hist) == (146, 16, 128), "quickstart layout")
    print(f"quickstart: candidates start at {total - cands}, {(total - cands) % 128} past a block boundary")
    print("quickstart shape, equal logits, weight of candidate 130 on (itself, the other 15):")
    for n in (0, 126, 127, 128):
        train, infer = weights["mha_forward_kernel", n], weights["mha_forward_kernel_inference", n]
        need(close(train[0], 1 / (n + 3)) and train[1] == 0, (n, train))
        want = (1 / 256, 15 / 256) if n >= 127 else (1 / 129, 0)
        need(all(map(close, infer, want)), (n, infer))
        print(f"  {n:3} valid events: training ({train[0]:.4f}, {train[1]:.4f}), serving ({infer[0]:.4f}, {infer[1]:.4f})")

    # What stops the documented command from starting, besides the syntax error.
    for path, line, module in MISSING:
        need(line in text[path], ("import", path))
        need(not list(upstream.rglob(module)), ("module is present", module))
    print("absent from the release but imported at module level: xrex.data.user_debias_feed,")
    print("  xrex.inference.worker_shm, xai_logging_utils")


# --- Optional: X's kernels and model under JAX ------------------------------------

QUICKSTART = """num_devices_per_process=1 ep=1 dp=1 num_negatives_per_example=0 num_global_negatives_per_example=0
    history_seq_len=128 candidate_seq_len=16 attn_impl=pallas_ranker_attn_infer use_seqpack=False
    right_anchored_rope=True bs_per_device=1 parallel_config.num_devices_per_process=1
    model_config.model_config.sequence_len=146""".split()


class Missing(types.ModuleType):
    """Stands in for a module that is absent from the release or not built here."""
    def __init__(self, name):
        super().__init__(name)
        self.__spec__ = importlib.machinery.ModuleSpec(name, None, is_package=True)
        self.__path__ = []

    def __getattr__(self, name):
        if name.startswith("__"):
            raise AttributeError(name)
        return type(name, (), {})


def import_release(upstream, tmp):
    """A private copy that can be imported: syntax error repaired, protos generated, absent modules stubbed."""
    from grpc_tools import protoc
    for part in ("xrex", "python"):
        shutil.copytree(upstream / "phoenix" / part, tmp / part)
    broken = tmp / "xrex/models/recsys_model.py"
    broken.write_text(with_pass_in_body(broken.read_text()))
    proto = tmp / "python/common/xai-proto"
    files = [str(f) for f in (proto / "proto").glob("*.proto")]
    need(protoc.main(["protoc", f"-I{proto / 'proto'}", f"--python_out={proto / 'xai_proto'}",
                      f"--grpc_python_out={proto / 'xai_proto'}", *files]) == 0, "protoc")
    for f in (proto / "xai_proto").glob("*_pb2*.py"):
        f.write_text(re.sub(r"^import (\w+_pb2)", r"from . import \1", f.read_text(), flags=re.M))
    sys.path[:0] = [str(tmp / d) for d in ("", "python/common/xai-proto", "python/common/xai-configlib/src",
                                           "python/common/xai-gimmick/src", "python/training/xai-checkpointing")]
    for name in ("xai_logging_utils", "xai_logging_utils.structured", "xai_logging_utils.tee",
                 "xai_recsys_engine", "xai_recsys_engine.xai_recsys_engine", "xrex.data.user_debias_feed"):
        sys.modules[name] = Missing(name)
    sys.modules["xrex.data.user_debias_feed"].HISTORY_STATS_COLUMNS = ()


def jax_kernels(jax, np):
    """One head, 256 tokens, random inputs. Only the other 15 candidates' keys and values change."""
    jnp = jax.numpy
    from xrex.pallas import ranker_attention_v2 as v2, ranker_attention_varlen as packed
    # The interpreter cannot run GPU assembly, so the two instructions become the functions they approximate.
    packed._v2_asm = lambda asm, x: jnp.exp2(x) if asm.startswith("ex2") else 1 / x
    rng = np.random.default_rng(0)
    q, k, v, k2, v2_ = (rng.normal(size=(256, 1, 8)).astype(np.float32) for _ in range(5))
    k2, v2_ = (np.where(((np.arange(256) > 130) & (np.arange(256) < 146))[:, None, None], new, old)
               for new, old in ((k2, k), (v2_, v)))
    ones, cu = jnp.ones(256), jnp.asarray([0, 256])
    whole = lambda f, **kw: lambda k, v, s: f(q[None], k[None], v[None], ones[None], s[None], interpret=True, **kw)[0]
    v1 = lambda config: lambda k, v, s: packed._mha_v1(
        q, k, v, ones, s, cu, cu, 256, 256, causal=False, config=config, interpret=True)
    kernels = {"serving, v2": whole(v2.mha_inference_gqa), "training, unpacked": whole(v2.mha, causal=False),
               "training, packed v1, 128-key blocks (A100)": v1(packed.HOPPER_CONFIG),
               "training, packed v1, 64-key blocks (GB200, GB300)": v1(packed.BLACKWELL_CONFIG),
               "training, packed v2, 32-key blocks (H100, H200)": lambda k, v, s: packed._v2_forward(
                   q, k, v, s, cu, cu, 256, 256, 1.0, -1.0, packed.HOPPER_V2_CONFIG, False)[0]}
    for name, kernel in kernels.items():
        moved = {}
        for n in (126, 127):
            seg = jnp.asarray([1] * (2 + n) + [0] * (128 - n) + [-1] * 16 + [0] * 110, jnp.int32)
            a, b = (np.asarray(kernel(jnp.asarray(x), jnp.asarray(y), seg)).reshape(256, 8)
                    for x, y in ((k, v), (k2, v2_)))
            need(np.isfinite(a).all() and np.abs(a[130]).max() > 0, (name, n, "output"))
            moved[n] = float(np.abs(a - b)[130].max())
        print(f"  {name}: candidate 130 moves by {moved[126]:.3g} at 126 events, {moved[127]:.3g} at 127", flush=True)
        need(moved[126] == 0 and (moved[127] > 0) == name.startswith("serving"), (name, moved))


def jax_model(jax, np):
    """X's nano ranking model and config at the QUICKSTART settings, random weights and embeddings."""
    from dataclasses import replace
    import haiku as hk
    jnp = jax.numpy
    from xrex.configs.xrecsys import CONFIGS
    from xrex.driver.config_factory import build_eval_configs
    from xrex.models.recsys_embedding import RecsysEmbeddings
    from xrex.models.sharding_context import make_legacy_sharding_context
    _, run = build_eval_configs(CONFIGS["home_direct_packed_nano_offline_kafka_dump"], QUICKSTART)
    model, parallel = run.model_config, run.parallel_config
    attn = model.model_config.attn_config
    need((model.num_user_prefix_tokens, model.history_seq_len, model.candidate_seq_len, model.pad_candidates_to_128,
          model.attend_padded_history, model.candidate_set_attention, model.model_config.num_layers, attn.attn_impl)
         == (2, 128, 16, True, False, False, 4, "pallas_ranker_attn_infer"), "config")
    mesh = jax.sharding.Mesh(np.array(jax.devices()[:1]).reshape(parallel.mesh_shape()), parallel.mesh_axis_names())
    blank, width = run.dataset.example_data(1), model.emb_table_width

    def request(n, seed):
        """n valid events. The seed changes only the embeddings of candidates 1 to 15."""
        batch, same, other = jax.tree.map(np.copy, dict(blank)), np.random.default_rng(1), np.random.default_rng(seed)
        batch["user_hashes"][:], batch["user_ip_hashes"][:] = 7, 9
        for name, count, time in (("history_seq", n, 1_750_000_000), ("candidate_seq", 16, 1_750_000_500)):
            batch[name]["post_hashes"][:, :count], batch[name]["auth_hashes"][:, :count] = 11, 12
            batch[name]["impr_ts"][:, :count] = time
        emb = lambda rows, rng=same: rng.normal(size=(1, rows * 2, width)).astype(np.float32)
        history = [emb(128), emb(128)]
        for h in history:
            h[:, 2 * n:] = 0
        user, ip = emb(1), emb(1)
        cands = [np.concatenate([emb(1), emb(15, other)], 1) for _ in range(2)]
        parts = (user, history[0], cands[0], history[1], cands[1], ip)
        return batch, RecsysEmbeddings(*(jnp.asarray(x, jnp.bfloat16) for x in parts))

    def forward(impl):
        cfg = replace(model, model_config=replace(model.model_config, attn_config=replace(attn, attn_impl=impl)))
        return hk.transform(lambda b, e: cfg.make(
            sharding_context=make_legacy_sharding_context(mesh)).forward(b, e)[:2])

    with mesh:
        nets = {name: forward(impl) for name, impl in (("serving", "pallas_ranker_attn_infer"),
                                                       ("training, unpacked", "pallas_ranker_attn"))}
        params = jax.jit(nets["serving"].init)(jax.random.PRNGKey(0), *request(128, 2))
        leaves, tree = jax.tree.flatten(params)
        keys = jax.random.split(jax.random.PRNGKey(5), len(leaves))
        # Output layers start at zero, which would hide every difference.
        zero = [not np.asarray(x.astype(jnp.float32)).any() for x in leaves]
        params = jax.tree.unflatten(tree, [(0.02 * jax.random.normal(k, x.shape)).astype(x.dtype) if z else x
                                           for x, k, z in zip(leaves, keys, zero)])
        print(f"nano model: {sum(x.size for x in leaves):,} random parameters, {sum(zero)} zero arrays replaced by noise")
        for name, net in nets.items():
            apply = jax.jit(lambda b, e, net=net: net.apply(params, jax.random.PRNGKey(3), b, e))
            for n in (126, 127):
                a, b = (np.concatenate([np.asarray(x[0, 0].astype(jnp.float32)).ravel() for x in apply(*request(n, s))])
                        for s in (2, 3))
                need(np.isfinite(a).all() and a.any(), (name, n, "output"))
                print(f"  {name}, {n} events: {int((a != b).sum())} of {a.size} outputs of candidate 0 change, "
                      f"by up to {np.abs(a - b).max():.3g} (largest output {np.abs(a).max():.3g})", flush=True)
                need((a != b).any() == (name == "serving" and n == 127), (name, n))


def model_mode(upstream):
    for path, digest in DIGESTS.items():
        need(hashlib.sha256((upstream / path).read_bytes()).hexdigest() == digest, f"unexpected source: {path}")
    os.environ["JAX_PLATFORMS"] = "cpu"
    with TemporaryDirectory(prefix="phoenix-model-") as name:
        import_release(upstream, Path(name))
        import jax
        import numpy as np
        from jax.experimental import pallas
        call = pallas.pallas_call
        pallas.pallas_call = lambda *a, **kw: call(*a, **{**kw, "interpret": True})
        print(f"JAX {jax.__version__} on {jax.default_backend()}, Pallas interpreter; only the other 15 candidates change")
        jax_kernels(jax, np)
        jax_model(jax, np)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[2] == "--model":
        model_mode(Path(sys.argv[1]))
    elif len(sys.argv) == 2:
        main(Path(sys.argv[1]))
    else:
        sys.exit(__doc__)
