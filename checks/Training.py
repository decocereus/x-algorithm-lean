"""Compare Training.lean with the pinned Phoenix training source.

    python3 -B checks/Training.py UPSTREAM

Runs X's own checkpoint, optimizer, loss and label functions on a small pure
Python array class and compares them with values printed by Lean. The array
class stands in for JAX and NumPy. This checks the source's logic, not orbax,
TensorStore, XLA or float32 rounding. Square roots are rational approximations
that both sides share. Float literals in the source are read as exact fractions.
"""
from collections import namedtuple
from contextlib import nullcontext
from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import __future__
import ast
import asyncio
import functools
import hashlib
import inspect
import json
import logging
import math
import os
import random
import re
import struct
import subprocess
import sys
import typing
import zlib

ROOT = Path(__file__).resolve().parent.parent
CK = "phoenix/python/training/xai-checkpointing/xai_checkpointing/"
X = "phoenix/xrex/"
DIGESTS = {
    "phoenix/python/training/xai-checkpointing/xai_checkpointing/checksum.py":
        "3237354c736fc4659e817180cf10e8b450a68634ed736d1cbe688f6d3fd92182",
    "phoenix/python/training/xai-checkpointing/xai_checkpointing/common.py":
        "5ad5281d06c98b47b152875346edbe614512801692f44fdd8d7ef737e1dd8e9a",
    "phoenix/python/training/xai-checkpointing/xai_checkpointing/load.py":
        "bbe8e8a46d4590d6b319e10d21ec9c03d87af0126aae8023047bedae67de7cd1",
    "phoenix/python/training/xai-checkpointing/xai_checkpointing/tree_util.py":
        "2ad8cdf52e042d2512cec989db8501c754a40124dc1c84ccb62da17030dad620",
    "phoenix/xrex/data/cold_pool_filter.py":
        "289b703cb0065c33ceae2b042469143ebc68acd4e15e09d98206c5d0c66b16b9",
    "phoenix/xrex/data/conversion_labels.py":
        "63462b1cae6ec670b77694536b9ded57edc1235483b4907fa9ca84f8990f55dc",
    "phoenix/xrex/data/recsys/sequence_packing.py":
        "79ccc83956f5faaaacb8938d655ebe6a070f1e7f0bca15e1adc0d2cc9adc092e",
    "phoenix/xrex/models/loss_recsys.py":
        "778b87a7715c5dc65c6b93bc098b1355ede8324969f5e15fb2a1a22ca1b70f38",
    "phoenix/xrex/models/recsys_distillation_loss.py":
        "25a9ff40de462a7520ac312f0cb8a000ab8bb910d711ef3d01e9049869349bc5",
    "phoenix/xrex/models/recsys_two_tower_model.py":
        "3c43aa0d7ce8621f0e27074c6152e1d4bd471279a4a85f4e19bc759e854e087a",
    "phoenix/xrex/optimizers/optim.py":
        "94a7d0177ce9de3a4f1ad042072258b04a7854f60841262fbd162807faf01fbd",
    "phoenix/xrex/optimizers/recsys/muon_h.py":
        "519aca7f7484c0103cdfe64982015463a8ad617065601a22561447cb6d119c92",
    "phoenix/xrex/optimizers/recsys/rowwise_adagrad.py":
        "f0402984280c38e23d1c8e745cd9de72ab459bbb5e5c188a949b670f195d1168",
    "phoenix/xrex/train/misc.py":
        "a1148792ec8c76f0d8fc7c62b38199f69d99f628ccbb6dd05416809c2ce5c30b",
    "phoenix/xrex/train/row_embedding_restore.py":
        "551f0b4ecbe13613816cf86bbab9aa78981924cec71dc72b6c68e82816747bb1",
    "phoenix/xrex/train/trainer.py":
        "c5525bc05fa65755ddcc6717d051c9566a16a5b7d9621d80a316ef7a8a9fe92b",
    "phoenix/xrex/train/trainer_recsys.py":
        "b4c689f50bb523397533cdd56180a9f58667f6fe05cd2b06a830eab25ea1c4d6",
    "phoenix/xrex/utils/checkpointing.py":
        "b62cda2da72e5a9801ba94ffcfdabe1e81fd333bbf68ca0afdcdf9d8fa3fc680",
}
rng = random.Random(706805)
logging.disable(logging.CRITICAL)  # the source logs every skipped tensor


# --- Arrays --------------------------------------------------------------------

def indices(shape):
    return product(*map(range, shape))


class Arr:
    """Row-major array of Python numbers with NumPy broadcasting."""

    def __init__(self, shape, data):
        self.shape, self.data = tuple(shape), list(data)
        assert math.prod(self.shape) == len(self.data), (shape, len(self.data))

    ndim = property(lambda s: len(s.shape))
    size = property(lambda s: len(s.data))
    dtype = "float32"

    def pos(self, idx):
        n = 0
        for i, d in zip(idx, self.shape, strict=True):
            n = n * d + i
        return n

    def astype(self, dtype, copy=True):
        conv = {"bool": bool, "int": int}.get(dtype, lambda x: x + 0 if isinstance(x, bool) else x)
        return Arr(self.shape, map(conv, self.data))

    def reshape(self, *shape):
        shape = list(shape[0] if isinstance(shape[0], (tuple, list)) else shape)
        if -1 in shape:
            shape[shape.index(-1)] = len(self.data) // -math.prod(shape)
        return Arr(shape, self.data)

    def picks(self, key):
        """(result shape, positions in self.data)"""
        key = key if isinstance(key, tuple) else (key,)
        if any(k is Ellipsis for k in key):
            at = [k is Ellipsis for k in key].index(True)
            key = key[:at] + (slice(None),) * (self.ndim - sum(k is not None for k in key) + 1) + key[at + 1:]
        shape, axes, axis = [], [], 0
        for k in key + (slice(None),) * (self.ndim - sum(k is not None for k in key)):
            if k is None:
                shape.append(1)
                axes.append(None)
                continue
            if isinstance(k, Arr) and k.data and all(isinstance(b, bool) for b in k.data):
                assert k.shape == (self.shape[axis],)
                k = [i for i, b in enumerate(k.data) if b]  # a mask, not positions
            if isinstance(k, (slice, Arr, list)):
                r = (range(*k.indices(self.shape[axis])) if isinstance(k, slice)
                     else [i % self.shape[axis] for i in getattr(k, "data", k)])
                shape.append(len(r))
                axes.append(r)
            else:
                axes.append(int(k) % self.shape[axis])
            axis += 1
        out = []
        for idx in indices(shape):
            it = iter(idx)
            at = [(next(it), None)[1] if a is None else a if isinstance(a, int) else a[next(it)] for a in axes]
            out.append(self.pos([a for a in at if a is not None]))
        return shape, out

    def __getitem__(self, key):
        shape, ps = self.picks(key)
        out = [self.data[p] for p in ps]
        return Arr(shape, out) if shape else out[0]

    def __setitem__(self, key, value):
        shape, ps = self.picks(key)
        for p, v in zip(ps, broadcast(value, shape).data, strict=True):
            self.data[p] = v

    @property
    def at(self):
        def setter(key):
            def do(value, mode=None):
                out = Arr(self.shape, self.data)
                out[key] = value
                return out
            return NS(set=do)
        return Getter(setter)

    def fold(self, f, axis=None, keepdims=False):
        if axis is None:
            return f(self.data)
        axes = {a % self.ndim for a in (axis if isinstance(axis, tuple) else (axis,))}
        kept = [1 if a in axes else d for a, d in enumerate(self.shape)]
        groups = {i: [] for i in indices(kept)}
        for idx, v in zip(indices(self.shape), self.data):
            groups[tuple(0 if a in axes else i for a, i in enumerate(idx))].append(v)
        shape = kept if keepdims else [d for a, d in enumerate(self.shape) if a not in axes]
        return Arr(shape, map(f, groups.values()))

    def sum(self, axis=None, keepdims=False, dtype=None):
        return self.fold(sum, axis, keepdims)

    def any(self, axis=None):
        return self.fold(any, axis)

    def all(self):
        return all(self.data)

    def max(self, axis=None):
        return self.fold(max, axis)

    def cumsum(self, axis=0):
        assert self.ndim == 1 and axis == 0
        out, t = [], 0
        for v in self.data:
            t += v
            out.append(type(v)(t))
        return Arr(self.shape, out)

    def copy(self):
        return Arr(self.shape, self.data)

    def __iter__(self):
        return (self[i] for i in range(self.shape[0]))

    def __len__(self):
        return self.shape[0]

    def __invert__(self):
        return Arr(self.shape, [not x for x in self.data])

    def __neg__(self):
        return Arr(self.shape, [-x for x in self.data])


class Getter:
    def __init__(self, f):
        self.f = f

    def __getitem__(self, key):
        return self.f(key)


def arr(x):
    if isinstance(x, Arr):
        return x
    if isinstance(x, (list, tuple)):
        parts = [arr(v) for v in x]
        return Arr((len(parts),) + (parts[0].shape if parts else ()), [v for p in parts for v in p.data])
    return Arr((), [x])


def broadcast(x, shape):
    x, shape = arr(x), tuple(shape)
    pad = (1,) * (len(shape) - x.ndim) + x.shape
    assert all(a in (1, b) for a, b in zip(pad, shape, strict=True)), (x.shape, shape)
    y = Arr(pad, x.data)
    return Arr(shape, [y.data[y.pos([0 if d == 1 else i for i, d in zip(idx, pad)])] for idx in indices(shape)])


def elementwise(f):
    def g(*xs, **_):
        xs = [arr(x) for x in xs]
        nd = max(x.ndim for x in xs)
        shape = [max(d) for d in zip(*[(1,) * (nd - x.ndim) + x.shape for x in xs])] if nd else []
        out = [f(*v) for v in zip(*[broadcast(x, shape).data for x in xs])]
        return Arr(shape, out) if nd else out[0]
    return g


for name, f in {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b,
                "truediv": lambda a, b: a / b if isinstance(a, float) or isinstance(b, float) else F(a) / b,
                "mod": lambda a, b: a % b, "and": lambda a, b: a & b, "or": lambda a, b: a | b,
                "rshift": lambda a, b: a >> b, "lshift": lambda a, b: a << b, "pow": lambda a, b: a ** b,
                "floordiv": lambda a, b: a // b}.items():
    setattr(Arr, f"__{name}__", lambda s, o, f=f: elementwise(f)(s, o))
    setattr(Arr, f"__r{name}__", lambda s, o, f=f: elementwise(f)(o, s))
for name, f in {"lt": lambda a, b: a < b, "le": lambda a, b: a <= b, "gt": lambda a, b: a > b,
                "ge": lambda a, b: a >= b, "eq": lambda a, b: a == b, "ne": lambda a, b: a != b}.items():
    setattr(Arr, f"__{name}__", lambda s, o, f=f: elementwise(f)(s, o))

SQRTS = []  # every root the source asked for, in order


def root(x):
    x = F(x)
    r = F(math.isqrt(int(x * 10 ** 40)), 10 ** 20)
    SQRTS.append(r)
    return r


def moveaxis(x, a, b):
    order = [i for i in range(x.ndim) if i != a % x.ndim]
    order.insert(b % x.ndim, a % x.ndim)
    shape = [x.shape[i] for i in order]
    return Arr(shape, [x.data[x.pos([idx[order.index(i)] for i in range(x.ndim)])] for idx in indices(shape)])


def reduce(f):
    return lambda x, axis=None, keepdims=False, dtype=None: arr(x).fold(f, axis, keepdims)


def argsort(x, axis=1, kind=None):
    n = x.shape[1]
    return Arr(x.shape, [j for r in range(x.shape[0]) for j in sorted(range(n), key=lambda j: x[r, j])])


def put_along(out, order, vals, axis):
    for r, j in indices(order.shape):
        out[r, order[r, j]] = vals[r, j]


J = NS(  # the parts of jax.numpy and numpy that the checked functions use
    float32="float32", int32="int", bool_="bool", uint32="int", uint64="int", bfloat16="bf16", ndarray=Arr,
    where=elementwise(lambda c, a, b: a if c else b), maximum=elementwise(max), minimum=elementwise(min),
    clip=elementwise(lambda x, lo, hi: min(max(x, lo), hi)), abs=elementwise(abs),
    square=elementwise(lambda x: x * x), sqrt=elementwise(root), isnan=elementwise(lambda x: x != x),
    log=elementwise(math.log), exp=elementwise(math.exp), sum=reduce(sum), any=reduce(any), all=reduce(all),
    mean=reduce(lambda v: F(sum(v)) / len(v)), asarray=lambda x, dtype=None: arr(x), array=lambda x, dtype=None: arr(x),
    expand_dims=lambda x, axis: x.reshape(x.shape + (1,)), moveaxis=moveaxis,
    zeros=lambda shape, dtype=None: Arr(shape, [0] * math.prod(shape)) if shape else 0,
    ones=lambda n, dtype=None: Arr((n,), [1] * n), broadcast_to=lambda x, shape: broadcast(x, shape),
    full_like=lambda x, v: Arr(x.shape, [v] * x.size), zeros_like=lambda x: Arr(x.shape, [0.0] * x.size),
    empty_like=lambda x: Arr(x.shape, [None] * x.size), ones_like=lambda x: Arr(x.shape, [1] * x.size),
    ascontiguousarray=lambda x: x.copy(), argsort=argsort, put_along_axis=put_along,
    take_along_axis=lambda x, o, axis: Arr(o.shape, [x[r, o[r, j]] for r, j in indices(o.shape)]),
    flatnonzero=lambda x: Arr((sum(map(bool, x.data)),), [i for i, v in enumerate(x.data) if v]),
    concatenate=lambda xs: Arr((sum(x.size for x in xs),), [v for x in xs for v in x.data]),
    roll=lambda x, k, axis=0: Arr(x.shape, x.data[-k:] + x.data[:-k]),
    isin=lambda a, b, assume_unique=False: Arr(a.shape, [v in set(b.data) for v in a.data]),
    int64=int, dtype=lambda x: x, prod=math.prod)


# --- Running the source --------------------------------------------------------

UP = None


class Exact(ast.NodeTransformer):
    """Read float literals as the decimal they spell, so exact inputs stay exact."""

    def visit_Constant(self, node):
        if type(node.value) is not float:
            return node
        call = ast.Call(ast.Name("Fraction", ast.Load()), [ast.Constant(repr(node.value))], [])
        return ast.fix_missing_locations(ast.copy_location(call, node))


def source(path, names=None, edit=None, **ns):
    """Execute a source file, or the named definitions in it, without its imports."""
    text = (UP / path).read_text()
    if edit:
        assert text.count(edit[0]) == 1, edit
        text = text.replace(*edit)
    body = []
    for node in Exact().visit(ast.parse(text)).body:
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            continue
        name = getattr(node, "name", None) or (
            node.targets[0].id if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name) else None)
        if names is None or name in names:
            body.append(node)
    ns = {"__name__": "x", "TYPE_CHECKING": False, "NamedTuple": typing.NamedTuple, "typing": typing, "Any": typing.Any, "Fraction": F,
          "Callable": typing.Callable, "math": math, "jnp": J, "np": J, "functools": functools, "replace": replace,
          "rank_logger": logging.getLogger("quiet"), "logger": logging.getLogger("quiet"), "Config": object,
          "configclass": lambda c: c, "BaseSchedule": type("BaseSchedule", (), {}), "re": re, "json": json, "os": os,
          **ns}
    code = compile(ast.Module(body, []), path, "exec", flags=__future__.annotations.compiler_flag, dont_inherit=True)
    exec(code, ns)
    assert not names or set(names) <= set(ns), set(names) - set(ns)
    return NS(**ns)


@dataclass
class Parameter:
    x: object
    pspec: object = None
    lr_multiplier: object = 1
    fields = property(lambda s: {"pspec": s.pspec, "lr_multiplier": s.lr_multiplier})


def lean_list(xs):
    return "[" + ", ".join(xs) + "]"


def q(x):
    x = F(x)
    return f"({x.numerator}/{x.denominator})"


QUERIES = []  # (label, Lean expression, expected text or a function of the printed text)


def expect(label, expr, want):
    QUERIES.append((label, expr, want))


def show(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def frac(n=9, d=6):
    return F(rng.randint(-n, n), rng.randint(1, d))


# --- Checkpoints ---------------------------------------------------------------

@dataclass(frozen=True)
class DictKey:
    key: str


def check_names():
    keystr = source(CK + "tree_util.py", ["keystr"], dataclasses=__import__("dataclasses")).keystr
    for _ in range(40):
        path = ["".join(rng.choices("ab./_", k=rng.randint(1, 3))) for _ in range(rng.randint(1, 4))]
        expect("names", f"String.ofList (keystr ({lean_list(json.dumps(p) + '.toList' for p in path)}))",
               keystr([DictKey(p) for p in path]))


FORMATS = {"f32": (8, 23), "bf16": (8, 7), "f16": (5, 10)}


def to_float(fmt, bits):
    if fmt == "f16":
        return struct.unpack("<e", struct.pack("<H", bits))[0]
    return struct.unpack("<f", struct.pack("<I", bits << (16 if fmt == "bf16" else 0)))[0]


def to_bits(fmt, x):
    if fmt == "f16":
        return struct.unpack("<H", struct.pack("<e", x))[0]
    b = struct.unpack("<I", struct.pack("<f", x))[0]
    assert fmt == "f32" or b & 0xFFFF == 0
    return b >> (16 if fmt == "bf16" else 0)


def random_tree(leaves):
    if len(leaves) == 1:
        return leaves[0]
    k = rng.randint(1, len(leaves) - 1)
    return (random_tree(leaves[:k]), random_tree(leaves[k:]))


def tree_sum(t, f):
    return f(t) if isinstance(t, int) else tree_sum(t[0], f) + tree_sum(t[1], f)


def tree_lean(t):
    return f"(.leaf {t})" if isinstance(t, int) else f"(.node {tree_lean(t[0])} {tree_lean(t[1])})"


class Broadcast:
    """X's pbroadcast on every replica, then IEEE addition along a given tree."""

    def __init__(self, edit=None):
        self.here = None
        lax = NS(axis_index=lambda a: self.here, psum=lambda x, a: x)
        jnp = NS(where=lambda c, a, b: a if c else b, zeros_like=lambda x: 0.0)
        self.f = source(CK + "common.py", ["pbroadcast"], edit, jax=NS(lax=lax), jnp=jnp).pbroadcast

    def __call__(self, tree, src, value):
        def one(r):
            self.here = r
            return self.f(value(r), ("replica",), src)
        return tree_sum(tree, one)


def check_broadcast():
    run, seen = Broadcast(), 0
    for fmt, (e, m) in FORMATS.items():
        special = [0, 1 << (e + m), 1, (1 << (e + m)) | 1, ((1 << e) - 1) << m, ((1 << (e + 1)) - 1) << m]
        for bits in special + [rng.getrandbits(1 + e + m) for _ in range(40)]:
            x = to_float(fmt, bits)
            if x != x:  # NaN payloads depend on the hardware
                continue
            n = rng.randint(2, 6)
            src = rng.randrange(n)
            tree = random_tree(rng.sample(range(n), n))
            got = run(tree, src, lambda r: x if r == src else 7.0)
            seen += 1
            expect("broadcast", f"bitsOf ((Mode.finish (fltAdd (e:={e}) (m:={m}) (1 <<< {m - 1}) fun x _ => x) "
                   f"(.replica {src} {tree_lean(tree)}) (⟨fun _ _ => true, fun (r, _) _ => if r = {src} then "
                   f"ofBits {bits} else ofBits 1⟩ : Leaf (Nat × Unit) Unit (Flt {e} {m}))).loc (0, ()) ())",
                   to_bits(fmt, got))
    return seen


def check_split_leaf():
    """The two-tower post table is split over replicas, and the default restore ignores that."""
    table = " ".join((UP / X / "models/recsys_two_tower_model.py").read_text().split())
    pspec = ast.literal_eval(re.search(r"post_embeddings = Parameter\( x=emb_init, pspec=P(\(.*?\)\)), \)", table)[1])
    fields = {n.name: {f.target.id: ast.unparse(f.value) if f.value else None for f in n.body if isinstance(f, ast.AnnAssign)}
              for n in ast.parse((UP / X / "train/misc.py").read_text()).body if isinstance(n, ast.ClassDef)}
    assert "post_embeddings" in fields["RecsysTrainingState"]
    mode, axis = (ast.literal_eval(fields["CheckpointConfig"][k]) for k in ("replication_mode", "replica_axis"))
    names = ("stage", "expert", "replica", "data", "seq", "model")
    jax = NS(sharding=NS(SingleDeviceSharding=type("Single", (), {}), PartitionSpec=lambda *a: a),
             tree=NS(map=lambda f, t: [f(x) for x in t], flatten=lambda t: ([x for part in t for x in part], None)))
    common = source(CK + "common.py", ["get_replicated_axes"], jax=jax)
    common.get_sources, common.get_load_mask = lambda *_: None, lambda *_: None
    (infos,) = [n for n in ast.walk(ast.parse((UP / X / "train/trainer.py").read_text()))
                if isinstance(n, ast.FunctionDef) and n.name == "_get_checkpoint_infos"]
    ns = {"jax": jax, "checkpointing_common": common, "P": lambda *a: a}
    exec(compile(ast.Module([infos], []), "trainer.py", "exec"), ns)

    def axes(mode):
        leaf = NS(spec=pspec, mesh=NS(axis_names=names))
        return ns["_get_checkpoint_infos"](NS(checkpoint_config=NS(replication_mode=mode, replica_axis=axis),
                                              state_sharding=[leaf], mesh=None))[0]
    assert "replica" in pspec[0] and mode == "dp_only" and axes(mode) == [("replica",)] and axes("full") == [()]
    run = Broadcast()
    for _ in range(20):
        n, rows = rng.randint(2, 4), rng.randint(1, 3)
        src, tree = rng.randrange(n), random_tree(rng.sample(range(n), n))
        shards = [[rng.randint(1, 1 << 30) for _ in range(rows)] for _ in range(n)]
        got = [to_bits("f32", run(tree, src, lambda r: to_float("f32", shards[r][j]))) for j in range(rows)]
        expect("split leaf", f"(List.range {n * rows}).map fun i => bitsOf (splitRestore (fltAdd (e:=8) (m:=23) (1 <<< 22) "
               f"fun x _ => x) {src} {tree_lean(tree)} (fun r j => ofBits ((({show(map(show, shards))} : List (List Nat)).getD r []).getD j 0)) "
               f"(i / {rows}) (i % {rows}))", show(got * n))


class Dom:
    def __init__(self, ranges):
        self.ranges = ranges

    origin = property(lambda s: [r.start for r in s.ranges])


class Buf:
    """One device's shard: a flat list that the source writes through a pointer."""

    def __init__(self, shape, fill):
        self.shape, self.values = shape, [fill] * math.prod(shape)
        self.nbytes = 4 * len(self.values)

    def addressable_data(self, _):
        return NS(unsafe_buffer_pointer=lambda: id(self.values))

    __array_interface__ = property(lambda s: {"data": (id(s.values), False)})


class Dest:
    def __init__(self, buf, origin=None, dom=None):
        self.buf, self.origin, self.dom = buf, origin, dom

    def __getitem__(self, k):
        return Dest(self.buf, k, None) if self.origin is None else Dest(self.buf, self.origin, k)

    def write(self, src):
        for idx, v in src:
            n = 0
            for i, o, d in zip(idx, self.origin, self.buf.shape, strict=True):
                assert 0 <= i - o < d
                n = n * d + i - o
            self.buf.values[n] = v
        return NS(commit=None)


class Store:
    def __init__(self, shape, values):
        self.shape, self.values = shape, values

    def __getitem__(self, dom):
        rows, cols = dom.ranges
        return [((r, c), self.values[r * self.shape[1] + c]) for r in rows for c in cols]


TS = NS(
    IndexTransform=lambda input_shape: Getter(lambda ix: NS(domain=Dom(
        [range(*s.indices(n)) for s, n in zip(ix, input_shape, strict=True)]))),
    d=Getter(lambda _: NS(translate_to=Getter(lambda o: o))), array=Dest)


def fake_array(shape, mesh, split, fill):
    """A leaf on a (replica, expert) mesh, rows split over `expert` if `split`."""
    reps, ep = mesh
    k = shape[0] // ep if split else shape[0]
    index = {(r, e): (slice(e * k, (e + 1) * k) if split else slice(0, shape[0]), slice(0, shape[1]))
             for r in range(reps) for e in range(ep)}
    sharding = NS(memory_kind="pinned_host", addressable_devices=[NS(platform="cpu")], shard_shape=lambda s: (k, s[1]),
                  addressable_devices_indices_map=lambda s: index)
    shards = [NS(device=d, data=Buf((k, shape[1]), fill)) for d in index]
    return NS(shape=shape, sharding=sharding, addressable_shards=shards, dtype=NS(itemsize=4), k=k)


def checkpoint_case(load, bcast, sources):
    """Restore random leaves into another mesh with X's plan, batches, reads and broadcast."""
    reps, ep = rng.choice([1, 2, 3]), rng.choice([1, 2, 4])
    names = rng.sample(["params.w", "params.b", "opt_state.0.mu.w", "opt_state.0.nu.w", "opt_state.count",
                        "emb_table", "emb_table_state.last_step", "step", "rng"], 4)
    missing = set(rng.sample(names, rng.choice([0, 0, 1])))
    leaves = {n: (4 * rng.randint(1, 2), rng.randint(1, 2)) for n in names}
    saved = {n: [rng.choice([1 << 31, 0, rng.getrandbits(30), rng.getrandbits(30) | 1 << 31]) for _ in range(r * c)]
             for n, (r, c) in leaves.items()}
    init = {n: rng.getrandbits(30) for n in names}
    split = {n: rng.random() < .6 for n in names}
    host = {n: fake_array(leaves[n], (reps, ep), split[n], init[n]) for n in names}
    srcs = [int(s) for s in sources([reps] * len(names))]
    srcs = dict(zip(names, srcs))
    mask = {} if reps == 1 else {n: NS(addressable_shards=[
        NS(data=NS(item=lambda v=d.device[0] == srcs[n]: v)) for d in host[n].addressable_shards]) for n in names}
    disk = [n for n in names if n not in missing] + ["not.in.state"]
    rng.shuffle(disk)
    plan = load._build_read_plan(disk, host, mask, None)
    batches = load._pack_read_batches(plan, rng.choice([None, 16, 40]))
    for batch in batches:
        for file_name, name, m, _ in batch:
            store = Store(leaves[name], saved[file_name])
            for _ in load._read_into_shards(store, host[name], m):
                pass
    trees = {n: random_tree(rng.sample(range(reps), reps)) for n in names}
    order = [n for b in batches for _, n, _, _ in b]
    for n in names:
        rows, cols = leaves[n]
        k = host[n].k
        shard = {s.device: s.data.values for s in host[n].addressable_shards}
        out = []
        for r, e in shard:
            for i in range(len(shard[r, e])):
                if reps == 1:
                    out.append(shard[r, e][i])
                else:
                    out.append(to_bits("f32", bcast(trees[n], srcs[n], lambda r: to_float("f32", shard[r, e][i]))))
        mode = ".none" if reps == 1 else f"(.replica {srcs[n]} {tree_lean(trees[n])})"
        want_ops = lean_list(f'("{o}".toList, {saved[o]}, {2}, {leaves[o][0] * leaves[o][1] // 2})' for o in order)
        expect("restore", f'caseOf {mode} {want_ops} "{n}" {reps} {ep} {k * cols} '
               f'{"true" if split[n] else "false"} {init[n]}', show(out))


def check_restore():
    fakes = NS(_unsafe_jax2np=lambda b: b)
    load = source(CK + "load.py", ["_build_read_plan", "_pack_read_batches", "_read_into_shards"],
                  ts=TS, common=fakes, has_subtree=lambda *_: False)
    single = type("Single", (), {})

    def tree_map(f, a, b):
        return [f(x, y) for x, y in zip(a, b)]
    jax = NS(tree=NS(map=tree_map), sharding=NS(SingleDeviceSharding=single))
    get = source(CK + "common.py", ["get_sources"], jax=jax, jnp=NS(int32=int, array=lambda x, dtype: x),
                 np=NS(prod=math.prod)).get_sources
    for _ in range(40):
        checkpoint_case(load, Broadcast(), lambda sizes: get([NS(mesh=NS(shape={"replica": s})) for s in sizes],
                                                             [("replica",)] * len(sizes)))


def batches_match(edit=None, label="batches"):
    pack = source(CK + "load.py", ["_pack_read_batches"], edit)._pack_read_batches
    seen = []

    class Base:
        def __init__(self, **_):
            self._replica_id = 0

        async def serialize(self, values, infos, args=None):
            seen.append([v.i for v in values])
            return []
    handler = source(X + "utils/checkpointing.py", ["ThrottledD2HArrayHandler"],
                     ocp=NS(type_handlers=NS(ArrayHandler=Base), SaveArgs=lambda: None), contextlib=NS(nullcontext=nullcontext),
                     _save_node_serialize_enabled=lambda: False).ThrottledD2HArrayHandler
    for _ in range(40):
        cap, sizes = rng.randint(1, 12), [rng.randint(0, 9) for _ in range(rng.randint(0, 9))]
        plan = [(i, i, [], n) for i, n in enumerate(sizes)]
        got = [[x[0] for x in b] for b in pack(plan, cap)]
        seen.clear()
        values = [NS(i=i, addressable_shards=[NS(replica_id=0, data=NS(nbytes=n)), NS(replica_id=1, data=NS(nbytes=99))])
                  for i, n in enumerate(sizes)]
        asyncio.run(handler(cap).serialize(values, sizes, sizes))
        if not edit:
            assert seen == got, "save and restore batch differently"
        expect(label, f"(pack {cap} ({lean_list(f'({i}, {n})' for i, n in enumerate(sizes))} : List (Nat × Nat)) [] 0).map "
               "(·.map (·.1))", show(show(b) for b in got))


def check_verify(tmp):
    run = source(CK + "checksum.py", ["compare_checksum_dicts", "format_slices"],
                 _slices2devices=lambda *_: {((0, 4, 1),): [0]}, check_consistent=lambda *_: None,
                 _get_slices=lambda **_: [(0, (slice(0, 4),))], check_internal_consistency=lambda *a, **k: None,
                 ChecksumInconsistencyError=ValueError).compare_checksum_dicts

    def record(sums):
        meta = {k: {"spec": [], "mesh": {"replica": 1}} for k in sums}
        return {"version": 3, "shapes": {k: [4] for k in sums}, "dtypes": {k: "<f4" for k in sums}, "shardings": meta,
                "shard_checksums": {k: [v] for k, v in sums.items()}, "global_checksums": dict(sums)}
    outcomes = set()
    for i in range(40):
        names = list("abcd")
        file = {n: rng.randint(1, 3) for n in names if rng.random() < .8}
        state = {n: file.get(n, 9) if rng.random() < .9 else 4 for n in names}
        path = tmp / f"sums{i}.json"
        path.write_text(json.dumps(record(file)))
        try:
            got = f"ok: {str(run(str(path), record(state))).lower()}"
        except RuntimeError:
            got = "error"
        outcomes.add(got)
        table = lean_list(f"(['{k}'], {v})" for k, v in file.items())
        expect("verify", f"verdict (verify (lookup {table}) {lean_list(f'''(['{k}'], {v})''' for k, v in state.items())})", got)
    assert outcomes == {"ok: true", "ok: false", "error"}, outcomes


def check_second_save(tmp):
    """Saving a new state to an existing path writes nothing and still reports success."""
    calls, saves = [], []
    fake = NS(wait_until_finished=lambda: None, save=lambda *a, **k: saves.append(a), _post_finalization_callback=None)
    handlers = NS(get_type_handler=lambda t: None, register_type_handler=lambda *a, **k: None)
    span = NS(start_as_current_span=lambda name: nullcontext())
    ocp = NS(type_handlers=handlers, SaveArgs=lambda **k: None, args=NS(PyTreeSave=lambda s, **k: s))
    jax = NS(process_index=lambda: 0, devices=lambda: [NS(platform="gpu")], Array=object, tree=NS(map=lambda f, s: s))
    save = source(X + "utils/checkpointing.py", ["save_checkpoint"], MockTracer=lambda: span, jax=jax, ocp=ocp,
                  get_checkpointer=lambda *a, **k: fake).save_checkpoint
    save("first", str(tmp / "ck"), callback=lambda: calls.append(1))
    assert len(saves) == 1 and not calls
    (tmp / "ck" / "orbax-ckpt").mkdir()
    save("second", str(tmp / "ck"), callback=lambda: calls.append(2))
    assert len(saves) == 1 and calls == [2]


def check_hyperparams():
    """The trainer rewrites three restored hyperparameters. The constant rate stays."""
    tree = ast.parse((UP / X / "train/trainer.py").read_text())
    written = {n.slice.value for f in ast.walk(tree) if isinstance(f, ast.FunctionDef) and f.name == "create_state"
               for a in ast.walk(f) if isinstance(a, ast.Assign) for n in a.targets
               if isinstance(n, ast.Subscript) and ast.unparse(n.value).endswith(".hyperparams")}
    assert written == {"weight_decay", "b1", "b2"}, written
    Transform = namedtuple("Transform", "init update")
    optax = NS(safe_int32_increment=lambda n: n + 1, with_extra_args_support=lambda t: t,
               GradientTransformationExtraArgs=Transform)
    jax = NS(tree=NS(leaves=lambda t: [t]), dtypes=NS(scalar_type_of=type))
    jnp = NS(zeros=lambda *a: 0, asarray=lambda x, dtype=None: x, int32=int, ndarray=object)
    mod = source(X + "optimizers/optim.py", ["_convert_floats", "InjectHyperparamsState", "inject_hyperparams"],
                 optax=optax, jax=jax, jnp=jnp, inspect=inspect, chex=NS(Array=Arr, Numeric=object))

    @mod.inject_hyperparams
    def inner(learning_rate, b1, b2, weight_decay):
        used = [learning_rate, b1, b2, weight_decay]
        return Transform(lambda p: None, lambda g, s, p=None: (used, None))
    for _ in range(20):
        old, new = ([rng.randint(1, 99) / 100 for _ in range(4)] for _ in range(2))
        _, state = inner(*old).update(1.0, inner(*old).init(1.0))
        state.hyperparams.update(b1=new[1], b2=new[2], weight_decay=new[3])  # create_state
        used, _ = inner(*new).update(1.0, state)
        h = ["⟨" + ", ".join(q(F(str(v))) for v in c) + "⟩" for c in (new, old)]
        expect("hyperparameters", f"(fun h => [h.lr, h.b1, h.b2, h.wd]) (resumeHyper {h[0]} {h[1]})",
               show(F(str(v)) for v in used))


# --- Checksums and row tables --------------------------------------------------

class U32(int):
    """uint32 arithmetic: every result wraps."""


for op in ("add", "radd", "sub", "mul", "rmul", "mod", "and", "rand", "or", "ror", "rshift", "lshift"):
    setattr(U32, f"__{op}__", lambda a, b, f=getattr(int, f"__{op}__"): U32(f(a, int(b)) & 0xFFFFFFFF))


def pack_pair(expr):
    return f"(fun s => s.2 * 65536 + s.1) ({expr})"


def check_adler(edit=None, label="checksum"):
    row = source(X + "train/row_embedding_restore.py", ["_contribution", "_resize_adler", "_BASE"], edit, zlib=zlib,
                 np=NS(uint8=0))
    combine = source(CK + "checksum.py", ["adler32_combine", "ADLER_BASE"]).adler32_combine
    ok = True
    for i in range(60):
        parts = [bytes(rng.choices(range(256), k=rng.randint(1, 5) if i else 70000)) for _ in range(rng.randint(1, 5))]
        whole = b"".join(parts)
        total, off, shares = len(whole), 0, []
        for p in parts:
            shares.append(row._contribution(NS(view=lambda _: bytearray(p)), off, total))
            off += len(p)
        rng.shuffle(shares)
        # `finish` in restore_one
        a, b = (sum(s[k] for s in shares) for k in (0, 1))
        full = ((total + b) % 65521) << 16 | (1 + a) % 65521
        sums = Arr((len(parts),), [U32(zlib.adler32(p)) for p in parts])
        lens = Arr((len(parts),), [U32(len(p) % 65521) for p in parts])
        pad = rng.randint(0, 9)
        resized = row._resize_adler(zlib.adler32(whole), pad), row._resize_adler(zlib.adler32(whole + bytes(pad)), -pad)
        good = (full == zlib.adler32(whole) == combine(sums, lens)
                and resized == (zlib.adler32(whole + bytes(pad)), zlib.adler32(whole)))
        if edit:
            ok = ok and good
            continue
        assert good
        if i:
            cs = lean_list(show(p) for p in parts)
            expect(label, pack_pair(f"finish {total} (contributions {total} 0 {cs}).reverse"), full)
            expect(label, pack_pair(f"adlerCombine ({cs}.map fun c => (adler c, (c.length : Int) % M))"), full)
            expect(label, pack_pair(f"resize (adler {show(whole + bytes(pad))}) (-{pad})"), full)
    return ok


def check_window(edit=None, label="row tables"):
    def frombuffer(data, dtype):
        return Arr((len(data),), data)
    pool = NS(map=lambda f, xs: [f(x) for x in xs])
    byte = NS(itemsize=1)
    mod = source(X + "train/row_embedding_restore.py", ["_window", "_read"], edit,
                 np=NS(dtype=lambda d: byte, zeros=J.zeros, frombuffer=frombuffer), ts=NS(dtype=lambda d: NS(numpy_dtype=byte)))
    init = (UP / X / "train/trainer_recsys.py").read_text()
    assert "math.ceil(emb_table.x.shape[0] / self.parallel_config.ep) * self.parallel_config.ep" in init
    for _ in range(40):
        logical, ep, width = rng.randint(1, 9), rng.randint(1, 4), rng.randint(1, 5)
        rows = math.ceil(logical / ep) * ep
        cr, cc = rng.randint(1, rows), rng.randint(1, width)
        table = [[rng.choice([0, rng.randint(1, 255)]) if r < logical else 0 for _ in range(width)] for r in range(rows)]
        chunks = {}
        for i, j in product(range(math.ceil(rows / cr)), range(math.ceil(width / cc))):
            block = [table[i * cr + a][j * cc + b] if i * cr + a < rows and j * cc + b < width else 0
                     for a in range(cr) for b in range(cc)]
            if any(block):
                chunks[i, j] = ("c", bytes(block))
        start = rng.randint(0, rows - 1)
        stop = rng.randint(start + 1, rows + 3)
        meta = {"shape": [rows, width], "chunk_grid": {"configuration": {"chunk_shape": [cr, cc]}}, "data_type": "uint8"}
        got = mod._window(None, meta, chunks, start, stop, pool)
        table_expr = lean_list(f"(({i}, {j}), {show(c[1])})" for (i, j), c in chunks.items())
        expect(label, f"windowOf ⟨{rows}, {width}, {cr}, {cc}⟩ {table_expr} {start} {stop}", show(got.data))
        if not edit:
            expect(label, f"padRows {logical} {ep}", rows)


# --- Optimizers ----------------------------------------------------------------

def check_adagrad(edit=None, label="row Adagrad"):
    d, v = F(1, 2), F(1, 4)  # one-step factors for rates 1 and 2 when exp(x) = 2^x
    jnp = NS(**{**vars(J), "exp": elementwise(lambda x: F(2) ** int(x))})
    mod = source(X + "optimizers/recsys/rowwise_adagrad.py", None, edit, jnp=jnp, P=lambda *a: None,
                 AsyncEmbOptimizer=type("A", (), {}), RecsysEmbeddingOptimizer=type("R", (), {}),
                 _lookup=lambda p, ids: replace(p, x=p.x[ids]))
    for _ in range(40):
        window, lr, eps = rng.choice([0, 0, 2]), frac() or F(1), F(1, 10)
        opt = mod.RecsysRowwiseAdagradOptimizer(lr, eps, 0, 1, True, 1, window)
        opt._decay_rate, opt._weight_decay = 1, 2
        n, width, now = 5, 2, rng.randint(0, 6)
        acc, last = [F(rng.randint(0, 9), 4) for _ in range(n)], [rng.randint(0, now) for _ in range(n)]
        table = Arr((n, width), [frac() for _ in range(n * width)])
        ids = sorted(rng.sample(range(n), 3))
        grads = Arr((3, width), [0 if i == 0 else frac() for i in range(3) for _ in range(width)])
        state = mod.RecsysRowwiseAdagradState({"table": Arr((n,), acc)}, now, {"table": Arr((n,), last)})
        valid = rng.random() < .85
        SQRTS.clear()
        new, st, _ = opt.sparse_update(Parameter(grads), state, Parameter(table), arr(ids), 3, 1.0, valid)
        assert st.step == now + valid
        roots = SQRTS[:]
        for i in range(n):
            got = [st.row_sum_sq["table"][i], st.last_step["table"][i], *new.x[i].data]
            if i not in ids or not valid:
                assert got == [acc[i], last[i], *table[i].data], "untouched row or rejected step changed"
                continue
            k = ids.index(i)
            g = grads[k].data
            ms = sum(x * x for x in g) / F(width)
            for c in range(width):
                expect(label, f"(fun s => [s.acc, s.last, s.w]) (lazyTouch {q(d)} {q(v)} {q(lr)} {q(eps)} {q(roots[k])} "
                       f"{window} {now} {q(ms)} {q(g[c])} ⟨{q(acc[i])}, {last[i]}, {q(table[i, c])}⟩)",
                       f"[{F(got[0])}, {got[1]}, {F(got[2 + c])}]")


def check_muon_h(edit=None, label="Muon-H"):
    chosen = {}
    util = NS(tree_flatten_with_path=lambda t, is_leaf=None: ([("path", t)], NS(unflatten=lambda xs: xs[0])),
              tree_leaves=lambda t, is_leaf=None: [t], keystr=lambda p, **_: "decoder_layer/qkv/w")
    mod = source(X + "optimizers/recsys/muon_h.py", None, edit, jax=NS(tree_util=util, Array=Arr), P=lambda *a: None,
                 optax=NS(safe_int32_increment=lambda n: arr(n + 1)), chex=NS(Array=Arr), Parameter=Parameter)

    def fake_newton_schulz(blocks, steps, dtype):
        chosen["o"] = Arr(blocks.shape, [frac() for _ in blocks.data])
        return chosen["o"]
    # The method reads the name from the module globals that `source` executed in.
    mod.MuonHOptimizer.update.__globals__["newton_schulz"] = fake_newton_schulz
    for trial in range(24):
        rows, block, blocks = rng.randint(1, 3), 2, rng.choice([1, 2])
        opt = mod.MuonHOptimizer(NS(fused_projection_splits=f"qkv:{block}", beta=F(1, 2), newton_schulz_steps=5,
                                    newton_schulz_dtype="bfloat16", lr_scale=F(3, 25), radius_scale=F(rng.randint(1, 3))))
        shape = (rows, block * blocks)
        w = Arr(shape, [F(0) if trial % 6 == 0 else frac() for _ in range(math.prod(shape))])
        g, mu = (Arr(shape, [frac() for _ in w.data]) for _ in range(2))
        stored = F(0) if trial % 2 == 0 else F(rng.randint(1, 5))
        radius = Arr((blocks, 1, 1) if blocks > 1 else (1, 1), [stored] * blocks)
        radius.dtype = "float32"
        lr, base, mult = F(1, rng.randint(1, 9)), F(1, 2), F(rng.randint(1, 3), 2)
        SQRTS.clear()
        update, st = opt.update(Parameter(g, None, mult), mod.MuonHState(1, Parameter(mu), Parameter(radius)),
                                Parameter(w, None, mult), base_lr=base, lr=lr)
        after = w + lr * (mult * update.x)  # apply_updates after scale_by_lr_multiplier
        for a, m, x in zip(st.mu.x.data, mu.data, g.data):
            assert a == F(1, 2) * m + F(1, 2) * x
        wn, tn, un = (SQRTS[k * blocks:(k + 1) * blocks] for k in range(3))
        for b in range(blocks):
            cells = [(r, b * block + c) for r in range(rows) for c in range(block)]
            o = [chosen["o"].data[b * rows * block + k] for k in range(rows * block)]
            fields = (f"⟨{rows * block}, vec {lean_list(q(w[c]) for c in cells)}, vec {lean_list(map(q, o))}, {q(stored)}, "
                      f"{q(opt._radius_scale)}, {q(lr * base * opt._lr_scale)}, {q(wn[b])}, {q(tn[b])}, {q(un[b])}⟩")
            expect(label, f"(fun p : MuonStep => ((List.range p.n).map p.next, p.radius)) {fields}",
                   f"({show(after[c] for c in cells)}, {st.sphere_radii.x.data[b]})")


def check_clipping():
    util = NS(keystr=lambda p: p, tree_leaves_with_path=lambda t, is_leaf=None: list(t.items()),
              tree_map_with_path=lambda f, t, is_leaf=None: {k: f(k, v) for k, v in t.items()})
    tree = NS(leaves=lambda x: [x], map=lambda f, x: f(x))
    mod = source(X + "optimizers/optim.py", ["_clip_group", "_clip_group_norms", "clip_by_global_norm_partitioned",
                                             "init_empty_state", "_is_parameter"], Parameter=Parameter,
                 jax=NS(tree_util=util, tree=tree), optax=NS(GradientTransformation=lambda i, u: u))
    for _ in range(30):
        cap = F(rng.randint(1, 8), 2)
        grads = {n: Arr((2,), [frac(3), frac(3)]) for n in ("page.a", "page.b", "head.w", "body.w")}
        SQRTS.clear()
        out, _ = mod.clip_by_global_norm_partitioned(cap, ["page", "head"])(grads, None)
        roots = SQRTS[:]
        group = {"page.a": 1, "page.b": 1, "head.w": 2, "body.w": 0}
        ls = lean_list(f"({group[n]}, {q(sum(x * x for x in g.data))})" for n, g in grads.items())
        norm = f"(fun k => {lean_list(map(q, roots))}.getD k 0)"
        want = show(F(sum(x * x for x in out[n].data)) for n in grads)
        expect("clipping", f"(clipGroups {q(cap)} {norm} {ls}).map (·.2)", want)
    key = type("DictKey", (), {"__init__": lambda s, k: setattr(s, "key", k)})
    path = [key("decoder/norm"), key("scale")]
    util = NS(DictKey=key, tree_map_with_path=lambda f, x: f(path, x))
    cap_rms = source(X + "optimizers/optim.py", ["cap_norm_gain_rms"], jax=NS(tree_util=util),
                     jnp=NS(**{**vars(J), "int32": int})).cap_norm_gain_rms
    for _ in range(30):
        cap, x = F(rng.randint(1, 6), 2), Arr((4,), [frac() for _ in range(4)])
        SQRTS.clear()
        out, _ = cap_rms(x, {"norm": (cap,)})
        scale = f"capScale {q(cap)} {q(SQRTS[0])}"
        expect("RMS cap", f"{lean_list(map(q, x.data))}.map (· * {scale})", show(F(v) for v in out.data))


# --- Losses and data -----------------------------------------------------------

def near(want):
    def ok(text):
        got = [float(F(t)) for t in text.strip("[]").split(", ")]
        return len(got) == len(want) and all(abs(a - b) <= 1e-9 * max(1, abs(b)) for a, b in zip(got, want))
    return ok


def bce(z, y):
    return y * math.log1p(math.exp(-z)) + (1 - y) * math.log1p(math.exp(z))


def check_losses(edit=None, label="losses"):
    optax = NS(sigmoid_binary_cross_entropy=elementwise(bce))
    mod = source(X + "models/loss_recsys.py", ["continuous_loss_weights", "continuous_loss_compute", "tweedie_loss_compute",
                                               "weighted_ce_loss_compute", "multihot_loss_weights"], edit, optax=optax)
    for _ in range(40):
        n, scale = rng.randint(1, 5), F(rng.randint(1, 4))
        gt = Arr((n,), [abs(frac()) for _ in range(n)])
        pred = Arr((n,), [frac(4) for _ in range(n)])
        valid, neg = (Arr((n,), [rng.random() < .6 for _ in range(n)]) for _ in range(2))
        raw = Arr((n,), [F(rng.randint(0, 4), 2) for _ in range(n)])
        mask_neg = rng.random() < .5
        for kind in ("mse", "huber"):
            loss, clamped, *_ = mod.continuous_loss_compute(gt, pred, valid, neg, scale, kind, mask_neg, raw)
            rows = lean_list(f"⟨{str(v).lower()}, {str(g).lower()}, {q(w)}, {q(p)}, {q(y / scale)}⟩" for v, g, w, p, y in
                             zip(valid.data, neg.data, raw.data, pred.data, clamped.data))
            expect(label, f"valueLoss {kind} {str(mask_neg).lower()} {rows}", F(loss))
        if edit:
            continue
        s, y = F(rng.randint(1, 9), 3), F(rng.randint(0, 9), 2)
        dev = mod.tweedie_loss_compute(arr([float(y)]), arr([float(s * s)]), arr([True]), arr([False]))[4].data[0]
        expect("Tweedie", f"tweedie {q(y)} {q(s)}", near([dev]))
        z, t, h = rng.uniform(-2, 2), float(rng.randint(0, 6)), 1e-4
        up, down = (mod.weighted_ce_loss_compute(arr([t]), arr([z + e]), arr([True]), arr([False]), 10)[0] for e in (h, -h))
        sig = 1 / (1 + math.exp(-z))
        slope = sig - t * (1 - sig)
        assert abs((up - down) / (2 * h) - slope) < 1e-6
        expect("weighted CE", f"wceSlope {q(F(sig))} {q(F(t))}", near([slope]))
    distill = source(X + "models/recsys_distillation_loss.py", ["distillation_loss_compute", "DISTILL_LOSS_TYPES"],
                     optax=NS(sigmoid_binary_cross_entropy=elementwise(lambda z, y: z + 3 * y)),
                     multihot_loss_weights=mod.multihot_loss_weights).distillation_loss_compute
    for _ in range(30):
        teacher = [float("nan") if rng.random() < .4 else rng.randint(-1, 5) / 4 for _ in range(4)]
        real, heads = [rng.random() < .7 for _ in range(2)], [rng.random() < .7 for _ in range(2)]
        logits = [rng.randint(0, 8) / 4 for _ in range(4)]
        loss, _ = distill(Arr((2, 2), logits), Arr((2, 2), teacher), arr(real).astype("bool"),
                          Arr((1, 2), heads), normalizer=1)
        assert loss == loss, "a missing teacher made the loss NaN"
        terms = lean_list(f"distillTerm (fun t => {q(F(z))} + 3 * t) {str(real[i // 2]).lower()} {str(heads[i % 2]).lower()} "
                          f"{'none' if t != t else f'(some {q(F(t))})'}"
                          for i, (z, t) in enumerate(zip(logits, teacher)))
        expect("distillation", f"[(({terms}).map (·.getD 1000000)).sum]", near([float(loss)]))


def check_data(edit=None):
    label = source(X + "data/conversion_labels.py", ["delays_to_labels"]).delays_to_labels
    for _ in range(30):
        window, delays = rng.randint(0, 5), [rng.randint(-2, 7) for _ in range(5)]
        expect("delay labels", f"{show(delays)}.map (delayLabel {window})",
               show(str(v).lower() for v in label(arr(delays), window).data))
    cold = source(X + "data/cold_pool_filter.py", ["fresh_post_mask", "cold_pool_mask", "TWITTER_EPOCH_MS"],
                  time=NS(time=lambda: 0.0), pq=NS(read_table=lambda path, columns: tables[0]))
    epoch = 1288834974657
    for _ in range(40):
        now, age = epoch + rng.randint(-5000, 90000), rng.choice([1, 7, 30])
        cut = now - age * 1000 - epoch
        ids = [max(0, (cut << 22) + d) for d in (-1, 0, 1)] + [rng.randint(0, 90000) << 22]
        got = cold.fresh_post_mask(arr(ids), age, now_s=F(now, 1000))
        expect("fresh posts", f"{show(ids)}.map (freshKeep {now} {age * 1000} {epoch})",
               show(str(bool(v)).lower() for v in got.data))
    tables = [None]
    os_stub = NS(path=NS(exists=lambda p: True))
    cold.cold_pool_mask.__globals__["os"] = os_stub
    for _ in range(30):
        known = {i: (rng.randint(5, 11), rng.choice([499, 500, 3])) for i in rng.sample(range(8), 5)}
        cols = {"post_id": list(known), "fav_count": [v[0] for v in known.values()], "view_count": [v[1] for v in known.values()]}
        tables[0] = NS(column=lambda c: NS(to_numpy=lambda zero_copy_only: arr(cols[c])))
        got = cold.cold_pool_mask(arr(list(range(8))), "x")
        info = lean_list(f"some ({known[i][0]}, {known[i][1]})" if i in known else "none" for i in range(8))
        expect("cold posts", f"{info}.map (coldKeep (some 8) 500)", show(str(bool(v)).lower() for v in got.data))


class Column:
    """A nested fixed-size list column, flat underneath."""

    def __init__(self, sizes, data):
        self.data = data
        kind = NS(list_size=None)
        for n in reversed(sizes):
            kind = NS(list_size=n, value_type=kind)
        self.type = kind

    def flatten(self):
        return self

    def to_numpy(self, zero_copy_only):
        return arr(self.data)


def check_folding(edit=None, label="label folding"):
    pa = NS(array=lambda x: x, FixedSizeListArray=NS(from_arrays=lambda x, n: x))
    fold = source(X + "data/conversion_labels.py", ["fold_action_delays_into_multihot", "action_index_of",
                  "delays_to_labels", "ACTION_DELAY_PREFIX", "ACTION_MULTIHOT_COLUMN"], edit, pa=pa)
    for _ in range(10):
        rows, seq, vocab, window = rng.randint(1, 2), rng.randint(1, 3), 5, rng.randint(0, 4)
        actions = rng.sample(range(vocab), rng.randint(1, 3))
        bits = [rng.random() < .5 for _ in range(rows * seq * vocab)]
        cand = [rng.random() < .5 for _ in range(rows * seq)]
        delays = {a: [rng.randint(-2, 6) for _ in cand] for a in actions}
        cols = {fold.ACTION_MULTIHOT_COLUMN: Column([seq, vocab], bits), "newEventMask": Column([seq], cand),
                **{f"{fold.ACTION_DELAY_PREFIX}{a}": Column([seq], d) for a, d in delays.items()}}
        names = list(cols)
        schema = NS(names=names, get_field_index=names.index, field=lambda i: names[i])
        batch = NS(schema=schema, num_rows=rows, set_column=lambda i, field, x: x,
                   column=lambda c: cols[names[c] if isinstance(c, int) else c])
        got = fold.fold_action_delays_into_multihot(batch, window).data
        for p in range(rows * seq):
            row = show(str(b).lower() for b in bits[p * vocab:(p + 1) * vocab])
            folds = lean_list(f"({a}, {d[p]})" for a, d in delays.items())
            expect(label, f"(List.range {vocab}).map (foldLabels {window} {str(cand[p]).lower()} {folds} (({row} : List Bool).getD · false))",
                   show(str(bool(b)).lower() for b in got[p * vocab:(p + 1) * vocab]))


def check_budget(edit=None, label="length budget"):
    fit = source(X + "data/recsys/sequence_packing.py", ["fit_sample_budget"], edit).fit_sample_budget
    for _ in range(40):
        lo, hi, n = rng.randint(0, 3), rng.randint(4, 9), rng.randint(1, 5)
        xs = [rng.randint(lo, hi) for _ in range(n)]
        target = rng.randint(n * lo, n * hi)
        got = fit(Arr((1, n), xs), target, lo, hi).data
        if not edit:
            assert sum(got) == target and all(lo <= v <= hi for v in got)
        need = target - sum(xs)
        f = f"grow {hi} {show(sorted(xs))} {need}" if need >= 0 else f"shrink {lo} {show(sorted(xs)[::-1])} {-need}"
        order = sorted(range(n), key=lambda i: xs[i])
        expect(label, f, show(got[i] for i in (order if need >= 0 else order[::-1])))


# --- Lean ----------------------------------------------------------------------

PRELUDE = """import Training
open Training
def ofBits {e m : Nat} (x : Nat) : Flt e m :=
  ⟨x >>> (e + m) == 1, BitVec.ofNat e (x >>> m), BitVec.ofNat m x⟩
def bitsOf {e m : Nat} (x : Flt e m) : Nat := ((if x.neg then 2 ^ e else 0) + x.exp.toNat) * 2 ^ m + x.man.toNat
def vec (xs : List Rat) (i : Nat) : Rat := xs.getD i 0
-- Save each tensor from a mesh of `parts` shards of `k` elements, restore one leaf, list every device.
def caseOf (m : Mode Nat) (saved : List (List Char × List Nat × Nat × Nat)) (n : String) (reps ep k : Nat)
    (split : Bool) (init : Nat) : List Nat :=
  let on (parts k : Nat) (split : Bool) (v : Nat → Flt 8 23) : Leaf (Nat × Nat) Nat (Flt 8 23) :=
    ⟨fun d i => !split || (d.2 * k ≤ i && i < (d.2 + 1) * k && d.2 < parts), fun _ i => v i⟩
  let disk := saveState [(0, 0), (0, 1)] (fun _ => ofBits 5) (saved.map fun e =>
    ([e.1], on e.2.2.1 e.2.2.2 true fun i => ofBits (e.2.1.getD i 0)))
  let host := fun x => if x = n.toList then some (on ep k split fun _ => ofBits init) else none
  match restore (fun _ => fltAdd (1 <<< 22) fun x _ => x) (fun _ => m) disk host n.toList with
  | none => []
  | some l => (List.range reps).flatMap fun r => (List.range ep).flatMap fun e => (List.range k).map fun i =>
      bitsOf (l.loc (r, e) (if split then e * k + i else i))
def verdict : Except Unit Bool → String
  | .ok b => s!"ok: {b}"
  | .error _ => "error"
def windowOf (G : Grid) (chunks : List ((Nat × Nat) × List Int)) (start stop : Nat) : List Int :=
  let get := fun i j => (chunks.find? (·.1 == (i, j))).map fun c => fun a b => c.2.getD (a * G.cc + b) 0
  (List.range (stop - start)).flatMap fun r => (List.range G.width).map fun c => window G get start stop (start + r) c
"""


def lean(tmp, queries):
    """Print every query. Files run side by side to stay quick."""
    env = {**os.environ, "LEAN_PATH": str(tmp)}
    files = [queries[i::4] for i in range(4)]
    procs = []
    for i, part in enumerate(files):
        body = "".join(f'#eval IO.println (toString ({expr}))\n' for _, expr, _ in part)
        (tmp / f"Q{i}.lean").write_text(PRELUDE + body)
        procs.append(subprocess.Popen(["lean", f"Q{i}.lean"], cwd=tmp, env=env, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT))
    bad = {}
    for part, proc in zip(files, procs):
        out, _ = proc.communicate(timeout=300)
        lines = out.splitlines()
        if proc.returncode or len(lines) != len(part):
            at = out.find("error")
            sys.exit(f"Lean failed on the queries:\n{out[max(at - 40, 0):at + 2000]}")
        for (label, expr, want), got in zip(part, lines):
            if not (want(got) if callable(want) else str(want) == got):
                bad.setdefault(label, (expr, want, got))
    return bad


def main():
    global UP
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    UP = Path(sys.argv[1]).resolve()
    for path, digest in DIGESTS.items():
        got = hashlib.sha256((UP / path).read_bytes()).hexdigest()
        if got != digest:
            sys.exit(f"{path} differs from the pinned release: {got}")
    with TemporaryDirectory() as name:
        tmp = Path(name).resolve()
        build = subprocess.Popen(["lean", "-DwarningAsError=true", "-o", str(tmp / "Training.olean"),
                                  str(ROOT / "Training.lean")], cwd=ROOT)
        check_names()
        check_broadcast()
        check_split_leaf()
        check_restore()
        batches_match()
        check_verify(tmp)
        check_second_save(tmp)
        check_hyperparams()
        check_adler()
        check_window()
        check_adagrad()
        check_muon_h()
        check_clipping()
        check_losses()
        check_data()
        check_folding()
        check_budget()
        counts = {}
        for label, *_ in QUERIES:
            counts[label] = counts.get(label, 0) + 1

        # Break the source in one place each. Lean must disagree.
        broken = {
            "batches*": lambda n: batches_match(("cur_bytes + nbytes > concurrent_bytes", "cur_bytes + nbytes >= concurrent_bytes"), n),
            "row tables*": lambda n: check_window(("(lo - row * chunk[0]) * chunk_width", "0 * chunk_width"), n),
            "row Adagrad*": lambda n: check_adagrad(("touched = row_mean_sq > 0.0", "touched = row_mean_sq >= 0.0"), n),
            "Muon-H*": lambda n: check_muon_h(("orthogonal_direction\n                - (", "orthogonal_direction\n                + ("), n),
            "losses*": lambda n: check_losses(("valid_mask & (~negative_sample_mask) if", "valid_mask if"), n),
            "label folding*": lambda n: check_folding(("is_candidate, delays_to_labels(", "~is_candidate, delays_to_labels("), n),
            "length budget*": lambda n: check_budget(("capacities = hi - sorted_vals", "capacities = hi - 1 - sorted_vals"), n),
        }
        for name, run in broken.items():
            run(name)
        assert not check_adler(("(total - offset - size) * a", "(total - offset) * a")), "changed checksum not noticed"
        if build.wait(timeout=300):
            sys.exit("Training.lean does not compile")
        bad = lean(tmp, QUERIES)
    if real := {k: v for k, v in bad.items() if not k.endswith("*")}:
        for label, (expr, want, got) in real.items():
            print(f"MISMATCH {label}\n  {expr[:600]}\n  source {want}\n  Lean   {got[:300]}")
        sys.exit(1)
    if missed := set(broken) - set(bad):
        sys.exit(f"changes to the source were not noticed: {missed}")
    for label, n in counts.items():
        print(f"  {n:4} {label}")
    print(f"{sum(counts.values())} values match. {len(broken) + 1} deliberate source changes were caught.")


if __name__ == "__main__":
    main()
