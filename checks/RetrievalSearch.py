"""Run X's published two-tower search, reply and first filter, and compare them with RetrievalSearch.lean.

usage: python3 -B checks/RetrievalSearch.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. Each random request goes through
unmodified source in this order: dataset ranges and targets (model_runner.py), the whole `forward`
method with its masks, slices, windows and collectives (recsys_two_tower_model.py), `reply`
(python.rs), the response conversion (phoenix_request.rs) and keep-first dedup
(drop_duplicates_filter.rs). The user tower is replaced by random vectors.

`jax.numpy` is replaced by the small exact-arithmetic array below, with one thread per device. So
this tests indexing, masking, sharding and assembly. It does not test float rounding, XLA or a GPU.
Work happens in a private temporary directory.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import ast
import enum
import logging
import os
import random
import re
import subprocess
import sys
import threading
import typing

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261223
REQUESTS, WINDOWS, MIXTURES = 1500, 500, 300
MODEL = "phoenix/xrex/models/recsys_two_tower_model.py"
RUNNER = "phoenix/xrex/inference/model_runner.py"
DATASET = "phoenix/xrex/data/retrieval_dataset.py"
INT8 = "phoenix/xrex/inference/int8_post_table.py"
TOPK = "phoenix/xrex/cuda/top_k_by_key/__init__.py"
LAUNCH = "phoenix/xrex/inference/launch_inference.py"
ENGINE = "phoenix/crates/serving/xai-recsys-engine/src/python.rs"
REQUEST = "home-mixer/util/phoenix_request.rs"
SOURCE = "home-mixer/sources/phoenix_source.rs"
DEDUP = "home-mixer/filters/drop_duplicates_filter.rs"
COLD = "home-mixer/scorers/author_cold_start.rs"
DIGESTS = {
    "phoenix/xrex/train/recsys_bundle_export.py":
        "f98c55ab8e329bccc8c0b4e66f78f34038ee7c59d800cafa90cd4ead58bf87bb",
    "phoenix/xrex/models/recsys_two_tower_model.py":
        "3c43aa0d7ce8621f0e27074c6152e1d4bd471279a4a85f4e19bc759e854e087a",
    "phoenix/xrex/inference/model_runner.py":
        "ae48a1e1a9c2048542a9da478603e5950a27e5f0a1eaa2dbd9cdb3b4110f61b7",
    "phoenix/xrex/data/retrieval_dataset.py":
        "f6efcd58b102dbfc0065450e24ba289cdc577eaf595c28775140a516e9a3e620",
    "phoenix/xrex/inference/int8_post_table.py":
        "ee83892b9e82923a806466ca763ebd0b826e19df42b13ad5476c5fb68398dc27",
    "phoenix/xrex/cuda/top_k_by_key/__init__.py":
        "3cc035e583181791bb0a8583a64d2f8cf58e37b57a81e23cbac569cd930bbeb2",
    "phoenix/xrex/cuda/top_k_by_key/src/top_k_by_key_radix_select_api.cc":
        "7a3d46344c1ca37d2aea8e09d1d0df8b08f53a940f0be445a05f012a03fe35ec",
    "phoenix/xrex/inference/launch_inference.py":
        "d0295494e51326fbb09434417563289984cc07fa2cc93547357280aa40c56065",
    "phoenix/xrex/inference/service_registry.py":
        "0d23770348cf7391996b3ac3cda99f8bb4a7427771a28ec35b0a3b74b141a5af",
    "phoenix/xrex/configs/xrecsys_two_tower.py":
        "fe7b1a96cdb41764ce3e4b19dd87a277c115f9287953401af3d663a9c43efcfe",
    "phoenix/crates/serving/xai-recsys-engine/src/python.rs":
        "425704d0d1fdf399b8af5e28d8386ba63cd3aa7c228f8eb1f8bad0eeb6fe3dac",
    "home-mixer/util/phoenix_request.rs":
        "7172f5dcb9cc9f1f93638d4ea99930d39ae7743b278ad7c3b36d2f615333dc17",
    "home-mixer/sources/phoenix_source.rs":
        "07471d2ffc38d2c1fe3e781d405a61fdfe7dea89d92b0cd0937dce3367d18f0c",
    "home-mixer/filters/drop_duplicates_filter.rs":
        "5cd6847edb55c5e7288d11743a8e85ba54b2d14c240cde00ada7cf9a6f6c48cb",
    "home-mixer/filters/topic_ids_filter.rs":
        "9b6f13e3f76b018136b300bf8bcaada1e06548e0f69e4dcf27c309fb4a67ec18",
    "home-mixer/scorers/author_cold_start.rs":
        "3fc9d0fcf3c5636a175e8b3ab3196dc869e46808e9da898add0de4038e6f698a",
    "home-mixer/params/param.rs":
        "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs":
        "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
}
# Defaults and wiring that decide which path a published request takes. Whitespace is collapsed.
FACTS = {
    LAUNCH: ['"--large_k", type=int, default=10000,', 'default=[RetrievalDataset.HOME.name],',
             '"--enable_bloom_filter", type=str2bool, default=False,',
             '"--enable_topic_filter", type=str2bool, default=False,'],
    RUNNER: ['enable_dataset_slice_topk: bool = False', 'enable_radix_select_topk: bool = False',
             'enable_int8_post_table: bool = False', 'cold_start_max_age_seconds: float = 0.0',
             'request.reply( ds_types, all_indices, all_scores, self.all_post_ids, self.all_author_ids, self.large_k, orig_batch_size, )'],
    # The export for X's native host. For a split HOME table it insists on capacity windows.
    "phoenix/xrex/train/recsys_bundle_export.py": [
        'if dataset_capacities is None: raise ValueError( "split_home_checkpoint requires --dataset_capacities',
        'if not large_k <= capacity <= int(table.shape[0]):',
        '"topk_unordered": self.use_radix_select_topk and self.strided_shards is None,'],
    "phoenix/xrex/inference/service_registry.py": ['RUNNER_CLASS_HOOKS: list[Callable[[type, Any], type]] = []'],
    "phoenix/xrex/configs/xrecsys_two_tower.py": ['"checkpoint_dataset_names": ["HOME"],', '"split_home_checkpoint": True,',
                                                  '"mol_serving_kernel": True,'],
    "phoenix/xrex/cuda/top_k_by_key/src/top_k_by_key_radix_select_api.cc": ['unordered output'],
    "home-mixer/params/param.rs": [
        'PhoenixMaxResults, u32, "rust_home_mixer_phoenix_max_results", 1000',
        'PhoenixColdStartMaxResults, u32, "rust_home_mixer_phoenix_cold_start_max_results", 200',
        'PhoenixRetrievalDatasetTopK, String, "rust_home_mixer_phoenix_retrieval_dataset_top_k", ""',
        'PhoenixMOEMaxResults, u32, "rust_home_mixer_phoenix_moe_max_results", 0'],
    SOURCE: ['quality_factor::apply(query.params.get(PhoenixMaxResults)), query.params.get(PhoenixColdStartMaxResults),'],
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs": [
        'let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![ Box::new(DropDuplicatesFilter),'],
    "home-mixer/filters/topic_ids_filter.rs": ['query.is_topic_request() || query.has_excluded_topics()'],
}
FLOOR = -(2**128 - 2**120)  # The lowest finite bfloat16.


def require(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(args, **kw):
    done = subprocess.run([str(a) for a in args], text=True, capture_output=True, **kw)
    require(done.returncode == 0, f"{args[0]}\n{done.stdout[-6000:]}{done.stderr[-6000:]}")
    return done.stdout


# --- An exact stand-in for jax.numpy ------------------------------------------------------------

def exact(x):
    return Fraction(x) if isinstance(x, float) else x


def strides(shape):
    return [prod(shape[i + 1:]) for i in range(len(shape))]


class Arr:
    """A dense array of ints, Fractions or bools, with numpy's broadcasting and basic indexing."""

    def __init__(self, shape, data, dtype="f32"):
        self.shape, self.data, self.dtype = tuple(shape), list(data), dtype
        require(prod(self.shape) == len(self.data), f"shape {shape} for {len(self.data)} values")

    ndim = property(lambda self: len(self.shape))
    size = property(lambda self: len(self.data))
    T = property(lambda self: transpose(self))

    def astype(self, dtype):
        if dtype == "i8":
            require(all(x == int(x) and -128 <= x <= 127 for x in self.data), "int8 out of range")
        return Arr(self.shape, self.data, dtype)

    def reshape(self, *shape):
        shape = list(shape[0] if isinstance(shape[0], (tuple, list)) else shape)
        if -1 in shape:
            shape[shape.index(-1)] = len(self.data) // -prod(shape)
        return Arr(shape, self.data, self.dtype)

    def squeeze(self):
        return Arr([n for n in self.shape if n != 1], self.data, self.dtype)

    def __len__(self):
        return self.shape[0]

    def __iter__(self):
        return (self[i] for i in range(len(self)))

    def __getitem__(self, key):
        key = key if isinstance(key, tuple) else (key,)
        if Ellipsis in key:
            at = key.index(Ellipsis)
            fill = self.ndim - sum(k is not None and k is not Ellipsis for k in key)
            key = key[:at] + (slice(None),) * fill + key[at + 1:]
        key += (slice(None),) * (self.ndim - sum(k is not None for k in key))
        axis, shape, picks = 0, [], []
        for k in key:
            if k is None:
                shape.append(1)
                continue
            n = self.shape[axis]
            if isinstance(k, slice):
                got = range(n)[k]
                shape.append(len(got))
            else:
                got = [range(n)[k]]
            picks.append(got)
            axis += 1
        step = strides(self.shape)
        data = [self.data[sum(i * s for i, s in zip(at, step))] for at in product(*picks)]
        return Arr(shape, data, self.dtype) if shape else data[0]

    @property
    def at(self):
        def setter(key):
            require(isinstance(key, slice) and key.start is None and key.step is None, "unsupported .at key")
            width = prod(self.shape[1:])
            return NS(set=lambda new: Arr(self.shape, new.data + self.data[key.stop * width:], self.dtype))
        return type("At", (), {"__getitem__": lambda _, key: setter(key)})()


def shaped(x):
    return x if isinstance(x, Arr) else Arr((), [exact(x)])


def zipped(f, *xs, dtype=None):
    dtype = dtype or next((x.dtype for x in xs if isinstance(x, Arr)), "f32")
    xs = [shaped(x) for x in xs]
    nd = max(x.ndim for x in xs)
    shapes = [(1,) * (nd - x.ndim) + x.shape for x in xs]
    out = [max(d) if 0 not in d else 0 for d in zip(*shapes)]
    require(all(d in (1, o) for s in shapes for d, o in zip(s, out)), f"cannot broadcast {shapes}")
    steps = [[0 if d == 1 else s for d, s in zip(shape, strides(shape))] for shape in shapes]
    data = [f(*(x.data[sum(i * s for i, s in zip(at, st))] for x, st in zip(xs, steps)))
            for at in product(*map(range, out))]
    return Arr(out, data, dtype) if nd else data[0]


for name, op, kind in (
        ("add", lambda a, b: a + b, None), ("sub", lambda a, b: a - b, None), ("mul", lambda a, b: a * b, None),
        ("truediv", lambda a, b: Fraction(a) / b, None), ("floordiv", lambda a, b: a // b, None),
        ("and", lambda a, b: a & b, None), ("ge", lambda a, b: a >= b, "bool"), ("le", lambda a, b: a <= b, "bool"),
        ("lt", lambda a, b: a < b, "bool"), ("eq", lambda a, b: a == b, "bool"), ("ne", lambda a, b: a != b, "bool")):
    setattr(Arr, f"__{name}__", lambda a, b, op=op, kind=kind: zipped(op, a, b, dtype=kind))
    setattr(Arr, f"__r{name}__", lambda a, b, op=op, kind=kind: zipped(lambda x, y: op(y, x), a, b, dtype=kind))
Arr.__matmul__ = lambda a, b: einsum("ij,jk->ik", a, b)


def reduced(f):
    def over(x, axis=-1, keepdims=False):
        axis %= x.ndim
        rest = [range(n) for i, n in enumerate(x.shape) if i != axis]
        step = strides(x.shape)
        data = []
        for at in product(*rest):
            at = at[:axis] + (0,) + at[axis:]
            base = sum(i * s for i, s in zip(at, step))
            data.append(f([x.data[base + i * step[axis]] for i in range(x.shape[axis])]))
        shape = [1 if i == axis else n for i, n in enumerate(x.shape) if keepdims or i != axis]
        return Arr(shape, data, x.dtype)
    return over


def transpose(x, axes=None):
    axes = axes or tuple(reversed(range(x.ndim)))
    step = strides(x.shape)
    shape = [x.shape[a] for a in axes]
    return Arr(shape, [x.data[sum(i * step[a] for i, a in zip(at, axes))] for at in product(*map(range, shape))], x.dtype)


def einsum(spec, *xs):
    left, out = spec.split("->")
    terms = left.split(",")
    for x, t in zip(xs, terms):
        if "..." in t:
            dots = "ABCDEF"[:x.ndim - len(t) + 3]
            terms, out = [u.replace("...", dots) for u in terms], out.replace("...", dots)
    size = {c: n for x, t in zip(xs, terms) for c, n in zip(t, x.shape)}
    summed = [c for c in size if c not in out]
    steps = [dict(zip(t, strides(x.shape))) if len(set(t)) == len(t) else None for x, t in zip(xs, terms)]
    require(None not in steps, "repeated einsum index")
    data = []
    for at in product(*(range(size[c]) for c in out)):
        total, where = 0, dict(zip(out, at))
        for inner in product(*(range(size[c]) for c in summed)):
            where.update(zip(summed, inner))
            total += prod(x.data[sum(where[c] * s for c, s in st.items())] for x, st in zip(xs, steps))
        data.append(total)
    return Arr([size[c] for c in out], data, xs[0].dtype)


def concatenate(parts, axis=0):
    parts = list(parts)
    if axis:
        return transpose(concatenate([transpose(p) for p in parts], 0))
    return Arr((sum(p.shape[0] for p in parts), *parts[0].shape[1:]), [v for p in parts for v in p.data], parts[0].dtype)


def filled(value):
    return lambda shape, dtype="f32": Arr(shape if isinstance(shape, (tuple, list)) else (shape,),
                                          [value] * prod(shape if isinstance(shape, (tuple, list)) else (shape,)), dtype)


def elementwise(f):
    return lambda x: zipped(lambda v: f(v), x)


def asarray(x, dtype=None):
    x = x if isinstance(x, Arr) else Arr((len(x),), x)
    return x.astype(dtype) if dtype else x


recorded = {}


def softmax(x, axis=-1):
    """Powers of two in place of exp, so that the mixture is exact."""
    recorded["logits"] = x
    e = zipped(lambda v: Fraction(2) ** int(v), x)
    return e / reduced(sum)(e, axis, True)


class Devices:
    """One thread per device. A collective waits until every device has supplied its part."""

    def __init__(self, n):
        self.n, self.barrier, self.slots, self.local = n, threading.Barrier(n), [None] * n, threading.local()

    def exchange(self, x):
        self.slots[self.local.i] = x
        self.barrier.wait()
        got = list(self.slots)
        self.barrier.wait()
        return got

    def run(self, f):
        out, errors = [None] * self.n, []

        def one(i):
            self.local.i = i
            try:
                out[i] = f()
            except threading.BrokenBarrierError:
                pass
            except BaseException as error:  # Reported below. The other devices must not wait for ever.
                errors.append(error)
                self.barrier.abort()
        threads = [threading.Thread(target=one, args=(i,)) for i in range(self.n)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        if errors:
            raise errors[0]
        return out


def block(x, axis, i, n):
    require(x.shape[axis] % n == 0, "uneven shard")
    w = x.shape[axis] // n
    return x[(slice(None),) * axis + (slice(i * w, (i + 1) * w),)]


devices = Devices(1)


def shard_map(mesh, in_specs, out_specs, check_vma):
    def wrap(f):
        def call(*args):
            local = []
            for x, spec in zip(args, in_specs, strict=True):
                for axis, name in enumerate(spec):
                    if name is not None:
                        x = block(x, axis, devices.local.i, devices.n)
                local.append(x)
            return f(*local)
        return call
    return wrap


def all_to_all(x, axis_name, split_axis, concat_axis, tiled):
    return concatenate([block(p, split_axis, devices.local.i, devices.n) for p in devices.exchange(x)], concat_axis)


def top_k(x, k):
    """jax.lax.top_k: descending, and the lower index first among equal values."""
    rows = x.reshape(-1, x.shape[-1])
    require(k <= rows.shape[1], "k exceeds the row length")
    order = [sorted(range(len(r)), key=lambda i: -r[i])[:k] for r in (row.data for row in rows)]
    shape = (*x.shape[:-1], k)
    return (Arr(shape, [rows[b, i] for b, o in enumerate(order) for i in o], x.dtype),
            Arr(shape, [i for o in order for i in o], "i32"))


def dynamic_slice_in_dim(x, start, size, axis):
    start = max(0, min(start, x.shape[axis] - size))  # As documented, the start is clamped.
    return x[(slice(None),) * axis + (slice(start, start + size),)]


def dot_general(a, b, dims, preferred_element_type):
    require(dims == (((1,), (1,)), ((), ())), "dot_general")
    out = einsum("ij,kj->ik", a, b)
    require(all(abs(v) < 2**31 for v in out.data), "int32 overflow")
    return Arr(out.shape, out.data, preferred_element_type)


jnp = NS(
    ndarray=Arr, float32="f32", bfloat16="bf16", int8="i8", int32="i32", bool_="bool", finfo=lambda d: NS(min=FLOOR),
    where=lambda c, a, b: zipped(lambda c, a, b: a if c else b, c, a, b, dtype=a.dtype if isinstance(a, Arr) else "bool"),
    any=reduced(any), all=reduced(all), max=reduced(max), sum=reduced(sum), ones=filled(1), zeros=filled(0),
    abs=elementwise(abs), square=elementwise(lambda v: v * v), round=elementwise(round), asarray=asarray, array=asarray,
    clip=lambda x, lo, hi: zipped(lambda v: max(lo, min(hi, v)), x), minimum=lambda a, b: zipped(min, a, b),
    maximum=lambda a, b: zipped(max, a, b), arange=lambda n, dtype=None: Arr((n,), range(n), "i32"),
    isin=lambda x, vals: zipped(lambda v: v in vals.data, x, dtype="bool"), matmul=lambda a, b: a @ b,
    dot=lambda a, b, preferred_element_type=None: a @ b, einsum=einsum, concatenate=concatenate, transpose=transpose,
    take_along_axis=lambda x, i, axis: Arr(i.shape, [x[b, j] for b, row in enumerate(i) for j in row.data], x.dtype),
    # Norms are compared as squares, so the square root is the identity and its inverse is one.
    sqrt=lambda x: x)
lax = NS(
    all_gather=lambda x, axis_name, axis, tiled: concatenate(devices.exchange(x), axis), all_to_all=all_to_all,
    axis_index=lambda name: devices.local.i, top_k=top_k, dynamic_slice_in_dim=dynamic_slice_in_dim,
    slice_in_dim=lambda x, a, b, axis: x[(slice(None),) * axis + (slice(a, b),)], dot_general=dot_general,
    dynamic_slice=lambda x, starts, sizes: x[tuple(slice(a, a + n) for a, n in zip(starts, sizes))],
    rsqrt=lambda x: (recorded.update(squares=x), filled(1)(x.shape))[1])
jax = NS(Array=Arr, lax=lax, jit=lambda f: f, default_backend=lambda: "cpu",
         nn=NS(softmax=softmax, silu=elementwise(lambda v: max(v, 0))))
np = NS(ndarray=Arr, asarray=asarray, all=lambda x: all(x.data), uint8="u8", int32="i32", int64="i64",
        flatnonzero=lambda x: Arr((sum(map(bool, x.data)),), [i for i, v in enumerate(x.data) if v]),
        concatenate=lambda parts: (lambda v: Arr((len(v),), v))([v for p in parts for v in (p.data if isinstance(p, Arr) else p)]),
        searchsorted=lambda x, v, side: sum(a < v for a in x.data))


# --- Source loading -----------------------------------------------------------------------------

def load(text, names, space, cls=None):
    """Execute the named definitions exactly as written. With `cls`, take methods of that class."""
    body = ast.parse(text).body
    if cls:
        (body,) = [n.body for n in body if isinstance(n, ast.ClassDef) and n.name == cls]
    nodes = [n for n in body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names]
    require(sorted(n.name for n in nodes) == sorted(names), f"missing one of {names}")
    future = ast.parse("from __future__ import annotations").body
    for n in nodes:
        n.decorator_list = [d for d in n.decorator_list if ast.unparse(d) != "hk.transparent"]
    exec(compile(ast.fix_missing_locations(ast.Module(future + nodes, [])), names[0], "exec"), space)
    return [space[n] for n in names]


log = logging.getLogger("retrieval-search")
log.disabled = True


def load_source(files):
    class Settings:
        def __getattr__(self, name):
            return "/unused"
    space = {"Enum": enum.Enum, "Path": Path, "_AI_VIDEO_MODEL_DIR": Path("/unused"), "settings": Settings(),
             "_sid_window": lambda f: (f, f), "_idx": lambda f: f, "np": np, "logger": log}
    (dataset,) = load(files[DATASET], ["RetrievalDataset"], space)

    space = {"np": np, "logger": log, "time": NS(time=lambda: clock.now), "RetrievalDataset": dataset, "TWITTER_EPOCH_MS": 0}
    names = ["_dataset_ranges_from_types", "_trim_ranges_by_post_age", "_finalize_serving_ranges",
             "_serving_target_dataset_types", "_compute_dataset_ranges", "_get_dataset_ranges"]
    runner = type("Runner", (), dict(zip(names, load(files[RUNNER], names, space, "RetrievalModelRunner"))))
    runner.datasets = dataset

    space = {"jax": jax, "jnp": jnp, "top_k_by_key_api": None, "top_k_by_key_async_api": None, "top_k_by_key_radix_select_api": None}
    (top_k_by_key,) = load(files[TOPK], ["top_k_by_key"], space)
    space = {"jax": jax, "jnp": jnp, "typing": typing, "os": NS(environ={}), "P": lambda *names: names, "NUM_TOPIC_INT32S": 2,
             "shard_map_unless_manual": shard_map, "top_k_by_key": top_k_by_key, "RetrievalDataset": dataset,
             "INT8_GEMM_FAST_MIN_ROWS": 32, "EPS": 0}
    load(files[MODEL], ["score_over_slots", "int8_dot_padded", "strided_dataset_top_k"], space)
    (mol,) = load(files[MODEL], ["MolScorer"], space)
    (forward,) = load(files[MODEL], ["forward"], space, "RecsysTwoTowerModel")
    (quantize,) = load(files[INT8], ["quantize_post_table"], {"jax": jax, "jnp": jnp})
    return runner, forward, quantize, mol


clock = NS(now=0.0)


def item(source, start):
    """The Rust item beginning at `start`, up to its matching closing brace."""
    require(source.count(start) == 1, f"{start!r} occurs {source.count(start)} times")
    begin = source.index(start)
    depth = 0
    for at in range(source.index("{", begin), len(source)):
        depth += {"{": 1, "}": -1}.get(source[at], 0)
        if depth == 0:
            return source[begin:at + 1] + "\n"
    raise SystemExit(f"FAILED: no end for {start!r}")


PRELUDE = r"""
#![allow(dead_code, unused_variables)]
use std::collections::{HashMap, hash_map::Entry};
use std::ops::Index;
type FxHashMap<K, V> = HashMap<K, V>;
mod pb {
    #[derive(Default)] pub struct TweetInfo { pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: u64, pub retweeted_tweet_id: u64 }
    pub struct ScoredCandidate { pub candidate: Option<TweetInfo>, pub score: f32, pub source_idx: u32, pub dataset_type: u32 }
    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    pub enum ServedType { ForYouPhoenixRetrieval = 1, ForYouPhoenixRetrievalCold, ForYouPhoenixRetrievalZeroFav, ForYouPhoenixRetrievalAiVideo }
}
enum RetrievalDatasetType { HomeCold, ZeroFav, AiVideoSelf2day, AiVideoModel2day, Other }
impl RetrievalDatasetType {
    fn try_from(x: i32) -> Result<Self, ()> { Ok(match x { 13 => Self::HomeCold, 16 => Self::ZeroFav, 21 => Self::AiVideoSelf2day, 27 => Self::AiVideoModel2day, _ => Self::Other }) }
}
#[derive(Clone, Copy)] struct PhoenixRetrievalCluster;
struct ScoredCandidates { candidates: Vec<pb::ScoredCandidate> }
struct RetrieveTopKCandidatesResponse { top_k_candidates: Vec<ScoredCandidates> }
struct RetrievalSource { served_type: pb::ServedType, cluster: Option<PhoenixRetrievalCluster>, score: Option<f32>, position: Option<u32> }
#[derive(Default)] struct PostCandidate { tweet_id: u64, author_id: u64, in_reply_to_tweet_id: Option<u64>, retweeted_tweet_id: Option<u64>,
    retrieval_sources: Vec<RetrievalSource>, served_type: Option<pb::ServedType>, rest: () }
struct FilterResult<T> { kept: Vec<T>, removed: Vec<T> }
impl<T> FilterResult<T> { fn partition(xs: Vec<T>, f: impl FnMut(&T) -> bool) -> Self { let (kept, removed) = xs.into_iter().partition(f); Self { kept, removed } } }
struct View<T>(Vec<Vec<T>>);
impl<T> View<T> { fn ncols(&self) -> usize { self.0[0].len() } unsafe fn as_array_view(&self) -> &View<T> { self } }
impl<T> Index<[usize; 2]> for View<T> { type Output = T; fn index(&self, i: [usize; 2]) -> &T { &self.0[i[0]][i[1]] } }
struct Column(Vec<i64>);
impl Column { unsafe fn get(&self, i: usize) -> i64 { self.0[i] } }
struct RequestItem { top_k: u32 }
"""
DRIVER = r"""
fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    for line in text.lines() {
        let mut t = line.split(' ').map(|x| x.parse::<i64>().unwrap());
        let mut n = || t.next().unwrap();
        let (large_k, top_k) = (n() as usize, n() as u32);
        let rows = n(); let posts: Vec<i64> = (0..rows).map(|_| n()).collect();
        let (mut types, mut indices, mut scores) = (vec![], vec![], vec![]);
        for _ in 0..n() {
            types.push(n() as u32);
            let k = n();
            indices.push(View(vec![(0..k).map(|_| n() as i32).collect()]));
            scores.push(View(vec![(0..k).map(|_| n() as f32).collect()]));
        }
        let reply = reply_for_user(large_k, top_k, types, indices, scores, Column(posts));
        let mut out: Vec<String> = reply.iter().map(|c| format!("{}:{}", c.dataset_type, c.candidate.as_ref().unwrap().tweet_id)).collect();
        out.push("|".into());
        let response = RetrieveTopKCandidatesResponse { top_k_candidates: vec![ScoredCandidates { candidates: reply }] };
        let all = candidates_from_retrieval_response(response, served_type_for_dataset, PhoenixRetrievalCluster);
        for c in deduplicate(all, |c| c.tweet_id).kept {
            let from: Vec<String> = c.retrieval_sources.iter().map(|s| (s.served_type as i32).to_string()).collect();
            out.push(format!("{}:{}:{}", c.tweet_id, c.served_type.unwrap() as i32, from.join(",")));
        }
        println!("{}", out.join(" "));
    }
}
"""


def rust_program(files):
    engine, convert = files[ENGINE], files[REQUEST]
    begin = engine.index("let user_top_k = item.top_k as usize;")
    stop = "candidates.truncate(user_top_k);"
    body = engine[begin:engine.index(stop, begin) + len(stop)]
    return "\n".join([
        PRELUDE,
        "fn reply_for_user(large_k: usize, top_k: u32, dataset_types: Vec<u32>, donated_indices: Vec<View<i32>>,\n"
        "    donated_scores: Vec<View<f32>>, post_ids: Column) -> Vec<pb::ScoredCandidate> {\n"
        "    let author_ids = Column(vec![1; post_ids.0.len()]);\n    let (item, user_idx) = (RequestItem { top_k }, 0);\n    "
        + body + "\n    candidates\n}\n",
        item(convert, "pub fn candidates_from_retrieval_response("), item(convert, "struct RetrievedPost {"),
        item(convert, "fn positions_within_served_type("), item(files[SOURCE], "fn served_type_for_dataset("),
        item(files[DEDUP], "pub(crate) fn deduplicate("), DRIVER])


# --- Lean ---------------------------------------------------------------------------------------

LEAN_DRIVER = r"""
import RetrievalSearch
open ForYou.Retrieval ForYou.RetrievalSearch
abbrev P := StateM (List Int)
def tok : P Int := modifyGet fun | [] => (0, []) | x :: xs => (x, xs)
def nat : P Nat := return (← tok).toNat
def flag : P Bool := return (← tok) != 0
def times {α : Type} (n : Nat) (p : P α) : P (List α) := (List.replicate n ()).mapM fun _ => p
def many {α : Type} (p : P α) : P (List α) := do times (← nat) p
def show' (q : Rat) : String := s!"{q.num}/{q.den}"
def scaleOf (v : List Rat) : Rat := (v.foldl (fun m x => max m (max x (-x))) 0) / 127

/-- Scores of one user against every row, as exact rationals. -/
def rowScore (int8 : Bool) (weights : List Rat) (user row : List Rat) : Rat :=
  let w := user.length
  let one (s : Nat) : Rat :=
    let v := user.zip ((row.drop (s * w)).take w)
    if int8 then int8Score (scaleOf user) (scaleOf row) v else dot v
  if weights.length = 1 then one 0 else slotScore (weights.zipIdx.map fun (c, s) => (c, one s))

/-- Order-preserving integers for a list of rationals. -/
def clear (qs : List Rat) : Nat := qs.foldl (fun l q => Nat.lcm l q.den) 1

def floorValue : Int := -(2 ^ 128 - 2 ^ 120)
def served (d : Nat) : Nat := if d = 13 then 2 else if d = 16 then 3 else if d = 21 ∨ d = 27 then 4 else 1

def request : P String := do
  let largeK ← nat; let topK ← nat; let slice ← flag; let bloom ← flag; let topic ← flag; let int8 ← flag
  let age ← flag; let cutoff ← nat
  let launch ← many nat; let weights ← many (return ((← tok) : Rat)); let user ← many (return ((← tok) : Rat))
  let userTopics ← times 2 nat
  let rows ← many (do
    let post ← nat; let type ← nat; let pass ← flag; let topics ← times 2 nat
    let v ← times (user.length * weights.length) (return ((← tok) : Rat))
    let onTopic := userTopics.all (· == 0) || (topics.zip userTopics).any fun (a, b) => a &&& b != 0
    return (post, type, (!bloom || pass) && (!topic || onTopic), rowScore int8 weights user v))
  let den := clear (rows.map (·.2.2.2))
  let table := rows.zipIdx.map fun ((p, t, a, q), i) => Cell.mk i p t (q * den).num a
  let trimmed (r : Nat × Nat) := if !age then r else
    (r.1 + TwoTower.trimStart (((table.take r.2).drop r.1).map (·.post)) cutoff largeK, r.2)
  let g : Engine := { largeK, launch, slice, bloom, topic, floor := floorValue * den, trimmed }
  let out := run g topK table
  -- Also compare each search result, which the reply may hide.
  let rs := tableRanges g table
  let ts := targets topic launch rs
  let fast := fastRanges slice bloom topic rs ts
  let lists := match fast with
    | some ranges => ranges.map fun r => searchSlice largeK r table
    | none => ts.map fun d => searchMask g.floor largeK d table
  let score (c : Cell) := let s := if fast.isSome || eligible' ts lists c then c.score else g.floor; show' (mkRat s den)
  let found := (ts.zip lists).map fun (d, l) => s!"{d}[" ++ ",".intercalate (l.map fun c =>
    let s := if fast.isSome || eligible d c then c.score else g.floor
    s!"{c.row}@{show' (mkRat s den)}") ++ "]"
  let _ := score
  return " ".intercalate (found ++ ["|"] ++ out.map (fun x => s!"{x.1}:{x.2.post}") ++ ["|"] ++
    (candidates out).map fun (p, d, ds) => s!"{p}:{served d}:" ++ ",".intercalate (ds.map fun d => toString (served d)))

/-- `strided_dataset_top_k`, and with one shard the fixed-capacity window path. -/
def window : P String := do
  let S ← nat; let k ← nat; let lo ← nat; let hi ← nat; let cap ← nat
  let rows ← many (return mkRat (← tok) (← nat))
  let den := clear rows
  let score (g : Nat) : Int := ((rows.getD g 0) * den).num
  let mask := maskBy (floorValue * den) (inRange lo hi) (·.2)
  let n := rows.length / S
  let picked := (List.range S).flatMap fun i => topK mask k (shardWindow score S n lo cap i)
  let out := topK mask (min k cap) picked
  return " ".intercalate (out.map fun x => s!"{x.1 % S * n + x.1 / S}@{show' (mkRat (mask x) den)}")

/-- Mixture algebra: components, their squared norms both ways, transformed queries and the mix. -/
def mixtureCase : P String := do
  let D ← nat; let R ← nat
  let grid (a b : Nat) : P (Nat → Nat → Rat) := do
    let v ← times (a * b) tok; return fun i j => ((v.getD (i * b + j) 0 : Int) : Rat)
  let V ← grid D R; let U ← grid R D; let x ← grid 1 D; let u ← grid 1 D
  let x := x 0; let u := u 0
  let n ← nat; let e ← times n tok; let c ← times n tok
  let comp := component D R V U x
  let pow (i : Nat) : Rat := let l := e.getD i 0; if l < 0 then 1 / (2 ^ (-l).toNat) else 2 ^ l.toNat
  let side := RetrievalSearch.S D (fun d => x d * x d) + 2 * RetrievalSearch.S R (fun r => code D V x r *
    RetrievalSearch.S D fun d => x d * U r d) + RetrievalSearch.S R fun r => RetrievalSearch.S R fun q =>
      code D V x r * (RetrievalSearch.S D fun d => U r d * U q d) * code D V x q
  let all := (List.range D).map comp ++ [RetrievalSearch.S D fun d => comp d * comp d] ++
    (List.range D).map (query D R V U u) ++ [side, RetrievalSearch.S D fun d => query D R V U u d * x d,
      mixture n pow fun i => ((c.getD i 0 : Int) : Rat)]
  return " ".intercalate (all.map show')

def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines (args.getD 0 "")) do
    match line.splitOn " " with
    | kind :: rest =>
      let p := if kind = "request" then request else if kind = "window" then window else mixtureCase
      IO.println (p.run' (rest.map String.toInt!))
    | [] => pure ()
"""
LEAN_DRIVER = LEAN_DRIVER.replace("""  let score (c : Cell) := let s := if fast.isSome || eligible' ts lists c then c.score else g.floor; show' (mkRat s den)
""", "").replace("  let _ := score\n", "").replace("RetrievalSearch.S ", "ForYou.RetrievalSearch.S ")


# --- Random cases -------------------------------------------------------------------------------

def flat(*xs):
    out = []
    for x in xs:
        out += flat(*x) if isinstance(x, (list, tuple)) else [int(x)]
    return out


def line(kind, *xs):
    return " ".join([kind, *map(str, flat(*xs))])


def frac(v):
    v = Fraction(v)
    return f"{v.numerator}/{v.denominator}"


def vector(rng, n):
    """Small integers, never all zero, so int8 scales are positive."""
    v = [rng.choice([0, 1, -1, 2, 3, -5, 7, 40, 127, -254]) for _ in range(n)]
    return v if any(v) else [1] + v[1:]


def model_of(users, slots, weights, shards):
    class Model:
        sharding_context = NS(mesh=NS(shape={"expert": shards}))
        config = NS(num_table_slots=slots, query_head_weights=tuple(weights), mol_serving_kernel=False)

        def __call__(self, batch, recsys_embeddings, is_training):
            return users, None, None

        def _mol_scorer(self):
            return None
    return Model()


def on_devices(shards, f):
    global devices
    devices = Devices(shards)
    results = devices.run(f)
    require(all([a.data for a in flat_pairs(r)] == [a.data for a in flat_pairs(results[0])] for r in results), "devices disagree")
    return results[0]


def flat_pairs(result):
    return [a for pair in result for a in pair]


def request_case(rng, source, seen):
    runner, forward, quantize, _ = source
    r = rng.randint
    shards = rng.choice([1, 2, 4])
    slots, width = rng.choice([1, 1, 2, 3]), r(1, 3)
    weights = [1] if slots == 1 else [rng.choice([1, 2]), *(r(0, 2) for _ in range(slots - 1))]
    # Runs of rows, as load_corpus lays them out. Some tables are unsplit, mixed or not contiguous.
    layout = rng.choice([[13, 14], [13, 14], [13, 14, 2], [14, 13], [1], [1, 2], [1, 13], [2, 13, 14], [13, 2, 14], [13, 14, 13]])
    trimming = r(0, 4) == 0  # Aim one case in five at the age trim, which only the fast path sees.
    if trimming:
        layout = [13, 14]
    types = [t for t in layout for _ in range(r(1, 4))]
    types += [0] * r(0, 3)
    types += [0] * (-len(types) % shards)
    n = len(types)
    ids = sorted(rng.sample(range(1, 60), n)) if r(0, 3) else sorted(rng.choices(range(1, 30), k=n))
    posts = [0 if t == 0 else i * 125 << 22 for t, i in zip(types, ids)]
    launch = rng.choice([[1], [1], [1], [1, 2], [2, 1], [13], [1, 13], [2], [14, 1]])
    large_k, k = r(1, n + 2), r(0, n + 4)
    slice_on, bloom, topic, int8, age = r(0, 1), r(0, 3) == 0, r(0, 3) == 0, r(0, 1), r(0, 1)
    cutoff = 125 * r(1, 62)
    if trimming:
        launch, slice_on, bloom, topic, age, large_k = [1], 1, False, False, 1, r(1, 3)
    clock.now = (cutoff + 1000) / 1000
    users = [vector(rng, width) for _ in range(shards * r(1, 2))]
    table = [vector(rng, width * slots) for _ in range(n)]
    allow = [[r(0, 2) > 0 for _ in range(n)] for _ in users]
    row_topics = [[r(0, 3), r(0, 1)] for _ in range(n)]
    user_topics = [rng.choice([[0, 0], [1, 0], [2, 1], [0, 1]]) for _ in users]

    me = runner()
    me.retrieval_dataset_types = [NS(value=d) for d in launch]
    me.enable_dataset_slice_topk, me.enable_bloom_filter, me.enable_topic_filter = bool(slice_on), bloom, topic
    me.cold_start_max_age_seconds, me.large_k = (1.0 if age else 0.0), large_k
    me.all_dataset_types, me.all_post_ids = asarray(types), asarray(posts)
    me._compute_dataset_ranges()
    raw = me._dataset_ranges_from_types(asarray(types))
    trimmed = bool(raw) and me._trim_ranges_by_post_age(raw, asarray(posts)) != raw
    targets = me._serving_target_dataset_types()
    ranges = me._get_dataset_ranges(targets)

    def grid(rows, dtype="f32"):
        return Arr((len(rows), len(rows[0])), [v for row in rows for v in row], dtype)
    embeddings, scales = (quantize(grid(table, "bf16")) if int8 else (grid(table, "bf16"), None))
    result = on_devices(shards, lambda: forward(
        model_of(grid(users), slots, weights, shards), None, None, embeddings, Arr((n, 1), types, "i32"), large_k, targets,
        grid(allow, "bool") if bloom else None, topic_bitmaps=grid(row_topics, "i32") if topic else None,
        topic_user_bitmasks=grid(user_topics, "i32") if topic else None, dataset_ranges=ranges, post_scales=scales))
    seen["fast path" if ranges is not None else "mask path"] += len(users)
    seen["fast path, cold rows trimmed"] += len(users) * (ranges is not None and trimmed)
    seen["cold list added"] += len(users) * (len(targets) > len(launch))
    cases = []
    for b, user in enumerate(users):
        lists = [(d, idx[b].data, score[b].data) for d, (idx, score) in zip(targets, result, strict=True)]
        rank = {v: i for i, v in enumerate(sorted({v for _, _, s in lists for v in s}))}
        rust = line("", large_k, k, n, posts, len(lists), [[d, len(i), i, [rank[v] for v in s]] for d, i, s in lists]).strip()
        found = " ".join(f"{d}[" + ",".join(f"{i}@{frac(v)}" for i, v in zip(idx, s)) + "]" for d, idx, s in lists)
        lean = line("request", large_k, k, slice_on, bloom, topic, int8, age, cutoff << 22, len(launch), launch, slots, weights, width,
                    user, user_topics[b], n, [[posts[i], types[i], allow[b][i], row_topics[i], table[i]] for i in range(n)])
        # Posts that the request excluded, by dataset: every row holding the post is out.
        fits = {d: {posts[i] for i in range(n) if types[i] in source[0].datasets.mask_values(d)
                    and (not bloom or allow[b][i])
                    and (not topic or not any(user_topics[b]) or any(x & y for x, y in zip(row_topics[i], user_topics[b])))}
                for d in targets}
        cases.append((lean, found, rust, fits, len(targets) > len(launch)))
    return cases


def window_case(rng, source, seen):
    """dataset_capacities: one window per dataset, over the whole table or per shard."""
    _, forward, quantize, _ = source
    r = rng.randint
    shards, strided = rng.choice([1, 2, 4]), r(0, 1)
    n = shards * r(1, 6)
    cuts = sorted(r(0, n) for _ in range(4))
    ranges = [(cuts[0], cuts[1]), (cuts[2], cuts[3])]
    capacities = tuple(r(max(1, b - a), n) for a, b in ranges)
    k, width = r(1, n + 1), r(1, 3)
    users = [vector(rng, width) for _ in range(shards)]
    logical = [vector(rng, width) for _ in range(n)]
    # The sharded layout keeps logical row g in local row g / S of shard g % S.
    order = [i * shards + s for s in range(shards) for i in range(n // shards)] if strided else range(n)
    table = Arr((n, width), [v for g in order for v in logical[g]], "bf16")
    q8, scales = quantize(table)
    result = on_devices(shards, lambda: forward(
        model_of(Arr((len(users), width), [v for u in users for v in u]), 1, [1], shards), None, None, q8, None, k, (1, 2), None,
        dataset_ranges=Arr((2, 2), [v for a in ranges for v in a], "i32"), dataset_capacities=capacities, post_scales=scales,
        shard_local_top_k=bool(strided), int8_score_pad_rows=rng.choice([0, 32])))
    seen["sharded window" if strided else "whole-table window"] += 2 * len(users)
    cases = []
    S = shards if strided else 1
    scale = [Fraction(max(map(abs, v)), 127) for v in logical]
    for b, user in enumerate(users):
        us = Fraction(max(map(abs, user)), 127)
        score = [sum(round(x / us) * round(y / s) for x, y in zip(user, v)) * us * s for v, s in zip(logical, scale)]
        for (lo, hi), cap, (idx, got) in zip(ranges, capacities, result, strict=True):
            lean = line("window", S, k, lo, hi, cap, n, [[v.numerator, v.denominator] for v in map(Fraction, score)])
            cases.append((lean, " ".join(f"{i}@{frac(v)}" for i, v in zip(idx[b].data, got[b].data)), None, None, False))
    return cases


def mixture_case(rng, source, seen):
    mol = source[3]
    r = rng.randint
    D, R, hidden = r(1, 4), r(1, 3), r(1, 2)
    small = lambda a, b: Arr((a, b), [r(-3, 3) for _ in range(a * b)])
    V, U, x, u = small(D, R), small(R, D), small(1, D), small(1, D)
    n = r(1, 4)
    gate = dict(gate_w1=small(n, hidden), gate_b1=Arr((hidden,), [r(-2, 2) for _ in range(hidden)]), gate_w2=small(hidden, n),
                gate_b2=Arr((n,), [r(-2, 2) for _ in range(n)]))
    scorer = mol(adapter_v=V.reshape(1, D, R), adapter_u=U.reshape(1, R, D), **gate)
    comps = scorer.item_components(x)
    squares = recorded["squares"]
    q = scorer.transformed_queries(u.reshape(1, 1, D))
    # The kernel's own tables need a gate as wide as the number of components, here one.
    side = scorer._replace(gate_w1=small(1, hidden)).serving_side_tables(x)[0]
    cos = Arr((1, n, 1), [r(-9, 9) for _ in range(n)])
    mixed = scorer.mix(cos)
    want = [*comps.data, *squares.data, *q.data, *side.data, sum(a * b for a, b in zip(q.data, x.data)), *mixed.data]
    lean = line("mixture", D, R, V.data, U.data, x.data, u.data, n, recorded["logits"].data, cos.data)
    seen["mixture algebra"] += 1
    return [(lean, " ".join(map(frac, want)), None, None, False)]


def audit(lean, tmp):
    """No shortcuts in the text, and only Lean's three standard axioms behind every theorem."""
    text = (tmp / "RetrievalSearch.lean").read_text()
    code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
    require(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b", code), "forbidden Lean")
    names = re.findall(r"^(?:private )?theorem (\S+)", code, re.M)
    (tmp / "Audit.lean").write_text("import RetrievalSearch\n" + "".join(
        f"#print axioms ForYou.RetrievalSearch.{n}\n" for n in names))
    out = lean("Audit.lean")
    used = {a.strip() for m in re.findall(r"depends on axioms: \[([^\]]*)\]", out) for a in m.split(",")}
    require(out.count("ForYou.RetrievalSearch.") == len(names), "missing axiom report")
    require(used <= {"propext", "Classical.choice", "Quot.sound"}, f"axioms {used}")
    print(f"Lean: {len(names)} theorems check with warnings as errors, using only {', '.join(sorted(used))}")


def check_facts(upstream, files):
    for name, texts in FACTS.items():
        flatfile = " ".join(files[name].split())
        for text in texts:
            require(text in flatfile, f"{name} lacks {text!r}")
    print(f"Source: {sum(map(len, FACTS.values()))} defaults and wiring facts found")
    switches = re.compile(r"\b(enable_dataset_slice_topk|enable_radix_select_topk|enable_int8_post_table)\b(: bool)?\s*=(?!=)")
    fields = re.compile(r"\b(num_cold_start_to_retrieve|excluded_post_ids|excluded_posts_bloom_filters|dataset_top_k)\b")
    writes, reads = [], []
    for path in sorted((upstream / "phoenix").rglob("*")):
        if path.suffix in (".py", ".rs", ".pyi"):
            code = path.read_text()
            name = str(path.relative_to(upstream))
            writes += [(name, m[0]) for m in switches.finditer(re.sub(r'"[^"\n]*"', "", code))]
            reads += [(name, m[0]) for m in fields.finditer(code)]
    require({n for n, _ in writes} == {RUNNER} and len(writes) == 3, f"a published file sets a search switch: {writes}")
    require(not reads, f"a published file reads a retrieval limit field: {reads}")
    print("Source: no published Python or Rust under phoenix/ turns on the fast path, the int8 table or the unordered kernel")
    print("Source: none of it reads the request's cold-start count, per-dataset sizes or exclusions")
    cold = files[COLD]
    for name in ("fn cold_start_base_eligible(", "fn cold_start_corpus_eligible(", "fn sample_reward<", "fn pick_by_score(",
                 "fn pick_thompson<", "fn apply_cold_start(", "fn cold_start_target(", "fn author_corpus("):
        require(not re.search(r"served_type|retrieval_sources", item(cold, name)), f"{name} reads the retrieval label")
    print("Source: the later cold-start boost does not read the retrieval label")


def main():
    require(len(sys.argv) == 2, __doc__)
    upstream = Path(sys.argv[1]).resolve()
    files = {}
    for name, digest in DIGESTS.items():
        data = (upstream / name).read_bytes()
        require(sha256(data).hexdigest() == digest, f"{name} is not the pinned file")
        files[name] = data.decode()
    print(f"Source: {len(files)} pinned files match")
    check_facts(upstream, files)
    source = load_source(files)
    rng = random.Random(SEED)
    seen = dict.fromkeys(["mask path", "fast path", "fast path, cold rows trimmed", "cold list added", "whole-table window", "sharded window", "mixture algebra"], 0)
    cases = []
    for count, make in ((REQUESTS, request_case), (WINDOWS, window_case), (MIXTURES, mixture_case)):
        for _ in range(count):
            cases += make(rng, source, seen)
    with TemporaryDirectory(prefix="x-retrieval-search-") as name:
        tmp = Path(name)
        lean = lambda *args: run(["lean", *args], cwd=tmp, env={**os.environ, "LEAN_PATH": str(tmp)})
        for module in ("Retrieval", "RetrievalSearch"):
            text = (ROOT / f"{module}.lean").read_text()
            (tmp / f"{module}.lean").write_text(text)
            lean("-DwarningAsError=true", "-o", f"{module}.olean", f"{module}.lean")
        audit(lean, tmp)
        (tmp / "excerpts.rs").write_text(rust_program(files))
        run(["rustc", "--edition=2024", "-Awarnings", tmp / "excerpts.rs", "-o", tmp / "excerpts"])
        (tmp / "rust.txt").write_text("\n".join(c[2] for c in cases if c[2]) + "\n")
        rust = iter(run([tmp / "excerpts", tmp / "rust.txt"]).splitlines())
        (tmp / "lean.txt").write_text("\n".join(c[0] for c in cases) + "\n")
        (tmp / "Driver.lean").write_text(LEAN_DRIVER)
        model = lean("--run", "Driver.lean", "lean.txt").splitlines()
    require(len(model) == len(cases), f"{len(model)} model outputs for {len(cases)} cases")
    count = dict.fromkeys(["reply holds a post the request excluded", "same post twice in a reply",
                           "cold list cut off entirely", "post outside the cold pool listed as cold"], 0)
    for (case, want, chained, fits, cold), got in zip(cases, model):
        if chained:
            tail = next(rust)
            want = f"{want} | {tail}"
            reply = [tuple(map(int, e.split(":"))) for e in tail.split("|")[0].split()]
            count["reply holds a post the request excluded"] += any(p not in fits[d] for d, p in reply)
            count["same post twice in a reply"] += len({p for _, p in reply}) < len(reply)
            count["cold list cut off entirely"] += cold and bool(reply) and all(d != 13 for d, _ in reply)
            count["post outside the cold pool listed as cold"] += cold and any(d == 13 and p not in fits[13] for d, p in reply)
        want, got = " ".join(want.split()), " ".join(got.split())
        require(want == got, f"{case}\n  source {want}\n  model  {got}")
    print("Source and Lean agree:", *(f"  {k:30} {v:5}" for k, v in seen.items()), sep="\n")
    print("Outcomes in X's own code on these small tables. The counts are not production rates:",
          *(f"  {k:42} {v:5}" for k, v in count.items()), sep="\n")
    require(all(seen.values()) and all(count.values()), "a path was never exercised")


if __name__ == "__main__":
    main()
