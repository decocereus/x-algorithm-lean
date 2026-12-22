#!/usr/bin/env python3
# ruff: noqa: E501
"""Check PythonBridge.lean against the pinned Python source.

usage: python3 -B checks/PythonBridge.py UPSTREAM_ROOT

1. PythonSource/Text.lean must equal the text regenerated from upstream, byte for byte. Nothing is written.
2. Each name an excerpt takes from its module must be bound there once, by a statement that is also embedded.
3. The Lean syntax trees must match CPython's `ast` for the same text.
4. The upstream functions run under CPython on random finite inputs. The Lean evaluator and the Lean models
   must give the same exact values and the same exceptions.
5. Negative controls: edited sources, edited embedded text and missing files must fail step 1. Edited code
   must change the answers of step 4, in CPython and in the evaluator alike.

CPython runs the real functions, with two edits: float literals become exact fractions and `/` is exact
division. The array and table libraries are the small exact stand-ins below, so this compares two readings
of NumPy, pandas, scikit-learn, JAX, PyTorch and TensorFlow. It does not run those libraries.

Needs lean on PATH and the Python standard library. `--write UPSTREAM_ROOT` regenerates Text.lean.
"""
import ast
import dataclasses
import itertools
import json
import os
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS

ROOT = Path(__file__).resolve().parent.parent
TEXT = ROOT / "PythonSource/Text.lean"
COMMIT = "706805eb64838b32149655d53aad106794f71122"

PAGE = "phoenix/xrex/models/page_rl.py"
NSFW = "pnsfwmedia/model_experimental.py"
# Lean name, upstream file, what to take: None for the whole file, "imports" for the block of
# top-level imports, otherwise the name of a top-level item or `Class.method`.
SOURCES = [
    ("calibration", "adult-content/calibration.py", None),
    ("clipModules", "clip/modules.py", None),
    ("clipLogits", "clip/utils/model_utils.py", "create_logits"),
    ("clipGetAvg", "clip/utils/train_utils.py", "get_avg"),
    ("nsfwImports", NSFW, "imports"),
    ("nsfwFeatures", NSFW, "Model._get_final_feature_tensor"),
    ("pageImports", PAGE, "imports"),
    ("pageCompleted", PAGE, "VIDEO_COMPLETED_ACTION"),
    ("pageConfig", PAGE, "PageServeScoreConfig"),
    ("pageFields", PAGE, "RANKING_SCORE_WEIGHT_FIELDS"),
    ("pageMinDuration", PAGE, "COMPLETION_MIN_VIDEO_DURATION_MS"),
    ("pageRowOrDefault", PAGE, "_row_or_default"),
    ("pageScore", PAGE, "page_serve_weighted_score"),
]
PATHS = list(dict.fromkeys(path for _, path, _ in SOURCES))
# The excerpts a function is run with.
GROUPS = {"calibration": ["calibration"], "modules": ["clipModules"], "logits": ["clipLogits"], "avg": ["clipGetAvg"],
          "nsfw": ["nsfwImports", "nsfwFeatures"], "page": [n for n, p, _ in SOURCES if p == PAGE]}


class Failure(Exception):
    pass


def need(ok, message):
    if not ok:
        raise Failure(message)


# ---------------------------------------------------------------- embedded text

def bound(node):
    """Names a statement binds in the scope it stands in."""
    if isinstance(node, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef)):
        return [node.name]
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        return [a.asname or a.name.split(".")[0] for a in node.names]
    out = [node.id] if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)) else []
    if isinstance(node, ast.ExceptHandler) and node.name:
        out.append(node.name)
    return out + [x for child in ast.iter_child_nodes(node) for x in bound(child)]


def chosen(body, what):
    """The top-level nodes of one item, or the method itself."""
    if what is None:
        return body
    if what == "imports":
        return [n for n in body if isinstance(n, (ast.Import, ast.ImportFrom)) and
                getattr(n, "module", "") != "__future__"]
    *outer, name = what.split(".")
    for c in outer:
        body = [m for n in body if isinstance(n, ast.ClassDef) and n.name == c for m in n.body]
    nodes = [n for n in body if name in bound(n)]
    need(len(nodes) == 1, f"{what} is bound {len(nodes)} times")
    return nodes


def cut(text, what):
    """Verbatim whole lines of one item."""
    if what is None:
        return text
    nodes = chosen(ast.parse(text).body, what)
    need(nodes, f"no {what}")
    first = min([nodes[0].lineno] + [d.lineno for d in getattr(nodes[0], "decorator_list", [])])
    return "".join(text.splitlines(keepends=True)[first - 1:nodes[-1].end_lineno])


def read(up):
    files = {}
    for path in PATHS:
        try:
            files[path] = (up / path).read_bytes().decode()
        except OSError as e:
            raise Failure(f"cannot read upstream {path}: {e.strerror}") from None
    return files


def excerpts(files):
    try:
        return {name: cut(files[path], what) for name, path, what in SOURCES}
    except SyntaxError as e:
        raise Failure(f"upstream does not parse: {e}") from None


def lean_string(s):
    for bad in ('"##', "\r", "\t"):
        need(bad not in s, "cannot quote source")
    return 'r##"' + s + '"##'


def generate(files):
    texts = excerpts(files)
    out = ["import PythonSource.Syntax", "", "/-!",
           "GENERATED by `python3 checks/PythonBridge.py --write UPSTREAM_ROOT`. Do not edit.",
           f"Verbatim text from xai-org/x-algorithm {COMMIT}", "(Apache-2.0).",
           "page_rl.py excerpts: Copyright 2026 X.AI Corp. (Apache-2.0).",
           "See THIRD_PARTY.md for upstream notices.",
           "-/", "namespace PythonBridge.Src", "set_option maxRecDepth 100000", ""]
    for name, path, what in SOURCES:
        out += [f"-- {path}, {what or 'whole file'}", f"python_source {name} {lean_string(texts[name])}", ""]
    return "\n".join(out + ["end PythonBridge.Src", ""])


def check_text(files, embedded):
    fresh = generate(files)
    if fresh != embedded:
        a, b = fresh.split("\n"), embedded.split("\n")
        k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise Failure(f"PythonSource/Text.lean differs from upstream at line {k + 1}:\n"
                      f"  upstream: {(a + [''])[k]!r}\n  embedded: {(b + [''])[k]!r}")


def scope(body):
    """Statements that run in the module's own scope, including those inside `if`, `try`, `with` and loops."""
    for node in body:
        yield node
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            for field in ("body", "orelse", "finalbody", "handlers"):
                yield from scope(getattr(node, field, []) or [])


def check_context(files):
    """An excerpt means the same as in its file: the names it reads are bound once, by embedded statements."""
    for path in PATHS:
        tree = ast.parse(files[path])
        items = [what for _, p, what in SOURCES if p == path]
        if None in items:
            continue
        nodes = [n for what in items for n in chosen(tree.body, what)]
        reads = {n.id for node in nodes for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
        need(not any(isinstance(n, ast.ImportFrom) and n.names[0].name == "*" for n in ast.walk(tree)), f"{path}: star import")
        rebound = {x for n in ast.walk(tree) if isinstance(n, ast.Global) for x in n.names}
        need(not reads & rebound, f"{path}: `global` on {reads & rebound}")
        places = {}
        for node in tree.body:
            for x in bound(node):
                places.setdefault(x, []).append(node)
        for x in sorted(reads):
            if x in places:
                need(len(places[x]) == 1, f"{path}: {x} is bound {len(places[x])} times")
                need(places[x][0] in nodes, f"{path}: {x} is read but not embedded")


# ---------------------------------------------------------------- syntax trees

BIN = {ast.BitOr: "|", ast.BitAnd: "&", ast.LShift: "<<", ast.RShift: ">>", ast.Add: "+", ast.Sub: "-", ast.Mult: "*",
       ast.Div: "/", ast.FloorDiv: "//", ast.Mod: "%", ast.MatMult: "@", ast.Pow: "**"}
CMP = {ast.Lt: "<", ast.Gt: ">", ast.LtE: "<=", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!=", ast.In: "in",
       ast.NotIn: "not in", ast.Is: "is", ast.IsNot: "is not"}
UN = {ast.USub: "-", ast.UAdd: "+", ast.Invert: "~", ast.Not: "not"}


class Trees:
    """CPython's tree in the shape of the Lean type `Py`, as nested lists."""

    def __init__(self, text):
        self.text = text

    def seq(self, xs):
        return ["seq"] + [self(x) for x in xs]

    def opt(self, x):
        return ["seq"] if x is None else self(x)

    def params(self, a):
        need(not a.posonlyargs and not a.vararg and not a.kwarg, "parameters")
        pos = [None] * (len(a.args) - len(a.defaults)) + a.defaults
        out = [["param", p.arg, self.opt(p.annotation), self.opt(d)] for p, d in zip(a.args, pos)]
        if a.kwonlyargs:
            out += [["star"]] + [["param", p.arg, self.opt(p.annotation), self.opt(d)] for p, d in zip(a.kwonlyargs, a.kw_defaults)]
        return ["seq"] + out

    def chain(self, op, xs):
        # `a and b and c` groups to the left in Lean
        out = self(xs[0])
        for x in xs[1:]:
            out = [op, out, self(x)]
        return out

    def __call__(self, n):
        match n:
            case ast.Module(): return self.seq(n.body)
            case ast.Constant():
                v = n.value
                if v is None: return ["none"]
                if v is ...: return ["ell"]
                if isinstance(v, bool): return ["bool", v]
                if isinstance(v, int): return ["int", str(v)]
                if isinstance(v, float): return ["flt", str(F(ast.get_source_segment(self.text, n).replace("_", "")))]
                need(isinstance(v, str), f"constant {v!r}")
                return ["str", v]
            case ast.Name(): return ["name", n.id]
            case ast.UnaryOp(): return ["un", UN[type(n.op)], self(n.operand)]
            case ast.BinOp(): return ["bin", BIN[type(n.op)], self(n.left), self(n.right)]
            case ast.BoolOp(): return self.chain("and" if isinstance(n.op, ast.And) else "or", n.values)
            case ast.Compare():
                need(len(n.ops) == 1, "chained comparison")
                return ["cmp", CMP[type(n.ops[0])], self(n.left), self(n.comparators[0])]
            case ast.IfExp(): return ["ite", self(n.test), self(n.body), self(n.orelse)]
            case ast.Attribute(): return ["attr", self(n.value), n.attr]
            case ast.Subscript(): return ["sub", self(n.value), self(n.slice)]
            case ast.Slice(): return ["slice", self.opt(n.lower), self.opt(n.upper), self.opt(n.step)]
            case ast.Tuple(): return ["tup", self.seq(n.elts)]
            case ast.List(): return ["lst", self.seq(n.elts)]
            case ast.Dict(): return ["dict", ["seq"] + [["kv", self(k), self(v)] for k, v in zip(n.keys, n.values)]]
            case ast.Call():
                args = [self(a) for a in n.args] + [["kwarg", k.arg, self(k.value)] for k in n.keywords]
                return ["call", self(n.func), ["seq"] + args]
            case ast.Lambda(): return ["lam", self.params(n.args), self(n.body)]
            case ast.ListComp():
                need(len(n.generators) == 1 and not n.generators[0].ifs, "comprehension")
                return ["comp", self(n.elt), self(n.generators[0].target), self(n.generators[0].iter)]
            case ast.Assign():
                need(len(n.targets) == 1, "chained assignment")
                return ["assign", self(n.targets[0]), self(n.value)]
            case ast.AnnAssign(): return ["annot", self(n.target), self(n.annotation), self.opt(n.value)]
            case ast.AugAssign(): return ["aug", BIN[type(n.op)], self(n.target), self(n.value)]
            case ast.Expr(): return ["expr", self(n.value)]
            case ast.Return(): return ["ret", ["none"] if n.value is None else self(n.value)]
            case ast.Raise(): return ["raise", self(n.exc)]
            case ast.Assert(): return ["assert", self(n.test), self.opt(n.msg)]
            case ast.Pass(): return ["pass"]
            case ast.If(): return ["ifs", self(n.test), self.seq(n.body), self.seq(n.orelse)]
            case ast.For():
                need(not n.orelse, "for else")
                return ["fors", self(n.target), self(n.iter), self.seq(n.body)]
            case ast.FunctionDef():
                return self.deco(n, ["fn", n.name, self.params(n.args), self.opt(n.returns), self.seq(n.body)])
            case ast.ClassDef():
                bases = [self(b) for b in n.bases] + [["kwarg", k.arg, self(k.value)] for k in n.keywords]
                return self.deco(n, ["cls", n.name, ["seq"] + bases, self.seq(n.body)])
            case ast.Import():
                need(len(n.names) == 1, "import list")
                return ["imp", n.names[0].name.split(".")[::-1], n.names[0].asname]
            case ast.ImportFrom():
                return ["impFrom", n.module.split(".")[::-1], ["seq"] + [["impName", a.name, a.asname] for a in n.names]]
        raise Failure(f"no Lean form for {type(n).__name__}")

    def deco(self, n, out):
        for d in reversed(n.decorator_list):
            out = ["deco", self(d), out]
        return out


def tree(text):
    # A method is indented, so put it back in a class and take the body.
    if text.startswith(" "):
        text = "class C:\n" + text
        return ["seq"] + [Trees(text)(n) for n in ast.parse(text).body[0].body]
    return Trees(text)(ast.parse(text))


# ---------------------------------------------------------------- exact stand-ins for the libraries

NAN, BAD = "nan", "bad"  # `bad` marks a value that is not modelled, such as x / 0.
# The functions that Lean leaves abstract. Any choice will do, and `Driver` below makes the same one.
REAL = NS(sigmoid=lambda x: F(1, 2) + x / (2 + 2 * abs(x)), tanh=lambda x: x / (1 + abs(x)), log=lambda x: x - 1 / x,
          sqrt=lambda x: x / (1 + x), pi=F(22, 7), rpow=lambda x, y: x / (1 + abs(y)) + y,
          norm=lambda v: sum(map(abs, v), F(0)), std=lambda v: max(v) - min(v) if v else F(0))


def num(x):
    return F(int(x)) if isinstance(x, bool) else x


def strict(f, nan=NAN):
    def g(*xs):
        xs = [num(x) for x in xs]
        return BAD if BAD in xs else nan if NAN in xs else f(*xs)
    return g


def boolean(f):
    return lambda *xs: f(*xs) if all(isinstance(x, bool) for x in xs) else BAD


def pow_(x, y):
    if y.denominator == 1 and y >= 0:
        return x ** int(y)
    return REAL.rpow(x, y) if x > 0 else BAD


OPS = {"add": strict(lambda a, b: a + b), "sub": strict(lambda a, b: a - b), "mul": strict(lambda a, b: a * b),
       "div": strict(lambda a, b: F(a) / b if b else BAD), "pow": strict(pow_), "max": strict(max), "min": strict(min),
       "lt": strict(lambda a, b: a < b, False), "le": strict(lambda a, b: a <= b, False),
       "gt": strict(lambda a, b: a > b, False), "ge": strict(lambda a, b: a >= b, False),
       "eq": strict(lambda a, b: a == b, False), "ne": strict(lambda a, b: a != b, True),
       "and": boolean(lambda a, b: a and b), "or": boolean(lambda a, b: a or b), "not": boolean(lambda a: not a),
       "neg": strict(lambda a: -a), "num": num, "isnan": lambda x: BAD if x == BAD else x == NAN,
       "sel": lambda c, x, y: BAD if not isinstance(c, bool) else x if c else y}


def shape(x):
    return x.shape if isinstance(x, Arr) else ()


def each(f, *xs):
    """Broadcast like NumPy."""
    rank = max(len(shape(x)) for x in xs)
    shapes = [(1,) * (rank - len(shape(x))) + shape(x) for x in xs]
    out = []
    for dims in zip(*shapes):
        big = [d for d in dims if d != 1]
        if len(set(big)) > 1:
            raise ValueError("shapes do not broadcast")
        out.append(big[0] if big else 1)

    def at(x, s, ix):
        if not isinstance(x, Arr):
            return x
        return x[tuple(0 if d == 1 else i for d, i in zip(s, ix))[rank - len(x.shape):]]
    cells = [f(*(at(x, s, ix) for x, s in zip(xs, shapes))) for ix in itertools.product(*map(range, out))]
    return Arr(out, cells) if any(isinstance(x, Arr) for x in xs) else cells[0]


def method(name, swap=False):
    f = OPS[name]
    return lambda self, *o: each(f, *((*o, self) if swap else (self, *o)))


class Arr:
    """An array with exact elements, also used for pandas columns."""
    __hash__ = None

    def __init__(self, dims, cells):
        self.shape, self.cells = tuple(dims), list(cells)

    def __getitem__(self, ix):
        ix = ix if isinstance(ix, tuple) else (ix,)
        if all(type(i) is int for i in ix) and len(ix) == len(self.shape):
            k = 0
            for i, d in zip(ix, self.shape):
                if not 0 <= i < d:
                    raise IndexError(i)
                k = k * d + i
            return self.cells[k]
        used = sum(1 for i in ix if i is not None and i is not ...)
        if ... in [i for i in ix if i is None or i is ...]:
            k = next(j for j, i in enumerate(ix) if i is ...)
            ix = ix[:k] + (slice(None),) * (len(self.shape) - used) + ix[k + 1:]
        else:
            ix += (slice(None),) * (len(self.shape) - used)
        dims, axes = [], iter(self.shape)
        for i in ix:
            if i is None:
                dims.append(1)
            elif isinstance(i, slice):
                need(i == slice(None), "slice")
                dims.append(next(axes))
            else:
                next(axes)
        cells = []
        for p in itertools.product(*map(range, dims)):
            q = iter(p)
            full = [next(q) if i is None or isinstance(i, slice) else int(i) for i in ix]
            cells.append(self[tuple(v for v, i in zip(full, ix) if i is not None)])
        return Arr(dims, cells)

    def __iter__(self):
        return iter(self.cells) if len(self.shape) == 1 else (self[i] for i in range(self.shape[0]))

    def __len__(self):
        return self.shape[0]

    def last(self, f):
        d = self.shape[-1]
        return Arr(self.shape[:-1] + (1,), [f(self.cells[k:k + d]) for k in range(0, len(self.cells), d)] if d else [])

    def __matmul__(self, o):
        (n, k), (l, m) = self.shape, o.shape
        if k != l:
            raise ValueError("shapes do not match")
        return Arr((n, m), [sum((self[i, a] * o[a, j] for a in range(k)), F(0)) for i in range(n) for j in range(m)])

    def t(self):
        n, m = self.shape
        return Arr((m, n), [self[i, j] for j in range(m) for i in range(n)])

    def dim(self):
        return len(self.shape)

    def axis(self, d, keepdim):
        need(keepdim and d in (-1, len(self.shape) - 1), "axis")

    def norm(self, dim, keepdim=False):
        self.axis(dim, keepdim)
        return self.last(REAL.norm)

    def mean(self, dim, keepdim=False):
        self.axis(dim, keepdim)
        return self.last(lambda v: sum(v, F(0)) / len(v))

    def std(self, dim, keepdim=False):
        self.axis(dim, keepdim)
        return self.last(REAL.std)

    def astype(self, _):
        return each(num, self)

    def clip(self, *, min):
        return each(OPS["max"], self, min)

    def to_numpy(self):
        return self


for py, op in {"add": "add", "sub": "sub", "mul": "mul", "and": "and", "or": "or"}.items():
    setattr(Arr, f"__{py}__", method(op))
    setattr(Arr, f"__r{py}__", method(op, True))
for op in ("lt", "le", "gt", "ge", "eq", "ne", "neg"):
    setattr(Arr, f"__{op}__", method(op))
Arr.__invert__ = method("not")


def divide(a, b):
    if isinstance(a, Arr) or isinstance(b, Arr):
        return each(OPS["div"], a, b)
    return F(a) / F(b)  # raises ZeroDivisionError as Python does


class Frame:
    """A pandas table. `size` counts cells."""

    def __init__(self, rows, columns):
        self.columns, self.rows = list(columns), [list(r) for r in rows]

    @property
    def size(self):
        return len(self.columns) * len(self.rows)

    def __getitem__(self, k):
        if isinstance(k, str):
            return Arr((len(self.rows),), [r[self.columns.index(k)] for r in self.rows])
        return Frame([r for r, keep in zip(self.rows, k.cells, strict=True) if keep], self.columns)

    def __setitem__(self, k, col):
        if len(col) != len(self.rows):
            raise ValueError("length")
        need(k not in self.columns, "column exists")
        self.columns.append(k)
        for r, x in zip(self.rows, col):
            r.append(x)


def confusion_matrix(truth, guess):
    need(len(truth), "scikit-learn versions differ on empty input")
    labels = sorted({*truth, *guess})
    return [[sum(1 for a, b in zip(truth, guess, strict=True) if (a, b) == (t, g)) for g in labels] for t in labels]


class IsotonicRegression:
    """Pool adjacent violators, then interpolate, with values cut to [0, 1] and inputs to the fitted range."""

    def __init__(self, *, y_min, y_max, increasing, out_of_bounds):
        need((y_min, y_max, increasing, out_of_bounds) == (0, 1, True, "clip"), "isotonic options")

    def fit(self, X, y):
        if len(X) == 0 or len(X) != len(y):
            raise ValueError("no samples")
        self.X, self.y = X, y
        return self

    def knots(self):
        xs = sorted(set(self.X))
        blocks = []
        for x in xs:
            ys = [b for a, b in zip(self.X, self.y) if a == x]
            blocks.append([sum(ys, F(0)), len(ys), 1])
            while len(blocks) > 1 and blocks[-2][0] * blocks[-1][1] >= blocks[-1][0] * blocks[-2][1]:
                last = blocks.pop()
                blocks[-1] = [a + b for a, b in zip(blocks[-1], last)]
        return xs, [min(F(1), max(F(0), F(s) / n)) for s, n, k in blocks for _ in range(k)]

    def predict(self, ts):
        xs, ys = self.knots()

        def at(t):
            t = min(max(t, xs[0]), xs[-1])
            k = max(i for i, x in enumerate(xs) if x <= t)
            return ys[k] if xs[k] == t else ys[k] + (ys[k + 1] - ys[k]) * (t - xs[k]) / (xs[k + 1] - xs[k])
        return Arr((len(ts),), [at(t) for t in ts])


def concatenate(axis):
    need(axis == 1, "axis")

    def join(xs):
        rows = {x.shape[0] for x in xs}
        if len(rows) != 1:
            raise ValueError("rows")
        return Arr((*rows, sum(x.shape[1] for x in xs)), [x[i, j] for i in range(*rows) for x in xs for j in range(x.shape[1])])
    return join


def real(f, ok=lambda x: True):
    g = strict(lambda x: f(x) if ok(x) else BAD)
    return lambda x: each(g, x)


FLOAT32 = object()


def cast(x, t):
    need(t is FLOAT32, "dtype")
    return each(num, x)


def two(op):
    return lambda x, y: each(OPS[op], x, y)


def column(xs):
    return Arr((len(xs),), xs)


def libraries(enums):
    jnp = NS(where=lambda c, x, y: each(OPS["sel"], c, x, y), maximum=two("max"), minimum=two("min"), power=two("pow"),
             isnan=lambda x: each(OPS["isnan"], x), asarray=asarray, float32=FLOAT32)
    module = type("Module", (), {})
    return {
        "logging": NS(getLogger=lambda name: None),
        "numpy": NS(sort=lambda x: column(sorted(x)), array=column),
        "pandas": NS(DataFrame=Frame),
        "sklearn.isotonic.IsotonicRegression": IsotonicRegression,
        "sklearn.metrics.confusion_matrix": confusion_matrix,
        "math": NS(sqrt=lambda x: REAL.sqrt(x), pi=REAL.pi),
        "torch": NS(nn=NS(Module=module), tanh=real(REAL.tanh), pow=two("pow")),
        "tensorflow.compat.v2": NS(math=NS(log=real(REAL.log, lambda x: x > 0), equal=two("eq")), cast=cast, float32=FLOAT32,
                                   keras=NS(layers=NS(Concatenate=concatenate))),
        "jax": NS(nn=NS(sigmoid=real(REAL.sigmoid)), Array=Arr),
        "jax.numpy": jnp,
        "xai_configlib.Config": type("Config", (), {}),
        "xai_configlib.configclass": dataclasses.dataclass,
        "xai_proto.recsys_pb2": NS(**{k: NS(**v) for k, v in enums.items()}),
    }


def asarray(x, dtype):
    return cast(Arr((), [x]), dtype)


class Exact(ast.NodeTransformer):
    """Exact fractions for float literals, and exact division."""

    def __init__(self, text):
        self.text = text

    def visit_Constant(self, n):
        if not isinstance(n.value, float):
            return n
        lit = ast.get_source_segment(self.text, n).replace("_", "")
        return ast.copy_location(ast.Call(ast.Name("_F", ast.Load()), [ast.Constant(lit)], []), n)

    def visit_BinOp(self, n):
        self.generic_visit(n)
        if not isinstance(n.op, ast.Div):
            return n
        return ast.copy_location(ast.Call(ast.Name("_div", ast.Load()), [n.left, n.right], []), n)


def run_source(texts, libs, fraction=F, div=divide):
    """Execute excerpts. An import binds a stand-in, or nothing if there is none."""
    env = {"_F": fraction, "_div": div, "__name__": "upstream"}
    for text in texts:
        if text.startswith(" "):
            text = "class Host:\n" + text
        module = ast.parse(text)
        for node in module.body:
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                for a in node.names:
                    full = a.name if isinstance(node, ast.Import) else f"{node.module}.{a.name}"
                    if full in libs:
                        env[a.asname or a.name] = libs[full]
        module.body = [n for n in module.body if not isinstance(n, (ast.Import, ast.ImportFrom))]
        code = ast.fix_missing_locations(Exact(text).visit(module))
        exec(compile(code, "<upstream>", "exec", dont_inherit=True), env)
    return env


# ---------------------------------------------------------------- cases

def cell(x):
    if isinstance(x, bool):
        return "T" if x else "F"
    return str(F(x)) if isinstance(x, (int, F)) else x


def show(x):
    """The JSON form that Driver prints."""
    if isinstance(x, Arr) and not x.shape:
        x = x.cells[0]
    if isinstance(x, (int, F, str)):
        return cell(x)
    if isinstance(x, Arr) and x.shape:
        return ["arr", list(x.shape), [cell(c) for c in x.cells]]
    if isinstance(x, Frame):
        return ["frame", x.columns, [[cell(c) for c in r] for r in x.rows]]
    if isinstance(x, (tuple, list)):
        return ["tup" if isinstance(x, tuple) else "list"] + [show(v) for v in x]
    return ["obj", type(x).__name__] + [[k, show(v)] for k, v in sorted(vars(x).items())]


def outcome(f):
    try:
        return show(f())
    except (ValueError, IndexError) as e:
        return ["exc", type(e).__name__]


WEIGHTS = ["favorite", "reply", "retweet", "click", "profileClick", "vqv", "share", "shareDm", "shareLink", "quot",
           "completion", "dwell", "notInterested", "report", "notDwelled", "minVideo"]
FIELDS = ["favorite_weight", "reply_weight", "retweet_weight", "click_weight", "profile_click_weight", "vqv_weight",
          "share_weight", "share_via_dm_weight", "share_via_copy_link_weight", "quote_weight", "completion_weight",
          "cont_dwell_time_weight", "not_interested_weight", "report_weight", "not_dwelled_weight", "min_video_duration_ms"]
OPTIONS = ["exponent", "powerOffset", "bias", "mult", "watch", "cap", "linear"]
ACTIONS = ["SERVER_TWEET_FAV", "SERVER_TWEET_REPLY", "SERVER_TWEET_RETWEET", "CLIENT_TWEET_CLICK", "CLIENT_TWEET_CLICK_PROFILE",
           "CLIENT_TWEET_VIDEO_QUALITY_VIEW", "CLIENT_TWEET_SHARE", "CLIENT_TWEET_CLICK_SEND_VIA_DIRECT_MESSAGE",
           "CLIENT_TWEET_SHARE_VIA_COPY_LINK", "SERVER_TWEET_QUOTE", "CLIENT_NOTIFICATION_SENT", "CLIENT_TWEET_NOT_INTERESTED_IN",
           "CLIENT_TWEET_REPORT", "CLIENT_TWEET_RECAP_NOT_DWELLED"]
ENUMS = {"ActionName": dict.fromkeys(ACTIONS, 0), "ContinuousActionName": {"DWELL_TIME": 0}}


def cases(rng):
    """(kind, group, JSON parameters, how to call the function)"""
    out = []

    def q(lo=-3, hi=3, d=(1, 2, 3, 4, 5)):
        b = rng.choice(d)
        return F(rng.randint(lo * b, hi * b), b)

    def add(kind, group, call, **params):
        out.append((kind, group, params, call))

    def text(xs):
        return [cell(x) for x in xs]

    def table(rows):
        return Frame([[p, y] for p, y in rows], ["pred", "label"])

    unit = [F(k, 8) for k in range(9)]
    for i in range(60):
        # Scores that often sit on a threshold, repeated scores, labels other than 0 and 1, and empty tables.
        rows = [(rng.choice(unit[1:-1] if i % 3 else unit), rng.choice([F(0), F(1)] if i % 5 else [F(0), F(1), F(2)]))
                for _ in range(rng.choice([0, 1, 2, 4, 7]))]
        ts = [unit[0] - 1, *rng.sample(unit, rng.randint(1, 5)), unit[-1] + 1] if i % 4 else rng.sample(unit, rng.randint(0, 4))
        if i % 2:
            ts = sorted(ts)
        s, lo, hi = rng.choice(unit), rng.choice(unit), rng.choice(unit)
        base = {"rows": text(x for r in rows for x in r), "ts": text(ts)}
        # default arguments bind this round's values
        add("interval", "calibration", lambda m, s=s, ts=ts: m["get_interval"](s, column(ts)), **base, s=cell(s))
        add("ratio", "calibration", lambda m, lo=lo, hi=hi, rows=rows: m["pos_ratio_at_threshold"](lo, hi, table(rows)), **base, lo=cell(lo), hi=cell(hi))
        add("target", "calibration", lambda m, s=s, rows=rows, ts=ts: m["pos_ratio_for_score"](s, table(rows), column(ts)), **base, s=cell(s))
        add("metrics", "calibration", lambda m, rows=rows, ts=ts: m["Metrics"](table(rows), column(ts)), **base)
        if rows:
            add("at", "calibration", lambda m, s=s, rows=rows, ts=ts: m["Metrics"](table(rows), column(ts)).at_threshold(s), **base, s=cell(s))
        if rows:
            add("all", "calibration", lambda m, rows=rows, ts=ts: m["Metrics"](table(rows), column(ts)).at_all_thresholds(), **base)
        add("fit", "calibration", lambda m, rows=rows, ts=ts: m["fit_isotonic_regression"](table(rows), column(ts)), **base)
        add("calibrate", "calibration", lambda m, rows=rows, ts=ts: m["calibrate_scores"](table(rows), column(ts)), **base)
    for _ in range(20):
        a, x, n = q(), q(), rng.randint(0, 9)
        add("avg", "avg", lambda m, a=a, x=x, n=n: m["get_avg"](a, x, n), a=cell(a), x=cell(x), n=n)
        dims = [rng.randint(1, 3) for _ in range(rng.randint(1, 3))]
        xs = [q() for _ in range(eval("*".join(map(str, dims))))]
        add("gelu", "modules", lambda m, dims=dims, xs=xs: m["GeLU"]().forward(Arr(dims, xs)), dims=dims, xs=text(xs))
        n, d = rng.randint(1, 3), rng.randint(1, 4)
        xs, a, b, eps = [q() for _ in range(n * d)], [q() for _ in range(d)], [q() for _ in range(d)], F(1, rng.randint(1, 50))

        def norm(m, n=n, d=d, xs=xs, a=a, b=b, eps=eps):
            layer = object.__new__(m["LayerNorm"])
            layer.a_2, layer.b_2, layer.eps = column(a), column(b), eps
            return layer.forward(Arr((n, d), xs))
        add("norm", "modules", norm, n=n, d=d, xs=text(xs), a=text(a), b=text(b), eps=cell(eps))
        r, s = rng.randint(1, 3), rng.randint(1, 3)
        xs = [q() or F(1) for _ in range(r * d)]
        ys = [q() or F(1) for _ in range(s * d)]
        c = q()
        add("logits", "logits", lambda m, r=r, s=s, d=d, xs=xs, ys=ys, c=c: m["create_logits"](Arr((r, d), xs), Arr((s, d), ys), c),
            r=r, s=s, d=d, xs=text(xs), ys=text(ys), c=cell(c))
        # -1 is the sentinel for a missing score
        scores = [[rng.choice([None, F(-1), q(0, 1)]) for _ in range(3)] for _ in range(n)]
        followers = [rng.choice([0, 1, rng.randint(2, 10 ** 6)]) for _ in range(n)]
        xs = [q() for _ in range(n * d)]

        def features(m, n=n, d=d, xs=xs, scores=scores, followers=followers):
            col = [Arr((n, 1), [F(-1) if s[k] is None else s[k] for s in scores]) for k in range(3)]
            health = "source_user.hss.user_health_scores."
            media = object()
            given = {"media.mediaunderstanding.media_embeddings.twitter_clip_as_tensor": media,
                     health + "agatha_calibrated_nsfw_score": col[0], health + "nsfw_text_user_score": col[1],
                     health + "nsfw_consumer_follower_score": col[2],
                     "source_user.core.socialgraph_counts.followed_by_count": Arr((n, 1), map(F, followers))}
            net = {media: Arr((n, d), xs)}
            return m["Host"]._get_final_feature_tensor(NS(_clip_model=lambda x: net[x]), given)
        add("features", "nsfw", features, n=n, d=d, xs=text(xs), scores=[["-" if x is None else cell(x) for x in s] for s in scores],
            followers=followers)
        v = rng.choice([None, [rng.choice([None, q()]) for _ in range(n)]])
        dflt = q()
        add("row", "page", lambda m, v=v, dflt=dflt: m["_row_or_default"](maybe(v), dflt), n=n, v=v and [NAN if x is None else cell(x) for x in v],
            d=cell(dflt))
    out += [page_case(rng, q, i) for i in range(48)]
    return out


def maybe(v):
    return v if v is None else column([NAN if x is None else x for x in v])


def page_case(rng, q, i):
    B, K, A, D = rng.randint(1, 3), rng.randint(1, 3), 15, rng.randint(1, 3)
    numbers = rng.sample(range(A), len(ACTIONS))
    enums = {"ActionName": dict(zip(ACTIONS, numbers)), "ContinuousActionName": {"DWELL_TIME": rng.randrange(D)}}
    weights = [q(0, 5) for _ in range(12)] + [q(-9, 0), q(-9, 0), q(-2, 2), rng.choice([F(0), F(10000), F(15000)])]
    offset = F(1, rng.choice([1, 10, 1000]))
    logit = [q() for _ in range(B * K * A)]
    cont = [q(-1, 9) for _ in range(B * K * D)]
    dur = [rng.choice([F(0), F(10000), F(10001), F(30000), F(30001), F(90000)]) for _ in range(B * K)]

    def entry(x):
        return None if rng.random() < .3 else x
    request = None if i % 3 == 0 else [entry(q(-2, 3)) for _ in range(B * 16)]
    pick = {"exponent": lambda: rng.choice([F(0), F(1), F(2), F(1, 2), F(-1)]), "powerOffset": lambda: q(-1, 1), "bias": lambda: q(-3, 2),
            "mult": lambda: rng.choice([F(0), F(1, 2), F(1)]), "watch": lambda: q(-1, 2), "cap": lambda: rng.choice([F(-1), F(0), F(5), F(20)]),
            "linear": lambda: q(-1, 1)}
    options = {k: None if rng.random() < .25 else [entry(pick[k]()) for _ in range(B)] for k in OPTIONS}
    if i % 2:
        options["mult"] = [F(1)] * B
    if i % 8 == 0:  # The weights cancel, so the total is zero.
        request, weights = None, [F(0)] * 15 + [F(0)]
        weights[0], options["mult"] = q(1, 3), None
        weights[12] = weights[0]

    def call(m):
        cfg = m["PageServeScoreConfig"](**dict(zip(FIELDS, weights)), negative_offset=offset)
        opt = [maybe(options[k]) for k in OPTIONS]
        req = None if request is None else Arr((B, 16), [NAN if x is None else x for x in request])
        return m["page_serve_weighted_score"](cfg, Arr((B, K, A), logit), Arr((B, K, D), cont), Arr((B, K), dur), req, *opt)

    def nans(v):
        return None if v is None else [NAN if x is None else cell(x) for x in v]
    params = {"B": B, "K": K, "A": A, "D": D, "w": dict(zip(WEIGHTS, map(cell, weights))), "offset": cell(offset),
              "logit": list(map(cell, logit)), "cont": list(map(cell, cont)), "dur": list(map(cell, dur)),
              "request": nans(request), "options": {k: nans(v) for k, v in options.items()}, "enums": enums}
    return ("page", "page", params, call)


# ---------------------------------------------------------------- Lean side

DRIVER = r'''
import PythonBridge
open Lean PythonBridge MediaModels

def bad! [Inhabited α] (s : String) : α := panic! s
def rat (s : String) : Rat := match s.splitOn "/" with
  | [a, b] => (a.toInt! : Rat) / (b.toNat! : Rat)
  | [a] => a.toInt!
  | _ => bad! s
def cellOf : E → String
  | .q r => if r.den = 1 then s!"{r.num}" else s!"{r.num}/{r.den}"
  | .b true => "T" | .b false => "F" | .nan => "nan" | .bad => "bad"
def ixs : List Nat → List (List Nat)
  | [] => [[]]
  | d :: s => (List.range d).flatMap fun i => (ixs s).map (i :: ·)
partial def out : Val → Json
  | .e x => .str (cellOf x)
  | .vec xs => .arr #["arr", toJson [xs.length], toJson (xs.map cellOf)]
  | .tens s f => .arr #["arr", toJson s, toJson ((ixs s).map fun i => cellOf (f i))]
  | .frame c r => .arr #["frame", toJson c, toJson (r.map (·.map cellOf))]
  | .tup xs => .arr (#[Json.str "tup"] ++ (xs.map out).toArray)
  | .list xs => .arr (#[Json.str "list"] ++ (xs.map out).toArray)
  | .obj c fs => .arr (#[Json.str "obj", Json.str c] ++ (fs.toArray.qsort fun a b => a.1 < b.1).map fun (k, v) => Json.arr #[Json.str k, out v])
  | _ => "unprintable"
def result : M Val → Json
  | .ok v => out v
  | .error (.exc k) => .arr #["exc", .str k]
  | .error .stuck => "stuck"

partial def tree (e : Py) : Json :=
  let j (xs : List Json) : Json := .arr xs.toArray
  match e with
  | .nil | .cons .. => .arr (#[Json.str "seq"] ++ (e.toList.map tree).toArray)
  | .int n => j ["int", toString n]
  | .flt m x => j ["flt", cellOf (.q ((m : Rat) / ((10 ^ x : Nat) : Rat)))]
  | .str s => j ["str", s]
  | .none => j ["none"] | .bool b => j ["bool", b] | .ell => j ["ell"] | .pass => j ["pass"] | .star => j ["star"]
  | .name x => j ["name", x]
  | .un o a => j ["un", o, tree a]
  | .bin o a b => j ["bin", o, tree a, tree b]
  | .cmp o a b => j ["cmp", o, tree a, tree b]
  | .and a b => j ["and", tree a, tree b]
  | .or a b => j ["or", tree a, tree b]
  | .ite c a b => j ["ite", tree c, tree a, tree b]
  | .attr a f => j ["attr", tree a, f]
  | .sub a i => j ["sub", tree a, tree i]
  | .slice a b c => j ["slice", tree a, tree b, tree c]
  | .tup es => j ["tup", tree es]
  | .lst es => j ["lst", tree es]
  | .dict es => j ["dict", tree es]
  | .kv a b => j ["kv", tree a, tree b]
  | .call f a => j ["call", tree f, tree a]
  | .kwarg x e => j ["kwarg", x, tree e]
  | .lam p b => j ["lam", tree p, tree b]
  | .comp a x b => j ["comp", tree a, tree x, tree b]
  | .assign t e => j ["assign", tree t, tree e]
  | .annot t y e => j ["annot", tree t, tree y, tree e]
  | .aug o t e => j ["aug", o, tree t, tree e]
  | .expr e => j ["expr", tree e]
  | .ret e => j ["ret", tree e]
  | .raise e => j ["raise", tree e]
  | .assert c m => j ["assert", tree c, tree m]
  | .ifs c a b => j ["ifs", tree c, tree a, tree b]
  | .fors x i b => j ["fors", tree x, tree i, tree b]
  | .fn f p r b => j ["fn", f, tree p, tree r, tree b]
  | .param x t d => j ["param", x, tree t, tree d]
  | .cls c b s => j ["cls", c, tree b, tree s]
  | .deco e i => j ["deco", tree e, tree i]
  | .imp p a => j ["imp", toJson p, toJson a]
  | .impFrom p n => j ["impFrom", toJson p, tree n]
  | .impName x a => j ["impName", x, toJson a]

def field (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD (bad! k)
def nat (j : Json) (k : String) : Nat := (field j k).getNat?.toOption.getD (bad! k)
def ratOf (j : Json) : Rat := rat (j.getStr?.toOption.getD (bad! "number"))
def num (j : Json) (k : String) : Rat := ratOf (field j k)
def arr (j : Json) (k : String) : Array Json := (field j k).getArr?.toOption.getD (bad! k)
def nums (j : Json) (k : String) : Array Rat := (arr j k).map ratOf
def maybe (x : Json) : Option Rat := if x == .str "nan" || x == .str "-" then none else some (ratOf x)
def opts (j : Json) (k : String) : Option (Array (Option Rat)) := match field j k with
  | .null => none
  | x => some ((x.getArr?.toOption.getD (bad! k)).map maybe)
def pairs : List Rat → List (Rat × Rat)
  | a :: b :: r => (a, b) :: pairs r
  | _ => []

/-- The same choices as `REAL`. -/
def lib (en : String → String → Nat) : Lib where
  sigmoid x := 1/2 + x / (2 + 2 * x.abs)
  tanh x := x / (1 + x.abs)
  log x := x - 1 / x
  sqrt x := x / (1 + x)
  pi := 22/7
  rpow x y := x / (1 + y.abs) + y
  norm v := (v.map Rat.abs).sum
  std v := match v with
    | [] => 0
    | x :: r => r.foldl max x - r.foldl min x
  enum := en
  isotonic := Calibration.isotonicModel

/-- Evaluate the source, then the right-hand side of the theorem about it. -/
def answer (mods : List Py) (kind : String) (j : Json) : Json :=
  let L := lib fun e m => if kind == "page" then nat (field (field j "enums") e) m else 0
  let run (f : Val) (xs : List Val) (ext : Extern := noExtern) := result (apply { mod := mods, lib := L, extern := ext } 200 f xs [])
  let both (a : Json) (b : M Val) : Json := .arr #[a, result b]
  let d := pairs (nums j "rows").toList
  let ts := (nums j "ts").toList
  let T := Calibration.table d
  let C := Calibration.col ts
  let S := Calibration.samples d
  let q (k : String) : Val := .e (.q (num j k))
  let grid (k : String) (w : Nat) : Nat → Nat → Rat := let a := nums j k; fun r c => a[r * w + c]!
  match kind with
  | "interval" => both (run (.glob "get_interval") [q "s", C]) (match getInterval (num j "s") ts with
      | some p => .ok (.tup [.e (.q p.1), .e (.q p.2)]) | none => exc "ValueError")
  | "ratio" => both (run (.glob "pos_ratio_at_threshold") [q "lo", q "hi", T]) (.ok (.e (.q (posRatio (num j "lo") (num j "hi") S))))
  | "target" => both (run (.glob "pos_ratio_for_score") [q "s", T, C]) (match target S ts (num j "s") with
      | some y => .ok (.e (.q y)) | none => exc "ValueError")
  | "metrics" => both (run (.cls "Metrics") [T, C]) (.ok (Calibration.metrics d ts))
  | "at" => both (run (.bound (Calibration.metrics d ts) "at_threshold") [q "s"]) (match atThreshold S (num j "s") with
      | some r => .ok (Calibration.rowV r) | none => exc "IndexError")
  | "all" => both (run (.bound (Calibration.metrics d ts) "at_all_thresholds") []) (match ts.mapM (atThreshold S) with
      | some rs => .ok (.list (rs.map Calibration.rowV)) | none => exc "IndexError")
  | "fit" => both (run (.glob "fit_isotonic_regression") [T, C])
      (match (if d = [] then none else (Calibration.sorted (d.map (·.1))).mapM (target S ts)) with
      | some ys => .ok (Calibration.fit (Calibration.sorted (d.map (·.1))) ys) | none => exc "ValueError")
  | "calibrate" => .arr #[run (.glob "calibrate_scores") [T, C], match (calibrate S ts).map Calibration.tableOf with
      | some v => out v | none => "raises"]
  | "avg" => both (run (.glob "get_avg") [q "a", q "x", .e (.q (nat j "n" : Rat))]) (.ok (.e (.q (getAvg (num j "a") (num j "x") (nat j "n")))))
  | "gelu" =>
    let s := (arr j "dims").toList.map fun x => x.getNat?.toOption.getD 0
    let a := nums j "xs"
    let f (ix : List Nat) : Rat := a[(s.zip ix).foldl (fun k p => k * p.1 + p.2) 0]!
    both (run (.bound (.obj "GeLU" []) "forward") [.arr s fun i => .q (f i)])
      (.ok (.arr s fun i => .q (MediaModels.gelu L.tanh (L.sqrt (2 / L.pi)) (f i))))
  | "norm" =>
    let (n, w, a, b) := (nat j "n", nat j "d", nums j "a", nums j "b")
    let f := grid "xs" w
    both (run (.bound (.obj "LayerNorm" [("eps", q "eps"), ("b_2", line w fun k => .q b[k]!), ("a_2", line w fun k => .q a[k]!)])
        "forward") [mat n w fun i k => .q (f i k)])
      (.ok (mat n w fun i k => .q (a[k]! * (layerNorm (L.std (Clip.rowOf w f i)) (num j "eps") (Clip.rowOf w f i)).getD k 0 + b[k]!)))
  | "logits" =>
    let (r, s, w) := (nat j "r", nat j "s", nat j "d")
    let (f, g) := (grid "xs" w, grid "ys" w)
    both (run (.glob "create_logits") [mat r w fun i k => .q (f i k), mat s w fun i k => .q (g i k), q "c"])
      (.ok (.tup [mat r s fun i k => .q (Clip.logit L (num j "c") w f g i k), mat s r fun k i => .q (Clip.logit L (num j "c") w f g i k)]))
  | "features" =>
    let (n, w) := (nat j "n", nat j "d")
    let f := grid "xs" w
    let sc := (arr j "scores").map fun r => (r.getArr?.toOption.getD #[]).map maybe
    let fo := (arr j "followers").map fun x => x.getNat?.toOption.getD 0
    let a (i : Nat) : Account := { agatha := sc[i]![0]!, text := sc[i]![1]!, consumer := sc[i]![2]!, followers := fo[i]! }
    let m := mat n w fun i k => .q (f i k)
    both (run (.glob "_get_final_feature_tensor") [Features.self_, Features.features (.str "media") n a]
        fun p xs => match p, xs with | ["_clip_model"], [.str "media"] => some m | _, _ => none)
      (.ok (mat n (w+7) fun i k => .q ((finalFeatures L.log ((List.range w).map (f i)) (a i)).getD k 0)))
  | "row" =>
    let n := nat j "n"
    let v := (opts j "v").map fun a i => a[i]!
    both (run (.glob "_row_or_default") [Page.optV n v, q "d"]) (.ok (par n (Page.rowP v (num j "d"))))
  | "page" =>
    let (B, K, A, D) := (nat j "B", nat j "K", nat j "A", nat j "D")
    let (lo, co, du) := (nums j "logit", nums j "cont", nums j "dur")
    let w := field j "w"
    let o (k : String) : Option (Nat → Option Rat) := (opts (field j "options") k).map fun a i => a[i]!
    let c : Page.Call := {
      L, B, K, A, D, offset := num j "offset",
      w := {
        favorite := num w "favorite", reply := num w "reply", retweet := num w "retweet", click := num w "click",
        profileClick := num w "profileClick", vqv := num w "vqv", share := num w "share", shareDm := num w "shareDm",
        shareLink := num w "shareLink", quot := num w "quot", completion := num w "completion", dwell := num w "dwell",
        notInterested := num w "notInterested", report := num w "report", notDwelled := num w "notDwelled", minVideo := num w "minVideo" },
      logit := fun i k a => lo[(i * K + k) * A + a]!, cont := fun i k a => co[(i * K + k) * D + a]!, dur := fun i k => du[i * K + k]!,
      request := (opts j "request").map fun a i k => a[i * 16 + k]!, exponent := o "exponent", powerOffset := o "powerOffset",
      bias := o "bias", mult := o "mult", watch := o "watch", cap := o "cap", linear := o "linear" }
    both (run (.glob "page_serve_weighted_score") (Page.args c))
      (.ok (mat B K fun i k => .q (Page.score c.L.rpow (Page.weights c i) (Page.post c i k) (Page.options c i) c.offset)))
  | k => bad! k

def main (args : List String) : IO Unit := do
  let .ok j := Json.parse (← IO.FS.readFile args.head!) | throw <| IO.userError "input"
  for t in arr j "trees" do
    IO.println <| (match parseModule (t.getStr?.toOption.getD "") with | some e => tree e | none => .null).compress
  let some mods := (arr j "texts").toList.mapM fun t => t.getStr?.toOption | throw <| IO.userError "texts"
  if mods.isEmpty then return
  match load mods with
  | none => throw <| IO.userError "outside the fragment"
  | some m => for c in arr j "cases" do
      IO.println (answer m ((field c "kind").getStr?.toOption.getD "") (Json.mergeObj (Json.mkObj [("rows", .arr #[]), ("ts", .arr #[])]) c)).compress
'''


def lean(args, cwd, path):
    r = subprocess.run(["lean", *map(str, args)], cwd=cwd, env=os.environ | {"LEAN_PATH": str(path)}, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    need(r.returncode == 0 and "PANIC" not in r.stdout, r.stdout[-3000:])
    return r.stdout


def build(tmp, pool):
    """Compile PythonBridge.lean and everything it imports into `tmp`, each module as soon as it can start."""
    deps, todo = {}, ["PythonBridge"]
    while todo:
        m = todo.pop()
        if m not in deps:
            head = (ROOT / f"{m.replace('.', '/')}.lean").read_text().split("/-!")[0]
            deps[m] = [d for d in re.findall(r"^import (\S+)", head, re.M) if (ROOT / f"{d.replace('.', '/')}.lean").exists()]
            todo += deps[m]
    done, running = set(), {}
    while len(done) < len(deps):
        for m in deps:
            if m not in done and m not in running and done.issuperset(deps[m]):
                out = tmp / f"{m.replace('.', '/')}.olean"
                out.parent.mkdir(exist_ok=True)
                running[m] = pool.submit(lean, ["-R", ROOT, "-DwarningAsError=true", "-o", out, ROOT / f"{m.replace('.', '/')}.lean"], ROOT, tmp)
        first = next(iter(running))
        ready = [m for m, f in running.items() if f.done()] or [first]
        for m in ready:
            running.pop(m).result()
            done.add(m)
    return len(done)


def ask(tmp, name, texts, group, trees=()):
    """Lean's answers for the cases of one group."""
    data = tmp / f"{name}.json"
    data.write_text(json.dumps({"texts": texts, "trees": list(trees), "cases": [{"kind": k, **p} for k, _, p, _ in group]}))
    return [json.loads(x) for x in lean(["--run", tmp / "Driver.lean", data], tmp, tmp).splitlines()]


def python_answers(texts, group):
    return [outcome(lambda: call(run_source(texts, libraries(params.get("enums", ENUMS))))) for _, _, params, call in group]


# ---------------------------------------------------------------- edits that must be noticed

EDITS = [  # file, before, after, group of cases to compare
    ("adult-content/calibration.py", '["pred"] >= from_threshold', '["pred"] > from_threshold', "calibration"),
    ("adult-content/calibration.py", "lambda i: i < score", "lambda i: i <= score", "calibration"),
    ("adult-content/calibration.py", "res = to_threshold if total == 0", "res = from_threshold if total == 0", "calibration"),
    ("clip/modules.py", "0.044715", "0.044716", "modules"),
    ("clip/modules.py", "/ (std + self.eps) + self.b_2", "/ (std + self.eps) - self.b_2", "modules"),
    ("clip/utils/model_utils.py", "x1 = x1 / x1.norm(dim=-1, keepdim=True)", "x1 = x1 * x1.norm(dim=-1, keepdim=True)", "logits"),
    ("clip/utils/train_utils.py", "/ (n + 1)", "/ (n + 2)", "avg"),
    (NSFW, "+ 10.0", "+ 11.0", "nsfw"),
    (NSFW, "tf.math.equal(user_text_score, -1.0)", "tf.math.equal(user_text_score, 1.0)", "nsfw"),
    (PAGE, "            raw < 0.0,\n", "            raw > 0.0,\n", "page"),
    (PAGE, "return jnp.where(jnp.isnan(x), default, x)", "return jnp.where(jnp.isnan(x), x, default)", "page"),
    (PAGE, "COMPLETION_MIN_VIDEO_DURATION_MS = 30_000.0", "COMPLETION_MIN_VIDEO_DURATION_MS = 30_001.0", "page"),
    (PAGE, '    "favorite_weight",\n    "reply_weight",\n', '    "reply_weight",\n    "favorite_weight",\n', "page"),
]
REFUSED = ["x = {1, 2}\n", "x = f\"{y}\"\n", "while True:\n    pass\n", "try:\n    x = 1\nexcept ValueError:\n    x = 2\n",
           "with y:\n    x = 1\n", "def f(x):\n    global y\n    y = x\n", "x = 1\nx = 2\n", "x = y = 1\n", "def f(x):\n    return 1 < x < 3\n",
           "def f(*xs):\n    return xs\n", "def f(**xs):\n    return xs\n", "def f():\n    yield 1\n", "x = (y := 1)\n",
           "async def f():\n    return 1\n", "x = [i for i in y if i]\n", "def f(x):\n    del x\n", "x = 1 +\n"]


def edited(files, path, before, after):
    need(files[path].count(before) == 1, f"edit of {path} matches {files[path].count(before)} times: {before!r}")
    return files | {path: files[path].replace(before, after)}


def fails(f, *args):
    try:
        f(*args)
    except Failure:
        return True
    return False


def check_controls(files, embedded, tmp):
    for path, before, after, _ in EDITS:
        need(fails(check_text, edited(files, path, before, after), embedded), f"edit of {path} was not noticed: {before!r}")
    for name, path, what in SOURCES:
        text = excerpts(files)[name]
        k = len(text) // 2
        changed = embedded.replace(lean_string(text), lean_string(text[:k] + ("y" if text[k] == "x" else "x") + text[k + 1:]))
        need(changed != embedded and fails(check_text, files, changed), f"edit of embedded {name} was not noticed")
    need(fails(check_text, files, embedded + "\n"), "an added line in Text.lean was not noticed")
    for missing in PATHS:
        copy = tmp / "partial"
        for path in PATHS:
            (copy / path).parent.mkdir(parents=True, exist_ok=True)
            (copy / path).unlink(missing_ok=True)
            if path != missing:
                (copy / path).write_text(files[path])
        need(fails(read, copy), f"missing {missing} was not noticed")
    page = files[PAGE]
    for extra in ("\n\ndef _row_or_default(x, y):\n    return y\n", "\nif True:\n    jnp = None\n", "\n\ndef g():\n    global jnp\n    jnp = 1\n"):
        need(fails(lambda: (excerpts(f := files | {PAGE: page + extra}), check_context(f))), f"rebinding was not noticed: {extra!r}")


def main(up):
    files, embedded = read(up), TEXT.read_text()
    check_text(files, embedded)
    check_context(files)
    texts = excerpts(files)
    rng = random.Random(2024)
    todo = cases(rng)
    with TemporaryDirectory(prefix="python-bridge-") as t, ThreadPoolExecutor(4) as pool:
        tmp = Path(t)
        check_controls(files, embedded, tmp)
        modules = build(tmp, pool)
        (tmp / "Driver.lean").write_text(DRIVER)
        names = [n for n, _, _ in SOURCES]
        groups = {g: [c for c in todo if c[1] == g] for g in GROUPS}
        # In two parts, because the page cases take longest.
        jobs = [("trees", [], [], [texts[n] for n in names] + REFUSED)]
        for g, cs in groups.items():
            parts = 3 if g == "page" else 1
            jobs += [(f"{g}{k}", [texts[n] for n in GROUPS[g]], cs[k::parts], []) for k in range(parts)]
        answers = list(pool.map(lambda j: ask(tmp, *j), jobs))
        for name, got in zip(names, answers[0]):
            need(got == tree(texts[name]), f"syntax tree of {name} differs from CPython's")
        for text, got in zip(REFUSED, answers[0][len(names):], strict=True):
            need(got is None, f"parser accepted {text!r}")
        counts, base = {}, {}
        for (name, source, cs, _), got in zip(jobs[1:], answers[1:]):
            want = python_answers(source, cs)
            need(len(got) == len(want), f"{name}: {len(got)} answers for {len(want)} cases")
            base[name] = want
            for (kind, _, params, _), py, (ev, model) in zip(cs, want, got):
                need(py == ev, f"{kind}: CPython and the Lean evaluator differ\n{json.dumps(params)}\n  {py}\n  {ev}")
                model_ok = py[0] == "exc" if model == "raises" else py == model
                need(model_ok, f"{kind}: CPython and the Lean model differ\n{json.dumps(params)}\n  {py}\n  {model}")
                raised = isinstance(py, list) and py[0] == "exc"
                a, b = counts.get(kind, (0, 0))
                counts[kind] = (a + 1, b + raised)

        def control(k):
            path, before, after, g = EDITS[k]
            new = excerpts(edited(files, path, before, after))
            source, name = [new[n] for n in GROUPS[g]], f"{g}0"
            cs = groups[g][::3 if g == "page" else 1]
            want = python_answers(source, cs)
            need(want != base[name], f"edited code gave the same answers: {before!r}")
            got = [a for a, _ in ask(tmp, f"edit{k}", source, cs)]
            need(got == want, f"CPython and the evaluator differ on edited code: {after!r}")
        list(pool.map(control, range(len(EDITS))))
        config = run_source([texts[n] for n in GROUPS["page"]], libraries(ENUMS))["PageServeScoreConfig"]()
        need(list(map(cell, vars(config).values())) == list(map(cell, map(F, (
            "0.5 2 1 0.4 0.5 1 4 0 0 5 0 0.1 -500 -1000 -1.2 10000 0.001").split()))), "published defaults differ")
    need(all(n > r for n, r in counts.values()), f"a kind of case never returned: {counts}")
    print(f"{len(SOURCES)} excerpts of {len(PATHS)} files match upstream, and their syntax trees match CPython's")
    print(f"{modules} Lean modules compiled")
    print(f"{sum(n for n, _ in counts.values())} cases agree exactly: " + ", ".join(
        f"{k} {n}" + (f" ({r} raise)" if r else "") for k, (n, r) in counts.items()))
    print(f"controls: {len(EDITS)} source edits, {len(SOURCES)} embedded edits, {len(PATHS)} missing files and 3 rebindings noticed; "
          f"{len(REFUSED)} unsupported programs refused")


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--write"]
    if len(args) != 1:
        sys.exit("usage: python3 -B checks/PythonBridge.py UPSTREAM_ROOT")
    try:
        if "--write" in sys.argv:
            TEXT.write_text(generate(read(Path(args[0]))))
        else:
            main(Path(args[0]).resolve())
    except Failure as e:
        sys.exit(f"FAILED: {e}")
