#!/usr/bin/env python3
"""Check PartitionFilters.lean against an upstream checkout.

    python3 -B checks/PartitionFilters.py /path/to/x-algorithm [--text]

1. The 19 texts of PartitionFilterProof/Source.lean must equal the `impl Filter` blocks upstream byte for byte, each once in its file. The names and their order must be
   those of the filters that the constructor lists, without the three of EarlySelection.lean. The constructor's file must import each name from the file that the text comes
   from. Neither these files nor that of `PostCandidate` may have unsafe code or a cell. Altered copies must fail.
2. A copy in Python of the reader in PartitionFilterProof/Reader.lean reads the 19 texts and edited ones. The edits reorder or repeat posts, write to a post, put removed
   posts back, call an unknown function, or replace `run`. The reader must refuse each edited text, or read it and find that it need not keep a sublist. Upstream's
   filters that merge copies or move posts must be refused too.
3. Lean reads all these texts and must give what the copy gives, token by token. It runs those that were read, and must get the same lists.
4. Upstream's filters are compiled unmodified by checks/Filters.py, with its stand-ins for crates that are not published. On random posts, what a filter keeps must be some
   of the input in order, and the `Code` that was read must give the same two lists for some answers. Four edited filters are compiled as well, and each must break this.
   One more request must make `TopicIdsFilter` give its removed posts in another order than it got them. Nothing is claimed about that order.

`--text` stops after step 2, which needs neither Lean nor Rust. Otherwise lean and rustc must be on PATH. Work happens in a temporary folder.
The proofs are not compiled here. VerifyAll.py does that.
"""
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
from tempfile import TemporaryDirectory
import contextlib
import io
import os
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Filters

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "PartitionFilterProof/Source.lean"
PIPELINE = "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"
FILTER = "candidate-pipeline/filter.rs"
HOME = "home-mixer/filters/"
THREE = ["DropDuplicatesFilter", "OONRetweetReplyFilter", "RetweetDeduplicationFilter"]
HEAD = "impl Filter<ScoredPostsQuery, PostCandidate> for "
ENTRY = re.compile(r'^-- (\S+)\ndef (\w+) : String := r##"(.*?)"##$', re.M | re.S)
# What the reading takes for granted about the names in the texts. Each occurs once in its file.
PARTITION = """    pub fn partition(mut candidates: Vec<C>, mut keep: impl FnMut(&C) -> bool) -> Self {
        let removed = candidates
            .extract_if(.., |candidate| !keep(candidate))
            .collect();
        if candidates.is_empty() {
            candidates = Vec::new();
        }
        Self {
            kept: candidates,
            removed,
        }
    }
"""
RESULT = "pub struct FilterResult<C> {\n    pub kept: Vec<C>,\n    pub removed: Vec<C>,\n}\n"
# A way to write through `&PostCandidate`.
HIDDEN = re.compile(r"\b(?:unsafe|transmute|UnsafeCell|RefCell|Cell|OnceCell|LazyCell|OnceLock|LazyLock|Mutex|RwLock|Atomic\w+)\b")
POST = "home-mixer/models/candidate.rs"
CALLED = "        let result = self.filter(query, candidates);\n"


def fail(message):
    raise SystemExit(f"FAIL  {message}")


# --- The lexer, as Bridge.lex -------------------------------------------------------

KEYWORDS = {w: i + 1 for i, w in enumerate("""let mut if else match for in return break continue fn as pub const struct true false move impl where while loop dyn ref
unsafe async""".split())}
TWO = {"->", "=>", "==", "!=", "<=", ">=", "&&", "||", "..", "::", "+=", "-=", "*=", "/=", "%="}
ONE = set("(){}[]<>=!&|+-*/%.,;:?#")
SUFFIXES = {"", "u8", "u32", "u64", "u128", "usize", "i32", "i64", "f64"}
P = lambda s: ("p", s[0], s[1] if len(s) > 1 else " ")
I = lambda s: ("id", s)
K = lambda w: ("kw", KEYWORDS[w])
ascii_digit = lambda c: "0" <= c <= "9"
letter = lambda c: "a" <= c <= "z" or "A" <= c <= "Z" or c == "_"
word = lambda c: letter(c) or ascii_digit(c)


def lex(s):
    """The tokens, or None."""
    out, i, dot = [], 0, False

    def span(ok, i):
        j = i
        while j < len(s) and ok(s[j]):
            j += 1
        return s[i:j], j

    def number(i):
        numeric = lambda c: ascii_digit(c) or c == "_"
        ds, j = span(numeric, i)
        value = lambda ds: int("0" + ds.replace("_", ""))
        if s[j:j + 1] == "." and j + 1 < len(s) and ascii_digit(s[j + 1]) and not dot:
            fs, k = span(numeric, j + 1)
            return None if s[k:k + 1] == "e" else (("flt", value(ds + fs), len(fs.replace("_", ""))), k)
        if s[j:j + 1] == "e":
            return None  # Exponents do not occur in these texts, so this copy refuses them.
        suffix, k = span(word, j)
        return (("int", value(ds), suffix), k) if suffix in SUFFIXES else None

    while i < len(s):
        c = s[i]
        if c in " \n\t":
            i += 1
            continue
        if letter(c):
            w, i = span(word, i)
            out.append(("kw", KEYWORDS[w]) if w in KEYWORDS else ("id", w))
        elif ascii_digit(c):
            if not (r := number(i)):
                return None
            out.append(r[0])
            i = r[1]
        elif c == '"':
            w, j = span(lambda c: c not in '"\\', i + 1)
            if s[j:j + 1] != '"':
                return None
            out.append(("str", w))
            i = j + 1
        elif c == "'":
            w, j = span(word, i + 1)
            if not w or s[j:j + 1] == "'":
                return None
            i = j
        elif s.startswith("//", i):
            i = s.find("\n", i) + 1 or len(s)
        elif s.startswith("/*", i):
            return None
        elif s.startswith("..=", i):
            out.append(("p", ".", "="))
            i += 3
        elif s[i:i + 2] in TWO:
            out.append(P(s[i:i + 2]))
            i += 2
        elif c in ONE:
            out.append(P(c))
            i += 1
            dot = c == "." and i < len(s)
            continue
        else:
            return None
        dot = False
    return out


# --- The reader, as PartitionFilterProof/Reader.lean ----------------------------------
# A refusal is an exception here and `none` there.

class Refused(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Refused(why)


def strip(ps, ts):
    return ts[len(ps):] if ts[:len(ps)] == ps else None


def must(ps, ts):
    need((r := strip(ps, ts)) is not None, f"expected {ps[:3]}, found {ts[:3]}")
    return r


def toks(text):
    return lex(text)


def split_at(stop, ts):
    """`upto stop 0 ts`, or None."""
    depth = 0
    for i, t in enumerate(ts):
        if depth == 0 and t == P(stop):
            return ts[:i], ts[i + 1:]
        if t[0] == "p" and t[1] in ")]}":
            if depth == 0:
                return None
            depth -= 1
        elif t[0] == "p" and t[1] in "([{":
            depth += 1
    return None


def upto(stop, ts):
    need((r := split_at(stop, ts)) is not None, f"no {stop}")
    return r


ITEMS = {KEYWORDS[w] for w in ("fn", "const", "struct", "impl", "unsafe")}
BLOCKS = {KEYWORDS[w] for w in ("if", "match", "for", "while", "loop")}


def quiet(names, inner, ts):
    for i, t in enumerate(ts):
        rest = ts[i + 1:i + 2]
        if t[0] == "id":
            if t[1] in names and not (i and ts[i - 1] == P("&") and rest and rest[0][:2] in (("p", ","), ("p", ")"))):
                return False
            if rest == [P("!")] and t[1] not in ("vec", "format", "matches"):
                return False
        elif t[0] == "kw" and (t[1] in ITEMS or t[1] == KEYWORDS["return"] and not inner):
            return False
        elif t[:2] == ("p", "?"):
            return False
    return True


def closure(names, ts):
    return ts[:1] == [P("|")] and split_at(",", ts[1:]) is None and quiet(names, True, ts[1:])


def slot(ts):
    for text in ("Vec::new()", "vec![]"):
        if (r := strip(toks(text), ts)) is not None:
            return ("empty",), r
    need(ts and ts[0][0] == "id", f"no list: {ts[:3]}")
    return ("var", ts[0][1]), ts[1:]


def field(ts):
    need(ts and ts[0][0] == "id", "no field")
    f = ts[0][1]
    return (f, *slot(ts[2:])) if ts[1:2] == [P(":")] else (f, ("var", f), ts[1:])


def fields(ts):
    f, a, r = field(ts)
    g, b, r = field(must([P(",")], r))
    need(r in ([], [P(",")]) and {f, g} == {"kept", "removed"}, "not the two fields")
    return ("pair", a, b) if f == "kept" else ("pair", b, a)


def branches(names, ts, fuel):
    c, r = upto("{", ts)
    t, r = upto("}", r)
    e = None
    if r[:1] == [K("else")]:
        need(r[1:2] == [P("{")], "else if")
        e, r = upto("}", r[2:])
    need(c and quiet(names, False, c) and not any(x[0] == "kw" and x[1] in BLOCKS for x in c), "condition")
    t = block(names, t, fuel)
    return ("ite", c, t, block(names, e, fuel) if e is not None else ("unit",)), r


def partition(x, names, r):
    p, r = upto(")", r)
    need(not r and closure(names, p), "the question of a partition")
    return "split", x, p


def value(names, ts, fuel):
    if (r := strip(toks("FilterResult::partition("), ts)) is not None:
        need(len(r) > 1 and r[0][0] == "id" and r[1] == P(","), "what is split")
        return partition(r[0][1], names, r[2:])
    if (r := strip(toks("FilterResult {"), ts)) is not None:
        p, r = upto("}", r)
        need(not r, "after FilterResult")
        return fields(p)
    if (r := strip(toks("tokio::task::block_in_place(|| {"), ts)) is not None:
        b, r = upto("}", r)
        c = block(names, b, fuel)
        need(r == [P(")")] and not returns(c), "block_in_place")
        return c
    if ts[:1] == [K("if")]:
        c, r = branches(names, ts[1:], fuel)
        need(not r, "after the branches")
        return c
    if ts[:1] == [P("(")]:
        a, r = slot(ts[1:])
        b, r = slot(must([P(",")], r))
        need(r == [P(")")], "after a pair")
        return "pair", a, b
    need(ts and ts[0][0] == "id", f"no value: {ts[:3]}")
    if len(ts) == 1:
        return "held", ts[0][1]
    return partition(ts[0][1], names, must(toks(".into_iter().partition("), ts[1:]))


def name(ts):
    ts = ts[1:] if ts[:1] == [K("mut")] else ts
    need(ts and ts[0][0] == "id", "no name")
    return ts[0][1], ts[1:]


def two_names(ts):
    try:
        a, r = name(must([P("(")], ts))
        b, r = name(must([P(",")], r))
        r = must([P(")")], r)
        e = strip([P("=")], r)
        return a, b, must(toks(": (Vec<_>, Vec<_>) ="), r) if e is None else e
    except Refused:
        return None


def write(ts):
    need(ts and ts[0][0] == "id", "statement")
    if ts[1:2] == [P("=")]:
        y, r = slot(ts[2:])
        need(not r, "after an assignment")
        return "set", ts[0][1], y
    y, r = slot(must(toks(".extend("), ts[1:]))
    need(r == [P(")")], "after extend")
    return "extend", ts[0][1], y


def after(ts):
    skip = lambda ts: upto("}", upto("{", ts)[1])[1]
    if ts[:1] == [K("for")]:
        return skip(ts[1:])
    r = skip(ts[1:])
    while r[:2] == [K("else"), K("if")]:
        r = skip(r[2:])
    return upto("}", must([P("{")], r[1:]))[1] if r[:1] == [K("else")] else r


ODD = "use macro_rules type mod static enum trait union extern".split()


def block(names, ts, fuel=100):
    need(fuel > 0, "too long")
    fuel -= 1
    if not ts:
        return ("unit",)
    t = ts[0]
    if t == K("let"):
        d, k = upto(";", ts[1:])
        if quiet(names, False, d):
            return "seq", ("skip", d), block(names, k, fuel)
        if two := two_names(d):
            a, b, e = two
            need(a != b and a not in names and b not in names, "hides a variable")
            e = value(names, e, fuel)
            return "letTwo", a, b, e, block([a, b, *names], k, fuel)
        x, e = name(d)
        e = must([P("=")], e)
        need(x not in names, "hides a variable")
        e = value(names, e, fuel)
        return "letOne", x, e, block([x, *names], k, fuel)
    if t == K("return"):
        done = split_at(";", ts[1:])
        need(done is None or not done[1], "after return")
        return "ret", value(names, done[0] if done else ts[1:], fuel)
    if t in (K("if"), K("for")):
        k = after(ts)
        whole = ts[:len(ts) - len(k)]
        if quiet(names, False, whole):
            return "seq", ("skip", whole), block(names, k, fuel)
        need(t == K("if"), "a loop over posts")
        c, k = branches(names, ts[1:], fuel)
        return ("seq", c, block(names, k, fuel)) if k else c
    need(not (t[0] == "id" and t[1] in ODD or t[:2] in (("p", "."), ("p", "?"))), "odd statement")
    if (done := split_at(";", ts)) is None:
        return value(names, ts, fuel)
    d, k = done
    if quiet(names, False, d):
        return "seq", ("skip", d), block(names, k, fuel)
    return "seq", write(d), block(names, k, fuel)


def parts(c):
    return [x for x in c[1:] if isinstance(x, tuple) and x[0] in ("unit", "skip", "split", "pair", "held", "ret", "seq", "letTwo", "letOne", "set", "extend", "ite")]


def returns(c):
    return c[0] == "ret" or any(map(returns, parts(c)))


def read_impl(text):
    """(type, parameter, code) of an `impl` block, or None with the reason printed by `why`."""
    ts = lex(text)
    need(ts is not None, "lexer")
    t, r = name(must(toks(HEAD), ts))
    b, r = upto("}", must([P("{")], r))
    need(not r, "after the impl")
    fns = []
    while b:
        need(b[0] == K("fn") and b[1][0] == "id" and b[2] == P("("), "something besides functions")
        f = b[1][1]
        ps, b = upto(")", b[3:])
        kind, b = upto("{", b)
        body, b = upto("}", b)
        fns.append((f, ps, kind, body))
    need([f[0] for f in fns] in (["filter"], ["enable", "filter"]), "other functions")
    _, ps, kind, body = fns[-1]
    _, r = name(must(toks("&self,"), ps))
    x, r = name(must(toks(": &ScoredPostsQuery,"), r))
    need(r == toks(": Vec<PostCandidate>,") and kind == toks("-> FilterResult<PostCandidate>"), "signature")
    return t, x, block([x], body)


# --- `Code.check` and `Code.exec`, as Meaning.lean and Thin.lean ---------------------------

def check(c, s):
    """What is known about the value and the variables: ("falls", tag, store), "leaves", or None."""
    op = c[0]
    get = lambda x: next((t for y, t in s if y == x), None)
    tag = lambda a: True if a[0] == "empty" else t[1] if (t := get(a[1])) and t[0] == "one" else None
    put = lambda x, t: put_first(x, t, s)
    unit = ("unit",)
    if op in ("unit", "skip"):
        return "falls", unit, s
    if op == "split":
        t = get(c[1])
        return ("falls", ("two", t[1], t[1]), s) if t and t[0] == "one" else None
    if op == "pair":
        a, b = tag(c[1]), tag(c[2])
        return None if a is None or b is None else ("falls", ("two", a, b), s)
    if op == "held":
        return ("falls", t, s) if (t := get(c[1])) else None
    if op == "ret":
        r = check(c[1], s)
        return "leaves" if r == "leaves" or r and r[1][:2] == ("two", True) else None
    if op == "seq":
        r = check(c[1], s)
        return check(c[2], r[2]) if r and r != "leaves" else r
    if op in ("letTwo", "letOne"):
        r = check(c[-2], s)
        if not r or r == "leaves":
            return r
        if op == "letOne":
            new = [(c[1], r[1])]
        elif r[1][0] == "two":
            new = [(c[2], ("one", r[1][2])), (c[1], ("one", r[1][1]))]
        else:
            return None
        k = check(c[-1], new + r[2])
        return ("falls", k[1], k[2][len(new):]) if k and k != "leaves" else k
    if op in ("set", "extend"):
        t, u = get(c[1]), tag(c[2])
        return ("falls", unit, put(c[1], ("one", u and op == "set"))) if t and t[0] == "one" and u is not None else None
    a, b = check(c[2], s), check(c[3], s)
    if not a or not b or "leaves" in (a, b):
        return b if a == "leaves" else a if b == "leaves" else None
    meet = lambda t, u: (t[0], *(x and y for x, y in zip(t[1:], u[1:]))) if t[0] == u[0] else None
    store = [(x, meet(t, u)) for (x, t), (y, u) in zip(a[2], b[2]) if x == y]
    return ("falls", meet(a[1], b[1]), store) if meet(a[1], b[1]) and len(store) == len(a[2]) == len(b[2]) and all(t for _, t in store) else None


def put_first(x, v, s):
    i = next(i for i, (y, _) in enumerate(s) if y == x)
    return [*s[:i], (x, v), *s[i + 1:]]


def thin(read):
    r = check(read[2], [(read[1], ("one", True))])
    return r == "leaves" or bool(r) and r[1][:2] == ("two", True)


def execute(c, s, test, pick, path=()):
    """("ok", value, store) or ("ret", value). `test(path)` answers a condition and `pick(path, i, x)` keeps a post. Nothing panics here."""
    op = c[0]
    get = lambda x: next(v for y, v in s if y == x)
    look = lambda a: [] if a[0] == "empty" else get(a[1])
    go = lambda c, s, i: execute(c, s, test, pick, (*path, i))
    if op in ("unit", "skip"):
        return "ok", None, s
    if op == "split":
        xs = get(c[1])
        keep = [pick(path, i, x) for i, x in enumerate(xs)]
        return "ok", ([x for x, k in zip(xs, keep) if k], [x for x, k in zip(xs, keep) if not k]), s
    if op == "pair":
        return "ok", (look(c[1]), look(c[2])), s
    if op == "held":
        return "ok", get(c[1]), s
    if op == "ret":
        return "ret", go(c[1], s, 0)[1]
    if op == "seq":
        r = go(c[1], s, 0)
        return go(c[2], r[2], 1) if r[0] == "ok" else r
    if op in ("letTwo", "letOne"):
        r = go(c[-2], s, 0)
        if r[0] == "ret":
            return r
        new = [(c[1], r[1])] if op == "letOne" else [(c[2], r[1][1]), (c[1], r[1][0])]
        k = go(c[-1], new + r[2], 1)
        return ("ok", k[1], k[2][len(new):]) if k[0] == "ok" else k
    if op == "set":
        return "ok", None, put_first(c[1], look(c[2]), s)
    if op == "extend":
        return "ok", None, put_first(c[1], get(c[1]) + look(c[2]), s)
    return go(c[2], s, 0) if test(path) else go(c[3], s, 1)


def outcome(read, posts, test, pick):
    return execute(read[2], [(read[1], posts)], test, pick)[1]


def attempt(text):
    """What the reader makes of a text, or None."""
    try:
        return read_impl(text)
    except Refused:
        return None


# --- 1. Source text ------------------------------------------------------------------

def read(path):
    return path.read_bytes().decode()


def shipped(text):
    return text.split("#[cfg(test)]")[0]


def block_of(text, name):
    """The `impl Filter` block of a filter, from its first line to its last brace."""
    i = text.index(f"{HEAD}{name} {{\n")
    return text[i:text.index("\n}\n", i) + 2]


def entries(root):
    """(upstream path, Lean name, text) for each text of Source.lean, in the order of `published`."""
    text = read(root / SOURCE.relative_to(ROOT))
    found = {name: (path, name, body) for path, name, body in ENTRY.findall(text)}
    order = re.findall(r"\w+", re.search(r"^def published : List String :=\n  \[(.*?)\]\n", text, re.M | re.S)[1])
    if len(found) != 19 or sorted(order) != sorted(found) or len(re.findall(r"^def ", text, re.M)) != 20:
        raise ValueError("Source.lean does not have 19 texts in one list")
    return [found[n] for n in order]


def compare(up, root):
    """Problems found when comparing the embedded texts with upstream."""
    problems = []
    try:
        texts = entries(root)
    except (ValueError, TypeError) as e:
        return [str(e)]
    pipeline = shipped(read(up / PIPELINE))
    listed = Filters.boxed(read(up / PIPELINE), "filters")
    names = []
    for path, own, text in texts:
        source = shipped(read(up / path))
        name = text.removeprefix(HEAD).split(" ")[0]
        names.append(name)
        if own.lower() != name.lower():
            problems.append(f"{own} holds {name}")
        if source.count("impl Filter<") != 1 or source.count(text + "\n") != 1 or block_of(source, name) != text:
            problems.append(f"{own} differs from {path}")
        if pipeline.count(f"use crate::filters::{Path(path).stem}::{name};\n") != 1:
            problems.append(f"the constructor's {name} is not from {path}")
        if source.count("use xai_candidate_pipeline::filter::{Filter, FilterResult};\n") != 1:
            problems.append(f"{path} does not import Filter and FilterResult")
        # Nothing in the file may give another meaning to the names that the reader knows.
        if re.search(r"\b(?:struct|enum|type|mod|trait|macro_rules!)\s+(?:Vec|FilterResult|PostCandidate|tokio|vec|format|matches)\b|\bas (?:Vec|FilterResult|PostCandidate|tokio)\b", source):
            problems.append(f"{path} defines a name that the reader takes for granted")
        if HIDDEN.search(source):
            problems.append(f"{path} may write through a shared reference")
    if HIDDEN.search(shipped(read(up / POST))):
        problems.append(f"{POST} may be written through a shared reference")
    if names != [n for n in listed if n not in THREE] or [n for n in listed if n in THREE] != THREE:
        problems.append(f"the constructor lists {listed}")
    for text in (PARTITION, RESULT, CALLED):
        if shipped(read(up / FILTER)).count(text) != 1:
            problems.append(f"{FILTER} does not have {text.strip().splitlines()[0]!r}")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be rejected. Returns how many there were."""
    root, src, count = tmp / "repo", tmp / "upstream", 0
    mine = root / SOURCE.relative_to(ROOT)
    mine.parent.mkdir(parents=True)
    shutil.copy(SOURCE, mine)
    texts = entries(ROOT)
    for path in [PIPELINE, FILTER, POST, *(p for p, _, _ in texts)]:
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    if problems := compare(src, root):
        fail(problems[0])

    def other(text):
        middle = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        return text[:middle] + text[middle].swapcase() + text[middle + 1:]

    line = "            Box::new({}),\n"
    changes = [(src / FILTER, t, other(t)) for t in (PARTITION, RESULT, CALLED)]
    changes += [(src / PIPELINE, line.format("RetweetDeduplicationFilter"), ""), (src / PIPELINE, line.format("OONNsfwSimclustersFilter") + line.format("RetweetDeduplicationFilter"),
                 line.format("RetweetDeduplicationFilter") + line.format("OONNsfwSimclustersFilter") + line.format("OONNsfwSimclustersFilter"))]
    changes += [(src / POST, "    pub author_id: u64,\n", "    pub author_id: Cell<u64>,\n")]
    changes += [(mine, f"[{texts[0][1]}, {texts[1][1]}, ", f"[{texts[1][1]}, {texts[0][1]}, "), (mine, f"[{texts[0][1]}, ", "[")]
    for path, _, text in texts:
        name = text.removeprefix(HEAD).split(" ")[0]
        use = f"use crate::filters::{Path(path).stem}::{name};\n"
        changes += [(mine, text, other(text)), (src / path, text, other(text)), (mine, text, text.replace("\n", "\r\n")), (src / PIPELINE, use, use.replace("filters::", "other::"))]
    for path, old, new in changes:
        before = path.read_bytes()
        if before.decode().count(old) != 1 or old == new:
            fail(f"cannot alter {path.name}: {old[:60]!r}")
        path.write_bytes(before.decode().replace(old, new).encode())
        if not compare(src, root):
            fail(f"a change to {path.name} is not noticed: {old[:60]!r}")
        path.write_bytes(before)
        count += 1
    return count


# --- 2. Edited texts ------------------------------------------------------------------

START = ") -> FilterResult<PostCandidate> {\n"
# Statements at the start of `filter`, where `candidates` may be changed.
STATEMENTS = {
    "another order": "candidates.reverse();",
    "sorted": "candidates.sort_by_key(|c| c.tweet_id);",
    "every post twice": "candidates.extend(candidates.clone());",
    "a post is written in a loop": "for c in candidates.iter_mut() { c.retrieval_sources.clear(); }",
    "a post is written": "if let Some(c) = candidates.first_mut() { c.author_id = 0; }",
    "a post is written elsewhere": "touch(&mut candidates);",
    "another function decides": "if query.has_cached_posts { return helper(candidates); }",
    "an unknown branch": "match candidates.len() { 0 => return FilterResult { kept: candidates, removed: vec![] }, _ => {} }",
    "another name for the posts": "let mut other = &mut candidates; other.reverse();",
    "a macro": "change!(candidates);",
    "a macro without the name": "change!();",
    "unsafe code": "unsafe { change(); }",
}
OWN_RUN = """    fn run(&self, query: &ScoredPostsQuery, candidates: Vec<PostCandidate>, stage: PipelineStage) -> FilterResult<PostCandidate> {
        helper(candidates)
    }

"""


def once(text, old, new):
    if text.count(old) != 1 or old == new:
        fail(f"cannot edit {old!r}")
    return text.replace(old, new)


def writable(text):
    return once(text, "        candidates: Vec<PostCandidate>,\n    )", "        mut candidates: Vec<PostCandidate>,\n    )")


def first(text, statement):
    return once(writable(text), START, f"{START}        {statement}\n")


def put_back(text):
    """The removed posts behind the kept ones."""
    end = "        FilterResult { kept, removed }\n    }\n}"
    if text.endswith(end):
        text = text.replace("        let (kept, removed): (Vec<_>, Vec<_>) = candidates", "        let (mut kept, removed): (Vec<_>, Vec<_>) = candidates")
        return once(text, end, "        kept.extend(removed);\n        FilterResult { kept, removed: vec![] }\n    }\n}")
    call = "FilterResult::partition(candidates, "
    if text.count(call) != 1:
        fail("more than one partition")
    head, tail = text.split(call)
    depth, i = 1, 0
    while depth:
        depth += {"(": 1, ")": -1}.get(tail[i], 0)
        i += 1
    named = "let result = " if head.endswith("let result = ") else ""
    return (f"{head.removesuffix(named)}let (mut kept, removed): (Vec<_>, Vec<_>) = candidates.into_iter().partition({tail[:i]};\n        kept.extend(removed);\n        "
            f"{named}FilterResult {{ kept, removed: vec![] }}{tail[i:]}")


def edited(texts):
    """{(filter, what was done): text}, and those of them that must be read."""
    out, judged = {}, set()
    for _, own, text in texts:
        for what, statement in STATEMENTS.items():
            out[own, what] = first(text, statement)
        out[own, "its own run"] = once(text, "    fn filter(\n", OWN_RUN + "    fn filter(\n")
        out[own, "a constant"] = once(text, "    fn filter(\n", "    const X: u8 = 1;\n    fn filter(\n")
        for old, new in [("FilterResult::partition(candidates, ", "FilterResult::partition(candidates.into_iter().rev().collect(), "), ("candidates.into_iter().partition(", "candidates.into_iter().rev().partition("),
                         ("FilterResult::partition(candidates, ", "FilterResult::split(candidates, ")]:
            if old in text:
                out[own, new] = text.replace(old, new)
        out[own, "removed posts put back"] = put_back(text)
        judged.add((own, "removed posts put back"))
    return out, judged


# Upstream's filters that merge copies, or whose kept posts move.
MOVERS = ["DropDuplicatesFilter", "RetweetDeduplicationFilter", "DedupConversationFilter", "VideoCarouselFilter"]


def check_reader(up):
    """The texts, the edited ones and upstream's other kinds, with what the reader makes of each. Returns {label: text}, {label: reading} and how many edits there were."""
    texts, all_ = entries(ROOT), {}
    for _, own, text in texts:
        r = attempt(text)
        if not r or r[0] != text.removeprefix(HEAD).split(" ")[0] or not thin(r):
            fail(f"{own} is not read, or need not keep a sublist: {r and r[0]}")
        # The parameter may be written to, if nothing does it. So the edits below are not refused for their `mut`.
        if attempt(writable(text)) != r:
            fail(f"{own} with a mutable parameter is read otherwise")
        all_[own] = text
    edits, judged = edited(texts)
    for (own, what), text in edits.items():
        r = attempt(text)
        if text == all_[own] or lex(text) is None:
            fail(f"this edit tests nothing: {what} in {own}")
        if r and thin(r):
            fail(f"{own}: {what} is not noticed")
        if ((own, what) in judged) != bool(r):
            fail(f"{own}: {what} is {'read' if r else 'refused'}")
        all_[f"{own}, {what}"] = text
    files = {n: p for p in sorted((up / HOME).glob("*.rs")) for n in re.findall(re.escape(HEAD) + r"(\w+) \{", shipped(read(p)))}
    for name in MOVERS:
        text = block_of(shipped(read(files[name])), name)
        if attempt(text):
            fail(f"{name} is read")
        all_[name] = text
    return all_, {k: attempt(t) for k, t in all_.items()}, len(edits), len(judged)


# --- 3. Lean ------------------------------------------------------------------------

MODULES = ["Bridge.Syntax", "PartitionFilterProof.Reader", "PartitionFilterProof.Meaning", "PartitionFilterProof.Thin", "PartitionFilterProof.Source"]
DRIVER = r"""import PartitionFilterProof.Thin
import PartitionFilterProof.Source
namespace PartitionFilterProof.Check
open Bridge (Tok)
def token : Tok → String
  | .p a b => s!"p{a.toNat}.{b.toNat}"
  | .id s => "i" ++ s
  | .kw k => s!"k{k}"
  | .int n s => s!"n{n}{s}"
  | .flt m e => s!"f{m}e{e}"
  | .str s => "s" ++ ".".intercalate (s.toList.map fun c => toString c.toNat)
def tokens (ts : List Tok) : String := " ".intercalate (ts.map token)
def place : Slot → String
  | .var x => "=" ++ x
  | .empty => "="
def code : Code → String
  | .unit => "(unit)"
  | .skip ts => s!"(skip {tokens ts})"
  | .split x ts => s!"(split {x} {tokens ts})"
  | .pair a b => s!"(pair {place a} {place b})"
  | .held x => s!"(held {x})"
  | .ret c => s!"(ret {code c})"
  | .seq a k => s!"(seq {code a} {code k})"
  | .letTwo a b e k => s!"(letTwo {a} {b} {code e} {code k})"
  | .letOne x e k => s!"(letOne {x} {code e} {code k})"
  | .set x y => s!"(set {x} {place y})"
  | .extend x y => s!"(extend {x} {place y})"
  | .ite c t e => s!"(ite {tokens c}: {code t} {code e})"
def number (seed : Nat) (p : List Nat) : Nat := p.foldl (fun a i => (a * 31 + i + 1) % 1000003) seed
def world (seed : Nat) : World Nat := fun p => ⟨number seed p % 2 == 0, fun i x => (number seed p + 7 * i + x) % 3 != 0, none⟩
def list (xs : List Nat) : String := ",".intercalate (xs.map toString)
def lists (r : Read) (seed : Nat) : String := match (r.exec (world seed) (List.range 9)).lists with
  | some (a, b) => list a ++ "|" ++ list b
  | none => "-"
def answer (s : String) : String := match readImpl s with
  | none => "none"
  | some r => " ".intercalate ([r.name, r.input, toString r.thin, code r.body] ++ (List.range SEEDS).map (lists r))
end PartitionFilterProof.Check
open PartitionFilterProof PartitionFilterProof.Check in
def main : IO Unit := do
  for i in List.range COUNT do IO.println (answer (← IO.FS.readFile s!"text{i}.txt"))
  for s in PartitionFilterProof.Src.published do IO.println (answer s)
"""
SEEDS = 12


def printed(r):
    """A reading in the form that DRIVER prints."""
    if not r:
        return "none"
    token = lambda t: (f"p{ord(t[1])}.{ord(t[2])}" if t[0] == "p" else "i" + t[1] if t[0] == "id" else f"k{t[1]}" if t[0] == "kw" else f"n{t[1]}{t[2]}" if t[0] == "int" else
                       f"f{t[1]}e{t[2]}" if t[0] == "flt" else "s" + ".".join(str(ord(c)) for c in t[1]))
    tokens = lambda ts: " ".join(map(token, ts))
    place = lambda a: "=" + (a[1] if a[0] == "var" else "")

    def code(c):
        op, *rest = c
        if op == "skip":
            return f"(skip {tokens(rest[0])})"
        if op == "split":
            return f"(split {rest[0]} {tokens(rest[1])})"
        if op == "ite":
            return f"(ite {tokens(rest[0])}: {code(rest[1])} {code(rest[2])})"
        shown = [x if isinstance(x, str) else place(x) if x[0] in ("var", "empty") else code(x) for x in rest]
        return f"({' '.join([op, *shown])})"

    def number(seed, path):
        for i in path:
            seed = (seed * 31 + i + 1) % 1000003
        return seed

    def lists(seed):
        a, b = outcome(r, list(range(9)), lambda p: number(seed, p) % 2 == 0, lambda p, i, x: (number(seed, p) + 7 * i + x) % 3 != 0)
        return ",".join(map(str, a)) + "|" + ",".join(map(str, b))

    return f"{r[0]} {r[1]} {str(thin(r)).lower()} {code(r[2])} {' '.join(map(lists, range(SEEDS)))}"


def run(args, cwd, **env):
    return subprocess.run([str(a) for a in args], cwd=cwd, env={**os.environ, **env}, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)


def check_lean(all_, readings, tmp):
    lib = tmp / "lib"
    for m in MODULES:
        source, target = ROOT / f"{m.replace('.', '/')}.lean", lib / f"{m.replace('.', '/')}.olean"
        target.parent.mkdir(parents=True, exist_ok=True)
        done = run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", target, source], ROOT, LEAN_PATH=str(lib))
        if done.returncode:
            fail(f"{m} does not compile\n{done.stdout[:3000]}")
    for i, text in enumerate(all_.values()):
        (tmp / f"text{i}.txt").write_bytes(text.encode())
    (tmp / "Main.lean").write_text(DRIVER.replace("COUNT", str(len(all_))).replace("SEEDS", str(SEEDS)))
    done = run(["lean", "--run", tmp / "Main.lean"], tmp, LEAN_PATH=str(lib))
    lines = done.stdout.split("\n")[:-1]
    if done.returncode or len(lines) != len(all_) + 19:
        fail(f"the driver in Lean gives {len(lines)} lines\n{done.stdout[:3000]}")
    for label, mine, lean in zip(all_, map(printed, readings.values()), lines):
        if mine != lean:
            fail(f"{label}\nPython {mine}\nLean   {lean}")
    if lines[len(all_):] != lines[:19]:
        fail("the texts in Source.lean are not those of this check")


# --- 4. Rust ------------------------------------------------------------------------

def load(up):
    """The files that checks/Filters.py compiles, with their pinned digests."""
    src = {}
    for path, digest in Filters.DIGESTS.items():
        data = (up / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            fail(f"unexpected source for {path}")
        src[path] = data.decode()
    return src


def answers(driver, cases, tmp, name):
    file = tmp / f"{name}.txt"
    file.write_text("\n\n".join(cases) + "\n\n")
    done = run([driver, file], tmp)
    lines = done.stdout.split("\n")[:-1]
    if done.returncode or len(lines) != len(cases):
        fail(f"{name}: {len(lines)} answers for {len(cases)} requests\n{done.stdout[-2000:]}")
    return lines


def given(case):
    """How the program prints each post of a request, in order: its place and its retrieval sources."""
    out = []
    for line in case.split("\n")[2:]:
        cells = dict(c.split("=", 1) for c in line.split("\t")[1:])
        out.append(cells["text"].split(" ")[0] + "".join("." + s for s in cells.get("sources", "").split(";")[1:]))
    return out


def in_order(some, all_):
    """`some` is a sublist of `all_`."""
    rest = iter(all_)
    return all(x in rest for x in some)


def places(c, test, path=()):
    """The paths of the partitions, in the order in which they run, if `test` answers the conditions. They may include some that are not reached."""
    op = c[0]
    if op == "split":
        return [path]
    if op == "ite":
        return places(c[2], test, (*path, 0)) if test(path) else places(c[3], test, (*path, 1))
    inner = {"ret": [1], "seq": [1, 2], "letTwo": [3, 4], "letOne": [2, 3]}.get(op, [])
    return [p for i, k in enumerate(inner) for p in places(c[k], test, (*path, i))]


def conditions(c, path=()):
    op = c[0]
    if op == "ite":
        return [path, *conditions(c[2], (*path, 0)), *conditions(c[3], (*path, 1))]
    inner = {"ret": [1], "seq": [1, 2], "letTwo": [3, 4], "letOne": [2, 3]}.get(op, [])
    return [p for i, k in enumerate(inner) for p in conditions(c[k], (*path, i))]


def explained(r, posts, kept, gone):
    """Whether some answers make the reading give these two lists. A removed post is rejected by one partition, and an earlier one rejects a beginning of `gone`."""
    asked = conditions(r[2])
    for bits in product([False, True], repeat=len(asked)):
        test = dict(zip(asked, bits)).__getitem__
        where = places(r[2], test)
        for cuts in combinations_with_replacement(range(len(gone) + 1), max(len(where) - 1, 0)):
            ends = [*cuts, len(gone)]
            rejected = {p: set(gone[a:b]) for p, a, b in zip(where, [0, *ends], ends)}
            if outcome(r, posts, test, lambda p, i, x: x not in rejected[p]) == (kept, gone):
                return True
    return False


# Lean name, text of the edit. Each filter has another one, and all are compiled at once.
BUILT = [
    ("ageFilter", lambda t: first(t, STATEMENTS["another order"])),
    ("selfTweetFilter", lambda t: first(t, STATEMENTS["a post is written in a loop"])),
    ("videoFilter", lambda t: first(t, STATEMENTS["every post twice"])),
    ("coreDataHydrationFilter", put_back),
]


# A request for topic 42 without topic 43. The first post has both, so the second partition removes it. The second one has neither, so the first partition did that before.
# No table of upstream has these topics.
TURNED = "\n".join(["post\tTopicIdsFilter", "q\ttopics=;42\texcludedTopics=;43", "c\tid=1\ttext=#1\ttopics=;42;43", "c\tid=2\ttext=#2\ttopics=;44", "c\tid=3\ttext=#3\ttopics=;42"])


def check_rust(src, readings, tmp):
    texts = {own: (path, text) for path, own, text in entries(ROOT)}
    names = {readings[own][0]: own for own in texts}
    with contextlib.redirect_stdout(io.StringIO()):
        topics = Filters.check_topics(src, read(ROOT / "Filters.lean"))
    _, switches = Filters.lean_program(tmp, read(ROOT / "Filters.lean"))
    made = [(k, c) for k, c in Filters.Cases(src, topics, switches).build(Filters.source_orders(src), Filters.topic_groups(src, topics)) if k in names]
    (tmp / "published").mkdir()
    driver = Filters.build_rust(tmp / "published", src)
    on, removed = dict.fromkeys(names, 0), dict.fromkeys(names, 0)
    for (name, case), line in zip(made, answers(driver, [c for _, c in made], tmp, "cases")):
        flag, kept, gone, _ = line.split("|")
        kept, gone, posts = kept.split(), gone.split(), given(case)
        if len(set(posts)) != len(posts) or not in_order(kept, posts) or sorted(kept + gone) != sorted(posts):
            fail(f"{name} does not only leave posts out\n{case}\n{line}")
        if flag == "1":
            if not explained(readings[names[name]], posts, kept, gone):
                fail(f"no answers make the reading of {name} do this\n{case}\n{line}")
            on[name] += 1
            removed[name] += bool(gone)
    if weak := [n for n in names if on[n] < 10 or removed[n] < 10]:
        fail(f"these filters hardly ran or removed anything: {weak}")
    turned = answers(driver, [TURNED], tmp, "turned")
    if turned != ["1|#3|#2 #1|-"] or not explained(readings[names["TopicIdsFilter"]], given(TURNED), ["#3"], ["#2", "#1"]):
        fail(f"TopicIdsFilter does not remove 2 and then 1 here: {turned}")

    changed = dict(src)
    for own, edit in BUILT:
        path, text = texts[own]
        changed[path] = once(changed[path], text, edit(text))
    (tmp / "edited").mkdir()
    driver = Filters.build_rust(tmp / "edited", changed)
    broken = {}
    for own, _ in BUILT:
        # Every post gets a retrieval source, so that a write to that field is seen.
        some = [("\n".join(l if l[:2] != "c\t" or "\tsources=" in l else l + "\tsources=;1" for l in c.split("\n"))) for k, c in made if names[k] == own]
        lines = answers(driver, some, tmp, own)
        broken[own] = sum(not in_order(line.split("|")[1].split(), given(c)) for c, line in zip(some, lines))
        if not broken[own]:
            fail(f"the edited {own} still keeps a sublist in {len(some)} requests")
    return len(made), sum(on.values()), broken


def main():
    if not 2 <= len(sys.argv) <= 3 or sys.argv[2:] not in ([], ["--text"]):
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    if problems := compare(up, ROOT):
        fail("; ".join(problems))
    with TemporaryDirectory(prefix="partition-filters-") as folder:
        tmp = Path(folder).resolve()
        (tmp / "drift").mkdir()
        print(f"ok    19 texts and the constructor match upstream, and {test_compare(up, tmp / 'drift')} altered copies do not", flush=True)
        all_, readings, edits, judged = check_reader(up)
        print(f"ok    the reader takes the 19 texts, and each keeps a sublist. Of {edits} edited texts it refuses {edits - judged}, and finds that {judged} need not. It refuses {', '.join(MOVERS)}", flush=True)
        if sys.argv[2:]:
            print("PASS for the texts only. Lean and Rust did not run")
            return
        check_lean(all_, readings, tmp)
        print(f"ok    Lean reads these {len(all_)} texts as the copy in Python does, and gives the same lists for {SEEDS} worlds each", flush=True)
        cases, enabled, broken = check_rust(load(up), readings, tmp)
        print(f"ok    compiled Rust preserved the order of surviving posts in {cases} requests. "
              f"The filter ran in {enabled} and was off in {cases - enabled}. "
              f"For each enabled case, some predicate answers reproduce both lists. "
              f"TopicIdsFilter removed posts out of order in one additional request.", flush=True)
        print("ok    requests that caught each edited filter: " + ", ".join(f"{k} in {n}" for k, n in broken.items()), flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
