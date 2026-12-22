#!/usr/bin/env python3
"""Check AccountEvents.lean against an upstream checkout.

    python3 -B checks/AccountEvents.py UPSTREAM_ROOT

1. The two files embedded in AccountEvents.lean are the upstream files, byte for byte.
2. AccountRules.lean and AccountEvents.lean compile, without extra axioms.
3. A second reading of Strato agrees with the Lean one. The interpreter below parses the
   upstream processor and rules itself and runs them on random events, configurations,
   accounts, timelines and failures. Every outside call, its order, the written labels and
   the outcome must equal those of `AccountEvents.handle`. The three rule functions that the
   processor never calls are compared as well.

The interpreter is not X's. Agreement rules out slips in either reading, not a shared
misunderstanding of Strato. Python standard library and `lean` only.
"""
import hashlib
import json
import os
import random
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
FOLDER = "safety-label-user-agg/"
RULES = FOLDER + "postToUserLabelRules.strato"
PROCESSOR = FOLDER + "safetyLabelToUserLevelAggregationV2Processor.strato"
FORWARDER = FOLDER + "safetyLabelToUserLevelAggregationV2Forwarder.strato"
DIGESTS = {
    RULES: "95c48b943620984a28fe49c54bb68aef341d6f11f9451e9fbc78872a0e355489",
    PROCESSOR: "048b79554aee1a9f372d13c6762f684f090f5fcd791f6621de8ef30f167494b5",
    FORWARDER: "dddc37684dbc157fd3cbc5020d8fa541f062e04c8355964373bab0f9678adcb3",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CASES = 800
DAY = 86400 * 10**9

# --- A parser for the Strato these files use ---------------------------------------

TOKEN = re.compile(r'''(?P<ws>\s+)|(?P<imp>import[^\n]*)|"""(?P<raw>.*?)"""|"(?P<str>[^"\\\n]*)"|(?P<col>\#\w*<[^>\n]*>|\#\w+)
    |(?P<num>\d+)L?|(?P<id>\w+)|(?P<op>=>|->|==|<=|>=|&&|\|\||\+\+|[-(){}\[\]<>=!+*.,:])''', re.S | re.X)
LEVEL = {"||": 1, "&&": 2, "==": 3, "<": 4, ">": 4, "<=": 4, ">=": 4, "++": 5, "+": 5, "->": 5, "*": 6}


class Parser:
    def __init__(self, text):
        self.toks, self.i, at, line = [], 0, 0, True
        while at < len(text):
            m = TOKEN.match(text, at)
            if not m:
                raise SystemExit(f"cannot read {text[at:at + 40]!r}")
            at, kind = m.end(), m.lastgroup
            if kind == "ws":
                line = line or "\n" in m[0]
                continue
            self.toks.append((("str" if kind == "raw" else kind), m[kind], line))
            line = False
        self.toks.append(("end", "", True))

    def peek(self, k=0):
        return self.toks[min(self.i + k, len(self.toks) - 1)][:2]

    def fresh(self):
        return self.toks[self.i][2]

    def take(self, value=None):
        kind, text = self.peek()
        if value is not None and (text != value or kind == "str"):
            raise SystemExit(f"expected {value!r}, found {self.toks[self.i:self.i + 6]}")
        self.i += 1
        return text

    def at(self, *values):
        return self.peek()[0] in ("op", "id") and self.peek()[1] in values

    def many(self, close, one):
        out = []
        while not self.at(close):
            out.append(one())
            if not self.at(close):
                self.take(",")
        self.take(close)
        return out

    def file(self):
        types, names = {}, {}
        while self.peek()[0] != "end":
            assert self.fresh(), self.toks[self.i:self.i + 6]
            if self.peek()[0] == "imp":
                self.take()
            elif self.at("type"):
                self.take(); name = self.take(); self.take("=")
                types[name] = self.type()
            elif self.at("val"):
                self.take(); name = self.take(); self.take("=")
                names[name] = ("val", self.expr(1))
            elif self.at("def"):
                self.take(); name = self.take(); self.take("(")
                params = [p for p, _ in self.many(")", self.typed)]
                self.take(":"); self.type(); self.take("=")
                names[name] = ("def", params, self.expr(1))
            else:
                self.expr(1)
        return types, names

    def typed(self):
        name = self.take(); self.take(":")
        return name, self.type()

    def type(self):
        if self.at("{"):
            self.take()
            return ("rec", self.many("}", self.typed))
        if self.at("("):
            self.take()
            return ("tup", self.many(")", self.type))
        name = self.take()
        while self.at("."):
            self.take(); name += "." + self.take()
        if self.at("["):
            self.take()
            return (name, self.many("]", self.type))
        return (name, [])

    def expr(self, level):
        left = self.unary()
        while self.peek()[0] == "op" and LEVEL.get(self.peek()[1], 0) >= level and not self.fresh():
            op = self.take()
            left = ("bin", op, left, self.expr(LEVEL[op] + 1))
        return left

    def unary(self):
        kind, text = self.peek()
        if self.at("!", "-"):
            self.take()
            return ("un", text, self.unary())
        if self.at("if"):
            self.take(); self.take("("); c = self.expr(1); self.take(")")
            t = self.expr(1)
            if not self.at("else"):
                return ("if", c, t, ("tup", []))
            self.take()
            return ("if", c, t, self.expr(1))
        if self.at("try"):
            self.take(); body = self.unary()
            self.take("catch"); self.take("{"); self.take("case"); self.take("_"); self.take("=>")
            return ("try", body, self.block())
        self.take()
        if kind == "num":
            e = ("lit", int(text))
        elif kind == "str":
            e = ("lit", text)
        elif kind == "col":
            e = ("col", text)
        elif kind == "id":
            e = ("lit", text == "true") if text in ("true", "false") else ("var", text)
        elif text == "(":
            items = self.many(")", lambda: self.expr(1))
            e = items[0] if len(items) == 1 else ("tup", items)
        elif text == "{":
            if self.peek()[0] == "id" and self.peek(1) == ("op", "="):
                e = ("rec", self.many("}", lambda: self.member(lambda: self.expr(1))))
            elif self.at("case"):
                e = self.function()
            else:
                e = self.block()
        else:
            raise SystemExit(f"unexpected {self.toks[self.i - 1:self.i + 6]}")
        return self.after(e)

    def member(self, value):
        name = self.take(); self.take("=")
        return name, value()

    def after(self, e):
        while True:
            if self.at("."):
                self.take(); e = ("get", e, self.take())
            elif self.fresh() or self.peek()[0] == "str":
                return e
            elif self.at("("):
                self.take(); e = ("call", e, self.many(")", lambda: self.expr(1)))
            elif self.at("["):
                self.take(); e = ("inst", e, self.many("]", self.type))
            elif self.at("match"):
                self.take(); self.take("{"); cases = []
                while not self.at("}"):
                    self.take("case"); p, guard = self.pattern(), ("lit", True)
                    if self.at("if"):
                        self.take(); guard = self.expr(1)
                    self.take("=>")
                    cases.append((p, guard, self.body()))
                self.take(); e = ("match", e, cases)
            elif self.at("{"):
                self.take(); e = ("call", e, [self.function()])
            else:
                return e

    def function(self):
        case = self.at("case") and self.take()
        p = self.pattern(); self.take("=>")
        # `(a, b) =>` takes two arguments, `case (a, b) =>` one pair.
        return ("lam", p[1] if p[0] == "tup" and not case else [p], self.block())

    def pattern(self):
        if self.at("("):
            self.take()
            return ("tup", self.many(")", self.pattern))
        if self.at("{"):
            self.take()
            return ("rec", self.many("}", lambda: self.member(self.pattern)))
        return ("var", self.take())

    def body(self):
        steps = []
        while not self.at("}", "case"):
            assert not steps or self.fresh(), self.toks[self.i:self.i + 6]
            if self.at("val"):
                self.take(); p = self.pattern(); self.take("=")
                steps.append((p, self.expr(1)))
            else:
                steps.append((None, self.expr(1)))
        return ("do", steps)

    def block(self):
        b = self.body()
        self.take("}")
        return b


# --- Its meaning, with Python values -----------------------------------------------

class Raised(Exception):
    """Something a `catch` can handle."""


class Some:
    def __init__(self, v):
        self.v = v


class Nothing:
    pass


class Bag(list):
    """A set, in insertion order."""


class Enum(str):
    pass


class Map(dict):
    pass


NONE, UNIT = Nothing(), ()


def bag(xs):
    out = Bag()
    for x in xs:
        if x not in out:
            out.append(x)
    return out


def i32(n):
    assert -2**31 <= n < 2**31, "32-bit overflow"
    return n


class Lib:
    """`name` applied to arguments, or read by field."""

    def __init__(self, name):
        self.name = name


class Machine:
    def __init__(self, rules, processor):
        self.types, self.rules = rules
        self.proc = processor[1]

    # Outside calls, in order. `self.case` holds the answers.
    def call(self, name, *args):
        self.trace.append(" ".join([name, *map(str, args)]))
        ans = self.case[name]
        ans = ans.get(args[0], ans.get(None)) if isinstance(ans, dict) else ans
        if ans == "failed":
            raise Raised
        return ans

    def tests(self):
        """The three rule functions the processor never calls, on the same configuration."""
        text = self.case["config"]
        if text == "failed":
            return "tests -"
        self.now = self.case["clock"][0]
        call = lambda f, *args: self.apply(self.global_(f, self.rules), list(args))
        text = self.global_("defaultRulesJson", self.rules) if text is None else text
        posts = [(Bag(ls), self.case["media"][k] is True) for k, ls in self.case["labels"].items() if isinstance(ls, list)][:12]
        out = [call("maxWindowSize", call("parseConfig", text)["rules"]), call("maxScanSizeForTest", text),
               ",".join(call("evaluateForTest", text, self.case["label"], False, True, False, Bag(["low_quality"]), posts))]
        self.now = None
        return " ".join(map(str, ["tests", *out]))

    def tick(self):
        self.ticks += 1
        return self.case["clock"][self.ticks - 1]

    def run(self, case):
        self.case, self.trace, self.ticks, self.now = case, [], 0, None
        block = self.proc["executeOp"][1][2][0]
        ctx = {"statsReceiver": Lib("stats"), "arg": {
            "actionType": Enum(case["action"]), "labelType": Enum(case["label"]), "tweetId": case["post"]}}
        try:
            assert self.apply(self.eval(block, {}, self.proc), [ctx]) == Enum("Ok")
            return "ok", self.trace
        except Raised:
            return "raised", self.trace

    def global_(self, x, home):
        if x in home:
            d = home[x]
            return self.eval(d[1], {}, home) if d[0] == "val" else ("def", d[1], d[2], home)
        if x == "None":
            return NONE
        if x in ("Applied", "Ok", "Safety", "Labels", "Descending"):
            return Enum(x)
        return Lib(x)

    def bind(self, p, v, env):
        kind, x = p
        if kind == "var":
            return True if x == "_" else (env.__setitem__(x, v) or True)
        if kind == "tup":
            return isinstance(v, tuple) and len(v) == len(x) and all(self.bind(q, u, env) for q, u in zip(x, v))
        return all(f in v and self.bind(q, v[f], env) for f, q in x)

    def apply(self, f, args):
        if isinstance(f, Lib):
            return self.library(f, args)
        kind, params, body, *rest = f
        if kind == "def":
            env, home = dict(zip(params, args, strict=True)), rest[0]
        else:
            env, home = dict(rest[0]), rest[1]
            for p, a in zip(params, args, strict=True):
                assert self.bind(p, a, env)
        return self.eval(body, env, home)

    def eval(self, e, env, home):
        go = lambda x: self.eval(x, env, home)
        match e:
            case ("lit", v):
                return v
            case ("col", c):
                return Lib(c)
            case ("var", x):
                return env[x] if x in env else self.global_(x, home)
            case ("tup", xs):
                return tuple(go(x) for x in xs)
            case ("rec", fs):
                return {f: go(x) for f, x in fs}
            case ("lam", ps, b):
                return ("lam", ps, b, env, home)
            case ("get", x, f):
                return self.get(go(x), f)
            case ("inst", x, t):
                return self.library(go(x), t, inst=True)
            case ("call", f, xs):
                f = go(f)
                return self.apply(f, [go(x) for x in xs])
            case ("if", c, t, f):
                c = go(c)
                assert isinstance(c, bool)
                return go(t if c else f)
            case ("try", b, h):
                try:
                    return go(b)
                except Raised:
                    return go(h)
            case ("un", op, x):
                return (not go(x)) if op == "!" else i32(-go(x))
            case ("bin", "&&", a, b):
                return go(a) and go(b)
            case ("bin", "||", a, b):
                return go(a) or go(b)
            case ("bin", op, a, b):
                a, b = go(a), go(b)
                assert type(a) is type(b), (op, a, b)
                return {"==": lambda: a == b, "<": lambda: a < b, "<=": lambda: a <= b, ">": lambda: a > b,
                        ">=": lambda: a >= b, "+": lambda: a + b, "++": lambda: a + b, "*": lambda: i32(a * b)}[op]()
            case ("match", x, cases):
                v = go(x)
                for p, guard, body in cases:
                    inner = dict(env)
                    if self.bind(p, v, inner) and self.eval(guard, inner, home):
                        return self.eval(body, inner, home)
                raise AssertionError("no case")
            case ("do", steps):
                env, v = dict(env), UNIT
                for p, x in steps:
                    v = self.eval(x, env, home)
                    if p:
                        assert self.bind(p, v, env)
                return v
        raise AssertionError(e)

    def get(self, v, f):
        if isinstance(v, Map) and f == "keys":
            return Lib(("keys", list(v)))
        if isinstance(v, dict):
            return v[f]
        if isinstance(v, Lib) and isinstance(v.name, tuple) and v.name[0] == "keys" and f == "toSet":
            return bag(v.name[1])
        if isinstance(v, Lib) and v.name == "Time" and f == "now":
            # One reading per library call, one per use in the processor.
            return ("time", self.now if self.now is not None else self.tick())
        if isinstance(v, Lib) and f == "empty":
            return {"Seq": [], "Set": Bag(), "Map": Map()}[v.name]
        if isinstance(v, tuple) and len(v) == 2 and v[0] in ("time", "span"):
            if f in ("inSeconds", "inMillis"):
                return v[1] // (10**9 if f == "inSeconds" else 10**6)
        simple = {
            "nonEmpty": lambda: isinstance(v, Some) if isinstance(v, (Some, Nothing)) else len(v) > 0,
            "isEmpty": lambda: len(v) == 0, "size": lambda: len(v), "distinct": lambda: list(bag(v)),
            "toSet": lambda: bag(v), "toSeq": lambda: list(v), "headOption": lambda: Some(v[0]) if v else NONE,
            "days": lambda: ("span", v * DAY), "minutes": lambda: ("span", v * 60 * 10**9),
            "toLowerCase": lambda: v.lower(), "toString": lambda: str(v)}
        return simple[f]() if f in simple else Lib((v, f))

    def library(self, lib, args, inst=False):
        if inst and (lib == [] or lib.name == "Op"):
            return lib
        n = lib.name
        if inst:
            obj, m = n if isinstance(n, tuple) else (None, None)
            if isinstance(obj, Lib) and (obj.name, m) == ("Thrift", "enumArms"):
                return [Enum(a) for a in self.case["arms"][args[0][0]]]
            return Lib((obj, m, args))
        if n in ("Set",):
            return bag(args)
        if n == "Some":
            return Some(*args)
        if n in ("Begin", "#User"):
            return (n, *args)
        if isinstance(n, str):
            raise AssertionError(n)
        obj, m, *types = n
        name = obj.name if isinstance(obj, Lib) else None
        if name == "Json" and m == "parser":
            return {"parse": Lib(("parse", types[0][0]))}
        if obj == "parse":
            return self.parse(m, *args)
        if name == "Snowflake":
            t = self.case["created"].get(args[0])
            return NONE if t is None else Some(("time", t))
        if name == "Thrift":
            return str(args[0])
        if name == "postToUserLabelRules":
            return self.rule_call(m, args)
        if name == "stats" and m == "counter":
            return {"incr": Lib(("incr", args[0]))}
        if obj == "incr":
            assert args == [1]
            self.trace.append(f"count {m}")
            return UNIT
        if name and name[0] == "#" or name in ("tweetUtil", "utils", "LogIndex"):
            return self.outside(name, m, args)
        fs = {
            "getOrElse": lambda d: obj.v if isinstance(obj, Some) else d,
            "map": lambda f: (Some(self.apply(f, [obj.v])) if isinstance(obj, Some) else NONE if obj is NONE
                              else [self.apply(f, [x]) for x in obj]),
            "filter": lambda f: [x for x in obj if self.apply(f, [x])],
            "exists": lambda f: any(self.apply(f, [x]) for x in obj),
            "find": lambda f: next((Some(x) for x in obj if self.apply(f, [x])), NONE),
            "flatMap": lambda f: [y for x in obj for r in [self.apply(f, [x])]
                                  for y in (r if isinstance(r, list) else [r.v] if isinstance(r, Some) else [])],
            "sortBy": lambda f: sorted(obj, key=lambda x: self.apply(f, [x])),
            "foldLeft": lambda z: Lib(("fold", (obj, z))),
            "take": lambda k: obj[:max(k, 0)],
            "contains": lambda x: x in obj,
            "intersect": lambda o: Bag(x for x in obj if x in o),
            "mkString": lambda s: s.join(obj),
            "replaceAll": lambda a, b: obj.replace(a, b),
            "minus": lambda d: ("time", obj[1] - d[1])}
        if obj == "fold":
            xs, acc = m
            for x in xs:
                acc = self.apply(args[0], [acc, x])
            return acc
        return fs[m](*args)

    def rule_call(self, m, args):
        if m == "configuredRulesJson":
            text = self.case["config"]
            if text == "failed":
                raise Raised
            return self.eval(self.rules["defaultRulesJson"][1], {}, self.rules) if text is None else text
        f = dict(self.rules["export"][1][1])[m]
        assert f == ("var", m)
        timed = m in ("triggeredRules", "matchingOutputs")
        self.now = self.tick() if timed else None
        ticks = self.ticks
        out = self.apply(self.global_(m, self.rules), args)
        assert self.ticks == ticks, f"{m} reads the clock"
        self.now = None
        return out

    def outside(self, c, m, args):
        opt = lambda v, f: {"v": NONE if v == "missing" else Some(f(v))}
        match c, m, args:
            case "#Tweet<tweetypie/federated/pureCoreData>", "fetch", [k, ()]:
                return opt(self.call("author", k), lambda u: {"user": u})
            case "#User<gizmoduck/composite>", "fetch", [k, ({"includeProtected": True}, ["Safety", "Labels"])]:
                field = lambda v, f: NONE if v is None else Some(f(v))
                return opt(self.call("account", k), lambda a: {
                    "safety": field(a[0], lambda s: {"nsfwUser": s[0], "nsfwAdmin": s[1]}),
                    "labels": field(a[1], lambda ls: {"labels": [{"labelValue": Enum(x)} for x in ls]})})
            case "#User<platform-manipulation/isHighPageRankV2>", "fetch", [k, ()]:
                return opt(self.call("highRank", k), lambda b: {"isHighPageRankUser": b})
            case "#User<platform-manipulation/isGreyBadge>", "fetch", [k, ()]:
                return opt(self.call("grey", k), lambda b: b)
            case "#<profile/timelines/userTimeline/edgeBySource>", "paginate", [("Begin", q)]:
                assert list(q) == ["source", "limit", "startAt", "direction"] and q["source"][0] == "#User"
                assert q["startAt"] is NONE and q["direction"] == "Descending"
                return {"data": [{"to": i} for i in self.call("page", q["source"][1], q["limit"])[:q["limit"]]]}
            case "tweetUtil", "originalTweetForRetweet", [k]:
                return self.call("original", k)
            case "#<visibility/baseTweetSafetyLabelMap>", "fetch", [k, ()]:
                return opt(self.call("labels", k), lambda ls: {
                    "labels": NONE if ls is None else Some(Map.fromkeys(map(Enum, ls)))})
            case "utils", "postOrQuotedPostHasMedia", [k]:
                return self.call("media", k)
            case "#<hmli/gizmoduckSetUserLabels>", "put", [u, gs]:
                text = ";".join(f"{g['id']},{g['labelValue']},{g['createdAtMsec']},"
                                f"{g['expiresAtMsec'].v if isinstance(g['expiresAtMsec'], Some) else '-'},"
                                f"{g['byUser']},{g['source'].v}" for g in gs)
                self.call("put", u, text)
                return UNIT
            case "LogIndex", "info", ["content_understanding_strato", text]:
                self.call("log", text)
                return UNIT
        raise AssertionError((c, m, args))

    def parse(self, kind, text):
        try:
            return self.typed(kind, json.loads(text))
        except (ValueError, KeyError, TypeError):
            raise Raised

    def typed(self, t, v):
        name, args = t
        if name == "rec":
            return {f: self.typed(u, v[f] if u[0] != "Option" else v.get(f)) for f, u in args}
        if name == "Seq":
            return [self.typed(args[0], x) for x in v]
        if name == "Option":
            return NONE if v is None else Some(self.typed(args[0], v))
        base = {"String": str, "Int": int, "Boolean": bool}.get(name)
        if base is None:
            return self.typed(self.types[name], v)
        if type(v) is not base:
            raise TypeError
        return v


# --- Random cases ------------------------------------------------------------------

POST_LABELS = ["NSFW_HIGH_PRECISION", "SOFT_NSFW", "SPAM", "GORE"]
USER_LABELS = ["POSSIBLY_NSFW_ACCOUNT", "NSFW_HIGH_PRECISION", "LOW_QUALITY"]
NOW = 1000 * DAY


def spell(rng, s):
    return rng.choice([s, s, s.lower(), "".join(w.title() for w in s.split("_"))])


def make_rule(rng, i):
    some = lambda xs, lo, hi: [spell(rng, x) for x in rng.sample(xs, rng.randint(lo, hi))]
    odd = lambda good, bad: rng.choice(bad) if rng.random() < 0.008 else good
    def cond():
        window = rng.choice([1, 2, 3, 5, 10])
        anyof = some(POST_LABELS[:3], 1, 2)
        return {"windowSize": odd(window, [0, 11]), "minimumMatchingPosts": odd(rng.randint(1, min(window, 3)), [0, 12, 11]),
                "maxPostAgeDays": odd(rng.choice([1, 30, 60]), [0, 61]), "mediaOnly": rng.choice([None, False, True]),
                "postLabels": {"anyOf": odd(anyof, [[], ["NOPE"]]), "allOf": some(POST_LABELS, 1, 1) if rng.random() < .15 else []}}
    return {"id": odd(f"r{i}", ["", "r0"]), "enabled": rng.random() < .93, "triggerPostLabels": odd(some(POST_LABELS[:3], 2, 3), [[], ["NOPE"]]),
            "maxTriggerPostAgeDays": odd(rng.choice([30, 60]), [0, 61]),
            "condition": {"anyOf": [{"allOf": [cond() for _ in range(rng.choice([1, 1, 2]))]} for _ in range(rng.choice([1, 2, 3]))]},
            "applyUserLabel": odd(spell(rng, rng.choice(USER_LABELS[:2])), ["LOW_QUALITY", "NOPE"]),
            "userLabelTtlDays": odd(rng.randint(1, 7), [0, 8]),
            "exclusions": {"nsfwUser": rng.random() < .4, "nsfwAdmin": rng.random() < .5,
                           "highPageRankOrGreyBadge": odd(rng.random() < .4, [None]), "userLabels": some(USER_LABELS, 0, 1)}}


def make_case(rng, n):
    fail = lambda v, p=0.012: "failed" if rng.random() < p else v
    lost = lambda v, p=0.05: "missing" if rng.random() < p else v
    ids = rng.sample(range(100, 160), 45)
    originals = {i: (rng.randint(200, 220) if rng.random() < .25 else i) for i in ids}
    ages = [0, 1, 5, 29, 30, 31, 59, 60, 61, 200]
    rules = [make_rule(rng, i) for i in range(rng.choice([1, 2, 3, 4]))]
    config = json.dumps({"rules": rules})
    if n % 10 == 0:
        config, rules = None, "default"
    elif rng.random() < .04:
        config, rules = rng.choice([("{", None), ('{"rules": 3}', None), ("failed", None)])
    dense = rng.choice([.3, .8])
    pick = lambda: [x for x in POST_LABELS if rng.random() < (dense if x[0] == "N" else dense / 2)]
    clock = [NOW]
    for _ in range(2):
        clock.append(clock[-1] + rng.choice([0, 10**6, 10**9, 600 * 10**9]))
    flags = [rng.random() < .15, rng.random() < .15]
    page = ids[:rng.choice([45, 45, 45, 4, 0])]
    return {
        "action": "Applied" if rng.random() < .96 else "Removed",
        "label": rng.choice(POST_LABELS[:1] * 3 + POST_LABELS[1:]), "post": ids[0], "clock": clock, "rules": rules, "config": config,
        "arms": {"SafetyLabelType": POST_LABELS, "UserLabelValue": USER_LABELS},
        "created": {i: NOW - rng.choice(ages[:5] * 4 + ages) * DAY + rng.choice([0, 0, -1, 10**9]) for i in ids if rng.random() < .97},
        "author": fail(lost(7)), "highRank": fail(lost(rng.random() < .15, .3)), "grey": fail(lost(rng.random() < .1, .3)),
        "account": fail(lost((flags if rng.random() < .9 else None,
                              rng.sample(USER_LABELS, rng.choice([0, 0, 0, 1])) if rng.random() < .9 else None))),
        "page": fail(page), "original": {i: fail(o, .002) for i, o in originals.items()},
        "labels": {o: fail(lost(pick() if rng.random() < .97 else None), .002) for o in sorted(set(originals.values()))},
        "media": {o: fail(rng.random() < .6, .002) for o in sorted(set(originals.values()))},
        "put": fail(True, .12), "log": fail(True, .12)}


# --- The same cases in Lean --------------------------------------------------------

DRIVER = r"""import AccountEvents
open AccountRules AccountEvents Lean
abbrev R := Except String
def list (f : Json → R α) (j : Json) : R (List α) := do return (← (← j.getArr?).mapM f).toList
def opt (f : Json → R α) (j : Json) : R (Option α) := if j.isNull then pure none else some <$> f j
def at_ (j : Json) (k : String) (f : Json → R α) : R α := do f (← j.getObjVal? k)
def answer (f : Json → R α) (j : Json) : R (Option α) := if j == "failed" then pure none else some <$> f j
def reply (f : Json → R α) (j : Json) : R (Reply α) :=
  if j == "failed" then pure .failed else if j == "missing" then pure .missing else .got <$> f j
def pair (f : Json → R α) (g : Json → R β) (j : Json) : R (α × β) := do return (← f (← j.getArrVal? 0), ← g (← j.getArrVal? 1))
def int : Json → R Int := Json.getInt?
def str : Json → R String := Json.getStr?
def flag : Json → R Bool := Json.getBool?
def jCond (j : Json) : R Cond := do
  let l ← j.getObjVal? "postLabels"
  return ⟨← at_ j "windowSize" int, ← at_ j "minimumMatchingPosts" int, ← at_ j "maxPostAgeDays" int, ← at_ j "mediaOnly" (opt flag),
    ⟨← at_ l "anyOf" (list str), ← at_ l "allOf" (list str)⟩⟩
def jRule (j : Json) : R Rule := do
  let x ← j.getObjVal? "exclusions"
  return ⟨← at_ j "id" str, ← at_ j "enabled" flag, ← at_ j "triggerPostLabels" (list str), ← at_ j "maxTriggerPostAgeDays" int,
    ← at_ (← j.getObjVal? "condition") "anyOf" (list (at_ · "allOf" (list jCond))), ← at_ j "applyUserLabel" str,
    ← at_ j "userLabelTtlDays" int, ⟨← at_ x "nsfwUser" flag, ← at_ x "nsfwAdmin" flag, ← at_ x "highPageRankOrGreyBadge" (opt flag),
      ← at_ x "userLabels" (list str)⟩⟩
def line : Act → String
  | .count n => s!"count {n}" | .author p => s!"author {p}" | .account u => s!"account {u}"
  | .highRank u => s!"highRank {u}" | .grey u => s!"grey {u}" | .page u n => s!"page {u} {n}"
  | .original p => s!"original {p}" | .labels p => s!"labels {p}" | .media p => s!"media {p}"
  | .put u gs => s!"put {u} " ++ ";".intercalate (gs.map fun g =>
      s!"{g.id},{g.label},{g.created},{(g.expires.map toString).getD "-"},{g.byUser},{g.source}")
  | .log t => s!"log {t}"
def report (j : Json) : R String := do
  let arms ← j.getObjVal? "arms"
  let a ← at_ arms "SafetyLabelType" (list str)
  let b ← at_ arms "UserLabelValue" (list str)
  let clock ← at_ j "clock" (list int)
  let created ← at_ j "created" (list (pair int int))
  let rules ← at_ j "rules" fun r => if r == "default" then pure (some defaultRules) else opt (list jRule) r
  let author ← at_ j "author" (reply int)
  let account ← at_ j "account" (reply fun x => do
    let (s, l) ← pair (opt (pair flag flag)) (opt (list str)) x; return (⟨s, l⟩ : Account))
  let highRank ← at_ j "highRank" (reply flag)
  let grey ← at_ j "grey" (reply flag)
  let page ← at_ j "page" (answer (list int))
  let original ← at_ j "original" (list (pair int (answer int)))
  let labels ← at_ j "labels" (list (pair int (reply (opt (list str)))))
  let media ← at_ j "media" (list (pair int (answer flag)))
  let put ← at_ j "put" (answer flag)
  let log ← at_ j "log" (answer flag)
  let config ← at_ j "config" (answer pure)
  let (r, s) := handle {
    arms := fun t => if t = "SafetyLabelType" then a else if t = "UserLabelValue" then b else []
    lower := fun s => String.ofList (s.toList.map Char.toLower)
    created := fun i => created.lookup i, parse := fun _ => rules, clock := fun n => (clock[n]?).getD 0
    config := config.map fun _ => "", author := fun _ => author, account := fun _ => account
    highRank := fun _ => highRank, grey := fun _ => grey, page := fun _ n => page.map (List.take n.toNat)
    original := fun i => (original.lookup i).getD none, labels := fun i => (labels.lookup i).getD .missing
    media := fun i => (media.lookup i).getD none, put := fun _ _ => put.isSome, log := fun _ => log.isSome
    } ⟨← at_ j "action" str, ← at_ j "label" str, ← at_ j "post" int⟩ {}
  let W : World := {
    arms := fun t => if t = "SafetyLabelType" then a else if t = "UserLabelValue" then b else []
    now := (clock[0]?).getD 0, created := fun i => created.lookup i, lower := fun s => String.ofList (s.toList.map Char.toLower)
    json := fun t _ => if t = "RuleConfig" then rules.map encConfig else none }
  let posts := (labels.filterMap fun (k, l) => match l with
    | .got (some ls) => some (.tup (.set (ls.map .str)) (.bool (((media.lookup k).join).getD false)))
    | _ => none).take 12
  let show1 : Res → String
    | .ok (.int n) => toString n
    | .ok (.list vs) => ",".intercalate (vs.map fun v => match v with | .str s => s | _ => "?")
    | _ => "stuck"
  let label ← at_ j "label" str
  let tests := if config.isNone then "tests -" else s!"tests {show1 (run W 20 "maxWindowSize" [encRules (rules.getD [])])} " ++
    s!"{show1 (run W 20 "maxScanSizeForTest" [.str ""])} " ++ show1 (run W 20 "evaluateForTest" [.str "", .str label,
      .bool false, .bool true, .bool false, .set [.str "low_quality"], .list posts])
  return "|".intercalate ((match r with | .ok _ => "ok" | .error .raised => "raised" | _ => "stuck") :: s.trace.map line ++ [tests])
def main (args : List String) : IO Unit := do
  for l in ← IO.FS.lines args.head! do
    match Json.parse l >>= report with
    | .ok s => IO.println s
    | .error e => throw (IO.userError e)
"""


def as_json(case):
    """One line. Tables with integer keys become lists of pairs."""
    return json.dumps({k: list(v.items()) if isinstance(v, dict) and k != "arms" else v for k, v in case.items()})


def compare(folder, cases, want):
    """Run the cases through `handle` and `AccountRules.run`, and stop at the first difference."""
    (folder / "Driver.lean").write_text(DRIVER)
    (folder / "cases.jsonl").write_text("".join(as_json(c) + "\n" for c in cases))
    got = [line.split("|") for line in run_lean(folder, "--run", "Driver.lean", "cases.jsonl").splitlines()]
    if len(got) != len(cases):
        raise SystemExit(f"{len(got)} results for {len(cases)} cases")
    for n, (g, (end, trace, tests)) in enumerate(zip(got, want)):
        if g != [end, *trace, tests]:
            raise SystemExit(f"case {n} differs\n source: {[end, *trace, tests]}\n lean:   {g}\n {cases[n]}")


def run_lean(folder, *args):
    done = subprocess.run(["lean", *args], cwd=folder, text=True, env={**os.environ, "LEAN_PATH": str(folder)},
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        raise SystemExit(f"lean {args[-1]} failed:\n{done.stdout[:6000]}")
    return done.stdout


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    root, src = Path(sys.argv[1]), {}
    for path, digest in DIGESTS.items():
        data = (root / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"unexpected source: {path}")
        src[path] = data.decode()

    model = (ROOT / "AccountEvents.lean").read_text()
    for name, path in ("processor", PROCESSOR), ("forwarder", FORWARDER):
        if model.count(f'strato_events {name} r##"{src[path]}"##') != 1:
            raise SystemExit(f"AccountEvents.lean does not embed {path} exactly")
    if (ROOT / "AccountRules.lean").read_text().count(f'strato_file prog r##"{src[RULES]}"##') != 1:
        raise SystemExit(f"AccountRules.lean does not embed {RULES} exactly")
    print("embedded texts are the upstream processor, forwarder and rules")

    machine = Machine(Parser(src[RULES]).file(), Parser(src[PROCESSOR]).file())
    rng = random.Random(706805)
    cases = [make_case(rng, n) for n in range(CASES)]
    want = [(*machine.run(c), machine.tests()) for c in cases]

    names = re.findall(r"^theorem ([\w.]+)", model, re.M)
    with TemporaryDirectory(prefix="account-events-") as folder:
        folder = Path(folder)
        for name in "AccountRules", "AccountEvents":
            (folder / f"{name}.lean").write_text((ROOT / f"{name}.lean").read_text())
            run_lean(folder, "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean")
        compare(folder, cases, want)
        (folder / "Axioms.lean").write_text("import AccountEvents\n" + "".join(f"#print axioms AccountEvents.{n}\n" for n in names))
        out = run_lean(folder, "Axioms.lean")

    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    if used - ALLOWED_AXIOMS or out.count("'AccountEvents.") != len(names):
        raise SystemExit(f"axiom report: {sorted(used)}")
    print(f"{len(names)} theorems checked, axioms used: {', '.join(sorted(used))}")

    runs = [(end, trace) for end, trace, _ in want]
    wrote = [t for _, t in runs if any(a.startswith("put") for a in t)]
    has = lambda t, word: any(a.startswith(word) for a in t)
    kinds = {
        "write a label": len(wrote), "write two labels": sum(any(a.startswith("put") and ";" in a for a in t) for t in wrote),
        "fail": sum(e == "raised" for e, _ in runs), "fail after the write": sum(e == "raised" for e, t in runs if has(t, "log")),
        "look up media": sum(has(t, "media") for _, t in runs), "have no valid rules": sum(has(t, "count") for _, t in runs),
        "fetch posts and write nothing": sum(e == "ok" and has(t, "page") and not has(t, "put") for e, t in runs)}
    if min(kinds.values()) < 5:
        raise SystemExit(f"the cases miss a branch: {kinds}")
    print(f"{len(cases)} random events agree call for call: " + ", ".join(f"{v} {k}" for k, v in kinds.items()))
    labelled = sum(t[-1] not in "- " and not t[-1].isdigit() for _, _, t in want)
    print(f"evaluateForTest, maxScanSizeForTest and maxWindowSize agree too: evaluateForTest returns labels in {labelled}")


if __name__ == "__main__":
    main()
