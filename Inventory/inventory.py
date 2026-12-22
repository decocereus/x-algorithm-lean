"""Derive the file inventory and the home-mixer wiring from the pinned source tree.

Everything here is recomputed from source bytes. Nothing in this file decides
whether something is proved. See VerifyAll.py for evidence.
"""
from functools import cached_property
from hashlib import sha1, sha256
from itertools import product
from pathlib import Path
import ast
import json
import os
import re

COMMIT = "706805eb64838b32149655d53aad106794f71122"
# Root tree object of COMMIT. Matching it authenticates every path, byte and mode.
TREE = "a14ba98a66f681c9389af3d1bf82cb2867f2e428"
COLUMNS = ("path", "sha256", "lines", "lang", "kind", "area", "functions")

PIPELINES = ["for_you_candidate_pipeline", "phoenix_candidate_pipeline",
             "ranked_following_candidate_pipeline", "following_candidate_pipeline",
             "reverse_chron_posts_pipeline", "phoenix_scores_pipeline"]
# Execution order in candidate-pipeline/candidate_pipeline.rs, execute_stages.
STAGES = ["query_hydrators", "dependent_query_hydrators", "sources", "hydrators", "filters",
          "scorers", "selector", "post_selection_hydrators", "post_selection_filters",
          "side_effects"]


def git_tree(root):
    """The git object ID of a directory, computed without git."""
    def blob(data):
        return sha1(b"blob %d\0" % len(data) + data).digest()

    def tree(path):
        entries = []
        for entry in os.scandir(path):
            if path == str(root) and entry.name == ".git":
                continue
            if entry.is_symlink():
                row = (entry.name, b"120000", blob(os.readlink(entry.path).encode()))
            elif entry.is_dir():
                row = (entry.name + "/", b"40000", tree(entry.path))
            else:
                mode = b"100755" if entry.stat().st_mode & 0o100 else b"100644"
                row = (entry.name, mode, blob(Path(entry.path).read_bytes()))
            entries.append(row)
        entries.sort(key=lambda e: e[0].encode())
        body = b"".join(m + b" " + n.rstrip("/").encode() + b"\0" + h for n, m, h in entries)
        return sha1(b"tree %d\0" % len(body) + body).digest()
    return tree(str(root)).hex()


# --- Rust text ---------------------------------------------------------------

TOKEN = re.compile(r'//[^\n]*|/\*.*?\*/|b?r(#*)".*?"\1|b?"(?:\\.|[^"\\])*"|b?\'(?:\\[^\n]+?|[^\\\'\n])\'', re.S)
PAIRS = {"(": ")", "[": "]", "{": "}"}


def blank(text):
    return re.sub(r"[^\n]", " ", text)


def close(mask, start):
    """Index just past the bracket matching the one at start."""
    stack = []
    for i in range(start, len(mask)):
        if mask[i] in PAIRS:
            stack.append(PAIRS[mask[i]])
        elif stack and mask[i] == stack[-1]:
            stack.pop()
            if not stack:
                return i + 1
    raise ValueError("unbalanced source")


def squash(text):
    return " ".join(text.split())


class Rust:
    """Source with comments and #[cfg(test)] items blanked. `mask` also blanks strings."""

    def __init__(self, text):
        self.mask = TOKEN.sub(lambda m: blank(m[0]), text)
        self.text = TOKEN.sub(lambda m: blank(m[0]) if m[0][:2] in ("//", "/*") else m[0], text)
        for m in reversed(list(re.finditer(r"#\[cfg\(test\)\]", self.mask))):
            stop = self.item_end(m.end())
            for name in ("mask", "text"):
                s = getattr(self, name)
                setattr(self, name, s[:m.start()] + blank(s[m.start():stop]) + s[stop:])

    def item_end(self, start):
        """End of the item, field, variant or match arm that an attribute applies to."""
        while m := re.compile(r"\s*#\[").match(self.mask, start):
            start = close(self.mask, m.end() - 1)
        head = re.compile(r"\s*(?:pub\s*(?:\([^)]*\))?\s+)?(\w+)(\s+(?:unsafe\s+)?fn\b)?").match(self.mask, start)
        word = "fn" if head and head[2] else head[1] if head else ""
        braced = word in ("fn", "mod", "impl", "struct", "enum", "trait", "unsafe", "async", "extern")
        value = word in ("const", "static", "use", "let", "type")
        i = start
        while i < len(self.mask):
            c = self.mask[i]
            if c in PAIRS:
                i = close(self.mask, i)
                if c == "{" and not value:
                    return i
                continue
            if c == ";" or c in ")]}" or (c == "," and not braced and not value):
                return i + (c in ";,")
            i += 1
        return i

    def line(self, pos):
        return self.mask.count("\n", 0, pos) + 1

    def functions(self):
        return re.findall(r"\bfn\s+(\w+)", self.mask)

    def body(self, name, start=0, stop=None):
        """(position, text) of the braces after `fn name`, or None."""
        m = re.compile(rf"\bfn\s+{name}\b").search(self.mask, start, stop or len(self.mask))
        if not m:
            return None
        brace = self.mask.index("{", m.end())
        return m.start(), self.text[brace + 1:close(self.mask, brace) - 1]

    def items(self, start):
        """Split the bracketed list opening at start on its top-level commas."""
        end, begin, depth, out = close(self.mask, start) - 1, start + 1, 0, []
        for i in range(start + 1, end):
            c = self.mask[i]
            depth += (c in "([{") - (c in ")]}")
            if c == "," and depth == 0:
                out.append((begin, self.text[begin:i]))
                begin = i + 1
        out.append((begin, self.text[begin:end]))
        return [(self.line(b + len(t) - len(t.lstrip())), t.strip()) for b, t in out if t.strip()]

    def module_level(self, pattern):
        """(match, whether it is conditional) for each match of pattern in the code outside every brace."""
        for m in re.finditer(pattern, self.mask):
            before = self.mask[:m.start()]
            if before.count("{") == before.count("}"):
                yield m, "cfg" in before[max(before.rfind(";"), before.rfind("}")) + 1:]

    def uses(self):
        """(name, path, whether it is conditional) of every module-level import. The name of a glob import is `*`."""
        out = []

        def walk(prefix, tree, conditional):
            head, brace, _ = tree.partition("{")
            if brace:
                for _, part in Rust(tree).items(len(head)):
                    walk(prefix + head, part, conditional)
                return
            path, _, name = (prefix + tree).partition(" as ")
            path = path.removesuffix("::self")
            out.append((name or path.split("::")[-1], path, conditional))
        for m, conditional in self.module_level(r"\buse\s+([^;]+);"):
            walk("", re.sub(r"\s*(::|[{},])\s*", r"\1", squash(m[1])), conditional)
        return out

    def binding(self, name):
        """What name means at module level: ("const", value) or ("use", path). It must be declared there exactly once,
        without a `cfg`. A glob import is never followed: an explicit declaration hides it, and without one the meaning is unclear."""
        found = [("use", path, conditional) for n, path, conditional in self.uses() if n == name]
        for m, conditional in self.module_level(rf"\b(const|static|fn|mod|struct|enum|union|trait|type|crate)\s+{name}\b"):
            constant = re.compile(r"\s*:\s*usize\s*=(?!=)").match(self.mask, m.end())
            if m[1] == "const" and constant:
                found.append(("const", squash(self.text[constant.end():self.item_end(m.start()) - 1]), conditional))
            else:
                found.append((m[1], "", conditional))
        if len(found) != 1 or found[0][2]:
            raise ValueError(f"{name} has {len(found)} explicit declarations, {sum(f[2] for f in found)} of them conditional")
        return found[0][:2]


# --- Python and Scala items ----------------------------------------------------
# Used only to decide whether a text that Lean parsed is a whole upstream item. Anything
# these readers are unsure about counts as no evidence.

class Python:
    """Definitions and statements of one file, as character ranges of whole lines."""

    def __init__(self, text):
        if "\r" in text:
            raise ValueError("unusual line ends")
        self.text, self.tree, self.starts = text, ast.parse(text), [0]
        for line in text.split("\n"):
            self.starts.append(min(self.starts[-1] + len(line) + 1, len(text)))

    def span(self, node):
        first = min([node.lineno, *(d.lineno for d in getattr(node, "decorator_list", []))])
        return self.starts[first - 1], self.starts[node.end_lineno]

    def bindings(self, name, node=None):
        """Every place that binds name, at any depth."""
        return [n for n in ast.walk(node or self.tree)
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and n.name == name
                or isinstance(n, ast.Name) and isinstance(n.ctx, (ast.Store, ast.Del)) and n.id == name
                or isinstance(n, ast.alias) and (n.asname or n.name.split(".")[0]) == name]

    def whole(self, span):
        """Whether span is a run of complete statements that stand side by side in the file or a class."""
        def look(body):
            inside = [n for n in body if span[0] <= self.span(n)[0] and self.span(n)[1] <= span[1]]
            if inside:
                return (all(n in inside or self.span(n)[1] <= span[0] or span[1] <= self.span(n)[0] for n in body)
                        and self.span(inside[0])[0] == span[0] and self.span(inside[-1])[1] == span[1])
            return any(look(n.body) for n in body if isinstance(n, ast.ClassDef)
                       and self.span(n)[0] < span[0] and span[1] <= self.span(n)[1])
        return span == (0, len(self.text)) or look(self.tree.body)

    def called(self, call, spans):
        """Names of the items that running `f` or `C.m` from the texts at spans runs."""
        def within(node):
            return any(a <= self.span(node)[0] and self.span(node)[1] <= b for a, b in spans)
        *outer, name = call.split(".")
        found = self.bindings(outer[0] if outer else name)
        if len(found) != 1 or not within(found[0]):
            return set()
        if not outer:
            return {name} if isinstance(found[0], ast.FunctionDef) else set()
        if not isinstance(found[0], ast.ClassDef):
            return set()
        methods = self.bindings(name, found[0])
        if len(methods) != 1 or methods[0] not in found[0].body or not isinstance(methods[0], ast.FunctionDef):
            return set()
        # `forward` alone does not say whose, unless the file has only one.
        return {call} | ({name} if len(self.bindings(name)) == 1 else set())

    def parts(self, name):
        """What has to run before the item called name counts: every method of a class, or else the item."""
        found = self.bindings(name)
        if len(found) != 1 or not isinstance(found[0], ast.ClassDef):
            return {name}
        rest = [n for n in found[0].body if not isinstance(n, ast.FunctionDef)
                and not (isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant))]
        # A field or a nested class is not run by any call, so such a class never counts.
        return {f"{name}.{n.name}" for n in found[0].body if isinstance(n, ast.FunctionDef)} if not rest else {name}


SCALA_TOKEN = re.compile(r'//[^\n]*|/\*.*?\*/|""".*?"""|"(?:\\.|[^"\\\n])*"|\'(?:\\[^\n]+?|[^\\\'\n])\'', re.S)
SCALA_WORDS = r"(?:private|protected|override|final|implicit|lazy|abstract|sealed)"
SCALA_MEMBER = re.compile(rf"\s*(?:{SCALA_WORDS}(?:\[\w+\])?\s+)*(?:def|val)\s+(\w+)\b")
# What may follow a complete member. Anything else could be the rest of its last expression.
SCALA_NEXT = re.compile(rf"\s*(?:$|\}}|@|(?:{SCALA_WORDS}|def|val|var|type|class|case\s+class|object|case\s+object|trait|import)\b)")


class Scala:
    """Members of one file. `mask` has comments, strings and characters blanked."""

    def __init__(self, text):
        for m in SCALA_TOKEN.finditer(text):
            if m[0].startswith("/*") and "/*" in m[0][2:]:
                raise ValueError("nested comment")
        self.mask = SCALA_TOKEN.sub(lambda m: blank(m[0]), text)

    def has_body(self, at):
        """Whether the definition whose name ends at `at` has a body. An abstract member has none.

        Doubt counts as a body, which can only make a name ambiguous."""
        def past(opening):
            try:
                return close(self.mask, opening)
            except ValueError:
                return len(self.mask)
        while m := re.compile(r"\s*[(\[]").match(self.mask, at):
            at = past(m.end() - 1)
        while at < len(self.mask):
            c = self.mask[at]
            if c in "([":
                at = past(at)
                continue
            if c == "=" and self.mask[at + 1:at + 2] != ">" or c == "{":
                return True
            if c in "};" or c == "\n" and not re.compile(r"\s*[={:]").match(self.mask, at):
                return False
            at += 1
        return True

    def definitions(self, name):
        """Where name is defined with a body, at any depth."""
        return [m.start() for m in re.finditer(rf"\b(?:def|val|var|object|class|trait)\s+{re.escape(name)}\b", self.mask)
                if self.has_body(m.end()) or re.match(r"object|class|trait", m[0])]

    def member(self, span, unique=True):
        """The name of the one member that span holds, or None. It must not be defined elsewhere in the
        file, unless `unique` is false."""
        head = SCALA_MEMBER.match(self.mask[span[0]:span[1]])
        if not head or not SCALA_NEXT.match(self.mask, span[1]):
            return None
        found = self.definitions(head[1])
        inside = [at for at in found if span[0] <= at < span[1]]
        return head[1] if len(inside) == 1 and (len(found) == 1 or not unique) else None


# --- Classification ----------------------------------------------------------

def language(path):
    name = path.rsplit("/", 1)[-1]
    if name in ("BUILD", "Dockerfile", "LICENSE", "NOTICE", ".gitignore"):
        return name.lstrip(".").lower()
    return name.rsplit(".", 1)[1] if "." in name else "none"


def file_kind(path, lang):
    parts = path.split("/")
    name = parts[-1]
    if (re.search(r"(^|_)(tests?|fixtures)\.\w+$|^test_|^conftest|_oracle", name)
            or {"tests", "test", "testdata", "golden_corpus", "proptest", "fixtures",
                "integrationtest", "loadtest"} & set(parts[:-1])):
        return "test"
    if lang in ("md", "rst", "license", "notice", "jpg", "txt"):
        return "document"
    if lang in ("proto", "thrift", "gql", "g") or path.startswith("thunder/schema/") or "/gen/" in path:
        return "schema"
    if lang in ("build", "bazel", "toml", "lock", "dockerfile", "gitignore", "json", "yaml", "yml",
                "ini", "xml", "typed", "none"):
        return "config"
    return "code"


def functions(path, lang, text):
    """Non-test function definitions, or None where this parser does not read the language."""
    if lang == "rs":
        return Rust(text).functions()
    if lang == "py":
        try:
            tree = ast.parse(text)
        except SyntaxError:
            return re.findall(r"^\s*(?:async\s+)?def\s+(\w+)", text, re.M)
        return [n.name for n in ast.walk(tree)
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    if lang == "scala":
        return re.findall(r"\bdef\s+(\w+)", re.sub(r"//[^\n]*|/\*.*?\*/", "", text, flags=re.S))
    return None


# --- Conditions at published defaults -----------------------------------------

def negate(value):
    return not value if isinstance(value, bool) else value[1] if value[0] == "!" else ("!", value)


def join(op, values):
    """`&&` or `||` of conditions, with constants folded."""
    stop, out = op == "||", []
    for value in values:
        if value is stop:
            return stop
        if value is not (not stop):
            out += value[1:] if value[0] == op else [value]
    return (not stop) if not out else out[0] if len(out) == 1 else (op, *out)


def atoms(cond):
    if isinstance(cond, bool):
        return []
    if cond[0] == "atom":
        return [cond[1]]
    return list(dict.fromkeys(a for part in cond[1:] for a in atoms(part)))


def settle(cond):
    """True or False if every truth assignment to the atoms gives that value, else None."""
    def value(c, row):
        if isinstance(c, bool):
            return c
        if c[0] == "atom":
            return row[c[1]]
        if c[0] == "!":
            return not value(c[1], row)
        return (all if c[0] == "&&" else any)(value(part, row) for part in c[1:])
    names = atoms(cond)
    if len(names) > 14:
        raise ValueError(f"too many conditions: {names}")
    seen = {value(cond, dict(zip(names, row))) for row in product((False, True), repeat=len(names))}
    return seen.pop() if len(seen) == 1 else None


def show(cond, inner=False):
    if isinstance(cond, bool):
        return str(cond).lower()
    if cond[0] == "atom":
        return cond[1]
    if cond[0] == "!":
        text = show(cond[1], True)
        bare = cond[1][0] != "atom" or not re.search(r" (?:[=!<>]=|[<>]) ", re.sub(r"\([^()]*\)", "()", text))
        return "!" + (text if bare else f"({text})")
    text = f" {cond[0]} ".join(show(part, True) for part in cond[1:])
    return f"({text})" if inner else text


# Methods whose result is empty when the receiver is empty.
KEEPS_EMPTY = {"iter", "into_iter", "filter", "filter_map", "flat_map", "map", "collect", "copied", "cloned"}
# Statements that cannot fill an empty vector.
KEEPS_EMPTY_IN_PLACE = {"sort", "sort_unstable", "dedup"}


class Conditions:
    """Partial evaluation of `enable` with every parameter at its published default.

    The result is True, False or a formula over atoms. An atom is source text this
    evaluator does not interpret: a request field, hydrated data, a decider, the
    deployment environment or a random draw. Nothing is assumed about an atom, so
    True and False hold for every request. Unknown syntax becomes an atom or, for
    a statement, an error. It never becomes True or False.
    """

    def __init__(self, sources, params):
        self.sources, self.params = sources, params
        self.used, self.helpers = {}, {}
        self.links = {}  # (file, name as written at the call): file that defines it.

    def helper(self, name, module, here):
        def find(path):
            hit = re.search(rf"\bfn\s+{name}\b", self.sources[path].mask)
            return path if hit else None
        if module and module not in ("self", "Self", "crate", "super"):
            paths = [p for p in self.sources if Path(p).stem == module
                     or p.endswith(f"/{module}/mod.rs") or p.startswith(f"home-mixer/{module}/")]
        else:
            paths = [here] if find(here) else list(self.sources)
        found = [p for p in paths if find(p)]
        return found[0] if len(found) == 1 else None

    def enter(self, name, module, here, depth):
        """The file and body of a helper that is defined once, or None."""
        path = self.helper(name, module, here)
        if path is None or depth > 8:
            return None
        _, body = self.sources[path].body(name)
        self.helpers[f"{path}::{name}"] = squash(body)
        self.links[here, f"{module}::{name}" if module else name] = path
        return path, body

    # Statements.

    @staticmethod
    def statements(body):
        """Top-level statements. The last entry is the tail expression."""
        out, begin, i = [], 0, 0
        while i < len(body):
            if body[i] in PAIRS:
                i = close(body, i)
                if body[i - 1] == "}" and re.match(r"\s*if\b", body[begin:i]) and not re.match(r"\s*else\b", body[i:]):
                    out.append(body[begin:i].strip())
                    begin = i
                continue
            if body[i] == ";":
                out.append(body[begin:i].strip())
                begin = i + 1
            i += 1
        tail = body[begin:].strip()
        if not tail and out and out[-1].endswith("}"):
            tail = out.pop()  # The body ends in `if … else …`.
        return out + [tail]

    LET = re.compile(r"let\s+(?:mut\s+)?(\w+)\s*(?::[^=]*)?=\s*(?!=)(.*)", re.S)

    def block(self, body, here, depth=0, env=None):
        """The Boolean that a function body returns."""
        return self.sequence(self.statements(body), here, depth, dict(env or {}))

    def sequence(self, statements, here, depth, env):
        *steps, tail = statements
        for i, step in enumerate(steps):
            if m := self.LET.fullmatch(step):
                env[m[1]] = self.close_over(m[2], env)
                self.scan(m[2], here, depth)
                continue
            guard = re.match(r"if\b", step)
            brace = self.top_brace(step) if guard else -1
            m = re.fullmatch(r"\{\s*return\s+(.*?);?\s*\}", step[brace:], re.S) if guard else None
            if not m or re.match(r"if\s+let\b", step):
                raise ValueError(f"{here}: cannot read statement {squash(step)!r}")
            test = self.expr(step[2:brace], here, depth, env)
            then = self.expr(m[1], here, depth, env)
            rest = self.sequence([*steps[i + 1:], tail], here, depth, env)
            return join("||", [join("&&", [test, then]), join("&&", [negate(test), rest])])
        return self.expr(tail, here, depth, env)

    @staticmethod
    def top_brace(text):
        i = 0
        while text[i] != "{":
            i = close(text, i) if text[i] in PAIRS else i + 1
        return i

    @staticmethod
    def close_over(text, env):
        """Replace local names by their definitions."""
        def put(m):
            value = env[m[0]].strip()
            return value if re.fullmatch(r"&?[\w.:]+(\([^()]*\))?", value) else f"({value})"
        if not env:
            return text
        return re.sub(rf"(?<![\w.:|])(?:{'|'.join(env)})\b(?!\s*(?:\(|::))", put, text)

    def scan(self, text, here, depth):
        """Record every parameter and helper that uninterpreted text reads."""
        for name in re.findall(r"\.\s*get\(\s*(?:params::)?(\w+)\s*,?\s*\)", text):
            if name in self.params:
                self.used[name] = self.params[name]
        for module, name in re.findall(r"(?:(\w+)::)?\b([a-z]\w*)\(\s*&?query\s*\)", text):
            if found := self.enter(name, module, here, depth):
                self.scan(found[1], found[0], depth + 1)

    # Expressions.

    @staticmethod
    def split(text, op):
        parts, depth, begin, i = [], 0, 0, 0
        while i < len(text):
            depth += (text[i] in "([{") - (text[i] in ")]}")
            if depth == 0 and text.startswith(op, i):
                parts.append(text[begin:i])
                begin = i = i + 2
                continue
            i += 1
        return parts + [text[begin:]]

    PARAM = r"(?:&?(?:query|self)\.)?params\.get\((?:params::)?(\w+)\)"

    def expr(self, text, here, depth, env):
        text = text.strip()
        # `&&` inside these belongs to a subexpression.
        if not re.match(r"(?:move\s*)?\||\{|(?:if|match|let|return|unsafe|loop|while|for)\b", text):
            for op in ("||", "&&"):
                parts = self.split(text, op)
                if len(parts) > 1:
                    return join(op, [self.expr(p, here, depth, env) for p in parts])
        if text.startswith("!"):
            return negate(self.expr(text[1:], here, depth, env))
        if text.startswith("(") and close(text, 0) == len(text):
            return self.expr(text[1:-1], here, depth, env)
        if text in ("true", "false"):
            return text == "true"
        if text in env:
            return self.expr(env[text], here, depth, {})
        text = self.close_over(text, env)
        flat = re.sub(r"\s+", "", text)
        m = re.fullmatch(self.PARAM + r"(>0|\.is_empty\(\)|\.contains\(.*\))?", flat)
        if m and m[1] in self.params:
            default = self.used[m[1]] = self.params[m[1]]
            if m[2] == ">0" and re.fullmatch(r"[\d_.]+", default):
                return float(default.replace("_", "")) > 0
            if m[2] == ".is_empty()" and re.fullmatch(r'"[^"]*"|vec!\[.*\]', default, re.S):
                return default in ('""', "vec![]")
            if m[2] and m[2].startswith(".contains") and default == "vec![]":
                return False
            if m[2] is None and default in ("true", "false"):
                return default == "true"
        m = (re.fullmatch(r"(?:(\w+)::)?(\w+)\(&?query\)", flat)
             or re.fullmatch(r"(query|self)\.(\w+)\(\)", flat))
        if m:
            module = "query" if m[1] == "self" else m[1]
            if found := self.enter(m[2], module, here, depth):
                body = re.sub(r"\bself\b", "query", found[1]) if module == "query" else found[1]
                return self.block(body, found[0], depth + 1)
        for suffix, value in ((r"\.is_empty\(\)", True), (r"\.any\([^()]*\)", False)):
            m = re.fullmatch(rf"(.*){suffix}", text, re.S)
            if m and self.empty(m[1], here, depth, {}):
                return value
        self.scan(text, here, depth)
        return ("atom", squash(text).replace(" .", "."))

    def empty(self, text, here, depth, env):
        """Whether text is a collection or iterator that has no elements at the defaults."""
        text = text.strip()
        if text in env:
            return self.empty(env[text], here, depth, {})
        links = []
        while m := re.search(r"\.\s*(\w+)\s*\($", text[:self.last_open(text) + 1]) if text.endswith(")") else None:
            links.append((m[1], text[self.last_open(text) + 1:-1]))
            text = text[:m.start()].strip()
        for name, arg in links:  # Outermost first.
            if name not in KEEPS_EMPTY:
                return False
            m = re.fullmatch(r"\s*(?:move\s+)?\|\w+\|(.*)", arg, re.S) if name == "filter" else None
            if m:
                body = m[1].strip()
                body = body[1:-1] if body.startswith("{") and close(body, 0) == len(body) else body
                if settle(self.expr(body, here, depth, env)) is False:
                    return True
        m = re.fullmatch(r"(?:(\w+)::)?(\w+)\((.*)\)", text, re.S)
        if not m or not re.search(r"\bquery\b", m[3]) or not (found := self.enter(m[2], m[1], here, depth)):
            return False
        *steps, tail = self.statements(found[1])
        inner = {}
        for step in steps:
            if m := self.LET.fullmatch(step):
                inner[m[1]] = self.close_over(m[2], inner)
            elif not ((m := re.fullmatch(r"(\w+)\.(\w+)\(\)", step)) and m[2] in KEEPS_EMPTY_IN_PLACE):
                return False
        return self.empty(tail, found[0], depth + 1, inner)

    @staticmethod
    def last_open(text):
        """Where the bracket that closes at the end of text opens."""
        depth = 0
        for i in range(len(text) - 1, -1, -1):
            depth += (text[i] in ")]}") - (text[i] in "([{")
            if depth == 0:
                return i
        raise ValueError("unbalanced source")


# --- The pinned tree ----------------------------------------------------------

class Source:
    def __init__(self, root, areas):
        self.root, self.areas, self.readers = Path(root), areas, {}

    @cached_property
    def paths(self):
        return sorted(str(p.relative_to(self.root)) for p in self.root.rglob("*")
                      if (p.is_symlink() or p.is_file()) and p.relative_to(self.root).parts[0] != ".git")

    def text(self, path):
        return (self.root / path).read_text(errors="replace")

    def area(self, path):
        best = max((p for a in self.areas for p in a["paths"]
                    if path == p or (p.endswith("/") and path.startswith(p))), key=len, default=None)
        if best is None:
            raise ValueError(f"No area covers {path}")
        return next(a["id"] for a in self.areas if best in a["paths"])

    def files(self):
        rows = []
        for path in self.paths:
            if (self.root / path).is_symlink():
                target = os.readlink(self.root / path).encode()
                rows.append({"path": path, "sha256": sha256(target).hexdigest(), "lines": "0",
                             "lang": "link", "kind": file_kind(path, "yml"),
                             "area": self.area(path), "functions": "-"})
                continue
            data = (self.root / path).read_bytes()
            lang = language(path)
            kind = file_kind(path, lang)
            names = functions(path, lang, data.decode(errors="replace"))
            rows.append({"path": path, "sha256": sha256(data).hexdigest(),
                         "lines": str(data.count(b"\n")), "lang": lang, "kind": kind,
                         "area": self.area(path),
                         "functions": "-" if names is None else str(len(names))})
        return rows

    @cached_property
    def rust(self):
        return {p: Rust(self.text(p)) for p in self.paths
                if p.startswith("home-mixer/") and p.endswith(".rs")}

    def params(self):
        text = self.rust["home-mixer/params/param.rs"].text
        return {m[1]: m[3].strip().rstrip(",").strip() for m in re.finditer(
            r'param!\(\s*(\w+),\s*([^,"]+),\s*"[^"]*",\s*(.*?)\s*\);', text, re.S)}

    def implementations(self):
        """Every component type, where it is implemented and its raw `enable` body."""
        kinds = r"(?:TwoPhaseHydrator|CachedHydrator|QueryHydrator|Hydrator|Source|Filter|Scorer|Selector|SideEffect)"
        found = {}
        for path, src in self.rust.items():
            for m in re.finditer(rf"\bimpl\s+({kinds})<[^{{]*?>\s+for\s+(\w+)\s*{{", src.mask):
                end = close(src.mask, m.end() - 1)
                enable = src.body("enable", m.start(), end)
                found[m[2]] = {"file": path, "line": src.line(enable[0] if enable else m.start()),
                               "trait": m[1], "enable": enable[1] if enable else "true"}
        return found

    def pipelines(self):
        impls, params = self.implementations(), self.params()
        out, wired = {}, set()

        def component(name, line):
            info = impls[name]
            wired.add(name)
            cond = Conditions(self.rust, params)
            left = cond.block(info["enable"], info["file"])
            value = settle(left)
            row = {"name": name, "wired_at": line, "file": info["file"], "line": info["line"],
                   "enable": squash(info["enable"]),
                   "at_defaults": {True: "on", False: "off", None: "request"}[value]}
            if value is None:
                row["when"] = show(left)
            if cond.used:
                row["defaults"] = dict(sorted(cond.used.items()))
            if cond.helpers:
                row["helpers"] = dict(sorted(cond.helpers.items()))
            return row

        for stem in PIPELINES:
            path = f"home-mixer/candidate_pipeline/{stem}.rs"
            src = self.rust[path]
            impl = re.search(r"\bimpl\s+CandidatePipeline<[^{]*?>\s+for\s+(\w+)\s*{", src.mask)
            stages = {}
            for stage in STAGES:
                method = src.body(stage, impl.start())
                if stage == "selector":
                    name = re.search(r"\bselector:\s*(\w+),", src.mask)[1]
                    stages[stage] = [component(name, src.line(method[0]))]
                    continue
                if method is None and stage == "dependent_query_hydrators":
                    stages[stage] = []  # Trait default.
                    continue
                if squash(method[1]) == "&[]":
                    stages[stage] = []
                    continue
                if not re.search(rf"\bself\s*\.{stage}\b", method[1]):
                    raise ValueError(f"{path}: cannot follow {stage}")
                lists = list(re.finditer(rf"\b{stage}\s*:\s*(?:[^=;{{}}]*?=\s*)?(?:Arc::new\(\s*)?vec!\s*\[", src.mask))
                if len(lists) != 1:
                    raise ValueError(f"{path}: expected one list for {stage}, found {len(lists)}")
                stages[stage] = [component(self.resolve(src, item, impls), line)
                                 for line, item in src.items(lists[0].end() - 1)]
            out[impl[1]] = {"file": path, "result_size": self.limit(path), "stages": stages}

        folders = ("sources", "query_hydrators", "candidate_hydrators", "filters", "scorers",
                   "selectors", "side_effects")
        unwired = sorted(f"{n} ({i['file']})" for n, i in impls.items()
                         if n not in wired and i["file"].split("/")[1] in folders)
        return {"commit": COMMIT, "stage_order": STAGES, "pipelines": out,
                "implemented_but_not_wired": unwired}

    def limit(self, path):
        """`NAME = value` for the constant that `result_size` of the pipeline in path returns, under the name it has there.

        A bare name is a constant or an import of that file. `params::NAME` and imports from `crate::params` are constants
        of params/config.rs, whatever the file itself declares. Everything else is refused, not guessed."""
        src = self.rust[path]
        try:
            impls = list(re.finditer(r"\bimpl\s+CandidatePipeline<[^{]*?>\s+for\s+\w+\s*{", src.mask))
            if len(impls) != 1:
                raise ValueError(f"{len(impls)} pipelines")
            start, stop = impls[0].start(), close(src.mask, impls[0].end() - 1)
            getters = re.findall(r"\bfn\s+(result_size\w*)", src.mask[start:stop])
            if getters != ["result_size"]:
                raise ValueError(f"the limit comes from {getters}")
            size = squash(src.body("result_size", start, stop)[1])
            m = re.fullmatch(r"(?:((?:crate::)?params)::)?([A-Z][A-Z0-9_]*)", size)
            if not m:
                raise ValueError(f"{size!r} is not the name of a constant")
            if not m[1]:
                kind, value = src.binding(m[2])
                if kind == "const":
                    return f"{size} = {self.arithmetic(value)}"
                if kind != "use" or not re.fullmatch(r"crate::params::[A-Z][A-Z0-9_]*", value):
                    raise ValueError(f"{size} is `{kind} {value}`")
                return f"{size} = {self.shared(value.split('::')[-1])}"
            if m[1] == "params" and src.binding("params") != ("use", "crate::params"):
                raise ValueError(f"params is {src.binding('params')}")
            return f"{size} = {self.shared(m[2])}"
        except ValueError as e:
            raise ValueError(f"{path}: cannot follow result_size: {e}") from None

    def shared(self, name):
        """The value of `crate::params::name`, a constant of params/config.rs."""
        exports = "mod config; mod param; pub use config::*; pub use param::*;"
        if squash(self.rust["home-mixer/params/mod.rs"].mask) != exports:
            raise ValueError("params/mod.rs exports something else")
        if re.search(rf"\b{name}\b", self.rust["home-mixer/params/param.rs"].mask):
            raise ValueError(f"params/param.rs also names {name}")
        kind, value = self.rust["home-mixer/params/config.rs"].binding(name)
        if kind != "const":
            raise ValueError(f"{name} is `{kind} {value}` in params/config.rs")
        return self.arithmetic(value, self.shared)

    @staticmethod
    def arithmetic(value, constant=None):
        """value, if it is a sum, difference or product of numbers and of names that `constant` accepts."""
        if not re.fullmatch(r"\w+(?: [-+*] \w+)*", value):
            raise ValueError(f"cannot read the value {value!r}")
        for term in re.findall(r"\w+", value):
            if not re.fullmatch(r"\d[\d_]*", term):
                if not constant or not re.fullmatch(r"[A-Z][A-Z0-9_]*", term):
                    raise ValueError(f"cannot read {term} in the value {value!r}")
                constant(term)
        return value

    @staticmethod
    def resolve(src, item, impls):
        """The component type built by one list element."""
        inner = re.sub(r"^Box::new\(\s*", "", item)
        name = re.match(r"\w+", inner)[0]
        if name in impls:
            return name
        for m in re.finditer(rf"\b{name}\s*(?::\s*|=\s*(?:Box::new\(\s*)?)(\w+)", src.mask):
            if m[1] in impls:
                return m[1]
        raise ValueError(f"Cannot resolve component {item!r}")

    # Checks used by claims and by the hand-written control-flow map.

    def defines(self, path, name):
        """Whether a function, type, constant or class called name is defined outside tests."""
        text = Rust(self.text(path)).mask if path.endswith(".rs") else self.text(path)
        return re.search(rf"\b(?:fn|def|class|struct|enum|const|static|trait|object|val)\s+{re.escape(name)}\b"
                         rf"|\bparam!\(\s*{re.escape(name)}\b", text) is not None

    def spans(self, path, name):
        """Full text of every non-test Rust item called name, comments included."""
        raw, src = self.text(path), Rust(self.text(path))
        return [raw[m.start():src.item_end(m.start())] for m in re.finditer(
            rf"\b(?:fn|struct|enum|const|static)\s+{re.escape(name)}\b", src.mask)]

    def reader(self, path):
        """The item reader for a Python or Scala file, or None if the file cannot be read exactly."""
        kind = {"py": Python, "scala": Scala}.get(language(path))
        if path not in self.readers:
            try:
                # Decoded strictly and without newline translation, unlike `text`.
                raw = (self.root / path).read_bytes().decode()
                self.readers[path] = (raw, kind(raw)) if kind else None
            except (ValueError, SyntaxError, OSError):
                self.readers[path] = None
        return self.readers[path]

    def place(self, path, text):
        """Where text stands in the file as whole lines, or None unless there is exactly one place."""
        raw, at, found = self.reader(path)[0], -1, []
        while text.strip() and (at := raw.find(text, at + 1)) >= 0:
            end = at + len(text)
            if (at == 0 or raw[at - 1] == "\n") and (raw[end - 1] == "\n" or raw[end:end + 1] in ("", "\n")):
                found.append((at, end))
        return found[0] if len(found) == 1 else None

    def parts(self, path, item):
        """{(path, name)} that must all run before item counts."""
        read = self.reader(path)
        return {(path, n) for n in (read[1].parts(item) if read and language(path) == "py" else {item})}

    def items_run(self, run, parsed, paths):
        """{(path, item)} that a run reported by Audit.lean covers, among paths. Empty if anything is off.
        A method that runs is also reported as `C.m`.

        `parsed` maps each tree to its language and exact text."""
        texts = [parsed.get(x) for x in run["texts"]]
        if any(t is None or t["language"] != run["language"] for t in texts):
            return set()
        texts = [t["text"] for t in texts]
        paths = [p for p in paths if language(p) == {"python": "py"}.get(run["language"], run["language"]) and self.reader(p)]
        if run["language"] == "python":
            out = set()
            for path in paths:
                spans, reader = [self.place(path, t) for t in texts], self.reader(path)[1]
                # Every text comes from this file, in its order. One from elsewhere could rebind a name.
                if (spans and None not in spans and all(a[1] <= b[0] for a, b in zip(spans, spans[1:]))
                        and all(reader.whole(s) for s in spans)):
                    out |= {(path, item) for item in reader.called(run["call"], spans)}
            return out
        root = parsed.get(run["call"])
        if run["language"] != "scala" or root is None or root["language"] != "scala":
            return set()
        return {x for path in paths for x in self.scala_run(path, root["text"], texts, paths)}

    def scala_run(self, path, root, linked, paths):
        """Items covered when the member with text `root` in path runs, given the texts it can be linked to."""
        def member(path, text, unique=True):
            span = self.place(path, text)
            return self.reader(path)[1].member(span, unique) if span else None

        def words(text):
            """Names in text, those that stand alone and those after a dot."""
            mask = Scala(text).mask
            return set(re.findall(r"(?<![\w.])\w+", mask)), set(re.findall(r"\.\s*(\w+)", mask))
        if not (name := member(path, root)):
            return set()
        out, (bare, dotted) = {(path, name)}, words(root)
        waiting = {text: SCALA_MEMBER.match(text)[1] for text in linked if SCALA_MEMBER.match(text)}
        # A linked member counts only if the code that runs mentions its name.
        while text := next((t for t, name in waiting.items() if name in bare | dotted), None):
            name = waiting.pop(text)
            own = self.reader(path)[1].definitions(name)
            homes = [p for p in ([path] if own else paths) if member(p, text) == name]
            if own and not homes and name in bare:
                return set()  # This file defines the name differently, so the link is a stand-in.
            if not homes and not any(member(p, text, unique=False) for p in self.paths
                                     if p.endswith(".scala") and text.encode() in (self.root / p).read_bytes()
                                     and self.reader(p)):
                return set()  # The code that runs is linked to text that upstream does not have.
            if len(homes) == 1:
                out.add((homes[0], name))
            more = words(text)
            bare, dotted = bare | more[0], dotted | more[1]
        return out

    def anchor_error(self, path, scope, anchors):
        """None if anchors occur in this order inside scope."""
        text = Rust(self.text(path)).text if path.endswith(".rs") else self.text(path)
        if scope:
            start = re.search(re.escape(scope) + r"\b", text)
            if not start:
                return f"no `{scope}`"
            if path.endswith(".rs"):
                mask = Rust(self.text(path)).mask
                opening = r"=[^\[{;]*([\[{])" if scope.startswith("const ") else r"({)"
                stop = close(mask, re.compile(opening).search(mask, start.end()).start(1))
            else:
                after = re.compile(r"^(?:def|class) ", re.M).search(text, start.end())
                stop = after.start() if after else len(text)
            text = text[start.start():stop]
        # Formatting is irrelevant to order, so compare without whitespace.
        text, at = re.sub(r"\s+", "", text), 0
        for anchor in anchors:
            at = text.find(re.sub(r"\s+", "", anchor), at)
            if at < 0:
                return f"`{anchor}` missing or out of order"
            at += 1
        return None


def render_files(rows):
    return "\n".join("\t".join(row) for row in [COLUMNS] + [[r[c] for c in COLUMNS] for r in rows]) + "\n"


def parse_files(text):
    head, *rows = [line.split("\t") for line in text.splitlines()]
    return [dict(zip(head, row, strict=True)) for row in rows]


def render_pipelines(data):
    return json.dumps(data, indent=1) + "\n"
