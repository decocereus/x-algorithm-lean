#!/usr/bin/env python3
"""Check Visibility.lean and compare it with the pinned upstream code.

    python3 -B checks/Visibility.py UPSTREAM_ROOT

Needs lean, leanc and rustc on PATH, plus the Python standard library.

1. Every cited upstream file has the pinned digest.
2. The rule tables in Visibility.lean, between the GENERATED markers, are what
   this script derives from the Rust source.
3. Visibility.lean compiles without warnings, and everything in it uses only
   the standard axioms.
4. X's own rule engine, retweet merge, quote pass, client and limited-action
   code is compiled from the source with small stand-ins for the unpublished
   crates. It and the Lean definitions print the same lines for the same
   random cases.
5. Those cases reach both answers of every rule on every level, except the ones
   listed in ONE_SIDED.

The Scala takedown code, the hydration states, the thrift result states and the
Home Mixer adapter are compared by reading only.
Everything is built in a private temporary directory.
"""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory
import random
import re
import subprocess
import sys

sys.dont_write_bytecode = True
print = partial(print, flush=True)
MODEL = Path(__file__).resolve().parent.parent / "Visibility.lean"
SEED = 2026
SLICES, CASES = 4, 500  # Independent runs, and random cases in each.
CUTOFFS = (1554076800000, 1705536000000)  # The two dates in the rules, in milliseconds.
# Rules by level and index whose condition takes one value on every post.
# FILTER_ALL_DROP holds always. A post context has no quote for the other to read.
ONE_SIDED = {("FilterAll", 0): "T", ("QuotedTweetRules", 4): "."}
SERVICE, CLIENT = "visibility-filtering/", "visibility-filtering-client/"

DIGESTS = {
    "home-mixer/candidate_hydrators/vf_candidate_hydrator.rs":
        "64a7e4fc8752c7470fa5c31e4df8b167da650a197812c7e04c25e2a4a4f52d92",
    "home-mixer/filters/vf_filter.rs":
        "33f42784645515722f4a38555d61f18757a9d8f38e2a1db0f3b89257c20e63f4",
    "takedowns/gizmoduck/ReadFilters.scala":
        "712dfa4e519d6bb4fc86ee41c280e0bfd815a34aaf51012c68cf511b8c1a9973",
    "takedowns/gizmoduck/RedactUnenforcedTakedownsFilter.scala":
        "b6e657c35a276c70b7cff8d39a23c9b117311c7e0cbf8c0656efa1834b5ef3e3",
    "takedowns/tweet-entity-service/TakedownReasonsColumn.scala":
        "1d3c6a4bf01402f6ac109e4741ac6f626b87b89b4f90904fb87b91c466740cd1",
    "takedowns/tweet-entity-service/TakedownReasonsTransform.scala":
        "2696a33e4a19b1da4dd9082efc16482240321225cfc7bda79214177e396c51ae",
    "visibility-filtering-client/models.rs":
        "042a91562cf4a98b73bb2f7bc9ca63c5761d17c5fbb49b504d12f94ad0cdb03b",
    "visibility-filtering-client/notifications.rs":
        "9ebf68dd2f7b58a43d476d11813dcdf87d13da8c4ee0e280e349221e3d5c2ae4",
    "visibility-filtering-client/search.rs":
        "e8bccee96eb144a899edb7417a77c70fb9516a9330e58d60d70a8bd964cfcc3c",
    "visibility-filtering-client/vf_client.rs":
        "3249f944661ed47e7d90a1ac671f7cde8f9281d8887f91c48b1671335b9d7a8b",
    "visibility-filtering/clients/socialgraph_client.rs":
        "3c17604aab6bc795d646712ab4a7f07cef4cb57939e5d893497e88f71198a85d",
    "visibility-filtering/hydration/decode/author.rs":
        "dc79ade5b6eda8f341051e02091eb02f106f46e0352d1725fc2b1659312590ed",
    "visibility-filtering/hydration/fetcher.rs":
        "2a997e6a31c093f70d6c7fa5c8ef55b33851d7ab8b0bf7026848dd290293c64d",
    "visibility-filtering/hydration/hydrator.rs":
        "f0915ede7b87a8cb21116d99f529fcf615a443ba2f0a6bf4219b7d095f685543",
    "visibility-filtering/hydration/inventory.rs":
        "adfb8207227c97ff8e7733d0970c4aafa76df9b4aaa4fd9cb9535e568f8ade87",
    "visibility-filtering/hydration/mod.rs":
        "b9cfdf23bc151a3affa948fc1a8a2fa68548616c2a5fcf19feffa9d70883b4ae",
    "visibility-filtering/hydration/relation.rs":
        "f147a722a04bebfe6c4b37b9d4c8c9fb74f9ce8778bb01293519b9e0de14ac58",
    "visibility-filtering/hydration/sources.rs":
        "1f384dde5d7570f4d8c4882887e8708f023e91bf845e251b5cc531b410d492ec",
    "visibility-filtering/hydration/sources/gizmoduck.rs":
        "5e4656391fc94ea233f86e8c059e3d879209688a62ddb2d49313eae33a14414c",
    "visibility-filtering/hydration/sources/safety_labels.rs":
        "63e25c4401677f4c3b4aa20f43185b6211863bf26ed1fd3fcebe777c4025db50",
    "visibility-filtering/hydration/sources/socialgraph.rs":
        "bf7a1886dfeab1128e8543dc668335afcdc4794ae5cb3f8ed15770501959e06f",
    "visibility-filtering/hydration/sources/strato.rs":
        "d6555be68fb775cdfa2f6cfae6962042042bc3c27e7ec4330b766661419c89bd",
    "visibility-filtering/hydration/sources/strato/articles.rs":
        "bba120eb7f1f117dba5644ef91206723391cee87ce3d29c1717861fb80a24560",
    "visibility-filtering/hydration/sources/strato/communities.rs":
        "dec18fa6fa9f4326110e7202eb3894f300d8dfadd1a134b42c68c97e3b501c1a",
    "visibility-filtering/hydration/sources/strato/trusted_friends.rs":
        "9827c5dbc2d30c99b9859a75fb13d5cc80b2749a34bcb3e9c3ea5daba9e5a41e",
    "visibility-filtering/hydration/sources/strato/user_devices.rs":
        "99c40944f62b704d78d7f759d95c4e5d23b14b4e147919b7b3932474d2d00518",
    "visibility-filtering/hydration/sources/strato/user_location.rs":
        "59abbc76d6e66fcad1276d00e0173bfa363f4e808ee9ef3cc3cbfbff97b078f2",
    "visibility-filtering/hydration/sources/strato/viewer_country.rs":
        "06d3a4b78984587ff9bfeaf59562f90530752a8e81de5f665ba61fc14472df3b",
    "visibility-filtering/hydration/sources/tes.rs":
        "a66e83bfdf67efedd1c438b5980c3e7e9167d96065f9dc6860cdb27eb9411f2f",
    "visibility-filtering/hydration/sources/wingman.rs":
        "fe9ae0e971a46957938cd3a537f9851d2c135c2ab244b0c04a46a63715ec8a5d",
    "visibility-filtering/hydration/store/resolve.rs":
        "fee593e2d7a5d9f04856c5a536c7209add2865093fb03a8b6db7a4365e813b01",
    "visibility-filtering/models/author.rs":
        "1a14574dde7594ed4221972fde49b4433d84d0974067da5428099f5fd45487bc",
    "visibility-filtering/models/mod.rs":
        "f701dece0b8f2886ce63010a34c6fc8dd89217c2f500cd80dfba5cddd0a2e891",
    "visibility-filtering/models/region.rs":
        "6ec22b6a589b43e7f0fc9b2b0bf7c7befbb45dcc8cf5854bdc0865da54f6d7e5",
    "visibility-filtering/models/safety_labels.rs":
        "c4da4b13768b09b48fbf9909e1b575dcb920726552c01d5cc136253d763737da",
    "visibility-filtering/models/tweet.rs":
        "80145f1994d31701bb9500a96296e7610844ab3cb26ca9f04db47be9649efbd3",
    "visibility-filtering/models/verdict.rs":
        "19a6d6e7ab3de0a6904dd1a9c7160e9377f5d44bf1901443a6357729a3ed63fb",
    "visibility-filtering/models/viewer.rs":
        "fd01bdc1c5b2d30700227b44d1ddc010f0dc64c7790dfcd167a9f75f333602cb",
    "visibility-filtering/params.rs":
        "e2abe36bac3475caa8716a64bc1b21699867d6f26e2629f824d83cac9efbd2ad",
    "visibility-filtering/params/limited_actions.rs":
        "1d9ec462461c401b8cf4d6638ac75013b68be1164a5f0a0498781dd99df50ce6",
    "visibility-filtering/post_evaluator.rs":
        "9350b84247dbc040613ebff32c34e9c80b3b3c8ad96ba8cb2719d0f04e21459c",
    "visibility-filtering/post_evaluator/retweet.rs":
        "96c0bf2857c15f79811883d67177b15c245255ba73613f30550dabf7c819160b",
    "visibility-filtering/quote.rs":
        "ea7aa4b218a955a016cbf6676d08e01ec3103cd650762cce31e1a3d459c2c22a",
    "visibility-filtering/result_label.rs":
        "1ce02221fe16517a721d042dbde151089a807eb16359188bc5954cae67cc1da4",
    "visibility-filtering/rules/action_kind.rs":
        "9940044a1fb7d565ca92bc724cf21c4b510b437f1ad8ab6786bc57b02d5a2c52",
    "visibility-filtering/rules/author_rules.rs":
        "631ba2b5d2faa2efb50d97a51c08deb4950eadf4c03afb81241388602516e4b5",
    "visibility-filtering/rules/context.rs":
        "3facb6a6eb60e949daf655ae3ed5ffe60cab8b122dbf9d0edef12d0270044b33",
    "visibility-filtering/rules/engine.rs":
        "911d80591d9b033a1563761ab08fe8be5ef284f662ede5e53d7cf3bd9d75d413",
    "visibility-filtering/rules/experiment.rs":
        "7eb5cb07bb0f0bdd7cee815f6d479e40e2b9c2fb366054034a7371e26e8d3934",
    "visibility-filtering/rules/golden_corpus/takedown.rs":
        "3c0b219cb6af84df98e5bf527c590a47db448513a7c56f5774357a391284f10b",
    "visibility-filtering/rules/levels.rs":
        "f5a9958979a5806cf20926524d0545f723a219cdcb92a240184dc6c5570ce463",
    "visibility-filtering/rules/mod.rs":
        "8bfada2441481fa9bc5406132f761131b0bb4f7e1f5b08808c093a8ae5f04811",
    "visibility-filtering/rules/rule_spec.rs":
        "760b17c1e39e4f6d054951f71ac5508cd481487b97b3bd02c7da479bc1fab923",
    "visibility-filtering/rules/rule_spec/compiled.rs":
        "ef34775dae856b81d521738b55dc7b6812160bd388355e2d81a22e04221354e1",
    "visibility-filtering/rules/rule_spec/conditions.rs":
        "d797e4f8f350645458e733be2a72747f276a7e12db2c8dcfdf59e04bfc38a0f9",
    "visibility-filtering/rules/rule_spec/observed.rs":
        "29f07c7b557c6c2ea7b08f7506c740e222c70c8fa46238d8ceac49087202b539",
    "visibility-filtering/rules/rule_spec/predicates.rs":
        "50fb2df2e67b40f806a1ef8a2d9d5d28d86617abe09a6db475009a6f12f6b087",
    "visibility-filtering/rules/rule_spec/rule.rs":
        "92b61c793e9fc538a6070a6b1d17165c67aa9bef282819f226041cf80d2368d2",
    "visibility-filtering/rules/safety_level.rs":
        "a0af4a54a0129b58dc9d06663c66b0019d0df7249b9aaba190169998b33014e1",
    "visibility-filtering/rules/search_rules.rs":
        "e5c6b10ae53bfacd0b2795c0b4abca8bff04306f33ab5c0d3868e499585482fd",
    "visibility-filtering/rules/tweet_rules.rs":
        "5a915beaf833010a64323a9129cd92b4c6d44521140a1a515b48c58d0ec62144",
    "visibility-filtering/treatment/rpc.rs":
        "63d75e9a744af0648abe6cd2cf7a5383bfcc6884f7313183bf948ac4b94174d2",
    "visibility-filtering/treatment/thrift.rs":
        "744b12331072fd7c791e7f64645d4a8225b1c5fded85025a56ca078ca8c0438b",
}


def require(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


# --- Reading Rust -------------------------------------------------------------

def strip_comments(s):
    return re.sub(r"(?<!:)//[^\n]*", "", s)


def drop_tests(s):
    """Remove `#[cfg(test)]` items: the attribute and the item that follows it."""
    out, i = [], 0
    while True:
        j = s.find("#[cfg(test)]", i)
        if j < 0:
            return "".join(out) + s[i:]
        out.append(s[i:j])
        k, depth = j + len("#[cfg(test)]"), 0
        while k < len(s):
            c = s[k]
            if c == '"':
                k = re.compile(r'"(?:[^"\\]|\\.)*"', re.S).match(s, k).end()
                continue
            if c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    break
                depth -= 1
                if depth == 0 and c == "}":
                    k += 1
                    break
            elif c in ",;" and depth == 0:
                k += 1
                break
            k += 1
        i = k


def balanced(s, start):
    """Text between the bracket at `start` and its match, and the index after it."""
    close = {"(": ")", "[": "]", "{": "}"}
    stack = []
    for i in range(start, len(s)):
        c = s[i]
        if c in close:
            stack.append(close[c])
        elif stack and c == stack[-1]:
            stack.pop()
            if not stack:
                return s[start + 1:i], i + 1
    raise ValueError("unbalanced")


def split_top(s, sep=","):
    parts, depth, cur = [], 0, ""
    for c in s:
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if c == sep and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += c
    return [p.strip() for p in parts + [cur] if p.strip()]


def body_after(s, header):
    m = re.search(header, s)
    if not m:
        raise ValueError(f"missing {header}")
    return balanced(s, s.index("{", m.end() - 1))[0]


def enum(s, name):
    """[(variant, payload type or None)] of a Rust enum, test variants excluded."""
    body = re.sub(r"#\[(?:[^\[\]]|\[[^\]]*\])*\]", "", body_after(s, rf"enum {name}\b[^{{]*{{"))
    out = []
    for part in split_top(body):
        m = re.fullmatch(r"(\w+)(?:\((.*)\))?", part, re.S)
        out.append((m[1], m[2] and m[2].strip()))
    return out

TYPES = {"CountryList": "CountryList", "&'static str": "String", "VerifyBlurSupport": "VerifyBlurSupport",
         "ClientSwitch": "ClientSwitch", "RuleSwitch": "RuleSwitch", "AuthorLabel": "AuthorLabel",
         "u64": "Nat", "SafetyLabelType": "Label", "ConversationControlArm": "ControlArm"}


def wrap(words, first, rest="  ", width=98, sep=" "):
    lines, cur = [], first
    for w in words:
        if len(cur) + len(sep) + len(w) > width and cur.strip():
            lines.append(cur.rstrip())
            cur = rest + w
        else:
            cur += (sep if cur.strip() and not cur.endswith(" ") else "") + w
    return "\n".join(lines + [cur])


def lean_enum(name, variants, doc, extra=""):
    words = []
    for v, t in variants:
        words.append(f"| {v}" + (f" (x : {TYPES[t]})" if t else ""))
    return f"/-- {doc} -/\n" + wrap(words, f"inductive {name} ", "  ") + extra + "\n  deriving DecidableEq, Repr"


class Source:
    """Files of the service by relative path, without comments and test code."""
    def __init__(self, texts):
        self.texts, self.cache = texts, {}
    def __call__(self, path):
        if path not in self.cache:
            self.cache[path] = drop_tests(strip_comments(self.texts[SERVICE + path]))
        return self.cache[path]

RULE_FILES = ["rules/author_rules.rs", "rules/tweet_rules.rs", "rules/search_rules.rs"]


def lit(e, consts):
    e = e.strip()
    if m := re.fullmatch(r"(?:SafetyLabelType|AuthorLabel|CountryList|VerifyBlurSupport|ClientSwitch|"
                         r"RuleSwitch|ConversationControlArm)::(\w+)", e):
        return "." + m[1]
    if e in consts:
        return consts[e]
    if re.fullmatch(r'"\w+"|\d+', e):
        return e
    raise ValueError(f"unknown literal {e}")


def cond(e, leaves, consts):
    e = e.strip()
    if e.startswith("!"):
        return f"(.no {cond(e[1:], leaves, consts)})"
    if m := re.match(r"(all|any)!\s*\[", e):
        inner, end = balanced(e, m.end() - 1)
        assert not e[end:].strip(), e
        return f"(.{m[1]} [{', '.join(cond(p, leaves, consts) for p in split_top(inner))}])"
    if m := re.fullmatch(r"RuleCond::Not\(\s*&(.*)\)", e, re.S):
        return f"(.no {cond(m[1], leaves, consts)})"
    if re.fullmatch(r"[A-Z][A-Z0-9_]+", e):
        return e
    m = re.fullmatch(r"(\w+)(?:\((.*)\))?", e, re.S)
    side = leaves[m[1]]
    return f"({side} .{m[1]})" if m[2] is None else f"({side} (.{m[1]} {lit(m[2], consts)}))"


def action(e):
    e = " ".join(e.split())
    if m := re.fullmatch(r"drop_post\(DropAs::(\w+)\)", e):
        return f"(.drop .{m[1]})"
    if m := re.fullmatch(r"tombstone\(TombstoneReason::(\w+)\)", e):
        return f"(.tombstone .{m[1]})"
    if m := re.fullmatch(r"limit\(LimitedEngagementReason::(\w+)\)", e):
        return f"(.limit .{m[1]})"
    if m := re.fullmatch(r"label_interstitial\(LabelInterstitialSpec::(\w+)\)", e):
        return f"(.label .{m[1]})"
    if m := re.fullmatch(r"blur\(InterstitialReason::(\w+)\(true\)\)", e):
        return f"(.media (.blur .{m[1]} false))"
    if m := re.fullmatch(r"blur_with_age_prompt\(InterstitialReason::(\w+)\(true\)\)", e):
        return f"(.media (.blur .{m[1]} true))"
    if e == "legacy_nsfw_interstitial()":
        return "(.media .legacyNsfw)"
    if m := re.fullmatch(r"soft_intervention\( ?SafetyLabelType::(\w+), AppealablePolicy::(\w+), (\d+),? ?\)", e):
        return f"(.soft ⟨.{m[1]}, .{m[2]}, {m[3]}⟩)"
    if m := re.fullmatch(r"appealable\(&(\w+)\)", e):
        return f"(.appeal {m[1]})"
    raise ValueError(f"unknown action {e}")


def rules(src, leaves):
    consts, out = {}, []
    for path in RULE_FILES:
        s = src(path)
        for m in re.finditer(r"const (\w+): u64 = (\d+);", s):
            consts[m[1]] = m[2]
        if m := re.search(r"FOSNR_AUTHOR_VIOLATIONS: \[FosnrNotice; (\d+)\] = \[", s):
            body, _ = balanced(s, m.end() - 1)
            rows = re.findall(r"label: SafetyLabelType::(\w+),\s*policy: AppealablePolicy::(\w+),\s*level: (\d+)", body)
            assert len(rows) == int(m[1])
            out.append(("notices", "FOSNR_AUTHOR_VIOLATIONS", rows))
        for m in re.finditer(r"const (\w+): (?:User)?Rule =\s*Rule \{", s):
            body, _ = balanced(s, m.end() - 1)
            f = dict(p.split(":", 1) for p in split_top(body))
            out.append(("rule", m[1], f["id"].strip().removeprefix("RuleId::"), f["audience"].strip(),
                        cond(f["when"], leaves, consts), action(f["action"])))
        declared = len(re.findall(r"\bid: RuleId::", s))
        found = len(re.findall(r"const \w+: (?:User)?Rule =\s*Rule \{", s))
        assert declared == found, (path, declared, found)
    return out


def conditions(src, leaves):
    s = src("rules/rule_spec/conditions.rs")
    out = []
    for m in re.finditer(r"const (\w+): RuleCond =\s*RuleCond::Named\(&NamedCond \{", s):
        body, _ = balanced(s, m.end() - 1)
        f = dict(p.split(":", 1) for p in split_top(body))
        out.append((m[1], cond(f["condition"], leaves, {})))
    assert len(out) == s.count("const ")
    return out


def rule_lists(src):
    """Every list constant of levels.rs, in source order, as Lean expressions."""
    s = src("rules/levels.rs")
    names, posts = [], {}
    def flat(e):
        e = e.strip().lstrip("&")
        if e.startswith("["):
            inner, _ = balanced(e, 0)
            items = split_top(inner)
            if items and re.fullmatch(r"&[A-Z0-9_]+", items[0]):
                return ["[" + ", ".join(i[1:] for i in items) + "]"]
            return [x for i in items for x in flat(i)]
        return [e]
    for m in re.finditer(r"const (\w+): ([^=]+?) =", s):
        end = s.index(";", m.end())
        # Slice types carry no semicolon, so the first one ends the item.
        value = s[m.end():end].strip()
        if "PostRules" in m[2]:
            if value.startswith("PostRules"):
                body, _ = balanced(value, value.index("{"))
                f = dict(p.split(":", 1) for p in split_top(body))
                posts[m[1]] = (flat(f["user"]), flat(f["post"]))
            else:
                posts[m[1]] = value
        else:
            names.append((m[1], flat(value)))
    return names, posts


def requirements(src, name):
    """leaf -> Lean expression for its hydrators."""
    s = src("rules/rule_spec/predicates.rs")
    impl = body_after(s, rf"impl {name} \{{")
    body = body_after(body_after(impl, r"const fn requirements\(self\) -> Hydrators \{"), r"match self \{")
    out, pos = [], 0
    for m in re.finditer(r"((?:\|?\s*Self::\w+(?:\(_\))?\s*)+)=>\s*", body):
        rest = body[m.end():]
        if rest.startswith("{"):
            value = balanced(rest, 0)[0]
        else:
            value = split_top(rest)[0]
        value = " ".join(value.split())
        if value == "Hydrators::empty()":
            hs = []
        elif value == "Hydrators::BLOCKED_BY_CONVERSATION_ROOT_AUTHOR":
            h = src("hydration/hydrator.rs")
            v = re.search(r"BLOCKED_BY_CONVERSATION_ROOT_AUTHOR: Self =(.*?);", h, re.S)[1]
            hs = re.findall(r"Hydrator::(\w+)", v)
        else:
            assert re.fullmatch(r"Hydrators::of\(H::\w+\)( ?\.with\(H::\w+\))*", value), value
            hs = re.findall(r"H::(\w+)", value)
        for v in re.findall(r"Self::(\w+)", m[1]):
            out.append((v, hs))
    assert sorted(v for v, _ in out) == sorted(v for v, _ in enum(s, name)), name
    return out


def nodes(src):
    """hydrator -> (declared stake is best effort, needs viewer)."""
    s = src("hydration/hydrator.rs")
    body = body_after(body_after(s, r"const fn spec\(self\) -> NodeSpec \{"), r"match self \{")
    out = {}
    for arm in re.finditer(r"H::(\w+) => ", body):
        rest = body[arm.end():]
        nxt = re.search(r"\n            H::\w+ => ", rest)
        value = rest[:nxt.start()] if nxt else rest
        if "viewer_field(" in value:
            stake, viewer = "MustHave", True
        else:
            stakes = re.findall(r"\b(Absent\(Tier::\w+\)|MustHave|BestEffort)\b(?=,|\))", value)
            stake = stakes[0]
            edge = re.search(r"\bedge\(", value) is not None
            quote = ".quote_pair()" in value
            rel = re.search(r"\.relation\(Relation::(\w+)\)", value)
            viewer = (edge and not quote) or ".viewer()" in value or (rel is not None and rel[1] == "ConversationRoot")
        out[arm[1]] = ("BestEffort" in stake, viewer)
    names = [v for v, _ in enum(s, "Hydrator")]
    assert list(out) and sorted(out) == sorted(names), set(names) ^ set(out)
    assert "matches!(self, Self::ConversationRoot)" in src("hydration/relation.rs")
    return [(n, *out[n]) for n in names]


def levels(src):
    s = src("rules/safety_level.rs")
    body = body_after(body_after(s, r"const fn spec\(self\) -> LevelSpec \{"), r"match self \{")
    out = []
    for m in re.finditer(r"SafetyLevel::(\w+) => LevelSpec::(\w+)(?:\((\w+) )?\s*\{", body):
        inner, _ = balanced(body, m.end() - 1)
        f = {k.strip(): v.strip() for k, v in (p.split(":", 1) for p in split_top(inner))}
        out.append((m[1], m[2], f))
    assert [o[0] for o in out] == [v for v, _ in enum(s, "SafetyLevel")]
    return out


def pairs(src, path, name, left, right):
    s = src(path)
    m = re.search(rf"{name}: \[\([^\]]*; (\d+)\] = \[", s)
    body, _ = balanced(s, m.end() - 1)
    rows = re.findall(rf"\(\s*{left}::(\w+),\s*{right}::(\w+),?\s*\)", body)
    assert len(rows) == int(m[1]), name
    return rows


def strings(src, path, pattern):
    return re.findall(pattern, src(path), re.S)


def more_names(src):
    """Name tables that the source searches in order."""
    E = []
    spec = src("rules/rule_spec.rs")
    names = re.findall(r"\w+", re.search(r"PUBLIC_INTEREST_REASONS: [^=]*= named!\[(.*?)\]", spec, re.S)[1])
    E.append("def PublicReason.named : List (String × PublicReason) :=\n"
             + wrap([f'("{n}", .{n}),' for n in names], "  [", "   ")[:-1] + "]")
    labels = re.search(r"PUBLIC_INTEREST_LABELS: [^=]*= \[(.*?)\]", spec, re.S)[1]
    E.append("def publicInterestLabels : List Label :=\n"
             + wrap(["." + l + "," for l in re.findall(r"::(\w+)", labels)], "  [", "   ")[:-1] + "]")
    vd = src("models/verdict.rs")
    name = body_after(body_after(vd, r"fn limited_actions_string\(self\) -> &'static str \{"), r"match self \{")
    rows = re.findall(r'Self::(\w+) => "(\w+)"', name)
    assert [r[0] for r in rows] == [v for v, _ in enum(vd, "LimitedEngagementReason")]
    E.append("def LimitReason.name : LimitReason → String\n" + "\n".join(f'  | .{a} => "{b}"' for a, b in rows))
    found = re.search(r"fn from_misinfo_source\(source: &str\) -> Option<Self> \{\s*\[(.*?)\]", vd, re.S)[1]
    E.append("def LimitReason.fromSource : List LimitReason :=\n"
             + wrap(["." + l + "," for l in re.findall(r"Self::(\w+)", found)], "  [", "   ")[:-1] + "]")
    acts = enum(vd, "LimitedActionType")
    E.append(lean_enum("LimitedActionType", acts, "`models/verdict.rs`."))
    E.append("def LimitedActionType.named : List (String × LimitedActionType) :=\n"
             + wrap([f'("{a}", .{a}),' for a, _ in acts], "  [", "   ")[:-1] + "]")
    reg = src("models/region.rs")
    rows = re.findall(r'\(\s*"(\w{3})",\s*&\[(.*?)\],?\s*\)', reg, re.S)
    assert [r for r, _ in rows] == re.findall(r'"(\w{3})"', reg)
    E.append("def regions : List (String × List String) :=\n  [" + ",\n   ".join(
        wrap([f'"{c}",' for c in re.findall(r'"(\w+)"', cs)], f'("{r}", [', "      ")[:-1] + "])" for r, cs in rows) + "]")
    return "\n\n".join(E)


def guards(src):
    """The fact bits and the leaf table of the compiled guard."""
    s = src("rules/rule_spec/compiled.rs")
    facts = re.findall(r"const (\w+): u64 = bit\((\d+)\);", s)
    assert [int(i) for _, i in facts] == list(range(64))
    E = [lean_enum("Fact", [(f, None) for f, _ in facts], "The 64 bits of `rules/rule_spec/compiled.rs`, in bit order.")]
    body = body_after(s, r"fn compile_leaf\(predicate: Predicate, positive: bool\) -> GuardAcc \{")
    for ty, var in (("UserLeaf", "User"), ("PostLeaf", "Post")):
        arms = body_after(body, rf"Predicate::{var}\(leaf\) => match leaf \{{")
        arms = re.sub(r"#\[cfg\(test\)\][^,]*=> \([^)]*\),", "", arms)
        payload = dict(enum(src("rules/rule_spec/predicates.rs"), ty))
        lines, seen, pos = [], [], 0
        while "=>" in arms[pos:]:
            j = arms.index("=>", pos)
            pat = " ".join(arms[pos:j].split()).strip(" ,{}")
            k = arms.index("(", j)
            inner, pos = balanced(arms, k)
            exact, implied, tweet, author = split_top(inner)
            ex = "none" if exact == "0" else f"(some .{exact})"
            im = "[]" if implied == "0" else "[" + ", ".join("." + x.strip() for x in implied.split("|")) + "]"
            for alt in split_top(pat, "|"):
                m = re.fullmatch(rf"{ty}::(\w+)(?:\((.*)\))?", alt)
                values = [None] if m[2] is None else [v.strip(" ,") for v in split_top(m[2], "|")]
                for v in values:
                    if v is None:
                        arg = ""
                    elif v in ("_", "label"):
                        arg = " _" if v == "_" else " label"
                    else:
                        arg = " ." + v.split("::")[1]
                    lines.append((m[1], arg, ex, im, *("none" if x == "None" else "(some label)" for x in (tweet, author))))
                    seen.append(m[1])
        assert set(seen) == set(payload), set(seen) ^ set(payload)
        E.append(f"def {ty}.guard : {ty} → LeafGuard\n" + "\n".join(
            f"  | .{n}{a} => ⟨{e}, {i}, {t}, {u}⟩" for n, a, e, i, t, u in lines))
    return "\n\n".join(E)


def render(texts):
    """The generated blocks of Visibility.lean."""
    src = Source(texts)
    pred = src("rules/rule_spec/predicates.rs")
    user, post = enum(pred, "UserLeaf"), enum(pred, "PostLeaf")
    leaves = {v: "usr" for v, _ in user} | {v: "pst" for v, _ in post}
    rs, cs = rules(src, leaves), conditions(src, leaves)
    text = "".join(src(p) for p in RULE_FILES + ["rules/rule_spec/conditions.rs", "rules/rule_spec.rs",
                                               "models/safety_labels.rs"])
    labels = sorted(set(re.findall(r"SafetyLabelType::([A-Z][A-Z0-9_]+)", text)))
    arms = sorted(set(re.findall(r"ConversationControlArm::(\w+)", text)))
    E = []
    hyd = src("hydration/hydrator.rs")
    E.append(lean_enum("Hydrator", enum(hyd, "Hydrator"), "`hydration/hydrator.rs`, in discriminant order."))
    E.append(lean_enum("RuleId", enum(src("rules/rule_spec.rs"), "RuleId"), "`rules/rule_spec.rs`."))
    E.append(lean_enum("Label", [(l, None) for l in labels], "Post safety labels named by the rules. The Rust type is an open `i32`.",
                       "\n  | other (code : Int)"))
    E.append(lean_enum("AuthorLabel", enum(src("models/author.rs"), "AuthorLabel"), "`models/author.rs`."))
    E.append(lean_enum("CountryList", enum(src("params.rs"), "CountryList"), "`params.rs`."))
    v = src("models/viewer.rs")
    E.append(lean_enum("VerifyBlurSupport", enum(v, "VerifyBlurSupport"), "`models/viewer.rs`, in search order."))
    E.append(lean_enum("ClientSwitch", enum(v, "ClientSwitch"), "`models/viewer.rs`."))
    E.append(lean_enum("RuleSwitch", enum(v, "RuleSwitch"), "`models/viewer.rs`. The test-only variant is absent."))
    E.append(lean_enum("ControlArm", [(a, None) for a in arms], "The conversation control arms the rules name.", "\n  | otherArm"))
    E.append(lean_enum("UserLeaf", user, "`rules/rule_spec/predicates.rs`."))
    E.append(lean_enum("PostLeaf", post, "`rules/rule_spec/predicates.rs`."))
    E.append(lean_enum("DropAs", enum(src("rules/rule_spec.rs"), "DropAs"), "`rules/rule_spec.rs`."))
    vd = src("models/verdict.rs")
    E.append(lean_enum("TombstoneReason", enum(vd, "TombstoneReason"), "`models/verdict.rs`."))
    E.append(lean_enum("LimitReason", enum(vd, "LimitedEngagementReason"), "`models/verdict.rs`."))
    spec = src("rules/rule_spec.rs")
    reasons = re.search(r"PUBLIC_INTEREST_REASONS: [^=]*; (\d+)\] = named!\[(.*?)\]", spec, re.S)
    reason_names = re.findall(r"\w+", reasons[2])
    assert len(reason_names) == int(reasons[1])
    E.append(lean_enum("PublicReason", [(r, None) for r in reason_names], "`PUBLIC_INTEREST_REASONS`, in search order."))
    E.append(lean_enum("SafetyLevel", enum(src("rules/safety_level.rs"), "SafetyLevel"), "`rules/safety_level.rs`."))
    E.append(lean_enum("RerenderReason", enum(src("rules/safety_level.rs"), "RerenderReason"), "`rules/safety_level.rs`."))
    E.append(lean_enum("Bucket", enum(src("rules/action_kind.rs"), "Bucket"), "`rules/action_kind.rs`."))
    kinds = enum(src("rules/action_kind.rs"), "ActionKind")
    E.append(lean_enum("ActionKind", kinds, "`rules/action_kind.rs`."))
    sev = dict(re.findall(r"Self::(\w+) => (\d+)", src("rules/action_kind.rs")))
    E.append("def ActionKind.severity : ActionKind → Nat\n" + wrap([f"| .{k} => {sev[k]}" for k, _ in kinds], "  "))
    ns = nodes(src)
    E.append("/-- Nodes whose declared stake is in the best-effort tier. -/\ndef Hydrator.bestEffort : List Hydrator :=\n"
             + wrap([f".{n}," for n, b, _ in ns if b], "  [", "   ")[:-1] + "]")
    E.append("/-- The other tier, which makes an evaluation partial when it fails. -/\ndef Hydrator.mustHave : List Hydrator :=\n"
             + wrap([f".{n}," for n, b, _ in ns if not b], "  [", "   ")[:-1] + "]")
    E.append("/-- Nodes that need a logged-in viewer. -/\ndef Hydrator.needsViewer : List Hydrator :=\n"
             + wrap([f".{n}," for n, _, w in ns if w], "  [", "   ")[:-1] + "]")
    for name in ("UserLeaf", "PostLeaf"):
        rows = requirements(src, name)
        payload = dict(enum(pred, name))
        lines = [f"  | .{v}{' _' if payload[v] else ''} => [{', '.join('.' + h for h in hs)}]" for v, hs in rows]
        E.append(f"def {name}.requirements : {name} → List Hydrator\n" + "\n".join(lines))
    p = src("params.rs")
    codes = body_after(p, r"const fn default_codes\(self\)[^{]*\{")
    age = re.findall(r'"(\w+)"', codes[:codes.index("match self")])
    arms_ = re.findall(r"((?:Self::\w+(?: \| )?)+) => (?:&\[(.*?)\]|AGE_VERIFICATION)", codes, re.S)
    lines = []
    for names, body in arms_:
        cc = re.findall(r'"(\w+)"', body) if body else age
        for n in re.findall(r"Self::(\w+)", names):
            lines.append(wrap([f'"{c}",' for c in cc], f"  | .{n} => [", "      ")[:-1] + "]")
    E.append("def CountryList.defaults : CountryList → List String\n" + "\n".join(lines))
    for ty in ("ClientSwitch", "RuleSwitch"):
        b = body_after(body_after(v, rf"impl {ty} \{{"), r"match self \{")
        on = re.findall(r"Self::(\w+)", "".join(re.findall(r"((?:\|?\s*Self::\w+\s*)+)=> true", b)))
        E.append(f"def {ty}.defaultOn : List {ty} := [{', '.join('.' + x for x in on)}]")

    R = []
    for n, c in cs:
        R.append(f"def {n} : Cond := {c[1:-1]}")
    for r in rs:
        if r[0] == "notices":
            R.append(f"def {r[1]} : List Notice :=\n  [" + ",\n   ".join(f"⟨.{a}, .{b}, {c}⟩" for a, b, c in r[2]) + "]")
        else:
            _, n, i, a, w, act = r
            head = f"def {n} : Rule :="
            tail = f"⟨.{i}, .{a}, {w[1:-1]}, {act[1:-1]}⟩"
            R.append(f"{head}\n" + wrap(tail.split(" "), "  ", "    "))
    names, posts = rule_lists(src)
    known = {n for n, _ in names}
    order, done, todo = [], set(), list(names)
    while todo:   # Lean needs lists before their uses, Rust does not.
        for item in todo:
            refs = [x for x in item[1] if x in known]
            if all(x in done for x in refs):
                order.append(item); done.add(item[0]); todo.remove(item)
                break
        else:
            raise ValueError("cyclic lists")
    def expr(parts):
        return " ++ ".join(parts) if parts else "[]"
    for n, parts in order:
        e = expr(parts)
        R.append(f"def {n}_RULES : List Rule :=\n" + wrap(e.replace(", ", ",\x00").split("\x00") if parts and parts[0].startswith("[") and len(parts) == 1 else re.sub(r"\b([A-Z0-9_]+)\b", lambda m: m[1] + "_RULES" if m[1] in known else m[1], e).split(" "), "  ", "   "))
    fix = lambda e: re.sub(r"\b([A-Z0-9_]+)\b", lambda m: m[1] + "_RULES" if m[1] in known else m[1], e)
    for n, v_ in posts.items():
        if isinstance(v_, str):
            R.append(f"def {n} : PostRules := {v_}")
        else:
            R.append(f"def {n} : PostRules where\n" + wrap(fix(expr(v_[0])).split(" "), "  user :=", "    ") + "\n"
                     + wrap(fix(expr(v_[1])).split(" "), "  post :=", "    "))
    lv = levels(src)
    def lists(f):
        n = f["rules"].removeprefix("levels::")
        return n if n in posts else f"⟨{n}_RULES, []⟩"
    R.append("def SafetyLevel.rules : SafetyLevel → PostRules\n" + "\n".join(f"  | .{l} => {lists(f)}" for l, _, f in lv))
    def opt(x):
        return "none" if x in (None, "None") else 'some "' + re.search(r"::(\w+)\)", x)[1] + '"'
    for field, key in (("proto", "proto"), ("evaluateTweets", "evaluate_tweets"), ("filterSearch", "filter_search")):
        R.append(f"def SafetyLevel.{field} : SafetyLevel → Option String\n" + "\n".join(
            f"  | .{l} => {opt(f.get(key))}" for l, _, f in lv if f.get(key, 'None') != 'None') + "\n  | _ => none")
    R.append("def SafetyLevel.notifications : SafetyLevel → Option String\n" + "\n".join(
        f'  | .{l} => some "{f["thrift"].split("::")[1]}"' for l, k, f in lv if k == "Notifications") + "\n  | _ => none")
    exact = [l for l, _, f in lv if f.get("unspecified_drop_is_exact") == "true"]
    R.append("def SafetyLevel.unspecifiedDropIsExact : List SafetyLevel := [" + ", ".join("." + l for l in exact) + "]")
    judged = [(l, f["quote_entries"].split("::")[1].split(" ")[0]) for l, k, f in lv if k == "Posts"]
    R.append("def SafetyLevel.judgesQuotes : List SafetyLevel := [" + ", ".join("." + l for l, q in judged if q != "NotJudged") + "]")
    R.append("def SafetyLevel.runsQuotePass : List SafetyLevel := [" + ", ".join("." + l for l, q in judged if q == "JudgedWithQuotePass") + "]")
    def table(name, ty, rows, doc):
        return f"/-- {doc} -/\ndef {name} : List ({ty}) :=\n" + wrap([f"(.{a}, .{b})," for a, b in rows], "  [", "   ")[:-1] + "]"
    R.append(table("quoteRerenders", "RuleId × RerenderReason", pairs(src, "rules/safety_level.rs",
        "TIMELINE_HOME_HYDRATION_QUOTE_RERENDERS", "RuleId", "RerenderReason"), "`rules/safety_level.rs`."))
    nd = pairs(src, "treatment/rpc.rs", "NOTIFICATION_DROP_REASONS", "RuleId", "NotificationDropReason")
    sd = pairs(src, "treatment/rpc.rs", "SEARCH_DROP_REASONS", "RuleId", "SearchDropReason")
    R.append(table("notificationDropReasons", "RuleId × NotificationDrop", nd, "`treatment/rpc.rs`."))
    R.append(table("searchDropReasons", "RuleId × SearchDrop", sd, "`treatment/rpc.rs`."))
    G = guards(src).split("\n\n", 1)
    out = {"names": "\n\n".join(E) + "\n\n" + more_names(src) + "\n\n" + G[0], "guards": G[1],
           "rules": "\n\n".join(R)}
    return {k: v.replace("[ ", "[") for k, v in out.items()}


# --- The original code as a Rust program ----------------------------------------

def block_end(s, k):
    """Index after the item that starts at `k`: its closing brace, or a semicolon outside brackets."""
    depth = 0
    while k < len(s):
        c = s[k]
        if c == '"':
            k = re.compile(r'"(?:[^"\\]|\\.)*"', re.S).match(s, k).end()
            continue
        if m := re.compile(r"b?'(?:[^'\\]|\\.)'").match(s, k):
            k = m.end()
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0 and c == "}":
                return k + 1
        elif c == ";" and depth == 0:
            return k + 1
        k += 1
    raise ValueError("unbalanced item")


def item(s, head):
    """The one item whose declaration matches `head`, with its attributes."""
    m = list(re.finditer(r"^((?:#\[(?:[^\[\]]|\[(?:[^\[\]]|\[[^\[\]]*\])*\])*\]\s*)*)(?:pub(?:\([\w: ]+\))? )?" + head, s, re.M))
    if len(m) != 1:
        raise ValueError(f"{len(m)} items match {head}")
    return s[m[0].start():block_end(s, m[0].end(1))]


def snake(name):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower()


def derives(s):
    """Replace what the strum and serde macros would generate by plain Rust."""
    out = []
    for m in re.finditer(r"#\[derive\(([^)]*)\)\]((?:\s*#\[[^\]]*\])*)\s*(?:pub(?:\([\w: ]+\))? )?enum (\w+) \{", s):
        names = [x.strip() for x in m[1].split(",")]
        body = s[m.end():block_end(s, m.end() - 1) - 1]
        variants, depth, cur = [], 0, ""
        for c in body:
            depth += (c in "([{") - (c in ")]}")
            if c == "," and depth == 0:
                variants.append(cur); cur = ""
            else:
                cur += c
        variants = [v.strip() for v in variants + [cur] if v.strip()]
        parsed = []
        for v in variants:
            given = re.search(r'#\[strum\(serialize = "(\w+)"\)\]', v)
            v = re.sub(r"#\[[^\]]*\]\s*", "", v)
            parsed.append((re.match(r"\w+", v)[0], v, given and given[1]))
        if any(n.endswith("VariantArray") for n in names):
            out.append(f"impl crate::strum::VariantArray for {m[3]} {{ const VARIANTS: &'static [Self] = &["
                       + ", ".join(f"Self::{n}" for n, _, _ in parsed) + "]; }")
        if any(n.endswith("IntoStaticStr") for n in names):
            plain = "snake_case" not in m[2]
            arms = "".join(f'{m[3]}::{n}{" { .. }" if re.match(r"\w+\s*[({]", v) else ""} => "{given or (n if plain else snake(n))}",'
                           for n, v, given in parsed)
            for ty in (m[3], "&" + m[3]):
                out.append(f"impl From<{ty}> for &'static str {{ fn from(x: {ty}) -> Self {{ match x {{ {arms} }} }} }}")
    def keep(m):
        names = [x.strip() for x in m[1].split(",")]
        names = [n for n in names if n and "strum" not in n and n.split("::")[-1] not in ("Serialize", "Deserialize", "VariantArray")]
        return "#[derive(" + ", ".join(names) + ")]"
    s = re.sub(r"#\[derive\(([^)]*)\)\]", keep, s)
    s = re.sub(r"#\[(?:strum|serde)\([^\]]*\)\]\s*", "", s)
    return s + "\n" + "\n".join(out) + "\n"

FOREIGN = r"\b(xai_\w+|strum|arc_swap|tracing|rustc_hash)(::|\s+as\b)"


def adapt(s, own=("xai_visibility_filtering",)):
    s = re.sub(r"^use serde::[^;]*;\n", "", s, flags=re.M)
    s = derives(s)
    s = re.sub(r"(?<!crate::)" + FOREIGN, r"crate::\1\2", s)
    return s


def consts(texts, owner, alias=()):
    names = set()
    for t in texts:
        for o in (owner, *alias):
            names |= set(re.findall(r"\b" + o + r"::([A-Z][A-Z0-9_]*)\b(?!\s*\()", t))
    return sorted(names - {"ENUM_VALUES", "SOURCE_READ_LABELS"})

PROBE = r"""
use crate::rules::engine::{wired, PostPolicy};
use crate::rules::rule_spec::DropAs;
use crate::rules::safety_level::SafetyLevel;
use strum::VariantArray;
pub(crate) fn levels() -> Vec<(SafetyLevel, PostPolicy)> { SafetyLevel::VARIANTS.iter().map(|&l| (l, wired(&l.spec().rules().lists()))).collect() }
pub(crate) fn kinds() -> Vec<PostPolicy> {
    let l = SafetyLevel::NotificationsWriterV2;
    l.post_kinds().map(|(_, r)| r).chain(l.retweet_source_rules()).map(|r| wired(&r.lists())).collect()
}
/// One letter for each rule a level lists, on the post's own context, and a sum over the failed nodes.
pub(crate) fn truths(level: SafetyLevel, viewer: &crate::models::ViewerFeatures, lists: &crate::params::CountryLists, candidate: &crate::models::PostCandidate, placement: crate::models::Placement) -> (String, u64) {
    use crate::rules::{rule_spec::{observed::evaluate_rule, Truth}, context::{viewer_countries, RuleContext}};
    use crate::hydration::Hydrator;
    let context = RuleContext::for_post(viewer, candidate, placement, viewer_countries(viewer, lists));
    let all = level.spec().rules().lists();
    let mut sum = 0u64;
    let text = all.user.iter().copied().chain(all.post.iter().map(|row| row.rule)).enumerate().map(|(i, rule)| match evaluate_rule(rule, &context) {
        Truth::True => 'T', Truth::False => '.',
        Truth::Unknown { default, failed } => {
            let bits: u64 = Hydrator::VARIANTS.iter().filter(|&&h| failed.contains(h)).map(|&h| 1u64 << h as u8).sum();
            sum = (sum + (i as u64 + 1) * (bits % 1000003)) % 1000003;
            if default { 'U' } else { 'u' } }
    }).collect();
    (text, sum)
}
pub(crate) fn drop_name(r: &crate::models::DropReason) -> String { format!("{:?}", DropAs::VARIANTS.iter().find(|d| d.reason() == *r).unwrap()) }
"""

LIMITED = """use crate::models::{LimitedActionType, LimitedEngagementReason, RequestViewer};
use crate::stubs::*;
use xai_feature_switches::FeatureSwitches;
pub(crate) struct LimitedActionsCopy { pub(crate) bundle: StringCenter }
"""

THRIFT = """use crate::limited::LimitedActionsPolicies;
use crate::models::{LimitedActionType, LimitedEngagement, LimitedEngagementReason};
use crate::limited::Prompt;
pub(crate) struct LimitedAction { pub(crate) limited_action_type: ThriftType, pub(crate) prompt: Option<Prompt> }
impl LimitedAction { fn new(limited_action_type: ThriftType, prompt: Option<Prompt>) -> Self { Self { limited_action_type, prompt } } }
pub(crate) struct LimitedActionsPolicy(pub(crate) Vec<LimitedAction>);
impl LimitedActionsPolicy { fn new(x: Vec<LimitedAction>) -> Self { Self(x) } }
pub(crate) struct LimitedEngagements(pub(crate) LimitedEngagementReason, pub(crate) Option<LimitedActionsPolicy>, pub(crate) String);
impl LimitedEngagements { fn new(r: LimitedEngagementReason, p: Option<LimitedActionsPolicy>, s: String) -> Self { Self(r, p, s) } }
fn limited_action_prompt(p: &Prompt, _: &str) -> Prompt { p.clone() }
fn limited_engagement_reason(r: LimitedEngagementReason) -> LimitedEngagementReason { r }
"""


def crate(upstream):
    """The Rust program: items cut out of the source, and the stand-ins they need."""
    read = lambda p: re.sub(r"^\s*;$", "", drop_tests(strip_comments(upstream[p])), flags=re.M)
    files = {}
    raw = {p: read(SERVICE + p) for p in """rules/action_kind.rs rules/context.rs rules/experiment.rs rules/levels.rs
        rules/tweet_rules.rs rules/author_rules.rs rules/search_rules.rs rules/safety_level.rs rules/engine.rs rules/rule_spec.rs
        rules/rule_spec/compiled.rs rules/rule_spec/conditions.rs rules/rule_spec/observed.rs rules/rule_spec/predicates.rs
        rules/rule_spec/rule.rs models/mod.rs models/author.rs models/region.rs models/safety_labels.rs models/tweet.rs
        models/verdict.rs models/viewer.rs hydration/hydrator.rs hydration/inventory.rs hydration/relation.rs params.rs quote.rs
        post_evaluator/retweet.rs treatment/rpc.rs hydration/sources.rs hydration/fetcher.rs hydration/mod.rs
        hydration/decode/author.rs clients/socialgraph_client.rs""".split()}
    models, search, notes, vfc = (read(CLIENT + p) for p in ("models.rs", "search.rs", "notifications.rs", "vf_client.rs"))
    e = raw["rules/engine.rs"]
    engine = re.sub(r"use crate::rules::demand::[^;]*;|\bHydration, HydrationPlan,|QuoteEntry, RequestRows, Unresolved,|use tracing::warn;", "",
                    e[:e.index("struct Level {")])
    engine += "\n".join(item(e, h) for h in (r"fn interned_name\(", r"fn named_policy\(", r"fn named\(", r"fn named_rows\("))
    engine = engine.replace("pub(super) struct PostPolicy", "pub(crate) struct PostPolicy")
    raw["rules/engine.rs"] = engine + r"""
pub(crate) fn wired(rules: &LevelLists) -> PostPolicy { named_policy(&mut Vec::new(), rules) }
impl PostPolicy {
    pub(crate) fn judge_post(&self, viewer: &ViewerFeatures, lists: &CountryLists, candidate: &PostCandidate, placement: Placement) -> Evaluation {
        let countries = viewer_countries(viewer, lists);
        let facts = compiled::request_facts(viewer, countries, self.used_facts);
        self.fold_post(viewer, candidate, placement, countries, facts)
    }
    pub(crate) fn judge_user(&self, viewer: &ViewerFeatures, lists: &CountryLists, user: &UserCandidate, placement: Placement) -> Evaluation {
        let countries = viewer_countries(viewer, lists);
        let facts = compiled::request_facts(viewer, countries, self.used_facts);
        self.user.evaluate_with_request_facts(&RuleContext::for_user(viewer, user, placement, countries), facts)
    }
}
"""
    p = raw["params.rs"]
    raw["params.rs"] = "use arc_swap::ArcSwap;\nuse std::sync::Arc;\nuse strum::VariantArray;\nuse xai_feature_switches::{FeatureSwitches, RecipientBuilder, Value};\n" + \
        "\n".join(item(p, h) for h in (r"enum CountryList \{", r"impl CountryList \{", r"const COUNTRY_LIST_COUNT", r"struct CountryListSet",
            r"impl CountryListSet", r"struct ViewerCountryMatch", r"struct CountryLists", r"struct CountryCodes", r"impl CountryCodes",
            r"impl CountryLists", r"fn parse\(", r"fn load\("))
    q = raw["quote.rs"]
    files["quote.rs"] = "use crate::models::{Decided, Evaluation, Verdict};\nuse crate::rules::{QuoteEntries, RerenderReason, RuleId, SafetyLevel};\n" + \
        "\n".join(item(q, h) for h in (r"enum PassOutcome", r"struct Rerendered", r"fn is_outer_shown", r"fn pass\(", r"fn judge\(", r"fn rerender\(")).replace("\nfn ", "\npub(crate) fn ")
    r = raw["post_evaluator/retweet.rs"]
    files["retweet.rs"] = """use crate::hydration::Hydrators;
use crate::models::{Evaluation, TweetId, Verdict};
use std::collections::HashMap as FxHashMap;
pub(crate) struct PostEvaluation { pub(crate) evaluation: Evaluation, pub(crate) source_tweet_id: Option<TweetId> }
""" + "\n".join(item(r, h) for h in (r"enum MergeSelection", r"fn merge_source\(", r"fn requested_selection\(", r"fn merge_verdicts\(")).replace("\nfn merge_s", "\npub(crate) fn merge_s")
    files["treatment.rs"] = """use crate::models::*;
use xai_visibility_filtering::models::FilteredReason;
use xai_visibility_filtering_proto as vf_pb;
""" + item(raw["treatment/rpc.rs"], r"fn proto_action\(")
    # hydration: the node table with the real stakes, and the two facts about sources it asks for
    s = raw["hydration/sources.rs"]
    table = re.search(r"^sources! \{(.*?)^\}", s, re.S | re.M)[1]
    sources = re.findall(r"(\w+) => (\"\w+\"),", table)
    decides = {}
    for f in sorted(p for p in upstream if p.startswith(SERVICE + "hydration/sources/")):
        decides |= dict(re.findall(r"impl SourceFetch for source::(\w+) \{\s*const DECIDES_EXISTENCE: bool = (\w+);", read(f)))
    h = raw["hydration/hydrator.rs"]
    fields = sorted(set(re.findall(r"\bQ::(\w+)", h)))
    files["hydration/mod.rs"] = "pub mod hydrator; pub mod inventory; pub mod relation;\npub use hydrator::*;\nuse sources::Source; use relation::Relation;\n" + \
        "\n".join(item(raw["hydration/mod.rs"], x) for x in (r"enum Lookup", r"enum Cause")) + item(raw["hydration/decode/author.rs"], r"enum AuthorNotFound") + \
        "\npub(crate) mod fetcher { use super::sources::Source; use super::relation::Relation;\n" + "\n".join(item(raw["hydration/fetcher.rs"], x) for x in (r"enum Owner", r"struct FetcherId")) + "}\n" + \
        "pub(crate) mod sources {\n#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]\npub(crate) enum Source { " + ", ".join(n for n, _ in sources) + " }\nimpl Source {\n" + \
        "pub(crate) const fn decides_existence(self) -> bool { match self { " + ", ".join(f"Self::{n} => {decides[n]}" for n, _ in sources) + " } }\n" + \
        "pub(crate) const fn backend_label(self) -> &'static str { match self { " + ", ".join(f"Self::{n} => {b}" for n, b in sources) + " } } }\n}\n"
    raw["hydration/relation.rs"] = "use crate::hydration::{Hydrator, Hydrators};\nuse crate::models::*;\n" + \
        "\n".join(item(raw["hydration/relation.rs"], x) for x in (r"enum Relation", r"impl Relation"))
    for k in ("hydration/hydrator.rs", "hydration/inventory.rs", "hydration/relation.rs"):
        raw[k] = raw[k].replace("pub(super)", "pub(crate)")
    sg = raw["clients/socialgraph_client.rs"]
    files["clients/mod.rs"] = "pub mod socialgraph_client;\n"
    files["clients/socialgraph_client.rs"] = item(sg, "enum Graph ") + item(sg, "enum EdgeDirection ")
    for k in raw:
        if k.split("/")[0] in ("rules", "models") or k in ("params.rs", "hydration/hydrator.rs", "hydration/inventory.rs", "hydration/relation.rs"):
            files[k] = raw[k]
    files["rules/probe.rs"] = PROBE
    files["rules/rule_spec.rs"], n = re.subn(r"(strum::IntoStaticStr)(\)\]\s*#\[strum\(serialize_all = \"snake_case\"\)\]\s*pub\(super\) enum DropAs)", r"\1, strum::VariantArray\2", files["rules/rule_spec.rs"])
    assert n == 1
    la = read(SERVICE + "params/limited_actions.rs")
    prompts = item(la, r"impl LimitedActionsCopy")
    prompts = prompts[prompts.index("    fn prompts<'p>"):]
    policies = item(la, r"impl LimitedActionsPolicies")
    files["limited.rs"] = LIMITED + "\n".join(item(la, x) for x in (r"const LIMITED_ACTIONS_KEY", r"const COPY_NAMESPACE_KEY", r"const PROMPT_TYPE_KEY",
        r"const LEARN_MORE_URL_KEY", r"const GENERIC_SUBTEXT_NAMESPACES", r"const KEY_CAPACITY", r"const LEARN_MORE_PLACEHOLDER", r"enum Missing",
        r"struct LimitedAction \{", r"struct Prompt \{", r"enum PromptKind", r"struct PromptCopy", r"fn key_in", r"impl<'a> PromptCopy",
        r"struct LimitedActionsPolicies")) + "\nimpl LimitedActionsCopy {\n" + prompts + "\n" + policies.replace("pub(super) fn resolve", "pub(crate) fn resolve")
    th = read(SERVICE + "treatment/thrift.rs")
    types = item(th, r"fn limited_action_type\(")
    files["thrift.rs"] = THRIFT + "\nopen! { ThriftType { " + ", ".join(f"{n} = {i}" for i, n in enumerate(sorted(set(re.findall(r"T::(\w+)", types))))) + " } }\n" + \
        types.replace("action::LimitedActionType", "ThriftType") + "\npub(crate) " + item(th, r"fn limited_engagements\(")
    files["rules/mod.rs"] = "pub(crate) mod probe;\n" + read(SERVICE + "rules/mod.rs").replace("mod demand;", "").replace("pub use engine::RuleEngine;", "")
    files["result_label.rs"] = "pub(crate) " + item(read(SERVICE + "result_label.rs"), r"(?:const )?fn snake").removeprefix("pub(crate) ")
    # visibility-filtering-client
    i, j = models.index("#[derive"), models.index("enum ThriftField")
    files["client/mod.rs"] = "pub mod models; pub mod search; pub mod notifications; pub mod vf_client;\n"
    files["client/models.rs"] = "use xai_visibility_filtering_proto as vf_pb;\n" + models[i:j] + models[models.index("macro_rules! proto_oneof"):]
    files["client/search.rs"] = "\n".join(item(search, x) for x in (r"struct SearchPreferences", r"impl Default for SearchPreferences", r"enum SearchQueryScope", r"struct SearchContext"))
    files["client/notifications.rs"] = "use xai_x_thrift::safety_level::SafetyLevel;\n" + item(notes, r"enum NotificationKind") + \
        "impl NotificationKind { " + item(notes[notes.index("impl NotificationKind"):].replace("    pub const fn level", "pub const fn level"), r"const fn level") + "}\n"
    body = vfc[vfc.index("let mut out: HashMap<u64, Result<TweetVisibility>>"):]
    body = body[:body.index("let failed_ids")]
    files["client/vf_client.rs"] = """use super::models::{Action, FilteredReason};
use std::collections::{HashMap, HashSet};
use xai_visibility_filtering_proto as vf_pb;
type Result<T> = std::result::Result<T, String>;
macro_rules! anyhow { ($($t:tt)*) => { format!($($t)*) }; }
""" + "\n".join(item(vfc, x) for x in (r"struct TweetVisibility", r"const XAI_VF_MAX_BATCH_SIZE", r"fn result_to_visibility", r"fn chunk_results")) + """
pub fn filter_tweets(tweet_ids: &[u64], send: impl Fn(&[u64]) -> Result<Vec<vf_pb::TweetVisibilityResult>>) -> HashMap<u64, Result<TweetVisibility>> {
    if tweet_ids.is_empty() { return HashMap::new(); }
    let chunks = tweet_ids.chunks(XAI_VF_MAX_BATCH_SIZE);
    let responses = chunks.clone().map(|chunk| send(chunk).map(|results| chunk_results(chunk, results)));
    """ + body + "out\n}\n"
    texts = list(files.values()) + [vfc]
    levels_ = consts(texts, "ThriftLevel") + ["NOTIFICATIONS_FOLLOW", "NOTIFICATIONS_WRITER_V2"]
    news = lambda ty, names, base=0, step=1: f"open! {{ {ty} {{ " + ", ".join(f"{n} = {base + step * i}" for i, n in enumerate(sorted(set(names)))) + " } }\n"
    control = sorted(set(re.findall(r"ConversationControlArm::(\w+)", "".join(texts))))
    protos = sorted(set(re.findall(r"vf_pb::SafetyLevel::(\w+)", "".join(texts))))
    files["generated.rs"] = f"""
pub mod xai_x_thrift {{
  pub mod action {{ {news("AppealablePolicy", consts(texts, "AppealablePolicy"))} {news("InterstitialAction", consts(texts, "InterstitialAction"))}
    #[derive(Clone, Copy, Debug, PartialEq)] pub enum InterstitialReason {{ ContainsNsfwMedia(bool), Nudity(bool), PossiblyUndesirable(bool), Sensitive(bool), SensitiveUser(bool), Violence(bool) }} }}
  pub mod safety_result {{ {news("SafetyResultReason", re.findall(r"^    ([A-Z][A-Z_]+),$", raw["rules/rule_spec.rs"], re.M) + consts(texts, "ThriftSafetyResultReason") + consts(texts, "SafetyResultReason"))} }}
  pub mod tweet_safety_label {{ {news("SafetyLabelType", consts(texts, "SafetyLabelType"), 3, 11)} }}
  pub mod safety_level {{ {news("SafetyLevel", levels_, 5, 3)} }}
}}
pub mod xai_core_entities {{
  pub mod entities {{
    #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum ConversationControlArm {{ {", ".join(control)}, Other }}
    pub const ARMS: &[ConversationControlArm] = &[{", ".join("ConversationControlArm::" + c for c in control + ["Other"])}];
    #[derive(Clone, Debug, PartialEq, Eq)] pub struct ConversationControl {{ pub arm: ConversationControlArm, pub conversation_tweet_author_id: u64, pub invited_user_ids: Vec<u64>, pub allowed_country_codes: Vec<String> }}
    #[derive(Clone, Debug, PartialEq, Eq)] pub enum TakedownReason {{ LegalRequest {{ country_code: String }}, UnspecifiedReason {{ country_code: String }}, Dmca, BystanderReport {{ country_code: String }}, HatefulImagery, SensitiveImagery, Unknown }}
    #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum MuteOption {{ ExcludeFollowingAccounts, Other }}
    #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum MuteSurface {{ Notifications, Other }}
    #[derive(Clone, Debug)] pub struct GizmoduckMutedKeyword {{ pub keyword: String, pub mute_surfaces: Vec<MuteSurface>, pub mute_options: Vec<MuteOption> }}
  }}
  pub mod gizmoduck_client {{ {news("QueryFields", fields)} }}
}}
pub mod xai_visibility_filtering_proto {{
  #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum SafetyLevel {{ {", ".join(protos)} }}
  pub const LEVELS: &[SafetyLevel] = &[{", ".join("SafetyLevel::" + x for x in protos)}];
  #[derive(Clone, Debug, PartialEq)] pub struct KeywordMatch {{ pub keyword: String }}
  #[derive(Clone, Debug, PartialEq)] pub struct DropReason {{}}
  #[derive(Clone, Debug, PartialEq)] pub struct Action {{ pub kind: Option<action::Kind> }}
  #[derive(Clone, Debug, PartialEq)] pub struct SafetyResult {{ pub action: Option<Action> }}
  #[derive(Clone, Debug, PartialEq)] pub struct FilteredReason {{ pub reason: Option<filtered_reason::Reason> }}
  #[derive(Clone, Debug, PartialEq)] pub struct TweetVisibilityResult {{ pub tweet_id: u64, pub action: Option<Action>, pub filtered_reason: Option<FilteredReason> }}
  pub mod action {{ #[derive(Clone, Debug, PartialEq)] pub enum Kind {{ NotEvaluated(bool), Allow(bool), Drop(super::DropReason), Interstitial(bool), Downrank(bool), Tombstone(bool), Avoid(bool) }} }}
  pub mod filtered_reason {{ #[derive(Clone, Debug, PartialEq)] pub enum Reason {{ {", ".join(re.sub(r"\(.*\)", "", v.strip()) + ("(super::" + re.search(r"\((\w+)\)", v)[1] + ")" if "(" in v else "(bool)") for v in re.search(r"pub enum FilteredReason \{(.*?)\n\}", models, re.S)[1].strip().strip(",").split(","))} }} }}
}}
"""
    files["main.rs"] = DRIVER
    return {k: v if k == "main.rs" else adapt(v) for k, v in files.items()}


# --- The two programs ----------------------------------------------------------

DRIVER = r'''#![allow(warnings)]
macro_rules! open { ($ty:ident { $($name:ident = $value:expr),* $(,)? }) => {
    #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)] pub struct $ty(pub i32);
    impl $ty { $(pub const $name: Self = Self($value);)* pub const ENUM_VALUES: &'static [Self] = &[$(Self::$name),*]; }
    impl std::fmt::Debug for $ty { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { $(if *self == Self::$name { return f.write_str(stringify!($name)); })* write!(f, "{}", self.0) } }
} }
mod generated; pub use generated::*;
pub mod client; mod clients; mod hydration; mod models; mod params; mod limited; mod quote; mod result_label; mod retweet; mod rules; mod thrift; mod treatment;
pub use client as xai_visibility_filtering;
pub mod strum { pub trait VariantArray: Sized + 'static { const VARIANTS: &'static [Self]; } }
pub mod tracing { macro_rules! warn_ { ($($t:tt)*) => {} } pub(crate) use warn_ as warn; }
pub mod arc_swap {
    use std::sync::{Arc, RwLock};
    pub struct ArcSwap<T>(RwLock<Arc<T>>);
    impl<T> ArcSwap<T> {
        pub fn from_pointee(x: T) -> Self { Self(RwLock::new(Arc::new(x))) }
        pub fn load(&self) -> Arc<T> { self.0.read().unwrap().clone() }
        pub fn store(&self, x: Arc<T>) { *self.0.write().unwrap() = x; }
    }
}
pub mod xai_feature_switches {
    use std::collections::HashMap;
    #[derive(Clone, Debug)] pub enum Value { String(String), Bool(bool) }
    impl Value { pub fn as_str(&self) -> Option<&str> { match self { Self::String(s) => Some(s), _ => None } } }
    /// Values by the reason a recipient names, or by "" when it names none.
    #[derive(Default)] pub struct FeatureSwitches(pub HashMap<String, Results>);
    #[derive(Default)] pub struct Results { pub arrays: HashMap<String, Vec<Value>>, pub strings: HashMap<String, String> }
    pub trait Recipient { fn reason(&self) -> String; }
    impl Recipient for () { fn reason(&self) -> String { String::new() } }
    pub struct RecipientBuilder; impl RecipientBuilder { pub fn new() -> Self { Self } pub fn build(self) {} }
    impl FeatureSwitches { pub fn match_recipient<R: Recipient>(&self, r: &R) -> &Results { &self.0[&r.reason()] } }
    impl Results {
        pub fn get_array_no_impression(&self, k: &str) -> Option<&Vec<Value>> { self.arrays.get(k) }
        pub fn get_array(&self, k: &str) -> Option<&Vec<Value>> { self.arrays.get(k) }
        pub fn get_string_no_impression(&self, k: &str) -> Option<&str> { self.strings.get(k).map(String::as_str) }
        pub fn matched_experiments_for_param(&self, _: &str) -> Option<()> { None }
    }
}
/// Stands in for the string bundle, the viewer recipient and the metrics client.
pub mod stubs {
    use crate::models::{LimitedEngagementReason, RequestViewer};
    use std::marker::PhantomData;
    pub const DEFAULT_LANGUAGE: &str = "en";
    pub struct StringCenter(pub usize);
    impl StringCenter { pub fn get(&self, key: &str, _: &str, _: Option<&str>) -> Option<String> { ((key.len() + self.0) % 4 != 0).then(|| key.to_owned()) } }
    pub fn translate(_: &str, _: &str) -> Option<&'static str> { None }
    pub struct Metrics; impl Metrics { pub fn count(&self, _: &(), _: [&str; 2], _: u64) {} }
    pub const LIMITED_ACTIONS_POLICY_MISSES: () = ();
    pub struct ViewerRecipient<'a>(Option<LimitedEngagementReason>, PhantomData<&'a ()>);
    impl<'a> ViewerRecipient<'a> {
        pub fn new(_: &'a RequestViewer) -> Self { Self(None, PhantomData) }
        pub fn with_language(self, _: Option<&'a str>) -> Self { self }
        pub fn set_reason(&mut self, r: LimitedEngagementReason) { self.0 = Some(r); }
    }
    impl crate::xai_feature_switches::Recipient for ViewerRecipient<'_> { fn reason(&self) -> String { format!("{:?}", self.0.unwrap()) } }
}
pub mod xai_twittercontext_proto { #[derive(Clone, Debug, Default, PartialEq)] pub struct TwitterContextViewer { pub user_id: i64, pub client_application_id: i64, pub user_agent: String, pub request_country_code: String, pub request_language_code: String } }
pub mod xai_strato { #[derive(Clone, Debug, Default, PartialEq, Eq)] pub struct Bytes(pub Vec<u8>); impl std::ops::Deref for Bytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } } }
/// Stands in for the unpublished tokenizer: lower-case words, and a phrase matches consecutive ones.
pub mod xai_post_text {
    pub struct TweetTokenizer; pub type Words = Vec<String>;
    impl TweetTokenizer { pub fn new() -> Self { Self } pub fn tokenize(&self, s: &str) -> Words { s.split_whitespace().map(|w| w.to_lowercase()).collect() } }
    #[derive(Clone, Debug)] pub struct UserMutes(Vec<Words>);
    impl UserMutes { pub fn new(p: Vec<Words>) -> Self { Self(p) } pub fn is_empty(&self) -> bool { self.0.is_empty() } pub fn phrases(&self) -> &[Words] { &self.0 }
        pub fn matches(&self, t: &Words) -> bool { self.0.iter().any(|p| t.windows(p.len()).any(|w| w == &p[..])) } }
}
pub mod xai_safety_label_store_proto {
    #[derive(Clone, Default)] pub struct SafetyLabelMap { pub labels: std::collections::BTreeMap<i32, SafetyLabel> }
    #[derive(Clone, Default)] pub struct SafetyLabel { pub source: Option<String>, pub safety_label_source: Option<safety_label::SafetyLabelSource> }
    pub mod safety_label { #[derive(Clone)] pub enum SafetyLabelSource { ToolAction(()), Other(()) } }
}
use crate::hydration::{Cause, Hydrator, Hydrators, Lookup, inventory::{classify, Answer, Effect, Stake, Tier}};
use crate::models::*;
use crate::rules::{engine::PostPolicy, probe, SafetyLevel, WireLevel};
use crate::strum::VariantArray;
use crate::xai_core_entities::entities::{ConversationControl, GizmoduckMutedKeyword, MuteOption, MuteSurface, TakedownReason, ARMS};
use crate::xai_feature_switches::{FeatureSwitches, Results, Value};
use crate::xai_visibility_filtering::search::{SearchPreferences};
use std::collections::HashMap;
use std::fmt::Write as _;
use std::num::NonZeroU64;

/// Decodes one case. The Lean runner makes the same choices from the same numbers.
struct Case<'a> { left: std::slice::Iter<'a, u64>, percent: u64, calm: bool, ids: &'a [u64] }
const COUNTRIES: [&str; 12] = ["", "us", "DE", "in", "br", "xx", "xy", "KV", "gb", "fr", "x1", "Us"];
const SOURCES: [&str; 14] = ["", "hackedmaterials", "OneOff", "stale_tweet", "limited_replies", "local_tweet", "bot_id_1", "Abuse", "copy|link", "copy|", "a|b|c", "scams", "hse2", "A"];
const TEXTS: [&str; 5] = ["", "Spam now", "PROMO time", "spam promo", "promos"];
impl Case<'_> {
    fn pick(&mut self, n: u64) -> u64 { self.left.next().expect("the case is long enough") % n }
    fn at(&mut self, n: u64) -> usize { self.pick(n) as usize }
    fn flag(&mut self) -> bool { self.pick(100) < self.percent }
    fn likely(&mut self, n: u64) -> bool { let on = self.flag(); self.pick(n) == 0 || on }
    fn mood(&mut self) { self.percent = [0, 0, 0, 1, 3, 8, 20, 80][self.at(8)]; if self.calm { self.percent = self.percent.min(6); } }
    fn country(&mut self) -> Option<String> { let k = self.at(14); COUNTRIES.get(k).map(|c| c.to_string()) }
    fn user(&mut self) -> u64 { 1 + self.pick(3) }
    fn some_user(&mut self) -> Option<u64> { self.flag().then(|| self.user()) }
    fn codes(&mut self) -> Vec<String> { [&["US"][..], &["de", "XX"], &["IN", "br"]].get(self.at(6)).map_or(vec![], |c| c.iter().map(|c| c.to_string()).collect()) }
    fn labels(&mut self) -> SafetyLabelMap { self.mood();
        let mut proto = xai_safety_label_store_proto::SafetyLabelMap::default();
        let (forced, label_none) = (self.at(120), SafetyLabelType(-1));
        for (i, label) in SafetyLabelType::ENUM_VALUES.iter().copied().chain([SafetyLabelType(9999)]).enumerate() {
            if self.flag() || i == forced || label == match forced { 60..70 => SafetyLabelType::FOSNR_ABUSE_INSULTS, 70..86 => SafetyLabelType::GORE_AND_VIOLENCE_HIGH_PRECISION, 86..104 => SafetyLabelType::NSFW_HIGH_PRECISION, 104.. => SafetyLabelType::NSFW_CARD_IMAGE, _ => label_none } {
                let agent = self.pick(2) == 0;
                let source = self.at(16);
                use xai_safety_label_store_proto::safety_label::SafetyLabelSource::*;
                proto.labels.insert(label.0, xai_safety_label_store_proto::SafetyLabel {
                    source: SOURCES.get(source).map(|s| s.to_string()), safety_label_source: if agent { Some(ToolAction(())) } else { Some(Other(())) } });
            }
        }
        SafetyLabelMap::from_proto_label_types(&proto)
    }
    fn nodes(&mut self) -> Hydrators { self.mood(); let mut s = Hydrators::empty(); for &h in Hydrator::VARIANTS { if self.flag() { s = s.with(h); } } s }
    fn edges(&mut self) -> EdgeSet { self.mood(); let mut s = EdgeSet::default(); if self.pick(4) == 0 { s = s.with(Hydrator::Follows); } for &h in Hydrator::VARIANTS { if self.flag() { s = s.with(h); } } s }
    fn viewer(&mut self) -> ViewerFeatures { self.mood();
        let logged_in = self.pick(5) != 0;
        let id = self.user();
        let profile = ViewerProfile {
            allows_sensitive_media: self.flag(),
            viewer_age: [ViewerAge::Unknown, ViewerAge::NotStated, ViewerAge::Known(17), ViewerAge::Known(18)][self.at(4)],
            has_verified_badge: self.flag(), has_idv_premium: self.flag(), is_read_only: self.flag(), account_country_code: self.country(),
            is_suspended: self.flag(), is_deactivated: self.flag(), has_uqf_enabled: self.likely(3), mention_filter_is_following: self.flag(), has_blink_label: self.flag(),
            notification_filters: NotificationFilters { no_confirmed_email: self.flag(), no_confirmed_phone: self.flag(), default_profile_image: self.flag(), new_users: self.flag(), not_followed_by: self.flag() },
            notification_muted_keywords: {
                let (anyone, following, elsewhere) = (self.flag(), self.flag(), self.flag());
                let word = |on: bool, w: &str, s, o: &[MuteOption]| on.then(|| GizmoduckMutedKeyword { keyword: w.into(), mute_surfaces: vec![s], mute_options: o.to_vec() });
                let keywords: Vec<_> = [word(anyone, "SPAM", MuteSurface::Notifications, &[]), word(following, "promo", MuteSurface::Notifications, &[MuteOption::ExcludeFollowingAccounts]),
                    word(elsewhere, "time", MuteSurface::Other, &[])].into_iter().flatten().collect();
                NotificationMutedKeywords::of(&keywords, &[])
            },
        };
        let verified = self.flag();
        let country = self.country();
        let blur = VerifyBlurSupport::VARIANTS.get(self.at(5)).copied();
        let on = self.pick(64);
        let switches_on = ClientSwitch::VARIANTS.iter().copied().filter(|&s| on >> (s as u64) & 1 == 1).collect();
        let rule_switches = if self.pick(2) == 1 { RuleSwitchSet::DEFAULT_ON.with(RuleSwitch::RegulatedGoodsGambling) } else { RuleSwitchSet::DEFAULT_ON };
        let search = SearchContext { preferences: SearchPreferences { safe_search: self.pick(2) == 1, hide_blocked_and_muted: self.pick(2) == 1 },
            query_scope: if self.pick(2) == 1 { SearchQueryScope::FromAuthor } else { SearchQueryScope::Unspecified } };
        ViewerFeatures {
            viewer: if logged_in { Viewer::LoggedIn { id, profile, has_age_verified_18_label: verified } } else { Viewer::LoggedOut },
            facts: RequestFacts::new(RequestViewer::new(Some(id), country), ClientCapability { verify_blur_support: blur, switches_on })
                .with_rule_switches(rule_switches).with_search(search),
        }
    }
    fn lists(&mut self) -> params::CountryLists {
        let lists = params::CountryLists::starting_at_default();
        let mut results = Results::default();
        for key in ["country_specific_nsfw_content_gating_countries", "country_specific_nsfw_content_gating_age_verification_countries",
            "country_specific_nsfw_content_gating_tombstone_countries", "country_specific_nsfw_content_gating_local_regulations_countries"] {
            let set: Option<&[&str]> = [None, None, Some(&["US", "de"][..]), Some(&["us", "usa"]), Some(&["zz", "Fr", "br"]), Some(&[])][self.at(6)];
            if let Some(set) = set { results.arrays.insert(key.into(), set.iter().map(|s| Value::String(s.to_string())).collect()); }
        }
        lists.refresh(&FeatureSwitches(HashMap::from([(String::new(), results)])));
        lists
    }
    fn author(&mut self) -> UserEntity { self.mood();
        UserEntity {
            id: self.user(),
            features: AuthorFeatures { is_suspended: self.flag(), is_deactivated: self.flag(), is_protected: self.flag(), is_nsfw_user: self.flag(), is_nsfw_admin: self.flag(), is_erased: self.flag(), is_offboarded: self.flag() },
            labels: { let mut s = AuthorLabelSet::default(); let forced = self.at(42); for &l in AuthorLabel::VARIANTS { if self.flag() || l as usize == forced { s.insert(l); } } s },
            profile: AuthorProfile { has_default_profile_image: self.flag(), is_new_account: self.flag() },
            lacks_confirmed_email: self.flag(), lacks_verified_phone: self.flag(),
        }
    }
    fn takedowns(&mut self) -> Vec<TakedownReason> {
        if self.pick(3) != 0 { return vec![]; }
        (0..1 + self.pick(2)).map(|_| {
            let kind = self.pick(7); let country_code = COUNTRIES[self.at(12)].to_string();
            match kind { 0 => TakedownReason::LegalRequest { country_code }, 1 => TakedownReason::UnspecifiedReason { country_code }, 2 => TakedownReason::Dmca,
                3 => TakedownReason::BystanderReport { country_code }, 4 => TakedownReason::HatefulImagery, 5 => TakedownReason::SensitiveImagery, _ => TakedownReason::Unknown }
        }).collect()
    }
    fn post(&mut self) -> PostEntity { self.mood();
        let tweet_id = self.ids[self.at(self.ids.len() as u64)];
        PostEntity {
            tweet_id,
            source_tweet_id: self.some_user(),
            tweet_features: TweetFeatures {
                text: PostText::new(xai_strato::Bytes(TEXTS[self.at(5)].as_bytes().to_vec())),
                media: MediaFeature { has_media: self.likely(2), has_uploaded_media: false, has_dmca_media: self.flag(), geo_allow_list: self.codes(), geo_deny_list: self.codes() },
                takedown_reasons: self.takedowns(),
                nsfw: NsfwFeature { user: self.likely(4), admin: self.likely(4) },
                is_nullcast: self.flag(),
                community_id: self.likely(6).then(|| self.user()).and_then(NonZeroU64::new),
                trusted_friends_list_id: self.some_user(),
                latest_edit_tweet_id: [None, None, Some(tweet_id), Some(tweet_id + 1), Some(3)][self.at(5)],
                exclusive_conversation_author_id: self.some_user(),
                article_id: self.some_user().and_then(NonZeroU64::new),
                narrowcast_place_id: self.some_user(),
                reaction_context: None,
                quoted_tweet_id: None,
            },
            safety_labels: self.labels(),
            conversation_control: (self.pick(3) == 0).then(|| ConversationControlFeatures {
                control: ConversationControl { arm: ARMS[self.at(ARMS.len() as u64)], conversation_tweet_author_id: self.user(), invited_user_ids: if self.pick(3) == 0 { vec![2, 3] } else { vec![] },
                    allowed_country_codes: [&["US"][..], &["EUR", "in"], &["cas", "Fr"], &[]][self.at(4)].iter().map(|s| s.to_string()).collect() },
                viewer_country: self.country().map(Into::into),
            }),
            community_moderation: CommunityModeration { is_hidden: self.flag(), is_author_removed: self.likely(8) },
            viewer_is_community_moderator: [None, Some(true), Some(false)][self.at(3)],
            viewer_is_removed_from_community: self.flag(),
            article_lifecycle: [None, Some(ArticleLifecycle::Published), Some(ArticleLifecycle::SoftDeleted), Some(ArticleLifecycle::Draft)][self.at(4)],
            article_has_media: self.flag(),
            reacted_to_post_safety_labels: self.labels(),
            reacted_to_author_is_protected: self.flag(),
            conversation_root_author_blocks_viewer: self.flag(),
        }
    }
}

fn verdict(v: &Verdict) -> String {
    match v {
        Verdict::Withheld(d) => match &d.value {
            Withholding::Drop(r) => format!("drop {} {:?}", probe::drop_name(r), d.id),
            Withholding::Tombstone(r) => format!("tombstone {r:?} {:?}", d.id),
        },
        Verdict::Fosnr(d) => { let (k, r) = match &d.value { Notice::SoftIntervention(r) => ("soft", r), Notice::Appealable(r) => ("appeal", r) };
            format!("{k} {:?} {} {} {} {:?}", r.policy, r.level, r.proactive, r.appeal_submitted, d.id) }
        Verdict::Shown { label_interstitial, media, engagement } => {
            let mut s = "shown".to_string();
            if let Some(d) = label_interstitial { match &d.value {
                LabelInterstitial::PublicInterest(p) => write!(s, " public {:?} {} {:?}", p.reason, p.limit.map_or("-".into(), |l| format!("{l:?}")), d.id),
                LabelInterstitial::EmergencyDynamic(c) => write!(s, " emergency <{}> <{}> {:?}", c.copy, c.link.as_deref().unwrap_or("-"), d.id) }.unwrap(); }
            if let Some(d) = media { match &d.value {
                MediaRestriction::MediaInterstitial(m) => write!(s, " blur {} {} {:?}", format!("{:?}", m.reason).split('(').next().unwrap(), m.prompt.is_some(), d.id),
                MediaRestriction::NsfwInterstitial => write!(s, " legacy {:?}", d.id) }.unwrap(); }
            if let Some(d) = engagement { write!(s, " limit {} {:?}", d.value.reasons().map(|r| format!("{r:?}")).collect::<Vec<_>>().join("+"), d.id).unwrap(); }
            s
        }
    }
}
fn bits(h: Hydrators) -> u64 { Hydrator::VARIANTS.iter().filter(|&&x| h.contains(x)).map(|&x| 1u64 << x as u8).sum() }
fn show(e: &Evaluation) -> String {
    match e {
        Evaluation::Complete { verdict: v, fail_open_defaults: d } => format!("complete {} {}", verdict(v), bits(*d)),
        Evaluation::Partial { verdict: v, fail_open_defaults: d } => format!("partial {} {}", verdict(v), bits(*d)),
        Evaluation::NotFound(l) => format!("notfound {l:?}"), Evaluation::Deleted(d) => format!("deleted {d:?}"), Evaluation::Failed(l) => format!("failed {l:?}"),
    }
}
fn other(k: usize, e: &Evaluation) -> Evaluation {
    match k { 0 => Evaluation::NotFound(Lookup::Tweet), 1 => Evaluation::Deleted(Deletion::Deleted), 2 => Evaluation::Deleted(Deletion::BounceDeleted), 3 => Evaluation::Failed(Lookup::Author), _ => e.clone() }
}
fn seen(v: &client::vf_client::TweetVisibility) -> String { format!("{} {}", head(&v.action), v.reason.as_ref().map_or("-".into(), |r| head(r))) }
fn head(x: &impl std::fmt::Debug) -> String { let s = format!("{x:?}"); s.split([' ', '(']).next().unwrap().to_string() }

fn wire(id: u64, s: u64) -> xai_visibility_filtering_proto::TweetVisibilityResult {
    use xai_visibility_filtering_proto as pb;
    use pb::action::Kind::*;
    let action = [None, Some(None), Some(Some(NotEvaluated(true))), Some(Some(Allow(true))), Some(Some(Drop(pb::DropReason {}))), Some(Some(Interstitial(true))),
        Some(Some(Downrank(true))), Some(Some(Tombstone(true))), Some(Some(Avoid(true)))][((id + s) % 9) as usize].clone().map(|kind| pb::Action { kind });
    use pb::filtered_reason::Reason as R;
    let reason = [None, Some(None), Some(Some(R::ContainNsfwMedia(true))), Some(Some(R::SafetyResult(pb::SafetyResult { action: Some(pb::Action { kind: Some(Drop(pb::DropReason {})) }) }))),
        Some(Some(R::ViewerBlocksAuthor(true)))][((id * 3 + s) % 5) as usize].clone().map(|reason| pb::FilteredReason { reason });
    pb::TweetVisibilityResult { tweet_id: id, action, filtered_reason: reason }
}

fn case(line: &[u64], ids: &[u64], levels: &[(SafetyLevel, PostPolicy)], kinds: &[PostPolicy], held: &mut Vec<Evaluation>, out: &mut String) {
    let mut c = Case { left: line.iter(), percent: 0, calm: false, ids };
    c.calm = c.pick(2) == 0;
    let viewer = c.viewer();
    let lists = c.lists();
    let (author, edges, post) = (c.author(), c.edges(), c.post());
    let failed = if c.pick(2) == 0 { Hydrators::empty() } else { let calm = std::mem::replace(&mut c.calm, false); let s = c.nodes(); c.calm = calm; s };
    let placement = [Placement::Standalone, Placement::InnerQuoted { outer: TweetId(9) }, Placement::RetweetSource][c.at(3)];
    let quote = (c.pick(2) == 0).then(|| { let quoting_author = c.user(); Quote { link: QuoteLink { outer: TweetId(9), quoting_author }, pair_edges: c.edges() } });
    let candidate = PostCandidate { author: author.clone(), edges, post, failed };
    let user = UserCandidate { user: author, edges, quote, failed };
    let posts: Vec<_> = levels.iter().map(|(_, p)| p.judge_post(&viewer, &lists, &candidate, placement)).collect();
    let users: Vec<_> = levels.iter().map(|(_, p)| p.judge_user(&viewer, &lists, &user, placement)).collect();
    for e in posts.iter().chain(&users) { writeln!(out, "{}", show(e)).unwrap(); }
    for p in kinds { writeln!(out, "{}", show(&p.judge_post(&viewer, &lists, &candidate, placement))).unwrap(); }
    for (l, _) in levels { let (text, sum) = probe::truths(*l, &viewer, &lists, &candidate, placement); writeln!(out, "rules {l:?} {text} {sum}").unwrap(); }
    // Compositions over these evaluations and those of the case before.
    for (i, (level, _)) in levels.iter().enumerate() {
        let (own, theirs) = (other(c.at(12), &posts[i]), held.get(i).cloned().unwrap_or(Evaluation::Failed(Lookup::Tweet)));
        let theirs = other(c.at(12), &theirs);
        let mut sources = HashMap::from([(TweetId(7), theirs.clone())]);
        let named = [None, Some(TweetId(7)), Some(TweetId(7)), Some(TweetId(8))][c.at(4)];
        let merged = retweet::merge_source(retweet::PostEvaluation { evaluation: own.clone(), source_tweet_id: named }, &sources).0.evaluation;
        let outer = [None, Some(quote::is_outer_shown(&theirs)), Some(true)][c.at(3)];
        let unquoted = c.pick(4) == 0;
        let author = [None, Some(other(c.at(12), &users[i])), Some(users[i].clone())][c.at(3)].clone();
        let passed = quote::pass(*level, outer, unquoted, &own, author.as_ref());
        let sent = treatment::proto_action(merged.verdict());
        let seen_ = client::vf_client::result_to_visibility(xai_visibility_filtering_proto::TweetVisibilityResult { tweet_id: 7, action: Some(sent.0), filtered_reason: sent.1 });
        let passed = match passed { quote::PassOutcome::Dropped(r) => format!("Dropped {:?} {:?}", r.by, r.reason), p => format!("{p:?}") };
        writeln!(out, "{} | {passed} | {}", show(&merged), seen(&seen_)).unwrap();
    }
    *held = posts;
    // The answers of a batched request.
    let s = c.pick(1000);
    let n = c.pick(130);
    let ids: Vec<u64> = (0..n).map(|i| (i * i + s) % (60 + s % 50)).collect();
    let answers = client::vf_client::filter_tweets(&ids, |chunk| {
        if (chunk.iter().sum::<u64>() + s) % 3 == 0 { return Err("status".into()); }
        let mut r: Vec<_> = chunk.iter().filter(|&&id| s % 4 == 0 || (id * 7 + s) % 5 != 0).map(|&id| wire(id, s)).collect();
        if s % 3 == 0 { r.reverse(); r.push(wire(500, s)); }
        Ok(r)
    });
    for id in 0..112u64 { match answers.get(&id) { None => {} Some(Err(_)) => write!(out, "{id}:error ").unwrap(), Some(Ok(v)) => write!(out, "{id}:{} ", seen(v)).unwrap() } }
    writeln!(out, "{}", answers.len()).unwrap();
    // The policies of limited engagements.
    let (s, k) = (c.at(1000), 1 + c.at(4));
    let reasons: Vec<_> = (0..k).map(|_| LimitedEngagementReason::VARIANTS[c.at(14)]).collect();
    let mut limit = LimitedEngagement::new(reasons[0]);
    for &r in &reasons[1..] { limit.add(r); }
    let switches = FeatureSwitches(LimitedEngagementReason::VARIANTS.iter().map(|&r| {
        let i = s + r as usize;
        let mut v = Results::default();
        if i % 7 != 0 { v.arrays.insert("limited_actions_policy_limited_actions".into(), (0..i % 6).map(|j| match (i * 5 + j * 11) % 31 {
            n if n < 26 => { let name = format!("{:?}", LimitedActionType::VARIANTS[n]); let mut t = String::new();
                for (k, ch) in name.chars().enumerate() { if ch.is_uppercase() && k > 0 { t.push('_'); } t.push(ch.to_ascii_lowercase()); } Value::String(t) }
            26 => Value::Bool(true), 27 => Value::String("Reply".into()), 28 => Value::String("reply_".into()), 29 => Value::String("".into()), _ => Value::String("quote__tweet".into()) }).collect()); }
        for (key, values) in [("limited_actions_policy_copy_namespace", [None, Some("NoCopy"), Some("BlockedViewer"), Some("Other")]),
            ("limited_actions_policy_prompt_type", [None, Some("cta"), Some("basic"), None]), ("limited_actions_policy_prompt_learn_more_url", [None, Some(""), Some("u"), Some("u")])] {
            let step = key.len() % 3 + 1;
            if let Some(x) = values[(i / step) % 4] { v.strings.insert(key.into(), x.into()); }
        }
        (format!("{r:?}"), v)
    }).collect());
    let copy = limited::LimitedActionsCopy { bundle: stubs::StringCenter(s) };
    let viewer = RequestViewer::new(None, None);
    let policies = limited::LimitedActionsPolicies::resolve(&switches, &copy, &viewer, reasons.iter().copied(), &stubs::Metrics, false);
    let sent = thrift::limited_engagements(&limit, &policies);
    write!(out, "{:?} {}", sent.0, sent.2).unwrap();
    for a in sent.1.map_or(vec![], |p| p.0) {
        write!(out, " {:?}", a.limited_action_type).unwrap();
        if let Some(p) = a.prompt { write!(out, "<{}|{}|{}>", p.headline, p.subtext, match p.kind { limited::PromptKind::Basic => "basic".into(), limited::PromptKind::SeeConversation => "cta".into(), limited::PromptKind::LearnMore { url, .. } => url }).unwrap(); }
    }
    writeln!(out).unwrap();
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut lines = input.lines().map(|l| l.split(' ').map(|x| x.parse::<u64>().unwrap()).collect::<Vec<_>>());
    let ids = lines.next().unwrap();
    let mut out = String::new();
    for s in [Stake::Exists, Stake::MustHave, Stake::BestEffort, Stake::Absent(Tier::MustHave), Stake::Absent(Tier::BestEffort)] {
        for a in [Answer::Found, Answer::Partial, Answer::NotFound, Answer::Failed, Answer::Unanswered, Answer::Unclaimed] {
            write!(out, "{} ", match classify(s, a) { Effect::Unresolves(c) => format!("{c:?}"), e => format!("{e:?}") }).unwrap();
        }
    }
    writeln!(out).unwrap();
    for &l in xai_visibility_filtering_proto::LEVELS { writeln!(out, "{l:?} {:?}", SafetyLevel::parse(WireLevel::FilterTweets(l)).ok()).unwrap(); }
    for l in xai_x_thrift::safety_level::SafetyLevel::ENUM_VALUES {
        writeln!(out, "{l:?} {:?} {:?} {:?}", SafetyLevel::parse(WireLevel::EvaluateTweets(l.0)).ok(), SafetyLevel::parse(WireLevel::FilterSearch(l.0)).ok(), SafetyLevel::notification_level(l.0).ok()).unwrap(); }
    // Every region against every pair of letters.
    for region in ["AFR", "aus", "CAS", "EAS", "EUR", "NAM", "SAM", "SAS", "SEA", "WES", "US", "Kv"] {
        write!(out, "region {region}").unwrap();
        for a in b'A'..=b'Z' { for b in b'A'..=b'Z' { let code = String::from_utf8(vec![a, b | 32]).unwrap();
            if region::allows_country(&[region.to_string()], &code) { write!(out, " {code}").unwrap(); } } }
        writeln!(out).unwrap();
    }
    let (levels, kinds) = (probe::levels(), probe::kinds());
    let mut held = Vec::new();
    for line in lines { case(&line, &ids, &levels, &kinds, &mut held, &mut out); }
    print!("{out}");
}

'''

RUNNER = r'''import Visibility
open Visibility
deriving instance Inhabited for ViewerAge, ControlArm, Placement, LimitReason, LimitedActionType
instance : Inhabited Evaluation := ⟨.Failed .Tweet⟩

/-- Decodes one case, with the same choices as the Rust driver. -/
structure S where
  left : List Nat
  percent : Nat := 0
  calm : Bool := false
  ids : Array Nat
abbrev M := StateM S
def pick (n : Nat) : M Nat := modifyGet fun s => (s.left.headD 0 % n, { s with left := s.left.tail })
def flag : M Bool := do return (← pick 100) < (← get).percent
def bit (n v : Nat) : M Bool := do return (← pick n) == v
/-- True as often as other flags and in one more of `n` cases. -/
def likely (n : Nat) : M Bool := do let on ← flag; return (← bit n 0) || on
def mood : M Unit := do let k ← pick 8; modify fun s => { s with percent := let n := #[0, 0, 0, 1, 3, 8, 20, 80][k]!; if s.calm then min n 6 else n }
def COUNTRIES := #["", "us", "DE", "in", "br", "xx", "xy", "KV", "gb", "fr", "x1", "Us"]
def SOURCES := #["", "hackedmaterials", "OneOff", "stale_tweet", "limited_replies", "local_tweet", "bot_id_1", "Abuse", "copy|link", "copy|", "a|b|c", "scams", "hse2", "A"]
def TEXTS := #["", "Spam now", "PROMO time", "spam promo", "promos"]
def country : M (Option String) := do return COUNTRIES[← pick 14]?
def user : M Nat := do return 1 + (← pick 3)
def someUser : M (Option Nat) := do if ← flag then return some (← user) else return none
def likelyUser (n : Nat) : M (Option Nat) := do if ← likely n then return some (← user) else return none
def codes : M (List String) := do return #[["US"], ["de", "XX"], ["IN", "br"]].getD (← pick 6) []
def ALL_LABELS : List Label := [@LABELS@, .other 9999]
def labels : M Labels := do
  mood
  let mut m : Labels := {}
  let forced ← pick 120
  for (l, i) in ALL_LABELS.zipIdx do
    if (← flag) || i == forced || (forced ≥ 60 && l == if forced < 70 then .FOSNR_ABUSE_INSULTS else if forced < 86 then .GORE_AND_VIOLENCE_HIGH_PRECISION else if forced < 104 then .NSFW_HIGH_PRECISION else .NSFW_CARD_IMAGE) then
      let agent ← bit 2 0
      let source := SOURCES[← pick 16]?
      m := { m with types := m.types ++ [l], byAgent := if agent then m.byAgent ++ [l] else m.byAgent }
      if sourceRead.contains l then if let some s := source then m := { m with sources := m.sources ++ [(l, s)] }
  return m
where sourceRead : List Label := [.LOW_QUALITY, .MISINFO_CIVIC, .MISINFO_GENERIC, .MISINFO_MEDICAL, .MISINFO_CRISIS, .IPI_DEVELOPMENT_ONLY, .FOR_EMERGENCY_USE_ONLY]
def nodes' : M Hydrators := do
  let mut s : Hydrators := 0
  for i in [0:44] do if ← flag then s := s ||| (1#64 <<< i)
  return s
def nodeSet : M Hydrators := do mood; nodes'
def edgeSet : M Hydrators := do
  mood
  let follows ← bit 4 0
  let s ← nodes'
  return if follows then s ||| Hydrator.Follows.bit else s
def words (t : String) : List String := (String.ofList (lower t)).splitOn " "
def facts : M Facts := do
  mood
  let loggedIn := !(← bit 5 0)
  let id ← user
  let allows ← flag
  let age := #[ViewerAge.Unknown, .NotStated, .Known 17, .Known 18][← pick 4]!
  let verifiedBadge ← flag; let idvPremium ← flag; let readOnly ← flag; let accountCountry ← country
  let suspended ← flag; let deactivated ← flag; let uqf ← likely 3; let mentionFollowing ← flag; let blinkLabel ← flag
  let noEmail ← flag; let noPhone ← flag; let defaultImage ← flag; let newUsers ← flag; let notFollowedBy ← flag
  let anyone ← flag; let following ← flag; let _ ← flag
  let p : Profile := { allowsSensitiveMedia := allows, age := age, verifiedBadge := verifiedBadge, idvPremium := idvPremium, readOnly := readOnly, accountCountry := accountCountry, suspended := suspended, deactivated := deactivated, uqf := uqf, mentionFollowing := mentionFollowing, blinkLabel := blinkLabel, noEmail := noEmail, noPhone := noPhone, defaultImage := defaultImage, newUsers := newUsers, notFollowedBy := notFollowedBy, mutesFromAnyone := fun t => anyone && (words t).contains "spam", mutesExcludingFollowed := fun t => following && (words t).contains "promo" }
  let verified ← flag
  let c ← country
  let blur := #[VerifyBlurSupport.Unsupported, .IosNeedsUpdate, .AndroidNeedsUpdate, .Supported][← pick 5]?
  let on ← pick 64
  let switches := [ClientSwitch.ModernBlur, .StaleTweetLimits, .CommunityViewerRemovedLimits, .GoreBlurIgnoresSettings, .FosnrRules, .FosnrFallbackDrops].filter fun s => (on >>> s.ctorIdx) % 2 == 1
  let gambling ← bit 2 1
  let safeSearch ← bit 2 1; let hide ← bit 2 1; let byAuthor ← bit 2 1
  let mut sets : Array (Option (List String)) := #[]
  for _ in [0:4] do sets := sets.push (#[none, none, some ["US", "de"], some ["us", "usa"], some ["zz", "Fr", "br"], some []][← pick 6]!)
  let sets' := sets
  return { viewer := if loggedIn then .LoggedIn id p verified else .LoggedOut, country := requestCountry c, lists := fun l => loadCodes l sets'[l.ctorIdx]!, blur := blur, switches := switches, ruleSwitches := if gambling then .RegulatedGoodsGambling :: RuleSwitch.defaultOn else RuleSwitch.defaultOn, safeSearch := safeSearch, hideBlockedAndMuted := hide, scopedToAuthor := byAuthor }
def AUTHOR_LABELS : List AuthorLabel := [@AUTHOR_LABELS@]
def author : M Author := do
  mood
  let id ← user
  let suspended ← flag; let deactivated ← flag; let protected_ ← flag; let nsfwUser ← flag; let nsfwAdmin ← flag; let erased ← flag; let offboarded ← flag
  let forced ← pick 42
  let labels ← AUTHOR_LABELS.filterM fun l => do return (← flag) || l.ctorIdx == forced
  let defaultImage ← flag; let newAccount ← flag; let lacksEmail ← flag; let lacksPhone ← flag
  return { id := id, suspended := suspended, deactivated := deactivated, protected_ := protected_, nsfwUser := nsfwUser, nsfwAdmin := nsfwAdmin, erased := erased, offboarded := offboarded, labels := labels, defaultImage := defaultImage, newAccount := newAccount, lacksEmail := lacksEmail, lacksPhone := lacksPhone }
def takedowns : M (List TakedownReason) := do
  if !(← bit 3 0) then return []
  let mut out := []
  for _ in [0:1 + (← pick 2)] do
    let kind ← pick 7
    let cc := COUNTRIES[← pick 12]!
    out := out ++ [match kind with | 0 => .LegalRequest cc | 1 => .UnspecifiedReason cc | 2 => .Dmca | 3 => .BystanderReport cc | 4 => .HatefulImagery | 5 => .SensitiveImagery | _ => .Unknown]
  return out
def ARMS : Array ControlArm := #[@ARMS@, .otherArm]
def post : M Post := do
  mood
  let ids := (← get).ids
  let id := ids[← pick ids.size]!
  let source ← someUser
  let text := TEXTS[← pick 5]!
  let media ← likely 2; let dmcaMedia ← flag; let geoAllow ← codes; let geoDeny ← codes
  let takedowns ← takedowns
  let nsfwUser ← likely 4; let nsfwAdmin ← likely 4; let nullcast ← flag
  let community ← likelyUser 6; let trustedFriends ← someUser
  let latestEdit := #[none, none, some id, some (id + 1), some 3][← pick 5]!
  let exclusiveAuthor ← someUser; let article ← someUser; let narrowcast ← someUser
  let labels' ← labels
  let control ← if ← bit 3 0 then do
      let arm := ARMS[← pick ARMS.size]!
      let rootAuthor ← user
      let invited := if ← bit 3 0 then [2, 3] else []
      let allowedCodes := #[["US"], ["EUR", "in"], ["cas", "Fr"], []][← pick 4]!
      let viewerCountry ← country
      pure (some { arm := arm, rootAuthor := rootAuthor, invited := invited, allowedCodes := allowedCodes, viewerCountry := viewerCountry })
    else pure none
  let communityHidden ← flag; let communityAuthorRemoved ← likely 8
  let viewerIsModerator := #[none, some true, some false][← pick 3]!
  let viewerRemoved ← flag
  let lifecycle := #[none, some ArticleLifecycle.Published, some .SoftDeleted, some .Draft][← pick 4]!
  let articleMedia ← flag
  let reactedLabels ← labels
  let reactedAuthorProtected ← flag; let rootBlocksViewer ← flag
  return { id := id, source := source, labels := labels', control := control, communityHidden := communityHidden, communityAuthorRemoved := communityAuthorRemoved, viewerIsModerator := viewerIsModerator, viewerRemoved := viewerRemoved, lifecycle := lifecycle, articleMedia := articleMedia, reactedLabels := reactedLabels, reactedAuthorProtected := reactedAuthorProtected, rootBlocksViewer := rootBlocksViewer, tweet := { text := text, media := media, dmcaMedia := dmcaMedia, geoAllow := geoAllow, geoDeny := geoDeny, takedowns := takedowns, nsfwUser := nsfwUser, nsfwAdmin := nsfwAdmin, nullcast := nullcast, community := community, trustedFriends := trustedFriends, latestEdit := latestEdit, exclusiveAuthor := exclusiveAuthor, article := article, narrowcast := narrowcast } }

/-- The last component of a constructor's name. -/
def nm {α} [Repr α] (x : α) : String := ((toString (repr x)).splitOn ".").getLast!
def verdict : Verdict → String
  | .Withheld ⟨.drop r, i⟩ => s!"drop {nm r} {nm i}" | .Withheld ⟨.tombstone r, i⟩ => s!"tombstone {nm r} {nm i}"
  | .Fosnr k ⟨n, i⟩ => s!"{nm k} {nm n.policy} {n.level} {n.proactive} {n.appealSubmitted} {nm i}"
  | .Shown l m e => "shown" ++
      (match l with | none => "" | some ⟨.PublicInterest r x, i⟩ => s!" public {nm r} {(x.map nm).getD "-"} {nm i}" | some ⟨.Emergency c u, i⟩ => s!" emergency <{c}> <{u.getD "-"}> {nm i}") ++
      (match m with | none => "" | some ⟨.blur r a, i⟩ => s!" blur {nm r} {a} {nm i}" | some ⟨.legacyNsfw, i⟩ => s!" legacy {nm i}") ++
      (match e with | none => "" | some ⟨x, i⟩ => s!" limit {"+".intercalate (x.reasons.map nm)} {nm i}")
def show_ : Evaluation → String
  | .Complete v d => s!"complete {verdict v} {d.toNat}" | .Partial v d => s!"partial {verdict v} {d.toNat}"
  | .NotFound l => s!"notfound {nm l}" | .Deleted d => s!"deleted {nm d}" | .Failed l => s!"failed {nm l}"
def other (k : Nat) (e : Evaluation) : Evaluation :=
  match k with | 0 => .NotFound .Tweet | 1 => .Deleted .Deleted | 2 => .Deleted .BounceDeleted | 3 => .Failed .Author | _ => e
def reason : FilteredReason → String | .SafetyResult .. => "SafetyResult" | r => nm r
def seenAs (v : Visibility) : String := s!"{nm v.action} {(v.reason.map reason).getD "-"}"
def wire (id s : Nat) : Wire where
  id := id
  action := #[none, some none, some (some .NotEvaluated), some (some .Allow), some (some .Drop), some (some .Interstitial), some (some .Downrank), some (some .Tombstone), some (some .Avoid)][(id + s) % 9]!
  reason := #[none, some none, some (some .ContainNsfwMedia), some (some (.SafetyResult none .Drop)), some (some .ViewerBlocksAuthor)][(id * 3 + s) % 5]!

/-- `filterTweets` is this fold. The runner stores the answers after each chunk, because a function
would be evaluated again for each lookup, and an error after each ID. IDs here are below 112, or 500. -/
example (send : List Nat → Option (List Wire)) (ids : List Nat) : filterTweets send ids =
    (chunks batchSize ids).foldl (fun (m : Answers) c => m.absorb c (send c)) fun _ => none := rfl
example (m : Answers) (c : List Nat) : m.absorb c none = c.foldl (fun (m : Answers) i => m.absorb [i] none) m := rfl
abbrev Table := Array (Option (Option Visibility))
def Table.read (t : Table) (i : Nat) : Option (Option Visibility) := t[if i == 500 then 112 else i]?.join
def Table.of (m : Answers) : Table := (Array.range 113).map fun i => m (if i == 112 then 500 else i)
def Table.absorb (t : Table) (c : List Nat) : Option (List Wire) → Table
  | some r => .of (Answers.absorb t.read c (some r))
  | none => c.foldl (fun t i => .of (Answers.absorb t.read [i] none)) t

def LEVELS : List SafetyLevel := [@LEVELS@]
def LIMITS : Array LimitReason := #[@LIMITS@]
def KINDS : List PostRules := [NOTIFICATIONS_WRITER_V2_MENTION, NOTIFICATIONS_WRITER_V2_REPLY, NOTIFICATIONS_WRITER_V2_MEDIA_TAGGED, NOTIFICATIONS_WRITER_V2_QUOTE, NOTIFICATIONS_WRITER_V2_RETWEET_SOURCE]
/-- The unpublished string bundle: the same stand-in as the Rust driver. -/
def bundle (s : Nat) (key : String) : Option String := if (key.length + s) % 4 != 0 then some key else none
def policySwitch (s : Nat) (r : LimitReason) : SwitchMatch String :=
  let i := s + r.ctorIdx
  let value (key : String) (xs : Array (Option String)) := xs[(i / (key.length % 3 + 1)) % 4]!
  let copy := promptCopy (value "limited_actions_policy_copy_namespace" #[none, some "NoCopy", some "BlockedViewer", some "Other"])
    (value "limited_actions_policy_prompt_type" #[none, some "cta", some "basic", none])
    (value "limited_actions_policy_prompt_learn_more_url" #[none, some "", some "u", some "u"])
  { names := if i % 7 == 0 then [] else (List.range (i % 6)).map fun j => match (i * 5 + j * 11) % 31 with
      | 26 => none | 27 => some "Reply" | 28 => some "reply_" | 29 => some "" | 30 => some "quote__tweet"
      | n => some (snake (LimitedActionType.named[n]!).1)
    prompt := fun t => do
      let (space, kind) ← copy
      let action := nm t
      let headline ← bundle s s!"{space}_{action}_Headline"
      let sub ← bundle s (if space == "BlockedViewer" then s!"{space}_GenericSubtext" else s!"{space}_{action}_Subtext")
      return match kind with | .Basic => s!"{headline}|{sub}|basic" | .SeeConversation => s!"{headline}|{sub}|cta" | .LearnMore u => s!"{headline}|{sub} \{learnmore}|{u}" }

def truths (l : SafetyLevel) (c : Ctx) : String :=
  let ts := (l.rules.user ++ l.rules.post).map (·.truth c)
  let text := ts.map fun | .yes => 'T' | .no => '.' | .unknown d _ => if d then 'U' else 'u'
  let sum := (ts.foldl (init := (1, 0)) fun (i, s) t => match t with
    | .unknown _ f => (i + 1, (s + i * (f.toNat % 1000003)) % 1000003) | _ => (i + 1, s)).2
  s!"rules {nm l} {String.ofList text} {sum}"

def run (held : List Evaluation) : M (List Evaluation × List String) := do
  let calm ← bit 2 0
  modify fun s => { s with calm }
  let f ← facts
  let a ← author; let edges ← edgeSet; let p ← post
  let failed ← if ← bit 2 0 then pure 0 else do
    modify fun s => { s with calm := false }
    let s ← nodeSet
    modify fun s => { s with calm }
    pure s
  let placement := #[Placement.Standalone, .InnerQuoted 9, .RetweetSource][← pick 3]!
  let quote ← if ← bit 2 0 then do let u ← user; let e ← edgeSet; pure (some (u, e)) else pure none
  let c : Ctx := { facts := f, author := a, edges := edges, post := some p, failed := failed, placement := placement }
  let posts := LEVELS.map (·.rules.evaluate c)
  let users := LEVELS.map (·.rules.evaluateUser { c with quote })
  let mut out := (posts ++ users ++ KINDS.map (·.evaluate c)).map show_ ++ LEVELS.map (truths · c)
  for (l, own, author, i) in LEVELS.zip (posts.zip (users.zip (List.range 14))) do
    let own := other (← pick 12) own
    let theirs := other (← pick 12) (held[i]?.getD (.Failed .Tweet))
    let merged := (mergeAll [(#[none, some 7, some 7, some 8][← pick 4]!, own)] [(7, theirs)]).head!
    let outer := #[none, some (outerShown theirs), some true][← pick 3]!
    let unquoted ← bit 4 0
    let changed := other (← pick 12) author
    let judged := #[none, some changed, some author][← pick 3]!
    let passed := match quotePass l outer unquoted own judged with | .Dropped i r => s!"Dropped {nm i} {nm r}" | p => nm p
    let sent := protoAction merged.verdict
    out := out ++ [s!"{show_ merged} | {passed} | {seenAs (Wire.visibility ⟨7, some (some sent.1), sent.2.map some⟩)}"]
  let s ← pick 1000
  let n ← pick 130
  let ids := (List.range n).map fun i => (i * i + s) % (60 + s % 50)
  let send : List Nat → Option (List Wire) := fun chunk =>
    if (chunk.sum + s) % 3 == 0 then none else
    let r := (chunk.filter fun id => s % 4 == 0 || (id * 7 + s) % 5 != 0).map (wire · s)
    some (if s % 3 == 0 then r.reverse ++ [wire 500 s] else r)
  let table := (chunks batchSize ids).foldl (fun (t : Table) c => t.absorb c (send c)) (#[] : Table)
  let row := (List.range 112).filterMap fun id => (Table.read table id).map fun v => s!"{id}:{(v.map seenAs).getD "error"} "
  out := out ++ [String.join row ++ toString row.length]
  let s ← pick 1000
  let k := 1 + (← pick 4)
  let mut reasons := []
  for _ in [0:k] do reasons := reasons ++ [LIMITS[← pick 14]!]
  let limit := reasons.tail.foldl Limits.add ⟨reasons.head!, []⟩
  let sent := limited (resolvePolicies (policySwitch s) reasons) limit
  let acts := (sent.policy.getD []).map fun (t, p) => s!" {(snake (nm t)).toUpper}" ++ (p.map (s!"<{·}>")).getD ""
  out := out ++ [s!"{nm sent.reason} {sent.reason.name}{String.join acts}"]
  return (posts, out)

def some_ (x : Option SafetyLevel) : String := (x.map fun l => s!"Some({nm l})").getD "None"
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let lines := (input.splitOn "\n").filter (· != "") |>.map fun l => (l.splitOn " ").map String.toNat!
  let out ← IO.getStdout
  let effects := [Stake.Exists, .MustHave, .BestEffort, .Absent .MustHave, .Absent .BestEffort].flatMap fun s => Answer.all.map (classify s)
  out.putStrLn (String.join (effects.map fun e => (match e with | .Unresolves c => nm c | e => nm e) ++ " "))
  for l in [@PROTO@] do out.putStrLn s!"{l} {some_ (LEVELS.find? (·.proto == some l))}"
  for l in [@THRIFT@] do
    out.putStrLn s!"{l} {some_ (LEVELS.find? (·.evaluateTweets == some l))} {some_ (LEVELS.find? (·.filterSearch == some l))} {some_ (LEVELS.find? (·.notifications == some l))}"
  for region in ["AFR", "aus", "CAS", "EAS", "EUR", "NAM", "SAM", "SAS", "SEA", "WES", "US", "Kv"] do
    let letters := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList
    let codes := letters.flatMap fun a => letters.map fun b => String.ofList [a, b.toLower]
    out.putStrLn (s!"region {region}" ++ String.join ((codes.filter (allowsCountry [region])).map (" " ++ ·)))
  let mut held := []
  for line in lines.tail do
    let ((h, rows), _) := (run held).run { left := line, ids := lines.head!.toArray }
    held := h
    for r in rows do out.putStrLn r
'''

# Every constant of the module is audited, not only the theorems.
AUDIT = """import Lean
import Visibility
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some module := env.getModuleIdx? `Visibility | throwError "module not found"
  let mut used : NameSet := {}
  for info in env.header.moduleData[module.toNat]!.constants do
    if let .axiomInfo _ := info then throwError "axiom {info.name}"
    for a in ← liftCoreM (collectAxioms info.name) do used := used.insert a
  logInfo m!"AXIOMS {used.toList}"
"""


def runner(names, generated):
    """The Lean program, with its lists of names filled in from both sides."""
    def constructors(kind):
        body = re.search(r"inductive " + kind + r" (.*?)\n  deriving", names, re.S)[1]
        return [x.strip() for x in body.split("|") if x.strip() and "(" not in x]
    def opened(kind):
        return re.findall(r"(\w+) = \d+", re.search(r"open! \{ " + kind + r" \{(.*?)\}", generated)[1])
    dotted = lambda xs: ", ".join("." + x for x in xs)
    quoted = lambda xs: ", ".join(f'"{x}"' for x in xs)
    protos = re.search(r"pub enum SafetyLevel \{(.*?)\}", generated)[1].replace(" ", "").split(",")
    text = RUNNER
    for mark, value in {
        "LABELS": dotted(opened("SafetyLabelType")),
        "AUTHOR_LABELS": dotted(constructors("AuthorLabel")),
        "ARMS": dotted(x for x in constructors("ControlArm") if x != "otherArm"),
        "LEVELS": dotted(constructors("SafetyLevel")),
        "LIMITS": dotted(constructors("LimitReason")),
        "PROTO": quoted(protos),
        "THRIFT": quoted(opened("SafetyLevel")),
    }.items():
        text = text.replace(f"@{mark}@", value)
    return text


def cases(count, seed):
    """Post IDs around the two dates, then lines of numbers that both programs decode alike."""
    r = random.Random(seed)
    ids = [5, 0] + [((ms - 1288834974657) << 22) + d for ms in CUTOFFS for d in (0, (1 << 22) - 1, 1 << 22)]
    ids += [(ms - 1288834974657) << 22 for ms in (1710000000000, 1740000000000, 1770000000000)]
    lines = [ids] + [[r.randrange(1 << 20) for _ in range(900)] for _ in range(count)]
    return "\n".join(" ".join(map(str, line)) for line in lines) + "\n"


def run(args, cwd, text=None):
    done = subprocess.run([str(a) for a in args], cwd=cwd, input=text, text=True, timeout=540,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(done.returncode == 0, f"{' '.join(map(str, args[:3]))}\n{done.stdout[-4000:]}")
    return done.stdout


def coverage(outputs):
    """Truth values seen for each listed rule, and how often each kind of row came up."""
    seen, rows = defaultdict(set), Counter()
    for line in outputs:
        head, _, rest = line.partition(" ")
        if head == "rules":
            level, _, letters = rest.partition(" ")
            for i, letter in enumerate(letters.rpartition(" ")[0]):
                seen[level, i].add(letter)
        else:
            rows[head] += 1
            if head == "partial" and rest.startswith("soft") and not rest.split(" | ")[0].endswith(" 0"):
                rows["soft intervention with defaults"] += 1
    for rule, letters in sorted(seen.items()):
        want = {ONE_SIDED[rule]} if rule in ONE_SIDED else {"T", "."}
        require(want <= letters, f"rule {rule} only gave {sorted(letters)}")
        require(rule not in ONE_SIDED or not {"T", "."} - want & letters, f"rule {rule} is no longer one-sided")
    for row in ("complete", "partial", "notfound", "deleted", "failed", "soft intervention with defaults"):
        require(rows[row], f"no {row} row")
    return len(seen)


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    root = Path(sys.argv[1]).resolve()
    texts = {}
    for path, digest in DIGESTS.items():
        data = (root / path).read_bytes()
        require(sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        texts[path] = data.decode()
    print(f"{len(texts)} upstream files match their pinned digests")

    model = MODEL.read_text()
    tables = render(texts)
    for name, text in tables.items():
        block = re.search(rf"^-- BEGIN GENERATED {name}\n(.*?)\n-- END GENERATED {name}$", model, re.S | re.M)
        require(block and block[1] == text.strip("\n"), f"the {name} tables differ from the source")
    print(f"{sum(t.count(chr(10)) + 1 for t in tables.values()):,} lines of rule tables match the source")
    bare = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    for word in ("sorry", "axiom", "native_decide", "bv_decide", "unsafe", "partial def", "implemented_by", "extern", "skipKernelTC"):
        require(not re.search(rf"\b{word}\b", bare), f"Visibility.lean uses {word}")

    with TemporaryDirectory(prefix="visibility-") as temp, ThreadPoolExecutor(2 * SLICES) as pool:
        work = Path(temp)
        rust = crate(texts)
        for name, text in rust.items():
            (work / "rust" / name).parent.mkdir(parents=True, exist_ok=True)
            (work / "rust" / name).write_text(text)
        (work / "Visibility.lean").write_text(model)
        (work / "Runner.lean").write_text(runner(tables["names"], rust["generated.rs"]))
        (work / "Audit.lean").write_text(AUDIT)
        path = ["env", f"LEAN_PATH={work}"]

        def lean_side():
            run(["lean", "-DwarningAsError=true", "-o", "Visibility.olean", "-c", "Visibility.c", "Visibility.lean"], work)
            audit = pool.submit(run, path + ["lean", "Audit.lean"], work)
            native = pool.submit(run, ["leanc", "-c", "-O0", "-o", "Visibility.o", "Visibility.c"], work)
            run(path + ["lean", "-c", "Runner.c", "Runner.lean"], work)
            run(["leanc", "-c", "-O1", "-o", "Runner.o", "Runner.c"], work)
            native.result()
            run(["leanc", "-o", "runner", "Visibility.o", "Runner.o"], work)
            return audit.result()

        lean = pool.submit(lean_side)
        run(["rustc", "--edition", "2024", "-C", "debug-assertions=on", "-o", "original", "rust/main.rs"], work)
        audit = lean.result()
        axioms = re.search(r"AXIOMS \[(.*?)\]", audit, re.S)
        require(axioms, audit)
        extra = set(re.findall(r"[\w.]+", axioms[1])) - {"propext", "Classical.choice", "Quot.sound"}
        require(not extra, f"extra axioms {sorted(extra)}")
        theorems = len(re.findall(r"^(?:@\[[^\]]*\] )?theorem ", bare, re.M))
        print(f"Visibility.lean compiles without warnings; {theorems} theorems; axioms {axioms[1]}")

        inputs = [cases(CASES, SEED + i) for i in range(SLICES)]
        ours = [pool.submit(run, [work / "runner"], work, text) for text in inputs]
        theirs = [pool.submit(run, [work / "original"], work, text) for text in inputs]
        lines = []
        for i in range(SLICES):
            a, b = theirs[i].result().split("\n"), ours[i].result().split("\n")
            for n, (x, y) in enumerate(zip(a, b)):
                require(x == y, f"slice {i}, line {n + 1}\n  Rust {x[:600]}\n  Lean {y[:600]}")
            require(len(a) == len(b), f"slice {i}: {len(a)} lines from Rust, {len(b)} from Lean")
            lines += a
        print(f"{SLICES * CASES:,} random cases, {len(lines) - SLICES:,} output lines: Rust and Lean agree")
        print(f"{coverage(lines)} listed rules were compared, each true and false except {len(ONE_SIDED)}")
    print("PASS")


if __name__ == "__main__":
    main()
