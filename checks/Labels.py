#!/usr/bin/env python3
"""Check Labels.lean and compare parts of it with the pinned upstream code.

    python3 -B checks/Labels.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every cited upstream file has the pinned digest, and the cited lines hold
   the code that the model transcribes.
2. The published constants in the theorems match the source.
3. Labels.lean compiles without warnings and uses only the standard axioms.
4. The Lean definitions and the original Python and Rust functions agree on
   the same random inputs. Functions are cut out of the source unmodified.
   Stores, clocks, metrics and logging are stand-ins.

Scala, Strato, Java and BotMaker rules are compared by reading only.
Everything is built in a private temporary directory.
"""
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from tempfile import TemporaryDirectory
from types import ModuleType, SimpleNamespace
import ast
import asyncio
import hashlib
import importlib.util
import json
import logging
import os
import random
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
MODEL = ROOT / "Labels.lean"
SEED = 20261218
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENFORCE = "abuse-enforcement-service/service-lib/src/"
SCARECROW = "botmaker-rules/scarecrow/"
JAVA = "botmaker/src/java/com/twitter/botmaker/function/"
SIM = "simclusters/simclusters_v2/"

DIGESTS = {
    "abuse-enforcement-service/service-lib/src/action_control/levels.rs":
        "61e7fbedd99f5d2bb78ec3e9e89f0a3a42f1ab1bf8bf9aa4ec5802ace5e6a0ac",
    "abuse-enforcement-service/service-lib/src/decision.rs":
        "39bae36b35e25c8423900056952fc5bda34a99301d2b30f7f82de1b07f68f365",
    "abuse-enforcement-service/service-lib/src/dedup_cache.rs":
        "20d4bc8576c0a6f02a4fa86245b54eeb618785deb8b442122ff5238d7e2b270f",
    "abuse-enforcement-service/service-lib/src/overturn_hold.rs":
        "5be2a1859b48bd0dd3d30a9171bc7d1c412833a8a42b51adf6dc7ecf5e93a9ae",
    "abuse-enforcement-service/service-lib/src/post_labels.rs":
        "63f90d309ff66a8a084fa09d0da22c6002d22a6b5e0242c323ade10d5646afb2",
    "abuse-enforcement-service/service-lib/src/rules.rs":
        "24491e725b10c1ffe6dc639def194a3646bf4ccdc43cdc41dfcbab3e9142fee8",
    "abuse-enforcement-service/service-lib/src/sliding_window.rs":
        "61dfc72858b43165d9b42c7b07720b1350b924ac68d9a2e880514f738bbeb8d5",
    "abuse-ledger-service/src/api.rs":
        "b2b8a87f77cf8cd1e78bfd50a95ffbb64a4e6b80f504edef32aed71bdbc7a2db",
    "abuse-ledger-service/src/codes.rs":
        "e21d7d965adf662797b92df9f7b0c7a64b3e1bbcff19cef3cc9cf2e82f1a35ec",
    "abuse-ledger-service/src/pg.rs":
        "f3d41504e6dba1fad9541bb1548948d18a72608ca8cc4121a6e9ff1713c0e556",
    "abuse-ledger-service/src/sql.rs":
        "8574587b0ce98878dd3fb130f3b54294d0abc4b9d351924b0877bc8d5b87076c",
    "adult-content/calibration.py":
        "cf89f8a1cec0a023bfd90c99df43051fa6aea826841a012938044484f2d22752",
    "agatha/hub/pmi/math/Math.scala":
        "25fa1115d67eb4378119804eafc1b58af0aa01d4475effcbfb36a4557b0b9500",
    "agatha/scalding/labels/LabelUtil.scala":
        "ec72fff85b49850106c631f2b923ef0b382b75f7c935c97134b630347c4a6cc3",
    "agatha/scalding/labels/rate_based_labels/RateBasedLabels.scala":
        "08908332faaa9deeb2e40045afe7d0aee5d4a0e9cc3a0f13d8a15eb91bf93995",
    "agatha/scalding/quantile/QuantileFeatureExport.scala":
        "d81a243bc867ec022eaa985555109fca955151e7c29a4f64eaa1117aaa6c789d",
    "agatha/scalding/util/FeaturesToLabels.scala":
        "031cc8439ad25004738c2fe9c184e386f24fe4dca5cbcc148e3ef6716355cae0",
    "bdsm/runtime/heads.py":
        "43f589eed5e02618a8dfe338ae4a102674d2cb02e6ef19aa3f57a4559b521b64",
    "bdsm/runtime/labels.py":
        "7dcf1467c53d270706f434582479dab5e22f8f965733368c48be116d26fa044c",
    "bdsm/runtime/score_results_sink_focal.py":
        "12f76d5603a951b90bff9996872c6869f507b23958e329ee004aadf362a21a93",
    "bdsm/runtime/sink_policy.yaml":
        "87abb0ca1d2ca24af313f88eecec43e00ab54e4547268750668cc42e944af018",
    "botmaker-rules/scarecrow/bot/NSFW_Card_Image_URL_to_Tweet_Verdict.bot":
        "50cecaa2b2370beeceb662eccf07b7074868b338f7767e9ff37709724373da0e",
    "botmaker-rules/scarecrow/bot/ProductionAgatha__FilterOutOrganicNotifications.bot":
        "f0948d3bd4cf7a165a71e19231cd39244cdd53f309e5a3ce51956a1b08392e3f",
    "botmaker-rules/scarecrow/bot/tweet_rtf_or_unrtf_on_bad_verdict.bot":
        "244bd27af734f9ebf0265904b929e8e2f243c25bf027f46096432e677eb2f538",
    "botmaker-rules/scarecrow/derived-feature/ApplyNsfwUserLabelOrCreateReport.df":
        "a95699514ba4eabb01aa2c853660af7d92daf3e7e05015f56b7ffca207d80ca0",
    "botmaker-rules/scarecrow/derived-feature/HighPageRankThreshold.df":
        "3c0fa484d36b51f7a9cb0d322174b7f396294332010b0c6ebb0b75b9d46d8431",
    "botmaker-rules/scarecrow/derived-feature/IsHighPageRankUser.df":
        "4b788f8e3d87c03b8f28b9f79896053578dcbceb64adae442cedea8d5387c933",
    "botmaker-rules/scarecrow/derived-feature/SubLongList.df":
        "bd19f9ecd82d97b8d6f16ff1ee5fa456ebce3c64444d1815afd2388f6e255ea5",
    "botmaker/src/java/com/twitter/botmaker/function/collection/Range.java":
        "13b5da0c75f4adba35b81dfab92ef7f3e0bcc6ffcdda93549643865ef7a338c7",
    "botmaker/src/java/com/twitter/botmaker/function/logic/BatchedOr.java":
        "fe626ce4d85a3c850400a77dc4027394338156a4be2d0d8337e70728a67fcc25",
    "botmaker/src/java/com/twitter/botmaker/function/logic/Disjunction.java":
        "45d6a01bf25027a5637072f8a0f31f760ab4a6e7c60b4d0c5b1aae61efe73348",
    "botmaker/src/scala/com/twitter/botmaker/rule/RuleEvaluator.scala":
        "2064d0f9908b8cc43b6f8e7789e68356450b31b5ddfae9358583d7b5dc1dde68",
    "grox/core/plans/plan.py":
        "4b4d716ac52ff786e1b69c20a50ee94342ccfe45caffd37dcb903f96726f2a35",
    "grox/flows/mm_emb/adaptive_min_fav.py":
        "c1c85f5a419a9c10036964ee3be508833b889f6943219537e32e7cbe3384721b",
    "grox/flows/ptos/task_safety_ptos_adult_content_cross_validation.py":
        "64cee499822e6812f2ba9584bdbcf095e1c0b12a4baeca8aaa5d8a34d9e787f6",
    "grox/flows/reply_spam/classifier_coordinated_spam.py":
        "e8968b64c1ccdd385915990c085abb1612c68b3a6e1dedd9c2a4941cb1bede74",
    "grox/flows/reply_spam/task_filter.py":
        "488b960a4d365c3bf55070930fffb2bae3a7c3b4bcc8a40fb69d6e2a14a8dfd2",
    "grox/flows/reply_spam/task_write.py":
        "4d551a44db6e6e6fecf5ce31912f02af6a248d3690e9a8758842ee9b1be02471",
    "grox/libs/circuit_breaker/circuit_breaker.py":
        "8b78b2dbbd979518a4e6226aa2c824d02130d1bf3b1d0979e810cc9e092b4eb9",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ModelDescriptor.scala":
        "d3fa61bb2131562ac50743b97c36cb5eaf24127ac805c8fc47b890bd461769b3",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ViolenceAndGoreModelDescriptor.scala":
        "34ed0d834e2f32568e7af2f3713d000a868e64eb9ad8bfab276f6c8e68ac19f8",
    "media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/XXNsfwModelDescriptor.scala":
        "40ce64f231b162d67163bb3ea4ebbfb259c518f63e4032775d198461c627042b",
    "safety-label-user-agg/postToUserLabelRules.strato":
        "95c48b943620984a28fe49c54bb68aef341d6f11f9451e9fbc78872a0e355489",
    "simclusters/simclusters_v2/common/CosineSimilarityUtil.scala":
        "37fa2f217a5726f9653c054fb7224e38fb00e8a22a526494fcb61b20781ffe6f",
    "simclusters/simclusters_v2/common/SimClustersEmbedding.scala":
        "d0e5a78e86ac4905805ed9f7a8a76e32261f151888306f3d1a6a3b481a7724ff",
    "simclusters/simclusters_v2/summingbird/common/Monoids.scala":
        "fe6cf9fd01224db44fc341134f114f9f238f6c5967de76583d44585d530dd3bf",
    "takedowns/gizmoduck/RedactUnenforcedTakedownsFilter.scala":
        "b6e657c35a276c70b7cff8d39a23c9b117311c7e0cbf8c0656efa1834b5ef3e3",
    "under-the-hood/scalding/TakedownReplay.scala":
        "ac1bcd1334fa2d795552e3918077e82af6b0943bd663e55c39db6d8aa3dc6119",
    "under-the-hood/scalding/UnderTheHoodCommon.scala":
        "8c4fbcf851da258ae8ef9f3729eca754a15f4b6572fe55191a8386ad5fdd3c7a",
    "under-the-hood/strato/columns/underTheHoodReport.User.strato":
        "648162f94477eaa517b18ef53281c458dbcf7a32a0513f5487584bbcd675119b",
    "user-cred-v2/SnapshotSafeguard.scala":
        "733671884f25c4539302d759ed5a8575935dfb8f9daead1772ad3599a34df308",
    "user-cred-v2/UserCredV2.scala":
        "fd551e08885583eb0463671dc061b41c1068a31cf37d2a5c0af7b1fb8f8c6d6b",
    "user-cred-v2/UserCredV2App.scala":
        "c00134dd9475314af4154a229afa243801df895c49fb22f19a3497ead2b7147d",
    "user-cred-v2/UserCredV2Config.scala":
        "61f07fefcf15070aafc02477c0838c11528d4d0faf1900bfa922ea4a9bb8fcfd",
}

# path, first line, last line, text that must appear inside that range
ANCHORS = [
    ("user-cred-v2/UserCredV2App.scala", 141, 193, "(1.0 - beta) * uniform + beta * engagement"),
    ("user-cred-v2/UserCredV2App.scala", 246, 270, "config.curIteration + 1 < config.maxIterations"),
    ("user-cred-v2/UserCredV2App.scala", 272, 285, "UserMass(id, mass / totalMass)"),
    ("user-cred-v2/UserCredV2App.scala", 287, 318, "validUserInfoPipe.filter(!_.isNearZero)"),
    ("user-cred-v2/UserCredV2App.scala", 353, 363, "p * alpha + p * missingMass * (1.0 - alpha)"),
    ("user-cred-v2/UserCredV2App.scala", 365, 374, "normalMass.mass * (1 - alpha) + jumpMass.mass"),
    ("user-cred-v2/UserCredV2App.scala", 392, 430, "else if (config.skipGate)"),
    ("user-cred-v2/UserCredV2.scala", 9, 20, "(rawScore max 0.0) min 100.0"),
    ("user-cred-v2/SnapshotSafeguard.scala", 44, 89, "math.abs(current.toDouble / previous.toDouble - 1.0)"),
    ("safety-label-user-agg/postToUserLabelRules.strato", 131, 138, "rule.exclusions.nsfwAdmin && user.nsfwAdmin"),
    ("safety-label-user-agg/postToUserLabelRules.strato", 161, 174, "condition.windowSize * mediaOnlyScanMultiplier"),
    ("safety-label-user-agg/postToUserLabelRules.strato", 237, 249, "valid.size == rules.size"),
    ("safety-label-user-agg/postToUserLabelRules.strato", 266, 284, ".size >= condition.minimumMatchingPosts"),
    ("safety-label-user-agg/postToUserLabelRules.strato", 294, 319, ".sortBy { days => -days }"),
    ("abuse-ledger-service/src/sql.rs", 3, 7, "cleared_at IS NULL AND expires_at > now()"),
    ("abuse-ledger-service/src/codes.rs", 37, 61, "ErrorCode::StatementTimeout | ErrorCode::Timeout => StatusCode::GATEWAY_TIMEOUT"),
    (ENFORCE + "decision.rs", 31, 47, "crate::dedup_cache::CLASS_SUSPEND_PERMANENT"),
    (ENFORCE + "dedup_cache.rs", 76, 109, "fn fences_write("),
    (ENFORCE + "sliding_window.rs", 186, 190, "fn rolling("),
    (ENFORCE + "post_labels.rs", 106, 140, "pub fn drop_carried("),
    (ENFORCE + "rules.rs", 308, 338, "PRE_CEILING.contains(&id.as_str())"),
    (ENFORCE + "rules.rs", 340, 361, "Err(EvalError::NoMatch)"),
    (ENFORCE + "rules.rs", 363, 390, "reachable.push(outcome_to_decision(&rule.outcome))"),
    (ENFORCE + "overturn_hold.rs", 408, 415, "self.perm_suspend_case_groups.is_empty()"),
    (ENFORCE + "overturn_hold.rs", 929, 946, "max_by_key(|h| h.expires_at)"),
    (ENFORCE + "overturn_hold.rs", 1316, 1430, "was_open || b.consecutive_failures >= self.breaker_failures"),
    (ENFORCE + "overturn_hold.rs", 1595, 1840, "cfg.mode == GateMode::Enforce && cfg.on_probe_error == OnProbeError::Skip"),
    (ENFORCE + "action_control/levels.rs", 202, 320, 'Some("safety_checks_changed")'),
    ("agatha/scalding/labels/LabelUtil.scala", 25, 39, "positiveClass * maxFeatureSum / total"),
    ("agatha/scalding/labels/LabelUtil.scala", 46, 61, "if opt.isEmpty => (userId, 0)"),
    ("agatha/scalding/labels/rate_based_labels/RateBasedLabels.scala", 44, 56, "interaction + favs + (smoothingParam / prior)"),
    ("agatha/hub/pmi/math/Math.scala", 37, 48, "math.max(lower, expectation)"),
    ("agatha/scalding/quantile/QuantileFeatureExport.scala", 53, 115, "BigDecimal.RoundingMode.HALF_UP"),
    ("agatha/scalding/quantile/QuantileFeatureExport.scala", 148, 157, "if (score >= minScore)"),
    ("agatha/scalding/util/FeaturesToLabels.scala", 32, 41, "list.scanLeft((0, 0))"),
    ("agatha/scalding/util/FeaturesToLabels.scala", 109, 114, "rank > start && rank <= end"),
    ("bdsm/runtime/score_results_sink_focal.py", 821, 978, "dec.enforcement_met = True"),
    ("bdsm/runtime/score_results_sink_focal.py", 981, 995, "pol.cusp_delta"),
    ("bdsm/runtime/score_results_sink_focal.py", 1051, 1066, "and not dec.cusp_met"),
    ("bdsm/runtime/score_results_sink_focal.py", 1113, 1127, "and not dec.lv_head_emitted"),
    ("adult-content/calibration.py", 29, 31, "recall = 1 if (tp + fn == 0)"),
    ("takedowns/gizmoduck/RedactUnenforcedTakedownsFilter.scala", 26, 81, "case TakedownReason.Dmca(_) => true"),
    ("under-the-hood/scalding/TakedownReplay.scala", 26, 36, "sortBy(_.withheld)"),
    ("under-the-hood/scalding/UnderTheHoodCommon.scala", 14, 16, "(id >> 22) + TwitterEpochMs"),
    ("under-the-hood/strato/columns/underTheHoodReport.User.strato", 147, 155, "(year - 1) * 100 + 12"),
    ("under-the-hood/strato/columns/underTheHoodReport.User.strato", 252, 264, "numerator.toDouble * 10000.0"),
    ("under-the-hood/strato/columns/underTheHoodReport.User.strato", 340, 367, "carried * 100L > postIdPolicy.listNoneWhenSharePctAbove"),
    ("botmaker/src/scala/com/twitter/botmaker/rule/RuleEvaluator.scala", 94, 214, "context.result = RuleResult.VIOLATED"),
    (JAVA + "logic/BatchedOr.java", 1, 149, "MICRO_BATCH_SIZE = 20"),
    (JAVA + "logic/Disjunction.java", 1, 160, "if (current == operands.size() - 1)"),
    (JAVA + "collection/Range.java", 1, 83, "for (long i = start; i < stop; i += step)"),
    (SCARECROW + "derived-feature/IsHighPageRankUser.df", 1, 30, ":followerCountFromGizmoduck > 25000"),
    (SCARECROW + "derived-feature/HighPageRankThreshold.df", 1, 4, "  54"),
    (SCARECROW + "derived-feature/ApplyNsfwUserLabelOrCreateReport.df", 1, 93, "OneDayInSecs * 3 * 1000"),
    (SCARECROW + "derived-feature/SubLongList.df", 1, 16, "If (:end < 0 || :end > Size(:items), Size(:items), :end)"),
    (SCARECROW + "bot/ProductionAgatha__FilterOutOrganicNotifications.bot", 1, 39, ":allSpamReportsPerFavScore > 0.999"),
    (SCARECROW + "bot/tweet_rtf_or_unrtf_on_bad_verdict.bot", 1, 40, '!Contains(:verdict, "WHITELIST") && !Contains(:verdict, "GOOD")'),
    (SCARECROW + "bot/NSFW_Card_Image_URL_to_Tweet_Verdict.bot", 1, 39, "val :tweetSafeguard = 5000"),
    ("grox/flows/reply_spam/task_filter.py", 1, 249, "root_user_follower_count"),
    ("grox/flows/reply_spam/task_write.py", 114, 164, "score >= existing.score"),
    ("grox/flows/ptos/task_safety_ptos_adult_content_cross_validation.py", 1, 156, "state.safemodel_sex_nudity.positive = False"),
    ("grox/core/plans/plan.py", 86, 108, "r == TaskResultCategory.SKIPPED for r in dep_results"),
    ("grox/flows/reply_spam/classifier_coordinated_spam.py", 43, 101, "prev.user.id != root_author"),
    ("grox/flows/reply_spam/classifier_coordinated_spam.py", 154, 171, "if 0 < n < len(posts)"),
    ("grox/flows/mm_emb/adaptive_min_fav.py", 54, 63, "max(self.floor, min(self.cap, new))"),
    ("grox/libs/circuit_breaker/circuit_breaker.py", 110, 171, "self._half_open_completed < self.config.half_open_max_calls"),
    ("adult-content/calibration.py", 38, 58, "def get_interval"),
    ("abuse-ledger-service/src/api.rs", 81, 86, "QUERY_DEADLINE_SLACK"),
    ("media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ModelDescriptor.scala",
     29, 46, "MediaCategoryUtil.isGif(mediaCategory)"),
    ("media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/XXNsfwModelDescriptor.scala",
     1, 60, "PeriscopeVideo"),
    ("media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ViolenceAndGoreModelDescriptor.scala",
     1, 60, "AvatarImage"),
    (SIM + "common/CosineSimilarityUtil.scala", 137, 161, "product += v1S(i1) * v2S(i2)"),
    (SIM + "common/SimClustersEmbedding.scala", 88, 114, "sortedScores(i1) + another.sortedScores(i2)"),
    (SIM + "common/SimClustersEmbedding.scala", 180, 223, "denominator += max(v1S(i1), v2S(i2))"),
    (SIM + "summingbird/common/Monoids.scala", 172, 191, "x.metadata.updatedAtMs.getOrElse(0L) > y.metadata.updatedAtMs.getOrElse(0L)"),
    (SIM + "summingbird/common/Monoids.scala", 349, 405, "merged.size > topK * 1.2"),
]

# Files whose original code is executed below. Their digests are checked too.
EXECUTED = [
    "bdsm/runtime/score_results_sink_focal.py", "bdsm/runtime/heads.py", "bdsm/runtime/labels.py",
    "bdsm/runtime/sink_policy.yaml", "adult-content/calibration.py",
    "grox/flows/reply_spam/classifier_coordinated_spam.py", "grox/flows/mm_emb/adaptive_min_fav.py",
    "grox/libs/circuit_breaker/circuit_breaker.py", ENFORCE + "sliding_window.rs",
    ENFORCE + "dedup_cache.rs", ENFORCE + "post_labels.rs", ENFORCE + "decision.rs",
    "abuse-ledger-service/src/api.rs", "abuse-ledger-service/src/pg.rs", "user-cred-v2/UserCredV2Config.scala",
]


def load_sources(root):
    text = {}
    for path in sorted({a[0] for a in ANCHORS} | set(EXECUTED)):
        data = (root / path).read_bytes()
        if DIGESTS.get(path) != hashlib.sha256(data).hexdigest():
            raise SystemExit(f"unexpected source: {path}")
        text[path] = data.decode()
    for path, first, last, needle in ANCHORS:
        if needle not in "\n".join(text[path].splitlines()[first - 1:last]):
            raise SystemExit(f"{path}:{first}-{last} does not contain {needle!r}")
    print(f"{len(text)} source files and {len(ANCHORS)} cited ranges match")
    return text


def check_constants(src):
    rules = src["safety-label-user-agg/postToUserLabelRules.strato"]
    val = {k: int(v) for k, v in re.findall(r"^val (max\w+|mediaOnly\w+) = (\d+)$", rules, re.M)}
    assert val == {"maxConfiguredRules": 10, "maxConditionGroups": 10, "maxConditionsPerGroup": 10,
                   "maxConfiguredWindowSize": 10, "maxConfiguredMinimumMatchingPosts": 11,
                   "maxConfiguredPostAgeDays": 60, "maxConfiguredUserLabelTtlDays": 7,
                   "mediaOnlyScanMultiplier": 4}, val
    blob = rules.split("val defaultRulesJson =")[1].split('"""')[1]
    got = [(r["id"], c["windowSize"], c["minimumMatchingPosts"], c["mediaOnly"], c["postLabels"])
           for r in json.loads(blob)["rules"] for g in r["condition"]["anyOf"] for c in g["allOf"]]
    assert got == [
        ("possibly_nsfw_account", 10, 11, False, {"anyOf": ["NSFW_HIGH_PRECISION", "SOFT_NSFW"], "allOf": []}),
        ("nsfw_high_precision", 5, 3, False, {"anyOf": ["NSFW_HIGH_PRECISION"], "allOf": []})], got
    policy = src["bdsm/runtime/sink_policy.yaml"]
    pairs = re.findall(r"^  (\w+): +\[([\d.]+), ([\d.]+)\]$", policy, re.M)
    assert len(pairs) == 8 and {x for p in pairs for x in p[1:]} == {"9.99"}
    assert [p[0] for p in pairs[:3]] == ["FollowBot", "EngagementAmplifier", "RTBot"]
    assert "min_actions_for_enforcement: 999999" in policy and "reply_spam_hard_suspend_tau: 9.99" in policy
    config = src["user-cred-v2/UserCredV2Config.scala"]
    for name, default in [("jump_prob", "0.2"), ("engagement_teleport_beta", "0.5"), ("max_iterations", "50"),
                          ("gate_mass_min", "0.99"), ("gate_mass_max", "1.005")]:
        assert f'args.getOrElse("{name}", "{default}")' in config, name
    print("published constants match")


# --- original Python ----------------------------------------------------------

def cut(source, names, scope, inside=None):
    """Execute only the named top-level definitions, or the named methods of one class."""
    body = ast.parse(source).body
    if inside:
        cls = next(n for n in body if isinstance(n, ast.ClassDef) and n.name == inside)
        cls.body = [n for n in cls.body if getattr(n, "name", None) in names]
        assert len(cls.body) == len(names)
        body = [cls]
    else:
        body = [n for n in body if getattr(n, "name", None) in names]
        assert len(body) == len(names)
    exec(compile(ast.Module(body, []), "<upstream>", "exec"), scope)
    return scope


def load(root, path, name):
    spec = importlib.util.spec_from_file_location(name, root / path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module  # dataclasses look their module up
    spec.loader.exec_module(module)
    return module


SKIPS = {None: 0, "age_unknown": 1, "new_user_followbot": 2, "login_starter_pack": 3,
         "starter_pack_follows": 4, "dwell_dropout": 5}


def sink_cases(rng, root, src):
    heads = load(root, "bdsm/runtime/heads.py", "heads")
    names = [h.name for h in heads.HEADS]
    assert [h.index for h in heads.HEADS] == list(range(8))
    assert (names[0], names[3], names[7]) == ("FollowBot", "ReplySpamBot", "LegitimateUser")
    now = {}
    scope = cut(src["bdsm/runtime/score_results_sink_focal.py"], {"_Decision", "_decide_hard_enforcement"}, {
        "dataclass": dataclass, "log": logging.getLogger("upstream"),
        "get_user_age_hours": lambda *_: now["age"],
        "get_login_pack_age_minutes": lambda *_: 5 if now["login"] else None,
        "get_followed_pack_count": lambda *_: 1 if now["starter"] else 0,
        "client_dwell_dropout": lambda *_: now["dwell"],
        "claim_action": lambda *_: False, "pick_challenge_label": lambda *_: "challenge"})
    for _ in range(6000):
        flag = lambda p=0.5: int(rng.random() < p)
        total, least = rng.randint(1, 12), rng.randint(0, 8)
        dominant, unfollow, login, starter, dwell, app = (flag(.2), flag(.3), flag(.2), flag(.2), flag(.2), flag(.6))
        hours, age = rng.choice([0, 24]), rng.choice([-1, 3, 24, 90])
        tau, legit = rng.randint(0, 100), rng.randint(0, 100)
        score = [rng.randint(0, 100) for _ in range(8)]
        limits = [rng.randint(20, 100) for _ in range(6)]
        now.update(age=None if age < 0 else age, login=login, starter=starter, dwell=bool(dwell))
        pol = SimpleNamespace(
            min_actions_for_enforcement=least, reply_spam_hard_suspend_tau=tau / 100, official_client_app_ids=[7],
            thresholds={names[h]: (limits[2 * i] / 100, limits[2 * i + 1] / 100) for i, h in enumerate((0, 2, 5))})
        args = SimpleNamespace(
            new_user_age_hours=hours, login_pack_window_min=10, starter_pack_gate_mode="enforce",
            dwell_dropout_check_url="stub", dwell_dropout_dry_run=False, spam_bounce_dom_frac=0.5,
            liveness_cooldown_days=1, liveness_max_per_window=1, liveness_cooldown_fail_open=False,
            challenge_liveness_per_10k=0)
        hist = [{"action_type": "SERVER_TWEET_CREATE", "cnt": total if dominant else 0},
                {"action_type": "SERVER_PROFILE_UNFOLLOW", "cnt": unfollow}]
        labels = []
        dec = scope["_decide_hard_enforcement"](
            1, labels, hist, {n: s / 100 for n, s in zip(names, score)}, legit / 100, total,
            {"dom_reply_app_id": 7, "dom_reply_app_frac": 0.9} if app else {}, pol, args, None, Counter())
        head = names.index(dec.enforcement_head) if dec.enforcement_met else 99
        yield ([total, least, dominant, unfollow, hours, age, login, starter, dwell, tau, app, legit] + score + limits,
               [head, SKIPS[dec.age_gate_skip_reason]])


def label_cases(rng, root, src):
    fake = ModuleType("numpy")
    fake.zeros, fake.ones, fake.bool_ = (lambda n, dtype: [False] * n), (lambda n, dtype: [True] * n), bool
    fake.ndarray = list
    old = sys.modules.get("numpy")
    sys.modules["numpy"] = fake
    try:
        module = load(root, "bdsm/runtime/labels.py", "upstream_labels")
    finally:
        sys.modules.pop("numpy")
        if old:
            sys.modules["numpy"] = old
    heads = sys.modules["heads"]
    known = {**heads.HEAD_INDEX, **heads.FLYWHEEL_LABEL_TO_HEAD}
    for _ in range(500):
        chosen = [rng.choice(list(known) + ["not a label"] * 20) for _ in range(rng.randint(0, 4))]
        vector, mask = module.labels_to_vectors(chosen)
        assert mask == [True] * 8
        yield [known.get(c, -1) for c in chosen], [int(b) for b in vector]


def adaptive_cases(rng, root, src):
    cls = load(root, "grox/flows/mm_emb/adaptive_min_fav.py", "adaptive_min_fav").AdaptiveMinFav
    directions = set()
    for _ in range(1500):
        floor = rng.choice([rng.randint(0, 5), rng.randint(0, 50)])
        cap = floor + rng.choice([rng.randint(0, 20), rng.randint(0, 500)])
        old, passes, clock = rng.randint(floor, cap), rng.randint(0, 1200), [0.0]
        ctl = cls(old, floor=floor, cap=cap, clock=lambda: clock[0])
        ctl._passes, clock[0] = passes, 100.0
        new = ctl.threshold()
        error = (passes / 100.0 - 5.0) / 5.0
        if abs(error) > 0.1:
            scaled = int(old * (1.0 + 0.3 * max(-1.0, min(1.0, error))))
            directions.add(error > 0)
            yield [floor, cap, old, scaled, int(error > 0)], [new]
        else:
            assert new == old
    assert len(directions) == 2


def breaker_cases(rng, root, src):
    module = load(root, "grox/libs/circuit_breaker/circuit_breaker.py", "circuit_breaker")
    logging.getLogger("circuit_breaker").disabled = True
    code = {"closed": 0, "open": 1, "half_open": 2}

    async def play(limit, num, den, ops):
        b = module.CircuitBreaker("t", module.CircuitBreakerConfig(
            failure_rate_threshold=num / den, half_open_max_calls=limit))
        b._state, used = module.CircuitState.HALF_OPEN, []
        for op in ops:
            used.append(op)
            if op == 2:
                try:
                    b._pre_call_check()
                except module.CircuitBreakerOpen:
                    pass
            else:
                await (b._record_success() if op else b._record_failure())
            if b._state is not module.CircuitState.HALF_OPEN:
                break  # the model stops at the end of the trial
        return used, [code[b._state.value], b._half_open_calls, b._half_open_completed, b._half_open_successes]

    for _ in range(1500):
        limit, (num, den) = rng.randint(1, 10), rng.choice([(1, 2), (1, 4), (3, 4), (1, 1)])
        ops = [rng.choice([0, 1, 1, 2]) for _ in range(rng.randint(0, 20))]
        used, out = asyncio.run(play(limit, num, den, ops))
        yield [limit, num, den] + used, out


def coordinated_cases(rng, root, src):
    @dataclass
    class Result:
        spam_post_ids: list = field(default_factory=list)
        reason: str = ""

    counter = SimpleNamespace(add=lambda *a, **k: None)
    scope = cut(src["grox/flows/reply_spam/classifier_coordinated_spam.py"], {
        "_drop_if_newest_reply_not_flagged", "_drop_singleton", "_thread_posts",
        "_veto_if_newest_reply_author_root_engaged", "_resolve_post_ids"}, {
        "Post": object, "CoordinatedSpamResult": Result, "logger": logging.getLogger("upstream"),
        "Metrics": SimpleNamespace(counter=lambda *_: counter)}, inside="CoordinatedSpamScorer")
    scorer = scope["CoordinatedSpamScorer"]
    for _ in range(4000):
        n = rng.randint(1, 6)
        authors = [rng.choice([-1, 1, 1, 2, 3]) for _ in range(n)]
        posts = [SimpleNamespace(id=str(100 + i), user=None if a < 0 else SimpleNamespace(id=a), ancestors=[])
                 for i, a in enumerate(authors)]
        reply = posts[-1]
        reply.ancestors = posts[:-1]
        raw = [rng.choice([rng.randint(0, n + 1), 100 + rng.randint(0, n)]) for _ in range(rng.randint(0, 5))]
        if rng.random() < 0.6:
            raw.append(n - 1)
        result = Result(scorer._resolve_post_ids(posts, raw))
        for step in ("_drop_if_newest_reply_not_flagged", "_veto_if_newest_reply_author_root_engaged",
                     "_drop_singleton"):
            result = getattr(scorer, step)(reply, result)
        yield [n] + authors + raw, [int(i) for i in result.spam_post_ids]


def interval_cases(rng, root, src):
    fn = cut(src["adult-content/calibration.py"], {"get_interval"}, {})["get_interval"]
    for _ in range(1500):
        score, ts = rng.randint(0, 20), sorted(rng.sample(range(21), rng.randint(1, 8)))
        try:
            low, high = fn(score, ts)
            yield [score] + ts, [low, high]
        except ValueError:
            yield [score] + ts, []


# --- original Rust --------------------------------------------------------------

def item(source, start):
    """One Rust item, from its first line to the matching closing brace."""
    at = source.index(start)
    depth, i = 0, source.index("{", at)
    while True:
        depth += {"{": 1, "}": -1}.get(source[i], 0)
        i += 1
        if depth == 0:
            return source[at:i] + "\n"


def rust_program(src):
    window, dedup = src[ENFORCE + "sliding_window.rs"], src[ENFORCE + "dedup_cache.rs"]
    api = src["abuse-ledger-service/src/api.rs"]
    slack = re.search(r"^.*const QUERY_DEADLINE_SLACK.*;$", src["abuse-ledger-service/src/pg.rs"], re.M).group(0)
    classes = "\n".join(re.findall(r"^pub\(crate\) const CLASS_\w+: u8 = \d;$", dedup, re.M))
    return "".join([
        "#![allow(dead_code)]\nuse std::{collections::BTreeMap, io::BufRead, time::Duration};\n",
        "#[derive(Debug, Clone, PartialEq, Eq)] pub struct LabelPolicy;\n",
        slack, "\n", classes, "\n",
        item(window, "fn window_usage("), item(window, "fn remaining("),
        "struct Cached { rolling_tail: i64, baseline: i64, present: bool }\n", item(window, "impl Cached {"),
        item(api, "pub fn budget("),
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n", item(dedup, "pub(crate) enum HeldKind {"),
        "#[derive(Debug, Clone, PartialEq, Eq)]\n", item(dedup, "pub(crate) struct HeldMeta {"),
        # Stand-in for the zstd and JSON decoder: the displaced entry is one class byte.
        "fn held_entry_meta(raw: &[u8]) -> HeldMeta { HeldMeta { class: raw[0], kind: HeldKind::Outcome,"
        " nonce: None, displaced: None } }\n",
        item(dedup, "pub(crate) fn is_duplicate("), item(dedup, "fn displaced_remaining_secs("),
        item(dedup, "fn carried_class("), item(dedup, "fn fences_write("),
        "pub type CarriedLabels = BTreeMap<String, Option<i64>>;\n#[derive(Debug, Clone, PartialEq, Eq)]\n",
        item(src[ENFORCE + "decision.rs"], "pub enum ActionSpec {"),
        item(src[ENFORCE + "post_labels.rs"], "pub fn drop_carried("),
        r"""
fn opt(x: i64) -> Option<i64> { (x >= 0).then_some(x) }
fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut words = line.split_whitespace();
        let tag = words.next().unwrap().to_owned();
        let x: Vec<i64> = words.map(|w| w.parse().unwrap()).collect();
        let out: Vec<i64> = match tag.as_str() {
            "W" => match window_usage(&x[1..]) {
                None => vec![],
                Some((t, b)) => vec![t, b, Cached { rolling_tail: t, baseline: b, present: true }.rolling(x[0])],
            },
            "B" => vec![budget(opt(x[0]).map(|d| Duration::from_millis(d as u64)),
                Duration::from_millis(x[1] as u64)).as_millis() as i64],
            "F" => {
                let kind = if x[1] == 1 { HeldKind::Outcome } else { HeldKind::Placeholder };
                let meta = HeldMeta { class: x[0] as u8, kind, nonce: opt(x[2]).map(|n| n as u64),
                    displaced: opt(x[3]).map(|c| (vec![c as u8], x[4] as u64)) };
                vec![is_duplicate(x[5] as u8, &meta) as i64,
                    fences_write(&meta, x[5] as u8, opt(x[6]).map(|n| n as u64), x[7] as u64) as i64]
            }
            "D" => {
                // now, ttl, policy, then for labels 0..4: requested, carried (-2 absent, -1 no expiry)
                let labels = (0..4).filter(|i| x[3 + 2 * i] == 1).map(|i| i.to_string()).collect();
                let carried: CarriedLabels = (0..4).filter(|i| x[4 + 2 * i] != -2)
                    .map(|i| (i.to_string(), opt(x[4 + 2 * i]))).collect();
                let mut specs = vec![ActionSpec::Arkose, ActionSpec::AddPostLabelsV2 { labels,
                    ttl_msec: opt(x[1]), policy: (x[2] == 1).then_some(LabelPolicy) }];
                drop_carried(&mut specs, &carried, x[0]);
                specs.iter().flat_map(|s| match s {
                    ActionSpec::AddPostLabelsV2 { labels, .. } =>
                        std::iter::once(50).chain(labels.iter().map(|l| l.parse().unwrap())).collect::<Vec<i64>>(),
                    _ => vec![60],
                }).collect()
            }
            _ => unreachable!(),
        };
        println!("{}", out.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" "));
    }
}
"""])


def rust_cases(rng, src, tmp):
    (tmp / "labels.rs").write_text(rust_program(src))
    run(["rustc", "--edition", "2024", "-A", "warnings", "-o", tmp / "labels", tmp / "labels.rs"], tmp)
    cases = []
    for _ in range(1500):
        cases.append(("W", [rng.randint(0, 300)] + [rng.randint(0, 200) for _ in range(rng.randint(0, 7))]))
        cases.append(("B", [rng.randint(-1, 300), rng.randint(1, 200)]))
        cases.append(("F", [rng.randint(0, 5), rng.randint(0, 1), rng.randint(-1, 2), rng.randint(-1, 5),
                            rng.randint(0, 9), rng.randint(0, 5), rng.randint(-1, 2), rng.randint(0, 9)]))
        cases.append(("D", [rng.randint(0, 20), rng.randint(-1, 20), rng.randint(0, 1)] +
                      [f() for _ in range(4) for f in (lambda: rng.randint(0, 1), lambda: rng.randint(-2, 40))]))
    text = "".join(f"{t} {' '.join(map(str, x))}\n" for t, x in cases)
    out = run([tmp / "labels"], tmp, text).splitlines()
    assert len(out) == len(cases)
    return [(t, x, [int(v) for v in o.split()]) for (t, x), o in zip(cases, out)]


# --- Lean -------------------------------------------------------------------------

DRIVER = r"""
namespace Labels
def bit (x : Int) : Bool := x == 1
def pct (x : Int) : Rat := (x : Rat) / 100
def natOpt (x : Int) : Option Nat := if x < 0 then none else some x.toNat
def flag (b : Bool) : Int := if b then 1 else 0
def skipCode : Option SkipReason → Int
  | none => 0 | some .ageUnknown => 1 | some .newUserFollow => 2 | some .loginPack => 3
  | some .starterPack => 4 | some .dwellDropout => 5

def answer (tag : String) (x : List Int) : List Int :=
  let g (i : Nat) := x.getD i 0
  let n (i : Nat) := (g i).toNat
  match tag with
  | "S" =>
    let r := sink {
      total := n 0, minActions := n 1, tweetDominant := bit (g 2), unfollowDominant := bit (g 3),
      newUserHours := n 4, age := natOpt (g 5), loginPack := bit (g 6), starterPack := bit (g 7),
      dwellDropout := bit (g 8), replyTau := pct (g 9), officialReplyApp := bit (g 10), legit := pct (g 11),
      score := fun h => pct (g (12 + h)),
      thresholds := [(0, pct (g 20), pct (g 21)), (2, pct (g 22), pct (g 23)), (5, pct (g 24), pct (g 25))] }
    [match r.head with | some h => (h : Int) | none => 99, skipCode r.skip]
  | "L" => (List.range 8).map fun h => flag (labelVector (x.map natOpt) h)
  | "A" => [adaptStep (g 0) (g 1) (g 2) (g 3) (bit (g 4))]
  | "C" =>
    let t := (x.drop 3).foldl (fun t op => if op == 2 then (admit (n 0) t).getD t
      else record (n 0) (n 1) (n 2) (bit op) t) (⟨.halfOpen, 0, 0, 0⟩ : Trial)
    [match t.state with | .closed => 0 | .opened => 1 | .halfOpen => 2, t.admitted, t.completed, t.successes]
  | "K" =>
    let posts := ((x.drop 1).take (n 0)).zipIdx.map fun (a, i) => (⟨100 + i, natOpt a⟩ : Post)
    let raw := (x.drop (1 + n 0)).map fun r => (some r.toNat, r.toNat)
    (coordinated (posts.head?.bind (·.author)) posts (posts.getLast?.getD ⟨0, none⟩)
      (resolveIds posts raw)).map fun (i : Nat) => (i : Int)
  | "I" => match interval (g 0) ((x.drop 1).map fun (t : Int) => (t : Rat)) with
    | none => []
    | some (lo, hi) => [(lo.foldl max (-1)).num, (hi.foldl min 1000).num]
  | "W" => match windowUsage (x.drop 1) with
    | none => []
    | some (t, b) => [t, b, rolling t b (g 0)]
  | "B" => [budget (natOpt (g 0)) (n 1) SLACK]
  | "F" =>
    let m : Held := {
      rank := n 0, kind := if bit (g 1) then .outcome else .placeholder, nonce := natOpt (g 2),
      displaced := (natOpt (g 3)).map (·, n 4) }
    [flag (isDuplicate (n 5) m.rank), flag (fences m (n 5) (natOpt (g 6)) (n 7))]
  | "D" =>
    let carried (l : Nat) : Option (Option Nat) :=
      let c := g (4 + 2 * l); if l < 4 ∧ c ≠ -2 then some (natOpt c) else none
    let wanted := (List.range 4).filter fun l => bit (g (3 + 2 * l))
    (dropCarried carried (n 0) [.otherSpec 0, .addLabels wanted (natOpt (g 1)) (bit (g 2))]).flatMap fun
      | .addLabels ls _ _ => 50 :: ls.map fun (l : Nat) => (l : Int)
      | .otherSpec _ => [60]
  | _ => [-999]
end Labels

#eval show IO Unit from do
  for line in (← IO.FS.readFile "cases.txt").splitOn "\n" do
    match (line.splitOn " ").filter (· ≠ "") with
    | tag :: xs => IO.println ("=" ++ " ".intercalate ((Labels.answer tag (xs.map String.toInt!)).map toString))
    | [] => pure ()
"""


def run(args, cwd, stdin=None):
    done = subprocess.run([str(a) for a in args], cwd=cwd, text=True, input=stdin,
                          env={**os.environ, "LEAN_PATH": str(cwd)},
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        raise SystemExit(f"{args[0]} failed:\n{done.stdout[:6000]}")
    return done.stdout


def check_proofs(model, tmp):
    code = re.sub(r"/-.*?-/|--[^\n]*", " ", model, flags=re.S)
    bad = re.findall(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b(?! limit|\s*\()", code)
    bad = [b for b in bad if b != "admit"]  # `admit` is the trial-admission function, not the tactic
    names = re.findall(r"^theorem (\w+)", model, re.M)
    assert not bad and len(set(names)) == len(names) > 0, bad
    (tmp / "Labels.lean").write_text(model + "".join(f"\n#print axioms Labels.{n}" for n in names))
    out = run(["lean", "-DwarningAsError=true", "-o", "Labels.olean", "Labels.lean"], tmp)
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    assert not used - ALLOWED_AXIOMS and out.count("'Labels.") == len(names), used
    print(f"{len(names)} theorems checked, axioms used: {', '.join(sorted(used))}")


def compare(cases, slack, tmp):
    (tmp / "cases.txt").write_text("".join(f"{t} {' '.join(map(str, x))}\n" for t, x, _ in cases))
    (tmp / "Compare.lean").write_text("import Labels\n" + DRIVER.replace("SLACK", str(slack)))
    out = [l[1:] for l in run(["lean", "Compare.lean"], tmp).splitlines() if l.startswith("=")]
    assert len(out) == len(cases), (len(out), len(cases))
    for (tag, x, want), got in zip(cases, out):
        if [int(v) for v in got.split()] != want:
            raise SystemExit(f"{tag} {x}: upstream {want}, Lean [{got}]")


NAMES = {"S": "bdsm hard-enforcement decision", "L": "bdsm label vectors", "A": "grox adaptive threshold",
         "C": "grox circuit-breaker trial", "K": "grox coordinated-spam post-processing",
         "I": "adult-content intervals", "W": "enforcement rate window", "B": "ledger query budget",
         "F": "enforcement dedup and fencing", "D": "enforcement carried labels"}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    root = Path(sys.argv[1]).resolve()
    src, model, rng = load_sources(root), MODEL.read_text(), random.Random(SEED)
    check_constants(src)
    slack = re.search(r"QUERY_DEADLINE_SLACK: Duration = Duration::from_millis\((\d+)\)",
                      src["abuse-ledger-service/src/pg.rs"])
    with TemporaryDirectory(prefix="labels-check-") as folder:
        tmp = Path(folder)
        check_proofs(model, tmp)
        cases = [(tag, x, want) for tag, make in [
            ("S", sink_cases), ("L", label_cases), ("A", adaptive_cases), ("C", breaker_cases),
            ("K", coordinated_cases), ("I", interval_cases)] for x, want in make(rng, root, src)]
        cases += rust_cases(rng, src, tmp)
        compare(cases, int(slack.group(1)), tmp)
    for tag, count in Counter(t for t, _, _ in cases).items():
        distinct = len({tuple(w) for t, _, w in cases if t == tag})
        print(f"{NAMES[tag]}: {count} cases agree, {distinct} distinct results")


if __name__ == "__main__":
    main()
