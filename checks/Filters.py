#!/usr/bin/env python3
"""Check Filters.lean and compare it with the pinned home-mixer filters.

    python3 -B checks/Filters.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every upstream file read here has the pinned digest.
2. Filter orders, limits, topic tables and wiring match the source.
3. Filters.lean compiles without warnings and uses only the standard axioms.
4. All 36 filter files are compiled unmodified, together with param.rs, and
   run on the same random requests as the Lean definitions. Kept and removed
   lists must agree in order. The crates that upstream does not publish are
   stand-ins, listed in STUBS.

Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import random
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
MODEL = ROOT / "Filters.lean"
SEED = 20261218
PER_FILTER = 120
PER_PIPELINE = 160
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DIGESTS = {
    "candidate-pipeline/candidate_pipeline.rs":
        "f85a47c175c4d12b5e8a88e9222ba6de3198a7535d4f74d4ffcd43951c05c15f",
    "candidate-pipeline/filter.rs":
        "d6b17cc6d4576a3ed5edc907c34ae1a0450417fb743514ce809d30e636139d12",
    "home-mixer/ads/drops.rs":
        "09f48a85c828ea175cf0dcc82308b6d168b02bae84e40d1cf68ca599089f15e2",
    "home-mixer/ads/util.rs":
        "42c85b271fa78136f99fa7f862fb386b6997fd20433d0cbf7d423bcf641f89a1",
    "home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs":
        "3692ae893f31c1a0601fef08ba498586aaf2d359f543700d54a2ec78d1151869",
    "home-mixer/candidate_pipeline/following_candidate_pipeline.rs":
        "9dd5eaaa3024088dd195f0077716b6917e77e19ea959740bb633a2d7ee27622c",
    "home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs":
        "50c53370c419cb30892d6d6f2c079afd0c813bbc6976cf896904da2585a8914e",
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs":
        "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
    "home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs":
        "7e15d9879c8be5ae5ba015c94aed29026bc84744c6065f3aefe86caf849e846e",
    "home-mixer/candidate_pipeline/ranked_following_candidate_pipeline.rs":
        "937315062b699ff4a78b2c0cb2bc7d8967771440f389aaec99a1ba4571617d5d",
    "home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs":
        "259f19202e7396da4ee64f534cb7200712c999a38a67b2f1b9220b34f19c0d46",
    "home-mixer/filters/ad_adjacent_served_filter.rs":
        "80f4aeebd5c14f440fd139455e7e88576868047342003d0e5315661a31adc40e",
    "home-mixer/filters/age_filter.rs":
        "d6cce37b46a33c8fd331db35f5b414c87971d1b5819532bd444f473d26cdec86",
    "home-mixer/filters/ancestor_video_filter.rs":
        "3fafb56f4288c3de6eab494dabaf534deb41e32e849737fdd1354abbdfdcbb27",
    "home-mixer/filters/ancillary_vf_filter.rs":
        "cdb8b10b49ae78708fb35a00662e3fea45db9c801db06c5a9595b4d7f0a4968c",
    "home-mixer/filters/author_socialgraph_filter.rs":
        "e0fad0d6c2036552eba80a9c2f3cb462f5cbe527f0cc8c54f71dca3e21c17952",
    "home-mixer/filters/core_data_hydration_filter.rs":
        "0bb32b7ead846c3b5a8504d6d32bdbb628844fd5731b85b65de49921e3eb1c27",
    "home-mixer/filters/dedup_conversation_filter.rs":
        "cadf2a57f9e88b842179184641221672344582089f62afcc7c9f1f28e6fb3d30",
    "home-mixer/filters/drop_duplicates_filter.rs":
        "5cd6847edb55c5e7288d11743a8e85ba54b2d14c240cde00ada7cf9a6f6c48cb",
    "home-mixer/filters/fair_share_ranking_filter.rs":
        "67e5b307182e218f06d3e6e6cc326b9ce0c10a364e293ca51b5e3af0438771b0",
    "home-mixer/filters/fav_holdout_filter.rs":
        "27832d9109513bbf0c7e1c94d687ff4c8d86fc98267ec28610362279318e8bf7",
    "home-mixer/filters/following_retweet_deduplication_filter.rs":
        "85073847e19d49fd9888b4dc1c6f939d55ae733f199e0e3096fa38022fe4a3b7",
    "home-mixer/filters/following_viewer_muted_keyword_filter.rs":
        "0ed718b0252203b69e490833e08d6476d795d4f9710d3a2f5913e1b77447002b",
    "home-mixer/filters/ineligible_subscription_filter.rs":
        "342a6ff5645c5e078542c2ee5880fb35252fc9a5f5935957033a164aaafbfc00",
    "home-mixer/filters/invalid_conversation_module_filter.rs":
        "5e6a97cb677f1dde26464fae9c59e67533bccee553b2b2a1c39386c40536f8c5",
    "home-mixer/filters/inventory_holdout_filter.rs":
        "b357a5fcd049f3ebf7188fd08201b4ef6ad9d0e263502e3bca641ac5485101f5",
    "home-mixer/filters/mod.rs":
        "a6d8f1a6b75af6e5c9c72983479fb99fffa0d76dc2e284762eb5e67881e77784",
    "home-mixer/filters/new_user_min_engagement_filter.rs":
        "094e2258cb6fd9245b4d91a2e19602e577e51ee8b649dffafdfcaf1602c45870",
    "home-mixer/filters/new_user_soft_nsfw_filter.rs":
        "ddbfaa00f02d2a2023b26ec850ba222b09a868ef0a4b2ac46136dbbb8c99cf62",
    "home-mixer/filters/non_nsfw_consumer_soft_nsfw_filter.rs":
        "60e77b71a7e3123ccab1e7a637cb8e5b21fe55a4277d34a9609c3eecce629074",
    "home-mixer/filters/oon_nsfw_simclusters_filter.rs":
        "7d36bf6b74a76d914432f575c8bd4ee3f288b0d40a9e45db52a1aac1e74fc960",
    "home-mixer/filters/oon_retweet_reply_filter.rs":
        "f9b2b9928c99ee0c2969f5cf4f280fb5d69f4003ebd36d5537e16da370b2490b",
    "home-mixer/filters/organic_same_author_ad_filter.rs":
        "7ee5552b7afa59374922fdec9ce31d92055927688e2cab27cdc114df33e23a72",
    "home-mixer/filters/popular_topics_author_dedup_filter.rs":
        "713d9d9f47767ddf1994ad0c82837e9528e943645889c159c8c1eed019858e8e",
    "home-mixer/filters/previously_seen_posts_backup_filter.rs":
        "00233d4a1e52a24578c60093cf8362662e719655f71455bfa8bdccb277455f48",
    "home-mixer/filters/previously_seen_posts_filter.rs":
        "a4828fcc3b33dbac3ff076979fe630b0674dc702f0ba119e05d335f254a66c2a",
    "home-mixer/filters/previously_served_posts_filter.rs":
        "c1f3759ff5b8db1a1282d27dc3a10d7f2b31ca345d9438ba1fd22ceb2480ab32",
    "home-mixer/filters/push_to_home_dedup_filter.rs":
        "d1c4b879cd645bfcbfc181578b31fb4eadb753c1c8ba196627e2094b630ac888",
    "home-mixer/filters/result_size_filter.rs":
        "ba77623e6318becd22cb2d3846505ae72478ca1e064b588c349fb3ccc23fd219",
    "home-mixer/filters/retweet_deduplication_filter.rs":
        "35d55140b996eeb9d14dd8218ae8119efec4b22c6cb12e554b44af42a6587d27",
    "home-mixer/filters/self_reply_chain_filter.rs":
        "d471b438bdf76c17eb22694f6638dc224e4c81a0e11932bde2a3e9c9a15d1d3f",
    "home-mixer/filters/self_tweet_filter.rs":
        "34e255f7a15e391b4fda6f2cd8f909389a64f4c329eec2b5965f6b463cb621a7",
    "home-mixer/filters/topic_ids_filter.rs":
        "9b6f13e3f76b018136b300bf8bcaada1e06548e0f69e4dcf27c309fb4a67ec18",
    "home-mixer/filters/vf_filter.rs":
        "33f42784645515722f4a38555d61f18757a9d8f38e2a1db0f3b89257c20e63f4",
    "home-mixer/filters/video_carousel_filter.rs":
        "28a1ae1337cf7e151d9f663ecc665d24d63f4a6dd6909d636244983dcf108820",
    "home-mixer/filters/video_filter.rs":
        "d2c3fc70441efc186f85a0aaf3802754ae6b2a6dc38b45c6cad1610799ff61e6",
    "home-mixer/filters/viewer_muted_keyword_filter.rs":
        "50a23a4e10d688bf4e6e2bc3bf2cd8f4a089e29b7f04517f6dd3243925f25e11",
    "home-mixer/filters/zero_fav_codivert_filter.rs":
        "94392565c511e4ccd3d6efd5f44b5d96b47725a21b667d2ecd9f36c13292b2fb",
    "home-mixer/models/brand_safety.rs":
        "1be20b99e7a3a7be41f2da60b926bb809615fad1010bdfd5a40cf8b570ba478a",
    "home-mixer/models/candidate.rs":
        "1bdc70147687dc5a11b91f9cd6a04fda4d75cfbb7e1842f36a396ade43845ed3",
    "home-mixer/models/candidate_features.rs":
        "0539826690d0395d081eb4e96338c76c518aa657265ddd41e9ba528c5657120a",
    "home-mixer/models/query.rs":
        "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
    "home-mixer/models/user_features.rs":
        "cfb3daff99eac518d6c3104615e65c0b64578ec70b6016e5086877edcca82cc1",
    "home-mixer/params/config.rs":
        "0845ead222edf2608fc3bfe484217ca4641c6a3eddc6e579a32421f5be3259c1",
    "home-mixer/params/mod.rs":
        "67931dbdf90c1636e371c8f1da13e2e454954c88e89135aa287663a9d16a2096",
    "home-mixer/params/param.rs":
        "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/scorers/phoenix_scorer.rs":
        "729b9f45e80590e79db7fd09a7b5ddc3b83a10cb9d148aa55e209799ce56bdeb",
    "home-mixer/util/candidates_util.rs":
        "524ce8c8904d41b6abeff7ecd9d6aa7c64cc1d50dc8307dbb645e3491bdf4a2d",
    "home-mixer/util/conversation_grouping.rs":
        "0c917f05be3b15429bc1318065e9323751c676927101cf75721f2112f78d7dbf",
    "home-mixer/util/video_carousel.rs":
        "7fd8d07ddee32548c2a5e91c0ebe8d5287d0542daa26101498eb58f7212633da",
}

# Rust field -> Lean field, for everything the model keeps of a candidate.
CAND = {
    "tweet_id": "id", "author_id": "author", "tweet_text": "text",
    "in_reply_to_tweet_id": "replyTo", "retweeted_tweet_id": "retweetOf",
    "retweeted_user_id": "retweetUser", "quoted_tweet_id": "quoted",
    "quoted_user_id": "quotedUser", "quoted_tweet_text": "quotedText",
    "ancestor_texts": "ancestorTexts", "served_type": "served", "retrieval_sources": "sources",
    "in_network": "inNetwork", "ancestors": "ancestors", "ancestor_users": "ancestorUsers",
    "conversation_id": "conversation", "ancestor_has_video": "ancestorVideo",
    "min_video_duration_ms": "minVideoMs", "quoted_max_video_duration_ms": "quotedMaxVideoMs",
    "score": "score", "visibility_action": "visibility", "drop_ancillary_posts": "dropAncillary",
    "subscription_author_id": "subscription", "author_blocks_viewer": "authorBlocksViewer",
    "quoted_author_blocks_viewer": "quotedBlocksViewer", "filtered_topic_ids": "topics",
    "unfiltered_topic_ids": "rawTopics", "fav_count": "favs", "reply_count": "replies",
    "repost_count": "reposts", "quote_count": "quotes", "view_count": "views",
    "post_engagement_counts": "reports", "nsfw_author": "nsfwAuthor", "soft_nsfw": "softNsfw",
    "video_carousel_extra": "carouselExtra", "has_video": "hasVideo", "media_count": "mediaCount",
    "video_aspect_ratio": "aspect", "video_media_id": "mediaId", "video_md5_hashes": "md5",
    "semantic_ids": "semanticIds", "brand_safety_verdict": "brand", "safety_labels": "labels",
}
# Fields that the compiled Rust needs and the model replaces by `Ext`.
CAND_EXTRA = ["carousel_only", "weighted_score", "phoenix_scores", "immersive_scores", "video_embedding"]
# Every candidate field the model keeps. PhoenixScores is kept as one number,
# its video_open_score.
KEPT = {**CAND, "phoenix_scores": "openScore"}
# Late writes to CAND_EXTRA fields that the theorems reach only through `Ext`.
EXT_ONLY = {"weighted_score", "immersive_scores", "video_embedding"}
QUERY = """user_id seen_ids served_ids request_type is_bottom_request bloom_filter_entries
cross_account_bloom_filter_entries scoring_sequence user_features params decider request_time_ms
has_cached_posts topic_ids excluded_topic_ids exclude_videos resurrection_time_ms
viewer_nsfw_consumption request_context video_carousel_eligible video_carousel_hidden
seen_carousel_video_ids impressed_post_ids push_to_home_post_id ad_drops video_carousel""".split()
SERVED = """ForYouInNetwork ForYouPhoenixRetrieval ForYouPhoenixRetrievalCold
ForYouPhoenixRetrievalZeroFav ForYouPhoenixRetrievalMoe ForYouPhoenixRetrievalPopularVideo
ForYouSimclusters ForYouPopularTopics ForYouPopularPosts ForYouTweetMixer Undefined
ForYouPhoenixRetrievalAiVideo FollowingInNetwork""".split()
LEAN_SERVED = """.inNetwork .phoenix .cold .zeroFav .moe .popularVideo .simclusters .popularTopics
.popularPosts .tweetMixer (.other_0) (.other_1) (.other_2)""".replace("other_", "other ")


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(*args, cwd=None):
    r = subprocess.run([str(a) for a in args], cwd=cwd, text=True, capture_output=True)
    need(r.returncode == 0, f"{' '.join(map(str, args))[:200]}\n{(r.stdout + r.stderr)[-6000:]}")
    return r.stdout


def balanced(text, start):
    """The text from `start` to the end of its first balanced brace group."""
    depth = 0
    for i in range(text.index("{", start), len(text)):
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        if depth == 0:
            return text[start:i + 1]
    raise SystemExit("FAILED: unbalanced braces")


def item(text, head):
    need(text.count(head) >= 1, f"source no longer contains {head!r}")
    return balanced(text, text.index(head))


def struct_fields(text, name, wanted):
    body = item(text, f"pub struct {name} ")
    found = dict(re.findall(r"^    pub (\w+):\s*(.+?),$", body, re.M | re.S))
    missing = [w for w in wanted if w not in found]
    need(not missing, f"{name} lost fields {missing}")
    return {w: found[w] for w in wanted}


# ---------------------------------------------------------------- source checks

def boxed(text, name):
    found = re.findall(rf"let {name}: Vec<Box<dyn Filter<\w+, \w+>>> =\s*vec!\[(.*?)\];", text, re.S) + \
        re.findall(rf"^ +{name}: vec!\[(.*?)\],", text, re.S | re.M)
    need(len(found) == 1, f"{len(found)} lists named {name}")
    return re.findall(r"Box::new\(\s*(\w+)", found[0])


PIPELINES = {
    "phoenix": ("phoenix_candidate_pipeline", "phoenixPre", "phoenixPost"),
    "for_you": ("for_you_candidate_pipeline", "forYouPre", "forYouPost"),
    "ranked_following": ("ranked_following_candidate_pipeline", "rankedFollowingPre", "rankedFollowingPost"),
    "following": ("following_candidate_pipeline", "followingPre", "followingPost"),
    "reverse_chron": ("reverse_chron_posts_pipeline", "reverseChronPre", "reverseChronPost"),
    "phoenix_scores": ("phoenix_scores_pipeline", "phoenixScoresPre", "phoenixScoresPost"),
}


def source_orders(src):
    orders = {}
    for file, pre, post in PIPELINES.values():
        text = src[f"home-mixer/candidate_pipeline/{file}.rs"]
        orders[pre] = boxed(text, "filters")
        orders[post] = boxed(text, "post_selection_filters")
    return orders


def late_fields(code, chunk, scores):
    """Candidate fields written by the late hydrators named in `chunk`, and by all scorers."""
    assigned = lambda text: set(re.findall(r"\bcandidate\.(\w+)(?:\.\w+)*\s*=[^=]", text))
    late = set()
    for name in set(re.findall(r"\b(\w+Hydrator)\b", chunk)) - {"Hydrator"}:
        home = [c for c in code.values() if re.search(rf"pub struct {name}\b", c)]
        need(len(home) == 1, f"{name} not found")
        late |= assigned(home[0])
    for p, c in code.items():
        if scores and p.parent.name == "scorers":
            late |= assigned(c)
    unknown = late & set(CAND_EXTRA) - set(KEPT) - EXT_ONLY
    need(not unknown, f"late writes to {unknown} are not compared with the model")
    return late


def exposed(model, view, late):
    """Modelled fields in `late` that the Lean projection `view` fails to hide."""
    hidden = set(re.findall(r"(\w+) :=", model.split(f"def {view} (c : Cand)")[1].split("}")[0]))
    return {KEPT[f] for f in late if f in KEPT} - hidden


def check_wiring(src, model, upstream):
    mods = set(re.findall(r"pub mod (\w+);", src["home-mixer/filters/mod.rs"]))
    files = {p.stem for p in (upstream / "home-mixer/filters").glob("*.rs")} - {"mod"}
    need(files - mods == {"popular_topics_author_dedup_filter"} and mods <= files,
         "the undeclared filter file changed")
    need(len(files) == 36, "filter file count")
    pipelines = "".join(v for k, v in src.items() if "/candidate_pipeline/" in k)
    need("PopularTopicsAuthorDedupFilter" not in pipelines, "orphan filter is now used")

    # The impression hydrator is built and dropped.
    phoenix = src["home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"]
    need(phoenix.count("_impressed_posts_hydrator") == 1, "impressed posts hydrator is now registered")
    need(phoenix.count("ImpressedPostsQueryHydrator {") == 1, "impressed posts hydrator construction")
    need("impressed_post_ids: Vec::new()," in src["home-mixer/models/query.rs"], "impressed default")
    writers = [p.name for p in (upstream / "home-mixer").rglob("*.rs")
               if re.search(r"\.impressed_post_ids\s*=[^=]", p.read_text().split("#[cfg(test)]")[0])]
    need(writers == ["impressed_posts_query_hydrator.rs"], f"impressed writers {writers}")
    need("ImpressedPostsQueryHydrator" not in "".join(
        v for k, v in src.items() if "/candidate_pipeline/" in k and "phoenix_candidate" not in k),
        "another pipeline hydrates impressions")

    # Limits and the shape of one pipeline run.
    config = src["home-mixer/params/config.rs"]
    need("MAX_POST_AGE: u64 = 48 * 60 * 60;" in config and "maxPostAgeSecs : Nat := 48 * 60 * 60" in model, "age")
    need("RESULT_SIZE: usize = 35;" in config and "def resultSize : Nat := 35" in model, "result size")
    need("AgeFilter::new(Duration::from_secs(params::MAX_POST_AGE))" in phoenix, "age limit wiring")
    runner = src["candidate-pipeline/candidate_pipeline.rs"]
    body = item(runner, "async fn execute_stages(")
    steps = ["self.fetch_candidates(", "self.hydrate(", "self.filter(", "self.score(", "self.select(",
             ".hydrate_post_selection(", "self.filter_post_selection(", "split_off(", "self.finalize("]
    at = [body.find(s) for s in steps]
    need(-1 not in at and at == sorted(at), f"pipeline stage order {at}")
    sizes = {"phoenix": "RESULT_SIZE", "for_you": "FOR_YOU_MAX_RESULT_SIZE",
             "ranked_following": "RANKED_FOLLOWING_MAX_RESULT_SIZE",
             "following": "FOLLOWING_PIPELINE_RESULT_SIZE", "reverse_chron": "FOLLOWING_POST_FETCH_SIZE",
             "phoenix_scores": "RESULT_SIZE"}
    for key, const in sizes.items():
        text = src[f"home-mixer/candidate_pipeline/{PIPELINES[key][0]}.rs"]
        need(re.search(rf"fn result_size\(&self\) -> usize \{{\s*(params::)?{const}\s*\}}", text), key)

    # The two projections must hide every modelled field written after the first
    # filter stage. Otherwise their theorems would assume too much.
    code = {p: p.read_text().split("#[cfg(test)]")[0] for d in ("scorers", "candidate_hydrators")
            for p in (upstream / "home-mixer" / d).glob("*.rs")}
    reverse = src["home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs"]
    total = mutants = 0
    for view, text, scores, expect in (
            ("settled", phoenix, True, {"phoenix_scores", "score", "visibility_action", "video_media_id",
                                        "ancestor_has_video"}),
            ("followingView", reverse, False, {"author_blocks_viewer", "visibility_action"})):
        chunk = text[text.index("let post_selection_hydrators: Vec"):text.index("let post_selection_filters: Vec")]
        late = late_fields(code, chunk, scores)
        need(expect <= late, f"late writers not found for {view}: {late}")
        missed = exposed(model, view, late)
        need(not missed, f"{view} does not hide {missed}")
        total += len(late)
        # Regression: stop hiding one written field at a time. Each must be reported.
        # `openScore` was once missing from `settled`, and this comparison skipped it.
        start = f"def {view} (c : Cand)"
        before, after = model.split(start)
        body, rest = after.split("}", 1)
        for field in {KEPT[f] for f in late if f in KEPT}:
            weaker, n = re.subn(rf"\b{field} := (?:none|\[\]|false)", "", body)
            need(n == 1, f"{view} sets {field} {n} times")
            need(exposed(before + start + weaker + "}" + rest, view, late) == {field},
                 f"the check misses a {view} that keeps {field}")
            mutants += 1
    print(f"Wiring: 35 declared filters, 1 undeclared, impression backup unwired, "
          f"{total} late field writes covered, {mutants} weakened projections rejected.")


def check_topics(src, model):
    rust = src["home-mixer/filters/topic_ids_filter.rs"].split("#[cfg(test)]")[0]
    lean = model.split("namespace Topic\n")[1].split("end Topic")[0]
    const = dict(re.findall(r"const (\w+): i64 = (\d+);", rust))
    ours = dict(re.findall(r"abbrev (\w+) : Int :=\s*(\d+)", lean))
    need(const == ours and const, "topic constants differ")
    print(f"Topics: {len(const)} constants match. The tables are compared by running both.")
    return const


# ---------------------------------------------------------------- Lean

def check_proofs(tmp, env, model):
    names = re.findall(r"^(?:@\[simp\] )?theorem ([\w.]+)", model, re.M)
    need(not re.search(r"\b(sorry|native_decide|bv_decide|axiom|unsafe|implemented_by|extern)\b",
                       re.sub(r"--.*", "", model)), "forbidden word in the model")
    audit = tmp / "Audit.lean"
    audit.write_text("import Filters\n" + "".join(f"#print axioms XFilters.{n}\n" for n in names))
    out = run(*env, audit)
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    need(used <= ALLOWED_AXIOMS, f"axioms {used}")
    need(out.count("'XFilters.") == len(names) > 0, "missing theorem in the audit")
    return f"Lean: {len(names)} theorems, no warnings. Axioms: {sorted(used)}."


# ---------------------------------------------------------------- Rust

# Stand-ins for crates that the release uses but does not contain.
STUBS = {
    "xai_stats_receiver": """
pub struct Receiver;
impl Receiver {
    pub fn incr(&self, _: &str, _: &[(&str, &str)], _: u64) {}
    pub fn observe_vm(&self, _: &str, _: &[(&str, &str)], _: f64) {}
}
pub fn global_stats_receiver() -> Option<&'static Receiver> { None }
""",
    "tracing": "#[macro_export] macro_rules! warn { ($($t:tt)*) => { { let _ = format!($($t)*); } } }",
    "tokio": "pub mod task { pub fn block_in_place<R>(f: impl FnOnce() -> R) -> R { f() } }",
    "rustc_hash": """
pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
pub type FxHashSet<K> = std::collections::HashSet<K>;
""",
    "xai_decider": """
#[derive(Clone, Debug)] pub struct Decider(pub Vec<String>);
impl Decider { pub fn enabled(&self, k: &str) -> bool { self.0.iter().any(|x| x == k) } }
""",
    "xai_visibility_filtering": """
pub mod models {
    #[derive(Clone, Debug, PartialEq)] pub struct DropReason;
    #[derive(Clone, Debug, PartialEq)]
    pub enum Action { Allow, Interstitial, Avoid, Downrank, Drop(DropReason), Tombstone, NotEvaluated }
}
""",
    "xai_x_thrift": """
pub mod tweet_safety_label {
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub struct SafetyLabelType(pub i32);
}
pub mod content_understanding {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct NsfwConsumptionLevel(pub i32);
    impl NsfwConsumptionLevel {
        pub const SOME_CONSUMER: Self = Self(1);
        pub const HEAVY_CONSUMER: Self = Self(2);
    }
}
""",
    "xai_post_text": """
#[derive(Clone, Debug, Default, PartialEq, Eq)] pub struct TokenSequence(pub Vec<String>);
impl TokenSequence {
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn contains_keyword_sequence(&self, k: &TokenSequence) -> bool {
        k.0.iter().all(|w| self.0.contains(w))
    }
}
#[derive(Default)] pub struct TweetTokenizer;
impl TweetTokenizer {
    pub fn new() -> Self { Self }
    pub fn tokenize(&self, s: &str) -> TokenSequence {
        TokenSequence(s.split(' ').filter(|w| !w.is_empty()).map(String::from).collect())
    }
}
pub struct UserMutes(Vec<TokenSequence>);
impl UserMutes { pub fn new(k: Vec<TokenSequence>) -> Self { Self(k) } }
pub struct MatchTweetGroup(UserMutes);
impl MatchTweetGroup {
    pub fn new(m: UserMutes) -> Self { Self(m) }
    fn has(&self, w: &str) -> bool { self.0.0.iter().any(|k| k.0.iter().any(|x| x == w)) }
    // Deliberately unsound so that the prefilter branch is observable.
    pub fn ascii_prefilter_can_reject(&self) -> bool { !self.has("w1") }
    pub fn may_match_ascii_text(&self, t: &str) -> bool { t.len() % 2 == 0 }
    pub fn matches(&self, t: &TokenSequence) -> bool {
        (t.is_empty() && self.has("~")) || t.0.iter().any(|w| self.has(w))
    }
}
""",
    "xai_value_model": """
pub const VALUE_MODEL_MULTIPLICATIVE: &str = "multiplicative";
#[derive(Clone, Debug, Default)]
pub struct ValueModelWeights { pub cont_dwell_time: f64, pub video_continuation: f64 }
impl ValueModelWeights { pub fn set_multiplicative<T>(&mut self, _: T, _: f64, _: f64, _: f64) { unreachable!() } }
""",
    "xai_feature_switches": """
use std::collections::HashMap;
pub trait Value: Sized { fn read(s: &str) -> Self; }
macro_rules! values { ($($t:ty)*) => { $(impl Value for $t { fn read(s: &str) -> Self { s.parse().unwrap() } })* } }
values!(bool u32 u64 usize i32 i64 f64 String);
impl Value for Vec<String> { fn read(s: &str) -> Self { s.split(';').skip(1).map(String::from).collect() } }
impl Value for Vec<u64> { fn read(s: &str) -> Self { s.split(';').skip(1).map(|x| x.parse().unwrap()).collect() } }
pub trait Param { type Out: Value; const NAME: &'static str; fn published() -> Self::Out; }
#[macro_export] macro_rules! param {
    ($n:ident, String, $k:expr, $d:expr $(,)?) => { $crate::param!(@ $n, String, String::from($d)); };
    ($n:ident, $t:ty, $k:expr, $d:expr $(,)?) => { $crate::param!(@ $n, $t, $d); };
    (@ $n:ident, $t:ty, $d:expr) => {
        #[derive(Clone, Copy)] pub struct $n;
        impl $crate::Param for $n {
            type Out = $t; const NAME: &'static str = stringify!($n);
            fn published() -> $t { $d }
        }
    };
}
#[derive(Clone, Debug, Default)] pub struct Params(pub HashMap<String, String>);
impl Params {
    pub fn get<P: Param>(&self, _: P) -> P::Out {
        self.0.get(P::NAME).map_or_else(P::published, |s| P::Out::read(s))
    }
}
pub struct AuthorRulesEvaluator;
impl AuthorRulesEvaluator {
    pub fn get<P: Param<Out = bool>>(&self, author: u64, _: P) -> bool {
        match P::NAME {
            "AuthorZeroFavCodivertIsTreatment" => author % 2 == 1,
            "AuthorZeroFavCodivertIsControl" => author % 3 == 0,
            _ => unreachable!(),
        }
    }
}
""",
    "xai_recsys_proto": """
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BrandSafetyRiskLevel { BsrUnknown, BsrLow, BsrIas, BsrMedium, BsrHigh }
impl BrandSafetyRiskLevel { pub fn as_str_name(&self) -> &'static str { "" } }
#[derive(Clone, Debug, Default)]
pub struct AdAdjacencyControl { pub brand_safety_risk: i32, pub handles: Vec<i64>, pub keywords: Vec<String> }
impl AdAdjacencyControl {
    pub fn brand_safety_risk(&self) -> BrandSafetyRiskLevel {
        use BrandSafetyRiskLevel::*;
        [BsrUnknown, BsrLow, BsrIas, BsrMedium, BsrHigh][self.brand_safety_risk as usize]
    }
}
#[derive(Clone, Debug, Default)]
pub struct AdIndexInfo {
    pub post_id: i64, pub author_id: i64, pub impression_id: i64, pub account_id: i64,
    pub line_item_id: i64, pub campaign_id: i64, pub line_item_objective: i32,
    pub insert_position: i32, pub ad_adjacency_control: Option<AdAdjacencyControl>, pub funnel_traced: bool,
}
#[derive(Clone, Debug, Default)] pub struct Meta { pub length: u64 }
#[derive(Clone, Debug, Default)] pub struct UserActionSequence { pub metadata: Option<Meta> }
""",
    "xai_safety_label_store": """
pub mod types {
    use xai_x_thrift::tweet_safety_label::SafetyLabelType;
    pub struct Meta { pub ident: &'static str, pub label_type: SafetyLabelType }
    pub fn safety_label_metas() -> &'static [Meta] {
        &[Meta { ident: "L1", label_type: SafetyLabelType(1) },
          Meta { ident: "L2", label_type: SafetyLabelType(2) },
          Meta { ident: "L3", label_type: SafetyLabelType(3) }]
    }
}
""",
    "xai_ads_injection_proto": """
pub mod ads_injected_timeline {
    #[derive(Clone, Copy)]
    pub enum AdDropReason { ServedNeighbour, Truncated, LowRiskNeighbour, ExcludedHandle, ExcludedKeyword }
    impl From<AdDropReason> for i32 { fn from(r: AdDropReason) -> i32 { r as i32 } }
    #[derive(Clone, Debug, Default)]
    pub struct DroppedAd {
        pub tweet_id: u64, pub impression_id: u64, pub drop_reason: i32, pub blocking_tweet_id: u64,
        pub matched_user_id: u64, pub matched_keyword: String,
        pub ad_info: Option<xai_recsys_proto::AdIndexInfo>, pub surface: i32,
    }
}
""",
    "xai_home_mixer_proto": """
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub enum ServedType { @SERVED@ }
pub const SERVED: &[ServedType] = &[@SERVED_LIST@];
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BrandSafetyVerdict { Unspecified, Safe, LowRisk, MediumRisk, HighRisk }
impl BrandSafetyVerdict { pub fn as_str_name(&self) -> &'static str { "" } }
#[derive(Clone, Debug, Default)]
pub struct ScoredPost {
    pub tweet_id: u64, pub author_id: u64, pub retweeted_tweet_id: u64, pub retweeted_user_id: u64,
    pub quoted_user_id: u64, pub in_reply_to_tweet_id: u64, pub ancestors: Vec<u64>,
    pub ancestor_users: Vec<u64>, pub brand_safety_verdict: i32, pub sfa_score: Option<f64>,
    pub tweet_text: String,
}
impl ScoredPost {
    pub fn brand_safety_verdict(&self) -> BrandSafetyVerdict {
        use BrandSafetyVerdict::*;
        [Unspecified, Safe, LowRisk, MediumRisk, HighRisk][self.brand_safety_verdict as usize]
    }
}
pub mod feed_item {
    #[derive(Clone, Debug)]
    pub enum Item { Post(super::ScoredPost), Ad(xai_recsys_proto::AdIndexInfo), Prompt(u64) }
}
#[derive(Clone, Debug, Default)] pub struct FeedItem { pub position: i32, pub item: Option<feed_item::Item> }
""",
    "xai_candidate_pipeline": """
pub mod component_library { pub mod utils {
    use std::time::{Duration, SystemTime};
    // The age depends on the ID, near and away from the 48 hour limit.
    pub fn time_from_id_opt(id: u64) -> Option<SystemTime> {
        let now = SystemTime::now(); let s = Duration::from_secs;
        match id % 8 {
            7 => None, 6 => Some(now + s(3600)), 5 => Some(now - s(48 * 3600 + 60)),
            4 => Some(now - s(48 * 3600 - 60)), _ => Some(now - s(3600)),
        }
    }
    pub fn duration_since_creation_opt(id: u64) -> Option<Duration> {
        [None, Some(600), Some(3 * 86400), Some(9 * 86400)][(id % 4) as usize].map(Duration::from_secs)
    }
    pub struct BloomFilter<'a>(&'a [u64]);
    impl<'a> BloomFilter<'a> {
        pub fn from_parts(_: i32, _: f64, bits: &'a [u64]) -> Self { Self(bits) }
        pub fn may_contain(&self, id: u64) -> bool { self.0.contains(&id) }
    }
    pub mod client_utils {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum RequestContext { PullToRefresh, Launch, Signup, ForegroundTruncate, Gap, Other }
        impl RequestContext {
            pub fn parse(s: &str) -> Self {
                match s { "0" => Self::PullToRefresh, "1" => Self::Launch, "2" => Self::Signup,
                          "3" => Self::ForegroundTruncate, "4" => Self::Gap, _ => Self::Other }
            }
        }
    }
} }
pub mod filter {
    @FILTER_RESULT@
    pub trait Filter<Q, C> {
        fn enable(&self, _query: &Q) -> bool { true }
        fn filter(&self, query: &Q, candidates: Vec<C>) -> FilterResult<C>;
        fn run(&self, query: &Q, candidates: Vec<C>, _: PipelineStage) -> FilterResult<C> {
            self.filter(query, candidates)
        }
    }
    #[derive(Clone, Copy)] pub enum PipelineStage { Filter }
    struct StageStats;
    impl StageStats {
        fn begin(_: PipelineStage) -> Self { Self }
        fn record_components(&self, _: usize, _: usize) {}
        fn finish_filters(&self, _: usize, _: usize) {}
    }
    pub struct Runner;
    impl Runner { pub @RUN_FILTERS@ }
}
""",
}
STUB_ORDER = [["xai_stats_receiver", "tracing", "tokio", "rustc_hash", "xai_decider",
               "xai_visibility_filtering", "xai_x_thrift", "xai_post_text", "xai_value_model",
               "xai_feature_switches", "xai_recsys_proto", "xai_candidate_pipeline"],
              ["xai_safety_label_store", "xai_ads_injection_proto", "xai_home_mixer_proto"]]

RUST_MAIN = r"""
#![allow(dead_code, unused_imports, unused_variables)]
mod filters;
#[path = "filters/popular_topics_author_dedup_filter.rs"] mod orphan;
mod params;
mod ads { pub mod util; pub mod drops; }
mod util { pub mod video_carousel; pub mod conversation_grouping;
    pub mod candidates_util { use crate::models::candidate::PostCandidate; @RELATED@ }
    pub mod video_carousel_ctr_model {
        #[derive(Debug)] pub struct CtrModel;
        impl CtrModel { pub fn score(&self, _: f64, _: Option<&[f32]>) -> f64 { unreachable!() } }
    }
}
mod candidate_hydrators { pub mod phoenix_reply_ancestors_hydrator {
    use crate::models::candidate::PostCandidate; use xai_home_mixer_proto as pb; @PHOENIX_HOME@ } }
mod sources { pub mod sid_source {
    pub fn sid_source_enabled(q: &crate::models::query::ScoredPostsQuery) -> bool { q.sid } } }
mod scorers {
    pub mod phoenix_scorer { @KILL_SWITCH@ }
    pub mod value_model {
        use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
        use xai_value_model::ValueModelWeights;
        pub fn weights_for(_: &ScoredPostsQuery) -> ValueModelWeights { unreachable!() }
        pub fn weighted_score(_: &ScoredPostsQuery, _: &ValueModelWeights, _: &PostCandidate) -> f64 { unreachable!() }
    }
}
mod models {
    pub mod brand_safety { @VERDICT@ }
    pub mod candidate_features { @EXPERIMENT@ }
    pub mod user_features { #[derive(Clone, Debug, Default)] pub struct UserFeatures { @USER_FEATURES@ } }
    pub mod candidate {
        use std::{collections::HashMap, sync::Arc};
        use crate::models::brand_safety::BrandSafetyVerdict;
        use xai_home_mixer_proto as pb; use xai_visibility_filtering::models as vf;
        #[derive(Clone, Debug, Default)] pub struct PhoenixScores {
            pub video_open_score: Option<f64>, pub vqv_score: Option<f64>, pub dwell_time: Option<f64>,
            pub home_video_continuation_secs: Option<f64>, pub not_interested_score: Option<f64> }
        #[derive(Clone, Debug, Default)] pub struct PostEngagementCounts { @COUNTS@ }
        #[derive(Clone, Debug)] pub struct RetrievalSource { pub served_type: pb::ServedType }
        #[derive(Clone, Debug)] pub struct SafetyLabelInfo {
            pub label_type: xai_x_thrift::tweet_safety_label::SafetyLabelType }
        #[derive(Clone, Debug, Default)] pub struct PostCandidate { @CANDIDATE@ }
        pub trait CandidateHelpers {
            fn get_original_tweet_id(&self) -> u64;
            fn get_original_author_id(&self) -> u64;
            fn semantic_id_prefix(&self, levels: usize) -> Option<&[i32]>;
        }
        impl CandidateHelpers for PostCandidate { @HELPERS@ }
    }
    pub mod query {
        use std::{collections::{HashMap, HashSet}, sync::{Arc, OnceLock}};
        use crate::{ads::drops::AdDrops, models::{candidate::PostCandidate, user_features::UserFeatures}};
        use xai_decider::Decider; use xai_feature_switches::Params;
        use xai_x_thrift::content_understanding::NsfwConsumptionLevel;
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)] @REQUEST_TYPE@
        #[derive(Clone, Debug, Default)] @BLOOM_ENTRY@
        #[derive(Clone, Debug, Default)] pub struct ScoredPostsQuery { @QUERY@
            pub video_carousel_ctr_model: Arc<OnceLock<Arc<crate::util::video_carousel_ctr_model::CtrModel>>>,
            pub sid: bool }
        impl ScoredPostsQuery { @QUERY_FNS@ }
    }
}
use std::{collections::HashMap, sync::Arc, time::Duration, fmt::Write};
use filters::{@FILTER_USES@};
use models::{brand_safety::BrandSafetyVerdict, candidate::*, query::*};
use xai_candidate_pipeline::filter::{Filter, FilterResult, PipelineStage, Runner};
use xai_home_mixer_proto::{self as pb, feed_item::Item, FeedItem, ScoredPost};
use xai_recsys_proto::{AdAdjacencyControl, AdIndexInfo, Meta, UserActionSequence};
use xai_visibility_filtering::models::{Action, DropReason};
use xai_x_thrift::{content_understanding::NsfwConsumptionLevel, tweet_safety_label::SafetyLabelType};

struct Row<'a>(HashMap<&'a str, &'a str>);
impl<'a> Row<'a> {
    fn new(line: &'a str) -> Self { Self(line.split('\t').skip(1).map(|f| f.split_once('=').unwrap()).collect()) }
    fn has(&self, k: &str) -> bool { self.0.contains_key(k) }
    fn text(&self, k: &str) -> Option<String> { self.0.get(k).map(|s| s.to_string()) }
    fn get<T: std::str::FromStr>(&self, k: &str) -> Option<T> {
        self.0.get(k).map(|s| s.parse().ok().unwrap_or_else(|| panic!("{k}={s}")))
    }
    fn or<T: std::str::FromStr + Default>(&self, k: &str) -> T { self.get(k).unwrap_or_default() }
    fn words(&self, k: &str) -> Option<Vec<String>> {
        self.0.get(k).map(|s| s.split(';').skip(1).map(String::from).collect())
    }
    fn many<T: std::str::FromStr>(&self, k: &str) -> Option<Vec<T>> {
        self.words(k).map(|v| v.iter().map(|s| s.parse().ok().unwrap()).collect())
    }
    fn list<T: std::str::FromStr>(&self, k: &str) -> Vec<T> { self.many(k).unwrap_or_default() }
}
fn served(i: usize) -> pb::ServedType { pb::SERVED[i] }
fn tag(text: &str) -> &str { text.split(' ').next().unwrap() }

fn candidate(r: &Row) -> PostCandidate {
    let id: u64 = r.or("id");
    let mut basis = vec![0f32; 2];
    basis[(id / 3 % 2) as usize] = 2.0;
    PostCandidate {
        tweet_id: id, author_id: r.or("author"), tweet_text: r.text("text").unwrap(),
        in_reply_to_tweet_id: r.get("replyTo"), retweeted_tweet_id: r.get("retweetOf"),
        retweeted_user_id: r.get("retweetUser"), quoted_tweet_id: r.get("quoted"),
        quoted_user_id: r.get("quotedUser"), quoted_tweet_text: r.text("quotedText"),
        ancestor_texts: r.words("ancestorTexts").unwrap_or_default().into_iter().enumerate()
            .map(|(i, t)| (i as u64, t)).collect(),
        served_type: r.get("served").map(served),
        retrieval_sources: r.list("sources").into_iter()
            .map(|i| RetrievalSource { served_type: served(i) }).collect(),
        in_network: r.get("inNetwork"), ancestors: r.list("ancestors"),
        ancestor_users: r.list("ancestorUsers"), conversation_id: r.get("conversation"),
        ancestor_has_video: r.get("ancestorVideo"), min_video_duration_ms: r.get("minVideoMs"),
        quoted_max_video_duration_ms: r.get("quotedMaxVideoMs"), score: r.get("score"),
        visibility_action: r.get("visibility").map(|i: usize| [Action::NotEvaluated, Action::Allow,
            Action::Drop(DropReason), Action::Interstitial, Action::Downrank, Action::Tombstone,
            Action::Avoid][i].clone()),
        drop_ancillary_posts: r.get("dropAncillary"), subscription_author_id: r.get("subscription"),
        author_blocks_viewer: r.get("authorBlocksViewer"),
        quoted_author_blocks_viewer: r.get("quotedBlocksViewer"),
        filtered_topic_ids: r.many("topics"), unfiltered_topic_ids: r.many("rawTopics"),
        fav_count: r.get("favs"), reply_count: r.get("replies"), repost_count: r.get("reposts"),
        quote_count: r.get("quotes"), view_count: r.get("views"),
        post_engagement_counts: r.get("reports").map(|n| Arc::new(PostEngagementCounts {
            report_count: n, not_interested_count: r.or("notInterested") })),
        nsfw_author: r.get("nsfwAuthor"), soft_nsfw: r.get("softNsfw"),
        video_carousel_extra: r.or("carouselExtra"), has_video: r.get("hasVideo"),
        media_count: r.get("mediaCount"),
        phoenix_scores: PhoenixScores { video_open_score: r.get("openScore"), ..Default::default() },
        video_aspect_ratio: r.get("aspect"), video_media_id: r.get("mediaId"),
        video_md5_hashes: r.words("md5"), semantic_ids: r.many("semanticIds"),
        brand_safety_verdict: r.get("brand").map(|i: usize| [BrandSafetyVerdict::Safe,
            BrandSafetyVerdict::LowRisk, BrandSafetyVerdict::MediumRisk, BrandSafetyVerdict::HighRisk,
            BrandSafetyVerdict::Unspecified][i]),
        safety_labels: r.list("labels").into_iter()
            .map(|n| SafetyLabelInfo { label_type: SafetyLabelType(n) }).collect(),
        video_embedding: (id % 3 != 0).then_some(basis),
        ..Default::default()
    }
}
fn feed(r: &Row) -> FeedItem {
    let item = match r.0["kind"] {
        "post" => Some(Item::Post(ScoredPost {
            tweet_id: r.or("id"), author_id: r.or("author"), retweeted_tweet_id: r.or("retweetOf"),
            retweeted_user_id: r.or("retweetUser"), quoted_user_id: r.or("quotedUser"),
            in_reply_to_tweet_id: r.or("replyTo"), ancestors: r.list("ancestors"),
            ancestor_users: r.list("ancestorUsers"), brand_safety_verdict: r.or::<i32>("verdict") + 1,
            sfa_score: r.get("sfa"), tweet_text: r.text("text").unwrap() })),
        "ad" => Some(Item::Ad(AdIndexInfo { post_id: r.or("postId"), author_id: r.or("author"),
            ad_adjacency_control: r.has("risk").then(|| AdAdjacencyControl {
                brand_safety_risk: r.or("risk"), handles: r.list("handles"),
                keywords: r.words("keywords").unwrap_or_default() }), ..Default::default() })),
        _ => (r.or::<u64>("n") > 0).then(|| Item::Prompt(r.or("n"))),
    };
    FeedItem { position: 0, item }
}
fn query(r: &Row) -> ScoredPostsQuery {
    let bloom = |k: &str| r.text(k).unwrap_or_default().split('|').skip(1)
        .map(|s| ImpressionBloomFilterEntry { bloom_filter: s.split(';').skip(1)
            .map(|x| x.parse().unwrap()).collect(), size_cap: 1, false_positive_rate: 0.1 }).collect();
    let mut q = ScoredPostsQuery {
        user_id: r.or("user"),
        request_type: [RequestType::ForYou, RequestType::RankedFollowing, RequestType::Following,
            RequestType::ScoredPosts, RequestType::PhoenixScores][r.or::<usize>("requestType")],
        is_bottom_request: r.or("isBottom"), request_context: r.text("context").unwrap_or("9".into()),
        served_ids: r.list("servedIds"), seen_ids: r.list("seenIds"), impressed_post_ids: r.list("impressed"),
        bloom_filter_entries: bloom("ownBloom"), cross_account_bloom_filter_entries: bloom("crossBloom"),
        topic_ids: r.list("topics"), excluded_topic_ids: r.list("excludedTopics"),
        exclude_videos: r.or("excludeVideos"), has_cached_posts: r.or("hasCached"),
        scoring_sequence: r.or::<bool>("hasSequence").then(|| UserActionSequence {
            metadata: r.get("sequenceLength").map(|length| Meta { length }) }),
        decider: r.get::<bool>("rankerKilled").map(|k| xai_decider::Decider(if k {
            vec!["disable_home_mixer_phoenix_ranker".into()] } else { vec![] })),
        resurrection_time_ms: r.get("resurrection"), request_time_ms: r.or("requestTimeMs"),
        viewer_nsfw_consumption: r.get("nsfwLevel").map(|n: i32| NsfwConsumptionLevel(n + 1)),
        push_to_home_post_id: r.get("pushToHome"), video_carousel_eligible: r.or("carouselEligible"),
        video_carousel_hidden: r.or("carouselHidden"),
        seen_carousel_video_ids: r.list("seenVideos").into_iter().collect(), sid: r.or("sid"),
        ..Default::default()
    };
    q.user_features.blocked_user_ids = r.list("blocked");
    q.user_features.muted_user_ids = r.list("muted");
    q.user_features.subscribed_user_ids = r.list("subscribed");
    q.user_features.followed_user_ids = r.list("followed");
    q.user_features.muted_keywords = r.words("mutedKeywords").unwrap_or_default();
    for (k, v) in &r.0 { if let Some(name) = k.strip_prefix("p.") { q.params.0.insert(name.into(), v.to_string()); } }
    q
}
type Post = Box<dyn Filter<ScoredPostsQuery, PostCandidate>>;
type Feed = Box<dyn Filter<ScoredPostsQuery, FeedItem>>;
fn post_filter(name: &str) -> Option<Post> { Some(match name { @POST_FILTERS@ _ => return None }) }
fn feed_filter(name: &str) -> Option<Feed> { Some(match name { @FEED_FILTERS@ _ => return None }) }
fn show_post(c: &PostCandidate) -> String {
    let mut s = tag(&c.tweet_text).to_string();
    for r in &c.retrieval_sources { write!(s, ".{}", pb::SERVED.iter().position(|t| *t == r.served_type).unwrap()).unwrap(); }
    s
}
fn show_item(i: &FeedItem) -> String {
    match &i.item {
        Some(Item::Post(p)) => tag(&p.tweet_text).to_string(),
        Some(Item::Ad(a)) => format!("a{}", a.post_id),
        Some(Item::Prompt(n)) => format!("o{n}"),
        None => "o0".into(),
    }
}
fn join(v: Vec<String>) -> String { v.join(" ") }
fn main() {
    let data = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let mut out = String::new();
    for case in data.split_terminator("\n\n") {
        let lines: Vec<&str> = case.lines().collect();
        let names: Vec<&str> = lines[0].split('\t').skip(1).collect();
        let q = query(&Row::new(lines[1]));
        let rows = lines[2..].iter().map(|l| Row::new(l));
        if lines[0].starts_with("post") {
            let fs: Vec<Post> = names.iter().map(|n| post_filter(n).expect(n)).collect();
            let on: String = fs.iter().map(|f| if f.enable(&q) { '1' } else { '0' }).collect();
            let (kept, gone) = Runner.run_filters(&q, rows.map(|r| candidate(&r)).collect(), &fs, PipelineStage::Filter);
            let shelf = q.video_carousel.get().map_or("-".into(), |v| join(v.iter().map(|c| tag(&c.tweet_text).to_string()).collect()));
            writeln!(out, "{on}|{}|{}|{shelf}", join(kept.iter().map(show_post).collect()), join(gone.iter().map(show_post).collect())).unwrap();
        } else {
            let fs: Vec<Feed> = names.iter().map(|n| feed_filter(n).expect(n)).collect();
            let on: String = fs.iter().map(|f| if f.enable(&q) { '1' } else { '0' }).collect();
            let (kept, gone) = Runner.run_filters(&q, rows.map(|r| feed(&r)).collect(), &fs, PipelineStage::Filter);
            writeln!(out, "{on}|{}|{}|-", join(kept.iter().map(show_item).collect()), join(gone.iter().map(show_item).collect())).unwrap();
        }
    }
    print!("{out}");
}
"""


def filter_types(src):
    """Struct name -> (module, item type) for every filter file."""
    found = {}
    for path, text in src.items():
        if path.startswith("home-mixer/filters/") and not path.endswith("mod.rs"):
            m = re.search(r"impl Filter<ScoredPostsQuery, (\w+)> for (\w+)", text)
            found[m[2]] = (Path(path).stem, m[1])
    return found


def build_rust(tmp, src):
    crate = tmp / "crate"
    libs = tmp / "libs"
    crate.mkdir()
    libs.mkdir()
    # Copied without edits.
    for path, text in src.items():
        rel = path.removeprefix("home-mixer/")
        if rel.startswith(("filters/", "params/")) or rel in (
                "ads/util.rs", "ads/drops.rs", "util/video_carousel.rs", "util/conversation_grouping.rs"):
            target = crate / rel
            target.parent.mkdir(exist_ok=True)
            target.write_text(text)

    runner = src["candidate-pipeline/candidate_pipeline.rs"]
    result = src["candidate-pipeline/filter.rs"]
    run_filters = item(runner, "fn run_filters(").replace("fn run_filters(", "fn run_filters<Q, C>(", 1)
    stubs = dict(STUBS)
    stubs["xai_home_mixer_proto"] = stubs["xai_home_mixer_proto"].replace(
        "@SERVED@", ", ".join(SERVED)).replace("@SERVED_LIST@", ", ".join("ServedType::" + s for s in SERVED))
    stubs["xai_candidate_pipeline"] = stubs["xai_candidate_pipeline"].replace(
        "@FILTER_RESULT@", result[result.index("pub struct FilterResult"):result.index("pub trait Filter")]
    ).replace("@RUN_FILTERS@", run_filters)

    def compile_stub(name):
        (libs / f"{name}.rs").write_text(stubs[name])
        run("rustc", "--edition=2024", "-Awarnings", "--crate-type=rlib", f"--crate-name={name}",
            "-L", libs, "--out-dir", libs, *(a for n in STUB_ORDER[0] if name in STUB_ORDER[1]
            for a in ("--extern", f"{n}={libs}/lib{n}.rlib")), libs / f"{name}.rs")
    with ThreadPoolExecutor(6) as pool:
        for group in STUB_ORDER:
            list(pool.map(compile_stub, group))

    cand = src["home-mixer/models/candidate.rs"]
    query = src["home-mixer/models/query.rs"]
    helpers = cand[cand.index("impl CandidateHelpers for PostCandidate"):]
    features = src["home-mixer/models/candidate_features.rs"]
    safety = src["home-mixer/models/brand_safety.rs"]
    fields = lambda d: "\n".join(f"pub {k}: {v}," for k, v in d.items())
    kinds = filter_types(src)
    special = {
        "AgeFilter": "AgeFilter::new(Duration::from_secs(params::MAX_POST_AGE))",
        "ZeroFavCodivertFilter": "ZeroFavCodivertFilter { author_rules: Arc::new(xai_feature_switches::AuthorRulesEvaluator) }",
        "ViewerMutedKeywordFilter": "ViewerMutedKeywordFilter::new()",
        "FollowingViewerMutedKeywordFilter": "FollowingViewerMutedKeywordFilter::new()",
        "PopularTopicsAuthorDedupFilter": "orphan::PopularTopicsAuthorDedupFilter",
    }
    arms = lambda kind: " ".join(f'"{n}" => Box::new({special.get(n, n)}),'
                                 for n, (_, t) in kinds.items() if t == kind)
    parts = {
        "RELATED": item(src["home-mixer/util/candidates_util.rs"], "pub fn related_post_ids_iter("),
        "PHOENIX_HOME": item(src["home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs"],
                             "pub fn is_phoenix_home_retrieval("),
        "KILL_SWITCH": re.search(r"pub const PHOENIX_RANKER_KILL_SWITCH_DECIDER: .*?;",
                                 src["home-mixer/scorers/phoenix_scorer.rs"], re.S)[0],
        "VERDICT": "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)] #[repr(i32)] "
                   + item(safety, "pub enum BrandSafetyVerdict"),
        "EXPERIMENT": "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)] "
                      + item(features, "pub enum TopicFilteringExperiment")
                      + "\nimpl TopicFilteringExperiment { "
                      + item(features[features.index("impl TopicFilteringExperiment"):], "pub fn parse(") + " }",
        "USER_FEATURES": fields(struct_fields(src["home-mixer/models/user_features.rs"], "UserFeatures",
            ["muted_keywords", "blocked_user_ids", "muted_user_ids", "followed_user_ids", "subscribed_user_ids"])),
        "COUNTS": fields(struct_fields(cand, "PostEngagementCounts", ["not_interested_count", "report_count"])),
        "CANDIDATE": fields(struct_fields(cand, "PostCandidate", [*CAND, *CAND_EXTRA])),
        "HELPERS": "\n".join(item(helpers, f"fn {f}(") for f in (
            "get_original_tweet_id", "get_original_author_id", "semantic_id_prefix")),
        "REQUEST_TYPE": item(query, "pub enum RequestType"),
        "BLOOM_ENTRY": item(query, "pub struct ImpressionBloomFilterEntry"),
        "QUERY": fields(struct_fields(query, "ScoredPostsQuery", QUERY)),
        "QUERY_FNS": "\n".join(item(query, f"pub fn {f}(") for f in (
            "is_topic_request", "is_bulk_topic_request", "has_excluded_topics")),
        "FILTER_USES": ", ".join(f"{m}::{n}" for n, (m, _) in kinds.items() if "orphan" not in special.get(n, "")),
        "POST_FILTERS": arms("PostCandidate"), "FEED_FILTERS": arms("FeedItem"),
    }
    text = RUST_MAIN
    for key, value in parts.items():
        text = text.replace(f"@{key}@", value)
    need(not re.search(r"@[A-Z_]+@", text), "unfilled template")
    (crate / "main.rs").write_text(text)
    binary = tmp / "filters"
    run("rustc", "--edition=2024", "-Awarnings", "-L", libs, *(a for n in stubs for a in
        ("--extern", f"{n}={libs}/lib{n}.rlib")), crate / "main.rs", "-o", binary)
    return binary


# ---------------------------------------------------------------- Lean runner

LEAN_MAIN = r"""
namespace XFilters.Run
abbrev Row := List (String × String)
def row (line : String) : Row := ((line.splitOn "\t").drop 1).map fun f =>
  match f.splitOn "=" with
  | k :: v => (k, String.intercalate "=" v)
  | [] => ("", "")
def words? (r : Row) (k : String) : Option (List String) := (r.lookup k).map fun s => (s.splitOn ";").drop 1
def words (r : Row) (k : String) := (words? r k).getD []
def int? (r : Row) (k : String) : Option Int := (r.lookup k).map String.toInt!
def nat? (r : Row) (k : String) : Option Nat := (r.lookup k).map String.toNat!
def id? (r : Row) (k : String) : Option UInt64 := (nat? r k).map UInt64.ofNat
def bool? (r : Row) (k : String) : Option Bool := (r.lookup k).map (· == "true")
def ids (r : Row) (k : String) : List UInt64 := (words r k).map (UInt64.ofNat ·.toNat!)
def signed (r : Row) (k : String) : List Int64 := (words r k).map (Int64.ofInt ·.toInt!)
def ints? (r : Row) (k : String) : Option (List Int) := (words? r k).map (·.map String.toInt!)
def is (r : Row) (k : String) : Bool := (bool? r k).getD false

def decimal (s : String) : Option F64 :=
  if s == "nan" then some .nan else if s == "inf" then some .pinf else if s == "-inf" then some .ninf else
    let neg := s.startsWith "-"
    let digits := (s.dropWhile (· == '-')).toString
    match digits.splitOn "." with
    | [a] => a.toNat?.map fun n => .fin (if neg then -(n : Rat) else n)
    | [a, b] => match a.toNat?, b.toNat? with
      | some x, some y => let v := (x : Rat) + (y : Rat) / (10 ^ b.length : Nat)
                          some (.fin (if neg then -v else v))
      | _, _ => none
    | _ => none
def real? (r : Row) (k : String) : Option F64 := (r.lookup k).bind decimal

instance : Inhabited Served := ⟨.inNetwork⟩
instance : Inhabited Action := ⟨.allow⟩
def servedTypes : List Served := [@SERVED@]
def servedAt (s : String) : Served := servedTypes[s.toNat!]!
def pick [Inhabited α] (xs : List α) (r : Row) (k : String) : Option α := (nat? r k).map (xs[·]!)
instance : Inhabited Verdict := ⟨.safe⟩
instance : Inhabited RequestType := ⟨.forYou⟩
instance : Inhabited ReqCtx := ⟨.other⟩
instance : Inhabited NsfwLevel := ⟨.other⟩
instance : Inhabited Risk := ⟨.unknown⟩

def cand (r : Row) : Cand where
  id := (id? r "id").get!
  author := (id? r "author").getD 0
  text := (r.lookup "text").get!
  replyTo := id? r "replyTo"
  retweetOf := id? r "retweetOf"
  retweetUser := id? r "retweetUser"
  quoted := id? r "quoted"
  quotedUser := id? r "quotedUser"
  quotedText := r.lookup "quotedText"
  ancestorTexts := words r "ancestorTexts"
  served := (r.lookup "served").map servedAt
  sources := (words r "sources").map servedAt
  inNetwork := bool? r "inNetwork"
  ancestors := ids r "ancestors"
  ancestorUsers := ids r "ancestorUsers"
  conversation := id? r "conversation"
  ancestorVideo := bool? r "ancestorVideo"
  minVideoMs := int? r "minVideoMs"
  quotedMaxVideoMs := int? r "quotedMaxVideoMs"
  score := real? r "score"
  visibility := pick [.notEvaluated, .allow, .drop, .interstitial, .downrank, .tombstone, .avoid] r "visibility"
  dropAncillary := bool? r "dropAncillary"
  subscription := id? r "subscription"
  authorBlocksViewer := bool? r "authorBlocksViewer"
  quotedBlocksViewer := bool? r "quotedBlocksViewer"
  topics := ints? r "topics"
  rawTopics := ints? r "rawTopics"
  favs := int? r "favs"
  replies := int? r "replies"
  reposts := int? r "reposts"
  quotes := int? r "quotes"
  views := nat? r "views"
  reports := nat? r "reports"
  notInterested := nat? r "notInterested"
  nsfwAuthor := bool? r "nsfwAuthor"
  softNsfw := bool? r "softNsfw"
  carouselExtra := is r "carouselExtra"
  hasVideo := bool? r "hasVideo"
  mediaCount := int? r "mediaCount"
  openScore := real? r "openScore"
  aspect := real? r "aspect"
  mediaId := id? r "mediaId"
  md5 := words? r "md5"
  semanticIds := ints? r "semanticIds"
  brand := (r.lookup "brand").bind fun s => ([some .safe, some .low, some .medium, some .high, some .safe] : List (Option Verdict))[s.toNat!]!
  labels := (words r "labels").map String.toNat!

def feedItem (r : Row) : Item :=
  match r.lookup "kind" with
  | some "post" => .post {
      id := (id? r "id").get!, author := (id? r "author").getD 0, retweetOf := (id? r "retweetOf").getD 0
      retweetUser := (id? r "retweetUser").getD 0, quotedUser := (id? r "quotedUser").getD 0
      replyTo := (id? r "replyTo").getD 0, ancestors := ids r "ancestors", ancestorUsers := ids r "ancestorUsers"
      verdict := (pick [.safe, .low, .medium, .high] r "verdict").getD .safe
      sfa := real? r "sfa", text := (r.lookup "text").get! }
  | some "ad" => .ad {
      postId := Int64.ofInt (int? r "postId").get!, author := Int64.ofInt ((int? r "author").getD 0)
      risk := (pick [.unknown, .low, .ias, .medium, .high] r "risk").getD .unknown
      handles := signed r "handles", keywords := words r "keywords" }
  | _ => .other ((nat? r "n").getD 0)

def tokens (s : String) : List String := (s.splitOn " ").filter (· != "")
def hour : Nat := secs 3600
def divide : F64 → F64 → F64
  | .fin a, .fin b => if b ≠ 0 then .fin (a / b) else if a = 0 then .nan else if a > 0 then .pinf else .ninf
  | _, _ => .nan

-- The same stand-ins as the Rust side.
def ext (r : Row) (labels : List String) : Ext where
  now := 100 * hour
  created i := match i % 8 with
    | 7 => none
    | 6 => some (101 * hour)
    | 5 => some (52 * hour - secs 60)
    | 4 => some (52 * hour + secs 60)
    | _ => some (99 * hour)
  accountAge u := match u % 4 with
    | 0 => none | 1 => some (secs 600) | 2 => some (secs (3 * 86400)) | _ => some (secs (9 * 86400))
  usePrefilter ks := !ks.any (tokens · |>.contains "w1")
  mayMatch _ t := t.length % 2 == 0
  mutes ks t := let has w := ks.any (tokens · |>.contains w)
    ((tokens t).isEmpty && has "~") || (tokens t).any has
  authorTreatment u := u % 2 == 1
  div := divide
  parseF64 := decimal
  rankVideos vs := vs.mergeSort fun a b => !F64.lt (a.openScore.getD (.fin 0)) (b.openScore.getD (.fin 0))
  embeds c := c.id % 3 != 0
  similar a b := a.id / 3 % 2 == b.id / 3 % 2
  adKeyword a p := a.keywords.any fun k => !(tokens k).isEmpty && (tokens k).all (tokens p.text).contains
  sidEnabled := is r "sid"
  excludedLabels := [1, 2, 3].filter fun n => labels.contains s!"L{n}"

def params (r : Row) : Params where
@PARAMS@

def query (r : Row) : Query where
  user := (id? r "user").getD 0
  requestType := (pick [.forYou, .rankedFollowing, .following, .scoredPosts, .phoenixScores] r "requestType").getD .forYou
  isBottom := is r "isBottom"
  context := (pick [.pullToRefresh, .launch, .signup, .foregroundTruncate, .gap, .other] r "context").getD .other
  servedIds := ids r "servedIds"
  seenIds := ids r "seenIds"
  impressed := ids r "impressed"
  ownBloom := blooms "ownBloom"
  crossBloom := blooms "crossBloom"
  blocked := signed r "blocked"
  muted := signed r "muted"
  subscribed := signed r "subscribed"
  followed := signed r "followed"
  mutedKeywords := words r "mutedKeywords"
  topics := (ints? r "topics").getD []
  excludedTopics := (ints? r "excludedTopics").getD []
  excludeVideos := is r "excludeVideos"
  hasCached := is r "hasCached"
  hasSequence := is r "hasSequence"
  sequenceLength := if is r "hasSequence" then nat? r "sequenceLength" else none
  rankerKilled := is r "rankerKilled"
  resurrection := int? r "resurrection"
  requestTimeMs := (int? r "requestTimeMs").getD 0
  nsfwLevel := pick [.some, .heavy, .other] r "nsfwLevel"
  pushToHome := id? r "pushToHome"
  carouselEligible := is r "carouselEligible"
  carouselHidden := is r "carouselHidden"
  seenVideos := ids r "seenVideos"
  p := params r
  x := ext r (words r "p.VideoCarouselExcludedSafetyLabels")
where blooms (k : String) := (((r.lookup k).getD "").splitOn "|").drop 1 |>.map fun s =>
  (((s.splitOn ";").drop 1).map (UInt64.ofNat ·.toNat!)).contains

def postFilters : List PostFilter := phoenixPre ++ phoenixPost ++ reverseChronPre ++
  [resultSizeFilter, popularTopicsAuthorDedupFilter]
def feedFilters : List FeedFilter := forYouPre ++ forYouPost ++ [invalidConversationModuleFilter]
def named (fs : List (Filter Q C)) (n : String) : Filter Q C :=
  (fs.find? (·.name == n)).getD {name := n, enable := fun _ => false, run := fun _ _ => ([], [])}

def tag (s : String) : String := (s.splitOn " ").head!
def showPost (c : Cand) : String :=
  tag c.text ++ String.join (c.sources.map fun s => s!".{servedTypes.idxOf s}")
def showItem : Item → String
  | .post p => tag p.text
  | .ad a => s!"a{a.postId.toInt}"
  | .other n => s!"o{n}"
def join := String.intercalate " "
def line (fs : List (Filter Query C)) (q : Query) (xs : List C) (sh : C → String) (shelf : String) : String :=
  let r := runFilters fs q xs
  let on := String.ofList (fs.map fun f => if f.enable q then '1' else '0')
  s!"{on}|{join (r.1.map sh)}|{join (r.2.map sh)}|{shelf}"

def orders : List (String × List String) := [
  ("phoenixPre", phoenixPre.map (·.name)), ("phoenixPost", phoenixPost.map (·.name)),
  ("forYouPre", forYouPre.map (·.name)), ("forYouPost", forYouPost.map (·.name)),
  ("rankedFollowingPre", rankedFollowingPre.map (·.name)),
  ("rankedFollowingPost", rankedFollowingPost.map (·.name)),
  ("followingPre", followingPre.map (·.name)), ("followingPost", followingPost.map (·.name)),
  ("reverseChronPre", reverseChronPre.map (·.name)), ("reverseChronPost", reverseChronPost.map (·.name)),
  ("phoenixScoresPre", phoenixScoresPre.map (·.name)), ("phoenixScoresPost", phoenixScoresPost.map (·.name))]
end XFilters.Run

open XFilters XFilters.Run in
def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  if args.length = 0 then
    for (k, v) in orders do IO.println s!"{k} {join v}"
    return
  for case in (← IO.FS.readFile args.head!).splitOn "\n\n" do
    let lines := (case.splitOn "\n").filter (· != "")
    if lines.length < 2 then continue
    let names := (lines[0]!.splitOn "\t").drop 1
    let q := query (row lines[1]!)
    let rows := (lines.drop 2).map row
    if lines[0]!.startsWith "post" then
      let fs := names.map (named postFilters)
      let xs := rows.map cand
      let before := fs.takeWhile (·.name != "VideoCarouselFilter")
      let shelf := if names.contains "VideoCarouselFilter" && carouselEnabled q then
        join ((carousel q (survivors before q xs)).map (tag ·.text)) else "-"
      out.putStrLn (line fs q xs showPost shelf)
    else out.putStrLn (line (names.map (named feedFilters)) q (rows.map feedItem) showItem "-")
"""


def lean_program(tmp, model):
    body = model.split("structure Params where\n")[1].split("\n\n")[0]
    readers = {"Bool": 'bool? r {k}', "Nat": 'nat? r {k}', "String": 'r.lookup {k}',
               "List String": 'words? r {k}', "F64": 'real? r {k}'}
    lines = []
    for name, kind in re.findall(r"^  (\w+) : ([\w ]+?) :=", body, re.M):
        key = f'"p.{name[0].upper()}{name[1:]}"'
        lines.append(f"  {name} := ({readers[kind].format(k=key)}).getD ({{}} : Params).{name}")
    need(len(lines) == 36, f"{len(lines)} parameters")
    path = tmp / "Runner.lean"
    path.write_text("import Filters\n" + LEAN_MAIN.replace("@PARAMS@", "\n".join(lines)).replace(
        "@SERVED@", ", ".join(re.findall(r"\(.*?\)|\.\w+", LEAN_SERVED))))
    return path, [re.search(r'"p\.(\w+)"', l)[1] for l in lines]


# ---------------------------------------------------------------- random cases

class Cases:
    def __init__(self, src, topics, names):
        self.r = random.Random(SEED)
        self.kinds = filter_types(src)
        self.topics = [int(v) for v in topics.values()]
        self.names = names

    def chance(self, p):
        return self.r.random() < p

    def many(self, pool, most, least=0):
        return "".join(f";{self.r.choice(pool)}" for _ in range(self.r.randint(least, most)))

    IDS = [*range(1, 14), 2**63 + 1, 2**64 - 8]
    USERS = [1, 2, 3, 4, 5, 2**63 + 2, 2**64 - 1]
    WORDS = ["w1", "w2", "w3", "w4"]

    def text(self, tag=None):
        body = " ".join(self.r.choice(self.WORDS) for _ in range(self.r.randint(0, 2)))
        return f"{tag} {body}" if tag else body

    def signed(self, u):
        return u - 2**64 if u >= 2**63 else u

    def params(self, focus):
        out = {}
        flip = 0.6 if focus else 0.35
        for name in self.names:
            if not self.chance(flip):
                continue
            if name == "PhoenixScoresResultSize":
                v = self.r.randint(0, 12)
            elif name.endswith("Percent"):
                v = self.r.choice([0, 5, 40, 100, 150])
            elif name.endswith("Conditions"):
                spec = lambda: ":".join([self.r.choice(["fav", "reply", "repost", " quote", "engagement", "view",
                    "report", "not_interested", "like"]), self.r.choice(["count", "ratio", "per_view", "per_fav ", "x"]),
                    self.r.choice([">=", ">", "<=", "<", "="]), self.r.choice(["0.25", "1", "3", "-1", "nan", "inf", "x"])]
                    + (["9"] if self.chance(0.05) else []))
                v = "".join(";" + spec() for _ in range(self.r.randint(0, 3)))
            elif name.endswith("Metric"):
                v = self.r.choice(["fav", "view", "engagement", "report", "bogus"])
            elif name == "NewUserMinEngagementThreshold":
                v = self.r.choice(["0.004", "0.5", "2", "nan", "inf"])
            elif name.endswith("AccountAgeSecs") or name.endswith("ResurrectionAgeSecs"):
                v = self.r.choice([0, 600, 601, 604800, 1000000])
            elif name.endswith("SeqLength"):
                v = self.r.choice([0, 5, 100])
            elif name == "CrossAccountSeenInNetworkExemption":
                v = self.r.choice(["all", "original_posts", "none", "All"])
            elif name == "VideoCarouselPosition":
                v = self.r.randint(0, 6)
            elif name == "VideoCarouselSemanticIdDedupeLevels":
                v = self.r.randint(0, 3)
            else:
                v = self.r.choice(["true", "false"])
            out["p." + name] = v
        if self.chance(0.3):
            out["p.VideoCarouselExcludedSafetyLabels"] = self.many(["L1", "L2", "L3", "L9"], 2)
        return out

    def query(self, focus, extra):
        r, c = self.r, self.chance
        q = {"user": r.choice(self.USERS + [6, 7, 8]), "requestType": r.choice([0, 0, 0, 1, 2, 3, 4]),
             "isBottom": str(c(0.3)).lower(), "context": r.randint(0, 5),
             "hasSequence": str(c(0.85)).lower(), "requestTimeMs": 10**9}
        put = lambda k, p, v: q.__setitem__(k, v) if c(p) else None
        put("servedIds", .7, self.many(self.IDS, 5))
        put("seenIds", .6, self.many(self.IDS, 2))
        put("impressed", .4, self.many(self.IDS, 2))
        for k in ("ownBloom", "crossBloom"):
            put(k, .5, "".join("|" + self.many(self.IDS, 2) for _ in range(r.randint(0, 2))))
        for k in ("blocked", "muted", "subscribed", "followed"):
            put(k, .5, self.many([self.signed(u) for u in self.USERS], 2))
        put("mutedKeywords", .6, "".join(";" + r.choice(self.WORDS + ["~", "w2 w3", ""]) for _ in range(r.randint(0, 2))))
        if c(.5):
            q["topics"] = self.many(self.near, 3, 1) if c(.6) else self.many(self.near + self.topics, 9, 6)
        put("excludedTopics", .4, self.many(self.near, 2))
        put("excludeVideos", .5, "true")
        put("hasCached", .15, "true")
        put("sequenceLength", .6, r.choice([0, 4, 5, 99, 100]))
        put("rankerKilled", .3, r.choice(["true", "false", "false"]))
        put("resurrection", .4, 10**9 - r.choice([-5, 0, 599999, 600000, 1799999, 1800000]))
        put("nsfwLevel", .5, r.randint(0, 2))
        put("pushToHome", .7, r.choice(self.IDS + [2**64 - 1]))
        put("carouselEligible", .9, "true")
        put("carouselHidden", .1, "true")
        put("seenVideos", .3, self.many(self.IDS, 2))
        put("sid", .3, "true")
        q |= self.params(focus)
        q |= extra
        return "q\t" + "\t".join(f"{k}={v}" for k, v in q.items())

    def candidate(self, i, mild):
        """`mild` posts pass most gates, so whole pipelines keep something."""
        r, c = self.r, self.chance
        few = .12 if mild else .5
        if mild:
            ident = r.choice([1, 2, 3, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 24, 25, 26, 27, 4, 5])
        else:
            ident = r.choice(self.IDS)
        f = {"id": ident, "author": 0 if c(.05) else r.choice(self.USERS + ([31, 32, 33] * 3 if mild else [])),
             "text": self.text(f"#{i}")}
        put = lambda k, p, v: f.__setitem__(k, v) if c(p) else None
        flag = lambda: r.choice(["true", "false"])
        put("served", .85, self.focus if c(.4) else r.randrange(13))
        put("sources", .8, self.many(range(13) if c(.4) else [3, 4, 5] if c(.5) else [3], 3))
        put("inNetwork", .8, flag())
        if c(few):
            f["retweetOf"] = r.choice(self.IDS)
            put("retweetUser", .9, r.choice(self.USERS))
        if c(few):
            f["replyTo"] = r.choice(self.IDS)
        put("ancestors", few if "replyTo" not in f else .8, self.many(self.IDS, 3))
        put("ancestorUsers", few, self.many(self.USERS, 3))
        put("conversation", .5, f.get("replyTo", 3) if c(.6) else r.choice(self.IDS))
        put("quoted", .2, 5)
        put("quotedUser", few, r.choice(self.USERS))
        put("quotedText", few, self.text())
        put("ancestorTexts", few, "".join(";" + self.text() for _ in range(r.randint(0, 2))))
        put("ancestorVideo", few, flag())
        put("minVideoMs", few, r.randint(0, 9))
        put("quotedMaxVideoMs", few / 2, 7)
        put("score", .8, r.choice(["nan", "inf", "-inf", "0", "-1", "0.5", "1.25", "2", "3"]))
        put("visibility", few, r.randrange(7))
        put("dropAncillary", few, flag())
        put("subscription", few, r.choice(self.USERS))
        put("authorBlocksViewer", few, flag())
        put("quotedBlocksViewer", few, flag())
        put("topics", .85, self.many(self.near, 3))
        put("rawTopics", .5, self.many(self.near, 3))
        for k in ("favs", "replies", "reposts", "quotes"):
            put(k, .7, r.choice([-1, 0, 1, 2, 3, 5, 9, 40, 800, 20000]) if k == "favs" else r.randint(0, 4))
        put("views", .8, r.choice([0, 1, 2, 4, 250, 1000]))
        if c(.6):
            f["reports"], f["notInterested"] = r.randint(0, 3), r.randint(0, 3)
        put("nsfwAuthor", few, flag())
        put("softNsfw", few, flag())
        put("carouselExtra", .3, "true")
        put("hasVideo", .9, "true" if c(.9) else "false")
        put("mediaCount", .6, r.choice([0, 1, 1, 1, 2]))
        put("openScore", .9, r.choice(["0.25", "0.5", "0.75", "0.125", "0"]))
        put("aspect", .95, r.choice(["0.5", "0.5", "0.75", "1", "1.5"]))
        put("mediaId", .5, r.randint(1, 60))
        put("md5", .3, self.many("abcdefghijklmnopqrstuvwxyz", 2))
        put("semanticIds", .5, self.many([1, 2, 3], 3))
        put("brand", .9, r.choice([0, 0, 1, 2, 3, 4]))
        put("labels", .3, self.many([1, 2, 3, 4], 2))
        return "c\t" + "\t".join(f"{k}={v}" for k, v in f.items())

    def item(self, i, module, crowded):
        r, c = self.r, self.chance
        f = {}
        put = lambda k, p, v: f.__setitem__(k, v) if c(p) else None
        kind = r.random()
        if kind < (.1 if module else .3):
            f = {"kind": "ad", "postId": i, "author": r.choice([-4, 0, 1, 2, 31, 32, 33, self.signed(2**63 + 2)])}
            if c(.6):
                f["risk"] = r.randrange(5)
                put("handles", .4, self.many([self.signed(u) for u in self.USERS], 1))
                put("keywords", .5, "".join(";" + r.choice(self.WORDS + [""]) for _ in range(r.randint(0, 2))))
        elif kind < (.15 if module else .38):
            f = {"kind": "other", "n": r.choice([0, i])}
        else:
            f = {"kind": "post", "id": r.choice(self.IDS) if module or crowded or c(.4) else 100 + i,
                 "author": r.choice(self.USERS + [0, 31, 32, 33]), "text": self.text(f"#{i}")}
            put("retweetOf", .25, r.choice(self.IDS))
            put("retweetUser", .2, r.choice(self.USERS))
            put("quotedUser", .2, r.choice(self.USERS))
            put("replyTo", .6 if module else .2, r.choice(self.IDS))
            put("ancestors", .7 if module else .2, self.many(self.IDS[:6] if module else self.IDS, 3))
            put("ancestorUsers", .2, self.many(self.USERS, 2))
            put("verdict", .7, r.choice([0, 0, 1, 2, 3]))
            put("sfa", .5, r.choice(["0.5", "1", "1.5", "nan"]))
        return "i\t" + "\t".join(f"{k}={v}" for k, v in f.items())

    def case(self, names, focus, extra=None):
        base = self.r.choice(self.table)
        self.near = [*self.r.sample(base, min(4, len(base))), self.r.choice(self.topics), 42]
        kind = "post" if self.kinds[names[0]][1] == "PostCandidate" else "feed"
        rows = [f"{kind}\t" + "\t".join(names), self.query(focus, extra or {})]
        self.focus = {"OONNsfwSimclustersFilter": 6, "PopularTopicsAuthorDedupFilter": 7,
                      "OONRetweetReplyFilter": 2}.get(names[0], 3)
        mild = len(names) > 1 or self.chance(.3)
        size = 60 * min(3, len(names)) if "VideoCarouselFilter" in names and self.chance(.8) else self.r.randint(0, 22)
        # Some feeds hold mostly already served or unsafe posts, so ads must go.
        crowded = "AdAdjacentServedFilter" in names and self.chance(.6)
        for i in range(1, size + 1):
            rows.append(self.candidate(i, mild) if kind == "post"
                        else self.item(i, "InvalidConversationModuleFilter" in names, crowded))
        return "\n".join(rows)

    def build(self, orders, table):
        self.table = table
        switch = {
            "ZeroFavCodivertFilter": "ViewerZeroFavCodivertIsTreatment",
            "NewUserSoftNsfwFilter": "EnableNewUserSoftNsfwFilter",
            "NonNsfwConsumerSoftNsfwFilter": "EnableNonNsfwConsumerSoftNsfwFilter",
            "NewUserMinEngagementFilter": "EnableNewUserMinEngagementFilter",
            "InventoryHoldoutFilter": "EnableInventoryHoldout", "FavHoldoutFilter": "EnableFavHoldout",
            "VideoCarouselFilter": "EnableVideoCarousel",
            "AdAdjacentServedFilter": "EnableAdAdjacentServedFilter",
        }
        out = []
        for name in sorted(self.kinds):
            for i in range(PER_FILTER):
                extra = {f"p.{switch[name]}": "true"} if name in switch and i % 4 else {}
                if name == "AdAdjacentServedFilter" and i % 4:
                    extra |= {"isBottom": "false", "context": 5, "servedIds": self.many(self.IDS, 14, 4)}
                if name == "VideoCarouselFilter" and i % 4:
                    extra |= {"isBottom": "false", "requestType": 0, "carouselHidden": "false"}
                if name in ("NewUserSoftNsfwFilter", "NonNsfwConsumerSoftNsfwFilter") and i % 4:
                    extra |= {"requestType": 0, "topics": "", "user": 1,
                              "p.NewUserSoftNsfwFilterMaxAccountAgeSecs": 604800}
                if name == "OONRetweetReplyFilter" and i % 2:
                    extra |= {"p.EnablePhoenixOonReplies": "true"}
                if name == "NewUserMinEngagementFilter" and i % 4:
                    extra |= {"user": 1, "p.NewUserMinEngagementFilterMaxAccountAgeSecs": 604800}
                if name == "FairShareRankingFilter" and i % 4:
                    extra |= {"p.EnableFairShareRanking": "true", "hasCached": "false", "hasSequence": "true",
                              "p.PhoenixScoresResultSize": self.r.randint(0, 20)}
                out.append((name, self.case([name], True, extra)))
        # Every topic against every label. The second half also carries the raw
        # label, which exercises the umbrella topics.
        for t in [*self.topics, 42]:
            rows = ["post\tTopicIdsFilter", f"q\ttopics=;{t}\thasSequence=true"]
            for i, u in enumerate([*self.topics, 42]):
                rows.append(f"c\tid=1\ttext=#{i}\ttopics=;{u}")
                rows.append(f"c\tid=1\ttext=#r{i}\ttopics=;{u}\trawTopics=;{t}")
            out.append(("TopicIdsFilter", "\n".join(rows)))
        for key, names in orders.items():
            for i in range(PER_PIPELINE if names else 0):
                # A third of the requests use published defaults for every switch.
                extra = {"topics": ""} if i % 4 else {}
                if names[-1] == "VideoCarouselFilter":
                    extra |= {"p.EnableVideoCarousel": "true", "isBottom": "false", "requestType": 0}
                if names == ["AdAdjacentServedFilter"]:
                    extra |= {"p.EnableAdAdjacentServedFilter": "true", "isBottom": "false", "context": 5,
                              "servedIds": self.many(self.IDS, 14, 4)}
                case = self.case(names, False, extra)
                if i % 3 == 0:
                    case = re.sub(r"\tp\.\w+=[^\t\n]*", "", case)
                out.append((key, case))
        return out


def witnesses(orders):
    """The counterexamples that Filters.lean proves, with the survivors it predicts."""
    def case(kind, names, query, *rows):
        q = "q\t" + "\t".join(["user=9", "hasSequence=true", *query])
        letter = "c" if kind == "post" else "i"
        return "\n".join(["\t".join([kind, *names]), q, *(letter + "\t" + "\t".join(r) for r in rows)])
    post = ["id=100", "author=1", "inNetwork=true", "text=#post"]
    repost = ["id=200", "author=2", "inNetwork=true", "retweetOf=100", "retweetUser=1", "text=#repost"]
    muted = ["muted=;2"]
    phoenix, reverse = orders["phoenixPre"], orders["reverseChronPre"]
    pushed, ad = ["kind=post", "id=5", "author=7", "text=#pushed"], ["kind=ad", "postId=1", "author=7"]
    own = ["id=8", "author=9", "text=#own"]
    nan = [f"id={i}\tauthor=1\ttext=#{i}\tancestors=;7\tscore={s}".split("\t") for i, s in ((1, "nan"), (2, "5"))]
    six = ";" + ";".join(map(str, range(1, 7)))
    floor = ["p.EnableNewUserMinEngagementFilter=true", "p.NewUserMinEngagementFilterConditions=;fav:ratio:<=:1"]
    zero = ["id=8", "author=1", "inNetwork=false", "favs=0", "views=0", "text=#zero"]
    return [
        ("muted repost first", "", case("post", phoenix, muted, repost, post)),
        ("original first", "#post", case("post", phoenix, muted, post, repost)),
        ("Following, repost first", "#post", case("post", reverse, muted, repost, post)),
        ("Following, repeated native", "#own #own", case("post", reverse, [], own, own)),
        ("six topics, no label", "", case("post", ["TopicIdsFilter"], ["topics=" + six], post)),
        ("seven topics, no label", "#post", case("post", ["TopicIdsFilter"], [f"topics={six};7"], post)),
        ("ad before push", "", case("feed", orders["forYouPre"], ["pushToHome=5"], pushed, ad)),
        ("push before ad", "a1", case("feed", orders["forYouPre"][::-1], ["pushToHome=5"], pushed, ad)),
        ("NaN score", "#1", case("post", ["DedupConversationFilter"], [], *nan)),
        ("own repeated post", "#own #own", case("post", orders["phoenixScoresPre"], [], own, own)),
        ("zero views", "", case("post", ["NewUserMinEngagementFilter"], floor, zero)),
    ]


def topic_groups(src, topics):
    """Each topic with several members in `category_ids`, together with those members."""
    rust = item(src["home-mixer/filters/topic_ids_filter.rs"], "pub fn category_ids(")
    arms = re.findall(r"Self::(\w+) => Some\(&\[(.*?)\]\)", rust, re.S)
    groups = [[int(topics[n]) for n in [head, *re.findall(r"Self::(\w+)", body)]] for head, body in arms]
    need(len(groups) == rust.count("=> Some(&["), "topic table layout")
    return [g for g in groups if len(set(g)) > 2]


def compare(cases, rust, lean):
    need(len(rust) == len(lean) == len(cases), f"{len(rust)} Rust, {len(lean)} Lean, {len(cases)} cases")
    stats = {}
    for (key, case), a, b in zip(cases, rust, lean):
        need(a == b, f"{key} differs\n{case}\nRust {a}\nLean {b}")
        on, kept, gone, shelf = a.split("|")
        s = stats.setdefault(key, [0] * 5)
        s[0] += 1
        s[1] += "1" in on
        s[2] += bool(gone)
        s[3] += shelf not in ("-", "")
        s[4] += bool(kept)
    return stats


def main():
    need(len(sys.argv) == 2, "usage: checks/Filters.py UPSTREAM_ROOT")
    upstream = Path(sys.argv[1]).resolve()
    for tool in ("lean", "rustc"):
        need(shutil.which(tool), f"{tool} is not on PATH")
    src = {}
    for path, digest in DIGESTS.items():
        data = (upstream / path).read_bytes()
        need(sha256(data).hexdigest() == digest, f"unexpected source for {path}")
        src[path] = data.decode()
    print(f"Source: {len(src)} files match their pinned digests.")
    model = MODEL.read_text()
    check_wiring(src, model, upstream)
    topics = check_topics(src, model)
    orders = source_orders(src)
    with TemporaryDirectory(prefix="x-filters-") as directory:
        tmp = Path(directory)
        (tmp / "Filters.lean").write_text(model)
        runner, names = lean_program(tmp, model)

        def compile_model():
            run("lean", "-DwarningAsError=true", "-R", tmp, "-o", tmp / "Filters.olean", tmp / "Filters.lean")
            env = ["env", f"LEAN_PATH={tmp}", "lean"]
            listed = dict((l.split(" ")[0], l.split()[1:]) for l in run(*env, "--run", runner).splitlines())
            need(listed == orders, f"filter orders differ\nsource {orders}\nmodel {listed}")
            return env

        with ThreadPoolExecutor(3) as pool:
            rust = pool.submit(build_rust, tmp, src)
            env = pool.submit(compile_model).result()
            proofs = pool.submit(check_proofs, tmp, env, model)
            print(f"Orders: {sum(map(len, orders.values()))} entries in {len(orders)} stages match.")
            cases = Cases(src, topics, names).build(orders, topic_groups(src, topics))
            fixed = witnesses(orders)
            cases += [("witness", c) for _, _, c in fixed]
            # Four files, so that the interpreter can use four cores.
            chunks = [cases[i::4] for i in range(4)]
            paths = []
            for i, chunk in enumerate(chunks):
                paths.append(tmp / f"cases{i}.txt")
                paths[-1].write_text("\n\n".join(c for _, c in chunk) + "\n\n")
            with ThreadPoolExecutor(4) as four:
                ours = list(four.map(lambda p: run(*env, "--run", runner, p).splitlines(), paths))
            binary = rust.result()
            theirs = [run(binary, p).splitlines() for p in paths]
            print(proofs.result())
        stats = {}
        for chunk, a, b in zip(chunks, theirs, ours):
            for key, s in compare(chunk, a, b).items():
                stats[key] = [x + y for x, y in zip(stats.get(key, [0] * 5), s)]
        need(stats.pop("witness")[0] == len(fixed), "missing witness")
        results = {c: line for chunk, a in zip(chunks, theirs) for (_, c), line in zip(chunk, a)}
        for name, survivors, c in fixed:
            need(results[c].split("|")[1] == survivors, f"{name}: Rust keeps {results[c]}")
        weak = {k: s for k, s in stats.items() if s[1] <= s[0] // 5 or min(s[2], s[4]) <= s[0] // 10}
        need(not weak, f"weak cases (runs, enabled, removing, shelves, keeping): {weak}")
        need(min(stats[k][3] for k in ("VideoCarouselFilter", "phoenixPost")) > 5,
             f"filled carousels {[stats[k][3] for k in ('VideoCarouselFilter', 'phoenixPost')]}")
        print(f"Rust and Lean agree on {len(cases)} requests: 36 filters alone and "
              f"{sum(1 for v in orders.values() if v)} published stages. "
              f"{sum(s[2] for s in stats.values())} of them removed something.")
        print(f"Witnesses: {len(fixed)} proved counterexamples behave the same in the Rust code.")


if __name__ == "__main__":
    main()
