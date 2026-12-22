# Targets that do not hold as written

[`Inventory/areas.json`](../Inventory/areas.json) lists 84 targets. For 20 of them there is a case that seems to contradict the sentence. This note asks of each one: does it really, and how far does it reach?

**A false target is not a bug report.** The targets are sentences written for this project. X did not promise them. Several fail because the sentence is too strong, or because X chose something else on purpose. Nothing here shows a live incident, how often a case occurs, or what X runs today.

This note changes no target and closes none. The IDs and sentences are quoted unaltered. Source links are pinned to [xai-org/x-algorithm at 706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122). It was written by reading the source, the theorem statements and the checks. No build or check was run for it.

## Result

| Class | Meaning | Count | Targets |
| --- | --- | ---: | --- |
| **Contradicted** | A case inside the target's own scope breaks the sentence. | 12 | `end-to-end-2`, `filters-1`, `selection-blending-1`, `visibility-service-3`, `thunder-1`, `thunder-2`, `model-definition-1`, `retrieval-index-1`, `account-signals-2`, `enforcement-1`, `enforcement-2`, `training-3` |
| **Contradicted under a stated reading** | The sentence leaves a word undefined. It fails under the reading given below. | 4 | `side-effects-1`, `thunder-3`, `model-definition-4`, `retrieval-index-2` |
| **Missing a condition** | The case found lies outside what the sentence normally covers. It needs a hypothesis, not a "false" label. | 3 | `visibility-service-2`, `model-serving-2`, `training-1` |
| **Unresolved** | The sentence is too vague for the case found to decide it. | 1 | `visibility-service-1` |

So 16 of the 20 are contradicted, four of them only under a reading. The other four should not be called false on this evidence.

Three results depend on settings that are not the published default or on an unusual setup: the feed-order change in `filters-1`, the candidate leak in `model-definition-1` (the QUICKSTART layout, not the aligned one) and both witnesses for `training-3` (more than one replica).

### Basis and confidence

The basis uses the levels in [VERIFICATION.md](../VERIFICATION.md#kinds-of-evidence). *Model* is a theorem about a definition written by reading the source. *Differential* means X's code also agreed with the model on finite inputs. *Source* means the theorem runs the parsed source text. *Read* means that the source was read and no theorem covers the case.

| Target | Class | Basis of the witness | Confidence | What limits it |
| --- | --- | --- | --- | --- |
| [`end-to-end-2`](#end-to-end-2) | Contradicted | source, differential | High | A property of floating point |
| [`filters-1`](#filters-1) | Contradicted | source, differential, X's own test | High | At defaults, only a metadata field differs |
| [`selection-blending-1`](#selection-blending-1) | Contradicted | Parsed source, X's own test, differential | High | Carousel-only posts are set aside by design. A missing score gives a separate counterexample. |
| [`visibility-service-3`](#visibility-service-3) | Contradicted | differential | High | One of two wire formats |
| [`thunder-1`](#thunder-1) | Contradicted | differential | High | Needs over 5,000 video posts by one author in about 48 hours |
| [`thunder-2`](#thunder-2) | Contradicted | differential | High | The simplest case is a deliberate cap |
| [`model-definition-1`](#model-definition-1) | Contradicted | differential for reads, model for outputs | High for reads, medium for a real server | QUICKSTART layout with 127 or more valid events |
| [`retrieval-index-1`](#retrieval-index-1) | Contradicted | model, read | High for the order of steps | Probably intended |
| [`account-signals-2`](#account-signals-2) | Contradicted | model | High in exact arithmetic | A release gate limits the loss |
| [`enforcement-1`](#enforcement-1) | Contradicted | model, read | High for the gate, medium for the whole path | The deployed setting is not public |
| [`enforcement-2`](#enforcement-2) | Contradicted | read, X's own test | High | Only when the dedup store fails. A documented choice |
| [`training-3`](#training-3) | Contradicted | differential, one-off JAX run | High | Needs more than one replica |
| [`side-effects-1`](#side-effects-1) | Under a reading | differential | High for the mechanism, medium for the reading | Constructed request |
| [`thunder-3`](#thunder-3) | Under a reading | differential | High for the mechanism | "Correct" is undefined |
| [`model-definition-4`](#model-definition-4) | Under a reading | differential | High for reads, medium for the reading | "Reference" is not named |
| [`retrieval-index-2`](#retrieval-index-2) | Under a reading | model | Medium to high | "Consistent" is undefined. Data loss after a crash is unresolved |
| [`visibility-service-2`](#visibility-service-2) | Missing a condition | model | High | Compares calls that saw different facts |
| [`model-serving-2`](#model-serving-2) | Missing a condition | differential | High | Needs fewer than k allowed rows |
| [`training-1`](#training-1) | Missing a condition | model, read | Low that it can occur | Needs a NaN label |
| [`visibility-service-1`](#visibility-service-1) | Unresolved | differential | High for the mechanism | "Stated verdict" is undefined |

## Contradicted

### end-to-end-2

> Every numeric conclusion holds for f64 and f32 execution, not only for exact rationals.

**Witness.** Two posts can change places when the scores are computed in `f64`. [`seam_flip`](../MachineBridge.lean) shows it for the parsed Rust scorer, where the exact scores differ by more than 1/100,000. [`centering_seam_flip`](../ScoreBounds.lean) gives a pool of four with a gap of more than 1/10,000. Both sit where a sum near zero changes branch. [`inversion`](../Numerics.lean) and [`f32_tie`](../Numerics.lean) are further cases.

**Scope.** This says that a conclusion about exact numbers does not carry over by itself. It is not a defect in X's code. How often real scores land there cannot be seen in the release.

**What holds.** The order is the same when the inputs are bounded, the sums stay away from zero and the exact scores are far enough apart. See [`score_order`](../Numerics.lean) and [`machine_order`](../Numerics.lean). From the request onward, [`published_value`](../ScoringInputs.lean) needs a gap above 2⁻³⁵, with the conditions in [ScoringInputs.md](ScoringInputs.md).

### filters-1

> For every wired filter: the kept list equals the specified predicate or fold on the input, order is preserved, and kept plus removed is a permutation of the input.

This covers several filters, and three of them break different parts of it.

| Filter | What breaks | Published default |
| --- | --- | --- |
| [`DropDuplicatesFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/drop_duplicates_filter.rs#L19-L43) | A removed duplicate's `retrieval_sources` move to the kept copy. The output items are therefore not the input items. | [On, first in line](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L480) |
| [`AdAdjacentServedFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/ad_adjacent_served_filter.rs#L82-L124) | It [moves a post](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/ad_adjacent_served_filter.rs#L235-L244) next to an ad and renumbers `position` ([`served_filter_response`](../FeedComposition.lean)). | [Off](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L1392-L1397) |
| [`DedupConversationFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/dedup_conversation_filter.rs#L19-L36) | A later post with a higher score takes the earlier post's slot. Scores [c1: 1, c2: 0, c1: 2] give [third, second]. | [Wired after selection](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L579) |

The first is the strongest witness, because it needs no setting. X's own test [`keeps_first_payload_and_appends_provenance_in_encounter_order`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/drop_duplicates_filter.rs#L98-L139) expects it, so it is intended. [`dropDuplicates_source`](../Bridge/Dedup.lean) proves it on the parsed text. `RetweetDeduplicationFilter` uses the same helper. Compared by post ID alone, kept plus removed is still a permutation.

**Scope of the order change.** The third filter gets a list sorted by score. There it keeps the first post of each conversation and the order survives ([`dedupConversation_first`](../Bridge/Stateful.lean)). A post without a score sorts last but counts as 0 here, so it can displace a post with a negative score ([`missing_score_takes_slot`](../Delivery.lean)). Carousel extras can have no score, but the carousel is [off by default](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L1648-L1653). **No order change is shown at published defaults.**

**What holds.** [`dropDuplicates_source`](../Bridge/Dedup.lean) and [`dedupConversation_source`](../Bridge/Stateful.lean) state the exact folds. [`adjacentServed_spec`](../Delivery.lean) proves that the ad filter's kept and removed items are a permutation of the input and that it removes only ads. That model leaves out `position`.

### selection-blending-1

> TopKScoreSelector returns the 50 highest finite scores in order plus bounded carousel extras.

[`blending_1_false64`](../TopKSelection.lean) refutes this claim under the [selector model's assumptions](TopKSelection.md). Even with carousel extras disabled, a post marked carousel-only can have a finite score and be set aside. A single ordinary post with no score can be selected.

**Witness.** The selector [takes carousel-only posts out before it sorts](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/selectors/top_k_score_selector.rs#L15-L26). X's own test [`popular_video_posts_are_carousel_only`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/selectors/top_k_score_selector.rs#L195-L209) gives such a post a score of 1,000 and requires that it is not in the top 50.

**Scope.** This is by design. A post is carousel-only when it was already marked so or [when all its sources are carousel sources](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/video_carousel.rs#L41-L52). The [popular-video source](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L1804-L1809) is off by default. Separately, a missing score [counts as −∞](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/selectors/top_k_score_selector.rs#L44-L46). With fewer than 50 scored posts, unscored ones are returned too, so "finite" fails without the carousel.

**What holds.** [The selector proof](TopKSelection.md) shows that, without NaN scores among the competing posts, the selector takes up to 50 in descending order with ties in input order. Carousel-only posts do not compete. When the carousel is on, X can append copies of videos from the unselected list, up to the configured limit. The originals stay in that list. Adding both counts can therefore exceed the number of inputs. That does not establish that a viewer sees the same video twice.

### visibility-service-3

> Wire conversion preserves the verdict.

**Witness.** [`proto_action`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/treatment/rpc.rs#L19-L51) sends different verdicts as the same value. A tombstone becomes a drop. A notice, a label interstitial without a media restriction, and an engagement limit all become a plain allow with no reason.

**Scope.** This is the [`FilterTweets` reply](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/treatment/rpc.rs#L88-L95). `EvaluateTweets` uses a richer format. The loss may be intended, since the smaller reply answers a smaller question. The comparison with X's Rust used stand-ins for the protobuf types.

**What holds.** The decision to withhold survives. [`proto_drop`](../Visibility.lean): the wire says drop exactly when the verdict withholds the post. [`proto_interstitial`](../Visibility.lean) does the same for media.

### thunder-1

> The post store keeps the newest posts per author within its caps, excludes deleted and expired posts and serves each eligible post at most once.

**Witnesses.** Both need one author's video line to overflow its [5,000 entries](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/config.rs#L12).

- The overflow [deletes the evicted post itself](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/posts/post_store.rs#L265-L267), although its other line still lists it. An eligible original then never appears ([`video_overflow_hides`](../Thunder.lean)).
- A repost can lose its content that way, and be stored again when its event is redelivered after its source was deleted. It is then listed twice, and every feed reply that asks for that author repeats it ([`redelivery_repeats`](../Thunder.lean)).

[`checks/Thunder.py`](../checks/Thunder.py) reproduces both in X's Rust at the published limits.

**Scope.** 5,000 video posts or reposts in about 48 hours is one every 35 seconds. Whether an account can do that is not visible in the release. Home Mixer's first filter removes repeated IDs, so a viewer would not see the repeat.

**What holds.** For authors with at most 5,000 posts on a line within the retention window, [`reach_exact`](../Thunder.lean) gives the exact contents of the store, and [`reply_nodup`](../Thunder.lean) rules out repeats. [Thunder.md](Thunder.md) has the full conditions.

### thunder-2

> get_in_network_posts returns the newest max_results posts from followed, non-blacklisted, deduplicated authors.

**Witness.** Take one followed author with 51 unexpired originals and `max_results` of 51. The service [limits each author to 50 originals](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/thunder_service.rs#L235-L245), so the oldest is missing. This is a deliberate cap that the sentence leaves out.

A less obvious case is [`scan_starves`](../Thunder.lean). The store [looks at 500 entries per author](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/posts/post_store.rs#L384-L389) before it [drops ineligible replies](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/posts/post_store.rs#L391-L428). 500 recent ineligible ones hide an older eligible one.

**What holds.** [`reply_newest`](../Thunder.lean): for a feed request without timeouts, by authors within the pace of `thunder-1`, where no line exceeds the scan or per-author limits, the reply is the newest eligible posts. [`omission_explained`](../Thunder.lean) lists the only reasons for a missing post when those limits do bind.

### model-definition-1

> Candidate isolation: a ranker output for one candidate does not depend on another candidate's features, for the attention path actually selected.

X's [README](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/README.md#L280-L281) says the same: a candidate's score depends only on the user and that candidate.

**Witness.** The [serving kernel](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/pallas/ranker_attention_v2.py#L292-L303) reads history in blocks of 128 tokens, up to the [last block that holds any history](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/pallas/ranker_attention_v2.py#L52-L63). The [QUICKSTART ranking command](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/QUICKSTART.md#L140-L150) has 2 prefix tokens and 128 history slots, so candidates start at token 130, inside the second block. If the last 128 events include 127 or more valid ones, history reaches that block, and every candidate reads all the others ([`infer_reads_candidate_iff`](../Phoenix.lean), [`quickstart_boundary`](../Phoenix.lean)). [`unaligned_output_changes`](../Phoenix.lean) is a small model whose output changes.

In a [recorded run](Phoenix.md) of X's model code with random weights, changing only the other candidates changed 0 of one candidate's 72 outputs at 126 events and 40 at 127.

**Scope.**

- It applies to this documented setup. [`_validate_params`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/configs/xrecsys.py#L59-L71) requires prefix plus history to be a power of two. The command's overrides come after that check and give 130.
- A layout whose history ends on a block boundary is isolated, such as 2 + 1,022 tokens.
- The release does not start as published. [One file has a syntax error](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/models/recsys_model.py#L4496-L4498) and modules are missing. No server, GPU or trained checkpoint was run.
- The H100 uses [another kernel](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/models/recsys_attention.py#L102-L135). [`fa3_leak`](../Phoenix.lean) covers it from reading only.

**What holds.** [`request_isolation_infer`](../Phoenix.lean): with an aligned boundary, a candidate's output does not depend on the other candidates, if a masked weight times a finite value is zero and the values are finite. [`quickstart_isolated_below`](../Phoenix.lean) gives the same for the QUICKSTART layout with up to 126 valid events. [`request_isolation_train`](../Phoenix.lean) covers the training kernel at any boundary.

### retrieval-index-1

> A post enters exactly the datasets whose conditions it meets, after the visibility check, and expires or is evicted as specified.

**Witness.** In the [candidate processor](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall-strato/columns/phoenix_rank_all/phoenixRankAllCandidateProcessor.strato#L527-L547), three index writes happen without it. The search-unfiltered write comes before the check, and the two evergreen video branches never run it. The adult-video index is [written inside the branch for dropped posts](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall-strato/columns/phoenix_rank_all/phoenixRankAllCandidateProcessor.strato#L566-L570), even if the visibility check also said drop. [`vf_drop_is_not_global`](../Retrieval.lean) states this for the model.

**Scope.** The names suggest that this is intended. The order was read directly. Strato has no public definition, so there is no source-level proof. The published index builder [has no `search_unfiltered` window](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/config/mod.rs#L198-L264), and the reader of those events is not in the release. A visibility lookup [without an answer counts as "do not drop"](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall-strato/lib/eventProcessing.strato#L260-L279), so passing the check does not mean that a verdict was given.

**What holds.** [`home_index_iff`](../Retrieval.lean): a post enters the main home index `1fav` exactly when it is not a community post, reply, repost, adult post or visibility drop. [`publicFile_spec`](../Retrieval.lean) covers expiry, minimum age and exclusions.

### account-signals-2

> PageRank conserves mass, handles dangling nodes and its iteration limit gives a stated residual.

**Witness.** Teleport weight can [go to any account that received engagement](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/UserCredV2App.scala#L147-L193), but [each step joins it onto the graph's own accounts](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/UserCredV2App.scala#L353-L363). Weight on an account outside the graph is lost. In [`leak_example`](../Labels.lean) the total falls to 9/10. [`step_total`](../Labels.lean) gives the exact amount.

The last clause fails too. At its iteration limit, the loop [returns the same result as when it converges](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/UserCredV2App.scala#L254-L269) and neither returns nor logs the last difference ([`iteration_stop`](../Labels.lean)).

**Scope.** Dangling accounts are handled: their mass is redistributed. A [release gate](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/UserCredV2App.scala#L413-L428) rejects totals outside [0.99 to 1.005](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/UserCredV2Config.scala#L43-L45) unless `skip_gate` is set, so a loss like the example's would not normally be published. Whether real data leaks is unknown. The model uses exact fractions, and PageRank itself was not run.

**What holds.** [`step_conserves`](../Labels.lean) and [`reputation_conserves`](../Labels.lean): the total stays 1 if the accounts are distinct and all teleport weight lies on graph accounts.

### enforcement-1

> No action overturned on appeal is applied again, across retries and concurrent decisions.

**Witness.** The gate that remembers overturned actions is [off by default](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/overturn_hold.rs#L150-L162). When it is on with the other defaults, it covers suspensions but no labels, and it lets an action through if the lookup fails ([`lookup_error`](../Labels.lean)). In shadow mode it changes nothing ([`shadow_changes_nothing`](../Labels.lean)). Holds also [expire](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-ledger-service/src/sql.rs#L3-L7).

**Scope.** The setting is [read from live configuration](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/lib.rs#L1305-L1337), which is not public. Other steps, such as dedup and checks on an account's current state, can still stop a repeat. No run of the whole path from appeal to repeated action was made, and no theorem covers it. The evidence is that the published gate does not guarantee the sentence.

**What holds.** With the gate in enforce mode, [`suspend_hold_always_returned`](../Labels.lean) shows that an uncleared, unexpired suspension hold is always found. [`hold_skip_reason`](../Labels.lean) shows that a decision is skipped only for a matching suspension hold, or for a failed lookup when that is set to skip. Neither theorem covers concurrent decisions.

### enforcement-2

> Off switches, allowlists, head guards, dedup and rate limits dominate every enforcement path.

**Witness.** Dedup does not. When its store cannot be read, the code [logs "allowing enforcement"](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/dedup_cache.rs#L349-L353) and treats the action as new. A [failed write](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/dedup_cache.rs#L473-L477) does the same. X's own test [`an_empty_slot_claim_whose_put_fails_proceeds_without_a_reread`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/dedup_cache.rs#L1753-L1763) expects it.

**Scope.** This is a deliberate choice for outages. A later check before the write [fails the other way and drops the action](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/dedup_cache.rs#L496-L505). The other four mechanisms are neither proved nor refuted here.

**What holds.** No theorem states this property for any of the five. The dedup and rate-limit rules in [Labels.md](Labels.md) assume that the store answers.

### training-3

> Checkpoint save and restore round-trips the training state.

**Witnesses.** By default, restore [reads each value on one replica and adds zeros from the others](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/python/training/xai-checkpointing/xai_checkpointing/common.py#L75-L78). With more than one replica:

- −0.0 comes back as +0.0. The number is equal, but the bits are not ([`neg_zero_lost`](../Training.lean)).
- A tensor split across replicas is overwritten with one replica's part ([`split_leaf_copies_source`](../Training.lean)). The two-tower post table is split this way.

Both also happened in a [one-off run of X's code](Training.md) under JAX.

**Scope.** The only published configuration with two replicas is [`xrecsys_search`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/configs/xrecsys.py#L737), which is not a two-tower model. The second case therefore does not occur at published settings. The first could, but nobody has checked whether real state holds a −0.0.

**A failed check is not always loud.** Checksums are [verified by default](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/train/misc.py#L57-L58), and in both cases above the comparison raised an error. That is a failed restore, not silent damage. But when the target splits tensors differently, the comparison [logs a warning and skips the affected parts](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/python/training/xai-checkpointing/xai_checkpointing/checksum.py#L439-L452). The code suggests that a −0.0 restored onto a different layout would change with only a warning. That combination was not run.

**What holds.** [`checkpoint_roundtrip`](../Training.lean): every element comes back with the saved bits, on the same or a different mesh, apart from the −0.0 effect. It assumes equal shapes and types, full coverage, keys without dots, lossless storage and no tensor split across replicas. With one replica, or `replication_mode="none"`, there is no exception.

## Contradicted under a stated reading

### side-effects-1

> Cache and served-history writes establish the state the next request assumes.

**Reading.** The next request knows every post that was just shown.

**Witness.** In [`cap_repeats_posts`](../SideEffects.lean), a response shows 35 replies. Each is [recorded with its two ancestors](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/side_effects/update_served_history_side_effect.rs#L117-L129), which makes 105 IDs. The next request [keeps 100](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/query_hydrators/served_history_query_hydrator.rs#L134-L164), the [published limit](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L1561-L1566). Every write succeeded, and two posts return.

**Scope.** If the sentence only means "the last 100 IDs", this is not a counterexample. The request was constructed, and nothing shows how often real responses exceed 100 IDs. Lost, late or overlapping writes can also lose history.

**What holds.** [`shown_post_not_repeated`](../SideEffects.lean): a shown post does not return if its record was stored and is recent, fewer than 100 records are newer, the newer IDs plus its own fit the limit, and the served-post settings are on.

### thunder-3

> Event handling is correct under duplicate, late and reordered events, and under concurrent reads.

**Reading.** A duplicate adds no second copy, and a late or reordered event hides no other post.

**Witnesses.**

- **Duplicate:** [`redelivery_repeats`](../Thunder.lean), as in [`thunder-1`](#thunder-1).
- **Late:** startup [sorts the lists, then marks the store ready](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/posts/post_store.rs#L192-L194). A late post that arrives in between is added at the end. Once it expires, the scan stops there and hides the author's newer posts ([`startup_race_blanks`](../Thunder.lean)).
- **Reordered:** whether a repost counts as video depends on whether its source arrived first ([`repost_video_depends_on_arrival`](../Retrieval.lean)). The feed [does not request video](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L39).

**Scope.** The startup case was run by inserting a post at that point in a single-threaded stand-in. No real race was run or measured. A small batch that waits a long time ([`small_batches_wait`](../Thunder.lean)) is a delay. It is not counted here, because the sentence sets no time limit.

**What holds.** [`reach_exact`](../Thunder.lean): within the pace limit of `thunder-1`, the store is exact for any order, repetition or lateness of events. It treats startup as one step, so it does not cover the late case above. [`concurrent_read_sound`](../Thunder.lean): a read that overlaps writes returns only posts by the right author that are unexpired and not deleted at the moment of the lookup.

### model-definition-4

> Every accelerated kernel refines the reference attention, normalisation or lookup it replaces.

**Reading.** The sentence names no reference. This note takes the attention that training uses, where [padding is masked](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/models/recsys_model.py#L3276-L3287), which is [the default](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/models/recsys_model.py#L1967).

**Witness.** The [serving kernel](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/pallas/ranker_attention_v2.py#L225-L255) masks padded queries but not padded history keys, so it reads padding inside the history blocks ([`infer_reads_padding`](../Phoenix.lean)). In [`padded_history_changes_output`](../Phoenix.lean) this changes the output of a small model. It happens at aligned boundaries too, unlike `model-definition-1`.

**Scope.** With another reference the answer may differ. The effect on a trained model was not measured. The CUDA and CuTeDSL kernels have no model here, so nothing is claimed about them.

**What holds.** When every history block is full of valid history, the serving and training kernels read the same positions ([`kernels_agree`](../Phoenix.lean)). With finite values, they then give the same output ([`train_eq_infer`](../Phoenix.lean)).

### retrieval-index-2

> Index snapshots are consistent under retries, reordering and restart.

**Reading.** Delivering an event again must not make a snapshot worse.

**Witness: a lost semantic ID.** If a semantic-ID lookup fails, the client [returns an empty map](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/sid/client.rs#L104-L123) and the processor [writes an empty ID](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/processor/sid_processor.rs#L88-L98). The store [keeps the later value](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/store/base.rs#L52-L59). A repeated event with a failed lookup therefore replaces a good ID, and the post cannot be indexed by it ([`sid_regresses_on_redelivery`](../Retrieval.lean)). A backfill repairs only posts up to [one hour old](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/config/mod.rs#L95-L99) by default. This is a model result, read from the source and not run.

**Commits can run ahead of snapshots.** This is a separate finding. A periodic dump works in the background:

1. It [takes the pending records](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/store/base.rs#L599-L604) and starts writing files.
2. Meanwhile the main loop keeps polling. Each poll [replaces the remembered offsets](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/consumer/kafka.rs#L113-L125), and its records [wait for the next dump](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/store/base.rs#L555-L568).
3. When the dump [reports success](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/store/base.rs#L768-L775), the loop [commits](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/pipeline/mod.rs#L98-L106) the [last polled batch](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/consumer/kafka.rs#L127-L138), not the position of the snapshot.

So the committed offset can cover records that are only in memory ([`commit_can_outrun_dump`](../Retrieval.lean)). Shutdown has a similar gap: it [commits before the final dump](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/pipeline/mod.rs#L64-L69).

**Whether a crash then loses data is unresolved.** At startup the consumer is [told to start 12 hours back](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/consumer/kafka.rs#L27-L43), the [default for `SEEK_HOURS`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/config/mod.rs#L43-L44). Dumps run about every 3 minutes. If that setting overrides the committed offset, the records are read again and nothing is lost. If the committed offset wins, or `SEEK_HOURS` is 0, they can be lost. The Kafka client that decides this is not published. This note does not claim that X loses records.

**What holds.** Engagement counts come out the same whatever the order or number of repeats ([`counts_order_free`](../Retrieval.lean)). [`restart_lossless`](../Retrieval.lean): the files written by a dump together hold everything that was kept. If each commit used the position recorded when the snapshot was taken, it could not pass what is stored ([`safe_commit`](../Retrieval.lean)). X's code does not do that.

## Missing a condition

### visibility-service-2

> Quote, repost and notification evaluators combine component verdicts as specified, and batches equal single evaluation.

**Case found.** [`batches_can_differ`](../VisibilityFlow.lean) gives a post one verdict in a batch and another alone, because a lookup failed in one call and not in the other.

**Why it does not refute the target.** The two calls saw different facts. The split into groups of 50 is also done by the [client](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering-client/vf_client.rs#L326-L349), which belongs to another area. No case with equal facts is known. The case says nothing about quotes, reposts or notifications.

**What holds.** [`batch_equals_single`](../VisibilityFlow.lean): if every call succeeds and each call sees the same facts about the post, the batch and the single call agree.

### model-serving-2

> Per-dataset top-k returns the k best in-range corpus rows and resolves rows to the right posts.

**Case found.** Rows outside a dataset [get the lowest possible score](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/models/recsys_two_tower_model.py#L205-L221) but are not removed. If fewer than k rows are allowed, excluded rows fill the rest ([`masked_row_served`](../Retrieval.lean), [`excluded_returned_iff`](../RetrievalSearch.lean)).

**Why it is a missing condition.** "The k best in-range rows" assumes that k such rows exist. If the sentence means "at most k, and only in-range rows", this is a counterexample.

**Scope.** The published home table holds only home rows and padding, and padding is dropped, so a home search cannot return an excluded row ([`padding_never_returned`](../RetrievalSearch.lean)). The cold list can then name a hot post, but home has already returned it and Home Mixer removes the repeat ([`cold_repeat_example`](../RetrievalSearch.lean)). A narrow topic filter can reach the case ([`topic_shortage_example`](../RetrievalSearch.lean)), but that filter is off by default. Corpus sizes are not published.

**What holds.** [`first_dataset_fills`](../RetrievalSearch.lean): with at least k allowed rows, the first dataset returns exactly the best k. [`home_request_contract`](../RetrievalSearch.lean) covers a whole home request.

### training-1

> Losses and labels equal the stated objective, with masks excluding every padded or invalid row.

**Case found.** The continuous loss [multiplies errors by a weight of zero](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/models/loss_recsys.py#L97-L108) to exclude a row. In floating point, NaN times 0 is NaN, so a NaN label in an excluded row would still spoil the sum. [`nan_label_escapes_mask`](../Phoenix.lean) states only that multiplication rule.

**Why it is a missing condition.** Nothing shows that an excluded row can carry a NaN label in this pipeline. The labels were not traced back to their source. The target needs "for finite labels", or a proof that labels are finite.

**What holds.** [`excluded_prediction_ignored`](../Training.lean): with exact numbers, an excluded row's prediction does not affect the loss. Only some of the losses are modelled, so the target stays open.

## Unresolved

### visibility-service-1

> Hydration supplies every fact a rule reads or marks it failed, and failure produces the stated verdict.

**Case found.** In [`hidden_limit`](../Visibility.lean), a failed lookup would have added a second reason to an engagement limit. The result is marked complete and does not list the missing fact.

**Why it does not decide the target.** The failed lookup *is* marked in the input. X's engine [marks a result partial only when a must-have fact failed](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/engine.rs#L321-L335), and this fact is best-effort. It also [stops recording defaults once a limit is set](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/engine.rs#L369-L376). So this follows X's own rule. The target does not say what the "stated verdict" is, and it does not ask for a record of defaults. The case uses `TimelineHomeHydration`, not one of the two levels that filter the feed.

**What holds.** [`verdict_survives`](../Visibility.lean): at a plain level and without a quoted post, a result that relied on no defaults would be the same with the missing facts. How the service fetches facts is not modelled, so the first half of the sentence is untested.

## Not checked

- No Lean build, Rust, Python or JAX run was made for this note. Results described as run come from the checks and notes linked above.
- The source was read from an unpacked copy. `VerifyAll.py` compares that copy with the pinned commit. That comparison was not repeated here.
- The other 64 targets were not reviewed. This note does not say that they are true.
- Theorem names are given without line numbers, because the files are still changing.
