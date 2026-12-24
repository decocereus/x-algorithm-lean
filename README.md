# Lean proofs about X's public For You code

> **Paused checkpoint, December 24, 2026.** This branch includes unfinished drafts and can fail to build. [Main](https://github.com/decocereus/x-algorithm-lean/tree/main) retains the last integrated release. This summary supersedes earlier status text in the drafts.
>
> - [Reply selection](notes/ReplyFeed.md) passed [11 Lean proofs](https://github.com/decocereus/x-algorithm-lean/actions/runs/51522556714) and [separate Rust examples](https://github.com/decocereus/x-algorithm-lean/actions/runs/51524996342). The [direct comparison](https://github.com/decocereus/x-algorithm-lean/actions/runs/51525813143) was cancelled. These are synthetic requests.
> - [Ranking traces](notes/RankSitesRust.md) passed [Rust-only tests](https://github.com/decocereus/x-algorithm-lean/actions/runs/51532269573). The [Lean run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51529682095) failed. [Phoenix replay](notes/PhoenixWitness.md) and [topic hierarchy](notes/TopicHierarchy.md) are unverified.
> - The [full run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51525362429) was cancelled. The separate [December release comparison](https://github.com/decocereus/x-algorithm-lean/tree/023aa102e6bbbfee7328759870a100fb2b08048b/ReleaseComparison/Slots) also has a pending proof check.

This project uses [Lean](https://lean-lang.org/doc/reference/latest/) to check claims about [the code X published on December 18, 2026][repo], commit `706805e`.

**The whole algorithm is not verified.** The theorems cover parts of the published code. Most are about Lean models written by hand, and some are about the exact source text. None shows what X runs in production, predicts how a post will do or proves that a tactic grows an account.

- **New here?** Start with [your first proof](#your-first-proof), or [download the interactive guide](https://github.com/decocereus/x-algorithm-lean/raw/refs/heads/main/x-proofs.html) with the original 37 lessons and open it in a browser.
- **Looking for results?** [COVERAGE.md](COVERAGE.md) lists every module, its findings and its limits.
- **Which claims failed?** The [counterexample review](notes/Counterexamples.md) examines 20 proposed guarantees. It distinguishes contradictions from cases where the guarantee needs a clearer definition or an extra assumption.
- **Checking the work?** [Run it](#how-to-check-this-work), then read [VERIFICATION.md](VERIFICATION.md) for what a passing run means.

## What is in the repository

| Part | What it is |
| --- | --- |
| [Ranking.lean](Ranking.lean), [Pipeline.lean](Pipeline.lean) | The original 37 ranking and 9 pipeline theorems, about a simplified feed. The walkthrough below explains them. |
| `*.lean` in the root | Larger models of retrieval, filters, scoring, visibility, blending, serving, labels and training. [RequestFlow.lean](RequestFlow.lean) and [FeedComposition.lean](FeedComposition.lean) join several of them into one request. |
| [Bridge/](Bridge/README.md), [PythonSource/](notes/PythonBridge.md), [ScalaSource/](notes/SimClusters.md) | Exact upstream text, parsed inside Lean, with proofs about running it |
| [notes/](notes) | One page per topic: results, assumptions and gaps |
| [checks/](checks), [VerifyAll.py](VerifyAll.py) | Comparisons with the upstream source, and the script that runs everything |
| [Inventory/](Inventory) | The list of upstream files, what each claim covers and what is still open |

## Three kinds of evidence

| Kind | What it shows | What it leaves open |
| --- | --- | --- |
| **Model** | A theorem holds for a definition someone wrote by reading the source. | Whether the definition matches the source. |
| **Differential** | That model also agreed with the original code on a finite set of inputs. | Every other input. |
| **Parsed source** | A theorem is about the exact upstream text, parsed by Lean's kernel. | Whether the hand-written meaning given to Rust, Python, Scala or Strato is right. |

Lean checks the reasoning in all three. It cannot check that a person translated the code correctly.

## Before you quote a result

- **Server flags come first.** By default the ranker starts with config sync and DPP off and no debias file. It then returns the scores Home Mixer sent. Results about ranker scoring, debias, dedup or DPP apply only if X set the matching flags. Its launch command is not published. See [ranker startup](VERIFICATION.md#ranker-startup).
- **Passing a filter is not a promise of a place.** It means that a post passed the enabled checks on the data that loaded. A failed lookup can let a post through, and later stages can still drop one. A pushed post skips the organic filters.
- **Position numbers can change.** The blender numbers the feed, but a filter that is off by default can move items and number them again. [FeedComposition](notes/FeedComposition.md#what-does-not-connect) models this. `RequestFlow` alone does not.
- **Exact numbers are not floats.** Many theorems use fractions. X uses `f64` and `f32`, where close scores can tie or swap. See [Numerics](notes/Numerics.md).

## How to check this work

You need the Lean version in [lean-toolchain](lean-toolchain), Python 3.12 or later and `rustc` with edition 2024 support. The Lean files import only the standard library and each other. From this directory:

```sh
python3 -B VerifyAll.py                     # downloads the pinned source
python3 -B VerifyAll.py --source DIR        # offline, with an unpacked copy
python3 -B VerifyAll.py --no-source         # Lean only
```

This takes several minutes and prints the current counts. A pass means that the listed evidence holds, not that the algorithm is verified. `--require-complete` fails while any listed obligation is open. [IntegratedChecks.md](notes/IntegratedChecks.md) covers limits on CPU use and how to read the report.

To run one source comparison:

```sh
python3 -B checks/Filters.py DIR
```

### The original two files only

```sh
lean Ranking.lean
python3 -B check.py
python3 -B check.py --rust
```

The first command checks the original ranking file offline. The second checks both files offline, prints an axiom audit and rejects unexpected axioms or warnings. The third requires Rust with edition 2024 support and fetches 15 source files at the pinned commit, verifies their SHA-256 digests and compiles a small test harness. Use `python3 -B check.py --source /path/to/x-algorithm` instead for a matching local checkout. Scratch files are temporary.

The harness reads weights from the public defaults and their Rust field mapping. It substitutes the standard hash map for FxHashMap and makes the disabled perturbation helper unreachable. It compares the raw weighted sum, converted or cached score and adjusted score on synthetic pools. It uses exact fractions in Lean and f64 in Rust. Handpicked cases include individual inputs, mutual follows, shared authors, cold-start lifts, cached values and network adjustments. Random cases use a fixed seed, and some stress the arithmetic with unrealistic probabilities. They are not user data. Passing is evidence for the transcription on these inputs, not a proof of Rust equivalence.

The original run used Lean 4.37.1 and rustc 1.97.1. All 46 theorems in these two files passed with only the standard axioms propext, Classical.choice and Quot.sound. Across 203 synthetic candidates in 69 pools, all 609 comparisons passed the absolute tolerance of 1e-10. The largest absolute difference was 5.68e-14.

## Third-party code

Some files contain text from X's release, which is under the Apache License 2.0. [THIRD_PARTY.md](THIRD_PARTY.md) lists it and links the license.

## The original 37 lessons

These sections explain the simplified model in [Ranking.lean](Ranking.lean). The theorems still hold for that model. [Later work](#what-later-work-changed) narrows what some of them say about the published code.

The [interactive guide](https://github.com/decocereus/x-algorithm-lean/raw/refs/heads/main/x-proofs.html) has one lesson per theorem. Each lesson changes one ranking decision and shows the math behind it. The examples use synthetic inputs and run locally. To open a lesson directly, add its theorem name to the address of the downloaded file, as in `x-proofs.html#like_interest_delta`.

Start with a claim that could be wrong. "If people are more likely to like my post, will X always give it a higher score?"

Lean checks a mathematical argument. You write down the rule, specify what changes, and ask whether the conclusion follows in every allowed case. If the claim is too broad, one counterexample can settle it. Lean checks the reasoning after you translate the rule. A human still needs to check that translation and whether the rule applies to the feed in question.

## Your first proof

Open [Ranking.lean](Ranking.lean) and find `like_interest_delta`. Read `p` as the predictions for one viewer and one post. Read `c` as the relationship and post type. The letters `l` and `n` stand for changes in two predicted probabilities. The rest stay fixed. The theorem says

    new raw score − old raw score = 0.708 × l − 61.8 × n

A rise in predicted likes from 3% to 4% adds 0.00708. A rise in predicted "Not interested" from 0.10% to 0.12% subtracts 0.01236. The net change is **−0.00528**. Try it in [the calculator](Tradeoff.html). The example uses hypothetical probabilities. X has not supplied these measurements.

In Lean, `{p with favorite := p.favorite + l, ...}` makes a copy with just those changes. The proof opens the scoring definitions with `simp only`. The `grind` tactic proves the algebra, including cancellation of the unchanged terms. Lean's kernel checks the resulting proof. This works for every starting score and every change, including the subset that keeps probabilities between zero and one.

Now read `more_likes_lower_score`. It fixes those two changes and carries the inequality through the score conversion using `offset_order`. That proof concerns fresh scores. A reused score or a later filter could change the outcome. Neither proof says that gaining likes causes dismissals.

## How the feed model fits together

1. For a particular request, retrieval supplies a pool of possible posts. Some come from accounts the viewer follows. Phoenix can retrieve others by similarity. A great post that never enters this pool cannot win a place through this route.
2. Filters remove candidates. Phoenix estimates how this particular viewer might react. A prediction can change with the viewer even when the post and all its public counters stay the same.
3. If the ranker runs with config sync, the weighted VM scorer combines predictions, converts the score, and can reuse a cached result. It can lift a selected post to a target score. It counts stronger posts by the same author, then applies author and network factors.
4. Other ranking and diversity steps can still remove or reorder posts. The ordinary selector takes up to 50. Visibility and conversation filters follow, and at most 35 organic posts remain. The final Home timeline also blends other sources.

Read the [pipeline][pipeline] and [VM scorer][vm] alongside [the shared arithmetic][math]. The public [VM defaults][params] are one configuration. Tests, requests, and the [local fallback][fallback] can use different settings.

## Walkthrough of the 37 ranking theorems

Each identifier below is searchable in [Ranking.lean](Ranking.lean). "Proved" always means inside the stated model. Practical interpretations are hypotheses or limits on what you can conclude.

### Who can see a post?

| Theorem | What Lean checked | How to use it |
| --- | --- | --- |
| `audience_reversal` | In a two-dimensional example, two viewers rank the same two posts in opposite order by dot product. | Compare posts within a defined audience. The example proves a possibility, not that X assigns any particular topic to you. |
| `isolated` | Under the documented attention mask, a candidate cannot directly attend to a different candidate. | Another post can still compete for the same slot later. This says nothing about the whole model being independent. |
| `discovery_default` | With the out-of-network reply exception off, a known non-follower passes this post-type filter exactly when the candidate is neither a reply nor a repost. | For discovery through this route, test a standalone version of a useful answer. A quote can count as an original here. |
| `missing_ancestors` | A reply with no hydrated ancestors fails this filter even when the exception is on. | The system needs conversation context. The author cannot guarantee hydration. |
| `reply_exception` | With the switch on, a qualifying Phoenix reply to a root post with ancestors passes this filter. | "Strangers can never see replies" goes too far. Threads, other routes and settings matter. |
| `served_overlap` | When the served-post filter runs, it passes exactly when no related ID is in the viewer's served set. | A repeat appearance may be filtered before scoring. This gives no universal cooldown. |
| `hard_gates` | In the list model, output rules out self-posts, block or mute flags, missing or over-48-hour ages and non-follower replies or reposts. | No score bypasses those gates on this path. Forty-eight hours is a candidate age limit here, not a post's lifespan on X. |

Sources include the [Phoenix architecture][phoenix], [reply filter][reply], [served filter][served], [social graph filter][social], [age filter][age], [limits][limits] and [feature defaults][flags].

### What changes the score?

The word "reply" has two meanings. Your post may itself be a reply. Separately, X can predict whether a viewer will reply to it. The second is an input to the score. The first can alter its coefficient.

| Theorem | What Lean checked | How to use it |
| --- | --- | --- |
| `like_gain` | Raising just the predicted like probability by d adds 0.708d to the raw score. | The number of likes already displayed on a post is a different input. Counts can matter upstream. |
| `reply_gain` | Raising only predicted reply probability by d adds the applicable reply weight times d. | A one percentage point rise adds 0.05 at weight 5. This is a hypothetical change for one viewer. |
| `mutual_scope` | The reply coefficient is 20 exactly for a mutual follow and a candidate that is neither reply nor repost. Otherwise it is 5. | The same rise adds 0.20 in that case. It does not quadruple the post's score or its reach. Replying to a large account does not itself trigger this. |
| `masked_reply` | Removing the reply prediction makes its previous value irrelevant to the raw score. | A coefficient only helps if the corresponding prediction is used. |
| `copy_vs_reply` | At reply weight 5, a change of d in predicted copying of the post link equals a change of 4d in predicted replies, other inputs fixed. | Test content people want to pass along. You cannot infer four actual replies per copy. The events may move together. |
| `link_gain` | Increasing the predicted probability of opening a link by d adds 0.2d in isolation. | Opening a link differs from copying a post link. This cannot tell you the overall effect of putting a URL in a post. |
| `negative_tradeoff` | When only likes and reports move, an improvement requires 0.708 times the like change to exceed 234 times the report change. | The two events can have very different base rates. There is no conversion between observed counts here. |
| `like_interest_delta` | The exact gain from likes minus the loss from dismissals is the equation above. | Compare how an idea performs with its intended readers. A broad hook could change both probabilities. |
| `more_likes_lower_score` | The worked example strictly lowers the uncached score, including its conversion. | A higher like rate alone cannot certify a better ranking score. |
| `open_gain` | Increasing predicted video opens by d adds 0.005d times predicted continuation seconds. | A zero direct open weight still leaves this term. Compare starts and continued watching separately. |
| `profile_gain` | Increasing predicted profile clicks by d adds 0.01d times predicted visit seconds. | A zero direct click weight does not make visits irrelevant. The profile's effect on actual follows needs measurement. |
| `completion_neutral` | Changing only the completion prediction leaves this score unchanged at completion weight zero. | Finishing a video could correlate with watch time. This result isolates one input. |
| `centered_gap` | Subtracting the same pool mean from two available future-time predictions preserves their weighted difference. | The baseline can change absolute scores. The proof covers one term before later adjustments. |
| `offset_order` | The published piecewise conversion is strictly increasing over exact rationals. | The conversion alone cannot flip two scores. It does change the distance between them. |
| `cached` | Supplying the same cached weighted score makes that step return the same value for any fresh predictions. | A new prediction matters when the scorer uses it. This does not prove a cache duration. |

Sources include [weighted terms and conversion][math], [mutual-follow eligibility][inputs], [weights][weights], [eligibility masks and cache handling][vm] and [parameter values][params]. The special `post_video` field is a prediction. A coefficient of 25 on that field does not award 25 points for attaching a video.

### Why can a strong post still lose?

| Theorem | What Lean checked | How to use it |
| --- | --- | --- |
| `cold_limits` | In the modeled cold-start branch with known data, candidates must be originals, have at most 50,000 author followers, be at most two hours old and have fewer than 200 Home views. | Those conditions alone cannot win a lift. Corpus, language, position, sampling and competing posts matter. |
| `cold_boundary` | With the other gates open, 199 Home views passes and 200 fails. Even one view fails with the position gate closed. | This is a test for eligibility, not a promise of the first 200 impressions. |
| `lift_bound` | A chosen candidate's lifted score is at least its old score and the target. | This step cannot hurt the chosen score. Later competition still matters. |
| `pool_order` | For two distinct posts by the same author, the stronger one gets index zero even if it came second in the list. | "First" refers to score order in this pool. Posting time does not define the index. |
| `first_three` | The first three author factors are 1, 0.625 and 0.4375. | These multiply scores. They are not expected impression percentages. |
| `decay` | Each subsequent factor is strictly smaller and remains above 0.25 in exact arithmetic. | Same-author competition can matter if posts meet in a pool. No minutes-between-posts rule follows. |
| `different_author_can_win` | A score of 1 at author index one loses to another author's 0.7 at index zero. At index zero it would win. | You can lose a place without your underlying prediction getting worse. |
| `discovery_break_even` | At equal author index, an out-of-network score beats an in-network original exactly if three times the first score exceeds four times the second. | Against 0.9, an outsider needs more than 1.2 here. The 0.75 factor also applies to in-network replies and reposts. This is one comparison, not a required engagement increase. |
| `shared_id` | A nonzero ID shared with a previously kept item triggers the modeled deduplication test. | Reusing the same source or media can create competition. Similar wording alone does not prove an ID match. |
| `dpp_contrast` | After one valid pick, a candidate with cosine similarity 1 has zero residual. One with cosine 0 and squared quality above the cutoff beats it at that step. | Distinct material can compete differently. No proof here says which posts the model considers similar. |
| `conversation_tie` | Equal scores do not replace the earlier item in the same conversation. | A reply chain need not occupy multiple feed slots. |
| `convos_subset` | Conversation filtering can only return items it received. | It cannot bring back an eliminated post. This is also a helper for the next proofs. |
| `one_per_conversation` | No two posts in the list model's final output share a conversation key. | A thread's length does not guarantee that many independent placements. X derives the key from ancestors or the original post ID. |
| `must_qualify` | Every returned post was retrieved and passed the modeled pre-ranking, retention and visibility gates. | Diagnose missing distribution separately from poor scoring. Observing low reach cannot identify the failed stage. |
| `organic_limit` | This ordinary list has at most 50 entries before blending, excluding carousel extras. | A post can score well and miss a finite cutoff. Fifty is not a limit on viewers. |

Sources include [cold-start selection][cold], [cold-start settings][flags], [score adjustments][math], [content deduplication][dedup], [greedy diversity selection][dpp], [top-K selection][top] and [conversation handling][convos].

## What later work changed

| Original theorems | What to know now | Read |
| --- | --- | --- |
| `organic_limit` | Fifty is the cut before visibility and conversation filters. The published pipeline then returns at most 35 organic posts. | [FilterComposition](notes/FilterComposition.md) |
| `first_three`, `decay`, `different_author_can_win`, `discovery_break_even` | The author and network factors apply only when the ranker computes the value model. Home Mixer's local score has neither. | [Ranker startup](VERIFICATION.md#ranker-startup), [Scoring](notes/Scoring.md) |
| `open_gain`, `profile_gain`, `centered_gap` | The local score leaves out these three terms. | [Scoring](notes/Scoring.md) |
| `centered_gap` | The term's own gap stays fixed, but the network factor comes later. A third post can move the mean and swap two very close scores. | [ScoreComposition](notes/ScoreComposition.md) |
| `offset_order`, `decay` | Both are strict for exact fractions. In `f64`, close scores can tie and the author factor stops falling. | [Numerics](notes/Numerics.md) |
| `isolated` | This is the documented mask. In one documented ranking setup, the serving kernel lets candidates see each other once a user has 127 valid recent events. | [Phoenix](notes/Phoenix.md) |
| `shared_id`, `dpp_contrast` | These are single steps of dedup and DPP. The full stages are now modeled, and both need server flags. | [Reranking](notes/Reranking.md) |
| `cold_limits`, `cold_boundary`, `lift_bound` | The draw and target slot are now modeled. In Home Mixer, a pool of 15 or fewer gets no lift. | [Reranking](notes/Reranking.md) |
| `hard_gates`, `must_qualify`, `one_per_conversation` | These cover ordinary organic posts in the list model. A pushed post skips those filters and can also appear in a carousel. | [RequestFlow](notes/RequestFlow.md), [FeedComposition](notes/FeedComposition.md) |

## What remains outside the proof

This section is about the original files only. [COVERAGE.md](COVERAGE.md#limits) lists the limits of the whole project.

The main arithmetic covers all 31 entries of `weighted_terms` at the pinned ordinary weighted defaults. It simplifies zero coefficients and assumes finite inputs. It treats effective predictions after any eligibility masking and user adjustment as inputs. A missing contribution is zero. Future-time centering enters as a supplied value. The list model assumes unique post IDs, known follow status, consistent relationship flags and whole-second ages. Its optional target is supplied for at most one selected candidate. It assumes no extra author bonus, no class overrides, no score changes after the modeled adjustments, and no carousel extras.

The retrieval and attention proofs use the documented mathematical rules. They do not verify the trained neural networks. The cold-start proofs do not verify random sampling. The list model takes remaining filter decisions as inputs. It does not execute the full DPP algorithm, moderation services, ranking experiments, page rerankers, ad blending or the final delivery system. The separate collision, mask and DPP lemmas cover only the indicated steps. The main proof also excludes alternative multiplicative scoring, special request types and the local fallback. X [describes omitted files and runtime configuration][omissions]. Even a proof covering all public code would leave actual audience behavior and follower growth as empirical questions.

## What to measure next

For discovery, compare pairs of similar topics and randomly alternate which gets a standalone explanation and which gets a reply in a relevant discussion. Keep time windows and formats comparable. Track non-follower impressions if available, profile visits and follows per 1,000 impressions over the same interval. Treat missing analytics as missing. Compare several pairs and record thread audience differences. A large parent account can confound a reply comparison. If only account-level follows are available, avoid attributing them to individual posts. This is a proposed test. No account experiment was run.

[repo]: https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122
[omissions]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/README.md#experiments-and-configuration
[pipeline]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L479-L581
[vm]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/value_model.rs#L76-L320
[math]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/xai-value-model/scoring.rs#L59-L524
[params]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/params.rs#L1-L337
[fallback]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scorers/value_model.rs
[phoenix]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/README.md#L115-L234
[reply]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/oon_retweet_reply_filter.rs#L14-L30
[served]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/previously_served_posts_filter.rs
[social]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/author_socialgraph_filter.rs
[age]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/age_filter.rs
[limits]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/config.rs#L19-L41
[flags]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs
[inputs]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/xai-value-model/inputs.rs#L21-L25
[weights]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/xai-value-model/weights.rs#L59-L148
[cold]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scorers/author_cold_start.rs#L240-L388
[dedup]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/content_dedup.rs#L15-L115
[dpp]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/dpp.rs#L128-L337
[top]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/selectors/top_k_score_selector.rs
[convos]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/dedup_conversation_filter.rs
