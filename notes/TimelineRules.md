# TimelineRules: the two timeline levels and the hydrators that ask for them

This answers two questions about visibility at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. The proofs start from the published text of the rules and the hydrators. The rule engine is still a hand-written model.

```sh
python3 -B checks/TimelineRules.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about 50 seconds. No `sorry`, no `native_decide`, only Lean's three standard axioms. An independent review closed candidate-hydration-2 and left visibility-rules-2 open. See [Obligations](#obligations).

## Does `TimelineHomeRecommendations` drop everything `TimelineHome` drops?

**Yes, on the same facts.** The recommendations lists are the home lists with 13 more author rules and 12 more post rules after them (`published_prefix`). Every rule of both levels drops or blurs, so no added rule can turn a drop into something milder.

| Case | Result | Theorem |
|---|---|---|
| Any post: standalone, quoted, a repost or an original | Holds | `home_subset` |
| The two evaluations failed on different lookups, but read the same values | Holds | `home_subset` |
| A post that was not found, was deleted or could not be loaded | Dropped at both | `home_subset_hydrated` |
| What Home Mixer does with the answer (`should_drop_action`) | Holds | `home_subset_caller` |
| The author of a quoted post, on the author rules alone | Holds | `home_subset_author` |
| A repost merged with its original, same values and same failures | Holds | `merged_subset` |
| A repost merged with its original, different failures | **Can fail** | `merged_needs_same_failures` |
| Two calls that look the facts up separately | **Can fail** | `separate_lookups_differ` |

The converse is false: recommendations also drop a post whose author is flagged as adult (`home_subset_strict`).

"Same values" is about what a rule reads. A failed lookup reads as a default, such as "no block". That is why the last row can fail. If only the recommendations call loses the edge that says the viewer blocks the author, `TimelineHome` drops the post and `TimelineHomeRecommendations` shows it. `home_subset_leaves` gives the exact condition: the conditions of the home rules must read the same values in both calls.

Only `EvaluateTweets` and `FilterSearch` merge a repost with its original. Home Mixer calls `FilterTweets`, which does not. Its hydrators ask about the original as a separate post.

## Which level does each hydrator ask for?

`for_you_contract` states this and the next section for `VFCandidateHydrator` in one theorem about the parsed `hydrate`.

| Post | `VFCandidateHydrator` (For You) | `VFFollowingCandidateHydrator` |
|---|---|---|
| Candidate with `in_network == Some(true)` | `TimelineHome` | `TimelineHome` |
| Any other candidate, also with `in_network` missing | `TimelineHomeRecommendations` | `TimelineHome` |
| Original of a repost | `TimelineHome` | `TimelineHome` |
| Quoted post | `TimelineHomeRecommendations` | `TimelineHome` |
| Ancestor, tombstoned or not | `TimelineHomeRecommendations` | `TimelineHome` |

- `VFCandidateHydrator` makes at most one call at each level (`for_you_requests`). `VFFollowingCandidateHydrator` makes at most one in all (`following_requests`).
- The IDs in a call are increasing, so none repeats. An empty list makes no call.
- The level of the original does not depend on whether the repost is in network, and the level of a quote does not depend on whether the quoting post is.
- Both calls go to one client. `EnableXaiVfClient` picks it.

## Who wins when a post is in both calls?

**The `TimelineHome` entry, whatever it says** (`overlap`). An error counts as an entry. The recommendations entry is used only when the `TimelineHome` reply has none for that post.

- If the `TimelineHome` reply has a verdict for a candidate, that verdict and its reason are what is written (`overlap_written`). The two replies can disagree (`overlap_occurs`).
- On identical facts this can only show more, never less (`overlap_relaxes`).
- So a quoted post is judged by what else is in the batch. If recommendations drop it, the quoting post is hidden. If the quoted post is also an in-network candidate, or the original of someone's repost, `TimelineHome` answers for it and the quoting post can be shown. An error from that call has the same effect (`quote_depends_on_batch`).
- An error for the candidate itself leaves it unjudged, and also discards what is known about its ancestors, quote and original (`own_error`).

`shown_iff` carries this to the two visibility filters. It uses the model in `VisibilityFlow.lean`, which `patch_model`, `patch_source` and `results_carried` now tie to the parsed hydrators.

These are facts about the code. The proofs do not say how often they occur or whether they are intended.

## From text to theorem

1. `TimelineProof/Source.lean` holds 107 items, copied byte for byte. They are the 84 constants that the two levels reach, the functions that build and list them, `SafetyLevel::spec`, and the functions of both hydrators.
2. The kernel checks that the parser turns each text into its syntax tree. The lists of `levels.rs` use `Bridge.parseItem`. The rest needs `TimelineProof.parseItem`, which adds `all![..]`, `any![..]`, `async fn`, `const fn`, `dyn A + B`, enums and struct patterns. It refuses Rust that the evaluator would run and get wrong (`faithful`).
3. `TimelineProof/Semantics.lean` evaluates the trees. An `async fn` gives a value and a log of client calls.
4. `level` runs `spec`, `lists`, `row` and every constant. The kernel computes that the result equals the tables of `Visibility.lean` (`home_level`, `recommendations_level`).
5. `hydrate_source` and `following_source` give the value and the calls of each hydrator for every batch, query and pair of clients.

## What the check does

- 72 upstream files must match their SHA-256 hashes.
- Each embedded text must be in its file once. Every constant the levels reach must be embedded, and no other rule file may define the same name. 214 altered copies are rejected.
- X's rule files are compiled. rustc and the parsed text give the same 41 and 66 rules, printed in full.
- X's compiled engine judges 3,000 random posts at both levels, with separate failed lookups. `TimelineHome` withholds 2,113, and all of them are withheld by recommendations. Both exceptions in the table above also occur in the compiled engine.
- Both hydrators are compiled and run on 240 batches with two scripted clients. 139 ask for some post at both levels. Lean gives the same calls, results and written fields.
- 9 edits to the rules and 16 to the hydrators are made on both sides. Lean and rustc still agree, and each edit changes the result. Ten more edits are refused by the parser, seven of them because the evaluator would misread them. Two others parse and have no value.

In a separate trial, four edits were compiled with the proofs. Removing `AUTHOR_STATE_DROPS` from the recommendations lists breaks `recommendations_level`. Swapping the order of the overlap, asking for quotes at `TimelineHome`, or using `TimelineHome` for both calls breaks the proofs in `Hydrate.lean` or `Hydrators.lean`. That trial is not part of the script.

The script does not compile `Levels.lean`, `Hydrators.lean` or `TimelineRules.lean`. `VerifyAll.py` does.

## Limits

- **The engine is a model.** How rules are ordered and folded, what each condition reads, and how failures are recorded come from `Visibility.lean`. `checks/Visibility.py` compares it with X's compiled engine on random cases. That is testing, not proof.
- **The meaning of Rust is a definition.** The evaluator is compared with rustc on the cases above. It ignores types and treats IDs as natural numbers.
- **The parser is reviewed, not proved.** `Inventory/Audit.lean` accepts `TimelineProof.parseItem`, so the tables and both hydrators are claimed as `source`. Nothing proves that it follows the grammar of Rust.
- **Names.** `use` lines are read by the check and not by the parser. Which constant a name means is therefore an assumption. The published macros `all!`, `any!` and `conds!` are expanded by a Lean function, and their text is pinned.
- **Left open.** The theorems hold for any clients, viewer context, error text and default candidate. They assume that a client returns at most one entry per ID, as a `HashMap` does, and that a call finishes.
- **Not covered here:** the inside of the two clients, when the pipeline calls `update` and `apply`, how the filters split a list, and hydration inside the service. The order in time of the two concurrent calls is not claimed. A level is only read from rows without an experiment, and neither level has one.

## Obligations

### candidate-hydration-2: closed

`for_you_contract` covers each part of it for every batch: the two levels, the posts asked for at each, and which reply wins on overlap. It is about the published text of `hydrate`, run by the evaluator above. "In network" is `in_network == Some(true)`, which is what the code tests.

The review found that the parser accepted Rust that the evaluator got wrong without getting stuck: a write through another name for a `&mut` parameter, a loop over a `&mut` slice, a call that gets such a parameter, `collect` into a set, and an enum variant behind `cfg`. A pattern `Self::A` did not match the value `E::A`. None of this occurs in the embedded text, so no theorem was wrong. The parser now refuses the first five, and the last has no value.

### visibility-rules-2: open

The obligation says that one level *drops* what the other drops. The lists and rules are parsed text, but the code that turns them into a drop is not. `PostRules.evaluate` in `Visibility.lean` was written by hand, and random tests do not close that gap. So `home_subset` and the theorems around it are claimed as `differential`.

To close it, run `PostPolicy::fold_post` from its text and prove `withheld_applies` for it: for a level whose rules all drop or blur, the verdict is `Withheld` exactly when the condition of some drop holds. This must cover every context, with and without failed lookups. The rest of `home_subset` then carries over. These functions are needed:

- `rules/engine.rs`: `Policy::gated` (the sort by severity), `PostPolicy::gated`, `fold_post`, `fold_from`, `evaluate_with_request_facts`, `Decision::step`, both `finish`, and `named_policy` with what it calls
- `rules/rule_spec/compiled.rs`: `RuleGuard::compile`, `rejects_labels`, `compile_cond`, `compile_leaf`, `GuardAcc::and` and `or`, `request_facts`, `candidate_facts`. A guard that skips a rule wrongly would lose a drop, so this needs the part of visibility-rules-1 about guards, for the rules of these two levels.
- `rules/rule_spec/observed.rs`: `evaluate_rule`, `evaluate`, `group`, and `Truth` with `truth_of`
- `rules/rule_spec/predicates.rs`: `holds` and `requirements` for the leaves that occur
- `rules/action_kind.rs` and `rules/context.rs`: `severity`, `suppressed_by`, `for_post`, `for_post_author` and the accessors
- `RuleAction::complete` for a drop and a blur

The evaluator would need `u64` bit operations, `&mut self` methods, `continue`, `break` and guards in `match`.
