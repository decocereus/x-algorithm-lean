# VisibilityGuards: compiled guards never reject a rule that holds

X compiles each visibility rule to a guard at start-up: two 64-bit words, up to two labels and an `exact` bit. The engine skips a rule when its guard rejects the post. A wrong guard would silently lose a drop. This is about that compiler and what it depends on, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. The kernel parses the published Rust, an evaluator runs it down to the bits, and the runs are proved to be right.

```sh
python3 -B checks/VisibilityGuards.py /path/to/x-algorithm
```

The check needs Lean 4.37.1 with `leanc`, `rustc` and the Python standard library. It takes about a minute, somewhat more on a busy machine. No `sorry`, no `native_decide`, only Lean's three standard axioms. A [second reader](#the-review) checked it, extended it and closed visibility-rules-2. A [third reader](#the-second-review) checked that.

## What is proved

| Result | Theorem |
|---|---|
| The guard compiler, both functions that collect facts, the label test and the full evaluation all return, on every rule and context | `computed` |
| What they return is what `Visibility.lean` says | `computed_model` |
| **If the guard skips a rule and nothing the rule reads failed to load, evaluating the rule gives `False`** | `never_rejects` |
| If the guard is `exact` and does not skip, evaluating the rule gives `True` | `exact_holds` |
| Both hold in each of the two passes over a post, with the contexts and masks of that pass | `post_pass`, `author_pass` |
| They hold for the 41 rules of `TimelineHome` and the 66 of `TimelineHomeRecommendations`. 20 and 44 of the guards are exact | `timeline_home`, `timeline_home_recommendations` |

The first five are for every `Rule` of `Visibility.lean`, not only those of the two levels: any nesting of conditions, any label, any action. They cover every request, author, post, placement and set of failed lookups. The post ID must be less than 2^64.

### With the engine

[DecisionEngine](DecisionEngine.md) runs `fold_post` from its text and assumes `Agrees`: guards are right and leaves read and test what `Visibility.lean` says. `linked` is its `World` with the text embedded here in the place of the assumed functions.

| Result | Theorem |
|---|---|
| All of `Agrees` holds, for every list that `decodeRules` reads | `agrees` |
| `fold_post` returns `PostRules.evaluate` | `fold_post_linked` |
| Both timeline levels withhold a post exactly when one of their drops applies, and what `TimelineHome` withholds `TimelineHomeRecommendations` withholds | `timelines_linked` |
| For every context with a post and no quoting author there are requests and compiled policies that meet the assumptions | `linked_met` |
| **From the two published lists: `named_policy` panics on one of them, or both policies return, and what `TimelineHome` withholds `TimelineHomeRecommendations` withholds. Both answers are complete or both are partial** | `recommendations_drop_home_drops` |
| **The same without a panic: with X's own start-up checks and names, `TimelineHome` and then `TimelineHomeRecommendations` are built, and the inclusion holds for every request** | `served_recommendations_drop_home_drops` |
| For any numbering of the labels, every context without search facts is a request with `search: None` | `timeline_request` |
| For every such context there is such a request on which both levels, built with X's checks and names, run to the end | `both_levels_run` |
| Both levels drop a post by a blocked author. Only recommendations drops one by an author flagged as adult | `both_occur` |
| Without the drop of blocked authors in the recommendations lists, the inclusion is false | `needs_block_drop` |

In `timelines_linked` the two runs may have different failed lookups, but must see the same values. The request facts are not arbitrary here: they are what the parsed `request_facts` returns for the field `used_facts` of the compiled policy.

An integrator should use `recommendations_drop_home_drops` for the two levels, and `agrees` for any other theorem of `DecisionEngine.lean`. `GuardProof/Agrees.lean` has the parts: `linked_reads`, `linked_sees`, and `linked_guard`, which is the hypothesis of `GuardRight.of_guard`.

What is assumed:

- `Shows q c`: the engine's request `q` is the context `c`. This says what is being evaluated.
- In the theorems that name it, `Compiles`: `named_policy` did not panic at start-up. There `rule::validate`, `Rule::is_user_only` and `interned_name` are arbitrary functions, so a panic cannot be excluded.
- In `served_recommendations_drop_home_drops` and `both_levels_run`, that `GuardProof/Registration.lean` has these three functions and `rule_name` right. They are transcribed by hand, not parsed. With them, `registers` proves that neither level panics. The check runs X's own code on the lists of all 14 levels: it does not panic, and it gives the first three levels the same 59 names in the same order.

## From text to theorem

1. `GuardProof/SourceCompiled.lean`, `SourceRules.lean` and `SourceModels.lean` hold 190 items from 16 files, copied byte for byte. They include all 66 `u64` constants of `compiled.rs`.
2. `GuardProof.parseItem` adds to the parser of `Bridge` what these files need. It refuses a write inside an expression, `?` where the evaluator would leave the wrong function, and what [the review](#the-review) lists.
3. `GuardProof/Semantics.lean` evaluates the trees. A shift, sum or product that leaves 64 bits has no value, and no theorem holds of a run without a value.
4. `GuardProof/Program.lean` links the items under their Rust names. `enum_variants` compares the variants of 15 enums with their declarations. `patterns_named` shows that each of the 412 paths in a pattern is the full name of a variant. A misspelt one would be a variable in Rust.
5. `GuardProof/Encode.lean` says which Rust value stands for each rule, request, author and post. `covered` shows that every rule has one. `GuardProof/Covers.lean` shows that the encoding leaves nothing out: any numbering of the labels, any set of labels that `LabelSet::insert` can keep, and any answer of `CountryLists::match_viewer` for which a request without a two-letter country is on no list and a logged-out viewer has no account country.
6. `Compile`, `CompileRule` and `RuleGuard` run the guard compiler, `Request` and `Candidate*` the facts, `UserLeaves` and `PostLeaves*` the conditions, `Evaluate` and `Group` the full evaluation. `Bits` relates the 64-bit test to the sets of facts in `Visibility.lean`, whose `guard_sound` gives the result.
7. `Convert`, `Linked`, `Agrees` and `Requests` connect this to `DecisionProof`. Its evaluator writes values in another notation, and `conv` translates them.

Failures: `never_rejects` needs `failed` to be disjoint from what the rule reads. `fold_from` tests just that before it trusts a guard, and otherwise evaluates the rule in full. `DecisionEngine.lean` runs that branch.

## What the check does

- The 16 upstream files with embedded items, and every other file it reads, must match their SHA-256 hashes, and each embedded item must be in the `impl` block that it claims. Altered copies of all items fail.
- Declarations, macros and derived equalities that the linking relies on are pinned by text. So are the lines that give a timeline request no `SearchContext`, a judged post no quoting author, and `request_facts` the mask of the policy.
- X's own files are compiled by `rustc`, and the evaluator runs on the same input. They agree on the guards of every rule of every level, on both words of facts for three masks, and on 153,600 label tests and full evaluations in 520 random cases. Every fourth case has `search: None`. Guards skipped 138,852 of these, never a rule that held.
- `named_policy` of the published Rust returns for the lists of all 14 levels, with one list of names. Up to the timeline levels, the names are those of `GuardProof/Registration.lean`.
- 17 edits to the text are made on both sides. Lean and `rustc` still agree, and each edit changes some result. 11 of them make guards wrong, and the comparison sees it.
- The parser refuses 9 edits that the evaluator would misread or does not support. It accepted five of them before the review.

The script does not compile the modules with the proofs. `VerifyAll.py` does.

## Limits

- **The meaning of Rust is a definition.** It is compared with `rustc` on the cases above. It ignores types: integers of every unsigned width have the bounds of a `u64`. `debug_assert!` is left out.
- **The parser is reviewed, not proved.** Nothing proves that it follows the grammar of Rust.
- **Encoding.** That a value in `Encode.lean` is what X's service holds is read off the type declarations and tested, not proved.
- **Country lists.** `CountryLists::match_viewer` is not parsed. Its result is an input. `any_countries` shows which results are covered. The comparison with `rustc` runs X's function.
- **Label sets.** The lookup in a `LabelSet` is run from its text. How labels get into one is not run, but `any_labelSet` covers every set that can result. Label numbers may be any numbering without repeats.
- **Muted keywords** are matched by an unpublished crate. The matcher is an arbitrary function here.
- **Search.** `SearchContext::default` is derived in Rust and written out by hand in `Program.lean`. The check pins the declaration and compares the result.
- **Unpublished types.** `TakedownReason` and `ConversationControlArm` come from crates that X did not publish. Their variants are those that the published code names.
- **Two evaluators.** The engine runs in that of `DecisionProof`, guards and conditions in this one. No theorem compares the two on the same function.
- **Callers.** That the service passes `policy.used_facts` to `request_facts` is read in `engine.rs`, not run. The same holds for the callers that build a request. Repost merging and the separate pass over a quoted post are not covered.
- **Posts that never load.** `fold_post` runs only on a post that was found. What happens to one that is missing, deleted or not loaded is decided before it, in `post_evaluator.rs`, and does not depend on the level. That code is not run here. `TimelineRules.home_subset_hydrated` covers it in a model written by hand.
- **Equal facts means one request.** The model gives both levels the same values. Home Mixer sends in-network posts to one level and the others to the other, in two calls. Two separate calls may load different ones, among them rule switches and client capabilities, which are resolved for each level. `separate_lookups_differ_source` in `DecisionEngine.lean` has an example with different failures, where only `TimelineHome` drops the post.

## Obligations

### visibility-rules-2: closed

> TimelineHomeRecommendations drops every post that TimelineHome drops on equal facts.

`recommendations_drop_home_drops` is this statement for the published text of the two lists, `named_policy`, `fold_post`, the guards and the conditions. It covers every post, viewer, author, label numbering, country match and set of failed lookups, with and without a search context. "Equal facts" is one request with one set of failed lookups. It needs no hypothesis about start-up: if a policy cannot be built, X serves nothing. `served_recommendations_drop_home_drops` shows that this case does not arise with X's own checks and names.

### visibility-rules-1: open

The part about guards is proved for every rule. The part about the most severe action is proved for lists that only drop, or blur without an age prompt, and have no experiments. Other levels use more actions, which `DecisionEngine` tests but does not prove.

`Inventory/Audit.lean` lists `GuardProof.parseItem`, and the claims are `source`.

## The review

A second reader compared the encoding and the linker with the upstream files and tried to break the parser.

**One gap was real.** The first version covered only requests with a `SearchContext`. X sets one only for `FilterSearch`, and neither timeline level is served there. So `timelines_linked` said nothing about any real timeline request. `World.bare` now decides whether default search facts are written as `None`, and all theorems hold for both. `SearchPreferences::default` is embedded.

**Five kinds of valid Rust were accepted and misread.** None occurs in the embedded text, so no theorem was wrong. All are refused now.

| Text | Before |
|---|---|
| `#[cfg(test)]` twice, or before `;`, `use` or `debug_assert!` | The wrong piece was removed |
| `#[cfg(test)]` twice on an arm of a `match` | The arm stayed |
| `use A as B;` in an inner block | It changed the whole function |
| A closure passed on as a value under the name of a function or parameter | The other meaning ran |
| `!1u8`, `1u8 << 9` | Computed in 64 bits |

**The other questions had no finding.** Every answer about countries and every label set that can occur is covered. A post is judged with `quote: None`, so excluding a quoting author loses nothing. Failed lookups may be any set, and both levels are then partial together. The theorem is about the published lists themselves, not about lists assumed to compile.

In a separate trial, single edits to the embedded text broke the proofs: `safe_search: false` as the default, `acc.must_hold` alone as the mask, `union` for `intersection` in `truth_of`, and `!=` in the test for one's own post. That trial is not part of the script.

## The second review

A third reader compared what the second had added with the upstream files: the stricter parser, `typedDefault`, `search: None`, `Covers.lean` and the theorems from `no_search` on. **visibility-rules-2 is rightly closed**, for one request with equal facts.

- **Search.** Only `FilterSearch` calls `with_search`, and both timeline levels have `filter_search: None`. So `bare` is the real case, and the theorems hold for both.
- **Labels and countries.** `any_labelSet` and `any_countries` have the premises that `LabelSet::insert` and `match_viewer` guarantee, and no others. An account country replaces the country of the request only if there is one.
- **Missing lookups.** Any set of failed lookups is covered. A post that did not load at all is outside the theorem, which the note did not say. It does now, under [Limits](#limits).
- **The panic case was the weak point.** `recommendations_drop_home_drops` allows a panic and then says nothing. The only proof that start-up can succeed used invented names, one for each rule. X gives several rules one name, which takes another branch of the check for rules wired twice. The theorem was true, but only the run in `rustc` showed that it applies to X. `registers` and `served_recommendations_drop_home_drops` now prove it, and `both_levels_run` uses X's names and `search: None`.
- **Parser.** No fault found in the five refusals.

**Not reviewed:** what the third reader added, `GuardProof/Registration.lean` and the two theorems that use it. The check compares its names with `rustc`, but not its `validate` and `is_user_only` one by one.
