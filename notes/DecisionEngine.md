# DecisionEngine: the rule engine, run from its published text

This is about how `visibility-filtering/rules/engine.rs` turns a list of rules into a verdict, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. The kernel parses the published Rust, an evaluator runs it, and the runs are proved to give what `Visibility.lean` says. The guard compiler and the leaf conditions are not parsed. They are assumptions, listed below.

```sh
python3 -B checks/DecisionEngine.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes one to three minutes, depending on load. No `sorry`, no `native_decide`, only Lean's three standard axioms. An [independent review](#the-review) covered the engine, the parser and the evaluator, but not what the reviewer added.

## What is proved

All of it is for any list that `decodeRules` reads: rules that drop, or that blur without an age prompt, in rows without an experiment. Both timeline levels are such lists.

| Result | Theorem |
|---|---|
| `named_policy` panics or returns the two lists sorted by severity, ties in published order, each rule with its name and compiled guard | `named_policy_built` |
| `PostPolicy::fold_post` returns `PostRules.evaluate`: verdict, rule that decided, and unreliable or evaluated | `fold_post_source` |
| `Policy::evaluate_with_request_facts` on the author list returns `PostRules.evaluateUser` | `evaluate_user_source` |
| `fold_post` withholds a post exactly when the condition of some drop holds | `withheld_applies_source` |
| If `fold_post` withholds a post on the published `TimelineHome` lists, it withholds it on those of `TimelineHomeRecommendations` | `home_subset_source` |
| That fails if only the second call loses a lookup: it then shows a post that the first withholds | `separate_lookups_differ_source` |
| The text of `MUST_HAVE` computes the set of `Visibility.lean`, which the engine is given | `must_have_source` |

Each result covers every request, every set of failed lookups and all bits of request facts, under the assumptions below. In `home_subset_source` the two calls may have different failures, requests and facts, but must see the same values. `separate_lookups_differ_source` shows why: in one world, a viewer blocks the author, and only the second call fails to look that up.

The results have the form "from some depth of calls on". The evaluator bounds the depth because `evaluate` and `group` call each other. The bound depends on the lists only, not on the request.

## What is assumed

`World` holds every function that the text calls and that is not parsed. Its fields are arbitrary. `Agrees` is all that the theorems assume of them, for one request:

| Assumption | About | Meaning |
|---|---|---|
| `reads` | `UserLeaf::requirements`, `PostLeaf::requirements` | Each leaf names the nodes that `Visibility.lean` says it reads |
| `author`, `post` | `UserLeaf::holds`, `PostLeaf::holds` | Each leaf holds on the engine's context when it holds in `Visibility.lean` |
| `authorGuards`, `postGuards` | `RuleGuard::compile`, `rejects_labels`, `candidate_facts`, `Viewer::user_id` and the request facts | `GuardRight`, next |

`GuardRight` is asked of each rule, on any set of used facts that covers what its guard tests:

- The guard has the requirements and the kind of its rule.
- `keeps`: if none of the nodes that the rule reads failed, the guard rejects no rule that holds. **This is the condition about wrong rejections.** It is left to the proof about compiled guards.
- `exact`: if none of those nodes failed, a guard marked exact lets through only rules that hold.

Nothing is asked of a guard when a node of its rule failed. The parsed code then does not trust it. `GuardRight.of_guard` gives an easier target: it is enough that the compiled guard has the requirements, kind and exact flag of `Rule.guard` in `Visibility.lean` and blocks exactly when `Guard.passes` is false.

This module leaves `rule::validate`, `Rule::is_user_only` and `interned_name` unspecified. If one stops the service at start-up, these theorems say nothing about a response. [VisibilityGuards](VisibilityGuards.md#the-second-review) supplies a hand transcription of the checks and proves that both timeline policies start successfully under that model.

**The assumptions can hold together,** for the published rules and for every set of failed lookups:

- `assumptions_met`: for every context there is a world in which both levels compile and `Agrees` holds. Its guards block nothing and are never exact.
- `guarded_assumptions_met`: the same with guards that do their work. Each rule has the exact flag of `Rule.guard` and is blocked exactly when `Guard.passes` is false.
- `edge_agrees`: one world serves every set of edges and failures, since its conditions read the request.
- `starts_compiles`: both levels compile for any guards, facts and conditions, if the start-up checks pass and names are handed out.

None of this says anything about X's guard compiler or leaves.

**One limit of `post`.** `for_post` builds a context without a quoting author. X's `IsSelfQuote`, `AuthorBlocksOuterAuthor` and `OuterAuthorFollowsAuthor` are then false. So with X's leaves, `post` can only hold for a `c` on which these three are false, for example one with `c.quote = none`. A proof of `Sees` for X's code should take that as its case.

## From text to theorem

1. `DecisionProof/Source.lean` holds 59 items from nine files and `DecisionProof/MustHave.lean` 16 more, copied byte for byte.
2. `DecisionProof.parseItem` adds to the parser of `TimelineProof` what the engine needs: bit operations, `|=`, `#[cfg(test)]` and `#[cfg(not(test))]`, `panic!`, `assert!`, `debug_assert!`, a few patterns, and `use`, `const` items and `while let` inside a block. The tree is that of the service, not of its unit tests. It refuses Rust that the evaluator would run and get wrong (`faithful`).
3. `DecisionProof/Semantics.lean` evaluates the trees, with `&mut`, `return`, `break`, `continue` and panics as results of their own. A run that the evaluator does not understand is `stuck`, and no result above holds of a stuck run.
4. `DecisionProof/Engine.lean` links the functions. A call is looked up by the type of its receiver. `MustHave.lean` does the same for `MUST_HAVE`, `is_best_effort`, `Hydrator::spec`, the builders of `NodeSpec` and `Stake::tier`.
5. The other modules run the text on arbitrary requests. `Loop.lean` has the loop of `fold_from`, `Step*.lean` has `Decision::step`, `Finish.lean` both `finish` functions, `Gated.lean` and `Order.lean` the sort, and `Construct.lean` has `named_policy`.
6. `DecisionEngine.lean` puts them together with `Visibility.lean` and `TimelineRules.lean`.

Both `debug_assert!`s of `finish` are shown never to fire on these lists.

## What the check does

- 15 upstream files must match their SHA-256 hashes.
- Each embedded item must be a whole upstream item in the `impl` block that the linker gives it, and not test code. 150 altered copies are rejected.
- The `use` lines, declarations and calls that the linking relies on are pinned by text. One of them says that `Experiment` has no variants outside tests.
- The upstream functions are compiled by `rustc` around small stand-ins for the assumed code. The evaluator runs with the same stand-ins. Both give the same result or both panic on 1,500 random pairs of lists, with random guards and failures, and on 700 random calls of `Decision::step` and `finish`. These use every kind of action, not only drops and blurs.
- 10 edits to the text are made on both sides and run on a third of the cases. Lean and `rustc` still agree, and each edit changes some result.
- The parser refuses 10 edits that the evaluator would misread.
- Each token of the embedded items is left out in turn, 5,475 in all (every eighth of the long `spec`). The parser then refuses the text or gives another tree. Commas, the `const` of `const fn`, the `&` of a pattern and the messages of panics are excepted. Test-only code is removed first.
- `rustc` computes `MUST_HAVE` and the tier of all 44 nodes from the upstream text. Lean agrees, also on 6 edits. Five change the set, and one gives each node another stake of the same tier.

The script does not compile the modules with the proofs. `VerifyAll.py` does.

## Limits

- **The assumed code.** Nothing here shows that X's guards, leaves and fact bits satisfy `Agrees`. `VisibilityGuards.agrees` does.
- **The meaning of Rust is a definition.** It is compared with `rustc` on the cases above. It ignores types, and an integer has no upper bound.
- **The parser is reviewed, not proved.** Nothing proves that it follows the grammar of Rust.
- **`MUST_HAVE`** rests on two facts said by hand: `Hydrators::of(h)` is the bit at the position of `h` in the parsed `enum`, and `Hydrator::VARIANTS` lists the variants in that order. The check pins the text of both and compares the result with `rustc`. What a nested item and `while let` mean is defined in `MustHave.lean`, not in the evaluator.
- **Names.** Which item a name means is an assumption that the check pins by text.
- **Other actions.** Tombstones, label interstitials, soft interventions, limited engagement and blurs with an age prompt are parsed where `Decision::step` and `ActionSpec::complete` handle them, and tested. They are not proved. `LimitedEngagement::add`, `fosnr_reason`, `appeal`, `public_interest`, `emergency_dynamic` and `step_gated` are not embedded, and a run that reaches one is stuck.
- **Callers.** What admits a post, plans its lookups, fills in the country lists or merges a repost with its original is not covered. Nor is the context of an author with a quoting author.

## Obligations

### visibility-rules-2: closed in VisibilityGuards

This replaces the hand-written engine by its text, except for the assumed code. [VisibilityGuards](VisibilityGuards.md) did the rest:

1. It runs `RuleGuard::compile`, `rejects_labels`, `compile_cond`, `compile_leaf`, `request_facts` and `candidate_facts` from their text, and proves `GuardRight` for the rules of both levels.
2. It runs `holds` and `requirements` of the leaves, and proves `Reads` and `Sees`.
3. A second reader reviewed it and added the case of a request without a search context.

`engine-construction` and `engine-must-have` are `source` claims. `engine-evaluation` stays `differential`, because it rests on `Agrees`. The claim that discharges the obligation is `recommendations-drop-home-drops` of `VisibilityGuards`.

## The review

A second reader compared the embedded text, the linker, the evaluator and the statements with the upstream files, and tried to break the parser.

**The correspondence holds.** The author pass sees the failures that author rules read, `finish` sees all of them, and the post pass continues from the state of the author pass, as in `fold_post`. No premise is contradictory.

**Four holes in the parser are closed.** None affected an embedded item: the 59 syntax trees are unchanged.

| Text | Before | Now |
|---|---|---|
| `#[cfg(test)] if a { .. }` or a test-only `match` or `for`, then `x = 3;` | The next statement was dropped too. A sample gave 1, and Rust gives 3 | Refused |
| `#[cfg(test)] let f = \|a, b\| { .. };` | Skipping stopped at the comma, and the body of the closure ran | Refused |
| `#[cfg(feature = "x")]` on a field of a `struct` | The attribute was ignored | Refused |
| `&mut` of a name bound twice in a `const` | Not checked, unlike in a function | Refused |

After that, `Inventory/Audit.lean` lists `DecisionProof.parseItem`.

**Not reviewed:**

- What the reviewer added: the four parser fixes, the parser cases for `use`, nested items and `while let`, `MustHave.lean`, and the theorems about `guardedWorld`, `edgeWorld` and `starts`. The check covers the parser and `MUST_HAVE`. No second person has read them.
- The proof scripts, beyond compiling them, replaying them in the kernel and checking their axioms.
