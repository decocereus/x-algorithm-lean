# Events that label accounts

`AccountEvents.lean` covers the two files of `safety-label-user-agg/` at [706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) that `AccountRules.lean` left open: the [processor](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/safety-label-user-agg/safetyLabelToUserLevelAggregationV2Processor.strato) that runs once per label event, and its [Kafka forwarder](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/safety-label-user-agg/safetyLabelToUserLevelAggregationV2Forwarder.strato).

```sh
python3 -B checks/AccountEvents.py UPSTREAM_ROOT
```

It needs `lean` and Python 3.12. It takes about 40 seconds.

## How it is linked to the source

1. Both files are embedded whole and compared with upstream byte for byte. The kernel runs the parser on them (`processor.parses`, `forwarder.parses`).
2. `ev` gives the processor a meaning with effects. It records every outside call in order, reads the clock each time the source does and lets any outside call fail. Calls into the rule library run that library's own parsed source.
3. `executeOp_source` proves that the parsed operation equals `handle`, a short typed description, for every event, every outside answer and every clock.
4. The other theorems are about `handle`.

`ev` is a reading of Strato and has to be reviewed. As a second opinion, the check contains a separate Strato parser and interpreter in Python. It runs the upstream text on 800 random events with failures, missing values and invalid configurations. Every call, write and outcome matches Lean. All 25 rule functions are exercised. The two readings could still share a mistake, so the claims stay at `model`.

## Results

| Question | Answer | Theorem |
| --- | --- | --- |
| When is something written? | Exactly when an `Applied` event triggers a rule in force, every lookup answers, the account is not excluded and the rule fires on the posts returned. | `plan_write_iff`, `label_written_iff` |
| How much is written? | At most one call per run, to the post's author, with each label once. Each label expires one to seven days after the write's clock reading. | `writes_eq`, `grants_expire` |
| When does a run return `Ok`? | When no call it needed failed, including the write and the log line. | `acked_eq` |
| Was the hand-written `AccountRules.written` right? | Yes, if the clock and the timeline hold still and every lookup answers. | `written_is_source` |
| What do the published rules do? | Write `NSFW_HIGH_PRECISION` for seven days, or nothing. | `default_plan` |

## Behaviour worth knowing

Each of these follows from the code. The last column says whether it is proved in general or shown by an example.

| Behaviour | Theorem | Kind |
| --- | --- | --- |
| **A missing account record switches off the exclusions that read it.** An `nsfwAdmin` account is then labelled. A failed lookup stops the run instead. | `missing_account_excludes_nobody`, `missing_record_labels_admin` | general, example |
| **A missing author drops the event for good.** The run is acknowledged, so nothing tries again. | `missing_author_acknowledged`, `missing_author_lost` | general, example |
| **Rejected configuration text drops every event until it is fixed.** A failing switch lookup raises instead. | `rejected_text_acknowledged`, `failed_switch_raises` | general |
| **Short pages and missing label maps look like clean posts.** | `short_page_acknowledged`, `missing_labels_acknowledged` | example |
| **Reposts count.** They use the original's labels and the repost's age, whoever wrote the original. | `reposts_count` | example |
| **An author's own repost counts the same post twice.** Two labelled posts can meet the threshold of three. | `own_repost_counts_twice` | example |
| **The event's post is not checked again.** It may have lost the label during the ten-minute delay. | `trigger_not_rechecked` | example |
| **Removing a post label does nothing here.** The account label stays until it expires. | `other_actions_ignored` | general |
| **The operation is declared idempotent, but repeated writes differ** in creation and expiry time. | `write_not_idempotent` | general |
| **A failed log line can cause a second write**, because it fails the run after the write. | `failed_log_repeats`, `repeated_write` | general, example |
| **With the published rules, a repeat is harmless once the label can be read back.** Before that, a retry or a second event writes again and moves the expiry. | `default_label_stops`, `racing_events` | general, example |

## Review of `AccountRules.lean`

The 25 function theorems hold up under the stated reading of Strato. No wrong theorem was found. Points to know:

- **The parser is right for this file, not for Strato.** It ends an expression at a line break. Elsewhere in the release, [`favoriteEventProcessor.strato`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall-strato/columns/favoriteEventProcessor.strato) continues one with a leading `+` inside parentheses. Such text is refused, not misread. The parser here has the same limit.
- **"Every typed input" is too broad for three functions.** `maxWindowSize_source` and `maxScanSize_source` need window sizes below 2^29, and the latter needs them positive. `matchingOutputs_source` needs lifetimes that can be negated in 32 bits. Valid rules satisfy all of these.
- **Three more depend on the JSON parser.** `parseConfig_source`, `evaluateForTest_source` and `maxScanSizeForTest_source` assume that it returns a well-formed configuration or throws.
- **One clock reading per evaluation is an approximation.** The source reads the clock for every post. `fires_between` shows that this matters only if a post passes its age limit during the call. The trigger, the judgement and the write have separate readings here.
- **`written` assumes complete answers.** It has no failures, missing records or short pages. Those cases are above.

## Assumptions

- A failed `.fetch(…).v`, `.paginate`, `.put` or library call raises, and nothing in the processor catches it. The release supports the first: `shouldDropPostByVF` in [`eventProcessing.strato`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall-strato/lib/eventProcessing.strato) wraps a fetch in `try` and `catch`.
- Calls run left to right. If Strato runs some at once, the order of the log changes, not what is written. That is an argument, not a theorem.
- The same call repeated in one run gets the same answer.
- `deliver` assumes that a failed run is delivered again and an acknowledged one is not.
- The assumptions of `AccountRules.lean` about enum names, lower-casing, post times and the JSON parser.

## Not covered

- What `gizmoduckSetUserLabels` does with the list: merge, replace or extend.
- What `StreamForwarder` does: retry count, backoff, offsets, ordering, and whether the delay counts from the event or from its arrival.
- `tweetUtil`, `utils` and every column. The media check, repost lookup and timeline are inputs.
- True interleaving of concurrent runs.
- The access check itself. The policy names `safety/…Forwarder`, the column is under `safety_understanding/`, and the forwarder's own path is not in the release.
- The live configuration, and whether any label is accurate.
