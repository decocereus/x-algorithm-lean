# Account labels from post labels

`AccountRules.lean` covers `safety-label-user-agg/` at [706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122): the rules that label an account for the labels on its posts. It goes further than the smaller hand-written model of the same rules in `Labels.lean`.

```sh
python3 -B checks/AccountRules.py UPSTREAM_ROOT
```

The check needs `lean` and Python 3. It takes 20 to 40 seconds.

## How it is linked to the source

1. All of [`postToUserLabelRules.strato`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/safety-label-user-agg/postToUserLabelRules.strato) is embedded in the Lean file. The check compares it with upstream byte for byte.
2. A parser written in Lean turns that text into a syntax tree. The kernel runs the parser (`prog.parses`).
3. `eval` gives the tree a meaning.
4. Each of the file's 25 functions has a `*_source` theorem under explicit assumptions. Three require bounds on window sizes or label lifetimes, which valid configurations satisfy. The [event processor review](AccountEvents.md) explains those bounds and the JSON parser assumptions.

The [evidence review](SourceEvidence.md#why-strato-stays-at-model) keeps these claims at model level. The Lean evaluator and the second interpreter both infer Strato's behavior from the same files. No public Strato runtime is available for an independent comparison.

The event processor is a separate file. It was transcribed by hand as `eligible`, `fetched` and `written`. The check confirms that the lines it was read from are present and in order.

## Results

| Question | Answer | Theorem |
| --- | --- | --- |
| When does a condition fire? | When at least `minimumMatchingPosts` of the first `windowSize` posts are recent enough and match. Media-only conditions drop posts without media first. | `fires_iff`, `matchesPostLabelCount_source` |
| When can a valid condition ever fire? | Exactly when its minimum is at most its window. | `can_fire_iff` |
| How do conditions combine? | Every condition in a group, and any one group. | `ruleFires_iff` |
| When does a selector match? | The post has one of `anyOf`, if any are listed, and all of `allOf`. | `selects_iff` |
| How old may a post be? | The limit is inclusive and compares whole seconds. A post ID with no creation time counts as new. | `recent_iff`, `recent_unknown` |
| When is a label output, and for how long? | When some rule for it fires, once, with the longest lifetime among those rules. | `outputs_iff`, `outputs_nodup` |
| What does the processor write? | Labels from enabled, triggered, non-excluded rules that fire on the fetched posts. Each expires in one to seven days. | `written_iff`, `written_expires` |
| What does the source's own test entry point return? | The same evaluation from configuration text to label names, without the fetch limit. | `evaluateForTest_source` |

### The published defaults

`default_decision` gives the full result for every event, account and timeline.

- **`possibly_nsfw_account` never fires.** It needs 11 matches among 10 posts (`possiblyNsfw_never`). This confirms `published_default_inert` in `Labels.lean`. The validator allows a minimum of 11 and a window of at most 10, so a condition with a minimum of 11 never fires in any valid rule (`minimum_eleven_never_fires`).
- **`nsfw_high_precision` fires at three matching posts among the first five.** The event must carry the same label and its post must be at most 60 days old. The account must not be `nsfwAdmin` or already have the label. The new label lasts seven days.

## Behaviour worth knowing

These follow from the code. The live rules come from a feature switch that is not published.

- **A bad configuration means no rules, not the defaults.** Text the parser rejects gives an empty list (`parseConfig_source`).
- **One invalid rule turns off all of them, even if that rule is disabled** (`invalid_rule_disables_all`).
- **Another rule can change a media-only rule's result.** The number of posts fetched is the largest any eligible rule asks for. A media-only rule looks through all of them, so a second rule that does not fire can still make the first one fire (`other_rule_widens_media_scan`). Conditions that count every post are unaffected (`fires_fetched`).
- **Reposts use the original post's labels and media but the repost's own age.** This is from reading the processor. It is not a theorem.

## Assumptions

- `SafetyLabelType` and `LabelValue` are not in the release. The results for the defaults assume the enums contain the four names they use (`Known`).
- X's JSON parser is an input. For the defaults, it is assumed to read the published text as `readJson` does. `readJson` follows the types declared in the source, and the kernel runs it.
- `Time.now` has one value per evaluation. The source reads it several times.
- Lower-casing is any function. Snowflake times are an input.
- Integers are unbounded, but `eval` refuses a negation or product that would overflow 32 bits. Valid rules never reach that. The conversion of days to a duration has no such check.

## Not covered

- Fetching the author, account, timeline, post labels and media, including failures and short pages.
- The write to the account store, retries, duplicate events and concurrent events.
- The Kafka forwarder, its ten-minute delay and its access policy.
- `featureswitches.build` and the value the switch returns.
- Whether any label is accurate.
