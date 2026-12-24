# Ad load: 2026-12-18 and 2026-12-23

Both jobs of [this GitHub Actions run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51514270534) passed on 24 December 2026, for commit [`e8599a8c`](https://github.com/decocereus/x-algorithm-lean/commit/e8599a8c3ac44598997bcad94ca8a9a43d4e2afa). The theorems are proved under the assumptions below. The comparison with X's Rust is a test on made-up requests and not a proof. [What was checked](#what-was-checked) has the counts.

`UserAdLoad::for_request` in `home-mixer/ads/user_load.rs` decides how the planned places for ads are thinned and spaced. Its text is the same in both public releases of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm). Three declared defaults in `home-mixer/params/param.rs` are not.

| Default | [`706805e`](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), 2026-12-18 | [`7e15606`](https://github.com/xai-org/x-algorithm/tree/7e15606a396122627075f34345461fa9090c8ac2), 2026-12-23 |
| --- | --- | --- |
| `AdsUserStateKeepPct` | `[]` | `[100, 100, 100, 100, 100, 100, 86, 86]` |
| `AdsUserStateSpacing` | `[]` | `[0, 0, 0, 0, 0, 0, 3, 3]` |
| `AdsUserStateFirstAdAfterPosts` | `[]` | `[0, 5, 5, 5, 5, 5, 0, 0]` |

`LoadProof.default_load` says that at the older defaults every request gets `UserAdLoad::default()`. **That conclusion does not carry over.** `not_carried` proves that the same statement with the newer declarations is false. `releases_differ` gives requests where every assumption holds on both sides, the older defaults give the default load and the newer ones do not. The theorem for the older release still stands.

## The load at the newer defaults

`dec23_load` covers every request. The first row that fits applies.

| Request | Keep rate | Spacing | First slot | Theorem |
| --- | --- | --- | --- | --- |
| Not For You | default | default | default | `other_kind` |
| Premium or Premium+ | default | default | default | `premium_kept` |
| No viewer state | default | default | default | `missing_state` |
| State 6 or 7, first or later page | 0.86 | 3 | 0 | `heavy_state` |
| State 1 to 5, not a bottom request | 1 | none | 4 | `first_slot_four` |
| State 1 to 5, bottom request | 1 | none | 0 | `other_state` |
| State 0, below 0 or above 7 | 1 | none | 0 | `other_state` |

- The default is keep rate 1, no spacing and first slot 0.
- A viewer with the Basic level, any other level or none does not count as Premium.
- The release names the states 0 to 7 `new`, `near_zero`, `very_light`, `light`, `medium_tweeter`, `medium_non_tweeter`, `heavy_non_tweeter` and `heavy_tweeter`. They describe the viewer and not the author. A state outside of 0 to 7 is `unknown`.
- For non-Premium For You requests, the request ID becomes the seed. A supplied state adds a metrics label, including `unknown` for out-of-range values. So the answer is the default itself in fewer cases than the numbers suggest. `default_iff` gives these exactly. `neutral_iff` does it for the settings that act on places.
- `still_fair` shows what does carry over: the load is one that `SlotSpread` allows.

## What this does not say

- **It is not about how many ads anybody sees, or how far anybody's posts reach.** A load is a setting for planned places. The number of ads also depends on the ads that are offered, the posts and the later filters.
- **It is not about what X runs.** The defaults are those declared in the release. Which values are set, by rule or experiment, is not published. That a switch which nobody set answers its declared default is assumed. So is that the fields of the request hold values of their Rust types.
- Which viewer has which state is not published. If the lookup of the state fails, the request has none.
- The load is used only by the `slot_spread` blender, which both releases declare as the default. What that blender makes of the newer loads on a page is not proved here.
- Keep rate 0.86 is not a share of each page. Each place is kept or dropped by a hash of the seed and its number, so a page can keep all of its places or fewer than 86%.
- Page tiers, `later_thin` and even spread are off at both sets of defaults and do not appear here.
- `neutral_iff` assumes that `100 as f64 / 100.0` is `1.0`, because floats are parameters in the proof. The program compiled from the Rust shows that value.
- The evaluator of Rust is written by hand. It is tested and not proved to match Rust.
- The Rust check compiles `user_load.rs` and `params/` with stand-ins for four private crates and for the query. Its 1,680 requests are a finite grid. The variants of `SubscriptionLevel` are not published, and the check uses Basic, Premium and Premium+.

## What was checked

| Check | Result |
| --- | --- |
| Lean 4.37.1 | 204 modules compiled, audited and replayed with `leanchecker`: the 3 in this folder and the 201 that they import. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Compiled Rust | 1,680 made-up requests get the load in the table in the newer release, and the default load in the older one. |
| Difference | The loads differ on 164 of the 1,680, and the keep rate, spacing or first slot on 54 of these. These are counts of test cases and not shares of real requests. |
| Swapped defaults | The three defaults, put into the other release, give the loads of the release that they come from. This holds in both directions. |
| Edits | 15 edited programs change on exactly the predicted requests. |
| Lean against Rust | The text of `for_request`, run in Lean, gives the load of the compiled Rust on all 1,680 requests at both sets of defaults. So does `Case.load` at the newer ones. |
| Sources | Both releases matched their pinned Git trees before and after the checks. |

## Check it

```sh
python3 -B ReleaseComparison/Ads/check.py OLD_ROOT NEW_ROOT [--compiled DIR]
```

`OLD_ROOT` and `NEW_ROOT` are copies of the two releases. The script needs `rustc`. It compiles `user_load.rs` and `params/` of each release without changes, and compares 1,680 requests with the table above. Then it swaps the three defaults between the releases and edits single lines. Each edited program must change on exactly the requests that are predicted. With `--compiled` it also runs the text of `for_request` in Lean on the same requests.

The upstream excerpts in `Source.lean` are under the Apache License 2.0.
