# What ads cost your posts in one whole request

**This analysis uses the December 18 defaults.** The [December 23 release](../ReleaseComparison/Ads/README.md) changes three settings by viewer state. The ad counts below describe the older examples.

[AdLoadPath.lean](../AdLoadPath.lean), [LoadProof/](../LoadProof), [checks/AdLoadPath.py](../checks/AdLoadPath.py)

[SlotSpread](SlotSpread.md) counts the posts that ads push out of the selector's list. Two things were left to assume there: how many ads the code lets through for a viewer, and which page the selector gets. This note closes both from X's text, and follows the posts on to the response.

There are two claims, `ad-load-of-a-request` at level `source` and `ad-cost-of-a-request` at level `differential`. A second agent has reviewed them and no person has. See [Review](#review). They discharge no obligation. They are about `selection-blending-2` and `end-to-end-1` in `Inventory/areas.json`, which stay open.

**Everything here is about the list that the server sends.** It says nothing of what the app shows, of X's policy on ads, or of how often a page is like the examples.

## What it means for a creator

This holds for the published defaults, under [the assumptions below](#what-is-assumed). **Which switches X has set is not in the release.**

- **A post that Phoenix handed to For You can be lost in three places.** `account` shows that there is no fourth before the response:

  | Where | What goes | When |
  | --- | --- | --- |
  | Before the selector | An ordinary copy or plain repost of a pushed post | The request names a post from a notification |
  | In the selector | `n + k - 35` of `n` posts, for `k` chosen ads | Posts and chosen ads need more than 35 places |
  | At the cut to 48 | Posts at the end of the list | There are more than 13 modules (prompts, frames, suggestions and so on) |

  Test users are apart from this: they get an empty feed.
- **At most nine posts go for ads,** however many ads the ad server sends. (`at_least`)
- **Each lost post stands against an ad in the response, if three things hold**: the request has no pushed post, there are at most 13 modules, and the third filter takes nothing. (`idle_page`)
- **The third filter takes nothing at the published defaults.** It is off (`quiet_page`, `third_off`). It would also take nothing when it is on, if Phoenix gave no post that was served in the last minutes (`late_idle`). At the defaults Phoenix [takes such posts out itself](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/previously_served_posts_filter.rs#L16-L31).
- **Otherwise you can lose more posts than there are ads.** Two counterexamples:
  - With 14 prompts, 25 of 35 posts are left and nine ads are in the response. Nine posts go in the selector and the tenth at the cut. With 13 prompts the tenth stays. (`cut_too`)
  - With the third filter on and only served posts on the page, a post goes for an ad, then the filter takes the ad, and the post does not come back. This needs two switches that are not at their published values. (`unseen_ad`)
- **Premium does not change the ad load setting at the published defaults.** The setting says how many of the planned places for ads stay. It is the same for everybody. (`default_load`) **This does not say that Premium viewers get as many ads.** The [request to the ad server](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/ads_source.rs#L48-L88) has the ID of the viewer, and what the server makes of it is not in the release. Switches [can be set by subscription](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/models/fs_recipient.rs#L52), too.
- If X sets a switch such as `AdsLaterKeepPct`, a Premium viewer keeps the default load, so that page can have more ads and fewer posts for them than for others. (`premium_load`, `thinner`)

### Pages run by the kernel

Posts and ads are pairs. The page is what comes to the selector.

| Posts, ads on the page | Modules | Chosen by the selector | In the response | Posts lost | Theorem |
| --- | --- | --- | --- | --- | --- |
| 26, 12 | 1 | 26, 9 | 26, 9 | 0 | `room` |
| 35, 12 | 1 | 26, 9 | 26, 9 | 9 | `room` |
| 35, 12 | 13 | 26, 9 | 26, 9 | 9 | `cut_too` |
| 35, 12 | 14 | 26, 9 | **25**, 9 | **10** | `cut_too`, `finished` |
| 35, 1, all posts served before | 1 | 34, 1 | 34, 1 | 1 | `unseen_ad` |
| the same, third filter on | 1 | 34, 1 | 34, **0** | 1 | `unseen_ad` |
| 35, 1, none served before, third filter on | 1 | 34, 1 | 34, 1 | 1 | `unseen_ad` |

The posts, ads and prompts are made up. Whether the prompt service ever sends 14 is not known.

### Four numbers of ads

They can all differ, so "how many ads" needs a place:

1. **Sent**: what the ad server calls eligible and `AdsSource` hands over.
2. **On the page**: without the ads whose account wrote one of the posts, reposted posts or ancestors (`OrganicSameAuthorAdFilter`, on by default).
3. **Chosen**: what `BlenderSelector` places, nine at most.
4. **In the response**: after the third filter and the cut.

None is larger than the one before it (`ads_only_go`), and `Account` says where each ad went. The formula `n + k - 35` is about chosen ads.

## How the count goes

1. **Phoenix** hands over at most 35 posts. This is its `result_size`, and the join of the same request takes the answer (`request_count`).
2. **Two filters** come before the selector. `OrganicSameAuthorAdFilter` takes only ads. `PushToHomeDedupFilter` takes the pushed post and its reposts (`lost_before`). So the 35 still holds at the selector.
3. **The selector** asks `UserAdLoad::for_request` for the load, and places `k ≤ 9` ads. Then it cuts posts and ads together to 35 and puts the modules in.
4. **`AdAdjacentServedFilter`** can move and take ads. It takes no post. So can the cut. This is where *chosen* ads and ads in the response differ.
5. **The cut** keeps 48 items. Posts and ads fill at most 35 of them, so 13 modules are always safe.

## What is proved

| Theorem | What it says |
| --- | --- |
| `default_load` | The text of `for_request`, run on the declarations in `param.rs`, answers `UserAdLoad::default()`. For each viewer, page and request type |
| `load_from_text` | The same text for any values of its twelve switches, with the answer written out. Without page tiers |
| `premium_load`, `other_timelines`, `not_ads_only` | `for_request` answers the default for Premium viewers (without page tiers), and for each request that is not for For You, whatever the switches say. That second part matters for Ranked Following. The selector of Following never asks. No timeline is for ads only at the defaults |
| `fair_load` | With no page tiers and even spread off, any other switch values give a load that `SlotSpread` and `account` cover |
| `selector_request` | All that `SlotSpread` needs of the load and the switches, derived |
| `account` | The count of any finished run of For You (`OuterComposition.Flow`), for any load that `SlotSpread` covers |
| `request_count` | The count from the call to the response, for the four For You methods at the declared defaults |
| `all_shown`, `idle_page`, `quiet_page`, `at_least`, `no_cut`, `ads_only_go`, `lost_before`, `third_off` | What follows for a page |
| `late_idle` | The third filter changes nothing, on or off, if Phoenix gave no post that is in the `served_ids` of the query |
| `selector_same` | More fuel for the evaluator changes no answer. This joins `Flow`, which speaks of some fuel, to `SlotSpread` |
| `counted`, `finished` | A server that meets every assumption, and one whole call of `get_for_you_feed` that the kernel ran |
| `room`, `cut_too`, `unseen_ad`, `thinner` | Single pages, run by the kernel |

## What is assumed

`Settled` and `Page` in [LoadProof](../LoadProof) have the list. The premises of `OuterComposition.request_to_response` come on top.

1. **A switch that nobody set answers its declared default.** `xai_feature_switches` is not published. 17 of the 18 declarations are used like this. That of the third filter is needed for `third_off` alone.
2. **The blender gets the load that the text gives** (`Linked`). Its evaluator takes the call from outside. `any_world` shows that this contradicts nothing.
3. **`frames::plan` gives slots below 2^63.** Its text is not run here. [It is in the release](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/frames/plan.rs), and gives at most eight frames and no slot after the end of the list, so real plans meet this. The check pins the lines that say so. At the defaults Jetfuel frames are off.
4. **Fields and scores have values of their types,** and answers about ads and posts are the same for the whole call.
5. **The first four ads wish for places less than 2^31 apart, and there are fewer than 2^61 items.** Both are from `SlotSpread`.
6. **The selector sees Phoenix's carousel as a carousel.** The kinds of all other items follow from the sources.
7. **All of this is asked of each run of For You in the server** (`C` in `request_count`), not only of the one behind the response.

The switches of the sources and of the first filter are free, so the count holds with ads, prompts or that filter off as well.

## What is missing

- **Page tiers.** If `AdsPageScoreKeepPct` or `AdsPageScoreSpacing` is set, nothing is proved for For You. The check runs such loads in Lean and Rust, but not their pages.
- **Even spread and the other ads blenders.** `SlotSpread` does not cover them.
- **Clients and time.** The theorems are about requests that come back. They say nothing of how often a client fails or is late, or of how many ads, prompts and frames there are.
- **The number of modules** is counted in the selector's choice. No theorem bounds it by what the sources sent. Read in the source: with frames and the survey off, as published, the modules besides prompts are at most two, a pushed post and either suggestions of accounts or a carousel. So the cut then needs at least 12 prompts.
- **That Phoenix gives no served post** is a premise of `late_idle`. It is read in the source and not proved here.
- **Which post is lost,** and in which order the rest is.
- **How Phoenix chose.** Its components are parameters, so `end-to-end-1` stays open.
- **Which ads the server sends**, and whether that depends on the subscription.
- **The numbers of `thinner` are not X's.** Its `unit_hash` is made up and drops every second slot. The theorem shows that a switch can change the count and that Premium matters then.
- **Rust itself.** The evaluator and the parser are written by hand. That they read Rust correctly is tested, not proved.

## The check

`python3 -B checks/AdLoadPath.py UPSTREAM [COMPILED] [--only text|load|path|lean]`

| Part | What was run |
| --- | --- |
| `text` | Ten texts and 18 declarations, byte for byte. A letter less in any of them shows. Who calls `for_request`, and the fields of `UserAdLoad`. The lines of the release that this note reads and no theorem has: the selectors of the three pipelines, Phoenix's filter for served posts and its switch, what `frames::plan` can answer, and that the request to the ad server has no subscription |
| `load` | X's whole `user_load.rs` and `params` in rustc. 4,000 viewers with random switches have the same load, ads-only answer and switch values in Rust and in Lean, 369 of them with page tiers. The 600 with no switch set have the default. Eight edits of the Rust are noticed |
| `path` | Whole requests in Rust, from the sources to the cut. The pages above have the same numbers at all four steps, and the same number of modules. 5,455 random requests that finished have every line of the count. In 1,915 of them more posts are lost than ads are in the response, in 80 the third filter takes an ad, in 921 the cut takes a post, and in 751 some ads go before the selector. In 590 the third filter is on, there are served posts but none from Phoenix, and it takes no chosen ad. Four edits break the count |
| `lean` | No warnings, no forbidden words, standard axioms only in all 213 theorems of the 13 modules, and each module replayed by `leanchecker` |

The random requests are made to reach the edges. **Their shares say nothing about real feeds.** Switches, clients, generated types, Phoenix and Tokio are stand-ins from the checks of `OuterComposition` and `Delivery`.

## Review

A second agent read the statements, their definitions, the check and this note against upstream, built all modules anew and replayed them. No person has. What `for_request` answers at the defaults, the formula of the selector and the numbers of the pages held up. It changed the following:

- **`unseen_ad` needs two switches and not one.** The note named only the third filter. With the published value of `EnableServedFilterAllRequests`, Phoenix hands over no served post, and then the third filter has nothing to act on. `late_idle`, `idle_page` and the third page of `unseen_ad` are new.
- **"Normal page" is gone.** It sounded like a statement on how often such pages come. Now there are three conditions.
- **Premium.** "Everybody has the same load" is about one setting. It now says that the ads from the ad server and the switches can still depend on the subscription.
- **Following** was said to have the default load. Its selector never asks for one.
- **Ads were counted from the selector on.** `Account` now starts at the sources (`sent`, `offered`, `ads_only_go`), so eligible ads, ads on the page, chosen ads and ads in the response are apart.
- **The limit of 13 modules** has a page on each side of it, and the pages show their modules.
- **`frames::plan` was said not to be published in full.** It is.
- **The claim on the load moved to level `source`**, as its statements reach X's text. For this each of the 18 declarations became an embedded text of its own. Before, they stood in one text that is not in `param.rs`, since there are other declarations between them. `VerifyAll` cannot look up a `param!` declaration as an item, so that claim does not list `param.rs` and says so. The check compares the 18 texts with it. The claim on the count stays `differential`, as the filters in it are functions and not texts.

## Attribution

One agent wrote the proofs, the check and the first form of this note. A second agent reviewed them and is the author of `late_idle`, `idle_page`, `ads_only_go`, the fields `sent` and `offered`, the pages with 13 prompts and with no served post, the source pins, two of the laws in the check with the fourth edit, and the section on ads. Nobody else has reviewed these parts.

The texts come from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/ads/user_load.rs) at 706805eb, Apache-2.0: `home-mixer/ads/user_load.rs`, `home-mixer/models/query.rs` and `home-mixer/params/param.rs`. The evaluator is that of `BlenderProof`. The count in the selector is `SlotSpread`, the run of a request is `OuterComposition`, and the laws of the filters are `OuterFilterProof`. The example server is that of `OuterComposition` with other switches.
