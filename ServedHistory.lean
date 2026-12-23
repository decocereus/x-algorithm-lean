import HistoryProof.Feed
import HistoryProof.Limit

/-!
# From the stored history of served posts to keep or drop

`QueryFields.served_decides` says which posts `PreviouslyServedPostsFilter` drops, given what `recently_served_ids` and `is_module_eligible` return. Here these two
and `other_platform_recent` are run, by the text of the release, on every history that the storage can return. So the decision follows from the raw history.

The texts are in `HistoryProof/Source.lean`. The names in `HistoryProof/` that the statements below use:

* `Response`, `Entry` and `Ids` are `ServedHistory`, `EntryWithItemIds` and `ItemIds`, with the fields that the texts read.
* `recentOutcome`, `eligibleOutcome` and `otherOutcome` run a text on them. An outcome is a value, a panic or stuck. Integer overflow is a panic, as with overflow checks.
* `recentList`, `lastTime` and `otherList` are the short forms that these runs are proved to compute.
* `Settings` has the values of the switches, at the published defaults if nothing is said.

**What this is not.** The filter is one of many, and it only removes. That it keeps a post does not mean that the post is shown. *Served* here means that
its ID is in a stored history. The pipeline stores that beside the response. Whether the response arrived and whether the viewer saw the post is not in it. Posts that were seen are the subject of other filters.
-/
namespace ServedHistory
open HistoryProof Bridge
open ServerProof (V Remote)
open NetworkProof WiringProof
variable {F X : Type}

/-! ## 1. The three helpers, on every input -/

/-- **`recently_served_ids`** gives the IDs of the responses from the window, newest first, at most `max`. It panics exactly if the start of the window is not an `i64`. -/
theorem recently_served (fm : FloatModel F) (h : List Response) (now : Int) (minutes max : Nat) (u : minutes < 2 ^ 32) :
    (-2 ^ 63 ≤ now - minutes * 60000 ∧ now - minutes * 60000 < 2 ^ 63 →
      recentOutcome fm Src.recentlyServedIds h now minutes max = .ok (listV u64 (recentList h now minutes max)) []) ∧
    (¬(-2 ^ 63 ≤ now - minutes * 60000 ∧ now - minutes * 60000 < 2 ^ 63) → recentOutcome fm Src.recentlyServedIds h now minutes max = .panic) :=
  recent_outcome fm h now minutes max u

/-- **`is_module_eligible`**: never served, or served at least `gap` ago. It panics exactly if the time since is not an `i64`. -/
theorem module_eligible (fm : FloatModel F) (h : List Response) (kind : String) (gap now : Int) :
    eligibleOutcome fm Src.isModuleEligible h kind gap now = match lastTime h kind with
      | .none => .ok (.bool true) []
      | .some t => if -2 ^ 63 ≤ now - t ∧ now - t < 2 ^ 63 then .ok (.bool (decide (gap ≤ now - t))) [] else .panic := eligible_outcome fm h kind gap now

/-- **`other_platform_recent`**: nothing while its switch is `false`, and then not even a scan. With `true` the answers of the other platforms one after the other, where a
scan that failed counts as an empty history. `platform` stands for `app_id_to_served_history_id`, which is not in the release. `join_all` and `await` are taken to give the
answers in order, so every scan has to end. -/
theorem other_platforms (fm : FloatModel F) (platform : Int → Int) (scan : Nat → String → Int → Int → Scan) (receiver : Bool) (user : Nat) (now : Int) (timeline : String) (own : Int)
    (minutes : Nat) (u : minutes < 2 ^ 32) : let run := fun cross => otherOutcome fm platform scan receiver cross Src.otherPlatformRecent user now timeline own minutes
    let since := now - minutes * 60000
    run false = .ok (.list []) [] ∧
    (-2 ^ 63 ≤ since ∧ since < 2 ^ 63 → run true = .ok (listV Response.enc (otherList platform (fun p => scan user timeline p since) own)) []) ∧
    (¬(-2 ^ 63 ≤ since ∧ since < 2 ^ 63) → run true = .panic) := other_outcome fm platform scan receiver user now timeline own minutes u

/-- **The apps whose platforms are read**, from the text of the constants: Android, iPhone and web. -/
theorem platform_apps (fm : FloatModel F) :
    constant fm [("ANDROID_APP_ID", .int .i32 258901), ("IPHONE_APP_ID", .int .i32 129032), ("RWEB_APP_ID", .int .i32 3033300)] Src.crossPlatformAppIds = .some (listV (.int .i32) apps) ∧
    constant fm [] Src.androidAppId = .some (.int .i32 258901) ∧ constant fm [] Src.iphoneAppId = .some (.int .i32 129032) ∧ constant fm [] Src.rwebAppId = .some (.int .i32 3033300) :=
  let ⟨a, b, c, d, _⟩ := apps_text fm; ⟨a, b, c, d⟩

/-- `elsewhere`, which `history_decides` uses for the other platforms, is what this text gives. -/
theorem elsewhere_text (fm : FloatModel F) (platform : Int → Int) (scan : Nat → String → Int → Int → Scan) (receiver cross : Bool) (user : Nat) (now : Int) (timeline : String) (own : Int)
    (minutes : Nat) (u : minutes < 2 ^ 32) (fit : InRange now minutes) :
    otherOutcome fm platform scan receiver cross Src.otherPlatformRecent user now timeline own minutes =
      .ok (listV Response.enc (elsewhere cross platform (fun p => scan user timeline p (now - minutes * 60000)) own)) [] :=
  HistoryProof.elsewhere_text fm platform scan receiver cross user now timeline own minutes u fit

/-- A failed scan and an empty history give the same list. -/
theorem failure_is_silent (platform : Int → Int) (scan : Int → Scan) (own : Int) :
    otherList platform scan own = otherList platform (fun p => .ok ((scan p).toOption.getD [])) own := other_failure platform scan own

/-- The models by hand in `FieldProof/Served.lean` compute the same as the texts. -/
theorem models_right (h : List Response) (now : Int) (minutes max : Nat) (kind : String) (gap : Int) :
    recentList h now minutes max = FieldProof.recentIds (h.map Response.batch) now minutes max ∧
    FieldProof.eligible (h.map Response.batch) kind gap now = match lastTime h kind with
      | .none => true
      | .some t => decide (gap ≤ now - t) := ⟨recent_model h now minutes max, eligible_model h kind gap now⟩

/-! ## 2. The decision -/

/-- **From the raw history to keep or drop**, for every history, query and list of posts, in For You and Ranked Following. `es` is what the storage returned for this platform and
`scan` what it returned for the others.

* The filter drops a post exactly if the post, its original or its direct parent is in `recentList`.
* If the lookup for this platform failed, the list that the client sent is used in its place.

`fo`, `f`, `text` and `switches` say that the components return what their texts give and that the enable conditions have their published defaults. `S` is free. -/
theorem history_decides {C D : Type} {W : Works (ServerProof.Query X) C} {O : Works (ServerProof.Query X) D} {o : Wiring} (mo : o = forYou ∨ o = rankedFollowing)
    (fo : Follows O o) (f : Follows W phoenix) (switches : O.AtDefaults ∧ W.AtDefaults) {k g : Built} (hk : k ∈ o.query) (type : k.type = "ServedHistoryQueryHydrator")
    (hg : g ∈ phoenix.filters) (gate : g.type = "PreviouslyServedPostsFilter") {d q : ServerProof.Query X} (fm : FloatModel F) {place : Int → V X} {line : V X → V X}
    {S : Settings} (u : S.minutes < 2 ^ 32) (fit : InRange q.requestTimeMs S.minutes) {own : Remote (V X)} {ms' : Nat} {late' : Bool}
    {platform : Int → Int} {scan : Int → Scan} {here : Int}
    (text : FieldProof.Says (FieldProof.lookedUp d (textHelpers fm place line S) own (.returns ms' late' (.list ((elsewhere S.cross platform scan here).map Response.v))) q)
      ((O.query k).hydrate q))
    (b : Bridge.Query F) (cs : List (Cand F)) :
    let read := (W.pipeline phoenix).query ((O.pipeline o).query q)
    b.served_ids = read.servedIds → W.on g read = true ∧
      (∀ ms late e, own = .returns ms late (.err (.str e)) → FieldProof.servedFilter fm b cs = some (keeps (fun c => !blocked q.servedIds c) cs)) ∧
      ∀ ms late es, own = .returns ms late (.ok (.list (es.map Response.v))) → FieldProof.servedFilter fm b cs =
        some (keeps (fun c => !blocked (recentList (es ++ elsewhere S.cross platform scan here) q.requestTimeMs S.minutes S.max) c) cs) :=
  HistoryProof.history_decides mo fo f switches hk type hg gate fm u fit text b cs

/-- **The assumptions of `history_decides` can hold together**, for every setting, for an error and for every history of each platform. The components other than the lookup are stand-ins. -/
theorem history_applies (fm : FloatModel F) (S : Settings) (h : Option (List Response)) (platform : Int → Int) (scan : Int → Scan) (here : Int) :
    let H : FieldProof.Helpers FieldProof.Example.X := textHelpers fm .int id S
    let os := elsewhere S.cross platform scan here
    Follows (looking H h os) forYou ∧ Follows (FieldProof.Example.inner none) phoenix ∧ ((looking H h os).AtDefaults ∧ (FieldProof.Example.inner none).AtDefaults) ∧
    (∃ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" ∧
      ∀ q, FieldProof.Says (FieldProof.lookedUp NetworkProof.Example.blank H (answer h) (.returns 1 false (.list (os.map Response.v))) q) (((looking H h os).query k).hydrate q)) ∧
    ∃ g ∈ phoenix.filters, g.type = "PreviouslyServedPostsFilter" := HistoryProof.history_applies fm S h platform scan here

/-- What `blocked` says: the post, its original or its **direct** parent is listed. A quoted post or a parent further up does not count. -/
theorem blocked_iff (ids : List Nat) (c : Cand F) : blocked ids c = true ↔
    c.tweet_id ∈ ids ∨ (∃ o, c.retweeted_tweet_id = some o ∧ o ∈ ids) ∨ ∃ p, c.in_reply_to_tweet_id = some p ∧ p ∈ ids := HistoryProof.blocked_iff ids c

/-- What is listed: every ID that was stored in the window, unless there are more than `max`. Then the end of the list is left out: the oldest responses, and of the response at
the limit the later items. -/
theorem listed (h : List Response) (now : Int) (minutes max : Nat) : recentList h now minutes max = (windowIds h now minutes).take max ∧
    ((windowIds h now minutes).length ≤ max → ∀ x, x ∈ recentList h now minutes max ↔ ∃ r ∈ h, (∃ t, r.time = some t ∧ now - minutes * 60000 ≤ t) ∧ x ∈ r.list) :=
  ⟨rfl, fun few x => listed_iff few x⟩

/-- What a response adds: the post of each item and the original of a repost, except for items of the video carousel. -/
theorem shown_ids (r : Response) (x : Nat) : x ∈ r.list ↔ ∃ e ∈ r.entries, e.kind ≠ "EntityIdType::VIDEO_CAROUSEL_MODULE" ∧
    ∃ is, e.ids = some is ∧ ∃ i ∈ is, i.tweet.map HistoryProof.asU64 = some x ∨ i.source.map HistoryProof.asU64 = some x := in_response r x

/-! ## 3. What the server stores -/

/-- **One served post, from the text that stores it to the filter.** The history has one response, with only `p` in it. In the window a candidate is dropped exactly if it, its original
or its direct parent is `p`, an ID in the `ancestors` of `p`, or the original of `p`. After the window this list drops nothing. That the storage returns what was stored is assumed. -/
theorem after_serving (fm : FloatModel F) (name : String) (p : Post F) (position : Int) (small : ∀ id ∈ p.original :: p.id :: p.ancestors, id < 2 ^ 64) (t now : Int) (minutes max : Nat) :
    ∃ es, (runWrite fm name Src.buildPostEntries p position).bind readEntries = .some es ∧
      ∀ c : Cand F, (now - minutes * 60000 ≤ t → (windowIds [⟨some t, es⟩] now minutes).length ≤ max →
          (blocked (recentList [⟨some t, es⟩] now minutes max) c = true ↔ ∃ x ∈ related c, x = p.id ∨ x ∈ p.ancestors ∨ (p.original ≠ 0 ∧ x = p.original))) ∧
        (t < now - minutes * 60000 → blocked (recentList [⟨some t, es⟩] now minutes max) c = false) := HistoryProof.after_serving fm name p position small t now minutes max

/-- **The places that one served post takes**, in order, from the same text: the post, or its `ancestors` and it by number, and after each of these the original of a repost. So an
ordinary post takes one place, a repost two, and a reply one for each ancestor and one for itself. -/
theorem stored_order (fm : FloatModel F) (name : String) (p : Post F) (position : Int) (small : ∀ id ∈ p.original :: p.id :: p.ancestors, id < 2 ^ 64) :
    ∃ es, (runWrite fm name Src.buildPostEntries p position).bind readEntries = .some es ∧
      (∀ t, (⟨t, es⟩ : Response).list = (shown p).flatMap fun id => id :: if p.original = 0 then [] else [p.original]) ∧
      (∀ t, (⟨t, es⟩ : Response).list.length = (p.ancestors.length + 1) * if p.original = 0 then 1 else 2) ∧
      (p.ancestors = [] → p.original ≠ 0 → ∀ t, (⟨t, es⟩ : Response).list = [p.id, p.original]) := HistoryProof.stored_order fm name p position small

/-- **The limit can part a repost from its original**, in every history. `r` is the ID of the repost, `o` that of the original, and `newer` are the IDs before them.

1. If `newer` fills the list, neither counts.
2. **If one place is left, only the repost counts.** The original, its other reposts and its direct replies are dropped only if an ID in `newer`, or `r`, is related to them.
3. If two places are left, both count. -/
theorem repost_split {h : List Response} {now : Int} {minutes : Nat} {newer older : List Nat} {r o : Nat} (w : windowIds h now minutes = newer ++ r :: o :: older) (c : Cand F) :
    (blocked (recentList h now minutes newer.length) c = true ↔ ∃ x ∈ related c, x ∈ newer) ∧
    (blocked (recentList h now minutes (newer.length + 1)) c = true ↔ ∃ x ∈ related c, x ∈ newer ∨ x = r) ∧
    ∀ max, newer.length + 2 ≤ max → r ∈ related c ∨ o ∈ related c → blocked (recentList h now minutes max) c = true := HistoryProof.repost_split w c

/-! ## 4. The settings in the release -/

/-- **10 minutes, 100 IDs, only this platform.** The lookup and the filter are on. What X runs with is not in the release. -/
theorem published_settings (fm : FloatModel F) : let S : Settings := {}
    featureTable fm Src.declarations = [("ExcludeServedTweetIdsDuration", .int .u32 S.minutes), ("ExcludeServedTweetIdsNumber", usz S.max), ("EnableCrossPlatformServedIds", .bool S.cross),
      ("EnableUrtMigrationComponents", .bool true), ("EnableServedFilterAllRequests", .bool true), ("WhoToFollowFatigueHours", .int .u32 S.followHours),
      ("FeedSurveyFatigueMinutes", .int .u32 S.surveyMinutes), ("VideoCarouselFatigueMinutes", .int .u32 S.carouselMinutes)] := HistoryProof.published_settings fm

/-- **Ranked Following and Following each have their own history**, and every other request reads that of For You. `requests` are the variants of `RequestType`. `feedText` takes the
first arm of the parsed `match` that fits. Nothing is rewritten before. -/
theorem feeds_apart : feedText Src.forRequest "RequestType::RankedFollowing" = some "TimelineType::RankedFollowing" ∧
    feedText Src.forRequest "RequestType::Following" = some "TimelineType::HomeLatest" ∧
    ∀ r ∈ requests, r ≠ "RequestType::RankedFollowing" → r ≠ "RequestType::Following" → feedText Src.forRequest r = some "TimelineType::Home" := HistoryProof.feeds_apart

/-- In an edited text Following shares the history of For You. In another, where `_` is the first arm, every request does. -/
theorem edited_feeds : feedText Edited.oneFeed "RequestType::Following" = some "TimelineType::Home" ∧
    feedText Edited.oneFeed "RequestType::RankedFollowing" = some "TimelineType::RankedFollowing" ∧
    ∀ r ∈ requests, feedText Edited.wildFirst r = some "TimelineType::Home" := HistoryProof.edited_feeds

/-! ## 5. Runs of the kernel, with the published settings -/

/-- 10 minutes ago to the millisecond counts, one millisecond more does not. Without a time a response does not count, and one from the future does. -/
theorem window : Example.list [Example.showed 600000 [1]] = [1] ∧ Example.list [Example.showed 600001 [1]] = [] ∧
    Example.list [⟨none, (Example.showed 0 [1]).entries⟩] = [] ∧ Example.list [Example.showed (-5) [1]] = [1] := Example.window

/-- After post 10 was shown, it is dropped with its repost 11 and its direct reply 12. The reply 13 to that reply, the quote 14 and another post 15 of the author stay. The same
follows if the repost was shown and both its IDs are within the limit (see `cut`). After the reply 12 alone, post 10 stays and the reply 13 goes. -/
theorem relatives : Example.left [Example.showed 60000 [10]] = [13, 14, 15] ∧ Example.left [Example.reposted 60000 11 10] = [13, 14, 15] ∧
    Example.left [Example.showed 60000 [12]] = [10, 11, 14, 15] ∧ Example.left [Example.showed 60000 [14]] = [10, 11, 12, 13, 15] ∧
    Example.left [Example.showed 600001 [10]] = [10, 11, 12, 13, 14, 15] := Example.relatives

/-- What another platform showed counts only with the switch at `true`. The default is `false`. A platform whose lookup fails is left out. -/
theorem platforms : Example.list (elsewhere false Example.platform Example.scan 3) = [] ∧ Example.list (elsewhere true Example.platform Example.scan 3) = [20] ∧
    Example.list (elsewhere true Example.platform Example.scan 1) = [20, 30] ∧ Example.list (elsewhere true Example.platform (fun _ => .error "down") 3) = [] := Example.platforms

/-- 50 reposts take all 100 places, so a post shown a millisecond before them is no longer listed. -/
theorem reposts_fill : let fifty : Response := ⟨some Example.now, (List.range 50).map fun n => ⟨"EntityIdType::TWEET", some [⟨some (n + 1000 : Nat), some (n + 2000 : Nat)⟩]⟩⟩
    (Example.list [fifty, Example.showed 1 [1]]).length = 100 ∧ (Example.list [fifty, Example.showed 1 [1]]).contains 1 = false := Example.reposts_fill

/-- **The edge at 100.** The repost 11 of post 10 was served, and `n` other posts a millisecond later. With 98 newer IDs post 10, its reposts 11 and 16 and its reply 12
are dropped. **With 99 only the repost 11 is.** With 100 none is. -/
theorem cut : Example.stay (Example.before 98) = [] ∧ Example.stay (Example.before 99) = [10, 16, 12] ∧ Example.stay (Example.before 100) = [10, 11, 16, 12] := Example.cut

/-- **The same edge from the history through both pipelines to the parsed filter.** Stand-ins for the components meet all assumptions of `history_decides`. Of the family the filter
removes only the repost. -/
theorem cut_in_feed (fm : FloatModel F) (q : ServerProof.Query FieldProof.Example.X) (at_ : q.requestTimeMs = Example.now) (b : Bridge.Query F) :
    let O := looking (textHelpers fm .int id {}) (some (Example.before 99)) []
    b.served_ids = (((FieldProof.Example.inner none).pipeline phoenix).query ((O.pipeline forYou).query q)).servedIds →
      FieldProof.servedFilter fm b Example.family = some (keeps (fun c => c.tweet_id != 11) Example.family) := HistoryProof.cut_in_feed fm q at_ b

/-- **One response can be longer than the list.** 35 replies, each stored with a parent and a root, are 105 IDs. The replies 3033 and 3034 at the end of the newest response are not
listed, so this filter does not hold them back in the next request. -/
theorem long_page : let page := Example.showed 1 ((List.range 35).flatMap fun i => [((1000 + i : Nat) : Int), ((2000 + i : Nat) : Int), ((3000 + i : Nat) : Int)])
    page.list.length = 105 ∧ (Example.list [page]).length = 100 ∧ (Example.list [page]).contains 3032 = true ∧ (Example.list [page]).contains 1033 = true ∧
    (Example.list [page]).contains 3033 = false ∧ (Example.list [page]).contains 3034 = false := Example.long_page

/-- An edited text with `>` for `>=` gives another answer at the start of the window. -/
theorem edited_window (fm : FloatModel F) : runRecent fm Src.recentlyServedIds [Example.showed 600000 [1]] Example.now 10 100 = some (listV u64 [1]) ∧
    runRecent fm Edited.strict [Example.showed 600000 [1]] Example.now 10 100 = some (listV u64 []) := HistoryProof.edited_window fm

end ServedHistory
