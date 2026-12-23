import OuterFilterProof.Requests
import OuterFilterProof.Timelines
import OuterFilterProof.Finished
import OuterFilterProof.Edited
import OuterFilterProof.Refused

/-!
# The three filters of For You

For You merges posts, ads and other items into one feed. `ForYouCandidatePipeline` has three filters for that feed:

* `OrganicSameAuthorAdFilter` runs before the selector. It takes out ads of accounts that are behind one of the posts that came from the sources. That post need not be selected later. It is on by default.
* `PushToHomeDedupFilter` runs before the selector too. It takes out the ordinary items for the post that the request names, and its reposts. It is on if the request names one. The notification's own
  item is of another kind and comes from another source. If that source has nothing, the post is in neither place.
* `AdAdjacentServedFilter` runs after the selector. It separates ads from posts that the viewer was served before. It moves posts, drops ads and writes new positions. It is off by default.

Here they are run from X's exact text, in the pipeline that X's constructor builds and X's runner runs. `in_a_request` gives the feed of a finished request as a function of what the sources and
the selector gave.

**A gap that this closes.** An earlier assumption about filters was that every item that they keep is one of those they got. The third filter breaks it, as an item with a new position is another
item (`whole_items_fail`, `never_whole`). What holds is that its payload is one of those that came (`payloads_stay`), and that is enough for `SharedTimeline.Passes` and `NetworkProof.NoNew` (`meets_passes`,
`meets_no_new`).

**A target that is false as written.** `filters-1` in `Inventory/areas.json` asks that every filter preserves the order and that the kept and removed items are the input again. The first two do that
(`first_two`). The third does neither (`third_reorders`). `third` says what it does instead.

`checks/OuterFilters.py` compares the texts with upstream and runs them against compiled Rust. `notes/OuterFilters.md` has the limits.
-/
namespace OuterFilters
open OuterFilter
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open ForYou
open StageProof (Trace)

variable {X : Type}

/-! ## What the texts do -/

/-- **Each text gives exactly this**, for all feeds, queries and answers of the functions that it calls. `n` is the number of rounds after which Lean gives up on a loop. The loop of the third filter
ends: `enough cs`, twice the length of the feed and one, is always sufficient. With fewer rounds the text may be unfinished, but it never gives anything else, and it never panics. -/
theorem texts (R : Reads X) (q : Query X) (cs : List (FeedItem X)) :
    (∀ n, runFilter file R Src.organic n q cs = .gives (organic R cs)) ∧
    (∀ n, runFilter file R Src.push n q cs = .gives (push_ q cs)) ∧
    (∀ n, enough cs ≤ n → runFilter file R Src.adjacent n q cs = .gives (adjacent R q cs)) ∧
    ∀ n, runFilter file R Src.adjacent n q cs = .tired ∨ runFilter file R Src.adjacent n q cs = .gives (adjacent R q cs) :=
  ⟨fun n => organic_text _ R n q cs, fun n => push_text _ R n q cs, fun _ h => adjacent_enough R q cs h, fun n => adjacent_text R n q cs⟩

/-- **When each is on.** The first with its switch. The second if the request names a pushed post. The third with its switch, if the request is not for older posts and its context is none of
`quiet`: pull to refresh, launch, signup, foreground truncation and gap. -/
theorem conditions (R : Reads X) (q : Query X) :
    runEnable R Activation.Src.OrganicSameAuthorAdFilter q = .gives (R.flag q "EnableOrganicSameAuthorAdFilter") ∧
    runEnable R Activation.Src.PushToHomeDedupFilter q = .gives q.pushToHomePostId.isSome ∧
    runEnable R Activation.Src.AdAdjacentServedFilter q = .gives (R.flag q "EnableAdAdjacentServedFilter" && !q.isBottomRequest && !quiet.contains (R.context q.requestContext)) :=
  ⟨organic_on R q, push_on R q, adjacent_on R q⟩

/-- **The published defaults**: the first switch is on, the third filter's is off, and so is on the one that lets Phoenix drop served posts on every request. -/
theorem defaults : Activation.published "EnableOrganicSameAuthorAdFilter" = some (.ofBool true) ∧ Activation.published "EnableAdAdjacentServedFilter" = some (.ofBool false) ∧
    Activation.published "EnableServedFilterAllRequests" = some (.ofBool true) := ⟨published.1, published.2, by decide +kernel⟩

/-! ## The first two -/

/-- **They keep whole items in order, and take out the rest.** -/
theorem first_two (R : Reads X) (q : Query X) (cs : List (FeedItem X)) :
    (organic R cs).1.Sublist cs ∧ ((organic R cs).1 ++ (organic R cs).2).Perm cs ∧ (push_ q cs).1.Sublist cs ∧ ((push_ q cs).1 ++ (push_ q cs).2).Perm cs :=
  ⟨(organic_keeps R cs).1, (organic_keeps R cs).2, (push_keeps q cs).1, (push_keeps q cs).2⟩

/-- **Which ads go for their author.** Those of an account that wrote a post of the list, wrote the post that it reposts, or is in its `ancestor_users`. No post goes. An answer counts only by that last
field, which may be empty (`answers_count_if_loaded`). -/
theorem same_author_ads (R : Reads X) (cs : List (FeedItem X)) (i : FeedItem X) : i ∈ (organic R cs).2 ↔
    i ∈ cs ∧ ∃ x a, adOf R i = some (x, a) ∧ isU64 a.author = true ∧ ∃ j ∈ cs, ∃ p, j.item = .post p ∧ Behind p a.author.toNat := organic_gone R cs i

/-- **An ad whose author is 0 or negative stays.** -/
theorem unknown_author (R : Reads X) {i : FeedItem X} {x : X} {a : Ad} (ad : adOf R i = some (x, a)) (none_ : a.author ≤ 0) (cs : List (FeedItem X)) : i ∉ (organic R cs).2 :=
  OuterFilter.unknown_author R ad none_ cs

/-- **An answer counts only if its ancestors were loaded**, from X's text. Post 1 answers a post of account 40. Without ancestors the ad of 40 stays. With them it goes. -/
theorem answers_count_if_loaded : Small.ran (runFilter file Small.reads Src.organic 1 (Small.query []) [⟨0, .post { tweetId := 1, authorId := 7, inReplyToTweetId := 9 }⟩, Small.ad 1 100 40]) =
      .gives ([(0, "post", 1), (1, "ad", 100)], []) ∧
    Small.ran (runFilter file Small.reads Src.organic 1 (Small.query []) [⟨0, .post { tweetId := 1, authorId := 7, inReplyToTweetId := 9, ancestorUsers := [40] }⟩, Small.ad 1 100 40]) =
      .gives ([(0, "post", 1)], [(1, "ad", 100)]) := Edited.answers

/-- **Which posts go for a notification.** The post that the request names and its reposts. Answers to it and quotes of it stay. This does not say that the post is shown elsewhere. -/
theorem pushed_posts (q : Query X) {id : Nat} (on : q.pushToHomePostId = some id) (cs : List (FeedItem X)) (i : FeedItem X) : i ∈ (push_ q cs).2 ↔
    i ∈ cs ∧ ∃ p, i.item = .post p ∧ (p.tweetId = id ∨ p.retweetedTweetId = id) := push_gone q on cs i

/-- **The ID 0.** In the query it would take out every post that is no repost. But the server makes 0 in the request to no ID, and then the filter is off (`conditions`). -/
theorem pushed_zero : (∀ (q : Query X) (cs : List (FeedItem X)), q.pushToHomePostId = some 0 → ∀ i ∈ cs, ∀ p, i.item = .post p → p.retweetedTweetId = 0 → i ∈ (push_ q cs).2) ∧
    ∀ n, Entry.nonZero n ≠ some 0 := ⟨fun q cs z _ m _ e o => zero_id q z cs m e o, zero_never_sent⟩

/-! ## The third -/

/-- **What the third filter does to a feed.**
1. The payloads that it keeps and those that it takes out are those that came, each as often.
2. It takes out ads and nothing else, each with its old position.
3. So every post stays, with all its fields.
4. It leaves the feed alone, or each item gets the number of its place as its position.
5. What is neither an ad nor a post that may move keeps its order: served posts, prompts and the like. Ads that stay keep theirs too.
6. No ad that stays is next to a served post.
7. If it took an ad out, no ad is first or last. -/
theorem third (R : Reads X) (q : Query X) (cs : List (FeedItem X)) : let r := adjacent R q cs
    (r.1.map (·.item) ++ r.2.map (·.item)).Perm (cs.map (·.item)) ∧
    (∀ a ∈ r.2, a ∈ cs ∧ isAd R a = true) ∧
    (r.1.filterMap postOf).Perm (cs.filterMap postOf) ∧
    (r = (cs, []) ∨ ∀ (i : Nat) x, r.1[i]? = some x → x.position = i32 i) ∧
    (((r.1.filter (still q.servedIds)).map (·.item)).Sublist ((cs.filter (still q.servedIds)).map (·.item)) ∧
      (r.1.filter fun i => still q.servedIds i && !isAd R i).map (·.item) = (cs.filter fun i => still q.servedIds i && !isAd R i).map (·.item)) ∧
    Calm R q.servedIds r.1 ∧
    (r.2 ≠ [] → (∀ a, r.1.head? = some a → isAd R a = false) ∧ ∀ a, r.1.getLast? = some a → isAd R a = false) :=
  ⟨adjacent_perm R q cs, adjacent_gone R q cs, adjacent_posts R q cs, adjacent_positions R q cs, adjacent_order R q cs, adjacent_calm R q cs, adjacent_ends R q cs⟩

/-- **With no served post in the feed it does nothing.** By default Phoenix drops served posts before, so the switch of this filter alone may change little (`notes/OuterFilters.md`). -/
theorem idle (R : Reads X) (q : Query X) (cs : List (FeedItem X)) (h : ∀ i ∈ cs, isServed q.servedIds i = false) : adjacent R q cs = (cs, []) := adjacent_idle R q cs h

/-- **It neither preserves the order nor gives back the items that came**, on a feed where its text ends and an ad is not even dropped. Post 6 overtakes post 5. -/
theorem third_reorders : ∃ (q : Query (Option Ad)) (cs : List (FeedItem (Option Ad))) (r : List (FeedItem (Option Ad)) × List (FeedItem (Option Ad))),
    runFilter file Small.reads Src.adjacent (enough cs) q cs = .gives r ∧ r.2 = [] ∧
    ((cs.filterMap postOf).map (·.tweetId), (r.1.filterMap postOf).map (·.tweetId)) = ([1, 5, 6, 7], [1, 6, 5, 7]) ∧
    ¬ (r.1.map (·.item)).Sublist (cs.map (·.item)) ∧ ¬ (r.1 ++ r.2).Perm cs := by
  refine ⟨Small.query [1], Edited.feed, _, adjacent_enough _ _ _ (Nat.le_refl _), by decide +kernel, by decide +kernel, fun s => ?_, fun p => ?_⟩
  · have s := s.filterMap fun | .post p => some p.tweetId | _ => none
    revert s; decide +kernel
  · have p := (p.map Small.line).mem_iff (a := (1, "post", 6))
    revert p; decide +kernel

/-! ## In a request -/

/-- **What a finished request of For You did with its items.** Assumed is that a filter that came back gave what its text gives, and that it is on if its text says so (`FromText`). Sources, selector,
clients and all other components are free, and may keep state. -/
theorem in_a_request {s : Live X} {h : History X Built} {R : Reads X} (T : FromText R (s.outer h).on (s.outerRun h).leaves) {q : Query X}
    {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r) :
    ∃ rs c, Within [] t ((s.outerRun h).fetches.join ((forYou.sources.filter ((s.outer h).on · r.query)).map (StageProof.sourceCall r.query))) rs ∧
      let e := early R r.query (rs.flatMap (·.getD []))
      let l := late R r.query c.1
      (if (s.outer h).on forYou.selector r.query then Within [] t ((s.outerRun h).leaves.selectorRun forYou.selector r.query e.1) c else c = (e.1, [])) ∧
      r.selected = l.1.take 48 ∧ r.filtered = e.2 ++ l.2 ∧
      ⟨.unit, "tokio::spawn", [StageRunner.taskOf forYou.effects { r with nonSelected := c.2 ++ l.1.drop 48 }]⟩ ∈ t := for_you_filters T did

/-- **No payload appears.** Each payload of the response is one that a source of this run answered with. Assumed is `FromText`, and that the selector of this run gave only payloads that it got. -/
theorem from_sources {s : Live X} {h : History X Built} {R : Reads X} (T : FromText R (s.outer h).on (s.outerRun h).leaves) {q : Query X}
    {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r)
    (selector : ∀ cs c, Within [] t ((s.outerRun h).leaves.selectorRun forYou.selector r.query cs) c → ∀ x ∈ c.1, ∃ y ∈ cs, y.item = x.item) :
    ∃ rs, Within [] t ((s.outerRun h).fetches.join ((forYou.sources.filter ((s.outer h).on · r.query)).map (StageProof.sourceCall r.query))) rs ∧
      ∀ x ∈ r.selected, ∃ items, some items ∈ rs ∧ ∃ y ∈ items, y.item = x.item := OuterFilter.from_sources T did selector

/-- **What the third filter means for the response.** `c` is the choice of the selector, and the response has the first 48 items of `late R q c`.
1. All that is in the response was in the choice, but for positions.
2. If the choice has at most 48 items, no post of it is lost.
3. The choice was left alone, or each item says at which place it is.
4. If the filter is on, no ad of the response is next to a served post.
5. If it is off, the response is the first 48 items of the choice, unchanged. -/
theorem in_the_response (R : Reads X) (q : Query X) (c : List (FeedItem X)) : let r := (late R q c).1.take 48
    (∀ x ∈ r, ∃ y ∈ c, y.item = x.item) ∧
    (c.length ≤ 48 → (r.filterMap postOf).Perm (c.filterMap postOf)) ∧
    (late R q c = (c, []) ∨ ∀ (i : Nat) (x : FeedItem X), r[i]? = some x → x.position = i) ∧
    (adjacentOn R q = true → Calm R q.servedIds r) ∧
    (adjacentOn R q = false → r = c.take 48) :=
  ⟨fun x m => late_payload R q c x (List.mem_of_mem_take m), late_posts R q c, late_positions R q c, fun on => late_calm R q on c, fun off => by unfold late; rw [off]; rfl⟩

/-! ## The assumptions of earlier files -/

/-- **A filter of For You gives no payload that it did not get.** -/
theorem payloads_stay {R : Reads X} {on : Built → Query X → Bool} {L : StageProof.Leaves (Query X) (FeedItem X) Built} (T : FromText R on L) {k : Built}
    (m : k ∈ forYou.filters ++ forYou.postFilters) {q : Query X} {cs : List (FeedItem X)} {st : String} {h t : Trace (Query X) (FeedItem X) Built}
    {r : List (FeedItem X) × List (FeedItem X)} (ran : L.filterRun k q cs st h = .ok r t) : ∀ x ∈ r.1, ∃ y ∈ cs, y.item = x.item := filter_payload T m ran

/-- **`SharedTimeline.Passes`, with its part on filters proved from the texts.** The parts on sources and on the selector are still assumed. -/
theorem meets_passes {s : Live X} {R : History X Built → Reads X} (T : ∀ h, FromText (R h) (s.outer h).on (s.outerRun h).leaves)
    (others : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (StageProof.sourceCall q)) h' = .ok rs ran →
      ∀ (i : Nat) k items, ks[i]? = some k → k ≠ scoredPosts → rs[i]? = some (some items) → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (answers : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (StageProof.sourceCall q)) h' = .ok rs ran → rs.length = ks.length)
    (selector : ∀ h q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t →
      ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) : SharedTimeline.Passes s := passes T others answers selector

/-- **`NetworkProof.NoNew` for For You, with its part on filters proved from the texts.** The part on the selector is still assumed. -/
theorem meets_no_new {R : Reads X} {W : Works (Query X) (FeedItem X)} (T : FromText R W.on W.leaves)
    (selector : ∀ q cs, ∀ c ∈ (W.select forYou.selector q cs).1, ∀ i, NetworkProof.IsPost c i → ∃ d ∈ cs, NetworkProof.IsPost d i) :
    NetworkProof.NoNew (W.pipeline forYou) NetworkProof.IsPost := noNew T selector

/-- **All assumptions can be met together**, with the third switch on or off, by a server that has X's texts for the method, the pipelines, the source between them and the three filters. -/
theorem met (adj : Bool) : (Example.server adj).Sound ∧ (∀ h, FromText (Example.reads adj) ((Example.server adj).outer h).on ((Example.server adj).outerRun h).leaves) ∧
    SharedTimeline.Passes (Example.server adj) ∧ ∀ h, NetworkProof.NoNew (((Example.server adj).outer h).pipeline forYou) NetworkProof.IsPost := Example.met adj

/-- **The condition on whole items is false for that server**, with the switch on or off. -/
theorem whole_items_fail (adj : Bool) : ¬ WholeItems (Example.server adj) := Example.not_whole adj

/-- **It is false for every server whose third filter gives what its text gives**, if some `x` is an ad and the filter comes back. So a theorem that assumes it says nothing about such a server. -/
theorem never_whole {s : Live X} {h : History X Built} {R : Reads X} (T : FromText R (s.outer h).on (s.outerRun h).leaves) {x : X} {a : Ad} (ad : R.ad x = some a)
    (back : ∀ k q cs, k.type = "AdAdjacentServedFilter" → ∃ st h' r t, (s.outerRun h).leaves.filterRun k q cs st h' = .ok r t) : ¬ WholeItems s := OuterFilter.never_whole T ad back

/-! ## Examples -/

/-- **One feed with the switch off and on.** Post 1 was served before. By default ad 100 follows it. With the switch on, post 6 moves between them. In both the ad of account 10 is gone, as 10 wrote post 1. -/
theorem example_feed :
    Example.stages false (Example.asked [1]) = ([(0, "post", 1), (1, "ad", 100), (2, "post", 5), (3, "post", 6), (4, "post", 7), (5, "other", 0)], [(0, "ad", 101)]) ∧
    Example.stages true (Example.asked [1]) = ([(0, "post", 1), (1, "post", 6), (2, "ad", 100), (3, "post", 5), (4, "post", 7), (5, "other", 0)], [(0, "ad", 101)]) :=
  ⟨Example.as_published, Example.switched_on⟩

/-- **An ad can go for a post that is not in the response.** Here the selector leaves out post 1. The ad of its author went before that. -/
theorem gone_for_nothing :
    let e := early (Example.reads false) (Example.asked []) Example.items
    let l := late (Example.reads false) (Example.asked []) (e.1.filter fun i => OuterFilter.Example.shown i != (0, "post", 1))
    (l.1.map OuterFilter.Example.shown, (e.2 ++ l.2).map OuterFilter.Example.shown) = ([(0, "post", 5), (0, "post", 6), (0, "post", 7), (0, "ad", 100), (7, "other", 0)], [(0, "ad", 101)]) := Example.gone_for_nothing

/-- **Whole requests.** The text of `get_for_you_feed` with both pipelines and the three filters answers with the two feeds of `example_feed`. -/
theorem whole_requests : Example.feed false { servedIds := [1] } = some (Example.stages false (Example.asked [1])).1 ∧
    Example.feed true { servedIds := [1] } = some (Example.stages true (Example.asked [1])).1 := ⟨Example.feed_published, Example.feed_switched⟩

/-- **A finished run exists**, as `in_a_request` and `from_sources` assume one. It is of the server of `met` with the third switch on, and it selected the second feed of `example_feed`. -/
theorem finished_run : ∃ t r, (Example.server true).ForYouDid [] (Example.asked [1]) t r ∧ r.selected.map OuterFilter.Example.shown = (Example.stages true (Example.asked [1])).1 := Example.finished

/-- **The two methods differ at launch.** With the switch on, the timeline method copies the context of the request into the query and the filter is off, so post 5 stays before post 6. The plain
method does not copy it, and the filter runs. What `RequestContext::parse` makes of a text is made up here. -/
theorem at_launch : Example.timeline true { servedIds := [1], requestContext := "launch" } = Example.timeline false { servedIds := [1] } ∧
    Example.feed true { servedIds := [1], requestContext := "launch" } = Example.feed true { servedIds := [1] } :=
  ⟨Example.timeline_launch.trans Example.timeline_published.symm, Example.feed_launch.trans Example.feed_switched.symm⟩

end OuterFilters
