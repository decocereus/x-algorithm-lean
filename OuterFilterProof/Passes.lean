import OuterFilterProof.Wired
import NetworkProof.Feed
import SharedTimelineProof.Met

/-!
What two earlier files assume about the filters of For You, now from the texts.

`SharedTimeline.Passes` and `NetworkProof.NoNew` ask that a filter gives no post that it did not get. Both compare the posts and not whole items. That matters:
`AdAdjacentServedFilter` writes a new `position` into the items that it keeps (`ad_adjacent_served_filter.rs`, line 122), so a kept item need not be one of those that
came. `WholeItems` is the condition on whole items. `Example.lean` has a server whose filters are the three texts and for which it fails.
-/
namespace OuterFilter
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open ForYou
open StageProof (Leaves sourceCall)

variable {X : Type}

/-- Each filter of For You is one of the three. -/
theorem all_known : ∀ k ∈ forYou.filters ++ forYou.postFilters,
    k.type = "OrganicSameAuthorAdFilter" ∨ k.type = "PushToHomeDedupFilter" ∨ k.type = "AdAdjacentServedFilter" := by decide +kernel

/-- **A filter of For You that comes back has only payloads that it got**, posts and all else. -/
theorem filter_payload {R : Reads X} {on : Built → Query X → Bool} {L : Leaves (Query X) (FeedItem X) Built} (T : FromText R on L) {k : Built}
    (m : k ∈ forYou.filters ++ forYou.postFilters) {q : Query X} {cs : List (FeedItem X)} {st : String} {h t : StageProof.Trace (Query X) (FeedItem X) Built}
    {r : List (FeedItem X) × List (FeedItem X)} (ran : L.filterRun k q cs st h = .ok r t) : ∀ x ∈ r.1, ∃ y ∈ cs, y.item = x.item := by
  rcases all_known k m with e | e | e
  · rw [T.organic e ran]; exact fun x mx => ⟨x, (organic_keeps R cs).1.subset mx, rfl⟩
  · rw [T.push e ran]; exact fun x mx => ⟨x, (push_keeps q cs).1.subset mx, rfl⟩
  · rw [T.adjacent e ran]; exact adjacent_payload R q cs

/-- **`SharedTimeline.Passes` for a server whose three filters are their texts.** Left to assume are the sources and the selector. -/
theorem passes {s : Live X} {R : History X Built → Reads X} (T : ∀ h, FromText (R h) (s.outer h).on (s.outerRun h).leaves)
    (others : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran →
      ∀ (i : Nat) k items, ks[i]? = some k → k ≠ scoredPosts → rs[i]? = some (some items) → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (answers : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran → rs.length = ks.length)
    (selector : ∀ h q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t →
      ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) : SharedTimeline.Passes s where
  others := others
  answers := answers
  filters h _ m _ _ _ _ _ _ ran x mx _ hx :=
    let ⟨y, my, e⟩ := filter_payload (T h) m ran x mx
    ⟨y, my, e.trans hx⟩
  selector := selector

/-- **The same for the servers of `SharedTimeline.server_passes`**, which hold X's texts for the source and the conversions. Its premise on filters is what the texts give. -/
theorem server_passes {A : Type} {U : OutputProof.Linked.Rest A} {K : History (OutputProof.Linked.Held A) Built → SharedTimeline.Knobs A} {s : Site (OutputProof.Linked.Held A)}
    {R : History (OutputProof.Linked.Held A) Built → Reads (OutputProof.Linked.Held A)} (T : ∀ h, FromText (R h) (s.outer h).on (s.outer h).leaves)
    (others : ∀ h k q items, k ≠ scoredPosts → (s.outer h).source k q = some items → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (selector : ∀ h q cs, ∀ x ∈ ((s.outer h).select forYou.selector q cs).1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) :
    SharedTimeline.Passes (SharedTimeline.serverOf U K s) :=
  SharedTimeline.server_passes others (fun h k m q cs x mx _ hx =>
    let ⟨y, my, e⟩ := filter_payload (T h) m (st := "") (h := []) (t := []) (r := (s.outer h).filter k q cs) rfl x mx
    ⟨y, my, e.trans hx⟩) selector

/-- **`NetworkProof.NoNew` for the same filters.** For You has no hydrators of candidates and no scorers. Left to assume is the selector. -/
theorem noNew {R : Reads X} {W : Works (Query X) (FeedItem X)} (T : FromText R W.on W.leaves)
    (selector : ∀ q cs, ∀ c ∈ (W.select forYou.selector q cs).1, ∀ i, NetworkProof.IsPost c i → ∃ d ∈ cs, NetworkProof.IsPost d i) :
    NetworkProof.NoNew (W.pipeline forYou) NetworkProof.IsPost := by
  have bare : forYou.hydrators = [] ∧ forYou.scorers = [] ∧ forYou.post = [] := by decide +kernel
  refine ⟨fun x m => ?_, fun x m => ?_, fun f m q cs c mc i is => ?_, selector, fun _ _ c mc i is => ⟨c, mc, is⟩⟩
  · unfold Works.pipeline at m; rw [bare.1, bare.2.2] at m; cases m
  · unfold Works.pipeline at m; rw [bare.2.1] at m; cases m
  · unfold Works.pipeline at m
    rw [← List.map_append] at m
    obtain ⟨k, mk, rfl⟩ := List.mem_map.1 m
    obtain ⟨d, md, e⟩ := filter_payload T mk (st := "") (h := []) (t := []) (r := W.filter k q cs) rfl c mc
    obtain ⟨p, hp, hi⟩ := is
    exact ⟨d, md, p, e.trans hp, hi⟩

/-- **No post appears in a finished request.** This is about the run itself and needs neither `Passes` nor `NoNew`. The selector of this run gave only payloads that it got, by assumption.
Then each selected payload is one that a source of this run answered with. -/
theorem from_sources {s : Live X} {h : History X Built} {R : Reads X} (T : FromText R (s.outer h).on (s.outerRun h).leaves) {q : Query X}
    {t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r)
    (selector : ∀ cs c, Within [] t ((s.outerRun h).leaves.selectorRun forYou.selector r.query cs) c → ∀ x ∈ c.1, ∃ y ∈ cs, y.item = x.item) :
    ∃ rs, Within [] t ((s.outerRun h).fetches.join ((forYou.sources.filter ((s.outer h).on · r.query)).map (sourceCall r.query))) rs ∧
      ∀ x ∈ r.selected, ∃ items, some items ∈ rs ∧ ∃ y ∈ items, y.item = x.item := by
  obtain ⟨rs, c, join, chose, sel, -, -⟩ := for_you_filters T did
  refine ⟨rs, join, fun x mx => ?_⟩
  rw [sel] at mx
  obtain ⟨y, my, e⟩ := late_payload R r.query c.1 x (List.mem_of_mem_take mx)
  have back : ∃ z ∈ (early R r.query (rs.flatMap (·.getD []))).1, z.item = y.item := by
    split at chose
    · exact selector _ _ chose y my
    · rw [chose] at my; exact ⟨y, my, rfl⟩
  obtain ⟨z, mz, e'⟩ := back
  obtain ⟨o, mo, mz⟩ := List.mem_flatMap.1 ((early_sublist R r.query _).subset mz)
  cases o with
  | none => cases mz
  | some items => exact ⟨items, mo, z, mz, e'.trans e⟩

/-- **The condition on whole items.** `SharedTimeline.Passes` once asked for this. -/
def WholeItems (s : Live X) : Prop := ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs st h' r t, (s.outerRun h).leaves.filterRun k q cs st h' = .ok r t → ∀ c ∈ r.1, c ∈ cs

/-- Two served posts with an ad between them. The second post has position 7. -/
def between (x : X) : List (FeedItem X) := [⟨0, .post { tweetId := 1 }⟩, ⟨1, .other x⟩, ⟨7, .post { tweetId := 1 }⟩]

/-- **It is false for every server whose third filter gives what its text gives**, if there is an ad `x` and the filter comes back on `between x`. The ad goes, and the second post gets
position 1. -/
theorem never_whole {s : Live X} {h : History X Built} {R : Reads X} (T : FromText R (s.outer h).on (s.outerRun h).leaves) {x : X} {a : Ad} (ad : R.ad x = some a)
    (back : ∀ k q cs, k.type = "AdAdjacentServedFilter" → ∃ st h' r t, (s.outerRun h).leaves.filterRun k q cs st h' = .ok r t) : ¬ WholeItems s := by
  intro all
  obtain ⟨k, mk, tk⟩ := List.mem_map.1 (show "AdAdjacentServedFilter" ∈ (forYou.filters ++ forYou.postFilters).map (·.type) by decide +kernel)
  obtain ⟨st, h', r, t, ran⟩ := back k (Small.queryOf x [1]) (between x) tk
  have sub := all h k mk _ _ _ _ _ _ ran
  have is : r.1 = [⟨0, .post { tweetId := 1 }⟩, ⟨1, .post { tweetId := 1 }⟩] := by
    rw [T.adjacent tk ran]
    simp [adjacent, enough, settle, round, firstFrom, before, findSwap, order, finish, trim, numbered, isAd, adOf, isServed, postOf, between, Small.queryOf, ad, i32]
  have m := sub ⟨1, .post { tweetId := 1 }⟩ (by rw [is]; simp)
  simp [between] at m

end OuterFilter
