import SharedTimelineProof.Path

/-!
The assumptions of `SharedTimeline.answered` can be met together, whatever the other components do.

`serverOf` puts all four texts into a server: `source` and the hydrator with the cell that they share, and the two conversions.
-/
namespace SharedTimeline
open ServerProof (V Query FeedItem History)
open WiringProof PathProof
open OutputProof.Linked (Held Rest linked)
open ReplyProof (Pair)
open StageRunner (Ensures inTurn inTurn_contract)
open StageProof (sourceCall)
open ForYou

variable {A : Type}

/-- `s` with the four texts. -/
def serverOf (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Site (Held A)) : Live (Held A) :=
  Pair.living (fun h => pairOf U (K h)) (linked U s)

/-- The conversions are in it. -/
theorem server_linked (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Site (Held A)) : liveLinked U (serverOf U K s) = serverOf U K s := rfl

variable {U : Rest A} {K : History (Held A) Built → Knobs A} {s : Site (Held A)}

/-- A hydrator whose `update` keeps `f` of a candidate keeps it, whatever its `hydrate` gives. -/
theorem applies_keep {Q C β : Type} (h : HydrationProof.Hyd Q C) (f : C → β) (keep : ∀ c d, f (h.update c d) = f c) (q : Q) (cs : List C) (o : HydrationProof.Val Q C) :
    (h.comp.apply q cs o).map f = cs.map f := by
  unfold HydrationProof.Hyd.comp
  dsimp only
  split
  · split
    · unfold HydrationProof.settle; exact Delivery.updateAll_map f _ keep _ _
    · rfl
  · rfl

/-- New positions, as `AdAdjacentServedFilter` writes them (`ad_adjacent_served_filter.rs`, line 122). -/
def numbered {X : Type} (xs : List (FeedItem X)) : List (FeedItem X) := xs.mapIdx fun i x => { x with position := i }

/-- The posts are the same, in the same order. -/
theorem numbered_items {X : Type} (xs : List (FeedItem X)) : (numbered xs).map (·.item) = xs.map (·.item) := by
  refine List.ext_getElem? fun i => ?_
  unfold numbered
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map]
  cases xs[i]? <;> rfl

/-- **A filter may move and number what it keeps.** Then `Passes` holds for it, though the items it gives need not be those it got. -/
theorem numbered_posts {X : Type} {xs cs : List (FeedItem X)} (sub : ∀ x ∈ xs, x ∈ cs) : ∀ x ∈ numbered xs, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p := by
  intro x m p hx
  have a : x.item ∈ (numbered xs).map (·.item) := List.mem_map_of_mem m
  rw [numbered_items] at a
  obtain ⟨y, my, e⟩ := List.mem_map.1 a
  exact ⟨y, sub y my, e.trans hx⟩

/-- **`Passes` holds** if the sources, filters and the selector of For You treat posts as this release does. -/
theorem server_passes (others : ∀ h k q items, k ≠ scoredPosts → (s.outer h).source k q = some items → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs,
      ∀ x ∈ ((s.outer h).filter k q cs).1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p)
    (selector : ∀ h q cs, ∀ x ∈ ((s.outer h).select forYou.selector q cs).1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) :
    Passes (serverOf U K s) := by
  have join : ∀ h, StageRunner.KeepsOrder ((serverOf U K s).outerRun h).fetches.join fun v r => ∀ k q items, v = sourceCall q k → k ≠ scoredPosts →
      r = some items → ∀ x ∈ items, ∀ p, x.item ≠ .post p := fun h => by
    refine inTurn_contract _ _ (fun v => ?_) false
    unfold Live.ask
    split
    · next k _ q t =>
      refine .call _ fun h' r t' e => ?_
      intro k' q' items v' ne got
      injection v' with a _ b
      injection a with _ a
      injection b with b _
      injection b with b
      subst a b
      rw [ite_eq_right ne] at e
      injection e with e
      exact others h _ _ items ne (e.trans got)
    · intro _ _ _ e; cases e
  refine ⟨fun h ks q h' rs ran e i k items hk ne hr => ?_, fun h ks q h' rs ran e => ?_, fun h k m q cs st h' r t e x mx => ?_, fun h q cs h' r t e x mx => ?_⟩
  · exact (join h _ _ _ _ e).2 i _ _ (by rw [List.getElem?_map, hk]; rfl) hr k q items rfl ne rfl
  · simpa using (join h _ _ _ _ e).1
  · injection e with e _
    rw [← e] at mx
    exact filters h k m q cs x mx
  · injection e with e _
    rw [← e] at mx
    exact selector h q cs x mx

/-- **`Quiet` holds** if no query hydrator writes the cell. -/
theorem server_quiet (outer : ∀ h k q r, (((s.outer h).query k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies)
    (inner : ∀ h k q r, (((s.inner h).query k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies) : Quiet (serverOf U K s) :=
  ⟨fun h _ k q r => outer h k q r, fun h _ k q r => inner h k q r⟩

/-- **All that `answered` assumes, from conditions on the components.** -/
theorem server_met (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q)
    (thunder : ∀ h k q, k.type = "ThunderSource" → (s.inner h).on k q = !(askedIn q).cached)
    (reader : ∀ h k q, k.type = "FollowingRepliedUsersHydrator" → (s.inner h).on k q = (pairOf U (K h)).reads q)
    (others : ∀ h, ∀ k ∈ phoenix.post, k.type ≠ "FollowingRepliedUsersHydrator" → ∀ q cs o,
      ((((s.inner h).hydrator k).comp.apply q cs o).map fun c => ((pairOf U (K h)).shown c, (pairOf U (K h)).seen c)) =
        cs.map fun c => ((pairOf U (K h)).shown c, (pairOf U (K h)).seen c))
    (filters : ∀ h, ∀ k ∈ phoenix.postFilters, ∀ q cs, ∀ c ∈ ((s.inner h).filter k q cs).1, c ∈ cs) :
    (liveLinked U (serverOf U K s)).Sound ∧ Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U (serverOf U K s)) :=
  Pair.living_sound (P := fun h => pairOf U (K h)) (s := linked U s) (fun h => faithful U (K h)) enable thunder reader others filters

end SharedTimeline
