import FieldProof.Stage

/-!
Which fields are a hydrator's own, in two readings, and which hydrators share one.

1. The fields that its `hydrate` names in an `Ok`. That is another function with another text than `update`. In this reading each `update` writes its
   own fields and no others (`own_fields`). This compares two lists of names. That the first list is what `update` does to a query is `get_effect`. That
   `hydrate` can reach such an `Ok` is not proved, except for the texts that Lean runs.
2. The fields that it alone writes. In this reading the obligation is false (`shared_fields`, `shared_across`).
-/
namespace FieldProof
open ServerProof NetworkProof WiringProof

/-! ## Reading 1 -/

/-- **`update` writes the fields that `hydrate` fills**, all of them and no others, for all 35. `exits` can read every end of every
`hydrate`, and every assignment is one of the three ways. -/
theorem own_fields : ∀ type ∈ Src.hydrates.map (·.1), fields type ≠ [] ∧ (∀ p, p ∈ fields type ↔ p ∈ fills type) ∧ Exit.unknown ∉ exits type ∧
    (∀ x ∈ writes type, x.1 ∈ leaves ∧ x.2 ≠ .other) := by
  have all : ∀ type ∈ Src.hydrates.map (·.1), fields type ≠ [] ∧ (∀ p ∈ fields type, p ∈ fills type) ∧ (∀ p ∈ fills type, p ∈ fields type) ∧
      Exit.unknown ∉ exits type ∧ (∀ x ∈ writes type, x.1 ∈ leaves ∧ x.2 ≠ .other) := by decide +kernel
  intro type h
  obtain ⟨a, b, c, d⟩ := all type h
  exact ⟨a, fun p => ⟨b p, c p⟩, d⟩

/-- The two lists are about the same 35 types, in the same order. -/
theorem same_types : Src.hydrates.map (·.1) = NetworkProof.Src.updates.map (·.1) := by decide +kernel

theorem how_none {type : String} {p : Path} (h : p ∉ fields type) : how type p = none := by
  unfold fields at h
  unfold how
  generalize writes type = l at h ⊢
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, show (p == x.1) = false from by simpa using h.1]
    exact ih h.2

theorem how_some {type : String} {p : Path} (h : p ∈ fields type) : how type p ≠ none := by
  unfold fields at h
  unfold how
  generalize writes type = l at h ⊢
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rw [List.map_cons, List.mem_cons] at h
    rw [List.lookup_cons]
    cases e : p == x.1 with
    | true => exact nofun
    | false => exact ih (h.resolve_left (by simpa using e))

/-! ## Reading 2 -/

/-- The hydrators of `w` that write `p`. -/
def writers (w : Wiring) (p : Path) : List String := ((w.query ++ w.dependent).filter fun k => (fields k.type).contains p).map (·.type)

/-- The fields with more than one writer. -/
def sharedIn (w : Wiring) : List (Path × List String) := (leaves.map fun p => (p, writers w p)).filter fun x => 1 < x.2.length

/-- **The shared fields of each pipeline.** All others have one writer or none. -/
theorem shared_fields :
    sharedIn forYou = [(["video_carousel_eligible"], ["ServedHistoryQueryHydrator", "VideoCarouselTapperQueryHydrator"])] ∧
    sharedIn phoenix = [(["video_carousel_hidden"],
      ["VideoCarouselSeeLessOftenQueryHydrator", "VideoCarouselBackoffQueryHydrator", "VideoCarouselBackoffScheduleQueryHydrator"])] ∧
    ∀ w ∈ [rankedFollowing, following, reverseChron, phoenixScores], sharedIn w = [] := by decide +kernel

/-- **Across a clone.** For You and Ranked Following hand their hydrated query to Phoenix, which hydrates it again. Following hands its own to
`ReverseChronPostsPipeline`, which has no query hydrators. -/
theorem shared_across :
    ((leaves.filter fun p => writers forYou p ≠ [] ∧ writers phoenix p ≠ []).map fun p => (p, writers forYou p, writers phoenix p)) =
      [(["user_demographics"], ["AdsUserStateQueryHydrator"], ["UserDemographicsQueryHydrator"])] ∧
    (leaves.filter fun p => writers rankedFollowing p ≠ [] ∧ writers phoenix p ≠ []) = [] := by decide +kernel

/-- **At the published switches no two hydrators that run write the same field**, in one pipeline or across the clone. Of each group above at most
one is not `off`. -/
theorem shared_off : (∀ w ∈ pipelines, ∀ x ∈ sharedIn w, ((w.query ++ w.dependent).filter fun k => (fields k.type).contains x.1 &&
      (condition k).elim true fun c => decide (c.state ≠ .off)).length ≤ 1) ∧
    (forYou.query.filter fun k => k.type == "AdsUserStateQueryHydrator").map (fun k => (condition k).map (·.state)) = [some .off] := by decide +kernel

/-- **The same for `on`, on every query**, for any components whose switches have the published defaults. `on` follows the text of each `enable`. -/
theorem shared_on {Q C : Type} {W : Works Q C} (d : W.AtDefaults) (q : Q) :
    (∀ w ∈ pipelines, ∀ x ∈ sharedIn w, ((w.query ++ w.dependent).filter fun k => (fields k.type).contains x.1 && W.on k q).length ≤ 1) ∧
    ∀ k ∈ forYou.query, k.type = "AdsUserStateQueryHydrator" → W.on k q = false := by
  have off : ∀ k : Built, W.on k q = true → (condition k).elim true (fun c => decide (c.state ≠ .off)) = true := fun k on => by
    cases h : condition k with
    | none => rfl
    | some c => exact decide_eq_true fun s => by rw [(at_defaults d h q).2 s] at on; cases on
  refine ⟨fun w hw x hx => Nat.le_trans ?_ (shared_off.1 w hw x hx), fun k hk type => ?_⟩
  · rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun k _ h => ?_
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, off k h.2⟩
  · have s := (by decide +kernel : ∀ k ∈ forYou.query, k.type = "AdsUserStateQueryHydrator" → (condition k).map (·.state) = some .off) k hk type
    cases h : condition k with
    | none => rw [h] at s; cases s
    | some c => rw [h] at s; exact (at_defaults d h q).2 (Option.some.inj s)

/-! ## Ends without the fields -/

def typesWhere (f : String → Bool) : List String := (Src.hydrates.map (·.1)).filter f

/-- **Two hydrators have no `Err`.** They say with an `Ok` that they found nothing. -/
theorem no_error : typesWhere (fun t => !(exits t).contains .err) = ["IpQueryHydrator", "VideoCarouselCtrModelQueryHydrator"] := by decide +kernel

/-- **Three can return `Ok` and leave some of their fields to `Default::default()`.** `update` then writes these defaults. -/
theorem short_ends : (typesWhere fun t => (exits t).any fun | .made ps => ps ≠ fields t && !(fields t).all ps.contains | _ => false).map
      (fun t => (t, (exits t).filter fun | .made ps => !(fields t).all ps.contains | _ => false)) =
    [("CachedPostsQueryHydrator", [.made []]), ("CrossAccountSeenQueryHydrator", [.made []]),
      ("UnderTheHoodSettingQueryHydrator", [.made [["under_the_hood_setting_enabled"]]])] := by decide +kernel

/-- **Eight have a time limit of their own.** The runner gives none. -/
theorem time_limits : (Src.hydrates.filter fun x => limits x.2 ≠ []).map (fun x => (x.1, (limits x.2).length)) =
    [("CachedPostsQueryHydrator", 2), ("ExplicitEngagementSignalsQueryHydrator", 1), ("FollowedGrokTopicsQueryHydrator", 1),
      ("FollowedStarterPacksQueryHydrator", 1), ("ImplicitEngagementSignalsQueryHydrator", 1), ("RecentSearchQueriesQueryHydrator", 1),
      ("UserInferredGenderQueryHydrator", 1), ("UserInstalledAppsQueryHydrator", 1)] := by decide +kernel

end FieldProof
