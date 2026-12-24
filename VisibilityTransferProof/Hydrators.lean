import VisibilityTransferProof.Filters

/-!
# From both visibility hydrators to the two filters

`FilterMissingProof/Lookup.lean` says what each parsed hydrator leaves in one post. Here that is stated for the whole list, through what the parsed framework sees of a hydrator
(`comp.fetch` and `comp.apply`), and joined to the conversion and the parsed filters. The earlier values `olds` are arbitrary, one pair for each post.

Only the visibility hydrator runs between the earlier values and the conversion. Other hydrators, filters and scorers are not covered.
-/
namespace VisibilityTransfer
open TimelineProof (World Reply Val Cand ancillary fetched selfV queryV)
open Visibility (Act)
open FilterMissing (Reads Same seen newAct newDrop vfKeeps ancillaryKeeps stays forYou following forYouSlot forYouReply followingReply)
set_option autoImplicit false

/-! ## The values after the lookup -/

/-- What the post `c` holds after the lookup with the reply `m`, if it held `p` before. -/
def settled (m : Reply) (c : Cand) (p : Shown) : Shown := (newAct p.1 (m.get c.id), newDrop p.2 (ancillary m c) (m.get c.id))

/-- The same for a list of posts, place by place. -/
def settledAll (m : Reply) : List Cand → List Shown → List Shown
  | c :: cs, p :: ps => settled m c p :: settledAll m cs ps
  | _, _ => []

/-- **After an error for the post itself, the earlier values stay**, whatever they were. -/
theorem settled_failed {m : Reply} {c : Cand} {e : Val} (h : m.get c.id = some (.err e)) (p : Shown) : settled m c p = p := by
  unfold settled
  rw [h]
  rfl

/-- **Without an entry in the reply, the action is cleared** and the attached posts set the flag. Nothing earlier is left. -/
theorem settled_absent {m : Reply} {c : Cand} (h : m.get c.id = none) (p : Shown) : settled m c p = (none, some (ancillary m c)) := by
  unfold settled
  rw [h]
  rfl

/-- **An answer replaces both earlier values.** -/
theorem settled_answered {m : Reply} {c : Cand} {a : Act} {r : Val} (h : m.get c.id = some (.ok a r)) (p : Shown) :
    settled m c p = (some a, some (ancillary m c)) := by
  unfold settled
  rw [h]
  rfl

/-! ## Lists -/

theorem looks_length {vs : List Val} {ps : List Shown} (h : vs.map look = ps.map some) : vs.length = ps.length := by
  have e := congrArg List.length h
  rwa [List.length_map, List.length_map] at e

theorem look_at {vs : List Val} {ps : List Shown} (h : vs.map look = ps.map some) {i : Nat} {p : Shown} (hp : ps[i]? = some p) :
    ∃ v, vs[i]? = some v ∧ look v = some p := by
  have e : (vs.map look)[i]? = (ps.map some)[i]? := by rw [h]
  rw [List.getElem?_map, List.getElem?_map, hp] at e
  exact Option.map_eq_some_iff.mp e

theorem typed_of {vs : List Val} {ps : List Shown} (h : vs.map look = ps.map some) : ∀ v ∈ vs, ∃ a d, Reads v a d := by
  intro v hv
  have k : look v ∈ vs.map look := List.mem_map.mpr ⟨v, hv, rfl⟩
  rw [h] at k
  obtain ⟨p, _, e⟩ := List.mem_map.mp k
  exact ⟨p.1, p.2, look_iff.mp e.symm⟩

/-- From one place to the whole list. -/
theorem looks_of_places (m : Reply) (cs : List Cand) : ∀ (ps : List Shown) (vs : List Val), vs.length = cs.length → ps.length = cs.length →
    (∀ (i : Nat) (c : Cand) (p : Shown), cs[i]? = some c → ps[i]? = some p → ∃ v, vs[i]? = some v ∧ look v = some (settled m c p)) →
    vs.map look = (settledAll m cs ps).map some := by
  induction cs with
  | nil =>
    intro ps vs l1 l2 _
    have e1 : vs = [] := List.length_eq_zero_iff.mp l1
    have e2 : ps = [] := List.length_eq_zero_iff.mp l2
    subst e1 e2
    rfl
  | cons c cs ih =>
    intro ps vs l1 l2 h
    cases vs with
    | nil => simp at l1
    | cons v vs =>
      cases ps with
      | nil => simp at l2
      | cons p ps =>
        obtain ⟨w, hw, e⟩ := h 0 c p rfl rfl
        have hw' : v = w := by simpa using hw
        rw [← hw'] at e
        have t := ih ps vs (by simpa using l1) (by simpa using l2) fun i c' p' h1 h2 => by
          obtain ⟨w, k1, k2⟩ := h (i + 1) c' p' (by simpa using h1) (by simpa using h2)
          exact ⟨w, by simpa using k1, k2⟩
        show look v :: vs.map look = some (settled m c p) :: (settledAll m cs ps).map some
        rw [e, t]

/-! ## What the framework hands on -/

section
variable {Q C : Type}

theorem one_fetches (h : HydrationProof.Hyd Q C) (q : Q) (cs : List C) {rs : List (Except String C)} (H : h.hydrate q cs = some rs) :
    ∃ o, h.comp.fetch q cs = some o :=
  ⟨_, by simp only [HydrationProof.Hyd.comp, HydrationProof.Hyd.out, H]; rfl⟩

theorem two_applies (h : HydrationProof.Two Q C) (q : Q) (cs acc : List C) {v : HydrationProof.Val Q C} (H : h.fetch q cs = some (.ok v)) :
    ∃ o, h.comp.fetch q cs = some o ∧ h.comp.apply q acc o = h.apply q acc v := by
  refine ⟨HydrationProof.output (.box HydrationProof.Two.fetchedTy (.good v)), ?_, ?_⟩
  · simp [HydrationProof.Two.comp, HydrationProof.Two.out, H, HydrationProof.Two.encF]
  · simp [HydrationProof.Two.comp, HydrationProof.output]
end

/-! ## Both hydrators, for whole lists

`cs` are the posts that the hydrator was given, and `acc` the posts to which the framework applies the answers. They hold `olds`. -/

section
variable (W : World) (msg : Val → String) (strato rust : Val) (on : Val → Bool) (u : Nat) (xai : Bool) (prm os : List (String × Val))

/-- **For You: every place after the parsed `hydrate` and `update`.** -/
theorem for_you_looks (cs : List Cand) (acc : List Val) (olds : List Shown) (l : acc.length = cs.length) (old : acc.map look = olds.map some) :
    ∃ o, (forYou W msg (selfV strato rust) on).comp.fetch (queryV u xai prm os) (cs.map Cand.enc) = some o ∧
      ((forYou W msg (selfV strato rust) on).comp.apply (queryV u xai prm os) acc o).map look =
        (settledAll (forYouReply W strato rust u xai prm os cs) cs olds).map some := by
  obtain ⟨o, ho⟩ := one_fetches (forYou W msg (selfV strato rust) on) (queryV u xai prm os) (cs.map Cand.enc)
    (FilterMissing.hydrate_answers W msg strato rust u xai prm os cs)
  have l' : acc.length = (cs.map Cand.enc).length := by rw [List.length_map, l]
  refine ⟨o, ho, looks_of_places (forYouReply W strato rust u xai prm os cs) cs olds _ ?_ ((looks_length old).symm.trans l) ?_⟩
  · exact ((forYou W msg (selfV strato rust) on).comp.len (queryV u xai prm os) acc o).trans l
  · intro i c p hc hp
    obtain ⟨cur, hcur, e⟩ := look_at old hp
    have s := (FilterMissing.for_you_slot W msg strato rust on u xai prm os cs i c hc cur p.1 p.2 (look_iff.mp e)).1
    have s' := look_iff.mpr s
    refine ⟨forYouSlot W msg strato rust on u xai prm os cs i cur, ?_, s'⟩
    rw [Hydration.one_apply (forYou W msg (selfV strato rust) on) (queryV u xai prm os) (cs.map Cand.enc) acc o ho l' i, hcur]
    rfl

/-- **Following: every place after the parsed `fetch` and `apply`.** -/
theorem following_looks (cs : List Cand) (acc : List Val) (olds : List Shown) (l : acc.length = cs.length) (old : acc.map look = olds.map some) :
    ∃ o, (following W msg (selfV strato rust) on).comp.fetch (queryV u xai prm os) (cs.map Cand.enc) = some o ∧
      ((following W msg (selfV strato rust) on).comp.apply (queryV u xai prm os) acc o).map look =
        (settledAll (followingReply W strato rust u xai prm os cs) cs olds).map some := by
  have H : (following W msg (selfV strato rust) on).fetch (queryV u xai prm os) (cs.map Cand.enc) =
      some (.ok (HydrationProof.cands (cs.map (fetched W (followingReply W strato rust u xai prm os cs))))) :=
    FilterMissing.following_fetch W msg strato rust u xai prm os cs
  obtain ⟨o, ho, ha⟩ := two_applies (following W msg (selfV strato rust) on) (queryV u xai prm os) (cs.map Cand.enc) acc H
  refine ⟨o, ho, ?_⟩
  rw [ha]
  refine looks_of_places (followingReply W strato rust u xai prm os cs) cs olds _ ?_ ((looks_length old).symm.trans l) ?_
  · exact ((following W msg (selfV strato rust) on).len (queryV u xai prm os) acc _).trans l
  · intro i c p hc hp
    obtain ⟨cur, hcur, e⟩ := look_at old hp
    obtain ⟨out, h1, h2, _⟩ := FilterMissing.following_slot W msg (selfV strato rust) (queryV u xai prm os) on (followingReply W strato rust u xai prm os cs) cs acc l
      (typed_of old) i c hc cur hcur p.1 p.2 (look_iff.mp e)
    have h3 := look_iff.mpr h2
    exact ⟨out, h1, h3⟩

section
variable {F : Type} (base : Val → Bridge.Cand F) (fm : Bridge.FloatModel F) (q : Bridge.Query F)

/-- **For You, from the lookup through the conversion and both parsed filters.** For any client, any posts and any earlier actions and flags, the conversion accepts what the
hydrator leaves, and the filters leave and remove exactly this. -/
theorem for_you_late (cs : List Cand) (acc : List Val) (olds : List Shown) (l : acc.length = cs.length) (old : acc.map look = olds.map some) :
    ∃ o, (forYou W msg (selfV strato rust) on).comp.fetch (queryV u xai prm os) (cs.map Cand.enc) = some o ∧
      late base fm q ((forYou W msg (selfV strato rust) on).comp.apply (queryV u xai prm os) acc o) =
        some (remaining base ((forYou W msg (selfV strato rust) on).comp.apply (queryV u xai prm os) acc o) (settledAll (forYouReply W strato rust u xai prm os cs) cs olds),
          gone base ((forYou W msg (selfV strato rust) on).comp.apply (queryV u xai prm os) acc o) (settledAll (forYouReply W strato rust u xai prm os cs) cs olds)) := by
  obtain ⟨o, ho, h⟩ := for_you_looks W msg strato rust on u xai prm os cs acc olds l old
  exact ⟨o, ho, late_source base fm q h⟩

/-- **Following, from the lookup through the conversion and both parsed filters.** -/
theorem following_late (cs : List Cand) (acc : List Val) (olds : List Shown) (l : acc.length = cs.length) (old : acc.map look = olds.map some) :
    ∃ o, (following W msg (selfV strato rust) on).comp.fetch (queryV u xai prm os) (cs.map Cand.enc) = some o ∧
      late base fm q ((following W msg (selfV strato rust) on).comp.apply (queryV u xai prm os) acc o) =
        some (remaining base ((following W msg (selfV strato rust) on).comp.apply (queryV u xai prm os) acc o) (settledAll (followingReply W strato rust u xai prm os cs) cs olds),
          gone base ((following W msg (selfV strato rust) on).comp.apply (queryV u xai prm os) acc o) (settledAll (followingReply W strato rust u xai prm os cs) cs olds)) := by
  obtain ⟨o, ho, h⟩ := following_looks W msg strato rust on u xai prm os cs acc olds l old
  exact ⟨o, ho, late_source base fm q h⟩
end

/-! ## One post, without `Same` as a premise -/

section
variable {F : Type} (base : Val → Bridge.Cand F)

/-- **For You, one post.** As `FilterMissing.for_you_slot`, and then: the post can be converted, the result is the same post, and both filters keep it exactly if `stays` lets the
new values. -/
theorem for_you_post (cs : List Cand) (i : Nat) (c : Cand) (hc : cs[i]? = some c) (cur : Val) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads cur a₀ d₀) :
    ∃ b, convert base (forYouSlot W msg strato rust on u xai prm os cs i cur) = some b ∧ Same (forYouSlot W msg strato rust on u xai prm os cs i cur) b ∧
      ∀ bs : List (Bridge.Cand F), b ∈ bs → (b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔
        stays (newAct a₀ ((forYouReply W strato rust u xai prm os cs).get c.id))
          (newDrop d₀ (ancillary (forYouReply W strato rust u xai prm os cs) c) ((forYouReply W strato rust u xai prm os cs).get c.id)) = true) :=
  transfer base (FilterMissing.for_you_slot W msg strato rust on u xai prm os cs i c hc cur a₀ d₀ old).1

/-- **For You, a failed lookup.** The earlier values decide. Here the post of the filters is computed, not assumed to be the same. -/
theorem for_you_failed (cs : List Cand) (i : Nat) (c : Cand) (hc : cs[i]? = some c) (cur : Val) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads cur a₀ d₀)
    (e : Val) (failed : (forYouReply W strato rust u xai prm os cs).get c.id = some (.err e)) :
    ∃ b, convert base (forYouSlot W msg strato rust on u xai prm os cs i cur) = some b ∧
      ∀ bs : List (Bridge.Cand F), b ∈ bs → (b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ stays a₀ d₀ = true) := by
  have k := (FilterMissing.for_you_slot W msg strato rust on u xai prm os cs i c hc cur a₀ d₀ old).2 e failed
  rw [k]
  obtain ⟨b, h1, _, h2⟩ := transfer base old
  exact ⟨b, h1, h2⟩
end
end

section
variable {F : Type} (base : Val → Bridge.Cand F)

/-- **Following, one post**, for any reply `m`. After an error for its own ID the post is unchanged, so the earlier values decide. -/
theorem following_post (W : World) (msg : Val → String) (self q : Val) (on : Val → Bool) (m : Reply) (cs : List Cand) (acc : List Val) (l : acc.length = cs.length)
    (typed : ∀ v ∈ acc, ∃ a d, Reads v a d) (i : Nat) (c : Cand) (hc : cs[i]? = some c) (cur : Val) (at_ : acc[i]? = some cur) (a₀ : Option Act) (d₀ : Option Bool)
    (old : Reads cur a₀ d₀) :
    ∃ out b, ((following W msg self on).apply q acc (HydrationProof.cands (cs.map (fetched W m))))[i]? = some out ∧ convert base out = some b ∧ Same out b ∧
      (∀ bs : List (Bridge.Cand F), b ∈ bs → (b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔
        stays (newAct a₀ (m.get c.id)) (newDrop d₀ (ancillary m c) (m.get c.id)) = true)) ∧
      ∀ e, m.get c.id = some (.err e) → out = cur := by
  obtain ⟨out, h1, h2, h3⟩ := FilterMissing.following_slot W msg self q on m cs acc l typed i c hc cur at_ a₀ d₀ old
  obtain ⟨b, c1, c2, c3⟩ := transfer base h2
  exact ⟨out, b, h1, c1, c2, c3, h3⟩

/-- **After the stage.** `FilterMissing.failed_through_stage` gives a post `v` with the two fields of `c`. If `v` can be converted, `Same` need not be assumed for the result. That
`v` can be converted stays a premise here: the theorem on the stage speaks about the two fields only, and the other hydrators are not run. -/
theorem stage_post {v : Val} {c : Cand} (h : seen v = seen c.enc) (a₀ : Option Act) (d₀ : Option Bool) (old : Reads c.enc a₀ d₀) {b : Bridge.Cand F}
    (hb : convert base v = some b) (bs : List (Bridge.Cand F)) (m : b ∈ bs) : b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ stays a₀ d₀ = true :=
  FilterMissing.stage_decision h a₀ d₀ old b (convert_same base hb) bs m
end

end VisibilityTransfer
