import VisibilityTransferProof.Example

/-!
# What a hydrator does to a post, from what its text may write

`HydrationProof.Fields` reads off a text which fields it may write. It speaks about records, functions from field names to values. A post in `TimelineProof` is a value with a list of
fields. `view` gives the record of a value, and `Follows` says what is assumed of a hydrator with a given text:

* it gives a `PostCandidate` if it gets one. Rust has this from the type `&mut PostCandidate`;
* it does no more than its text may do, in the wide sense of `HydrationProof.Fields`.

Neither says that the visibility fields stay. That follows if the text writes none of the three (`Follows.keeps`).
-/
namespace VisibilityStage
open TimelineProof (Val)
open Bridge (Rs)
open FilterMissing (Reads field)
open VisibilityTransfer (Shown look look_iff)
open HydrationProof.Fields (Rec UpdateMay ApplyMay updateWrites applyWrites)
set_option autoImplicit false

/-! ## Posts and their fields -/

/-- The value is a `PostCandidate`, with any fields. -/
def Post (v : Val) : Prop := ∃ fs, v = .struct "PostCandidate" fs

/-- The fields of a value, as `HydrationProof.Fields` sees a candidate. `none` is a field that is not there. -/
def view (v : Val) : Rec (Option Val) := fun f => field f v

/-- The fields that `VisibilityTransfer.convert` needs. The filters read the first and the third. -/
def held : List String := ["visibility_action", "visibility_reason", "drop_ancillary_posts"]

theorem post_of {v : Val} {p : Shown} (h : look v = some p) : Post v := by
  obtain ⟨a, d⟩ := p
  obtain ⟨fs, e, _⟩ := look_iff.mp h
  exact ⟨fs, e⟩

/-- **What readability needs**: a `PostCandidate` whose three fields are those of a readable post is readable, and holds the same action and flag. -/
theorem look_kept {v w : Val} {p : Shown} (t : Post w) (h : look v = some p) (e : ∀ f ∈ held, view w f = view v f) : look w = some p := by
  obtain ⟨a, d⟩ := p
  obtain ⟨fs, rfl, k⟩ := look_iff.mp h
  obtain ⟨gs, rfl⟩ := t
  obtain ⟨r, hr⟩ := k.reason
  have e1 := (e "visibility_action" (by decide)).trans k.action
  have e2 := (e "visibility_reason" (by decide)).trans hr
  have e3 := (e "drop_ancillary_posts" (by decide)).trans k.drop
  exact look_iff.mpr ⟨gs, rfl, ⟨e1, ⟨r, e2⟩, e3⟩⟩

theorem readable {vs : List Val} {ps : List Shown} (h : vs.map look = ps.map some) {v : Val} (m : v ∈ vs) : ∃ p, look v = some p := by
  have k : look v ∈ vs.map look := List.mem_map.mpr ⟨v, m, rfl⟩
  rw [h] at k
  obtain ⟨p, _, e⟩ := List.mem_map.mp k
  exact ⟨p, e.symm⟩

/-! ## A hydrator with a text -/

/-- The text by which a hydrator writes: `update` of a plain one, `apply` of one with two phases. -/
inductive Text
  | one (f : Rs)
  | two (f : Rs)

/-- The fields that the text may write. `none`: the check of `HydrationProof.Fields` does not cover it. -/
def Text.writes : Text → Option (List String)
  | .one f => updateWrites f
  | .two f => applyWrites f

/-- **What is assumed of a hydrator with the text `t`.** It gives posts for posts, and does only what the text may do. Nothing is assumed about `enable`, about what it fetches, or
about whether it panics. -/
def Follows {Q : Type} : Text → Hydration.Part Q Val → Prop
  | .one f, .one h => ∀ c x : Val, Post c → Post (h.update c x) ∧ UpdateMay f (view c) (view (h.update c x))
  | .two f, .two h => ∀ (q : Q) (cs : List Val) (v : HydrationProof.Val Q Val), (∀ c ∈ cs, Post c) →
      (∀ c ∈ h.apply q cs v, Post c) ∧ ApplyMay f (cs.map view) ((h.apply q cs v).map view)
  | _, _ => False

/-- `update_all`, for an `update` that keeps readable posts as they are. -/
theorem keep_one {upd : Val → Val → Val} (k : ∀ c x p, look c = some p → look (upd c x) = some p) {cs : List Val} {ps : List Shown} (h : cs.map look = ps.map some)
    (rs : List (HydrationProof.Answer Val)) : (HydrationProof.settle upd cs rs).map look = ps.map some := by
  rw [← h]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map, HydrationProof.settle_get]
  cases e : cs[i]? with
  | none => rfl
  | some c =>
    obtain ⟨p, hp⟩ := readable h (List.mem_of_getElem? e)
    have kc : look (HydrationProof.apply1 upd c rs[i]?) = some p := by
      cases rs[i]? with
      | none => exact hp
      | some r =>
        cases r with
        | error _ => exact hp
        | ok x => exact k c x p hp
    exact congrArg some (kc.trans hp.symm)

theorem looks_of {vs ws : List Val} (l : ws.length = vs.length) (k : ∀ (i : Nat) (v w : Val), vs[i]? = some v → ws[i]? = some w → look w = look v) :
    ws.map look = vs.map look := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map]
  cases e : ws[i]? with
  | none =>
    have hi : ws.length ≤ i := List.getElem?_eq_none_iff.mp e
    have hv : vs[i]? = none := List.getElem?_eq_none (show vs.length ≤ i by omega)
    exact (congrArg (Option.map look) hv).symm
  | some w =>
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp e
    have hj : i < vs.length := by omega
    have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem hj
    exact (congrArg some (k i vs[i] w hv e)).trans (congrArg (Option.map look) hv).symm

/-- **A hydrator whose text writes none of the three fields keeps every readable list readable, with the same actions and flags.** -/
theorem Follows.keeps {Q : Type} {t : Text} {p : Hydration.Part Q Val} (h : Follows t p) (s : Hydration.spares held t.writes = true) (q : Q) {acc : List Val}
    {olds : List Shown} (old : acc.map look = olds.map some) (o : HydrationProof.Val Q Val) : (p.comp.apply q acc o).map look = olds.map some := by
  obtain ⟨ws, e, no⟩ := Hydration.spares_some s
  cases t with
  | one f =>
    cases p with
    | two g => exact (show False from h).elim
    | one g =>
      have e' : updateWrites f = some ws := e
      have h' : ∀ c x : Val, Post c → Post (g.update c x) ∧ UpdateMay f (view c) (view (g.update c x)) := h
      have k : ∀ c x p, look c = some p → look (g.update c x) = some p := by
        intro c x p hc
        obtain ⟨a, m⟩ := h' c x (post_of hc)
        exact look_kept a hc fun j hj => HydrationProof.Fields.update_frame e' m j (no j hj)
      simp only [Hydration.Part.comp, HydrationProof.Hyd.comp]
      split
      · split
        · exact keep_one k old _
        · exact old
      · exact old
  | two f =>
    cases p with
    | one g => exact (show False from h).elim
    | two g =>
      have e' : applyWrites f = some ws := e
      have h' : ∀ (q : Q) (cs : List Val) (v : HydrationProof.Val Q Val), (∀ c ∈ cs, Post c) →
          (∀ c ∈ g.apply q cs v, Post c) ∧ ApplyMay f (cs.map view) ((g.apply q cs v).map view) := h
      have k : ∀ v, (g.apply q acc v).map look = olds.map some := by
        intro v
        obtain ⟨a, m⟩ := h' q acc v fun _ hc => (readable old hc).elim fun _ hp => post_of hp
        obtain ⟨_, fr⟩ := HydrationProof.Fields.apply_frame e' m
        refine (looks_of (g.len q acc v) fun i c w hc hw => ?_).trans old
        have r1 : (acc.map view)[i]? = some (view c) := by rw [List.getElem?_map, hc]; rfl
        have r2 : ((g.apply q acc v).map view)[i]? = some (view w) := by rw [List.getElem?_map, hw]; rfl
        obtain ⟨p, hp⟩ := readable old (List.mem_of_getElem? hc)
        exact (look_kept (a w (List.mem_of_getElem? hw)) hp fun j hj => fr i _ _ r1 r2 j (no j hj)).trans hp.symm
      simp only [Hydration.Part.comp, HydrationProof.Two.comp]
      split
      · split
        · exact k _
        · exact old
      · exact old

end VisibilityStage
