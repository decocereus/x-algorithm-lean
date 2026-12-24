import VisibilityStageProof.Frame

/-!
# The stage after the selection, one hydrator after another

`Hydration.hydrators_in_order` runs the stage before the selection one hydrator at a time. Here the same is said of the parsed `hydrate_post_selection`, with what a panic does and
what stays true along the way. All of it holds for any hydrators and any type of candidate.
-/
namespace VisibilityStage
open HydrationProof (Sched St Res futOf cands)
open Hydration (Part inOrder calmSched)
set_option autoImplicit false
variable {Q C : Type}

theorem applied_unspawned (S : Sched Q C) (ps : List (Part Q C)) (q : Q) :
    Hydration.applied S ps false q = HydrationProof.enabledIds (ps.map Part.comp) q := rfl

/-- The stage after the selection spawns no task, so the runtime has nothing to choose. -/
theorem after_any (S S' : Sched Q C) (ps : List (Part Q C)) (q : Q) (cs : List C) : Hydration.after S ps false q cs = Hydration.after S' ps false q cs := by
  unfold Hydration.after
  rw [applied_unspawned S ps q, applied_unspawned S' ps q]

theorem calm_any (S S' : Sched Q C) (ps : List (Part Q C)) (q : Q) (cs : List C) : Hydration.calm S ps false q cs = Hydration.calm S' ps false q cs := by
  unfold Hydration.calm
  rw [applied_unspawned S ps q, applied_unspawned S' ps q]

/-- **The parsed `hydrate_post_selection`** gives what its enabled hydrators give one after another. Each reads the posts as they were before the stage. If one panics, so does the
stage. -/
theorem post_in_order (S : Sched Q C) (ps : List (Part Q C)) (q : Q) (cs : List C) (s : St Q C) :
    Hydration.hydratePost S ps q cs s = .ok (futOf ((inOrder q cs (ps.filter fun p => p.comp.enable q) cs).map cands)) s := by
  have c := Hydration.hydrators_in_order calmSched Hydration.calmSched_sorts ps false q cs s
  rw [Hydration.kept_enabled calmSched ps false q (by simp), Hydration.hydrate_stage calmSched Hydration.calmSched_sorts ps false q cs s,
    calm_any calmSched S ps q cs, after_any calmSched S ps q cs] at c
  exact (Hydration.hydrate_post_stage S ps q cs s).trans c

/-- **When the stage panics**: exactly if one of the hydrators that run panics. -/
theorem in_order_none {q : Q} {snapshot : List C} {ps : List (Part Q C)} : ∀ {acc : List C},
    inOrder q snapshot ps acc = none ↔ ∃ p ∈ ps, p.comp.fetch q snapshot = none := by
  induction ps with
  | nil =>
    intro acc
    constructor
    · intro h
      have h' : some acc = none := h
      cases h'
    · rintro ⟨p, m, _⟩
      cases m
  | cons p ps ih =>
    intro acc
    show (p.comp.fetch q snapshot).bind (fun o => inOrder q snapshot ps (p.comp.apply q acc o)) = none ↔ _
    cases e : p.comp.fetch q snapshot with
    | none => exact ⟨fun _ => ⟨p, List.mem_cons_self, e⟩, fun _ => rfl⟩
    | some o =>
      show inOrder q snapshot ps (p.comp.apply q acc o) = none ↔ _
      constructor
      · intro h
        obtain ⟨x, m, hx⟩ := ih.mp h
        exact ⟨x, List.mem_cons_of_mem _ m, hx⟩
      · rintro ⟨x, m, hx⟩
        rcases List.mem_cons.mp m with k | m
        · rw [k, e] at hx
          cases hx
        · exact ih.mpr ⟨x, m, hx⟩

/-- What every hydrator keeps, the stage keeps. -/
theorem in_order_inv (P : List C → Prop) (q : Q) (snapshot : List C) (ps : List (Part Q C)) (k : ∀ p ∈ ps, ∀ acc o, P acc → P (p.comp.apply q acc o)) :
    ∀ acc out, P acc → inOrder q snapshot ps acc = some out → P out := by
  induction ps with
  | nil =>
    intro acc out h e
    have e' : some acc = some out := e
    cases e'
    exact h
  | cons p ps ih =>
    intro acc out h e
    have e' : (p.comp.fetch q snapshot).bind (fun o => inOrder q snapshot ps (p.comp.apply q acc o)) = some out := e
    obtain ⟨o, _, r⟩ := Option.bind_eq_some_iff.mp e'
    exact ih (fun x m => k x (List.mem_cons_of_mem _ m)) _ _ (k p List.mem_cons_self acc o h) r

end VisibilityStage
