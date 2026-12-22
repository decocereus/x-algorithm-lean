import FieldProof.Stage
import Hydration

/-!
`stage` is what the published runner does. `Hydration` parsed `hydrate_query` and `hydrate_dependent_query` of `candidate_pipeline.rs`.

There a failure and a panic are not the same. An `Err` leaves its fields and the stage goes on. A panic leaves no query at all.
-/
namespace FieldProof
open ServerProof NetworkProof WiringProof
open HydrationProof (callFn queryCtx futOf St Val queryResult)
variable {X C : Type} {W : Works (Query X) C}

/-- **The runner, if no hydrator that is on panics.** One that is off does not matter. -/
theorem runner_stage (ks : List Built) (q : Query X) (s : St (Query X) C)
    (calm : ∀ k ∈ ks, W.on k q = true → ((W.query k).hydrate q).isSome = true) :
    let r : HydrationProof.Res (Query X) C (Val (Query X) C) := .ok (.fut (.qry (stage W ks q))) s
    callFn (queryCtx C (ks.map W.queryComp)) HydrationProof.Src.hydrateQuery [.obj "pipeline" 0, .qry q] s = r ∧
      callFn (queryCtx C (ks.map W.queryComp)) HydrationProof.Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s = r := by
  have := Hydration.query_hydrators_sequential (C := C) (ks.map W.queryComp) q s (by
    intro x hx on; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact calm k hk on)
  rw [List.map_map] at this
  exact this

/-- **One that is on and panics ends the stage** without a query, whatever the others returned. -/
theorem runner_panic {ks : List Built} {k : Built} (hk : k ∈ ks) {q : Query X} (on : W.on k q = true) (panics : (W.query k).hydrate q = none)
    (s : St (Query X) C) : callFn (queryCtx C (ks.map W.queryComp)) HydrationProof.Src.hydrateQuery [.obj "pipeline" 0, .qry q] s = .ok .futPanic s ∧
      callFn (queryCtx C (ks.map W.queryComp)) HydrationProof.Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s = .ok .futPanic s := by
  have : (((ks.map W.queryComp).filter (HydrationProof.QueryComp.enable · q)).all fun x => (x.hydrate q).isSome) = false := by
    rw [List.all_eq_false]
    exact ⟨W.queryComp k, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k, hk, rfl⟩, on⟩, by
      show ¬(((W.query k).hydrate q).isSome = true); rw [panics]; exact nofun⟩
  have e : (queryResult C (ks.map W.queryComp) q : Val (Query X) C) = .futPanic := by
    rw [queryResult, Hydration.mapM_futOf, this]; rfl
  rw [HydrationProof.hydrate_query_run, HydrationProof.hydrate_dependent_query_run, e]
  exact ⟨rfl, rfl⟩

end FieldProof
