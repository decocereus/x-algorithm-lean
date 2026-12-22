import HydrationProof.Pipeline

/-! `fetch_candidates`, run from source for any list of sources. -/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

section
variable (hs : List (SourceComp Q C))
@[hyd] theorem sourceCtx_run : (sourceCtx hs).meth "source" "run" =
    some fun i vs s => callFn (sourceOwn hs) Src.sourceRun (.obj "source" i :: vs) s := rfl
@[hyd] theorem sourceCtx_all : (sourceCtx hs).meth "pipeline" "sources" =
    some fun _ _ s => .ok (.list ((List.range hs.length).map sourceHandle)) s := rfl
@[hyd] theorem sourceCtx_enable : (sourceCtx hs).meth "source" "enable" = some fun i vs s => match hs[i]?, vs with
    | some h, [.qry q] => .ok (.bool (h.enable q)) s
    | _, _ => .stuck "enable" := rfl
end

theorem source_run_run (hs : List (SourceComp Q C)) (i : Nat) (h : SourceComp Q C) (hi : hs[i]? = some h) (q : Q)
    (t : String) (s : St Q C) :
    callFn (sourceOwn hs) Src.sourceRun [.obj "source" i, .qry q, stage t] s =
      .ok (futOf ((h.source q).map encS)) s := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
  rcases e : h.source q with _ | e | v <;>
    simp [hyd, Src.sourceRun, sourceOwn, h1, h2, e, encS]

/-! ## Joining the lists -/

/-- The lists of the sources that succeeded. -/
def oks (rs : List (Except String (List C))) : List (List C) := rs.filterMap Except.toOption

theorem flat_encS (rs : List (Except String (List C))) :
    flat (rs.map (encS (Q := Q))) = some ((oks rs).map cands) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp only [List.map_cons, encS, flat, ih] <;> rfl

theorem sumF_lengths (ls : List (List C)) (s : St Q C) (h : ls.flatten.length < 2 ^ 64) :
    sumF (ls.map fun l => .nat l.length) s = .ok (.nat ls.flatten.length) s := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatten_cons, List.length_append] at h ⊢
    have := ih (by omega)
    simp only [List.map_cons, sumF, this, Res.bind, usize, h, ite_true]

theorem flatten_nonempty (ls : List (List C)) : (ls.filter fun l => !l.isEmpty).flatten = ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih => cases l <;> simp [ih]

theorem fetchAll_eq (hs : List (SourceComp Q C)) (q : Q) {rs : List (Except String (List C))}
    (h : (hs.filter (SourceComp.enable · q)).mapM (SourceComp.source · q) = some rs) :
    Delivery.fetchAll (hs.map SourceComp.toDelivery) q = (oks rs).flatten := by
  unfold Delivery.fetchAll
  rw [List.filter_map, List.flatMap_map]
  change (hs.filter (SourceComp.enable · q)).flatMap _ = _
  generalize hs.filter (SourceComp.enable · q) = es at h
  induction es generalizing rs with
  | nil => simp at h; subst h; rfl
  | cons e es ih =>
    cases a : e.source q <;> cases b : es.mapM (SourceComp.source · q) <;> simp [a, b] at h
    subst h
    rename_i r rs
    rw [List.flatMap_cons, ih b]
    cases r <;> simp only [SourceComp.toDelivery, a] <;> rfl

def sourceIds (hs : List (SourceComp Q C)) (q : Q) : List Nat :=
  (List.range hs.length).filter fun i => (hs[i]?).any (·.enable q)

theorem source_ids_lt {hs : List (SourceComp Q C)} {q : Q} : ∀ i ∈ sourceIds hs q, i < hs.length := fun i h => by
  simpa using (List.mem_filter.mp h).1

/-- What `fetch_candidates` returns. -/
def fetchResult (hs : List (SourceComp Q C)) (q : Q) : Val Q C :=
  futOf (((hs.filter (SourceComp.enable · q)).mapM (SourceComp.source · q)).map fun _ =>
    cands (Delivery.fetchAll (hs.map SourceComp.toDelivery) q))

theorem mapM_map {α β γ} (xs : List α) (f : α → Option β) (g : β → γ) :
    (xs.mapM fun x => (f x).map g) = (xs.mapM f).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases a : f x <;> cases b : xs.mapM f <;> simp [a, b, ih]

/-- **The parsed `fetch_candidates`.** The lists of the enabled sources that succeed are joined in declaration
order. A failed source adds nothing. The total must fit in a `usize`. -/
theorem fetch_candidates_run (hs : List (SourceComp Q C)) (q : Q) (s : St Q C)
    (hT : (Delivery.fetchAll (hs.map SourceComp.toDelivery) q).length < 2 ^ 64) :
    callFn (sourceCtx hs) Src.fetchCandidates [.obj "pipeline" 0, .qry q] s = .ok (fetchResult hs q) s := by
  simp [hyd, Src.fetchCandidates]
  rw [filterF_map sourceHandle (fun i => ((hs)[i]?).any (·.enable q)),
    show (List.range (hs).length).filter _ = sourceIds hs q from rfl]
  · simp [hyd]
    rw [mapF_map sourceHandle (fun i => futOf ((hs)[i]?.bind fun h => (SourceComp.source h q).map encS))]
    · simp only [hyd, outcomes_map]
      have M := mapM_ids hs (fun h => (SourceComp.source h q).map (encS (Q := Q))) (sourceIds hs q) source_ids_lt
      rw [show (sourceIds hs q).filterMap ((hs)[·]?) = _ from ids_filterMap (SourceComp.enable · q) hs, mapM_map] at M
      rw [M]
      unfold fetchResult
      cases m : (hs.filter (SourceComp.enable · q)).mapM (SourceComp.source · q) with
      | none => simp [hyd]
      | some rs =>
        rw [fetchAll_eq hs q m] at hT ⊢
        obtain ⟨ls, hls⟩ : ∃ ls, (oks rs).filter (fun l => !l.isEmpty) = ls := ⟨_, rfl⟩
        have F := flatten_nonempty (oks rs)
        rw [hls] at F
        have T := congrArg List.length F
        simp only [List.length_flatten] at T
        have hS := sumF_lengths (Q := Q) _ { cells := [], log := s.log } hT
        rw [List.length_flatten, ← T] at hS
        rw [← F]
        simp [hyd, flat_encS]
        rw [mapF_map cands (fun l => .nat l.length) (oks rs) _ (by simp [cands])]
        simp [hyd, hS]
        rw [filterF_map cands (fun l => !l.isEmpty)]
        · rw [hls]
          clear hls F T hS
          cases ls with
          | nil => simp [hyd]
          | cons l ls =>
            simp [hyd]
            rw [forLoop_steps (fun k => { cells := [.list (ls.map cands), cands (l ++ (ls.take k).flatten)], log := s.log })
              ls.length (by simp) (by simp [cands])]
            · simp [hyd]
            · intro k hk
              have hk : k < ls.length := by simpa using hk
              left
              simp [hyd]
              rw [List.take_succ_eq_append_getElem (i := k) (by simpa using hk)]
              simp
        · intro l hl; simp [hyd]
    · intro i hi
      have hl := source_ids_lt i hi
      have R := fun t (s : St Q C) => source_run_run hs i _ (List.getElem?_eq_getElem hl) q t s
      simp only [stage] at R
      simp [hyd, sourceHandle, R, hl]
  · intro i hi
    simp at hi
    simp [hyd, sourceHandle, hi]

end HydrationProof
