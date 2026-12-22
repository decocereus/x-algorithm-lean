import HydrationProof.Methods
import HydrationProof.Link

/-! `run_hydrators`, run from source for any list of hydrators. -/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

/-! ## Closures and futures -/

theorem filterF_map {α} {f : Fun Q C} (H : α → Val Q C) (p : α → Bool) (xs : List α) (s : St Q C)
    (h : ∀ x ∈ xs, f [H x] s = .ok (.bool (p x)) s) : filterF f (xs.map H) s = .ok ((xs.filter p).map H) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, filterF, h x List.mem_cons_self, this, Res.bind, asBool, List.filter_cons]
    cases p x <;> simp

theorem mapF_map {α} {f : Fun Q C} (H g : α → Val Q C) (xs : List α) (s : St Q C)
    (h : ∀ x ∈ xs, f [H x] s = .ok (g x) s) : mapF f (xs.map H) s = .ok (xs.map g) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, mapF, h x List.mem_cons_self, this, Res.bind]

theorem outcomes_map {α} (o : α → Option (Val Q C)) (xs : List α) :
    outcomes (xs.map fun x => futOf (o x)) = some (xs.mapM o) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons]
    cases e : o x <;> cases m : xs.mapM o <;> rw [m] at ih <;>
      (first | rw [show futOf none = Val.futPanic (Q := Q) (C := C) from rfl] | rw [show ∀ v : Val Q C, futOf (some v) = .fut v from fun _ => rfl]) <;>
      rw [outcomes, ih] <;> simp [e, m]

theorem mapM_get {α β} (o : α → Option β) {xs : List α} {ys : List β} (h : xs.mapM o = some ys) :
    ys.length = xs.length ∧ ∀ (k : Nat) (x : α), xs[k]? = some x → ys[k]? = o x := by
  induction xs generalizing ys with
  | nil => simp at h; subst h; simp
  | cons x xs ih =>
    cases e : o x <;> cases m : xs.mapM o <;> simp [e, m] at h
    subst h
    obtain ⟨l, g⟩ := ih m
    refine ⟨by simp [l], fun k y hk => ?_⟩
    cases k with
    | zero => simp at hk; subst hk; simp [e]
    | succ k => simpa using g k y (by simpa using hk)

/-! ## What the stage computes -/

/-- The positions of the enabled hydrators, in declaration order. -/
def enabledIds (hs : List (Comp Q C)) (q : Q) : List Nat :=
  (List.range hs.length).filter fun i => (hs[i]?).any (·.enable q)

/-- What hydrator `i` hands over. All of them read the same `snapshot`. -/
def fetched (hs : List (Comp Q C)) (q : Q) (snapshot : List C) (i : Nat) : Option (Val Q C) :=
  hs[i]?.bind (·.fetch q snapshot)

/-- Apply the output of hydrator `i`. -/
def applyAt (hs : List (Comp Q C)) (q : Q) (snapshot acc : List C) (i : Nat) : List C :=
  match hs[i]?, fetched hs q snapshot i with
  | some h, some o => h.apply q acc o
  | _, _ => acc

/-- Apply the outputs of the hydrators `ids`, in that order. -/
def merge (hs : List (Comp Q C)) (q : Q) (snapshot : List C) (ids : List Nat) : List C :=
  ids.foldl (applyAt hs q snapshot) snapshot

theorem applyAt_length (hs : List (Comp Q C)) (q : Q) (snapshot acc : List C) (i : Nat) :
    (applyAt hs q snapshot acc i).length = acc.length := by
  unfold applyAt; split <;> simp [Comp.len]

theorem merge_length (hs : List (Comp Q C)) (q : Q) (cs : List C) (ids : List Nat) :
    (merge hs q cs ids).length = cs.length := by
  suffices ∀ acc : List C, (ids.foldl (applyAt hs q cs) acc).length = acc.length from this cs
  induction ids with
  | nil => intro acc; rfl
  | cons i ids ih => intro acc; simp [ih, applyAt_length]

variable {G : Ctx Q C} {hs : List (Comp Q C)}

theorem enabled_get {q : Q} {i : Nat} (h : i ∈ enabledIds hs q) : ∃ x, hs[i]? = some x ∧ x.enable q = true := by
  simp only [enabledIds, List.mem_filter, Option.any_eq_true] at h
  exact h.2

/-- **The parsed `run_hydrators`**, for any hydrators and any candidates. -/
theorem run_hydrators_run (L : Linked G "hydrator" hs) (q : Q) (cs : List C) (t : String) (s : St Q C) :
    callFn G Src.runHydrators [.obj "pipeline" 0, .qry q, cands cs,
      .list ((List.range hs.length).map handle), stage t] s =
    .ok (futOf (((enabledIds hs q).mapM (fetched hs q cs)).map fun _ => cands (merge hs q cs (enabledIds hs q)))) s := by
  obtain ⟨en, hen, en_run⟩ := L.enable
  obtain ⟨fe, hfe, fe_run⟩ := L.fetch
  obtain ⟨ap, hap, ap_run⟩ := L.apply
  simp only [cands] at fe_run
  simp [hyd, Src.runHydrators]
  rw [filterF_map handle (fun i => (hs[i]?).any (·.enable q)), show (List.range hs.length).filter _ = enabledIds hs q from rfl]
  · simp [hyd]
    rw [mapF_map handle (fun i => futOf (fetched hs q cs i))]
    · simp only [hyd, outcomes_map]
      cases m : (enabledIds hs q).mapM (fetched hs q cs) with
      | none => simp [hyd]
      | some outs =>
        obtain ⟨len, get⟩ := mapM_get _ m
        simp [hyd]
        rw [forLoop_steps (fun k => { cells := [cands (merge hs q cs ((enabledIds hs q).take k))], log := s.log })
          (enabledIds hs q).length (by simp [len]) (by simp [merge, cands])]
        · simp [hyd]
        · intro k hk
          have hk : k < (enabledIds hs q).length := by simpa [len] using hk
          have ho : k < outs.length := by omega
          left
          obtain ⟨x, hx, -⟩ := enabled_get (List.getElem_mem hk)
          have go := get k _ (List.getElem?_eq_getElem hk)
          rw [List.getElem?_eq_getElem ho] at go
          have go' : x.fetch q cs = some outs[k] := by rw [go]; simp [fetched, hx]
          have R := fun l => ap_run _ x q cs (merge hs q cs ((enabledIds hs q).take k)) _ 0
            { cells := [cands (merge hs q cs ((enabledIds hs q).take k))], log := l } hx go' rfl
          simp only [cands] at R
          have e : merge hs q cs ((enabledIds hs q).take (k+1)) =
              x.apply q (merge hs q cs ((enabledIds hs q).take k)) outs[k] := by
            rw [List.take_succ_eq_append_getElem hk, merge, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [applyAt, hx, ← go]; rfl
          simp [hyd, handle, hap, R, e, St.put]
    · intro i hi
      obtain ⟨x, hx, -⟩ := enabled_get hi
      simp [hyd, handle, hfe, fe_run i x _ _ _ _ hx, fetched, hx]
  · intro i hi
    simp at hi
    simp [hyd, handle, hen, en_run i hs[i] _ _ (List.getElem?_eq_getElem hi), hi]
end HydrationProof
