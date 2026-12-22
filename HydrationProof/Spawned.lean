import HydrationProof.Stage

/-! `run_spawned_hydrators`, run from source for any completion order and any cancelled tasks. -/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

/-! ## Tasks -/

theorem tasksOf_ofTasks (ts : List (Nat × Val Q C)) : tasksOf (ofTasks ts) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [ofTasks, List.map_cons, tasksOf] at ih ⊢; rw [ih]; rfl

/-- What the task of hydrator `i` returns: its number, its output and a trace. -/
def report (o : Nat → Option (Val Q C)) (i : Nat) : Val Q C := .tup [.nat i, (o i).getD .unit, inert]

/-- The task spawned as number `p.2`, for hydrator `p.1`. -/
def task (o : Nat → Option (Val Q C)) (p : Nat × Nat) : Nat × Val Q C :=
  (p.2, futOf ((o p.1).map fun v => .tup [.nat p.1, v, inert]))

/-- The hydrators whose tasks the runtime does not cancel, in declaration order. -/
def survivors (S : Sched Q C) (ids : List Nat) : List Nat :=
  (ids.zipIdx.filter fun p => !S.cancelled p.2).map (·.1)

theorem survivors_sublist (S : Sched Q C) (ids : List Nat) : (survivors S ids).Sublist ids := by
  have := (List.filter_sublist (p := fun p : Nat × Nat => !S.cancelled p.2) (l := ids.zipIdx)).map Prod.fst
  simpa [survivors] using this

theorem survivors_all (S : Sched Q C) (h : ∀ k, S.cancelled k = false) (ids : List Nat) : survivors S ids = ids := by
  simp [survivors, h, List.filter_eq_self.mpr]

theorem eraseIdx_perm {α} {l : List α} {i : Nat} (h : i < l.length) : (l[i] :: l.eraseIdx i).Perm l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      exact (List.Perm.swap ..).trans ((ih (by simpa using h)).cons a)

/-- The order in which the tasks `ps` report: `pick` chooses the next one, cancelled ones report nothing. -/
def finish (S : Sched Q C) (o : Nat → Option (Val Q C)) : Nat → List (Nat × Nat) → List Nat
  | 0, _ => []
  | n+1, ps =>
    let i := S.pick (ps.map (task o)) % ps.length
    match ps[i]? with
    | none => []
    | some t => (if S.cancelled t.2 then [] else [t.1]) ++ finish S o n (ps.eraseIdx i)

/-- The hydrators whose tasks are not cancelled, from tasks in any order. -/
def alive (S : Sched Q C) (ps : List (Nat × Nat)) : List Nat := (ps.filter fun p => !S.cancelled p.2).map (·.1)

theorem eraseIdx_map {α β} (g : α → β) (l : List α) (i : Nat) : (l.map g).eraseIdx i = (l.eraseIdx i).map g := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i <;> simp [ih]

@[simp] theorem task_fst (o : Nat → Option (Val Q C)) (t : Nat × Nat) : (task o t).1 = t.2 := rfl

theorem alive_cons (S : Sched Q C) (t : Nat × Nat) (ps : List (Nat × Nat)) :
    alive S (t :: ps) = (if S.cancelled t.2 then [] else [t.1]) ++ alive S ps := by
  cases h : S.cancelled t.2 <;> simp [alive, h]

theorem finish_perm (S : Sched Q C) (o : Nat → Option (Val Q C)) (n : Nat) (ps : List (Nat × Nat)) (h : ps.length ≤ n) :
    (finish S o n ps).Perm (alive S ps) := by
  induction n generalizing ps with
  | zero => cases ps with | nil => exact .nil | cons _ _ => simp at h
  | succ n ih =>
    cases ps with
    | nil => simp [finish, alive]
    | cons p ps =>
      have hi : S.pick ((p :: ps).map (task o)) % (p :: ps).length < (p :: ps).length := Nat.mod_lt _ (by simp)
      simp only [finish, List.getElem?_eq_getElem hi]
      have F := ((eraseIdx_perm hi).filter fun p => !S.cancelled p.2).map (·.1)
      have := ih ((p :: ps).eraseIdx (S.pick ((p :: ps).map (task o)) % (p :: ps).length))
        (by rw [List.length_eraseIdx_of_lt hi]; simp at h ⊢; omega)
      refine List.Perm.trans ?_ F
      generalize S.pick ((p :: ps).map (task o)) % (p :: ps).length = i at *
      generalize (p :: ps)[i] = t at *
      rw [List.filter_cons]
      cases hc : S.cancelled t.2 with
      | true => simpa [alive] using this
      | false => simpa [alive] using this.cons t.1

/-- Draining a `JoinSet`. `f` is one round of the loop, `st ps js` the state in which the tasks `ps` are
left and the hydrators `js` have reported. A panic in a task that was not cancelled comes back. -/
theorem drain {S : Sched Q C} {o : Nat → Option (Val Q C)} {f : St Q C → Res Q C Bool}
    (st : List (Nat × Nat) → List Nat → St Q C) (n : Nat) (ps : List (Nat × Nat)) (js : List Nat) (hn : ps.length < n)
    (stop : ∀ js, f (st [] js) = .ok false (st [] js))
    (round : ∀ p ps js i, i = S.pick ((p :: ps).map (task o)) % (p :: ps).length → ∀ t, (p :: ps)[i]? = some t →
      f (st (p :: ps) js) = if S.cancelled t.2 then .ok true (st ((p :: ps).eraseIdx i) js)
        else if (o t.1).isSome then .ok true (st ((p :: ps).eraseIdx i) (js ++ [t.1])) else .panic) :
    whileLoop f n (st ps js) =
      if (alive S ps).all (fun i => (o i).isSome) then .ok .unit (st [] (js ++ finish S o n ps)) else .panic := by
  induction n generalizing ps js with
  | zero => omega
  | succ n ih =>
    cases ps with
    | nil => simp [whileLoop, stop, finish, alive]
    | cons p ps =>
      have hi : S.pick ((p :: ps).map (task o)) % (p :: ps).length < (p :: ps).length := Nat.mod_lt _ (by simp)
      have R := round p ps js _ rfl _ (List.getElem?_eq_getElem hi)
      have hl := List.length_eraseIdx_of_lt hi
      have F := ((eraseIdx_perm hi).filter fun p => !S.cancelled p.2).map (·.1)
      have A : (alive S (p :: ps)).all (fun i => (o i).isSome) =
        (alive S ((p :: ps)[S.pick ((p :: ps).map (task o)) % (p :: ps).length] :: _)).all _ := F.all_eq.symm
      rw [whileLoop, R, A]
      simp only [finish, List.getElem?_eq_getElem hi]
      have hr : ((p :: ps).eraseIdx (S.pick ((p :: ps).map (task o)) % (p :: ps).length)).length < n := by
        rw [hl]; simp at hn ⊢; omega
      clear R hl F A
      generalize S.pick ((p :: ps).map (task o)) % (p :: ps).length = i at *
      generalize (p :: ps)[i] = t at *
      have := fun js => ih _ js hr
      generalize (p :: ps).eraseIdx i = rest at *
      cases hc : S.cancelled t.2 with
      | true => rw [alive_cons]; simp [this, hc]
      | false =>
        cases ho : (o t.1).isSome with
        | false => rw [alive_cons]; simp [hc, ho]
        | true => rw [alive_cons]; simp [this, hc, ho]

/-- `drain` from a state that is only equal to `st ps []`. -/
theorem drain_from {S : Sched Q C} {o : Nat → Option (Val Q C)} {f : St Q C → Res Q C Bool} {s : St Q C} {n : Nat}
    (st : List (Nat × Nat) → List Nat → St Q C) (ps : List (Nat × Nat)) (h0 : s = st ps []) (hn : ps.length < n)
    (stop : ∀ js, f (st [] js) = .ok false (st [] js))
    (round : ∀ p ps js i, i = S.pick ((p :: ps).map (task o)) % (p :: ps).length → ∀ t, (p :: ps)[i]? = some t →
      f (st (p :: ps) js) = if S.cancelled t.2 then .ok true (st ((p :: ps).eraseIdx i) js)
        else if (o t.1).isSome then .ok true (st ((p :: ps).eraseIdx i) (js ++ [t.1])) else .panic) :
    whileLoop f n s = if (alive S ps).all (fun i => (o i).isSome) then .ok .unit (st [] (finish S o n ps)) else .panic := by
  rw [h0, drain st n ps [] hn stop round, List.nil_append]

/-! ## Sorting the results -/

theorem sorted_back {f : List (Nat × Val Q C) → List (Nat × Val Q C)} (S : SortsByKey f) (g : Nat → Val Q C)
    {js ks : List Nat} (p : js.Perm ks) (hk : ks.Pairwise (· < ·)) :
    f (js.map fun i => (i, g i)) = ks.map fun i => (i, g i) := by
  have P := (S.perm (js.map fun i => (i, g i))).trans (p.map _)
  refine P.eq_of_pairwise (le := fun a b => a.1 ≤ b.1) ?_ (S.sorted _) ?_
  · intro a b ha hb h1 h2
    have ha := P.mem_iff.mp ha
    simp only [List.mem_map] at ha hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨j, -, rfl⟩ := hb
    have : i = j := Nat.le_antisymm h1 h2
    rw [this]
  · rw [List.pairwise_map]
    exact hk.imp Nat.le_of_lt

theorem keys_map {α} (k : α → Nat) (xs : List α) : mutMeth.keys (xs.map fun x => (Val.nat (k x) : Val Q C)) = some (xs.map k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mutMeth.keys, ih]

/-! ## The function -/

variable {G : Ctx Q C} {hs : List (Comp Q C)}

theorem survivors_eq (S : Sched Q C) (ids : List Nat) : survivors S ids = alive S ids.zipIdx := rfl

theorem enabledIds_lt (hs : List (Comp Q C)) (q : Q) : (enabledIds hs q).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist List.filter_sublist

theorem mapM_all {α β} (o : α → Option β) (xs : List α) :
    (xs.mapM o).isSome = xs.all fun x => (o x).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : o x <;> cases m : xs.mapM o <;> simp [e, m] at ih ⊢ <;> simpa using ih

set_option maxHeartbeats 2000000 in
/-- **The parsed `run_spawned_hydrators`**, for any hydrators, any candidates, any order in which the tasks
finish and any cancelled tasks. A panic in a task that was not cancelled is raised again. Otherwise the
outputs of the tasks that were not cancelled are applied in declaration order. -/
theorem run_spawned_run (L : Linked G "hydrator" hs) (hS : SortsByKey G.sched.unstable)
    (hN : ∃ f, G.meth "pipeline" "name" = some f ∧ ∀ s, f 0 [] s = .ok (.str "name") s)
    (q : Q) (cs : List C) (t : String) (s : St Q C) (hF : (enabledIds hs q).length < G.fuel) :
    callFn G Src.runSpawnedHydrators [.obj "pipeline" 0, .qry q, cands cs,
      .list ((List.range hs.length).map handle), stage t] s =
    .ok (futOf (((survivors G.sched (enabledIds hs q)).mapM (fetched hs q cs)).map fun _ =>
      cands (merge hs q cs (survivors G.sched (enabledIds hs q))))) s := by
  obtain ⟨en, hen, en_run⟩ := L.enable
  obtain ⟨fe, hfe, fe_run⟩ := L.fetch
  obtain ⟨ap, hap, ap_run⟩ := L.apply
  obtain ⟨nm, hnm, nm_run⟩ := hN
  simp only [cands] at fe_run
  have z : (List.map handle (List.range hs.length)).zipIdx =
      (List.range hs.length).map fun i => ((handle i : Val Q C), i) := by
    apply List.ext_getElem <;> simp
  simp [hyd, Src.runSpawnedHydrators, z, Function.comp_def]
  rw [filterF_map (fun i => .tup [.nat i, handle i]) (fun i => (hs[i]?).any (·.enable q)),
    show (List.range hs.length).filter _ = enabledIds hs q from rfl]
  · simp [hyd]
    rw [mapF_map (fun i => .tup [.nat i, handle i]) (fun i => .nat i)]
    · simp [hyd, hnm, nm_run]
      rw [forLoop_steps (fun k => { cells := [.ctor "JoinSet" (ofTasks
        (((enabledIds hs q).take k).zipIdx.map (task (fetched hs q cs))))], log := s.log })
          (enabledIds hs q).length (by simp) (by simp [ofTasks])]
      · simp [hyd]
        rw [drain_from (S := G.sched) (o := fetched hs q cs)
          (fun ps js => { cells := [.ctor "JoinSet" (ofTasks (ps.map (task (fetched hs q cs)))),
            .list (js.map (report (fetched hs q cs)))], log := s.log }) (enabledIds hs q).zipIdx
          (by simp) (by simpa using hF)]
        · have P := finish_perm G.sched (fetched hs q cs) G.fuel (enabledIds hs q).zipIdx (by simp; omega)
          have lt := (enabledIds_lt hs q).sublist (survivors_sublist G.sched (enabledIds hs q))
          have sub := (survivors_sublist G.sched (enabledIds hs q)).subset
          rw [← survivors_eq] at P ⊢
          generalize survivors G.sched (enabledIds hs q) = ids at *
          generalize finish G.sched (fetched hs q cs) G.fuel (enabledIds hs q).zipIdx = js at *
          rw [← mapM_all]
          cases m : ids.mapM (fetched hs q cs) with
          | none => simp [hyd]
          | some outs =>
            obtain ⟨len, get⟩ := mapM_get _ m
            simp [hyd]
            rw [mapF_map (report (fetched hs q cs)) (fun i => .nat i)]
            · have K : mutMeth.keys (js.map fun i => (.nat i : Val Q C)) = some js := by
                simpa using keys_map (fun i : Nat => i) js
              have Z : js.zip (js.map (report (fetched hs q cs))) = js.map fun i => (i, report (fetched hs q cs) i) := by
                apply List.ext_getElem <;> simp
              simp [hyd, K, Z, sorted_back hS (report (fetched hs q cs)) P lt, Function.comp_def, ofTasks]
              rw [forLoop_steps (fun k => { cells := [.ctor "JoinSet" [], .list (ids.map (report (fetched hs q cs))),
                cands (merge hs q cs (ids.take k))], log := s.log }) ids.length (by simp) (by simp [merge, cands])]
              · simp [hyd]
              · intro k hk
                have hk : k < ids.length := by simpa using hk
                have ho : k < outs.length := by omega
                left
                obtain ⟨x, hx, -⟩ := enabled_get (sub (List.getElem_mem hk))
                have hl : ids[k] < hs.length := (List.getElem?_eq_some_iff.mp hx).1
                have go := get k _ (List.getElem?_eq_getElem hk)
                rw [List.getElem?_eq_getElem ho] at go
                have go' : x.fetch q cs = some outs[k] := by rw [go]; simp [fetched, hx]
                have R := fun l => ap_run _ x q cs (merge hs q cs (ids.take k)) _ 2
                  { cells := [.ctor "JoinSet" [], .list (ids.map (report (fetched hs q cs))),
                    cands (merge hs q cs (ids.take k))], log := l } hx go' rfl
                simp only [cands] at R
                have e : merge hs q cs (ids.take (k+1)) = x.apply q (merge hs q cs (ids.take k)) outs[k] := by
                  rw [List.take_succ_eq_append_getElem hk, merge, List.foldl_append]
                  simp only [List.foldl_cons, List.foldl_nil]
                  rw [applyAt, hx, ← go]; rfl
                simp [hyd, report, handle, hap, ← go, hl, R, e, St.put]
            · intro i hi; simp [hyd, report]
        · intro js
          simp [hyd, ofTasks, tasksOf]
        · intro p ps js i hi t ht
          have ht' : ((p :: ps).map (task (fetched hs q cs)))[i]? = some (task (fetched hs q cs) t) := by
            rw [List.getElem?_map, ht]; rfl
          have he : ((p :: ps).map (task (fetched hs q cs))).eraseIdx i = ((p :: ps).eraseIdx i).map (task (fetched hs q cs)) :=
            eraseIdx_map ..
          simp only [List.map_cons, List.length_cons] at hi ht' he
          cases hc : G.sched.cancelled t.2 with
          | true =>
            have J : joined G.sched (task (fetched hs q cs) t) = some (.bad (.ctor "JoinError" [.bool false])) := by
              simp [joined, hc]
            simp [hyd, tasksOf_ofTasks, ← hi, ht', he, J]
          | false =>
            cases hf : fetched hs q cs t.1 with
            | none =>
              have J : joined G.sched (task (fetched hs q cs) t) = some (.bad (.ctor "JoinError" [.bool true])) := by
                simp [joined, hc, task, hf, hyd]
              simp [hyd, tasksOf_ofTasks, ← hi, ht', J]
            | some v =>
              have J : joined G.sched (task (fetched hs q cs) t) = some (.good (.tup [.nat t.1, v, inert])) := by
                simp [joined, hc, task, hf, hyd]
              simp [hyd, tasksOf_ofTasks, ← hi, ht', he, J, hf, report]
      · intro k hk
        left
        have hk : k < (enabledIds hs q).length := by simpa using hk
        obtain ⟨x, hx, -⟩ := enabled_get (List.getElem_mem hk)
        have hl : (enabledIds hs q)[k] < hs.length := (List.getElem?_eq_some_iff.mp hx).1
        rw [List.take_succ_eq_append_getElem hk, List.zipIdx_append]
        have go : fetched hs q cs (enabledIds hs q)[k] = x.fetch q cs := by simp [fetched, hx]
        cases hf : x.fetch q cs <;>
          simp [hyd, handle, hfe, fe_run _ x _ _ _ _ hx, hl, hf, go, task, ofTasks] <;>
          exact (Nat.min_eq_left (Nat.le_of_lt hk)).symm
    · intro i hi; simp [hyd]
  · intro i hi
    simp at hi
    simp [hyd, handle, hen, en_run i hs[i] _ _ (List.getElem?_eq_getElem hi), hi]

end HydrationProof
