import HydrationProof.Cached

/-! Which slot of the result of `fetch_cached` holds what, and the outer calls of a `CachedHydrator`. -/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

namespace Cached
variable (h : Cached Q C)

theorem fill_other (vals : List (Option (Val Q C))) (ps : List (Nat × Option (Val Q C))) (j : Nat)
    (hj : ∀ p ∈ ps, p.1 ≠ j) : (fill vals ps)[j]? = vals[j]? := by
  induction ps generalizing vals with
  | nil => rfl
  | cons p ps ih =>
    rw [fill, List.foldl_cons]
    refine (ih _ fun q hq => hj q (List.mem_cons_of_mem _ hq)).trans ?_
    rw [List.getElem?_set_ne (hj p List.mem_cons_self)]

theorem fill_at (vals : List (Option (Val Q C))) (idx : List Nat) (fs : List (Option (Val Q C)))
    (hi : idx.Pairwise (· < ·)) (hv : ∀ i ∈ idx, i < vals.length) (hl : fs.length = idx.length)
    (r j : Nat) (hr : idx[r]? = some j) : (fill vals (idx.zip fs))[j]? = fs[r]? := by
  induction idx generalizing vals fs r with
  | nil => simp at hr
  | cons i idx ih =>
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      rw [List.zip_cons_cons, fill, List.foldl_cons]
      obtain ⟨hi1, hi2⟩ := List.pairwise_cons.mp hi
      cases r with
      | zero =>
        simp at hr; subst hr
        refine (fill_other _ _ i fun p hp => ?_).trans ?_
        · have := hi1 _ (List.of_mem_zip hp).1; omega
        · simp [hv i List.mem_cons_self]
      | succ r =>
        exact ih (vals.set i f) fs hi2 (fun k hk => by simpa using hv k (List.mem_cons_of_mem _ hk))
          (by simpa using hl) r (by simpa using hr)

/-- **When `fetch_cached` returns `Ok`.** The list has one entry for each candidate. The entry of a candidate
that has a value of its own is that value. The other candidates were looked up, and `a.idx` numbers the ones
the cache did not answer. The entry of the `r`-th of these is the client's `r`-th answer. -/
theorem result_ok (q : Q) (cs : List C) (log : Log Q C) (vs : List (Option (Val Q C)))
    (hr : h.result q cs log = some (.ok vs)) :
    let a := h.scan q cs log
    vs.length = cs.length ∧
      (∀ (i : Nat) v, a.vals[i]? = some (some v) → vs[i]? = some (some v)) ∧
      (∀ (r i : Nat), a.idx[r]? = some i → ∃ fetched, h.values q (a.idx.filterMap (cs[·]?)) = some fetched ∧
        fetched.length = a.idx.length ∧ vs[i]? = fetched[r]?) := by
  have g := h.scan_good q cs log
  unfold result at hr
  dsimp only at hr ⊢
  generalize h.scan q cs log = a at g hr ⊢
  split at hr
  · rename_i e
    cases hr
    exact ⟨g.len, fun _ _ h => h, by simp [e]⟩
  · rw [Option.map_eq_some_iff] at hr
    obtain ⟨f, hf, e⟩ := hr
    split at e
    · rename_i l
      cases e
      have p : a.idx.Pairwise (· < ·) := by rw [g.idx]; exact List.pairwise_lt_range.sublist List.filter_sublist
      refine ⟨by rw [fill_length, g.len], fun i v hv => ?_, fun r i hi => ⟨f, hf, l, ?_⟩⟩
      · rw [fill_other _ _ i, hv]
        intro x hx e
        have := (List.of_mem_zip hx).1
        rw [g.idx, List.mem_filter, e, hv] at this
        simp at this
      · refine fill_at _ _ _ p (fun j hj => ?_) l r i hi
        rw [g.idx] at hj; rw [g.len]; simpa using (List.mem_filter.mp hj).1
    · cases e

/-- **A client answer of the wrong length** is an error for the whole hydrator. No candidate gets a value,
not even one that the cache had answered. -/
theorem result_wrong_length (q : Q) (cs : List C) (log : Log Q C) (fetched : List (Option (Val Q C)))
    (hm : (h.scan q cs log).idx ≠ []) (hf : h.values q ((h.scan q cs log).idx.filterMap (cs[·]?)) = some fetched)
    (hl : fetched.length ≠ (h.scan q cs log).idx.length) : h.result q cs log = some (.error "message") := by
  simp [result, hm, hf, hl]

theorem scan_append (q : Q) (cs ds : List C) (log : Log Q C) :
    ∃ l, (h.scan q (cs ++ ds) log).vals = (h.scan q cs log).vals ++ l := by
  unfold scan
  rw [List.foldl_append]
  generalize cs.foldl (h.scanStep q) { log := log } = a
  induction ds generalizing a with
  | nil => exact ⟨[], by simp⟩
  | cons d ds ih =>
    obtain ⟨l, hl⟩ := ih (h.scanStep q a d)
    rw [List.foldl_cons, hl]
    unfold scanStep
    split
    · exact ⟨_, List.append_assoc ..⟩
    · dsimp only; split <;> exact ⟨_, List.append_assoc ..⟩

/-- A candidate that has a value of its own keeps it. -/
theorem scan_existing (q : Q) (cs : List C) (log : Log Q C) (i : Nat) (hi : i < cs.length) (v : Val Q C)
    (hv : h.existing cs[i] = some v) : (h.scan q cs log).vals[i]? = some (some v) := by
  have e : cs = cs.take (i+1) ++ cs.drop (i+1) := (List.take_append_drop ..).symm
  obtain ⟨l, hl⟩ := h.scan_append q (cs.take (i+1)) (cs.drop (i+1)) log
  rw [← e, h.scan_succ q cs log i hi] at hl
  have g := (h.scan_good q (cs.take i) log).len
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at g
  rw [hl, scanStep, hv]
  simp [g]

end Cached

/-! ## `CachedHydrator` -/

section
variable (upd : C → C → C) (run : Q → List C → Option (List (Answer C)))
@[hyd] theorem cachedCtx_name : (cachedCtx upd run).meth "self" "name" = some fun _ => nameM := rfl
@[hyd] theorem cachedCtx_hydrate : (cachedCtx upd run).meth "self" "hydrate_cached" =
    some fun _ => readM fun q cs => (run q cs).map answers := rfl
@[hyd] theorem cachedCtx_checked : (cachedCtx upd run).checkedLen = some (callFn {} Src.checkedLen) := rfl

/-- **The parsed `run_cached`** gives one answer for each candidate, whatever `hydrate_cached` returned. -/
theorem run_cached_run (i : Nat) (q : Q) (cs : List C) (t : String) (s : St Q C) :
    callFn (cachedCtx upd run) Src.runCached [.obj "self" i, .qry q, cands cs, stage t] s =
      .ok (futOf ((run q cs).map fun rs => answers (checked rs cs.length))) s := by
  cases e : run q cs <;>
    simp [hyd, Src.runCached, e, readM, uncands_map, checked_len_run]

/-- **The parsed `run_fetch`** of a `CachedHydrator` never fails. -/
theorem cached_run_fetch_run (i : Nat) (q : Q) (cs : List C) (t : String) (s : St Q C) :
    callFn ((cachedCtx upd run).add "run_cached" (cachedCtx upd run) Src.runCached) Src.cachedRunFetch
        [.obj "self" i, .qry q, cands cs, stage t] s =
      .ok (futOf ((run q cs).map fun rs => .good (answers (checked rs cs.length)))) s := by
  have H := run_cached_run upd run i q cs
  simp only [cands] at H
  cases e : run q cs <;> rw [e] at H <;>
    simp [hyd, Src.cachedRunFetch, Ctx.add, H]
end

/-- **The parsed `apply`** of a `CachedHydrator` is `update_all`. -/
theorem cached_apply_run (upd : C → C → C) (run : Q → List C → Option (List (Answer C))) (i a : Nat) (q : Q)
    (cs : List C) (rs : List (Answer C)) (s : St Q C) (h : s.cells[a]? = some (cands cs)) :
    callFn (cachedCtx upd run) Src.cachedApply [.obj "self" i, .qry q, .ref a none, answers rs] s =
      .ok .unit (s.put a (settle upd cs rs)) := by
  have hG : (cachedCtx upd run).meth "self" "update" = some fun _ => updateM upd := rfl
  have ha := lt_of_get h
  simp only [cands] at h
  simp [hyd, Src.cachedApply, h, answers]
  rw [forLoop_steps (fun k => { cells := [cands (settle upd cs (rs.take k))], log := s.log })
    (min cs.length rs.length) (by simp) (by simp [cands, settle, Delivery.updateAll])]
  · simp [hyd, ha, settle_all, St.put]
  · intro k hk
    left
    obtain ⟨h1, h2⟩ : k < cs.length ∧ k < rs.length := by simpa [Nat.lt_min] using hk
    have e : (settle upd cs (rs.take k))[k]? = some cs[k] := by
      rw [settle_get]; simp [h1, apply1, List.getElem?_take]
    obtain ⟨h', e'⟩ := List.getElem?_eq_some_iff.mp e
    rw [settle_take upd cs rs k h1 h2]
    cases hr : rs[k] with
    | ok x => simp [hyd, hr, encA, hG, updateM, e', h1, settle_length, apply1]
    | error x =>
      have : (settle upd cs (rs.take k)).set k cs[k] = settle upd cs (rs.take k) := by
        rw [← e', List.set_getElem_self]
      simp [hyd, hr, encA, apply1, this]

end HydrationProof
