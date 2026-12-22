import SelectorProof.Run
import SelectorProof.Eval

/-! The branch of the parsed `sort` that calls `sort_by`. -/
namespace SelectorProof
open Bridge
variable {F C : Type} {L : Link F} {enc : C → Val F} {score : C → F}

-- Runs the comparator of `sort_by` on two candidates.
set_option hygiene false in
local macro "by_score" : tactic => `(tactic|
  (cases h : Bridge.partialCmp L.fm (score b) (score a) with
    | none => simp [cmpOf, rust, scoreOrd, hs, h]
    | some o => cases o <;> simp [cmpOf, rust, scoreOrd, hs, h]))

/-- Every other case is one call of `sort_by` on the whole list. -/
theorem legacy_branch (s₀ : Env F) (cs : List C) (hS : Scored L enc score)
    (h : L.size < 256 ∨ cs.length < 64 ∨ ∃ c ∈ cs, L.fm.nan (score c) = true) :
    ∃ cmp : Cmp F, (∀ a b, cmp (enc a) (enc b) = .some (scoreOrd L.fm (score a) (score b))) ∧
      ((∃ us, L.stable cmp (cs.map enc) = .some us ∧
          L.sort [.val me, .val (.list (cs.map enc))] s₀ = .ok (.list us) s₀) ∨
        L.stable cmp (cs.map enc) = .none ∧
          L.sort [.val me, .val (.list (cs.map enc))] s₀ = .panic) := by
  have hs := hS.score
  simp only [me] at hs
  generalize hr : L.sort [.val me, .val (.list (cs.map enc))] s₀ = r
  by_cases h1 : 256 ≤ L.size
  · by_cases h2 : 64 ≤ cs.length
    · obtain ⟨c, hm, hn⟩ := (h.resolve_left (by omega)).resolve_left (by omega)
      have any : (cs.zipIdx.any fun p => L.fm.nan (score p.1)) = true := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact List.any_eq_true.mpr ⟨(cs[i], i), by simp [List.mem_zipIdx_iff_getElem?, hi], hn⟩
      simp [Link.sort, rust, Src.sort, Link.ctx, sizeFn, h1, h2, me, ge256, ge64] at hr
      rw [zip_enc' enc cs, mapF_eq _ (fun p : C × Nat => Val.tup [usz p.2, enc p.1])
        (fun p => (score p.1, p.2)) pairV _ _ (by intro x _; simp [rust, hs, pairV])] at hr
      simp [rust, -List.map_map] at hr
      rw [List.map_map, anyF_eq _ _ (fun p : C × Nat => L.fm.nan (score p.1)) _ _
        (by intro x _; simp [rust, isNanMeth, pairV]), any] at hr
      simp [rust, -List.map_map] at hr
      rw [sortMeth_run _ _ _ enc (fun a b => scoreOrd L.fm (score a) (score b)) cs _ _ _
        (by intro a b; by_score) (by simp [rust])] at hr
      generalize hS : L.stable _ _ = o at hr
      cases o with
      | some us =>
        simp [rust] at hr
        exact ⟨_, by intro a b; by_score, .inl ⟨us, hS, hr.symm⟩⟩
      | none =>
        simp [rust] at hr
        exact ⟨_, by intro a b; by_score, .inr ⟨hS, hr.symm⟩⟩
    · simp [Link.sort, rust, Src.sort, Link.ctx, sizeFn, h1, h2, me, ge256, ge64] at hr
      rw [sortMeth_run _ _ _ enc (fun a b => scoreOrd L.fm (score a) (score b)) cs _ _ _
        (by intro a b; by_score) (by simp [rust])] at hr
      generalize hS : L.stable _ _ = o at hr
      cases o with
      | some us =>
        simp [rust] at hr
        exact ⟨_, by intro a b; by_score, .inl ⟨us, hS, hr.symm⟩⟩
      | none =>
        simp [rust] at hr
        exact ⟨_, by intro a b; by_score, .inr ⟨hS, hr.symm⟩⟩
  · simp [Link.sort, rust, Src.sort, Link.ctx, sizeFn, h1, me, ge256] at hr
    rw [sortMeth_run _ _ _ enc (fun a b => scoreOrd L.fm (score a) (score b)) cs _ _ _
      (by intro a b; by_score) (by simp [rust])] at hr
    generalize hS : L.stable _ _ = o at hr
    cases o with
    | some us =>
      simp [rust] at hr
      exact ⟨_, by intro a b; by_score, .inl ⟨us, hS, hr.symm⟩⟩
    | none =>
      simp [rust] at hr
      exact ⟨_, by intro a b; by_score, .inr ⟨hS, hr.symm⟩⟩

end SelectorProof
