import SelectorProof.Run
import SelectorProof.Eval

/-! The branch of the parsed `sort` that ranks pairs and swaps along cycles. -/
namespace SelectorProof
open Bridge
variable {F C : Type} {L : Link F} {enc : C → Val F} {score : C → F}

/-- The branch with cycle swaps. It needs candidates of 256 bytes, 64 of them, and no NaN. -/
theorem large_branch (s₀ : Env F) (cs : List C) (h1 : 256 ≤ L.size) (h2 : 64 ≤ cs.length) (hS : Scored L enc score) (H : FloatLaws L.fm)
   (hU : UnstableSort L.unstable) (hn : ∀ c ∈ cs, L.fm.nan (score c) = false)  (hf : cs.length < L.fuel) :
    L.sort [.val me, .val (.list (cs.map enc))] s₀ = .ok (.list ((descending L.fm score cs).map enc)) s₀ := by
  have e : ∀ c s, rd L.fm s (enc c) = .some (enc c) := fun c s => rd_of (hS.value c)
  have hs := hS.score
  simp only [me] at hs
  simp [Link.sort, rust, Src.sort, Link.ctx, sizeFn, h1, h2, me, ge256, ge64]
  rw [zip_enc' enc cs, mapF_eq _ (fun p : C × Nat => Val.tup [usz p.2, enc p.1]) (fun p => (score p.1, p.2)) pairV]
  · simp [rust, -List.map_map]
    rw [List.map_map, anyF_eq _ _ (fun p : C × Nat => L.fm.nan (score p.1))]
    · rw [show (cs.zipIdx.any fun p => L.fm.nan (score p.1)) = false by
        rw [List.any_eq_false]; intro p hp; simp [hn _ (List.fst_mem_of_mem_zipIdx hp)]]
      simp [rust, -List.map_map]
      rw [sortMeth_run _ _ _ pairV (pairOrd L.fm) (cs.zipIdx.map fun p => (score p.1, p.2)),
        unstable_ranked H hU score cs hn]
      · simp only [rust]
        simp [rust, -List.map_map]
        dsimp only [usz]
        simp [rust, -List.map_map]
        have lr : (ranked L.fm score cs).length = cs.length := by
          simpa using (ranked_perm L.fm score cs).length_eq
        have pr : ((ranked L.fm score cs).map (·.2)).Perm (List.range cs.length) := by
          simpa [List.range_eq_range'] using (ranked_perm L.fm score cs).map (·.2)
        have rt := routes_table cs _ (ranked_perm L.fm score cs)
        rw [ranked_fst] at rt
        rw [zip_pairs, ← lr, ← state_eq enc _ cs cs (List.replicate _ _), fill_run _ (state enc
          (.list (((ranked L.fm score cs).map fun p => (score p.1, p.2)).map pairV)) cs cs) score
          (ranked L.fm score cs) _ (by rw [lr]; exact pr)]
        · simp only [state_eq]
          simp [rust, -List.map_map]
          dsimp only [usz]
          simp [rust, -List.map_map]
          rw [← state_eq enc _ cs cs, cycles _ (fun xs D => state enc _ cs xs (D.map usz)) L.fuel
            (T := descending L.fm score cs) (hk := by have := rt.same; omega)
            (hm := by have := rt.same; omega) (r := rt) (hd := by intro j hj; omega)]
          · simp [state_eq, rust, -List.map_map]
          · intro i xs D r hi fuel
            simp [state_eq, rust, -List.map_map, whileFn]
            rw [← state_eq enc _ cs xs (D.map usz), spin (T := descending L.fm score cs) _ (fun xs D => ("index", usz i) :: state enc _ cs xs (D.map usz))
              i L.fuel xs D r hi fuel]
            · simp [state_eq, rust]
            · intro xs D hD
              simp [state_eq, rust, -List.map_map, hD]
            · intro xs D d hd hne a1 a2 a3 a4
              simp [state_eq, rust, -List.map_map, hd, eq_usz, hne]
              rw [swapMeth_run _ enc xs i d 2 [] _ (by simp [rust]) a3 a4]
              simp [rust, -List.map_map]
              rw [swapMeth_run _ usz D i d _ [] _ (by simp [rust]) a1 a2]
              simp [rust]
        · intro D p t hp
          simp [rust, state_eq, pairV, hp]
      · intro a b
        cases h : Bridge.partialCmp L.fm b.1 a.1 with
        | none => simp [cmpOf, rust, pairV, thenWithMeth, pairOrd, scoreOrd, h]
        | some o => cases o <;> simp [cmpOf, rust, pairV, thenWithMeth, pairOrd, scoreOrd, h]
      · intro a b
        cases h : Bridge.partialCmp L.fm b.1 a.1 with
        | none => simp [cmpOf, rust, pairV, thenWithMeth, pairOrd, scoreOrd, h]
        | some o => cases o <;> simp [cmpOf, rust, pairV, thenWithMeth, pairOrd, scoreOrd, h]
      · simp [rust]
    · intro x _
      simp [rust, isNanMeth, pairV]
  · intro x _
    simp [rust, hs, pairV]

end SelectorProof
