import PageProof.Sample
import PageProof.Decode

/-! The parsed `top_k_by_score` gives the first positions of the order by score, and `explore_top_k` computes `deal` along
`exploreOrder`. -/
namespace PageProof
open Bridge SelectorProof
variable {F : Type}

/-! ## The model -/

/-- The temperature in use. It is at least the floor in the text, unless `max` says otherwise. -/
def tau (fm : FloatModel F) (temperature : F) : F := fm.max temperature (fm.lit 1 6)

/-- The logits of the first `k` posts. A missing score counts as `0.0` here. -/
def logitsOf (fm : FloatModel F) (xs : List (Option F)) (temperature : F) (pool : List Nat) : List F :=
  pool.map fun i => fm.div ((scoreAt xs i).getD (fm.lit 0 1)) (tau fm temperature)

/-- The places that are drawn, with their probabilities. -/
def drawn (W : World F) (xs : List (Option F)) (temperature : F) (pool : List Nat) : List (Nat × F) :=
  drawAll W (logitsOf W.fm xs temperature pool)

/-- The recorded probability: only posts that were drawn have one. -/
def probs (n : Nat) (pool : List Nat) (d : List (Nat × F)) : List (Option F) :=
  d.foldl (fun P p => P.set (pool[p.1]?.getD 0) (.some p.2)) (List.replicate n .none)

/-- What a call of `top_k_by_score` gives. -/
def TopK (W : World F) (xs : List (Option F)) (k : Nat) (s : Env F) (r : Res F (Val F)) : Prop :=
  (¬ Clean W.fm xs ∧ r = .panic) ∨ ∃ by_, Sorted W.fm xs by_ ∧ r = .ok (.list ((by_.take k).map usz)) s

@[rust] theorem unwrap_oflt (fm : FloatModel F) (x : Option F) (d : F) (s : Env F) :
    M.unwrapOr fm (oflt x) [.val (.flt d)] s = .ok (.flt (x.getD d)) s := by cases x <;> rfl

theorem gt_usz (fm : FloatModel F) (s : Env F) (a b : Nat) : arithL fm ">" (usz a) (usz b) s = .ok (.bool (decide (b < a))) s := by
  rw [usz, usz, arithL_nat _ _ _ _ _ _ _ (by simp)]; simp [arith, unify]

/-- `select_nth_unstable_by` on positions as a method call. -/
theorem nth_call {W : World F} {xs : List (Option F)} {f : Fun F} {l : List Nat} {n k : Nat} {s : Env F}
    (hb : ∀ i ∈ l, i < xs.length) (hk : k < l.length) (h : ByScore W.fm xs (cmpOf f s))
    (hr : readPl W.fm (n, []) s = .some (.list (l.map usz))) :
    nthMeth W [.val (.ref n []), .val (usz k), .fn true f] s = match W.nth (cmpOf f s) k (l.map usz) with
      | .some us => match writePl W.fm (n, []) (.list us) s with
        | .some s' => .ok (.ctor "parts" []) s'
        | .none => .stuck "select_nth"
      | .none => .panic := by
  have : ((l.map usz).all fun a => (l.map usz).all fun b => (cmpOf f s a b).isSome) = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp]
    exact fun a ha b hb' => by rw [h a b (hb a ha) (hb b hb')]; rfl
  simp only [nthMeth, usz, onList, hr]
  simp only [this, List.length_map, Int.toNat_natCast, hk, and_self, ite_true]
  cases W.nth (cmpOf f s) k (l.map usz) <;> rfl

theorem truncate_run (fm : FloatModel F) {vs : List (Val F)} {l k : Nat} {s : Env F} (h : atLevel l s = .some (.list vs)) :
    truncateMeth fm [.val (.ref l []), .val (usz k)] s = .ok .unit (setLevel l (.list (vs.take k)) s) := by
  simp [truncateMeth, onList, readPl, readP, writePl, writeP, h, usz]

/-- Runs the comparator in the text of `top_k_by_score`. -/
local macro "comparator" W:term:max xs:term:max : tactic => `(tactic| (
  intro a b ha hb
  rcases h : Bridge.partialCmp ($W).fm ((scoreAt $xs b).getD ($W).fm.negInf) ((scoreAt $xs a).getD ($W).fm.negInf) with _ | _ | _ | _ <;>
    simp [cmpOf, rust, scores_at $xs ha, scores_at $xs hb, infinities, ixOrd, pairOrd, scoreOrd, key, h, -List.getElem?_map]))

theorem topK_run {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm) (xs : List (Option F)) (k : Nat)
    (s : Env F) : TopK W xs k s (W.topK [.val (scoresV xs), .val (usz k)] s) := by
  simp [World.topK, scoresV, Src.topKByScore.norm_eq, Src.topKByScore.tree, rust, -List.map_map]
  dsimp only [usz]
  simp [rust, gt_usz, -List.map_map]
  rw [show (List.range' 0 xs.length).map (fun i => (usz i : Val F)) = (List.range xs.length).map usz by rw [List.range_eq_range']]
  by_cases hk : k < xs.length
  · simp [hk, rust, -List.map_map]
    rw [nth_call (W := W) (xs := xs) (l := List.range xs.length) (fun _ h => List.mem_range.mp h) (by simpa using hk)]
    · generalize hc : cmpOf _ _ = c
      have hb : ByScore W.fm xs c := by rw [← hc]; comparator W xs
      clear hc
      cases r : W.nth c k ((List.range xs.length).map usz) with
      | none =>
        simp [rust]
        rcases nth_sort hU hN H hb hb hk with ⟨nc, _⟩ | ⟨l', r', _⟩
        · exact .inl ⟨nc, rfl⟩
        · rw [r] at r'; cases r'
      | some us =>
        obtain ⟨l', p, rfl⟩ := perm_map_inv usz (hN.keeps c k _ _ r)
        have lt : ∀ i ∈ l'.take k, i < xs.length := fun i m => List.mem_range.mp (p.mem_iff.mp (List.mem_of_mem_take m))
        simp [rust, -List.map_map]
        rw [truncate_run W.fm (vs := l'.map usz) (by simp [rust])]
        simp [rust, -List.map_map, ← List.map_take]
        rw [sort_call W.unstable (W := W) (xs := xs) (l := l'.take k) lt]
        · generalize hc : cmpOf _ _ = c'
          have hb' : ByScore W.fm xs c' := by rw [← hc]; comparator W xs
          clear hc
          rcases nth_sort hU hN H hb hb' hk with ⟨_, r'⟩ | ⟨m, r', _, h⟩
          · rw [r] at r'; cases r'
          · rw [r] at r'
            have : l' = m := (List.map_inj_right (fun a b h => by simp only [usz, Val.int.injEq, Int.natCast_inj, true_and] at h; exact h)).mp (Option.some.inj r')
            subst this
            rcases h with ⟨nc, e⟩ | ⟨by_, so, e⟩
            · rw [e]; simp [rust]; exact .inl ⟨nc, rfl⟩
            · rw [e]; simp [rust, -List.map_map]; exact .inr ⟨by_, so, by rw [List.map_take]⟩
        · comparator W xs
        · simp [rust]
    · comparator W xs
    · simp [rust]
  · simp [hk, rust, -List.map_map]
    rw [sort_call W.unstable (W := W) (xs := xs) (l := List.range xs.length) (fun _ h => List.mem_range.mp h)]
    · generalize hc : cmpOf _ _ = c
      have hb : ByScore W.fm xs c := by rw [← hc]; comparator W xs
      clear hc
      rcases sort_all hU H hb with ⟨nc, e⟩ | ⟨by_, so, e⟩
      · rw [e]; simp [rust]; exact .inl ⟨nc, rfl⟩
      · rw [e]; simp [rust, -List.map_map]
        exact .inr ⟨by_, so, by rw [List.take_of_length_le (by rw [so.length]; omega)]⟩
    · comparator W xs
    · simp [rust]
/-- `ExploredPage` -/
def pageV (scores ps : List (Option F)) : Val F := .struct "ExploredPage" [("scores", scoresV scores), ("slot_probs", scoresV ps)]

/-- What a call of `explore_top_k` gives. `l` is the place of the random generator. -/
def Explored (W : World F) (xs : List (Option F)) (k : Nat) (temperature : F) (l : Nat) (s : Env F) (r : Res F (Val F)) : Prop :=
  (¬ Clean W.fm xs ∧ r = .panic) ∨ ∃ by_, Sorted W.fm xs by_ ∧
    (min k xs.length < 2 ∧ r = .ok .none s ∨
     2 ≤ min k xs.length ∧ r = .ok (.some (pageV
        (deal xs by_ (exploreOrder by_ k ((drawn W xs temperature (by_.take k)).map (·.1))))
        (probs xs.length (by_.take k) (drawn W xs temperature (by_.take k)))))
      (setLevel l (rngV (min k xs.length)) s))

/-- The loop that writes the drawn posts. `S` and `P` are the two lists of the page. -/
theorem write_run (f : Val F → Env F → Res F (Val F)) (st : List (Val F) → List (Val F) → Env F) {xs : List (Option F)} {pool : List Nat}
    (d : List (Nat × F)) (hp : (d.map (·.1)).Perm (List.range pool.length)) (hn : pool.Nodup) (hb : ∀ i ∈ pool, i < xs.length)
    (h : ∀ (S P : List (Val F)) (p : Nat × F) (r : Nat), S.length = xs.length → P.length = xs.length → p.1 < pool.length → r < pool.length →
      f (.tup [usz r, slotPick p]) (st S P) = .ok .unit (st (S.set (pool[p.1]?.getD 0) (oflt (scoreAt xs (pool[r]?.getD 0))))
        (P.set (pool[p.1]?.getD 0) (.some (.flt p.2))))) :
    forLoop f ((d.map slotPick).zipIdx.map fun x => .tup [usz x.2, x.1]) (st (xs.map oflt) (List.replicate xs.length .none)) =
      .ok .unit (st ((deal xs pool (d.map fun p => pool[p.1]?.getD 0)).map oflt) ((probs xs.length pool d).map oflt)) := by
  have dl : d.length = pool.length := by simpa using hp.length_eq
  have at_ : ∀ {i : Nat}, i < pool.length → pool[i]?.getD 0 ∈ pool := fun {i} hi => by
    rw [List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have pl : ∀ p ∈ d, p.1 < pool.length := fun p m => List.mem_range.mp (hp.mem_iff.mp (List.mem_map_of_mem m))
  have e := forLoop_inv f (fun q : (Nat × F) × Nat => .tup [usz q.2, slotPick q.1]) (fun S : List (Val F) × List (Val F) => st S.1 S.2)
    (fun S q => (S.1.set (pool[q.1.1]?.getD 0) (oflt (scoreAt xs (pool[q.2]?.getD 0))), S.2.set (pool[q.1.1]?.getD 0) (.some (.flt q.1.2))))
    (fun S l => S.1.length = xs.length ∧ S.2.length = xs.length ∧ ∀ q ∈ l, q.1.1 < pool.length ∧ q.2 < pool.length)
    (fun S q l i => ⟨h S.1 S.2 q.1 q.2 i.1 i.2.1 (i.2.2 q List.mem_cons_self).1 (i.2.2 q List.mem_cons_self).2,
      by simpa using i.1, by simpa using i.2.1, fun x hx => i.2.2 x (List.mem_cons_of_mem _ hx)⟩)
    d.zipIdx (xs.map oflt, List.replicate xs.length .none) ⟨by simp, by simp, fun q m => ⟨pl _ (List.fst_mem_of_mem_zipIdx m), by
      have := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp m)).1; omega⟩⟩
  have split : ∀ (l : List ((Nat × F) × Nat)) (S P : List (Val F)), l.foldl (fun (S : List (Val F) × List (Val F)) q =>
      (S.1.set (pool[q.1.1]?.getD 0) (oflt (scoreAt xs (pool[q.2]?.getD 0))), S.2.set (pool[q.1.1]?.getD 0) (.some (.flt q.1.2)))) (S, P) =
      (l.foldl (fun S q => S.set (pool[q.1.1]?.getD 0) (oflt (scoreAt xs (pool[q.2]?.getD 0)))) S,
       l.foldl (fun P q => P.set (pool[q.1.1]?.getD 0) (.some (.flt q.1.2))) P) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons q l ih => intro S P; exact ih _ _
  rw [List.zipIdx_map, List.map_map]
  refine e.trans ?_
  rw [split]
  have on : (d.map fun p => pool[p.1]?.getD 0).Nodup := by
    have q : (d.map fun p => pool[p.1]?.getD 0).Perm pool := by
      have := hp.map fun i => pool[i]?.getD 0
      rw [List.map_map] at this
      refine this.trans (List.Perm.of_eq (List.ext_getElem (by simp) fun i h1 h2 => by simp [h2]))
    exact q.nodup_iff.mpr hn
  have e1 := fill_deal (xs := xs) (by_ := pool) (order := d.map fun p => pool[p.1]?.getD 0) oflt (xs.map oflt) on
    (fun i m => by obtain ⟨p, m', rfl⟩ := List.mem_map.mp m; exact hb _ (at_ (pl p m'))) (by simp [dl]) (by simp) (fun i hi _ => scores_at xs hi)
  rw [List.zipIdx_map, List.foldl_map] at e1
  have e2 : ∀ (l : List ((Nat × F))) (n : Nat) (P : List (Option F)), (l.zipIdx n).foldl (fun P q => P.set (pool[q.1.1]?.getD 0) (.some (.flt q.1.2)))
      (P.map oflt) = (l.foldl (fun P p => P.set (pool[p.1]?.getD 0) (.some p.2)) P).map oflt := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons q l ih =>
      intro n P
      simp only [List.zipIdx_cons, List.foldl_cons]
      rw [← ih (n + 1), List.map_set]; rfl
  have e3 := e2 d 0 (List.replicate xs.length .none)
  rw [List.map_replicate] at e3
  exact congrArg _ (congr (congrArg st e1) e3)

theorem setLevel_self {l : Nat} {v : Val F} {s : Env F} (h : atLevel l s = .some v) : setLevel l v s = s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [atLevel, setLevel] at h ⊢
    split at h
    · rename_i e; rw [ite_eq_left e]; cases h; rfl
    · rename_i e; rw [ite_eq_right e, ih h]

theorem floor_eq (fm : FloatModel F) : const fm "MIN_TEMPERATURE" Src.minTemperature = [("MIN_TEMPERATURE", .flt (fm.lit 1 6))] := rfl

theorem explore_run {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm) (xs : List (Option F)) (k : Nat)
    (temperature : F) (l : Nat) (s : Env F) (hf : xs.length < W.fuel) (hs : xs.length < 2 ^ 64) (hr : atLevel l s = .some (rngV 0)) :
    Explored W xs k temperature l s (W.explore [.val (scoresV xs), .val (usz k), .val (.flt temperature), .val (.ref l [])] s) := by
  have tk := topK_run hU hN H xs k
  simp only [scoresV, TopK] at tk
  simp [World.explore, World.exploreWith, scoresV, Src.exploreTopK.norm_eq, Src.exploreTopK.tree, rust, hr, -List.map_map]
  rcases tk [("rng", rngV 0), ("temperature", .flt temperature), ("top_k", usz k), ("scores", .list (xs.map oflt))] with ⟨nc, e⟩ | ⟨by_, so, e⟩
  · rw [e]; simp [rust]; exact .inl ⟨nc, rfl⟩
  · rw [e]
    have pl : (by_.take k).length = min k xs.length := by rw [List.length_take, so.length]
    have lt2 : ∀ (a : Nat) (s : Env F), arithL W.fm "<" (usz a) (.int .lit 2) s = .ok (.bool (decide (a < 2))) s := fun a s => by
      simp [arithL, usz, arith, unify]; omega
    simp [rust, pl, lt2, -List.map_map, -List.map_take]
    by_cases h2 : min k xs.length < 2
    · simp [h2, rust]
      exact .inr ⟨by_, so, .inl ⟨h2, by rw [setLevel_self hr]⟩⟩
    · simp [h2, rust, -List.map_map, -List.map_take]
      have pn : (by_.take k).Nodup := (List.take_sublist k by_).nodup so.nodup
      have pb : ∀ i ∈ by_.take k, i < xs.length := fun i m => so.lt i (List.mem_of_mem_take m)
      have dl : (logitsOf W.fm xs temperature (by_.take k)).length = min k xs.length := by simp [logitsOf, so.length]
      simp [floor_eq, rust, -List.map_map, -List.map_take]
      rw [mapF_eq _ usz (fun i => W.fm.div ((scoreAt xs i).getD (W.fm.lit 0 1)) (tau W.fm temperature)) .flt _ _ (by
        intro i m; simp [rust, scores_at xs (pb i m), tau, -List.getElem?_map])]
      rw [show (by_.take k).map (fun i => W.fm.div ((scoreAt xs i).getD (W.fm.lit 0 1)) (tau W.fm temperature)) =
        logitsOf W.fm xs temperature (by_.take k) from rfl]
      simp [rust, -List.map_map, -List.map_take]
      rw [sample_run W _ _ _ (by rw [dl]; omega) (by rw [dl]; omega) (by simp [rust])]
      rw [show drawAll W (logitsOf W.fm xs temperature (by_.take k)) = drawn W xs temperature (by_.take k) from rfl, dl]
      simp [rust, -List.map_map, -List.map_take]
      dsimp only [usz]
      simp [rust, -List.map_map, -List.map_take]
      have hp := drawAll_perm W (logitsOf W.fm xs temperature (by_.take k))
      rw [dl, ← pl] at hp
      rw [write_run _ (fun S P => [("explored", .struct "ExploredPage" [("scores", .list S), ("slot_probs", .list P)]),
        ("picks", .list ((drawn W xs temperature (by_.take k)).map slotPick)), ("logits", .list ((logitsOf W.fm xs temperature (by_.take k)).map .flt)),
        ("tau", .flt (W.fm.max temperature (W.fm.lit 1 6))), ("pool", .list ((by_.take k).map usz)), ("rng", rngV (min k xs.length)),
        ("temperature", .flt temperature), ("top_k", usz k), ("scores", .list (xs.map oflt))]) (xs := xs) (pool := by_.take k)
        (drawn W xs temperature (by_.take k)) hp pn pb]
      · simp [rust, -List.map_map, -List.map_take]
        refine .inr ⟨by_, so, .inr ⟨by omega, ?_⟩⟩
        have hp' : ((drawn W xs temperature (by_.take k)).map (·.1)).Perm (List.range (min k by_.length)) := by
          rw [so.length, ← pl]; exact hp
        have ep := exploreOrder_perm hp'
        have eq : (drawn W xs temperature (by_.take k)).map (fun p => (by_.take k)[p.1]?.getD 0) =
            ((drawn W xs temperature (by_.take k)).map (·.1)).map fun p => by_[p]?.getD 0 := by
          rw [List.map_map]
          refine List.map_congr_left fun p m => ?_
          have : p.1 < min k by_.length := List.mem_range.mp (hp'.mem_iff.mp (List.mem_map_of_mem m))
          simp only [Function.comp, List.getElem?_take_of_lt (show p.1 < k by omega)]
        have nd := ep.nodup_iff.mpr so.nodup
        have bd : ∀ i ∈ exploreOrder by_ k ((drawn W xs temperature (by_.take k)).map (·.1)), i < xs.length :=
          fun i m => so.lt i (ep.mem_iff.mp m)
        unfold exploreOrder at nd bd
        have dp := deal_prefix (b := by_.take k) (by simpa [so.length] using hp'.length_eq.symm) nd bd
        rw [List.take_append_drop] at dp
        rw [eq, ← dp]; rfl
      · intro S P p r h1 h2 h3 h4
        clear hp pl dl pn
        generalize by_.take k = pool at *
        have m3 := pb _ (List.getElem_mem h3)
        have m4 := pb _ (List.getElem_mem h4)
        simp [rust, slotPick, h1, h2, h3, h4, m3, scores_at xs m4, -List.getElem?_map]

end PageProof
