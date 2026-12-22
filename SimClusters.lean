import ScalaSource.AnnExperimental
import ScalaSource.Build
import ScalaSource.Decay
import ScalaSource.Exact

/-!
SimClusters index building and serving.

The files in `ScalaSource/` prove what the published Scala computes. This file says what
that means: which posts come back, how the approximate score relates to exact cosine
similarity, and when the streaming index agrees with a batch computation.
-/
namespace SimClusters
open ScalaSource Lean.Grind Std
variable {F : Type}

/-! ## What the scan adds up -/

/-- The entries for post `k` that a scan reads, each with its source score. -/
def hits (ok use : Int → Bool) (weight : Int → F) (top : Int) (ix : Index F) (k : Int) :
    List (F × Entry F) :=
  ix.flatMap fun c => match c.2 with
    | none => []
    | some l => bif use c.1 then
        ((l.take (readLen top l.length)).filter fun x => ok x.tweet && eqI x.tweet k).map
          fun x => (weight c.1, x)
      else []

def push (fm : FloatModel F) (o : Option (Acc F)) (h : F × Entry F) : Option (Acc F) :=
  let a := o.getD ⟨fm.lit 0 1, fm.lit 0 1, fm.lit 0 1⟩
  some ⟨fm.add a.dot (fm.mul h.2.score h.1), fm.add a.norm (fm.mul h.2.score h.2.score), h.2.fav⟩

/-- The scan keeps, for each post, the sums over its entries. It holds for any arithmetic. -/
theorem accs_spec (fm : FloatModel F) (ok use : Int → Bool) (weight : Int → F) (top : Int)
    (ix : Index F) (k : Int) :
    getA k (accs fm ok use weight top ix) = (hits ok use weight top ix k).foldl (push fm) none := by
  have entry (c : F) (m : List (Int × Acc F)) (x : Entry F) :
      getA k (addEntry fm ok c m x) =
        if (ok x.tweet && eqI x.tweet k) = true then push fm (getA k m) (c, x) else getA k m := by
    unfold addEntry
    cases h : ok x.tweet
    · simp
    · simp only [Bool.cond_true, getA_putA, Bool.true_and]
      by_cases hk : x.tweet = k
      · simp [hk, eqI_iff.2 rfl, push]
      · simp [hk, eqI_f.2 hk]
  have list (c : F) (l : List (Entry F)) : ∀ m : List (Int × Acc F),
      getA k (l.foldl (addEntry fm ok c) m) =
        ((l.filter fun x => ok x.tweet && eqI x.tweet k).map fun x => (c, x)).foldl (push fm)
          (getA k m) := by
    induction l with
    | nil => intro m; rfl
    | cons x l ih =>
      intro m
      rw [List.foldl_cons, ih, entry, List.filter_cons]
      split <;> simp
  have all : ∀ m : List (Int × Acc F),
      getA k (ix.foldl (addCluster fm ok use weight top) m) =
        (hits ok use weight top ix k).foldl (push fm) (getA k m) := by
    induction ix with
    | nil => intro m; rfl
    | cons c ix ih =>
      intro m
      rw [List.foldl_cons, ih]
      simp only [hits, List.flatMap_cons, List.foldl_append]
      congr 1
      unfold addCluster
      cases c.2 with
      | none => rfl
      | some l =>
        cases use c.1
        · rfl
        · exact list _ _ m
  exact all []

/-! ## Exact arithmetic -/

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {fm : FloatModel R}
set_option linter.unusedSectionVars false

/-- `fm.sqrt x` is a square root of `x`. -/
def Root (fm : FloatModel R) (x : R) : Prop := 0 ≤ fm.sqrt x ∧ fm.sqrt x * fm.sqrt x = x

/-- Source and post scores that the scan multiplies for a post. -/
def seen (h : List (R × Entry R)) : Pairs R := h.map fun p => (p.1, p.2.score)

theorem push_exact (hf : Exact fm) (h : List (R × Entry R)) (hh : h ≠ []) :
    ∃ x, x ∈ h ∧ h.foldl (push fm) none = some ⟨dot (seen h), post (seen h), x.2.fav⟩ := by
  have key : ∀ (h : List (R × Entry R)) (a : Acc R) (y : R × Entry R), a.fav = y.2.fav →
      ∃ x, (x = y ∨ x ∈ h) ∧ h.foldl (push fm) (some a) =
        some ⟨a.dot + dot (seen h), a.norm + post (seen h), x.2.fav⟩ := by
    intro h
    induction h with
    | nil =>
      intro a y hy
      refine ⟨y, .inl rfl, ?_⟩
      obtain ⟨d, n, f⟩ := a
      simp only [List.foldl, seen, List.map, dot, post, sum, ← hy]
      congr 2 <;> grind
    | cons b h ih =>
      intro a y _
      obtain ⟨x, hx, he⟩ := ih ⟨a.dot + b.2.score * b.1, a.norm + b.2.score * b.2.score, b.2.fav⟩ b rfl
      refine ⟨x, .inr (by rcases hx with rfl | hx <;> simp [*]), ?_⟩
      rw [List.foldl_cons, push]
      simp only [Option.getD, hf.add, hf.mul, he]
      simp only [seen, List.map, dot, post, sum]
      congr 2 <;> grind
  cases h with
  | nil => exact absurd rfl hh
  | cons b h =>
    obtain ⟨x, hx, he⟩ := key h ⟨b.2.score * b.1, b.2.score * b.2.score, b.2.fav⟩ b rfl
    refine ⟨x, by simpa using hx, ?_⟩
    rw [List.foldl_cons, push]
    simp only [Option.getD, hf.add, hf.mul, hf.zero]
    have e1 : (0 : R) + b.2.score * b.1 = b.2.score * b.1 := by grind
    have e2 : (0 : R) + b.2.score * b.2.score = b.2.score * b.2.score := by grind
    rw [e1, e2, he]
    simp only [seen, List.map, dot, post, sum]
    congr 2 <;> grind

/-! ## Error of the approximation -/

/-- The cosine score that all three methods compute from the entries they saw. -/
def approx (S M : R) (l : Pairs R) : R := dot l / S / M

/-- **How the approximate score relates to exact cosine similarity.** `S`, `T` and `M` are the
norms of the source, of the whole post vector, and of the part of it that the scan saw.
The approximate score is scaled down by `M / T`, and the missed clusters add `e`. -/
theorem approx_error (all l rest : Pairs R) (hp : all.Perm (l ++ rest)) {S T M : R}
    (hS : 0 < S) (hT : 0 < T) (hM : 0 < M) (hS2 : S * S = src all) (hT2 : T * T = post all)
    (hM2 : M * M = post l) :
    dot all / S / T = approx S M l * (M / T) + dot rest / S / T ∧
    0 < M / T ∧ M / T ≤ 1 ∧
    (dot rest / S / T) * (dot rest / S / T) ≤ (src rest / src all) * (1 - (M / T) * (M / T)) ∧
    approx S M l ≤ 1 := by
  have split (f : R × R → R) : sum (all.map f) = sum (l.map f) + sum (rest.map f) := by
    rw [sum_perm (hp.map f), List.map_append, sum_append]
  have hd : dot all = dot l + dot rest := split _
  have hs : src all = src l + src rest := split _
  have ht : post all = post l + post rest := split _
  have hiS := Fld.inv_pos hS
  have hiT := Fld.inv_pos hT
  have hMT : M ≤ T := Fld.le_of_sq (by grind) (by have := post_nonneg rest; grind)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hd, approx]; grind
  · have := OrderedRing.mul_pos hM hiT; grind
  · rw [Fld.div_le_iff hT]; grind
  · have hc := cauchy rest
    have e1 : (dot rest / S / T) * (dot rest / S / T) =
        (dot rest * dot rest) * ((S⁻¹ * S⁻¹) * (T⁻¹ * T⁻¹)) := by grind
    have e2 : (src rest / src all) * (1 - (M / T) * (M / T)) =
        (src rest * post rest) * ((S⁻¹ * S⁻¹) * (T⁻¹ * T⁻¹)) := by
      have h1 : 1 - (M / T) * (M / T) = post rest * (T⁻¹ * T⁻¹) := by
        have : T * T⁻¹ = 1 := by grind
        grind
      have h2 : src rest / src all = src rest * (S⁻¹ * S⁻¹) := by rw [← hS2]; grind
      rw [h1, h2]; grind
    rw [e1, e2]
    exact Fld.mul_le_right hc
      (OrderedRing.mul_nonneg (Fld.sq_nonneg _) (Fld.sq_nonneg _))
  · have h1 : dot l ≤ S * M := by
      refine Fld.le_of_sq (OrderedRing.mul_nonneg (by grind) (by grind)) ?_
      have h2 := cauchy l
      have h3 := Fld.mul_le_right (a := src l) (b := src all) (c := post l)
        (by have := src_nonneg rest; grind) (post_nonneg l)
      have h4 : S * M * (S * M) = src all * post l := by rw [← hS2, ← hM2]; grind
      rw [h4]; exact Std.le_trans h2 h3
    rw [approx, Fld.div_le_iff hM, Fld.div_le_iff hS]; grind

/-- With scores that are not negative the approximation is off by at most `1 - M / T` upwards
and by at most the missed part of the dot product downwards. -/
theorem approx_bounds (all l rest : Pairs R) (hp : all.Perm (l ++ rest)) {S T M : R}
    (hS : 0 < S) (hT : 0 < T) (hM : 0 < M) (hS2 : S * S = src all) (hT2 : T * T = post all)
    (hM2 : M * M = post l) (hl : 0 ≤ dot l) (hr : 0 ≤ dot rest) :
    approx S M l - dot all / S / T ≤ 1 - M / T ∧
    dot all / S / T - approx S M l ≤ dot rest / S / T := by
  obtain ⟨h1, h2, h3, _, h5⟩ := approx_error all l rest hp hS hT hM hS2 hT2 hM2
  have ha : 0 ≤ approx S M l := Fld.div_nonneg (Fld.div_nonneg hl hS) hM
  have hx := Fld.mul_le_right h5 (c := 1 - M / T) (by grind)
  have hz := Fld.div_nonneg (Fld.div_nonneg hr hS) hT
  have hy := OrderedRing.mul_nonneg (R := R) ha (show 0 ≤ 1 - M / T by grind)
  constructor <;> grind

/-- A post seen in one cluster gets the source's share of that cluster, whatever its own score
there is and wherever else it scores. -/
theorem one_cluster (S M s t : R) (hS : 0 < S) (hM : 0 < M) (ht : 0 < t) (hM2 : M * M = post [(s, t)]) :
    approx S M [(s, t)] = s / S := by
  have : M = t := by
    have h : M * M = t * t := by simp only [post, List.map, sum] at hM2; grind
    exact Std.le_antisymm (Fld.le_of_sq (by grind) (by grind)) (Fld.le_of_sq (by grind) (by grind))
  subst this
  simp only [approx, dot, List.map, sum]; grind

/-- With the stored full norm the score never exceeds exact cosine similarity, and the missed
part of the dot product is the whole error. -/
theorem stored_norm (all l rest : Pairs R) (hp : all.Perm (l ++ rest)) {S T : R}
    (hS : 0 < S) (hT : 0 < T) (hr : 0 ≤ dot rest) :
    dot l / S / T = dot all / S / T - dot rest / S / T ∧ dot l / S / T ≤ dot all / S / T := by
  have hd : dot all = dot l + dot rest := by
    simp only [dot]; rw [sum_perm (hp.map _), List.map_append, sum_append]
  have h0 := Fld.div_nonneg (Fld.div_nonneg hr hS) hT
  have : dot l / S / T = dot all / S / T - dot rest / S / T := by rw [hd]; grind
  exact ⟨this, by grind⟩

/-- `max` picks the stored norm whenever it covers the part that was seen. -/
theorem stored_norm_used (hf : Exact fm) (l rest : Pairs R) {fav : R}
    (h : fav = post l + post rest) : fm.max (post l) fav = fav :=
  hf.max_le _ _ (by have := post_nonneg rest; grind)

theorem scale_all (l : Pairs R) (d : R) :
    post (l.map fun p => (p.1, d * p.2)) = d * d * post l ∧
    dot (l.map fun p => (p.1, d * p.2)) = d * dot l := by
  induction l with
  | nil => simp only [post, dot, List.map, sum]; grind
  | cons a l ih =>
    simp only [post, dot, List.map, sum] at ih ⊢
    constructor <;> grind

/-- **A stale stored norm.** The index decays scores to the current time, but not the stored
norm. If every score has shrunk by `d` since the norm was written, so has the final score. -/
theorem stale_norm (hf : Exact fm) (l rest : Pairs R) (d : R) (h0 : 0 ≤ d) (h1 : d ≤ 1) {S T : R}
    {fav : R} (h : fav = post l + post rest) :
    let old := l.map fun p => (p.1, d * p.2)
    fm.max (post old) fav = fav ∧ dot old / S / T = d * (dot l / S / T) := by
  obtain ⟨hp, hd⟩ := scale_all l d
  refine ⟨hf.max_le _ _ ?_, by rw [hd]; grind⟩
  rw [hp, h]
  have h2 := post_nonneg l
  have h3 := Fld.mul_le_right (a := d * d) (b := 1) (c := post l)
    (by have := Fld.mul_le_right h1 h0; grind) h2
  have := post_nonneg rest
  grind

/-- Plain cosine does not notice a factor that all of a post's scores share. -/
theorem common_factor (l : Pairs R) (d : R) (hd : 0 < d) {S M : R} (hM : 0 < M)
    (hM2 : M * M = post l) :
    (d * M) * (d * M) = post (l.map fun p => (p.1, d * p.2)) ∧
    approx S (d * M) (l.map fun p => (p.1, d * p.2)) = approx S M l := by
  obtain ⟨hp, he⟩ := scale_all l d
  refine ⟨by rw [hp, ← hM2]; grind, ?_⟩
  have : 0 < d * M := OrderedRing.mul_pos hd hM
  rw [approx, he, approx]; grind

/-- **Cache staleness.** Each cluster's list comes from a cache with its own age, so its scores
are too large by a factor of its own. If the factors lie in `[1, c]`, cosine changes by at most
a factor `c` either way. -/
theorem uneven_factors (l : List (R × R × R)) (c : R) (hc : 1 ≤ c)
    (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ c) {S M M' : R} (hS : 0 < S)
    (hM : 0 < M) (hM' : 0 < M') (hM2 : M * M = post (l.map fun p => (p.1, p.2.1)))
    (hM2' : M' * M' = post (l.map fun p => (p.1, p.2.2 * p.2.1))) :
    approx S M' (l.map fun p => (p.1, p.2.2 * p.2.1)) ≤
      c * approx S M (l.map fun p => (p.1, p.2.1)) ∧
    approx S M (l.map fun p => (p.1, p.2.1)) ≤
      c * approx S M' (l.map fun p => (p.1, p.2.2 * p.2.1)) := by
  have key : 0 ≤ dot (l.map fun p => (p.1, p.2.1)) ∧
      dot (l.map fun p => (p.1, p.2.1)) ≤ dot (l.map fun p => (p.1, p.2.2 * p.2.1)) ∧
      dot (l.map fun p => (p.1, p.2.2 * p.2.1)) ≤ c * dot (l.map fun p => (p.1, p.2.1)) ∧
      post (l.map fun p => (p.1, p.2.1)) ≤ post (l.map fun p => (p.1, p.2.2 * p.2.1)) ∧
      post (l.map fun p => (p.1, p.2.2 * p.2.1)) ≤ c * c * post (l.map fun p => (p.1, p.2.1)) := by
    clear hM2 hM2'
    induction l with
    | nil => simp only [dot, post, List.map, sum]; grind
    | cons p l ih =>
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih fun q hq => hl q (.tail _ hq)
      obtain ⟨a, b, e, f⟩ := hl p (.head _)
      simp only [dot, post, List.map, sum] at i1 i2 i3 i4 i5 ⊢
      have ab := OrderedRing.mul_nonneg a b
      have g1 := Fld.mul_le_right e ab
      have g2 := Fld.mul_le_right f ab
      have bb := Fld.sq_nonneg p.2.1
      have e2 : 1 ≤ p.2.2 * p.2.2 := by
        have := Fld.mul_le_right e (c := p.2.2) (by grind); grind
      have f2 : p.2.2 * p.2.2 ≤ c * c := by
        have h1 := Fld.mul_le_right f (c := p.2.2) (by grind)
        have h2 := Fld.mul_le_right f (c := c) (by grind); grind
      have g3 := Fld.mul_le_right e2 bb
      have g4 := Fld.mul_le_right f2 bb
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
  obtain ⟨k0, k1, k2, k3, k4⟩ := key
  simp only [approx]
  have m1 : M ≤ M' := Fld.le_of_sq (by grind) (by grind)
  have m2 : M' ≤ c * M := Fld.le_of_sq (OrderedRing.mul_nonneg (by grind) (by grind)) (by grind)
  generalize dot (l.map fun p => (p.1, p.2.1)) = D at *
  generalize dot (l.map fun p => (p.1, p.2.2 * p.2.1)) = D' at *
  have hiS := Fld.inv_pos hS
  have hd : 0 ≤ D / S := Fld.div_nonneg k0 hS
  have hd1 : D / S ≤ D' / S := by have := Fld.mul_le_right k1 (c := S⁻¹) (by grind); grind
  have hd2 : D' / S ≤ c * (D / S) := by have := Fld.mul_le_right k2 (c := S⁻¹) (by grind); grind
  constructor
  · rw [Fld.div_le_iff hM']
    -- `D' / S ≤ c D / S = (c D / S / M) M ≤ (c D / S / M) M'`
    have h1 : 0 ≤ c * (D / S / M) := OrderedRing.mul_nonneg (by grind) (Fld.div_nonneg hd hM)
    have h2 := OrderedRing.mul_nonneg h1 (show 0 ≤ M' - M by grind)
    have h3 : c * (D / S / M) * M = c * (D / S) := by grind
    generalize c * (D / S / M) = z at *
    generalize c * (D / S) = y at *
    grind
  · rw [Fld.div_le_iff hM]
    have h1 : 0 ≤ D' / S / M' := Fld.div_nonneg (by grind) hM'
    have h2 := OrderedRing.mul_nonneg h1 (show 0 ≤ c * M - M' by grind)
    have h3 : D' / S / M' * M' = D' / S := by grind
    generalize D' / S / M' = z at *
    generalize D' / S = y at *
    generalize D / S = x at *
    grind

/-! ## The returned list -/

/-- `out` is the best `k` of the candidates `xs` that score at least `m`, best first. -/
structure Best (m : R) (k : Nat) (xs out : List (Int × R)) : Prop where
  sorted : out.Pairwise fun a b => b.2 ≤ a.2
  enough : ∀ p ∈ out, m ≤ p.2
  rest : ∃ rest, xs.Perm (out ++ rest) ∧
    (out.length < k → ∀ q ∈ rest, q.2 < m) ∧ ∀ q ∈ rest, q.2 < m ∨ ∀ p ∈ out, q.2 ≤ p.2
  length : out.length ≤ k

theorem best_of_sort (m : R) (k : Nat) (xs l : List (Int × R)) (keep : Int × R → Bool)
    (hk : ∀ p, keep p = true ↔ m ≤ p.2) (hl : l.Perm (xs.filter keep))
    (le : Int × R → Int × R → Bool) (hle : ∀ a b, le a b = true ↔ b.2 ≤ a.2) :
    Best m k xs ((l.mergeSort le).take k) := by
  have hs : (l.mergeSort le).Pairwise fun a b => b.2 ≤ a.2 :=
    (List.pairwise_mergeSort (fun a b c => by simp only [hle]; grind)
      (fun a b => by simp only [Bool.or_eq_true, hle]; exact Std.le_total) l).imp fun {a b} h => (hle a b).1 h
  have hp := (List.mergeSort_perm l le).trans hl
  have hcut := List.take_append_drop k (l.mergeSort le)
  refine ⟨hs.sublist (List.take_sublist _ _), ?_, ?_, by rw [List.length_take]; omega⟩
  · intro p hp'
    have := hp.mem_iff.1 (List.mem_of_mem_take hp')
    exact (hk p).1 (List.mem_filter.1 this).2
  · refine ⟨(l.mergeSort le).drop k ++ xs.filter (fun p => !keep p), ?_, ?_, ?_⟩
    · rw [← List.append_assoc, hcut]
      exact ((List.filter_append_perm keep xs).symm).trans (hp.symm.append_right _)
    · intro hlt q hq
      rw [List.length_take] at hlt
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append] at hq
      have := (List.mem_filter.1 hq).2
      have h2 := hk q
      grind
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · right; intro p hp'
        rw [← hcut, List.pairwise_append] at hs
        exact hs.2.2 p hp' q hq
      · left
        have := (List.mem_filter.1 hq).2
        have h2 := hk q
        grind

theorem finish_best (hf : Exact fm) (m : R) (n : Int) (xs : List (Int × R)) :
    Best m (min n 1000).toNat xs (finish fm m n xs) := by
  refine best_of_sort m _ xs _ (fun p => fm.le m p.2) (fun p => hf.le _ _) (.refl _) _ fun a b => ?_
  have := hf.cmp_gt (fm.neg a.2) (fm.neg b.2)
  rw [hf.neg, hf.neg] at this
  simp only [hf.neg, bne_iff_ne, ne_eq, this]; grind

theorem greatest_best (hf : Exact fm) (m : R) (n : Int) (xs l : List (Int × R))
    (hl : l.Perm (xs.filter fun p => fm.le m p.2)) :
    Best m n.toNat xs (greatest fm n l) := by
  refine best_of_sort m _ xs l (fun p => fm.le m p.2) (fun p => hf.le _ _) hl _ fun a b => ?_
  have := hf.cmp_gt b.2 a.2
  simp only [bne_iff_ne, ne_eq, this]; grind

/-- The score of a post from the entries `h` that a scan read for it. -/
def Scored (fm : FloatModel R) (e : Emb R) (m w : R) (a : Algo) (h : List (R × Entry R)) (s : R) :
    Prop :=
  ∃ x ∈ h, s = score fm e m w a ⟨dot (seen h), post (seen h), x.2.fav⟩

/-- Every post with an entry is a candidate once, and nothing else is. -/
structure Cands (fm : FloatModel R) (e : Emb R) (m w : R) (a : Algo) (h : Int → List (R × Entry R))
    (xs : List (Int × R)) : Prop where
  nodup : (xs.map (·.1)).Nodup
  scored : ∀ p ∈ xs, Scored fm e m w a (h p.1) p.2
  all : ∀ k, h k ≠ [] → ∃ s, (k, s) ∈ xs

theorem cands (hf : Exact fm) (e : Emb R) (m w : R) (a : Algo) (ok use : Int → Bool)
    (weight : Int → R) (top : Int) (ix : Index R) (l : List (Int × Acc R))
    (hl : l.Perm (accs fm ok use weight top ix)) :
    Cands fm e m w a (hits ok use weight top ix)
      (l.map fun p => (p.1, score fm e m w a p.2)) := by
  have hn := accs_nodup fm ok use weight top ix
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]; exact (hl.map _).nodup_iff.2 hn
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hg := getA_mem hn (hl.mem_iff.1 hq)
    rw [accs_spec] at hg
    have hne : hits ok use weight top ix q.1 ≠ [] := by intro h; rw [h] at hg; simp at hg
    obtain ⟨x, hx, he⟩ := push_exact hf _ hne
    rw [he] at hg
    exact ⟨x, hx, by rw [← Option.some.inj hg]⟩
  · intro k hk
    obtain ⟨x, _, he⟩ := push_exact hf _ hk
    rw [← accs_spec] at he
    have hm : k ∈ (accs fm ok use weight top ix).map (·.1) := by
      apply Classical.byContradiction; intro h
      rw [getA_none.2 h] at he; cases he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    exact ⟨_, List.mem_map.2 ⟨q, hl.mem_iff.2 hq, rfl⟩⟩

/-- **The original method returns the best posts by its score**, for every iteration order of
its hash maps. -/
theorem original_best (W : World R) (hf : Exact W.fm) (w : Nat) (e : Emb R) (source : Option Int)
    (cfg : Config R) (ix : Index R) (d : Details) (hs : Sane W e w) :
    ∃ xs out, outOf (run (annCtx W w) 60 w annOriginal [] (annArgs W.fm e source cfg ix d)) =
        .ok (replyV out) ∧ Best cfg.minScore (min cfg.maxResults 1000).toNat xs out ∧
      Cands W.fm e cfg.minScore (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo
        (hits (okOriginal W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix) xs := by
  obtain ⟨l, hl, hr⟩ := original_run W w e source cfg ix d hs
  exact ⟨_, _, hr, finish_best hf _ _ _, cands hf _ _ _ _ _ _ _ _ _ _ hl⟩

/-- The optimized method does the same for the four rules that it knows. For the two rules that
use the stored norm it throws. -/
theorem optimized_best (W : World R) (hf : Exact W.fm) (w : Nat) (e : Emb R) (source : Option Int)
    (cfg : Config R) (ix : Index R) (d : Details) (hs : Sane W e w)
    (hw : (accs W.fm (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix).length < w) :
    if cfg.algo.stored then
      outOf (run (annCtx W w) 60 w annOptimized [] (annArgs W.fm e source cfg ix d)) = .throw
    else ∃ xs out,
      outOf (run (annCtx W w) 60 w annOptimized [] (annArgs W.fm e source cfg ix d)) =
        .ok (replyV out) ∧ Best cfg.minScore (min cfg.maxResults 1000).toNat xs out ∧
      Cands W.fm e cfg.minScore (W.fm.sqrt (W.fm.ofInt 2)) cfg.algo
        (hits (okOptimized W source cfg) e.has (e.get W.fm) cfg.topPerCluster ix) xs := by
  obtain ⟨l, hl, hr⟩ := optimized_run W w e source cfg ix d hs hw
  rw [hr]
  split <;> rename_i h
  · simp only [h, Bool.cond_true]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.cond_false]
    exact ⟨_, _, rfl, finish_best hf _ _ _, cands hf _ _ _ _ _ _ _ _ _ _ hl⟩

/-- The experimental method does the same when the size limit is not negative, for every order in
which it might drop tied posts. -/
theorem experimental_best (W : World R) (hf : Exact W.fm) (w : Nat) (e : Emb R)
    (source : Option Int) (cfg : Config R) (ix : Index R) (d : Details) (hs : Sane W e w)
    (ht : ∀ vs, (W.ties vs).Perm vs) (hn : 0 ≤ cfg.maxResults) :
    ∃ xs out, outOf (run (expCtx W w) 60 w annExperimental [] (annArgs W.fm e source cfg ix d)) =
        .ok (replyV out) ∧ Best cfg.minScore (min cfg.maxResults 1000).toNat xs out ∧
      Cands W.fm e cfg.minScore (cfg.engagement.getD (W.fm.sqrt (W.fm.ofInt 2))) cfg.algo
        (hits (okOptimized W source cfg) (useDetails W.fm cfg d) (e.get W.fm) cfg.topPerCluster ix)
        xs := by
  obtain ⟨l, hl, hr⟩ := experimental_run W w e source cfg ix d hs ht
  have h0 : ltI (min cfg.maxResults 1000) 0 = false := ltI_f (by omega)
  rw [h0, Bool.cond_false] at hr
  rw [accsX_eq W.fm (fun x => by rw [hf.add, hf.zero]; grind)] at hl
  exact ⟨_, _, hr, greatest_best hf _ _ _ _ hl, cands hf _ _ _ _ _ _ _ _ _ _ (.refl _)⟩

/-- For the cosine rule the score is `approx`, with the full source norm and the norm of the
part of the post that was read. -/
theorem cosine_scored (hf : Exact fm) (e : Emb R) (m w : R) (h : List (R × Entry R)) (s : R) :
    Scored fm e m w .cosine h s ↔
      h ≠ [] ∧ s = approx (e.l2 fm) (fm.sqrt (post (seen h))) (seen h) := by
  simp only [Scored, score, hf.div, approx]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨List.ne_nil_of_mem hx, rfl⟩
  · rintro ⟨hn, rfl⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨x, hx, rfl⟩

/-! ## From the index to whole vectors -/

/-- An index of posts with score vectors `t`: a post is at most once in a cluster's list, with
its score for that cluster. A cluster has at most one list. The list may miss posts. -/
structure Lists (t : Int → Int → R) (ix : Index R) : Prop where
  once : (ix.map (·.1)).Nodup
  entry : ∀ c l, (c, some l) ∈ ix → (l.map (·.tweet)).Nodup ∧ ∀ x ∈ l, x.score = t x.tweet c

/-- The clusters in which a scan reads post `k`. -/
def readIn (ok use : Int → Bool) (top : Int) (ix : Index F) (k : Int) : List Int :=
  (ix.filter fun c => match c.2 with
    | none => false
    | some l => use c.1 && (l.take (readLen top l.length)).any fun x =>
        ok x.tweet && eqI x.tweet k).map (·.1)

theorem filter_once {l : List (Entry F)} {p : Entry F → Bool} {k : Int}
    (h : (l.map (·.tweet)).Nodup) (hp : ∀ x, p x = true → x.tweet = k) :
    l.filter p = (l.find? p).toList := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map, List.nodup_cons, List.mem_map, _root_.not_exists, _root_.not_and] at h
    cases ha : p a
    · simp [ha, ih h.2]
    · have : l.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hx'
        exact h.1 x hx ((hp x hx').trans (hp a ha).symm)
      simp [ha, this]

/-- What a scan multiplies: for each cluster in which it reads the post, the source score and
the post's score there. -/
theorem seen_eq {t : Int → Int → R} {ix : Index R} (h : Lists t ix) (ok use : Int → Bool)
    (weight : Int → R) (top k : Int) :
    seen (hits ok use weight top ix k) =
      (readIn ok use top ix k).map fun c => (weight c, t k c) := by
  have he := h.entry
  clear h
  induction ix with
  | nil => rfl
  | cons c ix ih =>
    have ih := ih fun c l hl => he c l (.tail _ hl)
    simp only [seen, hits, readIn, List.flatMap_cons, List.map_append, List.filter_cons] at ih ⊢
    rw [ih]
    obtain ⟨c, _ | l⟩ := c
    · simp
    · have ⟨h1, h2⟩ := he c l (.head _)
      cases hu : use c
      · simp
      · simp only [Bool.cond_true, Bool.true_and]
        rw [filter_once (k := k) ((h1.sublist ((List.take_sublist _ _).map _)))
          (fun x hx => by simp only [Bool.and_eq_true, eqI_iff] at hx; exact hx.2)]
        cases hf : (l.take (readLen top l.length)).find? fun x => ok x.tweet && eqI x.tweet k with
        | none =>
          have : ((l.take (readLen top l.length)).any fun x => ok x.tweet && eqI x.tweet k) = false := by
            rw [List.any_eq_false]; exact List.find?_eq_none.1 hf
          simp [this]
        | some x =>
          have hx := List.mem_of_mem_take (List.mem_of_find?_eq_some hf)
          have hp := List.find?_some hf
          simp only [Bool.and_eq_true, eqI_iff] at hp
          have : ((l.take (readLen top l.length)).any fun x => ok x.tweet && eqI x.tweet k) = true := by
            rw [List.any_eq_true]
            exact ⟨x, List.mem_of_find?_eq_some hf, by rw [Bool.and_eq_true, eqI_iff]; exact hp⟩
          simp [this, h2 x hx, hp.2]

theorem perm_split {u r : List Int} (hu : u.Nodup) (hr : r.Nodup) (h : ∀ x ∈ r, x ∈ u) :
    u.Perm (r ++ u.filter fun x => !r.contains x) := by
  rw [List.perm_ext_iff_of_nodup hu]
  · intro x
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    have := h x
    grind
  · rw [List.nodup_append]
    refine ⟨hr, hu.filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp [ha] at hb

/-- The binary-search replacement in `getOrElse` finds the stored score when ids ascend. -/
theorem scan_sorted (d : F) (k : Int) (l : List (Int × F)) (h : (l.map (·.1)).Pairwise (· < ·)) :
    (scan d k l).getD d = (getA k l).getD d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map, List.pairwise_cons, List.mem_map] at h
    unfold scan
    by_cases h1 : k = a.1
    · simp [h1, eqI_iff.2 rfl, getA]
    · rw [eqI_f.2 h1, Bool.cond_false]
      by_cases h2 : k < a.1
      · rw [ltI_t h2, Bool.cond_true]
        have : getA k (a :: l) = none := by
          rw [getA_none]
          simp only [List.map, List.mem_cons, List.mem_map, _root_.not_or, _root_.not_exists, _root_.not_and]
          exact ⟨h1, fun x hx he => by have := h.1 x.1 ⟨x, hx, rfl⟩; omega⟩
        rw [this]; rfl
      · rw [ltI_f (by omega), Bool.cond_false, ih h.2]
        have : getA k (a :: l) = getA k l := by simp [getA, eqI_f.2 (Ne.symm h1)]
        rw [this]

theorem sum_zero {α} (l : List α) (f : α → R) (h : ∀ x ∈ l, f x = 0) : sum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map, sum, h a (.head _), ih fun x hx => h x (.tail _ hx)]; grind

/-- The source norm in the code is the norm over any set of clusters that covers the source. -/
theorem source_norm (hf : Exact fm) (e : Emb R) (h : (e.sorted.map (·.1)).Pairwise (· < ·))
    (u : List Int) (hu : u.Nodup) (hc : ∀ x ∈ e.sorted.map (·.1), x ∈ u) (t : Int → R) :
    sumSq fm (e.sorted.map (·.2)) = src (u.map fun c => (e.get fm c, t c)) := by
  have hn : (e.sorted.map (·.1)).Nodup := h.imp fun h => by omega
  have hg (k) : e.get fm k = (getA k e.sorted).getD 0 := by
    rw [Emb.get, scan_sorted _ _ _ h, hf.zero]
  have h1 : sumSq fm (e.sorted.map (·.2)) = sum (e.sorted.map fun p => p.2 * p.2) := by
    have : (fun s x => fm.add s (fm.mul x x)) = fun s x : R => s + x * x := by
      funext s x; rw [hf.add, hf.mul]
    rw [sumSq, this, foldl_sum (fun x : R => x * x), hf.zero, List.map_map]
    simp only [Function.comp_def]; grind
  rw [h1, src, List.map_map, sum_perm ((perm_split hu hn hc).map _), List.map_append, sum_append,
    sum_zero (u.filter _)]
  · rw [List.map_map]
    have : ∀ p ∈ e.sorted, p.2 * p.2 = (e.get fm p.1) * (e.get fm p.1) := by
      intro p hp; rw [hg, getA_mem hn hp]; rfl
    simp only [Function.comp_def]
    rw [List.map_congr_left this]; grind
  · intro x hx
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hx
    simp only [Function.comp_def, hg, getA_none.2 hx.2, Option.getD]; grind

/-- **The published cosine score against exact cosine similarity.** The index holds score vectors
`t`, `u` is any set of clusters that covers the source and the index, and all scores are at
least zero. Then the score of a post is too high by at most `1 - M / T` and too low by at most
the part of the exact value that comes from clusters in which the scan did not read the post. -/
theorem published_error (hf : Exact fm) (e : Emb R) (he : (e.sorted.map (·.1)).Pairwise (· < ·))
    {t : Int → Int → R} {ix : Index R} (hix : Lists t ix) (ok use : Int → Bool) (top k : Int)
    (u : List Int) (hu : u.Nodup) (hc : ∀ x ∈ e.sorted.map (·.1), x ∈ u)
    (hi : ∀ x ∈ ix.map (·.1), x ∈ u) (hs : ∀ c, 0 ≤ e.get fm c) (ht : ∀ c, 0 ≤ t k c)
    {m w s T : R} (h : Scored fm e m w .cosine (hits ok use (e.get fm) top ix k) s)
    (hS : Root fm (sumSq fm (e.sorted.map (·.2)))) (hS0 : sumSq fm (e.sorted.map (·.2)) ≠ 0)
    (hM : Root fm (post (seen (hits ok use (e.get fm) top ix k))))
    (hM0 : post (seen (hits ok use (e.get fm) top ix k)) ≠ 0)
    (hT : 0 ≤ T) (hT2 : T * T = post (u.map fun c => (e.get fm c, t k c))) :
    let S := e.l2 fm
    let M := fm.sqrt (post (seen (hits ok use (e.get fm) top ix k)))
    let r := readIn ok use top ix k
    let exact := dot (u.map fun c => (e.get fm c, t k c)) / S / T
    let missed := dot ((u.filter fun x => !r.contains x).map fun c => (e.get fm c, t k c)) / S / T
    s - exact ≤ 1 - M / T ∧ exact - s ≤ missed ∧ 0 < M / T ∧ M / T ≤ 1 := by
  intro S M r exact missed
  obtain ⟨_, rfl⟩ := (cosine_scored hf ..).1 h
  have hrs : (r.Nodup) := (hix.once.sublist (List.Sublist.map _ List.filter_sublist))
  have hru : ∀ x ∈ r, x ∈ u := fun x hx => hi x ((List.filter_sublist.map _).subset hx)
  have hp := (perm_split hu hrs hru).map fun c => (e.get fm c, t k c)
  rw [List.map_append, ← seen_eq hix ok use (e.get fm) top k] at hp
  have hn (l : List Int) : 0 ≤ dot (l.map fun c => (e.get fm c, t k c)) := by
    rw [dot, List.map_map]
    refine sum_nonneg fun x hx => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact OrderedRing.mul_nonneg (hs c) (ht c)
  have pos {x y : R} (h1 : 0 ≤ x) (h2 : x * x = y) (h3 : y ≠ 0) : 0 < x := by
    have : x ≠ 0 := by intro h; apply h3; rw [← h2, h]; grind
    grind
  have hS1 : 0 < S := pos hS.1 hS.2 hS0
  have hM1 : 0 < M := pos hM.1 hM.2 hM0
  have hle : M ≤ T := by
    refine Fld.le_of_sq hT ?_
    rw [hT2, hM.2, post, post, sum_perm (hp.map _), List.map_append, sum_append]
    have := post_nonneg ((u.filter fun x => !r.contains x).map fun c => (e.get fm c, t k c))
    simp only [post] at this; grind
  have hT1 : 0 < T := by grind
  have hS3 : S * S = src (u.map fun c => (e.get fm c, t k c)) := by
    rw [← source_norm hf e he u hu hc]; exact hS.2
  have hd := seen_eq hix ok use (e.get fm) top k
  have h1 := approx_bounds _ _ _ hp hS1 hT1 hM1 hS3 hT2 hM.2 (by rw [hd]; exact hn _) (hn _)
  have h2 := approx_error _ _ _ hp hS1 hT1 hM1 hS3 hT2 hM.2
  exact ⟨h1.1, h1.2, h2.2.1, h2.2.2.1⟩

/-! ## Rational numbers, and two examples -/

def natRoot (n : Nat) : Nat := ((List.range (n+1)).find? fun r => r * r == n).getD 0

/-- Exact arithmetic on rational numbers. `sqrt` is right for squares of rational numbers. There
is no logarithm or exponential. -/
def rat : FloatModel Rat where
  lit m e := (m : Rat) / (10 : Rat)^e
  ofInt n := n
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  lt a b := decide (a < b)
  le a b := decide (a ≤ b)
  eq a b := decide (a = b)
  max a b := if a ≤ b then b else a
  sqrt x := (natRoot x.num.toNat : Rat) / (natRoot x.den : Rat)
  log _ := 0
  exp _ := 0
  abs x := if x < 0 then -x else x
  negInf := 0
  cmp a b := if a < b then .lt else if b < a then .gt else .eq

theorem rat_exact : Exact rat where
  zero := by simp only [rat]; decide +kernel
  one := rfl
  add _ _ := rfl
  sub _ _ := rfl
  mul _ _ := rfl
  div _ _ := rfl
  neg _ := rfl
  lt _ _ := by simp only [rat, decide_eq_true_iff]
  le _ _ := by simp only [rat, decide_eq_true_iff]
  max_le a b h := by simp only [rat, ite_eq_left h]
  max_ge a b h := by simp only [rat]; split <;> grind
  abs_pos a h := by simp only [rat]; split <;> grind
  cmp_gt a b := by simp only [rat]; split <;> (try split) <;> grind
  cmp_lt a b := by simp only [rat]; split <;> (try split) <;> grind

/-- `getA`, `putA` and `addEntry` in a form that `decide` can compute. -/
def getP {α} (k : Int) : List (Int × α) → Option α
  | [] => none
  | (x, v) :: t => if x = k then some v else getP k t
def putP {α} (k : Int) (v : α) : List (Int × α) → List (Int × α)
  | [] => [(k, v)]
  | (x, u) :: t => if x = k then (x, v) :: t else (x, u) :: putP k v t

theorem getA_plain {α} (k : Int) (m : List (Int × α)) : getA k m = getP k m := by
  induction m with
  | nil => rfl
  | cons a m ih => simp [getA, getP, eqI_eq, ih, Bool.cond_eq_ite]
theorem putA_plain {α} (k : Int) (v : α) (m : List (Int × α)) : putA k v m = putP k v m := by
  induction m with
  | nil => rfl
  | cons a m ih => simp [putA, putP, eqI_eq, ih, Bool.cond_eq_ite]

def accsP (fm : FloatModel F) (ok use : Int → Bool) (weight : Int → F) (top : Int) (ix : Index F) :
    List (Int × Acc F) :=
  ix.foldl (fun m c => match c.2 with
    | none => m
    | some l => bif use c.1 then (l.take (readLen top l.length)).foldl (fun m x =>
        bif ok x.tweet then
          let a := (getP x.tweet m).getD ⟨fm.lit 0 1, fm.lit 0 1, fm.lit 0 1⟩
          putP x.tweet ⟨fm.add a.dot (fm.mul x.score (weight c.1)),
            fm.add a.norm (fm.mul x.score x.score), x.fav⟩ m
        else m) m else m) []

theorem accs_plain (fm : FloatModel F) : accs fm = accsP fm := by
  funext ok use weight top ix
  unfold accs accsP
  congr 1
  funext m c
  unfold addCluster
  cases c.2 with
  | none => rfl
  | some l =>
    cases use c.1
    · rfl
    · simp only [Bool.cond_true]
      congr 1
      funext m x
      simp only [addEntry, getA_plain, putA_plain]

def ratWorld : World Rat :=
  { fm := rat, now := 100, firstId := id, order := id, ties := id }

/-- Source post 7 has scores 4 and 3 in clusters 1 and 2. -/
def exSource : Emb Rat := ⟨[(1, 4), (2, 3)], [(1, 4), (2, 3)]⟩

/-- Post 1 has the same scores as the source. Post 2 has scores 3 and 4, and post 3 has 5 in
cluster 2. Both lists are complete and in order of score. -/
def exIndex : Index Rat :=
  [(1, some [⟨1, 4, 25⟩, ⟨2, 3, 25⟩]), (2, some [⟨3, 5, 25⟩, ⟨2, 4, 25⟩, ⟨1, 3, 25⟩])]

/-- The cosine rule, a minimum score of 0.9, and two posts read from each list. -/
def exConfig : Config Rat :=
  { maxResults := 200, minScore := 9/10, topPerCluster := 2, maxAgeHours := 175200, minAgeHours := 0,
    algo := .cosine }

theorem ex_sane : Sane ratWorld exSource 100 where
  zero := by simp only [ratWorld, rat, decide_eq_true_iff]; decide +kernel
  order _ := .refl _
  size := by decide
  fuel := by decide

/-- **The code can leave out a post that equals the source and return a worse one.** Post 1 has
exact cosine similarity 1 and post 2 has 24/25. The scan reads post 1 only in cluster 1, scores it 4/5
and drops it. -/
theorem identical_post_dropped :
    outOf (run (annCtx ratWorld 100) 60 100 annOriginal []
      (annArgs rat exSource (some 7) exConfig exIndex [])) = .ok (replyV [(2, 24/25)]) := by
  obtain ⟨l, hl, hr⟩ := original_run ratWorld 100 exSource (some 7) exConfig exIndex [] ex_sane
  rw [show (rat = ratWorld.fm) from rfl, hr]
  have h1 := (hl.map fun p => (p.1, score ratWorld.fm exSource exConfig.minScore
    (ratWorld.fm.sqrt (ratWorld.fm.ofInt 2)) exConfig.algo p.2)).filter
      fun p => ratWorld.fm.le exConfig.minScore p.2
  have h2 : exSource.has = fun k => decide (k = 1) || decide (k = 2) := by
    funext k; simp [Emb.has, exSource, keyEq, eqI_eq]
  have h3 : okOriginal ratWorld (some 7) exConfig =
      fun k => decide (7 ≠ k) && decide (0 ≤ k) && decide (k ≤ 100) := by
    funext k
    simp [okOriginal, ownId, oldest, newest, exConfig, ratWorld, eqI_eq, leI_eq, Bool.and_assoc]
  have h4 : exSource.get ratWorld.fm = fun k => if k = 1 then 4 else if k < 1 then 0 else
      if k = 2 then 3 else 0 := by
    have : rat.lit 0 1 = 0 := rat_exact.zero
    funext k
    simp only [Emb.get, exSource, scan, eqI_eq, ltI_eq, ratWorld, this]
    grind
  rw [h2, h3, h4] at h1
  have h5 : ((accs ratWorld.fm (fun k => decide (7 ≠ k) && decide (0 ≤ k) && decide (k ≤ 100))
      (fun k => decide (k = 1) || decide (k = 2))
      (fun k => if k = 1 then 4 else if k < 1 then 0 else if k = 2 then 3 else 0)
      exConfig.topPerCluster exIndex).map fun p => (p.1, score ratWorld.fm exSource exConfig.minScore
        (ratWorld.fm.sqrt (ratWorld.fm.ofInt 2)) exConfig.algo p.2)).filter
          (fun p => ratWorld.fm.le exConfig.minScore p.2) = [(2, 24/25)] := by
    rw [accs_plain]
    decide +kernel
  rw [h5] at h1
  rw [finish, List.perm_singleton.1 h1, List.mergeSort_singleton]
  rfl

/-- The exact values in the example. Every norm is 5. -/
theorem ex_exact :
    dot [((4 : Rat), 4), (3, 3)] / 5 / 5 = 1 ∧ dot [((4 : Rat), 3), (3, 4)] / 5 / 5 = 24/25 ∧
    src [((4 : Rat), 4), (3, 3)] = 5 * 5 ∧ post [((4 : Rat), 4), (3, 3)] = 5 * 5 ∧
    post [((4 : Rat), 3), (3, 4)] = 5 * 5 := by decide +kernel

/-- **The error can be as close to 1 as you like.** The source has one cluster. The post has
score `2 n` there and `n * n - 1` in another. Its score is 1 for every `n`, and its exact cosine
similarity `2 n / (n * n + 1)` is at most `2 / n`. -/
theorem error_near_one (n : R) (hn : 1 < n) {M : R} (hM : 0 < M) (h : M * M = post [(1, 2 * n)]) :
    approx 1 M [(1, 2 * n)] = 1 ∧
    (n * n + 1) * (n * n + 1) = post [(1, 2 * n), (0, n * n - 1)] ∧
    dot [(1, 2 * n), (0, n * n - 1)] / 1 / (n * n + 1) = 2 * n / (n * n + 1) ∧
    2 * n / (n * n + 1) ≤ 2 / n := by
  have h1 : 0 < n * n + 1 := by have := Fld.sq_nonneg n; grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_cluster 1 M 1 (2 * n) (by grind) hM (by grind) h]; grind
  · simp only [post, List.map, sum]; grind
  · simp only [dot, List.map, sum]; grind
  · rw [Fld.div_le_iff h1]
    have h2 : 2 / n * (n * n + 1) = 2 * n + 2 / n := by grind
    have h3 := Fld.div_nonneg (R := R) (a := 2) (b := n) (by grind) (by grind)
    rw [h2]; grind

/-! ## Decay -/

/-- The laws of the exponential that decay needs. The real exponential has them. -/
structure ExpLaws (fm : FloatModel R) : Prop where
  zero : fm.exp 0 = 1
  add : ∀ x y, fm.exp (x + y) = fm.exp x * fm.exp y
  pos : ∀ x, 0 < fm.exp x
  mono : ∀ x y, x ≤ y → fm.exp x ≤ fm.exp y

/-- The value of `a = (value, scaledTime)`, moved to scaled time 0. Decay does not change it. -/
def total (fm : FloatModel R) (a : R × R) : R := a.1 * fm.exp a.2

/-- What `a` is worth at scaled time `t`. -/
def at' (fm : FloatModel R) (a : R × R) (t : R) : R := a.1 * fm.exp (a.2 - t)

theorem at_total (hx : ExpLaws fm) (a : R × R) (t : R) : at' fm a t * fm.exp t = total fm a := by
  rw [at', total]
  have := hx.add (a.2 - t) t
  rw [show a.2 - t + t = a.2 by grind] at this
  rw [this]; grind

/-- Adding two values that are not both zero dates the result at the later time and adds what
they are worth. -/
theorem dvPlus_exact (hf : Exact fm) (hx : ExpLaws fm) (a b : R × R) (ha : 0 ≤ a.1) (hb : 0 ≤ b.1)
    (hab : 0 < a.1 ∨ 0 < b.1) :
    let r := dvPlus fm a b
    0 < r.1 ∧ a.2 ≤ r.2 ∧ b.2 ≤ r.2 ∧ (r.2 = a.2 ∨ r.2 = b.2) ∧
      (∀ t, at' fm r t = at' fm a t + at' fm b t) ∧ total fm r = total fm a + total fm b := by
  have key : ∀ n o : R × R, 0 ≤ n.1 → 0 ≤ o.1 → 0 < n.1 ∨ 0 < o.1 →
      0 < fm.add n.1 (fm.mul (fm.exp (fm.sub o.2 n.2)) o.1) ∧
      (∀ t, at' fm (fm.add n.1 (fm.mul (fm.exp (fm.sub o.2 n.2)) o.1), n.2) t =
        at' fm n t + at' fm o t) ∧
      total fm (fm.add n.1 (fm.mul (fm.exp (fm.sub o.2 n.2)) o.1), n.2) = total fm n + total fm o := by
    intro n o hn ho hno
    rw [hf.add, hf.mul, hf.sub]
    have h1 := hx.pos (o.2 - n.2)
    have h2 := OrderedRing.mul_nonneg (R := R) (a := fm.exp (o.2 - n.2)) (by grind) ho
    refine ⟨?_, ?_, ?_⟩
    · rcases hno with h | h
      · grind
      · have := OrderedRing.mul_pos h1 h; grind
    · intro t
      have := hx.add (o.2 - n.2) (n.2 - t)
      rw [show o.2 - n.2 + (n.2 - t) = o.2 - t by grind] at this
      simp only [at', this]; grind
    · have := hx.add (o.2 - n.2) n.2
      rw [show o.2 - n.2 + n.2 = o.2 by grind] at this
      simp only [total, this]; grind
  intro r
  have hr : r = dvPlus fm a b := rfl
  unfold dvPlus at hr
  cases hc : fm.cmp a.2 b.2 == .lt
  · have hle : b.2 ≤ a.2 := by
      have := hf.cmp_lt a.2 b.2
      have hc' : fm.cmp a.2 b.2 ≠ .lt := by simpa using hc
      grind
    obtain ⟨k1, k2, k3⟩ := key a b ha hb hab
    simp only [hc, Bool.cond_false, hf.abs_pos _ k1, hf.zero, (hf.lt _ _).2 k1, Bool.cond_true] at hr
    rw [hr]
    exact ⟨k1, by grind, hle, .inl rfl, k2, k3⟩
  · have hle : a.2 < b.2 := by
      have := hf.cmp_lt a.2 b.2
      have hc' : fm.cmp a.2 b.2 = .lt := by simpa using hc
      grind
    obtain ⟨k1, k2, k3⟩ := key b a hb ha hab.symm
    simp only [hc, hf.abs_pos _ k1, hf.zero, (hf.lt _ _).2 k1, Bool.cond_true] at hr
    rw [hr]
    exact ⟨k1, by grind, by grind, .inr rfl, by intro t; rw [k2]; grind, by rw [k3]; grind⟩

/-- **Streaming equals batch.** Adding events one by one, in any order, gives a value that is
worth the sum of the events' decayed values at every time. -/
theorem stream_eq_batch (hf : Exact fm) (hx : ExpLaws fm) (e : R × R) (es : List (R × R))
    (h : ∀ x ∈ e :: es, 0 < x.1) {l : List (R × R)} (hl : l.Perm (e :: es)) (t : R) :
    at' fm (es.foldl (dvPlus fm) e) t = sum (l.map fun x => at' fm x t) := by
  rw [sum_perm (hl.map _)]
  have : ∀ (es : List (R × R)) (e : R × R), 0 < e.1 → (∀ x ∈ es, 0 < x.1) →
      at' fm (es.foldl (dvPlus fm) e) t = at' fm e t + sum (es.map fun x => at' fm x t) := by
    intro es
    induction es with
    | nil => intro e _ _; simp only [List.foldl, List.map, sum]; grind
    | cons a es ih =>
      intro e he hs
      have ha := hs a (.head _)
      obtain ⟨h1, _, _, _, h2, _⟩ := dvPlus_exact hf hx e a (by grind) (by grind) (.inl he)
      rw [List.foldl_cons, ih _ h1 fun x hx => hs x (.tail _ hx), h2]
      simp only [List.map, sum]; grind
  exact this es e (h e (.head _)) fun x hx => h x (.tail _ hx)

/-- After one half-life a value is worth half. `T` is `scaledTime` at time `s`. -/
theorem half_life (hf : Exact fm) (hx : ExpLaws fm) (h2 : fm.exp (fm.log 2) = 2)
    (hl : fm.lit 20 1 = 2) (x s H : R) (hH : H ≠ 0) :
    at' fm (x, scaled fm s H) (scaled fm (s + H) H) = x / 2 := by
  simp only [at', scaled, hf.div, hf.mul, hl]
  have h1 : s * fm.log 2 / H - (s + H) * fm.log 2 / H = -fm.log 2 := by grind
  rw [h1]
  have h3 := hx.add (-fm.log 2) (fm.log 2)
  rw [show -fm.log 2 + fm.log 2 = 0 by grind, hx.zero, h2] at h3
  grind

/-! ## Joining two maps -/

theorem getA_cons {α} (k : Int) (p : Int × α) (l : List (Int × α)) :
    getA k (p :: l) = if p.1 = k then some p.2 else getA k l := by
  simp [getA, eqI_eq, Bool.cond_eq_ite]

theorem merge_get {α β} (keep : α → Bool) (gt : α → α → Bool) (dx dy : β → α)
    (x y : List (Int × β)) (hx : (x.map (·.1)).Nodup) (hy : (y.map (·.1)).Nodup) (k : Int) :
    getA k (merge keep gt dx dy x y) =
      match ((getA k x).map dx).filter keep, ((getA k y).map dy).filter keep with
      | none, b => b
      | some a, none => some a
      | some a, some b => some (bif gt b a then b else a) := by
  have A : ∀ (x : List (Int × β)) (m : List (Int × α)), (x.map (·.1)).Nodup →
      (∀ p ∈ x, getA p.1 m = none) → getA k (x.foldl (stepA keep dx) m) =
        (((getA k x).map dx).filter keep).or (getA k m) := by
    intro x
    induction x with
    | nil => intro m _ _; rfl
    | cons p x ih =>
      intro m hn hm
      simp only [List.map, List.nodup_cons] at hn
      rw [List.foldl_cons, ih _ hn.2]
      · rw [getA_cons]
        by_cases hk : p.1 = k
        · subst hk
          rw [getA_none.2 hn.1, ite_eq_left rfl]
          have := hm p (.head _)
          unfold stepA
          cases h : keep (dx p.2) <;> simp [h, getA_putA, this, Option.filter]
        · unfold stepA
          cases h : keep (dx p.2) <;> simp [getA_putA, hk]
      · intro q hq
        have : p.1 ≠ q.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem hq)
        have h2 := hm q (.tail _ hq)
        unfold stepA
        cases keep (dx p.2) <;> simp [getA_putA, this, h2]
  have B : ∀ (y : List (Int × β)) (m : List (Int × α)), (y.map (·.1)).Nodup →
      getA k (y.foldl (stepB keep gt dy) m) =
        match getA k m, ((getA k y).map dy).filter keep with
        | none, b => b
        | some a, none => some a
        | some a, some b => some (bif gt b a then b else a) := by
    intro y
    induction y with
    | nil => intro m _; simp only [List.foldl, getA, Option.map, Option.filter]; cases getA k m <;> rfl
    | cons p y ih =>
      intro m hn
      simp only [List.map, List.nodup_cons] at hn
      rw [List.foldl_cons, ih _ hn.2, getA_cons]
      by_cases hk : p.1 = k
      · subst hk
        rw [getA_none.2 hn.1, ite_eq_left rfl]
        unfold stepB
        cases h : keep (dy p.2)
        · simp only [Bool.cond_false, Option.map, Option.filter, h]
          cases getA p.1 m <;> rfl
        · cases h2 : getA p.1 m with
          | none => simp [h, getA_putA, Option.filter]
          | some u => cases h3 : gt (dy p.2) u <;> simp [h, h2, h3, getA_putA, Option.filter]
      · rw [ite_eq_right hk]
        have : getA k (stepB keep gt dy m p) = getA k m := by
          unfold stepB
          cases keep (dy p.2)
          · rfl
          · simp only [Bool.cond_true]
            split
            · rw [getA_putA, ite_eq_right hk]
            · cases gt (dy p.2) _
              · rfl
              · simp only [Bool.cond_true]; rw [getA_putA, ite_eq_right hk]
        rw [this]
  rw [merge, B _ _ hy, A _ _ hx fun _ _ => rfl]
  simp only [getA, Option.or_none]

/-! ## The streaming index keeps the best posts -/

/-- `m` is a cluster's list, cut to size `K` at times, and `T k` is the true total of post `k`.
Each listed value is the true one. A post that is not listed is worth at most `c`, or at least
`K` listed posts are worth no less. Values are moved to scaled time 0. -/
structure Tracks (fm : FloatModel R) (K : Nat) (c : R) (T : Int → R) (m : List (Int × R × R)) :
    Prop where
  nodup : (m.map (·.1)).Nodup
  pos : ∀ p ∈ m, 0 < p.2.1
  sound : ∀ p ∈ m, total fm p.2 = T p.1
  complete : ∀ k, getA k m = none → T k ≤ c ∨ K ≤ m.countP fun p => fm.le (T k) (total fm p.2)

theorem Tracks.perm {K : Nat} {c : R} {T : Int → R} {m l : List (Int × R × R)}
    (h : Tracks fm K c T m) (hl : l.Perm m) : Tracks fm K c T l where
  nodup := (hl.map _).nodup_iff.2 h.nodup
  pos p hp := h.pos p (hl.mem_iff.1 hp)
  sound p hp := h.sound p (hl.mem_iff.1 hp)
  complete k hk := by
    rw [hl.countP_eq]
    exact h.complete k (getA_none.2 fun hm => getA_none.1 hk ((hl.map _).mem_iff.2 hm))

theorem getA_some {α} {m : List (Int × α)} {k : Int} {v : α} (h : getA k m = some v) :
    (k, v) ∈ m := by
  induction m with
  | nil => cases h
  | cons p m ih =>
    rw [getA_cons] at h
    split at h
    · rename_i hk; cases h; subst hk; exact .head _
    · exact .tail _ (ih h)

/-- Joining the list with updates that carry the new true totals keeps the list right, if no
total went down. The threshold `thr` applies at the new time `t`. -/
theorem merged_tracks (hf : Exact fm) (hx : ExpLaws fm) {K : Nat} {c thr t : R} {T T' : Int → R}
    {m u : List (Int × R × R)} (h : Tracks fm K c T m) (hc : c ≤ thr * fm.exp t)
    (hu : (u.map (·.1)).Nodup) (hup : ∀ p ∈ u, 0 < p.2.1) (hut : ∀ p ∈ u, total fm p.2 = T' p.1)
    (hmono : ∀ k, T k ≤ T' k) (hsame : ∀ k, getA k u = none → T' k = T k)
    (hdm : ∀ p ∈ m, p.2.2 ≤ t) (hdu : ∀ p ∈ u, p.2.2 ≤ t) :
    Tracks fm K (thr * fm.exp t) T' (merged fm thr t m u) ∧ ∀ p ∈ merged fm thr t m u, p.2.2 = t := by
  have het := hx.pos t
  -- a value that is moved to time `t`
  have dec : ∀ a : R × R, 0 < a.1 → a.2 ≤ t → 0 < (dvPlus fm a (fm.lit 0 1, t)).1 ∧
      (dvPlus fm a (fm.lit 0 1, t)).2 = t ∧
      (dvPlus fm a (fm.lit 0 1, t)).1 * fm.exp t = total fm a := by
    intro a ha hat
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := dvPlus_exact hf hx a (fm.lit 0 1, t) (by grind)
      (by simp only [hf.zero]; grind) (.inl ha)
    have h7 : (dvPlus fm a (fm.lit 0 1, t)).2 = t := by
      rcases h4 with h4 | h4
      · simp only at h3; rw [h4] at h3 ⊢; grind
      · exact h4
    refine ⟨h1, h7, ?_⟩
    have : total fm (dvPlus fm a (fm.lit 0 1, t)) = total fm a := by
      rw [h6]; simp only [total, hf.zero]; grind
    rw [← this, total, h7]
  have cancel : ∀ x y : R, x * fm.exp t ≤ y * fm.exp t → x ≤ y := by
    intro x y hxy
    have h1 := Fld.mul_le_right hxy (c := (fm.exp t)⁻¹) (by have := Fld.inv_pos het; grind)
    have : fm.exp t * (fm.exp t)⁻¹ = 1 := by grind
    grind
  have hn : ((merged fm thr t m u).map (·.1)).Nodup := merge_nodup ..
  have hg := merge_get (fun v : R × R => fm.lt thr v.1) (fun u v => fm.lt v.1 u.1)
    (dvPlus fm · (fm.lit 0 1, t)) (dvPlus fm · (fm.lit 0 1, t)) m u h.nodup hu
  -- what each entry of the result is
  have val : ∀ k v, getA k (merged fm thr t m u) = some v → 0 < v.1 ∧ v.2 = t ∧ total fm v = T' k := by
    intro k v hv
    rw [merged, hg] at hv
    have hsm := h.sound; have hpm := h.pos; have hs := hsame k; have hmk := hmono k
    cases hm : getA k m with
    | none =>
      cases hk : getA k u with
      | none => simp [hm, hk, Option.filter] at hv
      | some b =>
        have hb := getA_some hk
        obtain ⟨d1, d2, d3⟩ := dec b (hup _ hb) (hdu _ hb)
        simp only [hm, hk, Option.map, Option.filter] at hv
        split at hv
        · cases hv; exact ⟨d1, d2, by rw [total, d2, d3]; exact hut _ hb⟩
        · cases hv
    | some a =>
      have ha := getA_some hm
      obtain ⟨a1, a2, a3⟩ := dec a (hpm _ ha) (hdm _ ha)
      have hTa := hsm _ ha
      cases hk : getA k u with
      | none =>
        simp only [hm, hk, Option.map, Option.filter] at hv
        cases k1 : fm.lt thr (dvPlus fm a (fm.lit 0 1, t)).1 <;>
          simp only [k1, Bool.false_eq_true, ite_false, ite_true] at hv
        · cases hv
        · cases hv; exact ⟨a1, a2, by rw [total, a2, a3, hs hk]; exact hTa⟩
      | some b =>
        have hb := getA_some hk
        obtain ⟨b1, b2, b3⟩ := dec b (hup _ hb) (hdu _ hb)
        have hTb := hut _ hb
        have hab : (dvPlus fm a (fm.lit 0 1, t)).1 ≤ (dvPlus fm b (fm.lit 0 1, t)).1 := by
          apply cancel; rw [a3, b3, hTa, hTb]; exact hmk
        have hl1 := hf.lt thr (dvPlus fm a (fm.lit 0 1, t)).1
        have hl2 := hf.lt thr (dvPlus fm b (fm.lit 0 1, t)).1
        have hl3 := hf.lt (dvPlus fm a (fm.lit 0 1, t)).1 (dvPlus fm b (fm.lit 0 1, t)).1
        have good : 0 < (dvPlus fm b (fm.lit 0 1, t)).1 ∧ (dvPlus fm b (fm.lit 0 1, t)).2 = t ∧
            total fm (dvPlus fm b (fm.lit 0 1, t)) = T' k :=
          ⟨b1, b2, by rw [total, b2, b3]; exact hTb⟩
        simp only [hm, hk, Option.map, Option.filter] at hv
        cases k1 : fm.lt thr (dvPlus fm a (fm.lit 0 1, t)).1 <;>
          cases k2 : fm.lt thr (dvPlus fm b (fm.lit 0 1, t)).1 <;>
          simp only [k1, k2, Bool.false_eq_true, ite_false, ite_true] at hv
        · cases hv
        · cases hv; exact good
        · exfalso
          have := hl1.1 k1
          have h2 : thr < (dvPlus fm b (fm.lit 0 1, t)).1 := by grind
          rw [hl2.2 h2] at k2; cases k2
        · cases k3 : fm.lt (dvPlus fm a (fm.lit 0 1, t)).1 (dvPlus fm b (fm.lit 0 1, t)).1
          · rw [k3, Bool.cond_false] at hv; cases hv
            have he : (dvPlus fm a (fm.lit 0 1, t)).1 = (dvPlus fm b (fm.lit 0 1, t)).1 := by grind
            refine ⟨a1, a2, ?_⟩
            rw [total, a2, he, b3]; exact hTb
          · rw [k3, Bool.cond_true] at hv; cases hv; exact good
  -- a post that is worth more than the threshold and is in one of the maps is in the result
  have keepA : ∀ k, thr * fm.exp t < T' k → getA k m ≠ none ∨ getA k u ≠ none →
      getA k (merged fm thr t m u) ≠ none := by
    intro k hk hin hv
    have conv : ∀ a : R × R, 0 < a.1 → a.2 ≤ t → total fm a = T' k →
        fm.lt thr (dvPlus fm a (fm.lit 0 1, t)).1 = true := by
      intro a h1 h2 h3
      obtain ⟨_, _, d3⟩ := dec a h1 h2
      rw [hf.lt]
      apply Classical.byContradiction; intro hn
      have := Fld.mul_le_right (a := (dvPlus fm a (fm.lit 0 1, t)).1) (b := thr) (c := fm.exp t)
        (by grind) (by grind)
      rw [d3, h3] at this
      grind
    rw [merged, hg] at hv
    cases hku : getA k u with
    | some b =>
      have hb := getA_some hku
      have := conv b (hup _ hb) (hdu _ hb) (hut _ hb)
      simp only [hku, Option.map, Option.filter, this, ite_true] at hv
      split at hv <;> simp_all
    | none =>
      cases hkm : getA k m with
      | none => simp [hku, hkm] at hin
      | some a =>
        have ha := getA_some hkm
        have := conv a (h.pos _ ha) (hdm _ ha) ((h.sound _ ha).trans (hsame k hku).symm)
        simp [hku, hkm, Option.filter, this] at hv
  have mem : ∀ p ∈ merged fm thr t m u, 0 < p.2.1 ∧ p.2.2 = t ∧ total fm p.2 = T' p.1 :=
    fun p hp => val p.1 p.2 (getA_mem hn hp)
  refine ⟨⟨hn, fun p hp => (mem p hp).1, fun p hp => (mem p hp).2.2, ?_⟩, fun p hp => (mem p hp).2.1⟩
  intro k hk
  by_cases hT : T' k ≤ thr * fm.exp t
  · exact .inl hT
  right
  have hT : thr * fm.exp t < T' k := by grind
  have hout : getA k m = none ∧ getA k u = none := by
    have := keepA k hT
    constructor <;> (apply Classical.byContradiction; intro hne; exact this (by simp [hne]) hk)
  have hTT := hsame k hout.2
  rcases h.complete k hout.1 with h1 | h1
  · exfalso; grind
  refine Nat.le_trans h1 ?_
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.length_map (as := m.filter _) (·.1), ← List.length_map (as := (merged ..).filter _) (·.1)]
  refine List.Nodup.length_le_of_subset (h.nodup.sublist (List.filter_sublist.map _)) ?_
  intro j hj
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
  obtain ⟨hp, hle⟩ := List.mem_filter.1 hp
  have hle := (hf.le _ _).1 hle
  have h2 := h.sound p hp
  have h3 := hmono p.1
  have h4 : thr * fm.exp t < T' p.1 := by grind
  have h5 := keepA p.1 h4 (.inl (by rw [getA_mem h.nodup hp]; simp))
  cases h6 : getA p.1 (merged fm thr t m u) with
  | none => exact absurd h6 h5
  | some v =>
    refine List.mem_map.2 ⟨(p.1, v), List.mem_filter.2 ⟨getA_some h6, ?_⟩, rfl⟩
    rw [hf.le, (val _ _ h6).2.2]; grind

/-- Cutting the list to its best `K` entries keeps it right. -/
theorem cut_tracks (hf : Exact fm) (hx : ExpLaws fm) {K : Nat} {c t : R} {T : Int → R}
    {m : List (Int × R × R)} (h : Tracks fm K c T m) (ht : ∀ p ∈ m, p.2.2 = t)
    (le : Int × R × R → Int × R × R → Bool) (hle : ∀ a b, le a b = true ↔ b.2.1 ≤ a.2.1) :
    Tracks fm K c T ((m.mergeSort le).take K) := by
  have hp := List.mergeSort_perm m le
  have hs : (m.mergeSort le).Pairwise fun a b => b.2.1 ≤ a.2.1 :=
    (List.pairwise_mergeSort (fun a b c => by simp only [hle]; grind)
      (fun a b => by simp only [Bool.or_eq_true, hle]; exact Std.le_total) m).imp
        fun {a b} h => (hle a b).1 h
  have h' := h.perm hp
  generalize m.mergeSort le = l at hp hs h'
  have ht : ∀ p ∈ l, p.2.2 = t := fun p hq => ht p (hp.mem_iff.1 hq)
  have hsub := List.take_sublist K l
  refine ⟨h'.nodup.sublist (hsub.map _), fun p hq => h'.pos p (hsub.subset hq),
    fun p hq => h'.sound p (hsub.subset hq), ?_⟩
  -- a value that `K` entries reach is reached by the first `K`
  have first : ∀ x : R, K ≤ l.countP (fun p => fm.le x (total fm p.2)) →
      K ≤ (l.take K).countP fun p => fm.le x (total fm p.2) := by
    intro x hK
    have hlen : (l.take K).length = K := by
      have := List.countP_le_length (p := fun p => fm.le x (total fm p.2)) (l := l)
      rw [List.length_take]; omega
    rw [← List.take_append_drop K l, List.countP_append] at hK
    by_cases hall : ∀ p ∈ l.take K, fm.le x (total fm p.2) = true
    · rw [List.countP_eq_length.2 hall, hlen]; exact Nat.le_refl _
    · -- then nothing after the first `K` reaches it
      have : (l.drop K).countP (fun p => fm.le x (total fm p.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq hq2
        apply hall
        intro p hp'
        have hs2 := hs
        rw [← List.take_append_drop K l, List.pairwise_append] at hs2
        have h1 := Fld.mul_le_right (hs2.2.2 p hp' q hq) (c := fm.exp t) (by have := hx.pos t; grind)
        rw [hf.le] at hq2 ⊢
        rw [total, ht q (List.mem_of_mem_drop hq)] at hq2
        rw [total, ht p (List.mem_of_mem_take hp')]
        grind
      omega
  intro k hk
  by_cases hm : getA k l = none
  · rcases h'.complete k hm with h1 | h1
    · exact .inl h1
    · exact .inr (first _ h1)
  · right
    obtain ⟨v, hv⟩ : ∃ v, getA k l = some v := by
      cases hv : getA k l with
      | none => exact absurd hv hm
      | some v => exact ⟨v, rfl⟩
    have hv := getA_some hv
    have hd : (k, v) ∈ l.drop K := by
      have h1 := hv
      rw [← List.take_append_drop K l, List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact absurd (List.mem_map_of_mem (f := (·.1)) h1) (getA_none.1 hk)
      · exact h1
    have hlen : (l.take K).length = K := by
      have := List.length_pos_of_mem hd
      rw [List.length_drop] at this; rw [List.length_take]; omega
    rw [List.countP_eq_length.2, hlen]
    · exact Nat.le_refl _
    · intro p hp'
      rw [← List.take_append_drop K l, List.pairwise_append] at hs
      have h1 := Fld.mul_le_right (hs.2.2 p hp' _ hd) (c := fm.exp t) (by have := hx.pos t; grind)
      rw [hf.le, ← h'.sound _ hv, total, total, ht _ hv, ht p (List.mem_of_mem_take hp')]
      exact h1

theorem latest_ge (hf : Exact fm) (p : Int × R × R) (a b : List (Int × R × R)) :
    ∀ q ∈ (p :: a) ++ b, q.2.2 ≤ latest fm p a b := by
  have key : ∀ (l : List R) (x : R), x ≤ l.foldl (fun x y => bif fm.le y x then x else y) x ∧
      ∀ y ∈ l, y ≤ l.foldl (fun x y => bif fm.le y x then x else y) x := by
    intro l
    induction l with
    | nil => intro x; exact ⟨Std.le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro x
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (bif fm.le a x then x else a)
      have h3 := hf.le a x
      cases h : fm.le a x <;> simp only [h, Bool.cond_false, Bool.cond_true] at h1 h2 ⊢ <;>
        refine ⟨by grind, fun y hy => ?_⟩ <;>
        rcases List.mem_cons.1 hy with rfl | hy <;> grind
  intro q hq
  obtain ⟨h1, h2⟩ := key ((a ++ b).map (·.2.2)) p.2.2
  rcases List.mem_cons.1 hq with rfl | hq
  · exact h1
  · exact h2 _ (List.mem_map_of_mem hq)

/-- **One step of the published streaming merge keeps the best posts.** The list `p :: a` is
right for the totals `T`. The updates `q :: b` carry the new totals `T'` of the posts they name.
No total went down. Then the list that the code returns is right for `T'`, although posts were
thrown away in earlier steps, and whichever equal posts the sort keeps. -/
theorem merge_step (W : World R) (hf : Exact W.fm) (hx : ExpLaws W.fm) (w : Nat) (H : Int) (K : Nat)
    (thr c : R) (p q : Int × R × R) (a b : List (Int × R × R)) (T T' : Int → R)
    (ho : ∀ es, (W.order es).Perm es) (h : Tracks W.fm K c T (p :: a))
    (hc : c ≤ thr * W.fm.exp (latest W.fm p a (q :: b))) (hneg : W.fm.ofInt (-1) = -1)
    (hu : ((q :: b).map (·.1)).Nodup) (hup : ∀ x ∈ q :: b, 0 < x.2.1)
    (hut : ∀ x ∈ q :: b, total W.fm x.2 = T' x.1) (hmono : ∀ k, T k ≤ T' k)
    (hsame : ∀ k, getA k (q :: b) = none → T' k = T k) :
    ∃ m, readMap (run (decayCtx W H) 60 w mergeTopK [] [mapV (some (p :: a)), mapV (some (q :: b)),
        .int false K, .flt thr, .obj n%"ThriftDecayedValueMonoid" []]) = some (some (encM tV m)) ∧
      Tracks W.fm K (thr * W.fm.exp (latest W.fm p a (q :: b))) T' m := by
  have hl := latest_ge hf p a (q :: b)
  obtain ⟨h1, h2⟩ := merged_tracks hf hx h hc hu hup hut hmono hsame
    (fun x hx => hl x (List.mem_append_left _ hx)) (fun x hx => hl x (List.mem_append_right _ hx))
  obtain ⟨l, hp, hr⟩ := mergeTop_run W w H K thr p q a b ho
  refine ⟨_, hr, ?_⟩
  cases W.fm.lt (W.fm.mul (W.fm.ofInt K) (W.fm.lit 12 1)) (W.fm.ofInt l.length)
  · exact h1
  · refine cut_tracks hf hx (h1.perm hp) (fun x hx => h2 x (hp.mem_iff.1 hx)) _ fun x y => ?_
    have := hf.cmp_gt (W.fm.mul x.2.1 (W.fm.ofInt (-1))) (W.fm.mul y.2.1 (W.fm.ofInt (-1)))
    simp only [hf.mul, hneg] at this
    simp only [hf.mul, hneg, bne_iff_ne, ne_eq, this]
    grind

/-- What a reader gets from such a list: when it reads the first `n ≤ K` posts, any post that it
does not get is worth at most `c` or no more than each post that it gets. -/
theorem tracks_best (hf : Exact fm) {K n : Nat} (hn : n ≤ K) {c : R} {T : Int → R}
    {l : List (Int × R × R)} (h : Tracks fm K c T l)
    (hs : l.Pairwise fun a b => total fm b.2 ≤ total fm a.2) (k : Int)
    (hk : k ∉ (l.take n).map (·.1)) : T k ≤ c ∨ ∀ p ∈ l.take n, T k ≤ T p.1 := by
  have hcut := List.take_append_drop n l
  have hs2 := hs
  rw [← hcut, List.pairwise_append] at hs2
  cases hm : getA k l with
  | some v =>
    right; intro p hp
    have hv := getA_some hm
    have h1 := hv
    rw [← hcut, List.mem_append] at h1
    rcases h1 with h1 | h1
    · exact absurd (List.mem_map_of_mem (f := (·.1)) h1) hk
    · rw [← h.sound _ hv, ← h.sound _ (List.mem_of_mem_take hp)]
      exact hs2.2.2 p hp _ h1
  | none =>
    rcases h.complete k hm with h1 | h1
    · exact .inl h1
    · right; intro p hp
      apply Classical.byContradiction; intro hlt
      -- then every entry from `p` on is too small, so fewer than `n` entries reach `T k`
      have : (l.drop n).countP (fun p => fm.le (T k) (total fm p.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq hq2
        have := hs2.2.2 p hp q hq
        rw [hf.le] at hq2
        have := h.sound _ (List.mem_of_mem_take hp)
        grind
      have h3 : (l.take n).countP (fun p => fm.le (T k) (total fm p.2)) < (l.take n).length := by
        refine Nat.lt_of_le_of_ne List.countP_le_length fun he => ?_
        have := List.countP_eq_length.1 he p hp
        rw [hf.le, h.sound _ (List.mem_of_mem_take hp)] at this
        exact hlt this
      rw [← hcut, List.countP_append] at h1
      have := List.length_take_le n l
      omega

/-! ## Building an embedding -/

/-- The published order of clusters: higher score first, then lower id. -/
def Before (a b : Int × R) : Prop := b.2 < a.2 ∨ a.2 = b.2 ∧ a.1 ≤ b.1

theorem cmpRank_iff (hf : Exact fm) (a b : Int × R) :
    decide (cmpRank fm a b ≤ 0) = true ↔ Before a b := by
  have h1 := hf.cmp_lt b.2 a.2
  have h2 := hf.cmp_gt b.2 a.2
  rw [decide_eq_true_iff, cmpRank, Before]
  cases h : fm.cmp b.2 a.2
  · simp [ordInt, eqI_eq, h1.1 h]
  · have h3 : a.2 = b.2 := by rw [h] at h1 h2; grind
    have : (0 : R) = 0 := rfl
    simp only [ordInt, eqI_eq, decide_true, Bool.cond_true, h3, Std.lt_irrefl, false_or, true_and]
    rcases Int.lt_trichotomy a.1 b.1 with h | h | h
    · simp [Int.compare_eq_lt.2 h]; omega
    · simp [h]
    · simp [Int.compare_eq_gt.2 h]; omega
  · have := h2.1 h
    simp only [ordInt, eqI_eq]
    constructor
    · intro h; simp at h
    · intro h; grind

/-- **What an embedding keeps**: of the clusters with a positive score, the first `t` in the
published order. -/
theorem rank_spec (hf : Exact fm) (t : Int) (l : List (Int × R)) :
    let out := rank fm (some t) l
    out.Pairwise Before ∧ ∃ rest, (l.filter fun p => fm.lt 0 p.2).Perm (out ++ rest) ∧
      (∀ p ∈ out, 0 < p.2 ∧ ∀ q ∈ rest, Before p q) ∧
      out.length = min t.toNat (l.filter fun p => fm.lt 0 p.2).length := by
  intro out
  have ho : out = ((l.filter fun p => fm.lt 0 p.2).mergeSort
      fun a b => decide (cmpRank fm a b ≤ 0)).take t.toNat := by simp only [out, rank, hf.zero]
  generalize hl : (l.filter fun p => fm.lt 0 p.2) = l' at *
  have hs : (l'.mergeSort fun a b => decide (cmpRank fm a b ≤ 0)).Pairwise Before :=
    (List.pairwise_mergeSort (fun a b c => by simp only [cmpRank_iff hf, Before]; grind)
      (fun a b => by simp only [Bool.or_eq_true, cmpRank_iff hf, Before]; grind) l').imp
        fun {a b} h => (cmpRank_iff hf a b).1 h
  have hp := List.mergeSort_perm l' fun a b => decide (cmpRank fm a b ≤ 0)
  generalize (l'.mergeSort fun a b => decide (cmpRank fm a b ≤ 0)) = s at *
  have hcut := List.take_append_drop t.toNat s
  rw [ho]
  refine ⟨hs.sublist (List.take_sublist _ _), s.drop t.toNat, by rw [hcut]; exact hp.symm, ?_, ?_⟩
  · intro p hp'
    refine ⟨?_, fun q hq => ?_⟩
    · have h1 := hp.mem_iff.1 (List.mem_of_mem_take hp')
      rw [← hl] at h1
      exact (hf.lt _ _).1 (List.mem_filter.1 h1).2
    · rw [← hcut, List.pairwise_append] at hs
      exact hs.2.2 p hp' q hq
  · rw [List.length_take, hp.length_eq]

/-- The published builder returns that ranking, and a copy of it that is sorted by id. -/
theorem embedding_built (W : World R) (hf : Exact W.fm) (l : List (Int × R)) (t : Int) :
    ∃ r rest, outOf (run (buildCtx W) 60 0 buildEmbedding [] [.seq (l.map pairV), optV (.int false) (some t)]) =
        .ok (defV r (byId r)) ∧
      r.Pairwise Before ∧ (l.filter fun p => W.fm.lt 0 p.2).Perm (r ++ rest) ∧
      (∀ p ∈ r, 0 < p.2 ∧ ∀ q ∈ rest, Before p q) ∧
      r.length = min t.toNat (l.filter fun p => W.fm.lt 0 p.2).length := by
  obtain ⟨h1, rest, h2⟩ := rank_spec hf t l
  exact ⟨_, rest, build_run W l (some t), h1, h2⟩

/-- **Cutting an embedding later is the same as building a shorter one.** So the clusters that a
request scans are the best `n` of the clusters that the source norm covers. -/
theorem truncate_built (W : World F) (l s : List (Int × F)) (t n : Int) (h0 : 0 ≤ n) (hn : n < t)
    (hlong : n < (rank W.fm (some t) l).length) :
    outOf (run (buildCtx W) 60 0 truncate ((n%"this", embV W.fm ⟨rank W.fm (some t) l, s⟩) ::
        embFields W.fm ⟨rank W.fm (some t) l, s⟩) [.int false n]) =
      outOf (run (buildCtx W) 60 0 buildEmbedding [] [.seq (l.map pairV), optV (.int false) (some n)]) := by
  have h1 : leI (rank W.fm (some t) l).length n = false := by simp [leI_eq]; omega
  have h2 : (rank W.fm (some t) l).take n.toNat = rank W.fm (some n) l := by
    simp only [rank, List.take_take]
    congr 1; omega
  rw [truncate_run, build_run]
  simp only [h1, Bool.cond_false, h2]

/-- The copy that is sorted by id has the same norm, and its ids ascend. -/
theorem byId_norm (hf : Exact fm) (l : List (Int × R)) (hn : (l.map (·.1)).Nodup) :
    sumSq fm ((byId l).map (·.2)) = sumSq fm (l.map (·.2)) ∧
    ((byId l).map (·.1)).Pairwise (· < ·) := by
  have hp : (byId l).Perm l := List.mergeSort_perm ..
  constructor
  · have : (fun s x => fm.add s (fm.mul x x)) = fun s x : R => s + x * x := by
      funext s x; rw [hf.add, hf.mul]
    simp only [sumSq, this]
    rw [foldl_sum (fun x : R => x * x), foldl_sum (fun x : R => x * x),
      sum_perm ((hp.map (·.2)).map _)]
  · have h1 : (byId l).Pairwise fun a b => a.1 ≤ b.1 :=
      (List.pairwise_mergeSort (fun a b c => by simp; omega)
        (fun a b => by simp; omega) l).imp
          fun {a b} h => by simpa using h
    have h2 : ((byId l).map (·.1)).Nodup := (hp.map _).nodup_iff.2 hn
    rw [List.pairwise_map]
    have h3 := List.pairwise_map.1 h2
    exact (h1.and h3).imp fun {a b} h => by have := h.1; have := h.2; omega

/-! ## Exact cosine similarity in the published code -/

theorem dotLoop_exact (hf : Exact fm) (l r : List (Int × R)) (p : R)
    (hl : (l.map (·.1)).Pairwise (· < ·)) (hr : (r.map (·.1)).Pairwise (· < ·)) :
    dotLoop fm l r p = p + sum (l.map fun a => a.2 * (getA a.1 r).getD 0) := by
  fun_induction dotLoop fm l r p with
  | case1 r p => simp only [List.map, sum]; grind
  | case2 l p _ =>
    rw [sum_zero _ _ fun a _ => by simp only [getA, Option.getD]; grind]; grind
  | case3 a l b r p h ih =>
    simp only [List.map, List.pairwise_cons, List.mem_map] at hl hr
    have h1 := eqI_iff.1 h
    rw [ih hl.2 hr.2, hf.add, hf.mul]
    have : ∀ x ∈ l, x.2 * (getA x.1 (b :: r)).getD 0 = x.2 * (getA x.1 r).getD 0 := by
      intro x hx
      have := hl.1 x.1 ⟨x, hx, rfl⟩
      rw [getA_cons, ite_eq_right (by omega)]
    simp only [List.map, sum]
    rw [List.map_congr_left this, getA_cons, ite_eq_left h1.symm]
    simp only [Option.getD]; grind
  | case4 a l b r p _ h ih =>
    have h2 : b.1 < a.1 := by simpa [ltI_eq] using h
    rw [ih hl (List.pairwise_cons.1 hr).2]
    simp only [List.map, List.pairwise_cons, List.mem_map] at hl
    have : ∀ x ∈ a :: l, x.2 * (getA x.1 (b :: r)).getD 0 = x.2 * (getA x.1 r).getD 0 := by
      intro x hx
      have : b.1 ≠ x.1 := by
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := hl.1 x.1 ⟨x, hx, rfl⟩; omega
      rw [getA_cons, ite_eq_right this]
    rw [List.map_congr_left this]
  | case5 a l b r p h1 h2 ih =>
    have h1 : a.1 ≠ b.1 := by simpa [eqI_eq] using h1
    have h2 : a.1 ≤ b.1 := by simpa [ltI_eq] using h2
    rw [ih (List.pairwise_cons.1 hl).2 hr]
    simp only [List.map, List.pairwise_cons, List.mem_map] at hr
    -- an id below every id of `b :: r` is not found there
    have : getA a.1 (b :: r) = none := by
      rw [getA_none]; intro hm
      simp only [List.map, List.mem_cons, List.mem_map] at hm
      rcases hm with hm | ⟨x, hx, hm⟩
      · exact h1 hm
      · have := hr.1 x.1 ⟨x, hx, rfl⟩; omega
    simp only [List.map, sum, this, Option.getD]; grind

/-- **The published `cosineSimilarity` in exact arithmetic is cosine similarity**, over any set of
clusters that covers the first embedding. `published_error` compares the index scores to the
same quantity. -/
theorem published_cosine (W : World R) (hf : Exact W.fm) (w : Nat) (a b : Emb R)
    (ha : a.sorted.length < 2^31) (hb : b.sorted.length < 2^31)
    (hw : a.sorted.length + b.sorted.length < w) (hae : (a.sorted.map (·.1)).Pairwise (· < ·))
    (hbe : (b.sorted.map (·.1)).Pairwise (· < ·)) (hS : W.fm.eq (a.l2 W.fm) (W.fm.ofInt 0) = false)
    (hT : W.fm.eq (b.l2 W.fm) (W.fm.ofInt 0) = false) (u : List Int) (hu : u.Nodup)
    (hc : ∀ x ∈ a.sorted.map (·.1), x ∈ u) :
    outOf (run (cosCtx W w) 60 w cosineSimilarity (embFields W.fm a) [embV W.fm b]) =
      .ok (.flt (dot (u.map fun c => (a.get W.fm c, b.get W.fm c)) / a.l2 W.fm / b.l2 W.fm)) := by
  rw [cosine_run W w a b ha hb hw]
  have hna : (a.sorted.map (·.1)).Nodup := hae.imp fun h => by omega
  have hg (e : Emb R) (he : (e.sorted.map (·.1)).Pairwise (· < ·)) (k) :
      e.get W.fm k = (getA k e.sorted).getD 0 := by rw [Emb.get, scan_sorted _ _ _ he, hf.zero]
  have hdiv : ∀ (l : List (Int × R)) (s : R) (k : Int),
      (getA k (l.map fun p => (p.1, p.2 / s))).getD 0 = (getA k l).getD 0 / s := by
    intro l s k
    induction l with
    | nil => simp only [List.map, getA, Option.getD]; grind
    | cons p l ih =>
      simp only [List.map, getA_cons]
      split
      · rfl
      · exact ih
  have hsum : ∀ (l : List (Int × R)) (f : Int × R → R) (s t : R),
      sum (l.map fun p => f p / s / t) = sum (l.map f) / s / t := by
    intro l f s t
    induction l with
    | nil => simp only [List.map, sum]; grind
    | cons p l ih => simp only [List.map, sum, ih]; grind
  congr 2
  simp only [Emb.normed, hS, hT, Bool.cond_false]
  rw [dotLoop_exact hf _ _ _ (by simpa [Function.comp_def] using hae)
    (by simpa [Function.comp_def] using hbe), hf.zero, List.map_map]
  have h1 : ∀ p ∈ a.sorted, ((fun x : Int × R => x.2 *
      (getA x.1 (b.sorted.map fun p => (p.1, W.fm.div p.2 (b.l2 W.fm)))).getD 0) ∘
        fun p => (p.1, W.fm.div p.2 (a.l2 W.fm))) p =
      a.get W.fm p.1 * b.get W.fm p.1 / a.l2 W.fm / b.l2 W.fm := by
    intro p hp
    simp only [Function.comp, hdiv, hg a hae, hg b hbe, getA_mem hna hp, Option.getD_some, hf.div]
    grind
  rw [List.map_congr_left h1, hsum, dot, List.map_map,
    sum_perm ((perm_split hu hna hc).map _), List.map_append, sum_append, sum_zero (u.filter _)]
  · rw [List.map_map]; simp only [Function.comp_def]; grind
  · intro x hx
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hx
    simp only [Function.comp_def, hg a hae, getA_none.2 hx.2, Option.getD]; grind

end SimClusters
