import Bridge.Fusion
import Bridge.Quota

/-! Author diversity: how many earlier posts share the author, and the multipliers. -/
namespace Bridge
open Src
variable {F : Type}

/-- `unwrap_or(0)` gives a literal whose type the evaluator does not know. Sums
of literals are defined below 128 only, which bounds the posts of one author. -/
def litV (n : Nat) : Val F := .int .lit n
@[rust] theorem rd_litV (fm : FloatModel F) (s : Env F) (n : Nat) :
    rd fm s (litV n) = .some (litV n) := rfl
@[rust] theorem isRef_litV (n : Nat) : isRef (litV n : Val F) = false := rfl
theorem succ_litV (fm : FloatModel F) (s : Env F) (n : Nat) (h : n + 1 < 128) :
    arithL fm "+" (litV n) (.int .lit 1) s = .ok (litV (n + 1)) s := by
  have h1 : IntTy.lit.lo ≤ (n : Int) + 1 ∧ (n : Int) + 1 < IntTy.lit.hi := by
    simp only [IntTy.lo, IntTy.hi]; omega
  have h2 : 0 ≤ (n : Int) + 1 ∧ (n : Int) + 1 < 128 := by omega
  simp [litV, arithL, litArith, arith, unify, mkInt, h1, h2, orPanic]

/-! ### The author map -/

def entA (e : Nat × Nat) : Val F × Val F := (u64 e.1, litV e.2)

/-- Set the count of `a`, adding it if absent. -/
def upsert (a k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(a, k)]
  | e :: m => if e.1 == a then (a, k) :: m else e :: upsert a k m

def countOf (m : List (Nat × Nat)) (a : Nat) : Nat := ((m.find? (·.1 == a)).map (·.2)).getD 0

theorem countOf_upsert (m : List (Nat × Nat)) (a k b : Nat) :
    countOf (upsert a k m) b = if a = b then k else countOf m b := by
  induction m with
  | nil => by_cases h : a = b <;> simp [upsert, countOf, h]
  | cons e m ih =>
    simp only [upsert]
    by_cases h1 : e.1 = a
    · by_cases h : a = b
      · simp [h1, countOf, h]
      · simp [h1, countOf, h]
    · by_cases h2 : e.1 = b
      · have : a ≠ b := fun e' => h1 (h2.trans e'.symm)
        simp [countOf, h2, this, Ne.symm this]
      · simp only [countOf] at ih ⊢
        simp [h1, h2, ih]

theorem lookupA (fm : FloatModel F) (m : List (Nat × Nat)) (a : Nat) :
    lookupKey fm (u64 a) (m.map entA) = (m.find? (·.1 == a)).map fun e => litV e.2 := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [List.map_cons, entA, lookupKey, eqTrue_u64, List.find?_cons]
    cases e.1 == a
    · simpa using ih
    · rfl

theorem setA (fm : FloatModel F) (m : List (Nat × Nat)) (a k : Nat) :
    setKey fm (u64 a) (litV k) (m.map entA) =
      if (m.find? (·.1 == a)).isSome then .some ((upsert a k m).map entA) else .none := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [List.map_cons, entA, setKey, eqTrue_u64, List.find?_cons, upsert]
    by_cases h : e.1 = a
    · simp [h, entA]
    · have h' : (e.1 == a) = false := by simpa using h
      simp only [h', Bool.false_eq_true, ite_false]
      rw [ih]
      split <;> simp [entA]

theorem upsert_none (m : List (Nat × Nat)) (a k : Nat) (h : m.find? (·.1 == a) = .none) :
    upsert a k m = m ++ [(a, k)] := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [List.find?_cons] at h
    cases h1 : e.1 == a
    · rw [h1] at h; simp [upsert, h1, ih h]
    · rw [h1] at h; simp at h

def oldA (m : List (Nat × Nat)) (a : Nat) : Val F :=
  optV litV ((m.find? (·.1 == a)).map (·.2))

@[rust high] theorem insertA (fm : FloatModel F) (pl) (m : List (Nat × Nat)) (a k : Nat) (s : Env F) :
    MM.insert fm pl (.map (m.map entA)) [.val (u64 a), .val (litV k)] s =
      .ok (.map ((upsert a k m).map entA), oldA m a) s := by
  simp only [MM.insert, lookupA, setA, oldA]
  cases h : m.find? (·.1 == a) with
  | none => simp [upsert_none m a k h, entA]
  | some e => simp

@[rust high] theorem getA (fm : FloatModel F) (m : List (Nat × Nat)) (a : Nat) (s : Env F) :
    M.get fm (.map (m.map entA)) [.val (u64 a)] s = .ok (oldA m a) s := by
  simp only [M.get, lookupA, oldA]
  cases m.find? (·.1 == a) <;> rfl

@[rust high] theorem getD_old (fm : FloatModel F) (m : List (Nat × Nat)) (a : Nat) (s : Env F) :
    M.unwrapOr fm (oldA m a) [.val (.int .lit 0)] s = .ok (litV (countOf m a)) s := by
  simp only [oldA, countOf]
  cases (m.find? (·.1 == a)).map (·.2) <;> rfl
@[rust] theorem rd_old (fm : FloatModel F) (m : List (Nat × Nat)) (a : Nat) (s : Env F) :
    rd fm s (oldA m a) = .some (oldA m a) := rd_optV fm s _ _

@[rust high] theorem keysA (fm : FloatModel F) (m : List (Nat × Nat)) (a : Nat) :
    keysOk fm (m.map ((fun x => x.1) ∘ entA)) (u64 a) = true := by
  have := keysOk_u64 fm (m.map (·.1)) a
  rwa [List.map_map] at this

/-! ### Counting -/

/-- Counts so far and posts seen per author. -/
def poolStep (authors : List Nat) (t : List (Option Nat) × List (Nat × Nat)) (i : Nat) :
    List (Option Nat) × List (Nat × Nat) :=
  let a := authors[i]?.getD 0
  (t.1.set i (.some (countOf t.2 a)), upsert a (countOf t.2 a + 1) t.2)

/-- For post `i`: how many posts of the same author come before it in `order`. -/
def rankIn (authors order : List Nat) (i : Nat) : Nat :=
  ((order.takeWhile (· != i)).filter fun j => authors[j]?.getD 0 == authors[i]?.getD 0).length

theorem pool_fold (authors l done : List Nat) (t : List (Option Nat) × List (Nat × Nat))
    (hn : (done ++ l).Nodup) (hl : t.1.length = authors.length)
    (h1 : ∀ a, countOf t.2 a = (done.filter fun j => authors[j]?.getD 0 == a).length)
    (h2 : ∀ i, i ∈ done → i < authors.length → t.1[i]? = .some (.some (rankIn authors (done ++ l) i))) :
    let r := l.foldl (poolStep authors) t
    r.1.length = authors.length ∧
      ∀ i, i ∈ done ++ l → i < authors.length → r.1[i]? = .some (.some (rankIn authors (done ++ l) i)) := by
  induction l generalizing done t with
  | nil => exact ⟨hl, by simpa using h2⟩
  | cons x l ih =>
    have hx : x ∉ done := by
      intro h
      exact (List.nodup_append.mp hn).2.2 x h x (by simp) rfl
    have ha : done ++ x :: l = (done ++ [x]) ++ l := by simp
    rw [List.foldl_cons, ha]
    rw [ha] at hn h2
    refine ih (done ++ [x]) (poolStep authors t x) hn (by simpa [poolStep] using hl) ?_ ?_
    · intro a
      simp only [poolStep, countOf_upsert, h1, List.filter_append, List.length_append]
      by_cases h : authors[x]?.getD 0 = a
      · subst h; simp
      · simp [h]
    · intro i hi hlt
      simp only [poolStep, List.getElem?_set, h1]
      by_cases h : x = i
      · subst h
        have ht : ((done ++ [x]) ++ l).takeWhile (· != x) = done := by
          rw [← ha, List.takeWhile_append_of_pos (by
            intro y hy; simpa using fun e : y = x => hx (e ▸ hy))]
          simp
        have hr : rankIn authors ((done ++ [x]) ++ l) x =
            (done.filter fun j => authors[j]?.getD 0 == authors[x]?.getD 0).length := by
          rw [rankIn, ht]
        rw [hr]
        simp [hl, hlt]
      · simp only [h, ite_false]
        refine h2 i ?_ hlt
        rcases List.mem_append.mp hi with hi | hi
        · exact hi
        · exact absurd (List.mem_singleton.mp hi).symm h

/-! ### `author_pool_counts` -/

/-- Descending by score, as `b.partial_cmp(a).unwrap_or(Equal)`. -/
def scoreCmp (fm : FloatModel F) (x y : Nat × F) : Ordering := (partialCmp fm y.2 x.2).getD .eq

/-- `sort_by` is specified only for a total preorder. This asks for one on **all** of
`F`, not only on the scores being sorted. `f64` has NaN, so no faithful model of it
satisfies this, even for a pool of finite scores (`SemanticsAudit.nan_breaks_order`).
Exact rationals do. `SortableOn` in `MachineBridge.lean` is the version for one pool. -/
structure Sortable (fm : FloatModel F) : Prop where
  swap : ∀ x y, scoreCmp fm y x = (scoreCmp fm x y).swap
  trans : ∀ x y z, (scoreCmp fm x y != .gt) = true → (scoreCmp fm y z != .gt) = true →
    (scoreCmp fm x z != .gt) = true

/-- Positions by descending score. Ties keep the input order. -/
def scoreOrder (fm : FloatModel F) (scores : List F) : List Nat :=
  (((scores.zipIdx.map fun x => (x.2, x.1)).mergeSort fun a b => scoreCmp fm a b != .gt)).map (·.1)

def pairS (x : Nat × F) : Val F := .tup [usz x.1, .flt x.2]

/-- A slot of `vec![0u32; n]`, or a count written to it. -/
def countV (o : Option Nat) : Val F := o.elim (.int .u32 0) litV

def poolEnv (authors : List Nat) (scores : List F) (ord : List (Nat × F))
    (t : List (Option Nat) × List (Nat × Nat)) : Env F :=
  [("author_counts", .map (t.2.map entA)), ("counts", .list (t.1.map countV)),
   ("indexed", .list (ord.map pairS)), ("ordering_scores", .list (scores.map .flt)),
   ("author_ids", .list (authors.map u64))]

def poolFn (fm : FloatModel F) := callFn { fm } "Self" authorPoolCounts

theorem order_perm (fm : FloatModel F) (scores : List F) :
    (scoreOrder fm scores).Perm (List.range scores.length) := by
  have h := (List.mergeSort_perm (scores.zipIdx.map fun x => (x.2, x.1))
    fun a b => scoreCmp fm a b != .gt).map (·.1)
  rw [List.map_map] at h
  have h2 : scores.zipIdx.map ((fun x : Nat × F => x.1) ∘ fun x => (x.2, x.1)) =
      List.range scores.length := by
    rw [List.range_eq_range', ← List.zipIdx_map_snd 0 scores]; rfl
  rwa [h2] at h

theorem author_total (authors order : List Nat) (hp : order.Perm (List.range authors.length))
    (a : Nat) : (order.filter fun j => authors[j]?.getD 0 == a).length = authors.count a := by
  have h : (List.range authors.length).map (fun j => authors[j]?.getD 0) = authors := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [h2]
  rw [(hp.filter _).length_eq, ← List.countP_eq_length_filter]
  conv => rhs; rw [← h, List.count, List.countP_map]
  rfl

/-- What holds before the posts `l` are visited. -/
def PoolInv (authors order : List Nat) (t : List (Option Nat) × List (Nat × Nat))
    (l : List (Nat × F)) : Prop :=
  t.1.length = authors.length ∧ ∃ done, done ++ l.map (·.1) = order ∧
    ∀ a, countOf t.2 a = (done.filter fun j => authors[j]?.getD 0 == a).length

theorem pool_eq (fm : FloatModel F) (hs : Sortable fm) (authors : List Nat) (scores : List F)
    (hl : scores.length = authors.length) (hn : ∀ a, authors.count a < 128) (s : Env F) :
    poolFn fm [.val (.list (authors.map u64)), .val (.list (scores.map .flt))] s =
      .ok (.list ((List.range authors.length).map fun i =>
        litV (rankIn authors (scoreOrder fm scores) i))) s := by
  have he : ((scores.map (Val.flt (F := F))).zipIdx.map fun x => Val.tup [usz x.2, x.1]) =
      (scores.zipIdx.map fun x => (x.2, x.1)).map pairS := by
    rw [List.zipIdx_map, List.map_map, List.map_map]; rfl
  simp [poolFn, rust, authorPoolCounts]
  rw [he, mapF_eq _ pairS id pairS]
  · simp only [Res.lazy, bind_ok, List.map_id]
    simp [rust, -List.map_map]
    rw [sortV_map pairS _ (scoreCmp fm) (by
      intro a b
      simp [cmpOf, rust, pairS, scoreCmp]
      cases partialCmp fm b.2 a.2 <;> simp [rust]) hs.swap hs.trans]
    generalize ho : (scores.zipIdx.map fun x => (x.2, x.1)).mergeSort _ = ord
    simp [rust, -List.map_map]
    simp only [show (usz authors.length : Val F) = .int .usize (authors.length : Int) from rfl]
    simp [rust, -List.map_map]
    have hp : (ord.map (·.1)).Perm (List.range authors.length) := by
      rw [← ho, ← hl]; exact order_perm fm scores
    have hm : scoreOrder fm scores = ord.map (·.1) := by rw [← ho]; rfl
    rw [show [("author_counts", Val.map []),
        ("counts", Val.list (List.replicate authors.length (Val.int IntTy.u32 0))),
        ("indexed", Val.list (ord.map pairS)), ("ordering_scores", Val.list (scores.map Val.flt)),
        ("author_ids", Val.list (authors.map u64))] =
        poolEnv authors scores ord (List.replicate authors.length .none, []) by
          simp [poolEnv, countV],
      forLoop_inv (st := poolEnv authors scores ord) (step := fun t x => poolStep authors t x.1)
        (Inv := PoolInv authors (ord.map (·.1)))]
    · have hf := pool_fold authors (ord.map (·.1)) [] (List.replicate authors.length .none, [])
        (by simpa using hp.nodup_iff.mpr List.nodup_range) (by simp) (by simp [countOf]) (by simp)
      rw [List.foldl_map] at hf
      generalize ord.foldl (fun t x => poolStep authors t x.1) _ = r at hf
      simp [rust, poolEnv, hm]
      apply List.ext_getElem (by simpa using hf.1)
      intro i h1 h2
      have hi : i < authors.length := by simpa using h2
      have h3 := hf.2 i (by simpa using hp.mem_iff.mpr (List.mem_range.mpr hi)) hi
      rw [List.nil_append] at h3
      rw [List.getElem_map, List.getElem_map, List.getElem_range,
        (List.getElem?_eq_some_iff.mp h3).2]
      rfl
    · intro t x l ⟨h1, done, h2, h3⟩
      have hx : x.1 < authors.length := by
        apply List.mem_range.mp; rw [← hp.mem_iff, ← h2]; simp
      have hc : countOf t.2 authors[x.1] + 1 < 128 := by
        have h4 := author_total authors _ hp authors[x.1]
        have h5 := hn authors[x.1]
        rw [← h2, List.filter_append, List.length_append, List.map_cons, List.filter_cons] at h4
        simp [hx] at h4
        rw [h3]; omega
      refine ⟨?_, by simpa [poolStep] using h1, done ++ [x.1], by simp [← h2], ?_⟩
      · simp [rust, poolEnv, pairS, hx, h1, poolStep, succ_litV _ _ _ hc, countV]
      · intro a
        simp only [poolStep, countOf_upsert, h3, List.filter_append, List.length_append]
        by_cases h : authors[x.1]?.getD 0 = a
        · subst h; simp
        · simp [h]
    · exact ⟨by simp, [], by simp, by simp [countOf]⟩
  · intro x _; simp [rust, pairS]

/-- Exact scores are totally ordered, so the sort is specified for them. -/
theorem rat_sortable : Sortable rat := by
  have h : ∀ x y : Nat × Rat, scoreCmp rat x y =
      if y.2 < x.2 then .lt else if x.2 < y.2 then .gt else .eq := by
    intro x y
    simp only [scoreCmp, partialCmp, rat]
    by_cases h1 : x.2 ≤ y.2 <;> by_cases h2 : y.2 ≤ x.2 <;>
      simp [h1, h2] <;> grind
  constructor
  · intro x y; rw [h, h]; split <;> split <;> grind [Ordering.swap]
  · intro x y z; rw [h, h, h]; intro h1 h2; grind

/-! ### `post_fusion_multipliers` -/

/-- `QueryScoringContext`. The last two fields are not read here. -/
def ctxV (o : F) (a b : Val F) : Val F := .struct "QueryScoringContext"
  [("effective_oon_weight", .flt o), ("oon_factors", a), ("in_network_factors", b)]

def mulV (d o : F) : Val F :=
  .struct "PostFusionMultiplier" [("author_diversity", .flt d), ("oon", .flt o)]

def diversityFn (fm : FloatModel F) := callFn { fm } "Self" diversityMultiplier
def oonFn (fm : FloatModel F) := callFn { fm } "Self" oonApplies

/-- The three functions it calls are the parsed ones. -/
def multipliersFn (fm : FloatModel F) := callFn { fm, fns := [("author_pool_counts", poolFn fm),
  ("diversity_multiplier", diversityFn fm), ("oon_applies", oonFn fm)] } "Self"
  postFusionMultipliers

/-- What `diversity_multiplier` returns for the `k`th further post. -/
def diversityF (fm : FloatModel F) (w : Weights F) (k : Nat) : F :=
  fm.add (fm.mul (fm.sub (fm.lit 10 1) w.author_diversity_floor)
    (fm.powf w.author_diversity_decay (fm.ofInt k))) w.author_diversity_floor

/-- Every multiplier pairs the diversity of the post's rank within its author
with the network weight. `hn` bounds the posts by one author, see `litV`. -/
theorem multipliers_eq (fm : FloatModel F) (hs : Sortable fm) (w : Weights F) (o : F) (a b : Val F)
    (cs : List (Inputs F)) (scores : List F) (hl : scores.length = cs.length)
    (hn : ∀ a, (cs.map (·.author_id)).count a < 128) (he : w.enable_author_diversity = true) (s : Env F) :
    multipliersFn fm [.val w.enc, .val (ctxV o a b), .val (.list (cs.map Inputs.enc)),
      .val (.list (scores.map .flt))] s =
      .ok (.list (cs.zipIdx.map fun x =>
        mulV (diversityF fm w (rankIn (cs.map (·.author_id)) (scoreOrder fm scores) x.2))
          (if oonSpec w x.1 then o else fm.lit 10 1))) s := by
  have ho : ∀ c s, oonFn fm [.val w.enc, .val c.enc] s = .ok (.bool (oonSpec w c)) s :=
    oon_eq fm w
  have hd : ∀ d f e s, diversityFn fm [.val (.flt d), .val (.flt f), .val (.flt e)] s = _ :=
    diversity_eq fm
  have hp := fun s => pool_eq fm hs (cs.map (·.author_id)) scores (by simpa using hl) hn s
  simp [multipliersFn, rust, postFusionMultipliers, ctxV, he, boolV]
  rw [mapF_eq _ Inputs.enc (·.author_id) u64]
  · simp only [Res.lazy, bind_ok]
    generalize hr : rankIn (cs.map (·.author_id)) (scoreOrder fm scores) = r at hp ⊢
    have hm : (List.range (cs.map (·.author_id)).length).map (fun i => (litV (r i) : Val F)) =
        ((List.range cs.length).map r).map litV := by simp
    rw [hm] at hp
    simp [rust, hp, -List.map_map]
    rw [mapF_eq _ litV (diversityF fm w) .flt]
    · simp only [Res.lazy, bind_ok]
      simp [rust, -List.map_map]
      rw [zip_enc, mapF_eq _ (fun x : Inputs F × F => Val.tup [x.1.enc, .flt x.2])
        (fun x => (x.2, if oonSpec w x.1 then o else fm.lit 10 1)) (fun x => mulV x.1 x.2)]
      · simp only [Res.lazy, bind_ok]
        simp [rust, -List.map_map]
        apply List.ext_getElem (by simp)
        intro i _ _
        simp
      · intro x _
        simp [rust, ho, mulV]
    · intro k _
      simp [rust, litV, hd, diversityF]
  · intro c _; simp [rust]

theorem diversityF_rat (k : Nat) : diversityF rat (defaults rat) k = ForYou.diversity k := by
  have h := diversity_source k
  rw [run, List.map_cons, List.map_cons, List.map_cons, List.map_nil, diversity_eq] at h
  simpa [diversityF] using h

/-- With the published parameters in exact arithmetic: each post gets the
`ForYou` diversity factor for its rank within its author, and the network weight. -/
theorem multipliers_source (o : Rat) (a b : Val Rat) (cs : List (Inputs Rat)) (scores : List Rat)
    (hl : scores.length = cs.length) (hn : ∀ a, (cs.map (·.author_id)).count a < 128)
    (s : Env Rat) :
    multipliersFn rat [.val (defaults rat).enc, .val (ctxV o a b),
      .val (.list (cs.map Inputs.enc)), .val (.list (scores.map .flt))] s =
      .ok (.list (cs.zipIdx.map fun x =>
        mulV (ForYou.diversity (rankIn (cs.map (·.author_id)) (scoreOrder rat scores) x.2))
          (if oonSpec (defaults rat) x.1 then o else 1))) s := by
  have hd := diversityF_rat
  have h1 : rat.lit 10 1 = 1 := by decide +kernel
  rw [multipliers_eq rat rat_sortable _ o a b cs scores hl hn rfl]
  simp only [hd, h1]

end Bridge
