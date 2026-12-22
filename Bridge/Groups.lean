import Pipeline

/-! Grouping and quota arithmetic of the fair-share filter, on Lean lists. -/
namespace Bridge.Fair
variable {κ α : Type} [BEq κ] [LawfulBEq κ]

/-- `group_by_served_type`: a key seen before extends its group, a new key opens one. -/
def grow (t : List κ × List (List Nat)) (x : κ × Nat) : List κ × List (List Nat) :=
  match t.1.findIdx? (· == x.1) with
  | .some g => (t.1, t.2.set g (t.2[g]?.getD [] ++ [x.2]))
  | .none => (t.1 ++ [x.1], t.2 ++ [[x.2]])

/-- Positions of `k` in a list of numbered keys. -/
def spots (l : List (κ × Nat)) (k : κ) : List Nat := (l.filter (·.1 == k)).map (·.2)

/-- Keys in first-encounter order. -/
def firsts : List κ → List κ → List κ
  | ks, [] => ks
  | ks, x :: xs => firsts (if ks.contains x then ks else ks ++ [x]) xs

theorem findIdx?_key (ks : List κ) (k : κ) (g : Nat) (h : ks.findIdx? (· == k) = .some g) :
    ks[g]? = .some k := by
  have ⟨h1, h2, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [List.getElem?_eq_getElem h1, eq_of_beq h2]

theorem grow_inv (l : List (κ × Nat)) (ks : List κ) (done : List (κ × Nat)) (hn : ks.Nodup)
    (hd : ∀ x ∈ done, x.1 ∈ ks) :
    l.foldl grow (ks, ks.map (spots done)) =
      (firsts ks (l.map (·.1)), (firsts ks (l.map (·.1))).map (spots (done ++ l))) := by
  induction l generalizing ks done with
  | nil => simp [firsts]
  | cons x l ih =>
    simp only [List.foldl_cons, grow, List.map_cons, firsts]
    have key := ih (done := done ++ [x])
    rw [List.append_assoc, List.singleton_append] at key
    cases h : ks.findIdx? (· == x.1) with
    | none =>
      have hx : x.1 ∉ ks := fun hx => by simpa using List.findIdx?_eq_none_iff.mp h _ hx
      have hc : ks.contains x.1 = false := by simpa using hx
      simp only [hc, Bool.false_eq_true, ite_false]
      rw [← key]
      · congr 2
        rw [List.map_append]
        congr 1
        · refine List.map_congr_left fun k hk => ?_
          have : x.1 ≠ k := fun e => hx (e ▸ hk)
          simp [spots, this]
        · have : done.filter (·.1 == x.1) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy; simp only [beq_iff_eq]; intro e; exact hx (e ▸ hd y hy)
          simp [spots, this]
      · rw [List.nodup_append]
        refine ⟨hn, by simp, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]; intro e; exact hx (e ▸ ha)
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ (hd y hy)
        · rw [List.mem_singleton.mp hy]; simp
    | some g =>
      have hg := findIdx?_key ks x.1 g h
      have hx : x.1 ∈ ks := List.mem_of_getElem? hg
      have hc : ks.contains x.1 = true := by simpa using hx
      simp only [hc, ite_true]
      rw [← key ks hn]
      · congr 2
        refine List.ext_getElem? fun i => ?_
        rw [List.getElem?_set, List.getElem?_map, List.getElem?_map, hg]
        have hl : g < ks.length := (List.getElem?_eq_some_iff.mp hg).1
        by_cases hi : g = i
        · subst hi
          have he : ks[g] = x.1 := by
            rw [List.getElem?_eq_getElem hl] at hg; exact Option.some.inj hg
          simp [hl, he, spots]
        · simp only [hi, ite_false, List.getElem?_map]
          cases hk : ks[i]? with
          | none => rfl
          | some k =>
            have : x.1 ≠ k := by
              rintro rfl
              have hi' := (List.getElem?_eq_some_iff.mp hk).1
              exact hi ((List.Nodup.getElem?_inj hl hn).mp (hg.trans hk.symm))
            simp [spots, this]
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hd y hy
        · rw [List.mem_singleton.mp hy]; exact hx

/-- An element is among the first `c` that satisfy `p` iff fewer than `c` come before it. -/
theorem mem_take_filter {β : Type} [BEq β] [LawfulBEq β] (p : β → Bool) (l : List β)
    (hn : l.Nodup) (c : Nat) (j : β) :
    j ∈ (l.filter p).take c ↔
      j ∈ l ∧ p j = true ∧ ((l.takeWhile (· != j)).filter p).length < c := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hn
    by_cases hj : j = x
    · subst hj
      cases hp : p j with
      | true => cases c <;> simp [hp]
      | false =>
        simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, ih hn.2]
        simp
    · have hj' : (x != j) = true := by simpa using fun e => hj (Eq.symm e)
      cases hp : p x with
      | true =>
        cases c with
        | zero => simp
        | succ c =>
          simp [hp, ih hn.2, hj, hj']
      | false => simp [hp, ih hn.2, hj, hj']

theorem firsts_eraseDups (ks l : List κ) :
    firsts ks l = ks ++ (l.filter fun x => !ks.contains x).eraseDups := by
  induction l generalizing ks with
  | nil => simp [firsts]
  | cons x l ih =>
    rw [firsts, ih, List.filter_cons]
    cases h : ks.contains x with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.append_assoc,
        List.singleton_append, List.eraseDups_cons, List.filter_filter]
      congr 3
      refine List.filter_congr fun y _ => ?_
      by_cases hy : y = x <;> simp [hy]

theorem firsts_nodup (ks l : List κ) (h : ks.Nodup) : (firsts ks l).Nodup := by
  induction l generalizing ks with
  | nil => exact h
  | cons x l ih =>
    rw [firsts]
    split
    · exact ih _ h
    · next hx =>
      refine ih _ (List.nodup_append.mpr ⟨h, by simp, fun a ha b hb => ?_⟩)
      rw [List.mem_singleton.mp hb]; intro e; exact hx (by simpa using e ▸ ha)

/-! ### The selection mask -/

/-- `selected[index] = true` for the first `p.2` members of each group `p.1`. -/
def marks (ps : List (List Nat × Nat)) (sel : List Bool) : List Bool :=
  ps.foldl (fun s p => (p.1.take p.2).foldl (fun s i => s.set i true) s) sel

theorem set_fold (is : List Nat) (sel : List Bool) (j : Nat) :
    (is.foldl (fun s i => s.set i true) sel)[j]? = sel[j]?.map (· || is.contains j) := by
  induction is generalizing sel with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, List.getElem?_set, List.contains_cons]
    by_cases h : i = j
    · subst h
      by_cases hl : i < sel.length <;> simp [hl]
    · have : (j == i) = false := by simpa using fun e => h (Eq.symm e)
      simp [h, this]

theorem marks_get (ps : List (List Nat × Nat)) (sel : List Bool) (j : Nat) :
    (marks ps sel)[j]? = sel[j]?.map (· || ps.any fun p => (p.1.take p.2).contains j) := by
  induction ps generalizing sel with
  | nil => simp [marks]
  | cons p ps ih =>
    rw [marks, List.foldl_cons, ← marks, ih, set_fold, Option.map_map]
    simp [Function.comp_def, Bool.or_assoc]

/-- Post `j` with key `k` stays if fewer earlier posts share `k` than `keep` allows. -/
def quotaMask (keep : List Nat) (l : List κ) : List Bool :=
  l.zipIdx.map fun x => decide ((l.take x.2).count x.1 < keep[l.eraseDups.idxOf x.1]?.getD 0)

theorem takeWhile_at {β : Type} [BEq β] [LawfulBEq β] (l : List β) (hn : l.Nodup) (j : Nat)
    (x : β) (h : l[j]? = .some x) : l.takeWhile (· != x) = l.take j := by
  induction l generalizing j with
  | nil => simp at h
  | cons y l ih =>
    rw [List.nodup_cons] at hn
    cases j with
    | zero => simp at h; simp [h]
    | succ j =>
      simp at h
      have : y ≠ x := fun e => hn.1 (e ▸ List.mem_of_getElem? h)
      simp [this, ih hn.2 j h]

theorem zipIdx_nodup {β : Type} (l : List β) (n : Nat) : (l.zipIdx n).Nodup := by
  have : ((l.zipIdx n).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  exact List.Pairwise.of_map _ (fun a b h e => h (congrArg _ e)) this

theorem mem_spots (l : List κ) (j c : Nat) (k k' : κ) (hj : l[j]? = .some k) :
    j ∈ (spots l.zipIdx k').take c ↔ k' = k ∧ (l.take j).count k < c := by
  have hz : l.zipIdx[j]? = .some (k, j) := by simp [List.getElem?_zipIdx, hj]
  have hm : j ∈ (spots l.zipIdx k').take c ↔ (k, j) ∈ (l.zipIdx.filter (·.1 == k')).take c := by
    rw [spots, ← List.map_take, List.mem_map]
    constructor
    · rintro ⟨⟨a, i⟩, h, rfl⟩
      have h1 := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp (List.mem_of_mem_take h)).1
      simp only at h1
      rw [hj] at h1
      rwa [Option.some.inj h1]
    · exact fun h => ⟨_, h, rfl⟩
  rw [hm, mem_take_filter _ _ (zipIdx_nodup l 0), takeWhile_at _ (zipIdx_nodup l 0) j _ hz]
  have hc : ((l.zipIdx.take j).filter (·.1 == k)).length = (l.take j).count k := by
    have := congrArg (List.take j) (List.zipIdx_map_fst 0 l)
    rw [← this, ← List.map_take, List.count, List.countP_map, List.countP_eq_length_filter]
    rfl
  constructor
  · rintro ⟨_, h1, h2⟩
    have h1 : k = k' := eq_of_beq h1
    subst h1
    exact ⟨rfl, hc ▸ h2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨List.mem_of_getElem? hz, beq_self_eq_true _, hc ▸ h⟩

theorem marks_mask (l : List κ) (keep : List Nat) (hk : keep.length = l.eraseDups.length) :
    marks ((l.eraseDups.map (spots l.zipIdx)).zip keep) (List.replicate l.length false) =
      quotaMask keep l := by
  have hK : l.eraseDups.Nodup := by
    have := firsts_nodup [] l (by simp)
    rwa [firsts_eraseDups, List.nil_append, List.filter_eq_self.mpr (by simp)] at this
  refine List.ext_getElem? fun j => ?_
  rw [marks_get, quotaMask, List.getElem?_map, List.getElem?_zipIdx]
  cases hj : l[j]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp hj
    simp [Nat.not_lt.mpr this]
  | some k =>
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.getElem?_replicate, hl, ite_true, Option.map_some, Bool.false_or, Nat.zero_add,
      Option.some.injEq]
    have hkK : k ∈ l.eraseDups := List.mem_eraseDups.mpr (List.mem_of_getElem? hj)
    have ht := List.idxOf_lt_length_iff.mpr hkK
    have hKt : l.eraseDups[l.eraseDups.idxOf k]? = .some k := by
      rw [List.getElem?_eq_getElem ht, List.getElem_idxOf]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    simp only [List.contains_iff_mem]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      rw [List.getElem?_zip_eq_some, List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨⟨k', hk', e⟩, hc⟩ := hi
      rw [← e] at h
      obtain ⟨rfl, h⟩ := (mem_spots l j _ k k' hj).mp h
      have hi' := (List.getElem?_eq_some_iff.mp hk').1
      rw [← (List.Nodup.getElem?_inj hi' hK).mp (hk'.trans hKt.symm), hc]
      exact h
    · intro h
      have hx : l.eraseDups.idxOf k < keep.length := hk ▸ ht
      rw [List.getElem?_eq_getElem hx, Option.getD_some] at h
      refine ⟨(spots l.zipIdx k, keep[l.eraseDups.idxOf k]), ?_, (mem_spots l j _ k k hj).mpr ⟨rfl, h⟩⟩
      refine List.mem_iff_getElem?.mpr ⟨l.eraseDups.idxOf k, ?_⟩
      rw [List.getElem?_zip_eq_some]
      exact ⟨by rw [List.getElem?_map, hKt]; rfl, List.getElem?_eq_getElem hx⟩

/-- Sizes of the groups. -/
def demand (l : List κ) : List Nat := l.eraseDups.map fun k => l.count k

omit [LawfulBEq κ] in
theorem spots_length (l : List κ) (k : κ) : (spots l.zipIdx k).length = l.count k := by
  have := List.zipIdx_map_fst 0 l
  conv => rhs; rw [← this]
  rw [spots, List.length_map, List.count, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem allocate_length (ds : List Nat) (b : Nat) : (ForYou.allocate ds b).length = ds.length := by
  simp only [ForYou.allocate]
  split <;> simp

/-- The fair-share filter on a list: which elements it keeps. -/
def quota (key : α → κ) (b : Nat) (xs : List α) : List Bool :=
  quotaMask (ForYou.allocate (demand (xs.map key)) b) (xs.map key)

omit [LawfulBEq κ] in
theorem quotaMask_get (keep : List Nat) (l : List κ) (j : Nat) (k : κ) (h : l[j]? = .some k) :
    (quotaMask keep l)[j]? =
      .some (decide ((l.take j).count k < keep[l.eraseDups.idxOf k]?.getD 0)) := by
  simp [quotaMask, List.getElem?_zipIdx, h]

omit [LawfulBEq κ] in
theorem quota_length (key : α → κ) (b : Nat) (xs : List α) : (quota key b xs).length = xs.length := by
  simp [quota, quotaMask]

theorem demand_sum (l ks : List κ) (hn : ks.Nodup) (h : ∀ x ∈ l, x ∈ ks) :
    (ks.map fun k => l.count k).sum = l.length := by
  have one : ∀ (ks : List κ) (x : κ), (ks.map fun k => if x == k then 1 else 0).sum = ks.count x := by
    intro ks x
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases hk : x = k
      · subst hk; simp [Nat.add_comm]
      · have : (k == x) = false := by simpa using fun e => hk (Eq.symm e)
        simp [hk, this]
  have add : ∀ (ks : List κ) (f g : κ → Nat),
      (ks.map fun k => f k + g k).sum = (ks.map f).sum + (ks.map g).sum := by
    intro ks f g
    induction ks with
    | nil => rfl
    | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction l with
  | nil =>
    have : ∀ ks : List κ, (ks.map fun _ => 0).sum = 0 := by
      intro ks; induction ks with
      | nil => rfl
      | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih]
    simpa using this ks
  | cons x l ih =>
    simp only [List.count_cons, add, one, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
      List.length_cons]
    rw [List.Nodup.count hn]
    simp [h x (by simp)]

theorem demand_total (l : List κ) : (demand l).sum = l.length :=
  demand_sum l _ (by
    have := firsts_nodup [] l (by simp)
    rwa [firsts_eraseDups, List.nil_append, List.filter_eq_self.mpr (by simp)] at this)
    fun _ hx => List.mem_eraseDups.mpr hx

theorem zip_filter (xs : List α) (P : α → Bool) :
    ((xs.zip (xs.map P)).filter (·.2)).map (·.1) = xs.filter P := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : P x <;> simp [h, ih]

theorem takeWhile_key {β : Type} [BEq β] [LawfulBEq β] (f : α → β) (xs : List α)
    (hn : (xs.map f).Nodup) (j : Nat) (x : α) (h : xs[j]? = .some x) :
    xs.takeWhile (fun y => f y != f x) = xs.take j := by
  induction xs generalizing j with
  | nil => simp at h
  | cons y xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    cases j with
    | zero => simp at h; simp [h]
    | succ j =>
      simp at h
      have : f y ≠ f x := fun e => hn.1 (e ▸ List.mem_map_of_mem (List.mem_of_getElem? h))
      simp [this, ih hn.2 j h]

/-- `ForYou.quotas` is this filter when post identifiers are distinct. -/
theorem quotas_eq (xs : List ForYou.Item) (b : Nat) (hn : (xs.map (·.post.id)).Nodup) :
    ForYou.quotas xs b =
      ((xs.zip (quota ForYou.Item.source b xs)).filter (·.2)).map (·.1) := by
  have hc : ∀ (ys : List ForYou.Item) k,
      (ys.filter (·.source == k)).length = (ys.map ForYou.Item.source).count k := by
    intro ys k
    rw [List.count, List.countP_map, List.countP_eq_length_filter]; rfl
  rw [ForYou.quotas, ← zip_filter]
  congr 3
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map]
  cases hx : xs[j]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp hx
    rw [List.getElem?_eq_none_iff.mpr (by rw [quota_length]; exact this)]; rfl
  | some x =>
    rw [quota, quotaMask_get _ _ j x.source (by simp [hx]), Option.map_some]
    simp only [hc, demand, takeWhile_key (·.post.id) xs hn j x hx, List.map_take, List.idxOf]
    rfl

/-! Renaming the keys changes nothing, so any encoding of a served type will do. -/

section
variable {κ' : Type} [BEq κ'] [LawfulBEq κ'] (e : κ → κ') (he : ∀ a b, e a = e b → a = b)
include he

theorem beq_rename (a b : κ) : (e a == e b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨he a b, congrArg e⟩

theorem count_rename (l : List κ) (k : κ) : (l.map e).count (e k) = l.count k := by
  rw [List.count, List.countP_map]
  exact List.countP_congr fun x _ => by simp [beq_rename e he]

theorem firsts_rename (ks l : List κ) : firsts (ks.map e) (l.map e) = (firsts ks l).map e := by
  induction l generalizing ks with
  | nil => rfl
  | cons x l ih =>
    have : (ks.map e).contains (e x) = ks.contains x := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
      exact ⟨fun ⟨a, h, h'⟩ => he a x h' ▸ h, fun h => ⟨x, h, rfl⟩⟩
    simp only [List.map_cons, firsts, this]
    rw [← ih]
    split <;> simp

theorem eraseDups_rename (l : List κ) : (l.map e).eraseDups = l.eraseDups.map e := by
  have h := firsts_rename e he [] l
  rwa [List.map_nil, firsts_eraseDups, firsts_eraseDups, List.nil_append, List.nil_append,
    List.filter_eq_self.mpr (by simp), List.filter_eq_self.mpr (by simp)] at h

theorem quota_rename (key : α → κ) (b : Nat) (xs : List α) :
    quota (fun x => e (key x)) b xs = quota key b xs := by
  have hm : xs.map (fun x => e (key x)) = (xs.map key).map e := by simp
  have hd : demand ((xs.map key).map e) = demand (xs.map key) := by
    rw [demand, demand, eraseDups_rename e he, List.map_map]
    exact List.map_congr_left fun k _ => count_rename e he _ k
  have hi : ∀ (l : List κ) k, (l.map e).idxOf (e k) = l.idxOf k := by
    intro l k
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.idxOf_cons, beq_rename e he, ih]
  simp only [quota, hm, hd, quotaMask]
  rw [List.zipIdx_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, Prod.map, id, ← List.map_take, count_rename e he,
    eraseDups_rename e he, hi]
end

omit [LawfulBEq κ] in
theorem quota_map {β : Type} (f : α → β) (key : β → κ) (b : Nat) (xs : List α) :
    quota key b (xs.map f) = quota (fun x => key (f x)) b xs := by
  simp only [quota, List.map_map]; rfl

end Bridge.Fair
