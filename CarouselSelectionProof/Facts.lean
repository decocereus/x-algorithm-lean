import CarouselSelectionProof.Select

/-!
What `choose` guarantees, for any posts, any scores and any arithmetic. By `select_run` the parsed `select_videos` returns `choose`, so each fact holds for its result.
-/
namespace CarouselSelectionProof
open Bridge SelectorProof
open LateSelectionProof (Late)
open TopKProof (TotalLaws)
variable {F : Type}

theorem used_iff {α : Type} [DecidableEq α] (xs : List α) (k : α) : used xs k = true ↔ k ∈ xs := by
  unfold used
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩
    exact of_decide_eq_true e ▸ hx
  · exact fun h => ⟨k, h, decide_eq_true rfl⟩
theorem unused {α : Type} [DecidableEq α] {xs : List α} {k : α} (h : used xs k = false) : k ∉ xs := by
  intro m
  rw [(used_iff xs k).mpr m] at h
  cases h

section
variable (fm : FloatModel F) (root : F → F) (g : Rule F) (above : List (Late F))

/-! ## What the loop does -/

theorem addClip_cases (ks : List (Clip F)) (v : Clip F) : (ks.length = most ∧ addClip fm root g above ks v = ks) ∨
    (clash fm root g above ks v = true ∧ addClip fm root g above ks v = ks) ∨
    (ks.length ≠ most ∧ clash fm root g above ks v = false ∧ addClip fm root g above ks v = ks ++ [v]) := by
  unfold addClip
  by_cases h0 : ks.length = most
  · exact .inl ⟨h0, ite_eq_left h0⟩
  · rw [ite_eq_right h0]
    cases h1 : clash fm root g above ks v with
    | true => exact .inr (.inl ⟨rfl, rfl⟩)
    | false => exact .inr (.inr ⟨h0, rfl, rfl⟩)

/-- The loop only appends, and only videos of its list, in their order. -/
theorem grows (vs ks : List (Clip F)) : ∃ us, vs.foldl (addClip fm root g above) ks = ks ++ us ∧ us.Sublist vs := by
  induction vs generalizing ks with
  | nil => exact ⟨[], (List.append_nil _).symm, .slnil⟩
  | cons v vs ih =>
    rw [List.foldl_cons]
    rcases addClip_cases fm root g above ks v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩
    · obtain ⟨us, h1, h2⟩ := ih ks
      exact ⟨us, by rw [e, h1], h2.cons v⟩
    · obtain ⟨us, h1, h2⟩ := ih ks
      exact ⟨us, by rw [e, h1], h2.cons v⟩
    · obtain ⟨us, h1, h2⟩ := ih (ks ++ [v])
      exact ⟨v :: us, by rw [e, h1, List.append_assoc]; rfl, h2.cons_cons v⟩

theorem distinct_sublist (vs : List (Clip F)) : (distinct fm root g above vs).Sublist vs := by
  obtain ⟨us, h1, h2⟩ := grows fm root g above vs []
  unfold distinct
  rw [h1]
  exact h2

theorem at_most (vs ks : List (Clip F)) (h : ks.length ≤ most) : (vs.foldl (addClip fm root g above) ks).length ≤ most := by
  induction vs generalizing ks with
  | nil => exact h
  | cons v vs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    rcases addClip_cases fm root g above ks v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨n, _, e⟩
    · rw [e]; exact h
    · rw [e]; exact h
    · rw [e, List.length_append, List.length_singleton]; omega

/-- No video clashes with the feed above and those kept before it. -/
def Clear (ks : List (Clip F)) : Prop := ∀ a v b, ks = a ++ v :: b → clash fm root g above a v = false

theorem clear_nil : Clear fm root g above [] := by
  intro a v b e
  have := congrArg List.length e
  simp at this
theorem clear_snoc {ks : List (Clip F)} (h : Clear fm root g above ks) {u : Clip F} (hu : clash fm root g above ks u = false) : Clear fm root g above (ks ++ [u]) := by
  intro a v b e
  rcases List.eq_nil_or_concat b with e1 | ⟨b', w, e1⟩
  · subst e1
    obtain ⟨e2, e3⟩ := List.append_singleton_inj.mp e
    rw [← e2, ← e3]
    exact hu
  · rw [List.concat_eq_append] at e1
    subst e1
    have e2 : ks ++ [u] = (a ++ v :: b') ++ [w] := by rw [e]; simp
    exact h a v b' (List.append_singleton_inj.mp e2).1
theorem clear_fold (vs ks : List (Clip F)) (h : Clear fm root g above ks) : Clear fm root g above (vs.foldl (addClip fm root g above) ks) := by
  induction vs generalizing ks with
  | nil => exact h
  | cons v vs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    rcases addClip_cases fm root g above ks v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, n, e⟩
    · rw [e]; exact h
    · rw [e]; exact h
    · rw [e]; exact clear_snoc fm root g above h n

/-- **Nothing is left out without a reason.** A video that is not kept came after five others, or clashes with the feed above and those kept before it. -/
theorem left_out (vs ks : List (Clip F)) (v : Clip F) (hv : v ∈ vs) : v ∈ vs.foldl (addClip fm root g above) ks ∨ (vs.foldl (addClip fm root g above) ks).length = most ∨
    ∃ a b, vs.foldl (addClip fm root g above) ks = a ++ b ∧ clash fm root g above a v = true := by
  induction vs generalizing ks with
  | nil => cases hv
  | cons u us ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with e | hv
    · subst e
      rcases addClip_cases fm root g above ks v with ⟨n, e⟩ | ⟨c, e⟩ | ⟨_, _, e⟩
      · rw [e, full_stays fm root g above ks n]
        exact .inr (.inl n)
      · obtain ⟨xs, h1, _⟩ := grows fm root g above us ks
        rw [e]
        exact .inr (.inr ⟨ks, xs, h1, c⟩)
      · obtain ⟨xs, h1, _⟩ := grows fm root g above us (ks ++ [v])
        rw [e, h1]
        exact .inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)))))
    · exact ih _ hv

/-! ## Two videos that may stand together -/

/-- The videos `u` and then `v` differ in all that is compared. -/
structure Apart (u v : Clip F) : Prop where
  media : ∀ m, u.post.facts.media = some m → v.post.facts.media ≠ some m
  hash : ∀ h ∈ u.post.md5s, h ∉ v.post.md5s
  /-- The author of a repost is the author of the reposted post. -/
  author : g.byAuthor = true → u.author ≠ v.author
  code : ∀ k, u.code g.levels = some k → v.code g.levels ≠ some k
  vector : ∀ t a b, g.threshold = some t → u.vector (some t) = some a → v.vector (some t) = some b → fm.le t (cosine fm root a b) = false
/-- `v` has no media id and no hash of a post in the feed above. -/
structure Fresh (p : Late F) (v : Clip F) : Prop where
  media : ∀ m, p.facts.media = some m → v.post.facts.media ≠ some m
  hash : ∀ h ∈ p.md5s, h ∉ v.post.md5s

theorem clash_parts {ks : List (Clip F)} {v : Clip F} (h : clash fm root g above ks v = false) :
    (∀ m, v.post.facts.media = some m → m ∉ mediaOf above ks) ∧ (∀ x ∈ v.post.md5s, x ∉ hashesOf above ks) ∧ (g.byAuthor = true → v.author ∉ ks.map Clip.author) ∧
      (∀ k, v.code g.levels = some k → k ∉ ks.filterMap (Clip.code g.levels)) ∧
      close fm root g.threshold (ks.filterMap (Clip.vector g.threshold)) (v.vector g.threshold) = false := by
  unfold clash at h
  obtain ⟨h, h5⟩ := Bool.or_eq_false_iff.mp h
  obtain ⟨h, h4⟩ := Bool.or_eq_false_iff.mp h
  obtain ⟨h, h3⟩ := Bool.or_eq_false_iff.mp h
  unfold copied at h
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
  refine ⟨?_, ?_, ?_, ?_, h5⟩
  · intro m e
    rw [e] at h1
    exact unused (show used (mediaOf above ks) m = false from h1)
  · intro x hx
    exact unused (Bool.eq_false_iff.mpr (List.any_eq_false.mp h2 x hx))
  · intro on
    unfold authored at h3
    rw [on, Bool.true_and] at h3
    exact unused h3
  · intro k e
    unfold coded at h4
    rw [e] at h4
    exact unused (show used (ks.filterMap (Clip.code g.levels)) k = false from h4)

theorem clash_apart {ks : List (Clip F)} {v : Clip F} (h : clash fm root g above ks v = false) {u : Clip F} (hu : u ∈ ks) : Apart fm root g u v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := clash_parts fm root g above h
  constructor
  · exact fun m e1 e2 => h1 m e2 (List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨u, hu, e1⟩)))
  · exact fun x e1 e2 => h2 x e2 (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨u, hu, e1⟩)))
  · exact fun on e => h3 on (List.mem_map.mpr ⟨u, hu, e⟩)
  · exact fun k e1 e2 => h4 k e2 (List.mem_filterMap.mpr ⟨u, hu, e1⟩)
  · intro t a b et ea eb
    rw [et, eb] at h5
    have h5 : ((ks.filterMap (Clip.vector (some t))).any fun k => fm.le t (cosine fm root k b)) = false := h5
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h5 a (List.mem_filterMap.mpr ⟨u, hu, ea⟩))
theorem clash_fresh {ks : List (Clip F)} {v : Clip F} (h : clash fm root g above ks v = false) {p : Late F} (hp : p ∈ above) : Fresh p v := by
  obtain ⟨h1, h2, _⟩ := clash_parts fm root g above h
  constructor
  · exact fun m e1 e2 => h1 m e2 (List.mem_append.mpr (.inl (List.mem_filterMap.mpr ⟨p, hp, e1⟩)))
  · exact fun x e1 e2 => h2 x e2 (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, hp, e1⟩)))

theorem clear_pairs {ks : List (Clip F)} (h : Clear fm root g above ks) : ks.Pairwise (Apart fm root g) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  have e : ks = ks.take j ++ ks[j] :: ks.drop (j + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
  refine clash_apart fm root g above (h _ _ _ e) (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, ?_⟩)
  exact List.getElem_take

/-! ## The result -/

variable (score : Late F → F) (pool : List (Clip F))

theorem choose_cases : (choose fm root g above score pool = [] ∧ (distinct fm root g above (ranked fm score pool)).length < least) ∨
    (choose fm root g above score pool = distinct fm root g above (ranked fm score pool) ∧ least ≤ (distinct fm root g above (ranked fm score pool)).length) := by
  by_cases h : (distinct fm root g above (ranked fm score pool)).length < least
  · exact .inl ⟨ite_eq_left h, h⟩
  · exact .inr ⟨ite_eq_right h, Nat.le_of_not_lt h⟩

/-- **The order.** The carousel is the ranked list with some videos left out. -/
theorem choose_sublist : (choose fm root g above score pool).Sublist (ranked fm score pool) := by
  rcases choose_cases fm root g above score pool with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact List.nil_sublist _
  · exact distinct_sublist fm root g above _

/-- **Who can be in it**: a post of the pool that is one video, not a reply, with a prediction, and taller than wide. -/
theorem choose_shown {c : Clip F} (h : c ∈ choose fm root g above score pool) : c ∈ pool ∧ c.eligible = true ∧ c.vertical fm = true := by
  have h1 := (choose_sublist fm root g above score pool).subset h
  unfold ranked at h1
  obtain ⟨h2, h3⟩ := List.mem_filter.mp (List.mem_mergeSort.mp h1)
  exact ⟨h2, Bool.and_eq_true_iff.mp h3⟩

/-- **How many**: none, or three to five. -/
theorem choose_count : choose fm root g above score pool = [] ∨ (3 ≤ (choose fm root g above score pool).length ∧ (choose fm root g above score pool).length ≤ 5) := by
  rcases choose_cases fm root g above score pool with ⟨e, _⟩ | ⟨e, n⟩
  · exact .inl e
  · rw [e]
    exact .inr ⟨n, at_most fm root g above _ [] (Nat.zero_le _)⟩

/-- **Every two of them are apart**: other media id, no shared hash, and by the three switches another author, other codes and embeddings below the threshold. -/
theorem choose_apart : (choose fm root g above score pool).Pairwise (Apart fm root g) := by
  rcases choose_cases fm root g above score pool with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact .nil
  · exact clear_pairs fm root g above (clear_fold fm root g above _ [] (clear_nil fm root g above))

/-- **None shows a video of the feed above**, by its media id or a hash. Nothing else of the feed is compared. -/
theorem choose_fresh {c : Clip F} (h : c ∈ choose fm root g above score pool) {p : Late F} (hp : p ∈ above) : Fresh p c := by
  rcases choose_cases fm root g above score pool with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h
  · cases h
  · obtain ⟨a, b, e2⟩ := List.append_of_mem h
    exact clash_fresh fm root g above (clear_fold fm root g above _ [] (clear_nil fm root g above) a c b e2) hp

/-- **Duplicates can empty it.** If fewer than three videos are left after the comparison, the result is empty, however many the pool has. -/
theorem choose_none (h : (distinct fm root g above (ranked fm score pool)).length < 3) : choose fm root g above score pool = [] := ite_eq_left h

/-- **The result is sorted**: no video has a better one after it. -/
theorem choose_sorted (T : TotalLaws fm) : (choose fm root g above score pool).Pairwise fun a b => (order fm score a b != .gt) = true := by
  refine List.Pairwise.sublist (choose_sublist fm root g above score pool) ?_
  refine List.pairwise_mergeSort (fun a b c => order_trans T score a b c) (fun a b => ?_) _
  show (order fm score a b != .gt || order fm score b a != .gt) = true
  rw [order_swap T score a b]
  cases order fm score a b <;> rfl
end

/-! ## The gates -/

section
variable (c : Clip F)
/-- **No level, no comparison**: with 0 levels no post has a prefix. -/
theorem code_off : c.code 0 = none := by
  unfold Clip.code
  cases c.more.codes <;> simp [Option.filter]
theorem code_missing (n : Nat) (h : c.more.codes = none) : c.code n = none := by simp [Clip.code, h]
/-- Fewer codes than levels: never like another post by its codes. -/
theorem code_short (n : Nat) {l : List Int} (h : c.more.codes = some l) (short : l.length < n) : c.code n = none := by
  have : ¬ n ≤ l.length := by omega
  simp [Clip.code, h, Option.filter, this]
theorem code_prefix (n : Nat) {l : List Int} (h : c.more.codes = some l) (long : n ≤ l.length) (positive : 0 < n) : c.code n = some (l.take n) := by
  simp [Clip.code, h, Option.filter, long, positive]
/-- The switch for embeddings is the threshold. -/
theorem vector_off : c.vector none = none := by simp [Clip.vector]
/-- **A quoting post is outside the embedding rule**: it is not compared, and later videos are not compared with it. -/
theorem vector_quoting (t : Option F) {q : Nat} (h : c.more.quoted = some q) : c.vector t = none := by simp [Clip.vector, h]
theorem vector_plain (t : F) (h : c.more.quoted = none) : c.vector (some t) = c.more.vector := by simp [Clip.vector, h]
theorem close_none (fm : FloatModel F) (root : F → F) (t : Option F) (es : List (List F)) : close fm root t es none = false := by cases t <;> rfl
theorem author_repost {a : Nat} (h : c.more.via = some a) : c.author = a := by simp [Clip.author, h]
theorem author_own (h : c.more.via = none) : c.author = c.more.author := by simp [Clip.author, h]
end
/-- **A vector with norm 0 has similarity 0** to every other, so it is alike only if the threshold is at most 0. -/
theorem cosine_zero (fm : FloatModel F) (root : F → F) (a b : List F) (h : fm.eq ((a.zip b).foldl (sums fm) (fm.lit 0 1, fm.lit 0 1, fm.lit 0 1)).2.1 (fm.lit 0 1) = true) :
    cosine fm root a b = fm.lit 0 1 := by
  unfold cosine
  dsimp only
  exact ite_eq_left (by rw [h, Bool.true_or])

end CarouselSelectionProof
