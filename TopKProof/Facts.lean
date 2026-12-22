import TopKProof.Leaves
import SelectorProof.Lists
import SelectorOrder

/-!
What `pickFrom` and `pick` guarantee. Nothing here mentions Rust. `TopKSelection.lean` applies it to
what the parsed `select` returns.

Statements about `pickFrom` hold for any order of the contenders, so also for one left by a NaN score.
-/
namespace TopKProof
open Bridge SelectorProof
variable {F : Type} {fm : FloatModel F} {score : Post F → F} {q : Request F} {order cs : List (Post F)}

/-! ## Accounting -/

/-- How a post looks in the output, if it is there once: a carousel-only post is cleared. -/
def settle (q : Request F) (c : Post F) : Post F := if carouselOnly q c then c.clear else c

theorem split_perm {α : Type} (p : α → Bool) (l : List α) :
    (l.filter (!p ·) ++ l.filter p).Perm l :=
  List.perm_append_comm.trans (List.filter_append_perm p l)

/-- **The first 50 and `non_selected` hold each input post once**, and carousel-only posts cleared. -/
theorem partition (h : order.Perm (contenders q cs)) :
    (order.take limit ++ (pickFrom fm score q order cs).2).Perm (cs.map (settle q)) := by
  have e1 : (contenders q cs).map (settle q) = contenders q cs := by
    conv => rhs; rw [← List.map_id (contenders q cs)]
    refine List.map_congr_left fun c m => ?_
    have := (List.mem_filter.mp m).2
    simp only [Bool.not_eq_true'] at this
    simp [settle, this]
  have e2 : (cs.filter (carouselOnly q)).map (settle q) = (cs.filter (carouselOnly q)).map Post.clear :=
    List.map_congr_left fun c m => by simp [settle, (List.mem_filter.mp m).2]
  have p := (split_perm (carouselOnly q) cs).map (settle q)
  rw [List.map_append, e2] at p
  change (((contenders q cs).map (settle q)) ++ _).Perm _ at p
  rw [e1] at p
  simp only [pickFrom, leftOver, ← List.append_assoc, List.take_append_drop]
  exact (h.append_right _).trans p

theorem selected_length : (pickFrom fm score q order cs).1.length =
    min limit order.length + (extras fm score q (leftOver q order cs)).length := by
  simp [pickFrom, List.length_take]

/-- The two lists hold as many posts as the input, and one more for each extra. -/
theorem counts (h : order.Perm (contenders q cs)) :
    (pickFrom fm score q order cs).1.length + (pickFrom fm score q order cs).2.length =
      cs.length + (extras fm score q (leftOver q order cs)).length := by
  have p := (partition (fm := fm) (score := score) h).length_eq
  simp only [List.length_append, List.length_map] at p
  rw [selected_length]
  simp only [List.length_take] at p
  omega

/-! ## Carousel-only posts and extras -/

/-- A post that is carousel-only is not in the first 50. -/
theorem first_not_carousel (h : order.Perm (contenders q cs)) :
    ∀ c ∈ order.take limit, c ∈ cs ∧ carouselOnly q c = false := by
  intro c m
  have := List.mem_filter.mp (h.mem_iff.mp (List.mem_of_mem_take m))
  exact ⟨this.1, by simpa using this.2⟩

/-- Every carousel-only post is in `non_selected`, without its score and with its flag set. All other
fields are the same. -/
theorem cleared : ∀ c ∈ cs, carouselOnly q c = true →
    { c with score := .none, carousel_only := true } ∈ (pickFrom fm score q order cs).2 := by
  intro c m h
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨m, h⟩))

/-- A post that is not carousel-only keeps every field in `non_selected`. -/
theorem kept (h : order.Perm (contenders q cs)) : ∀ d ∈ (pickFrom fm score q order cs).2,
    (d ∈ cs ∧ carouselOnly q d = false) ∨ ∃ c ∈ cs, carouselOnly q c = true ∧ d = c.clear := by
  intro d m
  rcases List.mem_append.mp m with m | m
  · have := List.mem_filter.mp (h.mem_iff.mp (List.mem_of_mem_drop m))
    exact .inl ⟨this.1, by simpa using this.2⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp m
    have := List.mem_filter.mp hc
    exact .inr ⟨c, this.1, this.2, rfl⟩

theorem ranking_perm (rest : List (Post F)) :
    (ranking fm score q rest).Perm (rest.filter (eligible q)) := List.mergeSort_perm _ _

/-- The number of extras: the limit, or all eligible posts if there are fewer. -/
theorem extras_length (rest : List (Post F)) : (extras fm score q rest).length =
    if q.carousel then min q.video_carousel_extra_candidates (rest.countP (eligible q)) else 0 := by
  unfold extras
  split
  · rw [List.length_map, List.length_take, (ranking_perm rest).length_eq, List.countP_eq_length_filter]
  · rfl

/-- **Each extra is a second copy of an eligible post of `non_selected`**, marked as an extra. -/
theorem extras_copies (rest : List (Post F)) : ∀ e ∈ extras fm score q rest,
    ∃ d ∈ rest, e = d.mark ∧ allowed q d = true ∧ carouselVideo d = true ∧ seen q d = false := by
  intro e m
  unfold extras at m
  split at m
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp m
    have := List.mem_filter.mp ((ranking_perm rest).mem_iff.mp (List.mem_of_mem_take hd))
    simp only [eligible, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨d, this.1, rfl, this.2⟩
  · cases m

/-- The extras are the best eligible posts: by carousel score, then by video-open prediction, then by
place in `non_selected`. The list `ranking` is the stable sort by that order. -/
theorem ranking_stable (T : TotalLaws fm) (rest : List (Post F)) :
    IsStableSort (fun a b => rankOrd fm score a b != .gt) (rest.filter (eligible q))
      (ranking fm score q rest) := by
  refine mergeSort_stable _ (rankOrd_trans T score) fun a b => ?_
  rw [rankOrd_swap T score a b]
  cases rankOrd fm score a b <;> rfl

/-- No eligible post that was left out ranks before one that was copied. -/
theorem extras_best (T : TotalLaws fm) (rest : List (Post F)) :
    ∀ a ∈ (ranking fm score q rest).take q.video_carousel_extra_candidates,
    ∀ b ∈ (ranking fm score q rest).drop q.video_carousel_extra_candidates,
      rankOrd fm score a b ≠ .gt := by
  intro a ha b hb
  have o := (ranking_stable (q := q) (score := score) T rest).ordered
  rw [← List.take_append_drop q.video_carousel_extra_candidates (ranking fm score q rest),
    List.pairwise_append] at o
  simpa using o.2.2 a ha b hb

theorem no_carousel (h : q.carousel = false) : (pickFrom fm score q order cs).1 = order.take limit := by
  simp [pickFrom, extras, h]

/-- At most 50 posts and the extras. -/
theorem selected_le : (pickFrom fm score q order cs).1.length ≤ 50 + q.video_carousel_extra_candidates := by
  rw [selected_length, extras_length]
  have : min limit order.length ≤ 50 := Nat.min_le_left ..
  split <;> omega

/-! ## Order -/

theorem ordered_perm : (ordered fm q cs).Perm (contenders q cs) := List.mergeSort_perm _ _

/-- With 50 contenders or fewer, all of them are selected, with or without a score. -/
theorem few_all (h : (contenders q cs).length ≤ 50) :
    (ordered fm q cs).take limit = ordered fm q cs ∧ (ordered fm q cs).drop limit = [] := by
  have l : (ordered fm q cs).length ≤ limit := by rw [ordered_perm.length_eq]; exact h
  exact ⟨List.take_of_length_le l, List.drop_eq_nil_of_le l⟩

section
variable (H : FloatLaws fm) (hn : ∀ c ∈ contenders q cs, fm.nan (scoreOf fm c) = false)
include H hn

/-- `ordered` is a permutation of the contenders, highest score first, with ties in input order. -/
theorem ordered_stable : IsStableSort (desc fm (scoreOf fm)) (contenders q cs) (ordered fm q cs) :=
  SelectorOrder.descending_stable H _ _ hn

/-- No contender that was left out has a higher score than one of the first 50. -/
theorem first_best : ∀ a ∈ (ordered fm q cs).take limit, ∀ b ∈ (ordered fm q cs).drop limit,
    fm.le (scoreOf fm b) (scoreOf fm a) = true := by
  intro a ha b hb
  have o := (ordered_stable H hn).ordered
  rw [← List.take_append_drop limit (ordered fm q cs), List.pairwise_append] at o
  exact o.2.2 a ha b hb

/-- **`ordered` by input position.** It lists the contenders of a list of (post, position in the input)
that has each once. A later one never has a higher score, and if the scores are equal it had the later
position. So positions decide each tie, also between posts that are equal as values. -/
theorem ordered_positions : ∃ l : List (Post F × Nat),
    l.Perm (cs.zipIdx.filter (!carouselOnly q ·.1)) ∧ ordered fm q cs = l.map (·.1) ∧
      l.Pairwise fun a b => fm.le (scoreOf fm b.1) (scoreOf fm a.1) = true ∧
        (fm.le (scoreOf fm a.1) (scoreOf fm b.1) = true → a.2 < b.2) := by
  let ps := cs.zipIdx.filter (!carouselOnly q ·.1)
  have e : ps.map (·.1) = contenders q cs := by
    have : ps = cs.zipIdx.filter ((!carouselOnly q ·) ∘ Prod.fst) := rfl
    rw [this, ← List.filter_map, List.zipIdx_map_fst]; rfl
  have nn : ∀ p ∈ ps, fm.nan ((scoreOf fm ∘ Prod.fst) p) = false := fun p hp =>
    hn _ (e ▸ List.mem_map_of_mem (f := Prod.fst) hp)
  have t := SelectorOrder.descending_stable H (scoreOf fm ∘ Prod.fst) ps nn
  refine ⟨descending fm (scoreOf fm ∘ Prod.fst) ps, t.perm, ?_, ?_⟩
  · rw [ordered, ← e, descending, descending]
    exact (List.map_mergeSort (f := Prod.fst) (r := desc fm (scoreOf fm ∘ Prod.fst))
      (s := desc fm (scoreOf fm)) fun _ _ _ _ => rfl).symm
  · have pos : ps.Pairwise fun a b => a.2 < b.2 := by
      refine List.Pairwise.sublist List.filter_sublist ?_
      rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
      exact List.pairwise_lt_range'
    rw [List.pairwise_iff_forall_sublist]
    intro a b sub
    have h1 := List.pairwise_iff_forall_sublist.mp t.ordered sub
    refine ⟨h1, fun h2 => ?_⟩
    have na := nn a (t.perm.mem_iff.mp (sub.subset (by simp)))
    have ra : fm.le (scoreOf fm a.1) (scoreOf fm a.1) = true := (H.total _ _ na na).elim id id
    have s2 := sub.filter (fun x => desc fm (scoreOf fm ∘ Prod.fst) x a && desc fm (scoreOf fm ∘ Prod.fst) a x)
    rw [t.ties a] at s2
    have k : [a, b].filter (fun x => desc fm (scoreOf fm ∘ Prod.fst) x a && desc fm (scoreOf fm ∘ Prod.fst) a x) =
        [a, b] := by
      simp only [desc, Function.comp] at h1 ⊢
      simp [ra, h1, h2]
    rw [k] at s2
    exact List.pairwise_iff_forall_sublist.mp pos (s2.trans List.filter_sublist)

/-- A post without a score comes before another contender only if that one has no score either, or
scores negative infinity or lower. -/
theorem missing_last : (ordered fm q cs).Pairwise fun a b =>
    a.score = .none → fm.le (scoreOf fm b) fm.negInf = true :=
  (ordered_stable H hn).ordered.imp fun h e => by simpa [desc, scoreOf, e] using h
end

/-! ## Views -/

/-- **Under any view that does not see what selection writes, `selected` is part of the input.** Each
input post is there at most once: the original of an extra is in `non_selected`, so not in the first 50.
This is `XFilters.Selects`, the hypothesis about selection in `Filters.lean`. -/
theorem selects_view {D : Type} (view : Post F → D) (h1 : ∀ c, view c.clear = view c)
    (h2 : ∀ c, view c.mark = view c) (h : order.Perm (contenders q cs)) :
    ∃ rest, (((pickFrom fm score q order cs).1 ++ rest).map view).Perm (cs.map view) := by
  have base : ((order.take limit ++ leftOver q order cs).map view).Perm (cs.map view) := by
    have p := (partition (fm := fm) (score := score) h).map view
    rw [List.map_map] at p
    refine p.trans (.of_eq (List.map_congr_left fun c _ => ?_))
    simp only [Function.comp, settle]
    split <;> simp [h1]
  have extra : ∃ rest, ((extras fm score q (leftOver q order cs) ++ rest).map view).Perm
      ((leftOver q order cs).map view) := by
    unfold extras
    split
    · let us := leftOver q order cs
      let n := q.video_carousel_extra_candidates
      refine ⟨(ranking fm score q us).drop n ++ us.filter (!eligible q ·), ?_⟩
      have e : (((ranking fm score q us).take n).map Post.mark).map view = ((ranking fm score q us).take n).map view := by
        rw [List.map_map]
        exact List.map_congr_left fun c _ => h2 c
      rw [List.map_append]
      show ((((ranking fm score q us).take n).map Post.mark).map view ++ _).Perm _
      rw [e, ← List.map_append, ← List.append_assoc, List.take_append_drop]
      exact (((ranking_perm us).append_right _).trans (List.filter_append_perm (eligible q) us)).map view
    · exact ⟨leftOver q order cs, .refl _⟩
  obtain ⟨rest, p⟩ := extra
  refine ⟨rest, ?_⟩
  simp only [pickFrom, List.append_assoc]
  rw [List.map_append]
  exact (p.append_left _).trans (by rw [← List.map_append]; exact base)

end TopKProof
