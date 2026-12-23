import FiveProof.Met

/-!
A page of 51 posts with one score, of which Phoenix picks the last one first.

The kernel runs the parsed first three scorers on it. The theorems about the last two scorers and the selector give the rest, so the 51 posts do not go
through the parsed sorts in the kernel.
-/
namespace FiveProof.Examples
open Bridge SelectorProof
open OutcomeProof (fieldOf Out)
open AttachProof.Examples (fresh nat)
open PageProof (key Clean Tie)

def level : Case where
  first := { posts := (List.range 51).map fun i => fresh (i + 1), vmRank := true, home := [(51, 0.875)], picks := [⟨51, 0.875⟩], vm := some ⟨"", [.bool true], .str "blob"⟩
             decoded := some ((List.range 51).map fun i => ⟨i + 1, 1, none, []⟩) }
  decode := true
  room := 57

def levelSwitches : ColdProof.Switches Float := { ColdStartSelection.published level.outer.A.core.cold.fm with enabled := false }

theorem level_fits : Fits level.outer level.query journeyDials journeyLater [] (fun _ => 0) level.posts.length where
  reads := by constructor <;> rfl
  later := by constructor <;> rfl
  seen := rfl
  float := SelectorOrder.f64_laws _
  total := TopKSelection.total64 _
  stable := PageProof.kernel_contracts.1
  unstable := PageProof.kernel_contracts.2.1
  nth := PageProof.kernel_contracts.2.2
  blank := rfl
  fuel := by decide
  size := by decide
  count m h := TopKSelection.count64 _ (Nat.lt_of_le_of_lt h (by decide))
  carousel := ⟨rfl, fun _ _ => rfl⟩

theorem level_posts {w : Whole Float} (m : w ∈ level.posts) : ∃ i, w = { post := { fresh i with post := { (fresh i).post with rest := [] } }, more := {} } := by
  simp only [level, Case.posts, List.map_map, List.mem_map] at m
  obtain ⟨i, -, rfl⟩ := m
  exact ⟨i + 1, rfl⟩

theorem level_ranks : AttachProof.RankSetting level.outer.A level.query (level.posts.map Whole.full) levelSwitches journeyKnobs where
  laws := (ColdStartSelection.calm64 _ _).laws
  cold := by constructor <;> first | rfl | simp [ColdStartSelection.published, levelSwitches]
  knobs := by constructor <;> rfl
  counts := by
    intro c m f e
    simp only [List.map_map, List.mem_map] at m
    obtain ⟨w, m, rfl⟩ := m
    obtain ⟨i, rfl⟩ := level_posts m
    cases e

theorem level_new : ∀ w ∈ level.posts, w.post.marks.attached = none := by
  intro w m
  obtain ⟨i, rfl⟩ := level_posts m
  rfl

theorem level_answers : level.outer.A.Answers ∧ level.outer.A.core.Answers ∧ level.outer.page.Quiet ∧ ∀ n a b, level.outer.records n a b = some () := by
  refine ⟨?_, ?_, ?_, fun _ _ _ => ?_⟩
  · constructor <;> intros <;> first | exact ⟨_, rfl, by simp [level]⟩ | exact ⟨_, rfl⟩ | (simp only [Case.outer, AttachProof.Examples.Case.services]; split <;> exact ⟨_, rfl⟩)
  · constructor <;> intros <;> exact ⟨_, rfl⟩
  · intro m l v n; rfl
  · rfl

def scoreIn (v : V) : Option Float := match fieldOf "score" v with
  | some (.some (.flt x)) => some x
  | _ => none
theorem score_in (w : Whole Float) : scoreIn w.enc = w.post.score := by
  show (match some (OutcomeProof.optV .flt w.post.score) with | some (.some (.flt x)) => some x | _ => none) = _
  cases w.post.score <;> rfl
theorem slot_in (w : Whole Float) : nat (fieldOf "page_decode_slot" w.enc) = w.post.marks.slot := by
  show nat (some (OutcomeProof.optV AttachProof.slotV w.post.marks.slot)) = _
  cases w.post.marks.slot <;> rfl

/-- 51 scores that are not NaN and all equal, and one slot, 0 for the last post. -/
def levelled : Out Float V → Bool
  | .ok (.list vs) _ =>
    let xs := vs.map fun v => key level.outer.fm (scoreIn v)
    xs.all (fun x => !level.outer.fm.nan x && xs.all fun y => level.outer.fm.le x y) &&
      vs.map (fun v => nat (fieldOf "page_decode_slot" v)) == List.replicate 50 none ++ [some 0]
  | _ => false

set_option maxRecDepth 100000 in
theorem level_three : levelled (AttachProof.threeM level.outer.A ⟨false, false⟩ level.query journeyDials true (level.posts.map Whole.full) {}) = true := by decide +kernel

/-- **The post that Phoenix picks first is the one that gets no place.** The request returns. The posts 1 to 50 are selected in this order. 51 has the slot 0 and an equal score,
and it is the only one that is left. -/
theorem level_run : ∃ v t sel left, level.outer.request ⟨false, false⟩ level.query level.posts {} = .ok v t ∧ v = resultOf whole (sel, left) ∧
    sel.map Whole.id = List.range' 1 50 ∧ left.map (fun w => (w.id, w.post.marks.slot)) = [(51, some 0)] := by
  obtain ⟨third, t', e, back⟩ := comes_back (on := true) ⟨false, false⟩ level_fits level_ranks rfl level_new level_answers.1 level_answers.2.1 level_answers.2.2.1 level_answers.2.2.2 {}
  have c := level_three
  rw [e] at c
  simp only [levelled, List.map_map, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_map, Function.comp_apply, Bool.not_eq_true'] at c
  obtain ⟨eq, slots⟩ := c
  have clean : Clean level.outer.fm (third.map (·.post.score)) := by
    intro x m
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m
    have := (eq _ ⟨w, mw, rfl⟩).1
    rw [score_in] at this; exact this
  have le : ∀ x ∈ third.map (·.post.score), ∀ y ∈ third.map (·.post.score), level.outer.fm.le (key level.outer.fm x) (key level.outer.fm y) = true := by
    intro x mx y my
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mx
    obtain ⟨u, mu, rfl⟩ := List.mem_map.mp my
    have := (eq _ ⟨w, mw, rfl⟩).2 _ ⟨u, mu, rfl⟩
    rw [score_in, score_in] at this; exact this
  obtain ⟨v, t, first, second, final, order, r, P, o, rfl⟩ := back clean
  have all := P.level o clean fun x mx y my => ⟨le x mx y my, le y my x mx⟩
  have ids : final.map (fun w => (w.id, w.post.marks.slot)) = (List.range' 1 50).map (·, none) ++ [(51, some 0)] := by
    have a : final.map Whole.id = List.range' 1 51 := P.posts_stay.2.1.trans (by decide +kernel)
    have b : final.map (fun w => w.post.marks.slot) = List.replicate 50 none ++ [some 0] := by
      rw [← slots]
      have s1 := congrArg (List.map (·.slot)) P.marks_stay.1
      have s2 := P.slots_first
      rw [← whole.slots_eq] at s2
      rw [List.map_map, List.map_map] at s1
      refine s1.trans ((s2.symm.trans ?_))
      exact List.map_congr_left fun w _ => (slot_in w).symm
    rw [show final.map (fun w => (w.id, w.post.marks.slot)) = (final.map Whole.id).zip (final.map fun w => w.post.marks.slot) from (List.zip_map' ..).symm, a, b]
    decide
  have every : ∀ w ∈ final, TopKProof.carouselOnly (wanted level.query journeyDials journeyLater []) (whole.post w) = false := by
    intro w m
    have := P.posts_stay.2.2.2 ▸ List.mem_map_of_mem (f := fun w : Whole Float => { w.more with prob := none }) m
    obtain ⟨u, mu, e⟩ := List.mem_map.mp this
    obtain ⟨i, rfl⟩ := level_posts mu
    have o1 : w.more.only = false := (congrArg More.only e).symm
    have o2 : w.more.sources = [] := (congrArg More.sources e).symm
    show (w.more.only || (!w.more.sources.isEmpty && _)) = false
    rw [o1, o2]; rfl
  have rivals_ : FiveProof.rivals whole (wanted level.query journeyDials journeyLater []) final = final := List.filter_eq_self.mpr fun w m => by rw [every w m]; rfl
  have none_ : final.filter (fun w => TopKProof.carouselOnly (wanted level.query journeyDials journeyLater []) (whole.post w)) = [] :=
    List.filter_eq_nil_iff.mpr fun w m => by rw [every w m]; decide
  rw [rivals_] at all
  rw [all] at r
  refine ⟨_, t, _, _, r, rfl, ?_, ?_⟩
  · show (List.take 50 _ ++ copies ..).map Whole.id = _
    rw [show copies whole (wanted level.query journeyDials journeyLater []) level.outer.fm (fun _ => 0) _ = [] from rfl, List.append_nil, List.map_take]
    have := congrArg (List.map Prod.fst) ids
    rw [List.map_map] at this
    rw [show final.map Whole.id = _ from this]; decide
  · show (List.drop 50 _ ++ _).map _ = _
    rw [none_, List.map_nil, List.append_nil, List.map_drop, ids]; decide
end FiveProof.Examples
