import LateSelectionProof.Dedup
import LateSelectionProof.Carousel

/-!
The five late filters one after the other, in the order in which the pipeline lists them, and the cut to 35 posts. This file is about lists of posts.
`Wired.lean` proves that the parsed texts compute these lists.
-/
namespace LateSelectionProof
open Bridge
open TopKProof (Request)
variable {F : Type}

/-- A turn of the loop in `run_filters`. A filter that is off changes nothing. One that is on gets the kept posts, and what it removes goes to the end of
the removed ones. -/
def turn (on : Bool) (f : List (Late F) → List (Late F) × List (Late F)) (t : List (Late F) × List (Late F)) : List (Late F) × List (Late F) :=
  if on then ((f t.1).1, t.2 ++ (f t.1).2) else t

/-- What the five filters read of the request, and what they get from functions that are not modelled. -/
structure Rules (F : Type) where
  request : Request F
  /-- `exclude_videos` -/
  noVideos : Bool
  tuning : Tuning F
  /-- `excluded_safety_labels` -/
  excluded : List Int
  /-- `select_videos` -/
  pick : List (Late F) → List (Late F) → List (Late F)

/-- The first three filters look at one post at a time. -/
def Rules.own (R : Rules F) (p : Late F) : Bool := p.visible && p.wanted && (!R.noVideos || p.noVideoAbove)
/-- `VFFilter`, `AncillaryVFFilter`, `AncestorVideoFilter` and `DedupConversationFilter`. -/
def Rules.four (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) : List (Late F) × List (Late F) :=
  turn true (dedup fm) (turn R.noVideos (splits Late.noVideoAbove) (turn true (splits Late.wanted) (turn true (splits Late.visible) (cs, []))))
def Rules.step (R : Rules F) (cs : List (Late F)) := carouselStep R.request R.tuning R.excluded R.pick cs
/-- **All five.** Kept posts and removed posts. -/
def Rules.after (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) : List (Late F) × List (Late F) := turn R.request.carousel (fun cs => (R.step cs).1) (R.four fm cs)
/-- What the last filter hands to the video carousel. -/
def Rules.videos (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) : List (Late F) := (R.step (R.four fm cs).1).2
/-- **The posts of the response.** -/
def Rules.result (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) : List (Late F) := (R.after fm cs).1.take 35

/-! ## No post is lost, none is made up -/

theorem splits_perm (p : Late F → Bool) (cs : List (Late F)) : ((splits p cs).1 ++ (splits p cs).2).Perm cs := List.filter_append_perm p cs
theorem turn_perm (on : Bool) {f : List (Late F) → List (Late F) × List (Late F)} (h : ∀ cs, ((f cs).1 ++ (f cs).2).Perm cs) (t : List (Late F) × List (Late F)) :
    ((turn on f t).1 ++ (turn on f t).2).Perm (t.1 ++ t.2) := by
  cases on
  · exact .refl _
  · show ((f t.1).1 ++ (t.2 ++ (f t.1).2)).Perm _
    refine .trans ?_ ((h t.1).append_right t.2)
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left _
theorem step_perm (R : Rules F) (cs : List (Late F)) : ((R.step cs).1.1 ++ (R.step cs).1.2).Perm cs := by
  have a : (cs.filter (fun c => !c.facts.extra) ++ cs.filter (·.facts.extra)).Perm cs :=
    List.perm_append_comm.trans (List.filter_append_perm (·.facts.extra) cs)
  simp only [Rules.step, carouselStep]
  split
  · refine .trans ?_ a
    generalize cs.filter (fun c => !c.facts.extra) = kept
    generalize R.pick _ _ = v
    have b : (kept.filter (fun p => !shows v p) ++ kept.filter (shows v)).Perm kept := List.perm_append_comm.trans (List.filter_append_perm (shows v) kept)
    exact .trans (List.perm_append_comm.append_left _) (by rw [← List.append_assoc]; exact b.append_right _)
  · exact a

theorem four_perm (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) : ((R.four fm cs).1 ++ (R.four fm cs).2).Perm cs := by
  have h := (turn_perm true (dedup_perm fm) _).trans ((turn_perm R.noVideos (splits_perm Late.noVideoAbove) _).trans
    ((turn_perm true (splits_perm Late.wanted) _).trans (turn_perm true (splits_perm Late.visible) (cs, []))))
  rwa [List.append_nil] at h
/-- **Every post that goes in is kept once or removed once.** -/
theorem after_perm (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) : ((R.after fm cs).1 ++ (R.after fm cs).2).Perm cs :=
  (turn_perm _ (step_perm R) _).trans (four_perm R fm cs)

/-! ## Who stays -/

theorem four_kept (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) : (R.four fm cs).1 = (dedup fm (cs.filter R.own)).1 := by
  have e : (turn R.noVideos (splits Late.noVideoAbove) (turn true (splits Late.wanted) (turn true (splits Late.visible) (cs, [])))).1 = cs.filter R.own := by
    cases h : R.noVideos <;> simp only [turn, ite_true, splits, List.filter_filter, Bool.false_eq_true, ite_false] <;>
      exact List.filter_congr fun p _ => by simp [Rules.own, h, Bool.and_comm]
  show (dedup fm _).1 = _
  rw [e]

/-- **With the carousel off, the last filter does nothing.** -/
theorem carousel_off {R : Rules F} (off : R.request.carousel = false) (fm : FloatModel F) (cs : List (Late F)) : R.after fm cs = R.four fm cs := by
  unfold Rules.after turn; rw [off]; rfl

/-- What the last filter lets through. It never lets an extra through. With `EnableVideoCarouselTakeFromFeed` it takes the posts out that show a video of
the carousel. -/
def Rules.stays (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) (p : Late F) : Bool :=
  !R.request.carousel || (!p.facts.extra && (!R.tuning.takeFromFeed || !shows (R.videos fm cs) p))
theorem after_kept (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) :
    (R.after fm cs).1 = (dedup fm (cs.filter R.own)).1.filter (R.stays fm cs) := by
  rw [← four_kept]
  unfold Rules.after turn
  cases h : R.request.carousel with
  | false =>
    rw [ite_eq_right (by simp), List.filter_eq_self.mpr]
    intro p _; simp [Rules.stays, h]
  | true =>
    rw [ite_eq_left rfl]
    cases h2 : R.tuning.takeFromFeed with
    | false =>
      simp only [Rules.step, carouselStep, h2, Bool.false_eq_true, ite_false]
      exact List.filter_congr fun p _ => by simp [Rules.stays, h, h2]
    | true =>
      have e : (R.step (R.four fm cs).1).1.1 = ((R.four fm cs).1.filter fun c => !c.facts.extra).filter fun p => !shows (R.videos fm cs) p := by
        simp only [Rules.videos, Rules.step, carouselStep, h2, ite_true]
      rw [e, List.filter_filter]
      exact List.filter_congr fun p _ => by simp [Rules.stays, h, h2, Bool.and_comm]

/-- **Who is kept, exactly.** The first three filters let the post through, it is the post that its conversation is left with among those that they let
through, and the last filter lets it through. This holds for any scores, NaN included. -/
theorem who_stays (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) (p : Late F) :
    p ∈ (R.after fm cs).1 ↔ best fm p.convo (cs.filter R.own) = some p ∧ R.stays fm cs p = true := by
  rw [after_kept, List.mem_filter, mem_dedup]
theorem stays_own {R : Rules F} {fm : FloatModel F} {cs : List (Late F)} {p : Late F} (h : p ∈ (R.after fm cs).1) : p ∈ cs ∧ R.own p = true :=
  List.mem_filter.mp (best_convo ((who_stays R fm cs p).mp h).1).2

/-- One post for each conversation. -/
theorem one_per_convo (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) : ((R.after fm cs).1.map (·.convo)).Nodup := by
  rw [after_kept]
  have h := convos_nodup (cs.filter R.own)
  rw [← dedup_convos fm] at h
  exact h.sublist (List.filter_sublist.map _)

/-- **If no score rises along the list, as this filter reads scores, the kept posts are in their old order**, and each conversation keeps its first post. -/
theorem order_stays {R : Rules F} {fm : FloatModel F} {cs : List (Late F)} (h : Falling fm (cs.filter R.own)) : (R.after fm cs).1.Sublist cs ∧
    ∀ p, p ∈ (R.after fm cs).1 ↔ (cs.filter R.own).find? (·.convo == p.convo) = some p ∧ R.stays fm cs p = true := by
  obtain ⟨a, b⟩ := dedup_falling h
  exact ⟨by rw [after_kept]; exact List.filter_sublist.trans (a.trans List.filter_sublist), fun p => by rw [who_stays, b]⟩

/-! ## The cut to 35 -/

/-- **Nothing comes back.** The response has the first 35 of the kept posts. If fewer are kept, it has fewer, and they are all the kept posts. The number of
kept posts is the number of selected posts less the number of removed ones. -/
theorem no_refill (R : Rules F) (fm : FloatModel F) (cs : List (Late F)) :
    (R.result fm cs).length = min 35 (R.after fm cs).1.length ∧ (R.after fm cs).1.length = cs.length - (R.after fm cs).2.length ∧
      ((R.after fm cs).1.length ≤ 35 → R.result fm cs = (R.after fm cs).1) ∧ ∀ p ∈ R.result fm cs, p ∈ cs := by
  have l := (after_perm R fm cs).length_eq
  rw [List.length_append] at l
  exact ⟨List.length_take, by omega, fun h => List.take_of_length_le h, fun p m => (stays_own (List.mem_of_mem_take m)).1⟩

/-! ## What the extras of the carousel can do -/

/-- **Extras that beat nobody change nothing for the others.** The list is selected posts `S`, then extras `E`, and the filters read no score of `E` as higher than a
score of `S`. The carousel is on. Then the kept posts are those that the first four filters keep of `S` alone, less those that the last filter takes from the feed. -/
theorem extras_harmless {R : Rules F} (on : R.request.carousel = true) (fm : FloatModel F) (S E : List (Late F))
    (hE : ∀ e ∈ E, e.facts.extra = true) (low : ∀ p ∈ S, ∀ e ∈ E, fm.lt (p.scoreIn fm) (e.scoreIn fm) = false) :
    (R.after fm (S ++ E)).1 = (R.four fm S).1.filter (R.stays fm (S ++ E)) := by
  have st : R.stays fm (S ++ E) = fun p => (!p.facts.extra) && (!R.tuning.takeFromFeed || !shows (R.videos fm (S ++ E)) p) := by
    funext p; simp [Rules.stays, on]
  have x := extras_after (fm := fm) (·.facts.extra) (E.filter R.own) (fun e m => hE e (List.mem_filter.mp m).1) (dedup fm (S.filter R.own)) fun a m _ e n =>
    low a (List.mem_filter.mp (best_convo (mem_dedup.mp m)).2).1 e (List.mem_filter.mp n).1
  rw [after_kept, four_kept, st, ← List.filter_filter, ← List.filter_filter]
  have comm : ∀ (l : List (Late F)) (f g : Late F → Bool), (l.filter f).filter g = (l.filter g).filter f := fun l f g => by
    rw [List.filter_filter, List.filter_filter]; exact List.filter_congr fun _ _ => Bool.and_comm _ _
  rw [comm, comm (dedup fm (S.filter R.own)).1, List.filter_append]
  congr 1
  show ((S.filter R.own ++ E.filter R.own).foldl (dedupStep fm) ([], [])).1.filter _ = _
  rw [List.foldl_append]; exact x
end LateSelectionProof
