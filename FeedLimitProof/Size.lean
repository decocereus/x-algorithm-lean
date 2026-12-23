import ServerPath

/-!
How many items the server adds to those that the pipeline selected.

`get_for_you_feed` has no cut of its own. After the pipeline it can put one trace frame in front, and `add_cards` can put a card below each post, or on it.
-/
namespace FeedLimit
open ServerProof
open ForYou
variable {X K : Type}

/-- **What the server made of the selected items `r.selected`, in numbers.** `rows` cards have a row of their own, and `frames` counts the trace frame. -/
structure Sized (S : Services X K) (r : Answer X) (f : Feed X) (rows frames : Nat) : Prop where
  length : f.items.length = r.selected.length + rows + frames
  /-- At most one row for each post. -/
  rows_posts : rows ≤ (tweets r.selected).length
  /-- Rows come only if cards are shown, and if they do not go on the posts. -/
  rows_on : rows ≠ 0 → S.showsCards r.query = true ∧ (S.switches r.query).supplementaryFrame = false
  /-- Rows come only if `add_cards` has something to send. It sends nothing for a post without top heads. -/
  rows_heads : rows ≠ 0 → S.bodies (S.switches r.query).exactPostHeads (S.switches r.query).supplementaryFrame r.selected ≠ []
  frames_one : frames ≤ 1
  frames_on : frames ≠ 0 → S.showsTrace r.query = true

/-- One row at most for each post. -/
theorem carded_length {xs ys : List (FeedItem X)} (c : Carded xs ys) : xs.length ≤ ys.length ∧ ys.length ≤ xs.length + (tweets xs).length := by
  induction c with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | same x _ ih =>
    have grow : ∀ as : List (FeedItem X), (tweets as).length ≤ (tweets (x :: as)).length := fun as => by
      unfold tweets; rw [List.filterMap_cons]; split <;> simp
    rename_i xs ys _
    have := grow xs
    simp only [List.length_cons]; omega
  | on n p s _ ih => simp only [tweets, List.filterMap_cons, List.length_cons] at ih ⊢; omega
  | under n p s o _ ih => simp only [tweets, List.filterMap_cons, List.length_cons] at ih ⊢; omega

/-- A card on its post is no item. -/
theorem attached_length (card : Nat → Option String) (xs : List (FeedItem X)) (k : Nat) : (attachFrom card k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [attachFrom, List.length_cons, ih]

theorem cards_sized (S : Services X K) (q : Query X) (items : List (FeedItem X)) {h t : History X K} {ys : List (FeedItem X)} (done : S.addCards q items h = .ok ys t) :
    ∃ rows, ys.length = items.length + rows ∧ rows ≤ (tweets items).length ∧ (rows ≠ 0 → (S.switches q).supplementaryFrame = false) ∧
      (rows ≠ 0 → S.bodies (S.switches q).exactPostHeads (S.switches q).supplementaryFrame items ≠ []) := by
  have c := carded_length (S.addCards_carded q items done)
  refine ⟨ys.length - items.length, by omega, by omega, fun more => ?_, fun more none_ => ?_⟩
  case refine_2 =>
    unfold Services.addCards at done
    rw [ite_eq_left none_] at done
    obtain ⟨rfl, -⟩ := ok_pure.mp done
    omega
  cases on : (S.switches q).supplementaryFrame with
  | false => rfl
  | true =>
    refine absurd ?_ more
    unfold Services.addCards at done
    split at done
    · obtain ⟨rfl, -⟩ := ok_pure.mp done; omega
    · obtain ⟨rs, _, _, -, done, -⟩ := ok_bind.mp done
      obtain ⟨rfl, -⟩ := ok_pure.mp done
      rw [on, placed_eq, ite_eq_left rfl, attached_length]; omega

/-- Without `show_frame` no trace frame is asked for. -/
theorem trace_on (S : Services X K) (q : Query X) (s : Option X) {h t : History X K} {g : Entry.Frame} (done : S.traceBlock q s h = .ok (some g) t) : S.showsTrace q = true := by
  cases on : S.showsTrace q with
  | true => rfl
  | false =>
    have none_ : (S.rendered q s).filter (fun _ => S.showsTrace q) = none := by rw [on]; cases S.rendered q s <;> rfl
    unfold Services.traceBlock at done
    rw [none_] at done
    cases (ok_pure.mp done).1

/-- **After the pipeline**: the two blocks of `get_for_you_feed` and the insertion, as its text has them. -/
theorem finished_sized (S : Services X K) (r : Answer X) (s : Option X) {h t : History X K} {f : Feed X} (done : S.finished (r, s) h = .ok f t) :
    ∃ rows frames, Sized S r f rows frames := by
  unfold Services.finished at done
  obtain ⟨frame, t1, t2, traced, done, -⟩ := ok_bind.mp done
  have traced := beside_ok.mp traced
  obtain ⟨items, t3, t4, carded, done, -⟩ := ok_bind.mp done
  obtain ⟨rfl, -⟩ := ok_pure.mp done
  obtain ⟨rows, len, few, on, heads⟩ : ∃ rows, items.length = r.selected.length + rows ∧ rows ≤ (tweets r.selected).length ∧
      (rows ≠ 0 → S.showsCards r.query = true ∧ (S.switches r.query).supplementaryFrame = false) ∧
      (rows ≠ 0 → S.bodies (S.switches r.query).exactPostHeads (S.switches r.query).supplementaryFrame r.selected ≠ []) := by
    unfold Services.cardBlock at carded
    split at carded
    · next shows =>
      obtain ⟨rows, a, b, c, e⟩ := cards_sized S _ _ carded
      exact ⟨rows, a, b, fun n => ⟨shows, c n⟩, e⟩
    · obtain ⟨rfl, -⟩ := ok_pure.mp carded
      exact ⟨0, rfl, Nat.zero_le _, fun n => absurd rfl n, fun n => absurd rfl n⟩
  cases frame with
  | none => exact ⟨rows, 0, len, few, on, heads, Nat.zero_le _, fun n => absurd rfl n⟩
  | some g => exact ⟨rows, 1, congrArg (· + 1) len, few, on, heads, Nat.le_refl _, fun _ => trace_on S _ _ traced⟩

/-- **What `get_for_you_feed` returns, in numbers.** A test user gets nothing. Everyone else gets what the pipeline selected and the rows of the server. -/
theorem feed_sized (S : Services X K) (q : Query X) {h t : History X K} {f : Feed X} (done : S.feed q h = .ok f t) :
    (q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨
    q.userId ∉ Entry.testUsers ∧ ∃ r t₁ s rows frames, S.stages q h = .ok r t₁ ∧ S.Blended r s f ∧ Sized S r f rows frames := by
  unfold Services.feed at done
  split at done
  · next m => exact .inl ⟨m, (ok_pure.mp done).1.symm⟩
  · next m =>
    obtain ⟨⟨r, s⟩, t1, t2, traced, done, rfl⟩ := ok_bind.mp done
    obtain ⟨r', t3, t4, ran, told, -⟩ := ok_bind.mp traced
    obtain ⟨s', t5, t6, -, given, -⟩ := ok_bind.mp told
    obtain ⟨pair, -⟩ := ok_pure.mp given
    injection pair with k1 k2
    subst k1
    obtain ⟨rows, frames, z⟩ := finished_sized S _ _ done
    exact .inr ⟨m, r', t3, s, rows, frames, ran, S.finished_blended _ _ done, z⟩

namespace Sized
variable {S : Services X K} {r : Answer X} {f : Feed X} {rows frames : Nat} (z : Sized S r f rows frames)
include z

/-- **The general bound of the server**: what the pipeline selected, one row for each post among it, and one more. -/
theorem at_most : f.items.length ≤ r.selected.length + (tweets r.selected).length + 1 := by have := z.length; have := z.rows_posts; have := z.frames_one; omega

/-- Nothing is taken away. -/
theorem at_least : r.selected.length ≤ f.items.length := by have := z.length; omega

/-- **With cards on their posts** only the trace frame is a new item. -/
theorem attached (on : (S.switches r.query).supplementaryFrame = true) : f.items.length ≤ r.selected.length + 1 := by
  have zero : rows = 0 := Decidable.byContradiction fun n => by rw [(z.rows_on n).2] at on; cases on
  have := z.length; have := z.frames_one; omega

/-- **If no selected post has a card to send, only the trace frame is a new item.** In X's text `body` gives `None` for a post without top heads. -/
theorem headless (none_ : ∀ i ∈ r.selected, ∀ p, i.item = .post p → ∀ e s, S.cardBody p e s = none) : f.items.length ≤ r.selected.length + 1 := by
  have zero : rows = 0 := Decidable.byContradiction fun n => z.rows_heads n (List.filterMap_eq_nil_iff.mpr fun b m => by
    obtain ⟨⟨pos, i⟩, k⟩ := b
    have m := List.fst_mem_of_mem_zipIdx m
    cases i with
    | post p => simp only [Services.bodyOf, none_ _ m p rfl, Option.map_none]
    | _ => rfl)
  have := z.length; have := z.frames_one; omega

/-- **Without `EnableUnderTheHood` the server adds no item.** It is off as published. -/
theorem plain (off : (S.switches r.query).underTheHood = false) : f.items.length = r.selected.length := by
  have cards : S.showsCards r.query = false := by simp [Services.showsCards, Services.eligible, off]
  have trace : S.showsTrace r.query = false := by simp [Services.showsTrace, off]
  have a : rows = 0 := Decidable.byContradiction fun n => by rw [(z.rows_on n).1] at cards; cases cards
  have b : frames = 0 := Decidable.byContradiction fun n => by rw [z.frames_on n] at trace; cases trace
  rw [z.length, a, b]; rfl
end Sized

/-- **Without that switch the feed is the pipeline's own list**, item for item. -/
theorem plain_items {S : Services X K} {r : Answer X} {s : Option X} {f : Feed X} (b : S.Blended r s f) (off : (S.switches r.query).underTheHood = false) : f.items = r.selected := by
  obtain ⟨frame, rest, same, -, still, traced⟩ := b.items
  rw [still (by simp [Services.showsCards, Services.eligible, off])] at same
  cases frame with
  | none => exact same
  | some g =>
    have trace : S.showsTrace r.query = false := by simp [Services.showsTrace, off]
    rw [(traced g rfl).1] at trace; cases trace

end FeedLimit
