import SlotProof.BlendTail
import SlotProof.Spacing

/-!
**`blend` of the slot-spread blender, from its first line to its last.** For any page, any ads and any load without page tiers and without `even_spread`.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {place_ : X → Int}

theorem blend_runs (W : Typed R place_) (hash : Hashes R) {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} (near : Near place_ ads) (l : Load) (even : l.even = false)
    (hg : ∀ g, l.spacing = some g → g < 2 ^ 62) (hf : l.first < 2 ^ 62) (hp : ps.length < 2 ^ 61) (ha : ads.length < 2 ^ 61) (ds : List (Val X)) (free : ∀ w ∈ ds, Free w) (n : Nat) :
    ∃ org B ds' o, Plan R ps ads org B ∧ ds'.length + B.length = ds.length + ads.length ∧
    runText (eval published R (n+220)) "" "slot_spread" Src.blend [.list (ps.map .post), .list (ads.map .load), nat 5, l.val, .ref rd] (D (.list ds)) =
      .ok (.tup [.list (feedV ps ads org B), nat o]) (D (.list ds')) := by
  by_cases c0 : ads = [] ∨ ps.length < 5
  · exact ⟨_, [], ds ++ (ads.map .load).map (cutV R "AdDropReason::TooFewPosts"), _, plan_none ps ads, by simp, by rw [blend_early H ps ads l ds n c0]; rfl⟩
  rw [not_or] at c0
  obtain ⟨c1, c2⟩ := c0
  have c1' : ads.isEmpty = false := by simpa using c1
  have c2' : ¬ (ps.length : Int) < 5 := by omega
  have e1 := l.leave (X := X)
  have e2 := l.fields (X := X)
  have e3 := fun v k f s => page_runs (R := R) l v k f s
  have e4 := fun sl few => thin_runs hash l sl few
  have e5 : (opt (l.spacing.map nat) : Val X).borrow = opt (l.spacing.map nat) := by cases l.spacing <;> rfl
  have e6 : (opt (l.state.map .str) : Val X).borrow = opt (l.state.map .str) := by cases l.state <;> rfl
  have T := fun g lp hg => tail_blends W H (ps := ps) (ads := ads) l g (opt (l.spacing.map nat)) (opt (l.state.map .str)) lp (by simpa only [loadV, Load.val, even] using e4) (by simpa only [loadV, Load.val, even] using e1) e5 e6 hg hf hp ha ds free (n+1)
  rw [blend_parts]
  simp only [blendParams, blendType, blendHead, Src.blend, Load.val, even] at e1 e2 e3 ⊢
  simp only [loadV] at T
  generalize opt (l.state.map .str) = b at *
  cases hs : l.spacing with
  | some g =>
    simp only [hs, opt, Option.map_some] at e1 e2 e3 T ⊢
    obtain ⟨org, B, ds', o, P, count, f, h⟩ := T g (.struct "UserAdLoad" [("keep_rate", .flt l.keep true), ("spacing", .some (nat g)), ("even_spread", .bool false), ("first_slot", nat l.first), ("protect_first", .bool l.protect), ("seed", nat l.seed), ("state", b), ("page", .none)]) (hg g hs)
    refine ⟨org, B, ds', o, P, count, ?_⟩
    rcases h with h | h <;> simp only [nat, Nat.add_assoc, Nat.reduceAdd, Int.cast_ofNat_Int] at h
    · sums [H.len, List.length_map, List.isEmpty_map, c1', c2', ↓call_page, e1, e2, ↓e3, ↓run_seq_blend, ↓h]
    · sums [H.len, List.length_map, List.isEmpty_map, c1', c2', ↓call_page, e1, e2, ↓e3, ↓run_seq_blend, ↓h]
  | none =>
    simp only [hs, opt, Option.map_none] at e1 e2 e3 T ⊢
    let old : Val X := .struct "UserAdLoad" [("keep_rate", .flt l.keep true), ("spacing", .none), ("even_spread", .bool false), ("first_slot", nat l.first), ("protect_first", .bool l.protect), ("seed", nat l.seed), ("state", b), ("page", .none)]
    obtain ⟨g, v, -, gb, G⟩ := spacing_runs W near (n+175) ⟨[("load", old), ("n", nat ps.length), ("scored_posts", .list (ps.map .post)), ("ads", .list (ads.map .load)), ("min_posts", .int 5 false), ("load", old), ("drops", .ref rd)], "", "slot_spread"⟩ (D (.list ds))
    simp only [old, nat, Nat.add_assoc, Nat.reduceAdd] at G
    obtain ⟨org, B, ds', o, P, count, f, h⟩ := T g old (by omega)
    refine ⟨org, B, ds', o, P, count, ?_⟩
    rcases h with h | h <;> simp only [old, nat, Nat.add_assoc, Nat.reduceAdd, Int.cast_ofNat_Int] at h
    · sums [H.len, List.length_map, List.isEmpty_map, c1', c2', ↓call_page, e1, e2, ↓e3, ↓run_seq_blend, ↓G, ↓h]
    · sums [H.len, List.length_map, List.isEmpty_map, c1', c2', ↓call_page, e1, e2, ↓e3, ↓run_seq_blend, ↓G, ↓h]
end SlotProof
