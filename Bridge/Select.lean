import Bridge.Dedup
import Bridge.Fusion

/-! `Selector::select`, whose ordering and size are methods of the implementor. -/
namespace Bridge
open Src
variable {F : Type}

/-- `order` stands for `self.sort` and `size` for `self.size()`. Both are assumptions here. -/
def selectCtx (fm : FloatModel F) (order : List (Cand F) → List (Cand F)) (cs : List (Cand F))
    (size : Option Nat) : Ctx F :=
  { fm, meths := [("sort", false, fun _ s => .ok (.list ((order cs).map Cand.enc)) s),
      ("size", false, fun _ s => .ok (optV usz size) s)] }

@[rust] theorem min_usz (fm : FloatModel F) (a b : Nat) (s : Env F) :
    M.min fm (usz a) [.val (usz b)] s = .ok (usz (min a b)) s := by
  simp only [M.min, usz, unify, ite_true, Option.map_some, need]
  congr 2
  split <;> omega

@[rust] theorem splitOff_usz (fm : FloatModel F) (pl) (vs : List (Val F)) (n : Nat) (s : Env F) :
    MM.splitOff fm pl (.list vs) [.val (usz n)] s =
      if n ≤ vs.length then .ok (.list (vs.take n), .list (vs.drop n)) s else .panic := by
  simp [MM.splitOff, usz]

/-- Everything past the size limit goes to `non_selected`, in order. -/
theorem select_source (fm : FloatModel F) (order : List (Cand F) → List (Cand F)) (q : Query F)
    (cs : List (Cand F)) (n : Nat) :
    run (selectCtx fm order cs (.some n)) selectorSelect
      [.ctor "Self" [], q.enc, .list (cs.map Cand.enc)] =
    .some (.struct "SelectResult" [("selected", .list (((order cs).take n).map Cand.enc)),
      ("non_selected", .list (((order cs).drop n).map Cand.enc))]) := by
  have h1 : (order cs).take (min n (order cs).length) = (order cs).take n := by
    rw [← List.take_take, List.take_length]
  have h2 : (order cs).drop (min n (order cs).length) = (order cs).drop n := by
    by_cases h : n ≤ (order cs).length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]
  simp [selectCtx, rust, selectorSelect, Nat.min_le_right, ← List.map_take, ← List.map_drop, h1, h2]

theorem topK_source (fm : FloatModel F) : constV fm topKCandidates = .some (usz 50) := rfl

end Bridge
