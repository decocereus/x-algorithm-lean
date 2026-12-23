import SlotProof.Slots

/-!
**`UserAdLoad`: which of the planned slots stay.** From the texts of `for_page` and `thin`, for a load without page tiers.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} {R : Reads X}

/-- `UserAdLoad` without page tiers. `keep` is a float. -/
structure Load where
  keep : Nat
  spacing : Option Nat := none
  even : Bool := false
  first : Nat := 0
  protect : Bool := false
  seed : Nat := 0
  state : Option String := none

def Load.val (l : Load) : Val X := .struct "UserAdLoad" [("keep_rate", .flt l.keep true), ("spacing", opt (l.spacing.map nat)), ("even_spread", .bool l.even), ("first_slot", nat l.first),
  ("protect_first", .bool l.protect), ("seed", nat l.seed), ("state", opt (l.state.map .str)), ("page", .none)]

theorem Load.free (l : Load) : (l.val : Val X).holds true false = false := by obtain ⟨_, a, _, _, _, _, b⟩ := l; cases a <;> cases b <;> rfl
theorem Load.look (l : Load) : (l.val : Val X).borrow = l.val := by obtain ⟨_, a, _, _, _, _, b⟩ := l; cases a <;> cases b <;> rfl

theorem Load.leave (l : Load) : leave (l.val : Val X) = l.val := leave_free l.free
theorem Load.fields (l : Load) : borrowFields [("keep_rate", .flt l.keep true), ("spacing", opt (l.spacing.map nat)), ("even_spread", .bool l.even), ("first_slot", nat l.first),
    ("protect_first", .bool l.protect), ("seed", nat l.seed), ("state", opt (l.state.map .str)), ("page", .none)] = ([("keep_rate", .flt l.keep true), ("spacing", opt (l.spacing.map nat)), ("even_spread", .bool l.even), ("first_slot", nat l.first),
    ("protect_first", .bool l.protect), ("seed", nat l.seed), ("state", opt (l.state.map .str)), ("page", .none)] : List (String × Val X)) := by
  have := l.look (X := X); simpa [Load.val, Val.borrow] using this

theorem flt_ge (a b : Nat) : binary R ">=" (.flt a true) (.flt b true) = .ok (.bool (R.floatOrder true a b == some .gt || R.floatOrder true a b == some .eq)) := by
  simp only [binary, isOrder, compared, String.reduceEq, or_true, decide_true, ite_true, ite_false, Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true, Bool.not_false]
theorem flt_lt (a b : Nat) : binary R "<" (.flt a true) (.flt b true) = .ok (.bool (R.floatOrder true a b == some .lt)) := by
  simp only [binary, isOrder, compared, String.reduceEq, true_or, or_true, decide_true, ite_true, ite_false, Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_eq_true]
  rfl

/-- `keep_rate >= 1.0`: the load asks for all slots. So for `UserAdLoad::default()`. -/
def Load.whole (R : Reads X) (l : Load) : Bool := R.floatOrder true l.keep (R.literal 10 1) == some .gt || R.floatOrder true l.keep (R.literal 10 1) == some .eq

theorem page_runs (l : Load) (posts : Val X) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (n+20)) "UserAdLoad" "user_load" Src.forPage [l.val, posts] (f :: s) = .ok l.val (f :: s) := by
  have e := l.leave (X := X)
  simp only [Src.forPage, Load.val] at *
  generalize opt (l.spacing.map nat) = a at *
  generalize opt (l.state.map .str) = b at *
  sums [ite_true, e]

/-- `unit_hash` gives a float. -/
def Hashes (R : Reads X) : Prop := ∀ a b : Nat, ∃ h, (R.function "unit_hash" [nat a, nat b]).borrow = .flt h true

/-- **`thin` keeps some of the slots, in their order.** -/
theorem thin_runs (hash : Hashes R) (l : Load) (slots : List Nat) (few : slots.length < 2 ^ 62) :
    ∃ kept, List.Sublist kept slots ∧ (l.whole R = true → kept = slots) ∧ ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+30)) "UserAdLoad" "user_load" Src.thin [l.val, .list (slots.map nat)] (f :: s) = .ok (.list (kept.map nat)) (f :: s) := by
  have e := l.leave (X := X)
  have e' := l.fields (X := X)
  have hw : l.whole R = (R.floatOrder true l.keep (R.literal 10 1) == some .gt || R.floatOrder true l.keep (R.literal 10 1) == some .eq) := rfl
  simp only [Src.thin, Load.val] at *
  generalize opt (l.spacing.map nat) = a at *
  have z0 : (small ((slots.length : Int) - (slots.length : Int)) false : Res (Val X)) = .ok (nat 0) := small_is (by omega) (by omega)
  cases w : l.whole R with
  | true =>
    refine ⟨slots, .refl _, fun _ => rfl, fun n f s => ?_⟩
    cases hs : l.state <;> simp only [hs, opt, Option.map_none, Option.map_some] at e e' ⊢ <;> sums [ite_true, e, e', flt_ge, ← hw, w, List.length_map, z0]
  | false =>
    let ok : Nat → Bool := fun k => (l.protect && decide (k = 0)) || match (R.function "unit_hash" [nat l.seed, nat k]).borrow with | .flt h _ => R.floatOrder true h l.keep == some .lt | _ => false
    let kept : List Nat := (slots.zipIdx.filter fun p => ok p.2).map (·.1)
    have sub : List.Sublist kept slots := by
      have := (List.filter_sublist (p := fun p : Nat × Nat => ok p.2) (l := slots.zipIdx)).map (·.1)
      rwa [List.zipIdx_map_fst] at this
    refine ⟨kept, sub, fun h => Bool.noConfusion h, fun n f s => ?_⟩
    have less := sub.length_le
    have fl : ((slots.map nat).zipIdx.map fun p : Val X × Nat => (.tup [.int p.2 false, p.1] : Val X)).filter (fun v : Val X => match v with | .tup [.int k _, _] => ok k.toNat | _ => false) = (slots.zipIdx.filter fun p => ok p.2).map fun p => (.tup [nat p.2, nat p.1] : Val X) := by
      rw [List.zipIdx_map, List.map_map, List.filter_map]; rfl
    have back : ((slots.zipIdx.filter fun p => ok p.2).map fun p => (.tup [nat p.2, nat p.1] : Val X)).map (fun v : Val X => match v with | .tup [_, w] => w | _ => .none) = kept.map nat := by
      rw [List.map_map, List.map_map]; rfl
    have z1 : (small ((slots.length : Int) - (kept.length : Int)) false : Res (Val X)) = .ok (nat (slots.length - kept.length)) := small_is (by omega) (by omega)
    cases hs : l.state <;> simp only [hs, opt, Option.map_none, Option.map_some] at e e' ⊢ <;> sums [ite_true, e, e', flt_ge, ← hw, w, List.length_map]
    all_goals
      rw [split_all (b := fun v => match v with | .tup [.int k _, _] => ok k.toNat | _ => false)]
      · sums [fl, z1, List.length_map]
        rw [mapM_all (g := fun v => match v with | .tup [_, w] => w | _ => .none)]
        · sums [z1, List.length_map, back]
          try done
        · intro v h; obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; sums [ite_true]
      · intro v h
        obtain ⟨⟨w, k⟩, m, rfl⟩ := List.mem_map.1 h
        have hk := List.snd_lt_of_mem_zipIdx m
        obtain ⟨u, eh⟩ := hash l.seed k
        have cast_ : castTo R "u64" (.int k false : Val X) = .ok (nat k) := by show Except.ok (Val.int (wrap (k : Int) 64 false) false) = _; rw [show wrap (k : Int) 64 false = k by unfold wrap; simp at hk ⊢; omega]
        obtain ⟨a', rfl⟩ : ∃ a : Nat, w = nat a := by rw [List.zipIdx_map] at m; obtain ⟨p, -, e⟩ := List.mem_map.1 m; exact ⟨p.1, (congrArg Prod.fst e).symm⟩
        have okk : ok k = (l.protect && decide (k = 0) || R.floatOrder true u l.keep == some .lt) := by simp only [ok, eh]
        cases hp : l.protect with
        | false =>
          simp only [hp, Bool.false_and, Bool.false_or] at okk e e' ⊢
          sums [cast_, eh, flt_lt, okk, e, e']
        | true =>
          simp only [hp, Bool.true_and] at okk e e' ⊢
          by_cases k0 : (k : Int) = 0
          · obtain rfl : k = 0 := by omega
            have okk : ok 0 = true := by rw [okk]; rfl
            sums [e, e', decide_true, okk]
          · rw [show decide (k = 0) = false by simpa using k0] at okk
            sums [cast_, eh, flt_lt, okk, e, e', k0, decide_false, Bool.false_or]
end SlotProof
