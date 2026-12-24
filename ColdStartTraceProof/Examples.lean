import ColdStartTraceProof.Trace

/-!
Two runs that tell the statements of this module from weaker ones. Both are on `f64` and run the parsed code.

* `twins`: one ID stands at two places in the list, and the clock gives a young age at one tick only. Which of the two posts is lifted
  depends on that tick. The post that is not lifted would pass at some tick of the call, so `ColdStartClosureProof.PassedIn` holds
  for it too. Its own reading rules it out.
* `rolling`: the range of the target place has two numbers. The recorded one is the draw at the first tick.
-/
namespace ColdStartTraceProof
open ColdProof
open ColdStartClosureProof (asks PassedIn)
open Bridge (Val)
open ColdStartSelection (Binary64 Returns calm hour mean post big falling high published defaults counts_of)

/-- If one post passes at the age of its own reading, it is the lifted one, with the drawn rank. The Beta samples do not matter. -/
theorem one_passes {F : Type} (W : World F) (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F))
    (xs : List F) (hc : cs.length = xs.length) (hf : Counts cs) (tp : q.topic_ids = []) (op : opens p xs.length = true) (k : 1 ≤ p.topK)
    (t i : Nat) (only_one : eligible W p q.understood_languages cs xs (own W p cs (t + 1)) = [i]) :
    ∃ o t', coldStartFn W (input q cs xs) t = .ok (Outcome.enc o) t' ∧ o.lift = some (i, drawn W p xs.length t) ∧
      t + 1 + cs.countP (asks W p) ≤ t' := by
  obtain ⟨o, t', run, ex⟩ := exact_run W h tb cs xs hc hf t
  rcases ex with ⟨_, draw, up, _, rfl⟩ | ⟨shut, _⟩
  · refine ⟨_, t', run, ?_, up⟩
    have picked : pick W p xs draw (eligible W p q.understood_languages cs xs (own W p cs (t + 1))) = some i := by
      rw [only_one]
      exact draws_idle W h.total (e := [i]) k draw
    simp only [lifted, picked]
  · exact absurd ⟨tp, op⟩ shut

/-! ## One ID at two places -/

/-- Every age is a nanosecond over two hours, except at tick `u`. -/
def once (u : Nat) : World Float := { calm hour mean with age := fun t _ => if t = u then some 0 else some 7200000000001 }

theorem once_laws (u : Nat) : Laws (once u) :=
  Binary64.laws (pow := fun x _ => x) ⟨rfl, rfl, fun _ lo _ h => ⟨Nat.le_refl lo, h⟩⟩

/-- 18 posts in score order. The first and the 17th are the same post, by a small account. The accounts of the others are over the cap,
so the code does not ask for their age. -/
def twins : List (Post Float) := (List.range 18).map fun i => if i = 0 ∨ i = 16 then post 0 300 40 2 else big i

/-- The query of the examples: every switch at its default. -/
def plain (W : World Float) : Query Float := { params := defaults W }

theorem twins_run (u i : Nat)
    (only_one : eligible (once u) (published (once u).fm) none twins (falling 18) (own (once u) (published (once u).fm) twins 1) = [i])
    (two : twins.countP (asks (once u) (published (once u).fm)) = 2) :
    ∃ o t', coldStartFn (once u) (input (plain (once u)) twins (falling 18)) 0 = .ok (Outcome.enc o) t' ∧ o.lift = some (i, 15) ∧ 3 ≤ t' := by
  have wide : opens (published (once u).fm) (falling 18).length = true :=
    (ColdStartSelection.published_rank (once u).fm (falling 18).length).1.mpr (by decide)
  have some' : slotLo (published (once u).fm) (falling 18).length < slotHi (published (once u).fm) (falling 18).length := by
    have both : (published (once u).fm).enabled = true ∧
        slotLo (published (once u).fm) (falling 18).length < slotHi (published (once u).fm) (falling 18).length := by
      simpa [opens] using wide
    exact both.2
  obtain ⟨lo, hi⟩ := (once_laws u).slot 0 _ _ some'
  have rank : drawn (once u) (published (once u).fm) (falling 18).length 0 = 15 :=
    ((ColdStartSelection.published_rank (once u).fm (falling 18).length).2 _ lo hi).1
  obtain ⟨o, t', run, e, up⟩ := one_passes (once u) (once_laws u) (q := plain (once u)) (ColdStartSelection.defaults_table (once u)) twins
    (falling 18) rfl (counts_of (by decide +kernel)) rfl wide (Nat.le_succ 1) 0 i only_one
  rw [two] at up
  rw [rank] at e
  exact ⟨o, t', run, e, up⟩

/-- `settle` of `ColdStartSelection.lean`, for the eligible posts. -/
macro "decide_eligible" : tactic => `(tactic|
  (simp only [eligible, gates, placed, place, cutoff, order, ForYou.ScoreBounds.sort_fuel]
   decide +kernel))

theorem twins_first : eligible (once 1) (published (once 1).fm) none twins (falling 18)
    (own (once 1) (published (once 1).fm) twins 1) = [0] := by decide_eligible
theorem twins_second : eligible (once 2) (published (once 2).fm) none twins (falling 18)
    (own (once 2) (published (once 2).fm) twins 1) = [16] := by decide_eligible

/-- The post at place 0 passes every gate with the age that the clock gives at tick 2, -/
theorem twins_other_tick : gates (once 2) (published (once 2).fm) none (falling 18) (post 0 300 40 2) 0 ((once 2).age 2 0) = true := by
  decide_eligible
/-- but not with the age that it was given. -/
theorem twins_own_tick : gates (once 2) (published (once 2).fm) none (falling 18) (post 0 300 40 2) 0
    ((once 2).age (turn (once 2) (published (once 2).fm) twins 1 0) 0) = false := by decide_eligible

/-! ## A range with two places -/

/-- `random_range` goes through its range, one number for each tick. -/
def rolling : World Float := { calm hour mean with slot := fun t lo hi => lo + t % (hi - lo) }

theorem rolling_laws : Laws rolling :=
  Binary64.laws (pow := fun x _ => x) ⟨rfl, rfl, fun t lo hi h => by
    have m := Nat.mod_lt t (Nat.sub_pos_of_lt h)
    show lo ≤ lo + t % (hi - lo) ∧ lo + t % (hi - lo) < hi
    generalize t % (hi - lo) = r at m ⊢
    omega⟩

/-- The defaults, but the target is one of the first two places. -/
def topTwo : Switches Float := { published rolling.fm with slotMin := 0, slotMax := 2 }
def topTwoQuery : Query Float :=
  { params := ("ColdStartSlotMin", .int .u32 0) :: ("ColdStartSlotMax", .int .u32 2) :: defaults rolling }

theorem topTwo_table : Table topTwoQuery.params topTwo := by
  constructor <;> first | rfl | simp [topTwo, published]

theorem rolling_run (t : Nat)
    (only_one : eligible rolling topTwo none high (falling 18) (own rolling topTwo high (t + 1)) = [0]) :
    ∃ o t', coldStartFn rolling (input topTwoQuery high (falling 18)) t = .ok (Outcome.enc o) t' ∧
      o.lift = some (0, drawn rolling topTwo 18 t) := by
  obtain ⟨o, t', run, e, _⟩ := one_passes rolling rolling_laws (q := topTwoQuery) topTwo_table high (falling 18) rfl
    (counts_of (by decide +kernel)) rfl (by decide +kernel) (Nat.le_succ 1) t 0 only_one
  exact ⟨o, t', run, e⟩

theorem rolling_zero : eligible rolling topTwo none high (falling 18) (own rolling topTwo high 1) = [0] := by decide_eligible
theorem rolling_one : eligible rolling topTwo none high (falling 18) (own rolling topTwo high 2) = [0] := by decide_eligible
end ColdStartTraceProof
