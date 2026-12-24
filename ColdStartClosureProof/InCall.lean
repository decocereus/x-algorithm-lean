import ColdStartClosureProof.Run
import ColdStartSelection

/-!
What a call of `apply_with_decisions` promises when the ages have to be read in that call. `ColdStartSelection.Contract` stays
as it is, because reviewed work depends on it. `InCall` holds it and adds the ticks.
-/
namespace ColdStartClosureProof
open ColdProof
variable {F : Type} (W : World F)

/-- Post `i` passed every gate, with an age that the clock gave at a tick `u` of this call: `t ≤ u < t'`. Below, an age
of this call means that. Draws use ticks too, so this does not say that tick `u` was the reading for post `i`. -/
def PassedIn (p : Switches F) (langs : Option (List String)) (cs : List (Post F)) (xs : List F) (t t' i : Nat) : Prop :=
  ∃ c u, cs[i]? = some c ∧ t ≤ u ∧ u < t' ∧ gates W p langs xs c i (W.age u c.tweet_id) = true

/-- The promise of a call that starts at tick `t`, returns at tick `t'` and gives `o`. -/
structure InCall (p : Switches F) (q : Query F) (cs : List (Post F)) (xs : List F) (t t' : Nat) (o : Outcome F) : Prop where
  /-- One place for a lift, its rank, its new score, and all other scores as they were. -/
  base : ColdStartSelection.Contract W p q cs xs o
  ticks : t ≤ t'
  /-- The lifted post passed every gate at an age of this call. -/
  passed : ∀ i r, o.lift = some (i, r) → PassedIn W p q.understood_languages cs xs t t' i
  /-- If it was looking and lifted nothing, no post passed at the ages of this call that `ages` gives. -/
  missed : o.lift = none → q.topic_ids = [] → opens p xs.length = true → ∃ ages, ClockIn W p cs t t' ages ∧
    ∀ i c, cs[i]? = some c → gates W p q.understood_languages xs c i (ages i) = false

/-- The lifted post is one of those that passed. -/
theorem lifted_mem (h : Laws W) {p : Switches F} {langs : Option (List String)} {cs : List (Post F)} {xs : List F} {rank : Nat}
    {ages : Nat → Option Nat} {draw : Nat → F} {i r : Nat} (e : (lifted W p langs cs xs rank ages draw).lift = some (i, r)) :
    i ∈ eligible W p langs cs xs ages := by
  unfold lifted at e
  cases k : pick W p xs draw (eligible W p langs cs xs ages) with
  | none => rw [k] at e; cases e
  | some j => rw [k] at e; cases e; exact pick_mem W h k

/-- If nothing is lifted, nothing passed. -/
theorem lifted_nobody {p : Switches F} {langs : Option (List String)} {cs : List (Post F)} {xs : List F} {rank : Nat}
    {ages : Nat → Option Nat} {draw : Nat → F} (e : (lifted W p langs cs xs rank ages draw).lift = none) :
    eligible W p langs cs xs ages = [] := by
  unfold lifted at e
  cases k : pick W p xs draw (eligible W p langs cs xs ages) with
  | none => exact (pick_none W).mp k
  | some j => rw [k] at e; cases e

theorem unchanged_in_call {p : Switches F} {q : Query F} {cs : List (Post F)} {xs : List F} {t t' : Nat} (up : t ≤ t')
    (n : ¬ (q.topic_ids = [] ∧ opens p xs.length = true)) : InCall W p q cs xs t t' ⟨xs, none⟩ where
  base := ColdStartSelection.unchanged_contract W n
  ticks := up
  passed _ _ e := by cases e
  missed _ a b := absurd ⟨a, b⟩ n

theorem lifted_in_call (h : Laws W) {p : Switches F} {q : Query F} {cs : List (Post F)} {xs : List F}
    (hc : cs.length = xs.length) (tp : q.topic_ids = []) (en : p.enabled = true) {rank : Nat} (lo : slotLo p xs.length ≤ rank)
    (hi : rank < slotHi p xs.length) {t t' : Nat} (up : t ≤ t') {ages : Nat → Option Nat} {draw : Nat → F}
    (ca : ClockIn W p cs t t' ages) :
    InCall W p q cs xs t t' (lifted W p q.understood_languages cs xs rank ages draw) := by
  refine ⟨ColdStartSelection.lifted_contract W h hc tp en lo hi (clockIn_clock W ca), up, ?_, ?_⟩
  · intro i r e
    obtain ⟨c, ci, g⟩ := (eligible_mem W).mp (lifted_mem W h e)
    obtain ⟨u, a, l, b⟩ := ca i c ci
    have b := b (gates_asks W g)
    rw [a] at g
    exact ⟨c, u, ci, l, b, g⟩
  · intro e _ _
    refine ⟨ages, ca, fun i c ci => ?_⟩
    have none_passed := lifted_nobody W e
    cases g : gates W p q.understood_languages xs c i (ages i) with
    | false => rfl
    | true =>
      have m := (eligible_mem W).mpr ⟨c, ci, g⟩
      rw [none_passed] at m
      cases m

/-- **The parsed `apply_with_decisions` returns and keeps the promise**, for any clock, also one that moves during the call. -/
theorem cold_start_in_call (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      InCall W p q cs xs t t' o := by
  obtain ⟨o, t', up, run, s⟩ := cold_start_up W h tb cs xs hc hf t
  refine ⟨o, t', run, ?_⟩
  split at s
  · rename_i g
    obtain ⟨ages, draw, rank, lo, hi, ca, _, rfl⟩ := s
    have en : p.enabled = true := by have := g.2; simp [opens] at this; exact this.1
    exact lifted_in_call W h hc g.1 en lo hi up ca
  · rename_i g
    subst s
    exact unchanged_in_call W up g
end ColdStartClosureProof
