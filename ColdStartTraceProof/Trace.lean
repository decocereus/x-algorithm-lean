import ColdStartTraceProof.Run

/-!
What a call of `apply_with_decisions` promises, with the reading of the lifted post and the number that was drawn.
`ColdStartClosureProof.InCall` stays as it is. `Traced` holds it and adds the two links.
-/
namespace ColdStartTraceProof
open ColdProof
open ColdStartClosureProof (asks InCall ClockIn gates_asks lifted_mem lifted_nobody lifted_in_call unchanged_in_call)
open Bridge (Val)
variable {F : Type} (W : World F)

/-- The arguments of `apply_with_decisions`. -/
abbrev input (q : Query F) (cs : List (Post F)) (xs : List F) : List (Val F) := [scorer, q.enc, .list (cs.map Post.enc), flts xs]

/-- The post at place `i` was lifted with rank `r`, in a call from tick `t` to tick `t'`. -/
structure Lifted (p : Switches F) (q : Query F) (cs : List (Post F)) (xs : List F) (t t' i r : Nat) : Prop where
  /-- The range is not empty. -/
  range : slotLo p xs.length < slotHi p xs.length
  /-- The recorded rank is the number that `random_range` gave at the first tick. -/
  rank : r = drawn W p xs.length t
  /-- The parsed `cold_start_target` returned that number at that tick, with the score that was aimed at. -/
  target : targetFn W [knobs p q.understood_languages, flts xs] t =
    .ok (.some (.tup [usz r, .flt (nth W (ranked W xs) r)])) (t + 1)
  /-- The clock was read at tick `u` for this place in the list, the parsed code makes that reading, and with the age `a` that it gave the
  post passes every gate. -/
  read : ∃ c u a, ReadAt W p cs (t + 1) u i c ∧ u < t' ∧ AsksClock W (input q cs xs) t u c.tweet_id ∧
    W.age u c.tweet_id = some a ∧ a ≤ p.maxAgeSecs * 1000000000 ∧
    c.in_reply_to_tweet_id = none ∧ c.retweeted_tweet_id = none ∧
    (∃ n, c.author_followers_count = some n ∧ n ≤ p.followerCap) ∧ rightArm W p c = true ∧
    (∃ k, place W xs i = some k ∧ k < cutoff W p xs) ∧
    (∃ v, c.view_count_on_home = some v ∧ v < p.impressions) ∧
    (∀ ls l, viewerLanguages q.understood_languages = some ls → c.language_code = some l → normal l ∈ ls)

/-- The promise of a call that starts at tick `t`, returns at tick `t'` and gives `o`. -/
structure Traced (p : Switches F) (q : Query F) (cs : List (Post F)) (xs : List F) (t t' : Nat) (o : Outcome F) : Prop where
  /-- One place for a lift, its new score, all other scores as they were, and the older statements about gates and range. -/
  base : InCall W p q cs xs t t' o
  /-- The lifted post, its own reading, its gates and its rank. -/
  own : ∀ i r, o.lift = some (i, r) → Lifted W p q cs xs t t' i r
  /-- The parsed `lift_to_rank` answers with the drawn number for the lifted post, -/
  answer : ∀ i r s, o.lift = some (i, r) →
    liftToRankFn W [o.enc, usz i] s = .ok (.some (.int .u32 (drawn W p xs.length t : Nat))) s
  /-- with `None` for every other place, -/
  silence : ∀ j s, (∀ r, o.lift ≠ some (j, r)) → liftToRankFn W [o.enc, usz j] s = .ok .none s
  /-- and so with a number for at most one place. -/
  one : ∀ i j v w s, liftToRankFn W [o.enc, usz i] s = .ok (.some v) s → liftToRankFn W [o.enc, usz j] s = .ok (.some w) s → i = j
  /-- If it was looking and lifted nothing, every post fails a gate at the age of its own turn. -/
  missed : o.lift = none → q.topic_ids = [] → opens p xs.length = true → ∀ i c, cs[i]? = some c →
    gates W p q.understood_languages xs c i (W.age (turn W p cs (t + 1) i) c.tweet_id) = false

/-- The recorded rank is the target place. -/
theorem lifted_rank {p : Switches F} {langs : Option (List String)} {cs : List (Post F)} {xs : List F} {rank : Nat}
    {ages : Nat → Option Nat} {draw : Nat → F} {i r : Nat} (e : (lifted W p langs cs xs rank ages draw).lift = some (i, r)) :
    r = rank := by
  unfold lifted at e
  cases k : pick W p xs draw (eligible W p langs cs xs ages) with
  | none => rw [k] at e; cases e
  | some j => rw [k] at e; cases e; rfl

theorem own_in {p : Switches F} {cs : List (Post F)} {t t' : Nat} (up : t + 1 + cs.countP (asks W p) ≤ t') :
    ClockIn W p cs t t' (own W p cs (t + 1)) := by
  intro i c hi
  refine ⟨turn W p cs (t + 1) i, own_at W hi, ?_, fun a => ?_⟩
  · unfold turn
    omega
  · have r : ReadAt W p cs (t + 1) (turn W p cs (t + 1) i) i c := ⟨hi, a, rfl⟩
    exact Nat.lt_of_lt_of_le (ReadAt.last W r) up

theorem exact_in_call (h : Laws W) {p : Switches F} {q : Query F} {cs : List (Post F)} {xs : List F} (hc : cs.length = xs.length)
    {t t' : Nat} {o : Outcome F}
    (ex : Exact W p q.understood_languages cs xs (q.topic_ids = [] ∧ opens p xs.length = true) t t' o) : InCall W p q cs xs t t' o := by
  rcases ex with ⟨⟨tp, op⟩, draw, up, _, rfl⟩ | ⟨shut, e, rfl⟩
  · obtain ⟨en, c⟩ : p.enabled = true ∧ slotLo p xs.length < slotHi p xs.length := by simpa [opens] using op
    obtain ⟨lo, hi⟩ := h.slot t _ _ c
    exact lifted_in_call W h hc tp en lo hi (by omega) (own_in W up)
  · exact unchanged_in_call W (Nat.le_of_eq e.symm) shut

/-- **The parsed `apply_with_decisions` returns, and `Traced` holds.** -/
theorem traced_run (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', coldStartFn W (input q cs xs) t = .ok (Outcome.enc o) t' ∧ Traced W p q cs xs t t' o := by
  obtain ⟨o, t', run, ex⟩ := exact_run W h tb cs xs hc hf t
  have base := exact_in_call W h hc ex
  have small := ColdStartSelection.rank_small W tb base.base
  have rank : ∀ i r, o.lift = some (i, r) → r = drawn W p xs.length t := by
    intro i r e
    rcases ex with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact lifted_rank W e
    · cases e
  have silence : ∀ j s, (∀ r, o.lift ≠ some (j, r)) → liftToRankFn W [o.enc, usz j] s = .ok .none s := by
    intro j s other
    rw [ColdStartSelection.lift_answers W o j s small]
    cases e : o.lift with
    | none => rfl
    | some l =>
      obtain ⟨k, r⟩ := l
      have ne : ¬ k = j := fun x => other r (by rw [e, x])
      simp [optV, ne]
  refine ⟨o, t', run, base, ?_, ?_, silence, ?_, ?_⟩
  · intro i r e
    have rk := rank i r e
    rcases ex with ⟨look, draw, up, _, rfl⟩ | ⟨_, _, rfl⟩
    · have c : slotLo p xs.length < slotHi p xs.length := by
        have both : p.enabled = true ∧ slotLo p xs.length < slotHi p xs.length := by simpa [opens] using look.2
        exact both.2
      obtain ⟨c', hi, g⟩ := (eligible_mem W).mp (lifted_mem W h e)
      rw [own_at W hi] at g
      have a := gates_asks W g
      have read : ReadAt W p cs (t + 1) (turn W p cs (t + 1) i) i c' := ⟨hi, a, rfl⟩
      obtain ⟨reply, repost, few, _, ⟨n, age, young⟩, high, views, reads⟩ := (ColdStartSelection.gates_iff W).mp g
      simp only [asks, Bool.and_eq_true] at a
      refine ⟨c, rk, ?_, c', turn W p cs (t + 1) i, n, read, Nat.lt_of_lt_of_le (ReadAt.last W read) up,
        (asks_clock W h tb cs xs hc hf t _ _).mpr ⟨look, i, c', read, rfl⟩, age, young, reply, repost, few, a.2, high, views, reads⟩
      rw [rk]
      exact target_drawn W h p q.understood_languages xs t c
    · cases e
  · intro i r s e
    refine (ColdStartSelection.lift_answers W o i s small).trans ?_
    simp [e, optV, ← rank i r e]
  · intro i j v w s x y
    have found : ∀ k z, liftToRankFn W [o.enc, usz k] s = .ok (.some z) s → ∃ r, o.lift = some (k, r) := by
      intro k z e
      apply Classical.byContradiction
      intro no
      rw [silence k s fun r l => no ⟨r, l⟩] at e
      cases e
    obtain ⟨r, a⟩ := found i v x
    obtain ⟨r', b⟩ := found j w y
    exact congrArg Prod.fst (Option.some.inj (a.symm.trans b))
  · intro e tp op i c hi
    rcases ex with ⟨_, draw, _, _, rfl⟩ | ⟨shut, _, _⟩
    · have nobody := lifted_nobody W e
      cases g : gates W p q.understood_languages xs c i (W.age (turn W p cs (t + 1) i) c.tweet_id) with
      | false => rfl
      | true =>
        have m : i ∈ eligible W p q.understood_languages cs xs (own W p cs (t + 1)) :=
          (eligible_mem W).mpr ⟨c, hi, (congrArg (gates W p q.understood_languages xs c i) (own_at W hi)).trans g⟩
        rw [nobody] at m
        cases m
    · exact absurd ⟨tp, op⟩ shut

/-- Two results with the same encoding recorded the same lift. -/
theorem enc_lift {a b : Outcome F} (e : a.enc = b.enc) : a.lift = b.lift := by
  have l := e
  simp only [Outcome.enc, Val.struct.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at l
  have l := l.2
  cases ha : a.lift with
  | none =>
    cases hb : b.lift with
    | none => rfl
    | some y => rw [ha, hb] at l; simp [optV] at l
  | some x =>
    cases hb : b.lift with
    | none => rw [ha, hb] at l; simp [optV] at l
    | some y =>
      rw [ha, hb] at l
      obtain ⟨i, r⟩ := x
      obtain ⟨j, s⟩ := y
      simp only [optV, usz, Val.some.injEq, Val.struct.injEq, List.cons.injEq, Prod.mk.injEq, Val.int.injEq, true_and, and_true,
        Int.ofNat_inj] at l
      rw [l.1, l.2]
end ColdStartTraceProof
