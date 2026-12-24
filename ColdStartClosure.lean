import ColdStartClosureProof.Rank

/-!
# Author cold start: the age is from the call, and the rank comes back

`ColdStartSelection.contract` says that a lifted post passed the age gate at *some* reading of the clock. If the clock moves, that is
less than what the code does. The theorems here are about the same parsed text and close that gap.

* `in_call`: the parsed `apply_with_decisions` starts at tick `t` and returns at a tick `t' ≥ t`. At most one post is lifted. It passed
  every gate with the age that the clock gives at a tick `u` with `t ≤ u < t'`. If the code looked and lifted nothing, no post passed at the ages of this call.
* `lifted_gates`: the gates of the lifted post, one by one, with that age.
* `no_age_no_lift`: if the clock gives no age that is young enough from the start of the call on, nothing is lifted, whatever it gave before.
  The older contract does not say this.
* `recorded_rank`: the parsed `lift_to_rank` gives the recorded rank for that post and nothing for any other.
* `returned_rank`: the parsed `Scorer::run`, `VMRanker::score` and `update` around it. If that stage returns, at most one post has a
  `cold_start_lift_to_rank`. It is the post that the cold start of this stage lifted, and the number is the recorded rank.
* `later_updates_keep_rank`: the parsed `update` of the other four scorers does not write that field.
* `rank_is_not_a_place`: the rank names the score that was aimed at. The post can end before that place or after it.

So "the stated lift rank" is proved in one reading, the recorded number, and refuted in the other, the final place.

A tick counts the readings of the clock and the draws, as `ColdProof/Semantics.lean` defines it. What the clock gives at each tick is
arbitrary. The theorems place the age in the call. They do not say that tick `u` was the reading for that post, or that the rank is
the number that the draw gave. `notes/ColdStartClosure.md` lists the assumptions and limits.
-/
namespace ColdStartClosure
open ColdStartClosureProof
open Bridge (Rs Val)

section
open ColdProof
variable {F : Type} (W : World F)

/-! ## 1. One call -/

/-- **The parsed `apply_with_decisions` returns, and `InCall` holds**: at most one lift, all gates at an age of this call, a rank in
the drawn range, and the score at that rank as the target. This is for any clock, draws, author rules, number format and switch values. -/
theorem in_call (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      InCall W p q cs xs t t' o :=
  cold_start_in_call W h tb cs xs hc hf t

/-- **Every gate of the lifted post.** `rightArm` lets everyone pass if the viewer is in neither test group. A post with an unknown
follower count, view count or age is never lifted. -/
theorem lifted_gates {p : Switches F} {q : Query F} {cs : List (Post F)} {xs : List F} {t t' : Nat} {o : Outcome F}
    (C : InCall W p q cs xs t t' o) {i r : Nat} (e : o.lift = some (i, r)) :
    ∃ c u a, cs[i]? = some c ∧ t ≤ u ∧ u < t' ∧ W.age u c.tweet_id = some a ∧ a ≤ p.maxAgeSecs * 1000000000 ∧
      c.in_reply_to_tweet_id = none ∧ c.retweeted_tweet_id = none ∧
      (∃ n, c.author_followers_count = some n ∧ n ≤ p.followerCap) ∧ rightArm W p c = true ∧
      (∃ k, place W xs i = some k ∧ k < cutoff W p xs) ∧
      (∃ v, c.view_count_on_home = some v ∧ v < p.impressions) ∧
      (∀ ls l, viewerLanguages q.understood_languages = some ls → c.language_code = some l → normal l ∈ ls) := by
  obtain ⟨c, u, hc, lo, up, g⟩ := C.passed i r e
  obtain ⟨reply, repost, small, _, ⟨a, age, young⟩, high, views, reads⟩ := (ColdStartSelection.gates_iff W).mp g
  have s := gates_asks W g
  simp only [asks, Bool.and_eq_true] at s
  exact ⟨c, u, a, hc, lo, up, age, young, reply, repost, small, s.2, high, views, reads⟩

/-- **A reading from before the call does not count.** If no age that the clock gives from tick `t` on is young enough, a call that starts
at `t` lifts nothing and changes no score. -/
theorem no_age_no_lift (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) (old : ∀ u id, t ≤ u → fresh p (W.age u id) = false) :
    ∃ o t', coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      o.lift = none ∧ o.scores = xs := by
  obtain ⟨o, t', run, C⟩ := in_call W h tb cs xs hc hf t
  have n : o.lift = none := by
    cases e : o.lift with
    | none => rfl
    | some l =>
      obtain ⟨i, r⟩ := l
      obtain ⟨c, u, a, _, lo, _, age, young, _⟩ := lifted_gates W C e
      have no := old u c.tweet_id lo
      rw [age] at no
      simp [fresh, young] at no
  exact ⟨o, t', run, n, List.ext_getElem? fun j => C.base.kept j fun r e => by rw [n] at e; cases e⟩

/-- **The parsed `lift_to_rank`**, asked about the result of such a call: the recorded rank for the lifted post and `None` for every other. -/
theorem recorded_rank {p : Switches F} {q : Query F} (tb : Table q.params p) {cs : List (Post F)} {xs : List F} {t t' : Nat}
    {o : Outcome F} (C : InCall W p q cs xs t t' o) (i s : Nat) :
    liftToRankFn W [o.enc, usz i] s =
      .ok (optV (fun r : Nat => .int .u32 (r : Int)) (o.lift.bind fun l => if l.1 = i then some l.2 else none)) s :=
  ColdStartSelection.lift_answers W o i s (ColdStartSelection.rank_small W tb C.base)

/-- **The recorded rank is not a final place.** At the published defaults the parsed code can record rank 15 for a post that ends
first, and for a raised post that ends at index 16. This refutes the other reading of "assigns the stated lift rank". -/
theorem rank_is_not_a_place :
    (∃ cs xs ys i r, ColdStartSelection.Returns ColdStartSelection.hour ColdStartSelection.mean cs xs none ys (some (i, r)) ∧
      ∃ k, place (ColdStartSelection.calm ColdStartSelection.hour ColdStartSelection.mean) ys i = some k ∧ k < r) ∧
    (∃ cs xs ys i r, ColdStartSelection.Returns ColdStartSelection.hour ColdStartSelection.mean cs xs none ys (some (i, r)) ∧
      ∃ k, place (ColdStartSelection.calm ColdStartSelection.hour ColdStartSelection.mean) ys i = some k ∧ r < k) :=
  ⟨ColdStartSelection.not_the_rank, ColdStartSelection.not_the_rank'⟩
end

/-! ## 2. The posts that come back -/

section
open OutcomeProof
variable {F : Type} {O : Outside F} {q : Req F} {cs : List (Cand F)} {p : ColdProof.Switches F} {k : Knobs F}

/-- **From the cold start to the returned posts.** The parsed `Scorer::run`, `score`, `update_all` and `update` of `VMRanker` are run
together. `o` is what the parsed `apply_with_decisions` gave when it was called at the tick at which the stage started, and `t₁` is the
tick at which that call returned. The stage cannot be `stuck`. If it returns, then for any reply or failure of the ranker

* `Kept`: the posts are the same, in the same order;
* `Ranked`: at most one has a rank. It passed every gate at an age of that call, the rank is in the drawn range, and the target
  was the score at that rank. A recorded lift always arrives. -/
theorem returned_rank (S : RankerOutcome.Setting O q cs p k) (b : Built) (st : Val F) (t : Past F) :
    ∃ o t₁, coldRun O q cs t.tick = .ok o.enc t₁ ∧ Called O q cs p t.tick t₁ o ∧
      (RankerOutcome.stage O b q cs st t).Sat fun v => ∃ cs' reply, v = .list (cs'.map Cand.enc) ∧
        RankerOutcome.Kept O q cs o reply cs' ∧ Ranked O q cs p o t.tick t₁ cs' := by
  obtain ⟨o, t₁, call, C, sat⟩ := stage_in_call S b st t
  refine ⟨o, t₁, call, C, ?_⟩
  cases e : RankerOutcome.stage O b q cs st t <;> rw [e] at sat
  · obtain ⟨cs', reply, v, K⟩ := sat
    exact ⟨cs', reply, v, K, kept_ranked C K⟩
  · trivial
  · trivial
  · exact sat

/-- **No other scorer writes the rank.** The parsed `update` of each of the other four scorers leaves `cold_start_lift_to_rank` as it is.
This is about one `update`. That these scorers run in this pipeline is `FiveScorers.lean`. -/
theorem later_updates_keep_rank (O : Outside F) (text : Rs)
    (m : text ∈ [Src.phoenixUpdate, Src.immersiveUpdate, Src.decodeUpdate, Src.exploreUpdate])
    (self c x : Val F) {h h' : Past F} {c' : Val F} (run : updateFn O text [self, c, x] h = .ok c' h') :
    fieldOf "cold_start_lift_to_rank" c' = fieldOf "cold_start_lift_to_rank" c := by
  obtain ⟨_, phoenix, immersive, decode, explore⟩ := updates_copy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · rw [phoenix] at run
    exact (copier_keeps O _ "cold_start_lift_to_rank" (by decide) (by decide) self c x run).1
  · rw [immersive] at run
    exact (copier_keeps O _ "cold_start_lift_to_rank" (by decide) (by decide) self c x run).1
  · rw [decode] at run
    exact (copier_keeps O _ "cold_start_lift_to_rank" (by decide) (by decide) self c x run).1
  · rw [explore] at run
    exact (copier_keeps O _ "cold_start_lift_to_rank" (by decide) (by decide) self c x run).1
end
end ColdStartClosure
