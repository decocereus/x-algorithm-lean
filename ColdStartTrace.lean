import ColdStartClosure
import ColdStartTraceProof.Examples

/-!
# Author cold start: the reading of the lifted post, and the number that was drawn

`ColdStartClosure.in_call` says that the lifted post passed at an age that the clock gave at *some* tick of the call, and that its rank
is *in the range* of the draw. The code does more. It reads the clock once for each post that comes to the age gate, and records the
number that it drew. The theorems here say that, about the same parsed text.

* `cold_start_trace`: one call from tick `t`, with everything in one statement. The call returns. At most one post is lifted, and
  `lift_to_rank` has a number for at most one place in the list. That number is what `random_range` gave at tick `t`. The lifted post
  passed every gate, with the age from the reading that was made for its own place in the list.
* `readings`: which readings of the clock the parsed code makes, and that it makes no others. A panic is put in place of one answer of the
  clock, and the call panics exactly if some post comes to the age gate at that tick with that ID.
* `one_reading_one_post`: two readings at one tick are the same place in the list, also if an ID occurs twice.
* `first_draw`: `random_range` and the parsed `cold_start_target` at the first tick.
* `returned_trace`: the parsed `Scorer::run`, `VMRanker::score` and `update` around it. A returned post with a rank has the drawn number.
* `own_reading_decides`, `first_tick_decides`: runs in which a weaker statement would allow another post or another number.
* `rank_is_not_a_place`: the final place is another matter. The post can end before the recorded rank or after it.

`Laws`, `Table`, `Counts` and equal lengths are hypotheses, and `notes/ColdStartTrace.md` lists what they mean. The clock, the draws, the
Beta samples, the author rules and all switch values are arbitrary. No tick and no reading is assumed.
-/
namespace ColdStartTrace
open ColdStartTraceProof

section
open ColdProof
open ColdStartClosureProof (asks PassedIn)
variable {F : Type} (W : World F)

/-! ## 1. One call -/

/-- **The parsed `apply_with_decisions` returns, and `Traced` holds.** `Traced.own` is about the lifted post: `Lifted` has the draw, the
reading for its place in the list and every gate. `Traced.answer`, `silence` and `one` are about the parsed `lift_to_rank`.
`Traced.base` has the scores: the lifted post gets the larger of its own and the target, and no other score changes. -/
theorem cold_start_trace (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', coldStartFn W (input q cs xs) t = .ok (Outcome.enc o) t' ∧ Traced W p q cs xs t t' o :=
  traced_run W h tb cs xs hc hf t

/-- **All readings of the clock, and no others.** The parsed code reads the clock at tick `u` for the ID `id` if and only if it looks for a
post at all and `id` is the ID of a post that passes the gates before the age and whose turn is tick `u`. -/
theorem readings (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t u id : Nat) :
    AsksClock W (input q cs xs) t u id ↔
      (q.topic_ids = [] ∧ opens p xs.length = true) ∧ ∃ i c, ReadAt W p cs (t + 1) u i c ∧ c.tweet_id = id :=
  asks_clock W h tb cs xs hc hf t u id

/-- **A tick belongs to one place in the list**, even if the same ID stands at two. -/
theorem one_reading_one_post {p : Switches F} {cs : List (Post F)} {t u i j : Nat} {c d : Post F} (x : ReadAt W p cs t u i c)
    (y : ReadAt W p cs t u j d) : i = j ∧ c = d := ReadAt.one W x y

/-- **The draw.** At tick `t` the meaning of `random_range(lo..hi)` gives `drawn`, and the parsed `cold_start_target` returns that number with
the score at that place. This is for all switch values that leave a range. -/
theorem first_draw (h : Laws W) (p : Switches F) (langs : Option (List String)) (xs : List F) (t : Nat)
    (c : slotLo p xs.length < slotHi p xs.length) :
    (∀ one s, M.randomRange W one rngV [.val (.ctor ".." [usz (slotLo p xs.length), usz (slotHi p xs.length)])] s t =
      .ok (usz (drawn W p xs.length t)) s (t + 1)) ∧
    targetFn W [knobs p langs, flts xs] t =
      .ok (.some (.tup [usz (drawn W p xs.length t), .flt (nth W (ranked W xs) (drawn W p xs.length t))])) (t + 1) :=
  ⟨fun one s => drawn_is_random_range W p xs.length t one s c, target_drawn W h p langs xs t c⟩
end

/-! ## 2. Runs that need the stronger statement -/

section
open ColdProof
open ColdStartClosureProof (PassedIn)
open ColdStartSelection (calm hour mean falling published high)

/-- **The post's own reading decides.** Places 0 and 16 hold the same post. The clock gives a young age at tick 1 only, or at tick 2 only.
In the first run the parsed code lifts place 0, and in the second place 16. In the second run place 0 also passes at some tick of the call,
which is all that `ColdStartClosure.in_call` asks of a lifted post, and it fails with the age that it was given. -/
theorem own_reading_decides :
    (∃ o t', coldStartFn (once 1) (input (plain (once 1)) twins (falling 18)) 0 = .ok (Outcome.enc o) t' ∧ o.lift = some (0, 15)) ∧
    ∃ o t', coldStartFn (once 2) (input (plain (once 2)) twins (falling 18)) 0 = .ok (Outcome.enc o) t' ∧ o.lift = some (16, 15) ∧
      PassedIn (once 2) (published (once 2).fm) none twins (falling 18) 0 t' 0 ∧
      ∀ c, twins[0]? = some c → gates (once 2) (published (once 2).fm) none (falling 18) c 0
        ((once 2).age (turn (once 2) (published (once 2).fm) twins 1 0) c.tweet_id) = false := by
  constructor
  · obtain ⟨o, t', run, e, _⟩ := twins_run 1 0 twins_first (by decide +kernel)
    exact ⟨o, t', run, e⟩
  · obtain ⟨o, t', run, e, up⟩ := twins_run 2 16 twins_second (by decide +kernel)
    refine ⟨o, t', run, e, ⟨ColdStartSelection.post 0 300 40 2, 2, rfl, Nat.zero_le 2, up, twins_other_tick⟩, fun c hc => ?_⟩
    have first : twins[0]? = some (ColdStartSelection.post 0 300 40 2) := rfl
    rw [first] at hc
    cases hc
    exact twins_own_tick

/-- **The first tick decides the rank.** The target is place 0 or 1. The same posts, scores and switches record 0 in a call from tick 0, and
1 in a call from tick 1. Both numbers are in the range, so a statement about the range alone would allow either. -/
theorem first_tick_decides :
    (∃ o t', coldStartFn rolling (input topTwoQuery high (falling 18)) 0 = .ok (Outcome.enc o) t' ∧ o.lift = some (0, 0)) ∧
    ∃ o t', coldStartFn rolling (input topTwoQuery high (falling 18)) 1 = .ok (Outcome.enc o) t' ∧ o.lift = some (0, 1) := by
  have zero : drawn rolling topTwo 18 0 = 0 := by decide +kernel
  have one : drawn rolling topTwo 18 1 = 1 := by decide +kernel
  constructor
  · obtain ⟨o, t', run, e⟩ := rolling_run 0 rolling_zero
    rw [zero] at e
    exact ⟨o, t', run, e⟩
  · obtain ⟨o, t', run, e⟩ := rolling_run 1 rolling_one
    rw [one] at e
    exact ⟨o, t', run, e⟩

/-- **The recorded rank is not a final place.** `ColdStartClosure.rank_is_not_a_place`: at the published defaults the parsed code records
rank 15 for a post that ends first, and for a raised post that ends at index 16. So nothing above says where the post ends. -/
theorem rank_is_not_a_place :
    (∃ cs xs ys i r, ColdStartSelection.Returns hour mean cs xs none ys (some (i, r)) ∧
      ∃ k, place (calm hour mean) ys i = some k ∧ k < r) ∧
    (∃ cs xs ys i r, ColdStartSelection.Returns hour mean cs xs none ys (some (i, r)) ∧
      ∃ k, place (calm hour mean) ys i = some k ∧ r < k) :=
  ColdStartClosure.rank_is_not_a_place
end

/-! ## 3. The posts that come back -/

section
open OutcomeProof
variable {F : Type} {O : Outside F} {q : Req F} {cs : List (Cand F)} {p : ColdProof.Switches F} {k : Knobs F}

/-- **From the draw to the returned post.** The parsed `Scorer::run`, `score`, `update_all` and `update` of `VMRanker` are run together from
the past `t`. The stage cannot be `stuck`. If it returns, at most one post has a `cold_start_lift_to_rank`. It is the post that was at that
place before, and `Lifted` holds for it: the number is what `random_range` gave at the tick at which the stage started, and the post passed
every gate with the age from its own reading. This is for any reply or failure of the ranker. -/
theorem returned_trace (S : RankerOutcome.Setting O q cs p k) (b : Built) (st : Bridge.Val F) (t : Past F) :
    (RankerOutcome.stage O b q cs st t).Sat fun v => ∃ cs' : List (Cand F), v = .list (cs'.map Cand.enc) ∧
      (∀ (i j : Nat) (c d : Cand F) (r s : Nat), cs'[i]? = some c → cs'[j]? = some d → c.lift = some r → d.lift = some s → i = j) ∧
      ∀ (i : Nat) (c' : Cand F) (r : Nat), cs'[i]? = some c' → c'.lift = some r → ∃ c t', cs[i]? = some c ∧ Same c c' ∧
        Lifted O.cold p q.full (cs.map Cand.full) (cs.map (weigh O q)) t.tick t' i r := by
  obtain ⟨o, t₁, call, _, sat⟩ := ColdStartClosure.returned_rank S b st t
  obtain ⟨o', t', run, T⟩ := traced_run O.cold S.laws (q := q.full) S.cold (cs.map Cand.full) (cs.map (weigh O q)) (by simp) S.counts t.tick
  have run : ColdStartClosureProof.coldRun O q cs t.tick = .ok o'.enc t' := by
    unfold input at run
    rw [List.map_map] at run
    exact run
  have same : o.lift = o'.lift := enc_lift (ColdProof.Ans.ok.inj (call.symm.trans run)).1
  cases e : RankerOutcome.stage O b q cs st t <;> rw [e] at sat
  · obtain ⟨cs', reply, v, K, R⟩ := sat
    refine ⟨cs', v, R.one, fun i c' r hi lr => ?_⟩
    obtain ⟨c, hc, s, a⟩ := ColdStartClosureProof.kept_at K hi
    have l := ColdStartClosureProof.liftOf_some.mp (a.lift.symm.trans lr)
    exact ⟨c, t', hc, s, T.own i r (same.symm.trans l)⟩
  · trivial
  · trivial
  · exact sat
end
end ColdStartTrace
