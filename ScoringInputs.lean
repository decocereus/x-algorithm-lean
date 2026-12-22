import ScoringInputProof.Demo

/-!
# From a ranker request to value-model scores, run from source

`vm-ranker/scoring/value_model.rs` prepares the inputs of X's value model: the network
weight, one record for each post, the centred session time, ineligible heads and author
bonuses. This file runs that Rust from its exact text and proves that it prepares what
`Scoring.lean` says. It then joins the parsed scorer of `MachineBridge.lean`, the error
bound of `ScoreBounds.lean` and `ForYou.value` through `ScoreComposition.lean`.

Two readers of text are used. `Bridge.parseItem` accepts 12 of the 21 items. The
other nine are read by `ScoringInputs.readItem`, which has the same grammar without the
restrictions that `Bridge.eval` needs. `candidate_run`, `exclude_run`, `compute_run` and
`served_run` use only the first. All items here are run by the evaluator in
`ScoringInputProof/Semantics.lean`.

See notes/ScoringInputs.md for what is assumed.
-/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}
open Bridge.Machine (floatLibm ratLibm f64 ctxS HalfPow Plain)
open ForYou.ScoreBounds (Pairs Apart ranking exactInputs publishedCert)
open ForYou.Numerics (Approx)

/-! ## 1. The scoring context -/

/-- `ClassFactors::new` and `class_factors`, for any three numbers. NaN and negative factors are refused. -/
theorem class_factors_run (h : Reads fm m) (e d single : α) :
    factorsFn fm [.flt e, .flt d] = .ok (optV factorV (Factors.new e d), [none, none]) ∧
    classFn fm [.flt e, .flt d, .flt single] =
      .ok (optV factorV (ForYou.Scoring.classFactors e d single), [none, none, none]) :=
  ⟨factors_eq h e d, class_eq h e d single⟩

/-- `scoring_context` is `Scoring.scoringContext`, for every request and every parameter table.
`snow` is `snowflake_creation_ms`, which `snowflake_run` reads from source. The time must be
between 1970 and the end of `i64`, so that no subtraction overflows. -/
theorem context_run (h : Reads fm m) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Req α) (clock : Nat) (hv : r.viewer_id < 2 ^ 64) (hn : 0 ≤ r.now clock ∧ r.now clock < 2 ^ 63) (snow : Fn α)
    (hs : snow [u64 r.viewer_id] = .ok (optV i64V (ForYou.Scoring.snowflakeMs r.viewer_id), [none])) :
    contextWith fm clock snow [reqV r, paramsV t] = .ok (ctxV (ForYou.Scoring.scoringContext p r.topic r.viewer_id
      (r.now clock) r.following), [none, none]) :=
  context_with h ht r clock hv hn snow hs

/-! ## 2. One post, and the functions around the value model -/

/-- `PhoenixScores::from` and `from_rank_candidate` build `Scoring.candInput`, before ineligible heads. -/
theorem candidate_run (h : Reads fm m) (W : Bridge.Weights α) (c : Sent α) :
    (∀ p, phoenixFn fm [wireScoresV p] = .ok ((ofS p).enc, [none])) ∧
    fromRankFn fm [sentV c, i32V W.min_video_duration_ms] =
      .ok (candV (ForYou.Scoring.candInput (toW W) false c.2), [none, none]) :=
  ⟨phoenix_eq fm, from_eq h W c⟩

/-- `exclude_ineligible_heads` clears the heads that the payload marks, through its `&mut` argument. An
empty payload and one that does not decode clear nothing. -/
theorem exclude_run (fm : FloatModel α) (c : Sent α) (s : ForYou.Scoring.Scores α) :
    excludeFn fm [sentV c, (ofS s).enc] = .ok (.list ((flags c.2.payload).map .bool),
      [none, some (ofS (ForYou.Scoring.excludeHeads c.2.payload s)).enc]) :=
  exclude_eq fm c s

/-- `set_author_exploration_bonuses` gives every post the bonus of its author, and zero for one that
is not finite. The hash map only saves lookups. -/
theorem bonuses_run (h : Reads fm m) (rules : Nat → α) (cs : List (Cand α)) (hl : cs.length < 2 ^ 64) :
    bonusFn fm rules [.ctor "AuthorRules" [], .list (cs.map candV)] =
      .ok (unit, [none, some (.list ((cs.map (ForYou.Scoring.setBonus rules)).map candV))]) :=
  bonus_eq h rules cs hl

/-- `compute`, for any `compute_or_fallback`: nothing if the request does not ask, nothing after an
error, otherwise the output unchanged. -/
theorem compute_run (fm : FloatModel α) (inner : Fn α) (r : Req α) (b c d e : Val α)
    (hv : List (String × α × α) → Val α) (o : ForYou.Scoring.VmOut α) :
    computeWith fm inner [reqV r, b, c, .bool false, d] = .ok (.none, [none, none, none, none, none]) ∧
    (inner [reqV r, b, c, d] = .ok (.ctor "Err" [e], [none, none, none, none]) →
      computeWith fm inner [reqV r, b, c, .bool true, d] = .ok (.none, [none, none, none, none, none])) ∧
    (inner [reqV r, b, c, d] = .ok (.ctor "Ok" [outputV hv o], [none, none, none, none]) →
      computeWith fm inner [reqV r, b, c, .bool true, d] = .ok (.some (outputV hv o), [none, none, none, none, none])) :=
  ⟨compute_off fm inner _ _ _ _, compute_failed fm inner r b c d e, compute_on fm inner _ _ _ _ hv o⟩

/-- `served_pre_dpp_scores` passes on the value-model scores, or else the scores in the request. -/
theorem served_run (fm : FloatModel α) (q : Val α) (r : Req α) (hv : List (String × α × α) → Val α) (o : ForYou.Scoring.VmOut α) :
    servedFn fm [q, .some (outputV hv o)] = .ok (.list (o.scores.map fun s => .some (.flt s)), [none, none]) ∧
    servedFn fm [reqV r, .none] = .ok (.list (r.candidates.map fun c => optV .flt c.2.score), [none, none]) :=
  ⟨served_some fm q hv o, served_none fm r⟩

/-! ## 3. Loops over all posts -/

/-- `snowflake_creation_ms`. -/
theorem snowflake_run (fm : FloatModel α) (id : Nat) (h : id < 2 ^ 64) :
    snowFn fm [u64 id] = .ok (optV i64V (ForYou.Scoring.snowflakeMs id), [none]) := snow_eq fm id h

/-- `candidate_inputs` is `Scoring.candInput` for every post in order. The three `u64` counters do not overflow. -/
theorem candidates_run (h : Reads fm m) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Req α) (W : Bridge.Weights α) (hl : r.candidates.length < 2 ^ 64) :
    candidateFn fm [reqV r, paramsV t, W.enc] = .ok (.list ((r.candidates.map fun c =>
      ForYou.Scoring.candInput (toW W) x c.2).map candV), [none, none, none]) :=
  candidates_eq h ht r W hl

/-- `set_future_time_5m_centered_secs`: subtract the mean over the finite session times. The count is `u32`. -/
theorem centering_run (h : Reads fm m) (cs : List (Cand α)) (hl : cs.length < 2 ^ 32) :
    futureFn fm [.list (cs.map candV)] =
      .ok (unit, [some (.list ((ForYou.Scoring.setFutureCentered cs).map candV))]) := future_eq h cs hl

/-- `set_user_video_continuation`. -/
theorem user_video_run (h : Reads fm m) (cs : List (Cand α)) :
    videoFn fm [.list (cs.map candV)] =
      .ok (unit, [some (.list ((ForYou.Scoring.setUserVideoContinuation cs).map candV))]) := video_eq h cs

/-! ## 4. The entry of the value model -/

/-- `compute` with parameters, for every `Host`: whatever the weights, the scorer, debias, author rules,
the clock and metrics do. The scorer receives `Scoring.scoringContext` and `Scoring.vmInputs`. `finish`
is the choice between cached, raw and debiased scores. -/
theorem entry_run (h : Reads fm m) (H : Host α) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Req α) (W : Bridge.Weights α) (D : Val α) (on : Bool) (hv : List (String × α × α) → Val α)
    (hw : H.weights [paramsV t, u64 r.viewer_id] = .ok (W.enc, [none, none]))
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now H.clock ∧ r.now H.clock < 2 ^ 63) (hl : r.candidates.length < 2 ^ 32)
    (score : List (Cand α) → ForYou.Scoring.Out α) (head : Cand α → List (String × α × α))
    (hs : ∀ l, l = prepared W x (if on then some H.rules else none) r ∨
        (some l = H.debias ∧ cached W (prepared W x (if on then some H.rules else none) r) = false) →
      H.scores [W.enc, ctxV (ForYou.Scoring.scoringContext p r.topic r.viewer_id (r.now H.clock) r.following), candsV l] =
        .ok (scoreV (score l), [none, none, none]))
    (hh : ∀ c, H.heads [W.enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none])) :
    computeFn fm H [reqV r, .some (paramsV t), rulesV on, .bool true, D] = .ok (.some
      (outputV hv (finish W r score head (prepared W x (if on then some H.rules else none) r) H.debias)),
        [none, none, none, none, none]) :=
  compute_on fm _ _ _ _ _ hv _ (try_eq h H ht r W D on hv hw hid hnow hl score head hs hh)

/-- Without parameters, which is the case without config sync, there is no output. -/
theorem entry_missing (fm : FloatModel α) (H : Host α) (r : Req α) (D : Val α) (on : Bool) :
    computeFn fm H [reqV r, .none, rulesV on, .bool true, D] = .ok (.none, [none, none, none, none, none]) :=
  compute_missing fm H r D on

/-- `finish` on the prepared inputs is `Scoring.vmCompute`, if the scorer and `top_heads` are those of
`Scoring.lean` and debias returns the `recenter` of that file. The last condition is an assumption. -/
theorem entry_model (m : Libm α) (p : ForYou.Scoring.VmParams α) (sign : String → α) (W : Bridge.Weights α)
    (hW : ForYou.Scoring.weightsFrom m p sign = toW W) (rules : Option (Nat → α))
    (bias : Option (List (ForYou.Scoring.HeadBias α))) (r : Req α) (clock : Nat) (b : Bool) :
    finish W r (ForYou.Scoring.valueScores m (toW W) (ForYou.Scoring.scoringContext p.ctx r.topic r.viewer_id (r.now clock) r.following))
      (ForYou.Scoring.topHeads (toW W) · r.include_all_heads) (prepared W p.exclude_ineligible rules r)
      (bias.map fun h => (prepared W p.exclude_ineligible rules r).map (ForYou.Scoring.recenter m h)) =
    ForYou.Scoring.vmCompute m p sign rules bias (r.model clock b) :=
  finish_vm m p sign W hW rules bias r clock b

/-! ## 5. Published parameters on binary64 -/

section
variable (pow : Float → Float → Float) (mult : List (Bridge.Arg Float) → Bridge.Env Float → Bridge.Res Float (Val Float))
  (clock : Nat) (coin : Bool) (rules : Nat → Float) (debias : Option (List (Cand Float))) (heads : Fn Float)
  (r : Req Float) (D : Val Float) (on : Bool) (hv : List (String × Float × Float) → Val Float) (head : Cand Float → List (String × Float × Float))

/-- The parsed `compute` with the parsed weights, declared defaults and parsed scorer, on `f64`, bit for
bit. Debias is any function here. `Scorable` rules out NaN among the sorted scores. -/
theorem published_run
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now clock ∧ r.now clock < 2 ^ 63) (hl : r.candidates.length < 2 ^ 32)
    (hh : ∀ c, heads [(Bridge.defaults (f64 pow)).enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none]))
    (hs : ∀ l, l = prepared (Bridge.defaults (f64 pow)) true (if on then some rules else none) r ∨
      (some l = debias ∧ cached (Bridge.defaults (f64 pow)) (prepared (Bridge.defaults (f64 pow)) true (if on then some rules else none) r) = false) →
      Scorable pow l) :
    computeFn (f64 pow) (machine pow mult clock coin rules debias heads)
        [reqV r, .some (paramsV (publishedTable (f64 pow))), rulesV on, .bool true, D] =
      .ok (.some (outputV hv (finish (Bridge.defaults (f64 pow)) r
        (ForYou.Scoring.valueScores (floatLibm pow) ForYou.ScoreBounds.published (ctxS (publishedOon r.topic))) head
        (prepared (Bridge.defaults (f64 pow)) true (if on then some rules else none) r) debias)), [none, none, none, none, none]) :=
  machine_compute pow mult clock coin rules debias heads r D on hv head hid hnow hl hh hs

/-- The served `f64` scores are near the exact ones. `h` is about the request and exact numbers, and
about `powf`. `hd` says that debias does not change the result: it returned nothing, or every post has a
cached score. The published default asks for debias, so `hd` is a real restriction. -/
theorem published_near {C : ForYou.ScoreBounds.Cert} (h : Sound C pow (if on then some rules else none) r)
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now clock ∧ r.now clock < 2 ^ 63)
    (hh : ∀ c, heads [(Bridge.defaults (f64 pow)).enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none]))
    (hd : debias = none ∨ cached (Bridge.defaults (f64 pow)) (prepared (Bridge.defaults (f64 pow)) true (if on then some rules else none) r) = true) :
    ∃ o : ForYou.Scoring.VmOut Float,
      computeFn (f64 pow) (machine pow mult clock coin rules debias heads)
        [reqV r, .some (paramsV (publishedTable (f64 pow))), rulesV on, .bool true, D] =
          .ok (.some (outputV hv o), [none, none, none, none, none]) ∧ o.debiased = false ∧
      Pairs (fun a b => Approx a b C.out) o.scores
        (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults (ctxS (exactOon r.topic))
          (exactInputs ForYou.Scoring.defaults true (if on then some rules else none) (r.candidates.map (·.2)))).scores ∧
      (Apart (2 * C.out.err) (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults (ctxS (exactOon r.topic))
          (exactInputs ForYou.Scoring.defaults true (if on then some rules else none) (r.candidates.map (·.2)))).scores →
        ranking o.scores = ranking (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults (ctxS (exactOon r.topic))
          (exactInputs ForYou.Scoring.defaults true (if on then some rules else none) (r.candidates.map (·.2)))).scores) := by
  have hl : r.candidates.length < 2 ^ 32 := by have := h.range.1; simp only [List.length_map] at this; omega
  have e := published_run pow mult clock coin rules debias heads r D on hv head hid hnow hl hh (by
    rintro l (rfl | ⟨a, b⟩)
    · exact sound_scorable h
    · rcases hd with hd | hd
      · rw [hd] at a; cases a
      · rw [hd] at b; cases b)
  have f := finish_raw (Bridge.defaults (f64 pow)) r (ForYou.Scoring.valueScores (floatLibm pow) ForYou.ScoreBounds.published
    (ctxS (publishedOon r.topic))) head _ debias hd.symm
  refine ⟨_, e, f.2, ?_, fun a => ?_⟩
  · rw [f.1]; exact near_exact h
  · rw [f.1]; exact near_order h a

/-- **From a request to `ForYou.value`.** For a request without a topic and without author bonuses, the
parsed Rust gives every post a finite `f64` score within `2 ^ -36` of the formal value of that post. If
the formal values are more than twice that apart, the order is the same. -/
theorem published_value (h : Sound publishedCert pow (if on then some rules else none) r)
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now clock ∧ r.now clock < 2 ^ 63)
    (hh : ∀ c, heads [(Bridge.defaults (f64 pow)).enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none]))
    (hd : debias = none ∨ cached (Bridge.defaults (f64 pow)) (prepared (Bridge.defaults (f64 pow)) true (if on then some rules else none) r) = true)
    (ht : r.topic = false) (hz : on = true → ∀ a, rules a = 0) (hn : (r.candidates.map (·.2.tweet_id)).Nodup)
    (hm : ∀ c ∈ r.candidates, c.2.is_mutual_follow_author = true → c.2.in_network = true) :
    ∃ o : ForYou.Scoring.VmOut Float,
      computeFn (f64 pow) (machine pow mult clock coin rules debias heads)
        [reqV r, .some (paramsV (publishedTable (f64 pow))), rulesV on, .bool true, D] =
          .ok (.some (outputV hv o), [none, none, none, none, none]) ∧ o.debiased = false ∧
      Pairs (fun a b => a.isFinite = true ∧ ForYou.Numerics.ab (ForYou.Numerics.val a - b) ≤ ForYou.Numerics.two (-36)) o.scores
        ((formalPosts r).map (ForYou.value (formalPosts r))) ∧
      (Apart (ForYou.Numerics.two (-35)) ((formalPosts r).map (ForYou.value (formalPosts r))) →
        ranking o.scores = ranking ((formalPosts r).map (ForYou.value (formalPosts r)))) := by
  obtain ⟨o, a, b, c, d⟩ := published_near pow mult clock coin rules debias heads r D on hv head h hid hnow hh hd
  have v := exact_value (if on then some rules else none) r ht (by
    intro f hf u
    cases on with
    | false => cases hf
    | true =>
      cases hf
      unfold ForYou.ScoreBounds.exactRule
      rw [hz rfl u]; decide +kernel) hn hm
  rw [v] at c d
  have small := Bridge.Machine.sizes.1
  refine ⟨o, a, b, ⟨c.1, fun i x y hx hy => ⟨(c.2 i x y hx hy).1, Rat.le_trans (c.2 i x y hx hy).2.1 small⟩⟩, fun p => d ?_⟩
  intro i j y y' n hi hj
  have := p i j y y' n hi hj
  have k : 2 * publishedCert.out.err ≤ ForYou.Numerics.two (-35) := by
    have : ForYou.Numerics.two (-35) = 2 * ForYou.Numerics.two (-36) := by decide +kernel
    grind
  grind
end

/-- The conditions of `published_value` can hold together. `demoRequest` has a repeated author, a
cold-start lift, session times and an ineligible head. `powf` here is the `modelF` of `ScoreBounds.lean`. -/
theorem published_demo (mult : List (Bridge.Arg Float) → Bridge.Env Float → Bridge.Res Float (Val Float))
    (coin : Bool) (D : Val Float) :
    ∃ o : ForYou.Scoring.VmOut Float,
      computeFn (f64 ForYou.ScoreBounds.modelF.pow) (machine ForYou.ScoreBounds.modelF.pow mult 0 coin (fun _ => 0) none
          fun _ => .ok (.list [], [none, none, none]))
        [reqV demoRequest, .some (paramsV (publishedTable (f64 ForYou.ScoreBounds.modelF.pow))), rulesV false, .bool true, D] =
          .ok (.some (outputV (fun _ => .list []) o), [none, none, none, none, none]) ∧
      ranking o.scores = [2, 1, 3, 0, 4] := by
  obtain ⟨o, a, _, _, d⟩ := published_value ForYou.ScoreBounds.modelF.pow mult 0 coin (fun _ => 0) none (fun _ => .ok (.list [], [none, none, none])) demoRequest D false
    (fun _ => .list []) (fun _ => []) demo_sound (by decide) (by decide) (fun _ => rfl) (.inl rfl) rfl (fun h => by cases h) (by decide) (by decide)
  exact ⟨o, a, (d demo_apart_formal).trans demo_ranking⟩
end ScoringInputs
