import LocalValueProof.Witness

/-!
# The home mixer's own scores and the ranker's, with one parameter table

`home-mixer/scorers/vm_ranker.rs` first scores each post with `home-mixer/scorers/value_model.rs`. It then asks the ranker, and keeps the
local scores if the ranker fails. Both sides call the same crate, `xai-value-model`. **They do not give the same scores**, and this file
says what differs. The kernel parses the exact Rust text of both paths and of the request between them.

Three numbers are kept apart. The *raw sum* is predictions times weights. The *weighted score* is that sum after `offset_score`, or a cached
number. The *final score* is the weighted score after the cold start, and in the ranker also after the author and the network factor.

What the texts do, for every table, post and pool:

* `weights_source`: both read the same weights, but `weights_for` sets ten fields itself.
* `local_source`: the weighted score of the local scorer. `weigh_source` puts it in place of the open functions of `RankerOutcome.lean`.
* `request_source`: what is sent about a post, and what the ranker reads there.
* `ranker_source`: the ranker's value-model stage on the rows that were sent, in both modes.

What differs:

* `raw_difference`: the difference of the two raw sums is exactly `gap`: the four heads that only the ranker counts and new-to-you posts out of
  network, plus what only the local gates drop, less the heads that only the ranker clears.
* `weighted_order`, `multiplicative_difference`: so the weighted scores are equal exactly when the gap is zero, and the skip and time factors of
  the multiplicative mode are the same.
* `same_weighted`: conditions for the same weighted score bit for bit. A cached score in additive mode is one. `fresh_same` is another, for
  posts without a cached score at the published values.
* `answer_or_error`: then the ranker's final score is the local one times the author factor and the network factor.
* `same_final`: and these are 1 if no author repeats and every post is from a followed author, with no replies and reposts.
* `published_lead`: in exact arithmetic, with cached scores and no topic, a local lead of 16/3 is kept at the published values. A lead of 5.3
  can be lost (`orders_change`).
* `config_off`: without parameters the ranker sends the local scores back.
* `orders_change`: nine pools at the published values, and two in multiplicative mode, on which the two sides order the posts differently.

The limits are in `notes/LocalValue.md`. Equations over `Arith` hold for `f64` bit for bit. Those over `Rat` are about exact numbers.
`checks/LocalValue.py` compares the evaluator with rustc on samples. It is not proved against Rust.
-/
namespace LocalValue
open LocalValueProof
open Bridge Bridge.Machine
open ForYou.Scoring (Arith Libm Post' Payload)
set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## 1. The texts -/

section
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- **The two weight records from one table.** `weights_for` gives `homeW`, which has ten fields of its own, and `weights_from_params` gives
`rankW`, which has all of them from the table. The perturbation of the ranker is off. -/
theorem weights_source {t : List (String × Val α)} {K : Knobs α} (S : Full t K) (off : fm.le K.sigma (fm.lit 0 1) = true) {n : Option Int}
    {fq : List (String × Val α)} (Q : QueryHas fq t n) (viewer : Nat) :
    weightsFn fm [.val (.struct "ScoredPostsQuery" fq)] [] = .ok (homeW fm K).enc [] ∧
    run (paramCtx fm) Bridge.Src.weightsFromParams [.struct "Params" t, u64 viewer] = some (rankW fm K).enc :=
  ⟨weights_for_run S.toShared Q.params [], weights_from_params_run S off viewer⟩

/-- **The parsed local `weighted_score`** is `fuse_heads` on the parsed `scoring_inputs`, in both modes. -/
theorem local_source (R : Reads fm m) (h01 : UnitOrdered fm) {t fq fc : List (String × Val α)} {n : Option Int} {c : Post' α} {l : Option Nat}
    (hq : QueryHas fq t n) (hc : PostHas fc c l) (K : Knobs α) (s : Env α) :
    scoreFn fm [.val (.struct "ScoredPostsQuery" fq), .val (homeW fm K).enc, .val (.struct "PostCandidate" fc)] s =
      .ok (.flt (ForYou.Scoring.fuseHeads m (homeS K) (ForYou.Scoring.localInput (homeS K) (big n) c))) s := by
  rw [score_run R h01 hq hc "ScoredPostsQuery" "PostCandidate" (homeW fm K) s, home_reads R]

/-- The follower limit of the two video gates in `local_source` is the constant of the text, 10,000. -/
theorem threshold_source (fm : FloatModel α) : limits = (constV fm Src.maxFollowers).toList.map fun v => ("MAX_FOLLOWERS_THRESHOLD", v) := limits_source fm

/-- **The local weighted score in `RankerOutcome.lean`**, with the parsed texts in place of its two open functions: the cached score in
additive mode if there is one, else the number of `local_source`. -/
theorem weigh_source (R : Reads fm m) (h01 : UnitOrdered fm) (O : OutcomeProof.Outside α) {q : OutcomeProof.Req α} {K : Knobs α} {n : Option Int}
    (hq : Asks q K n) {c : OutcomeProof.Cand α} {p : Post' α} (hc : Holds c p) :
    OutcomeProof.weigh (withText fm O) q c = ForYou.Scoring.localWeighted m (homeS K) (big n) p := weigh_text R h01 O hq hc

/-- **The parsed `RequestShape::candidate`** builds `rowV`, and the parsed `from_rank_candidate` of the ranker reads `sent` in it. -/
theorem request_source (R : Reads fm m) (h : ShapeOf) {fc fl : List (String × Val α)} {c : Post' α} {l0 : Option Nat} {e : Extra} {cv : List α}
    (hc : PostHas fc c l0) (hs : SentHas fc c e cv) {score : α} {lift : Option Nat} (h1 : assoc "score" fl = some (.some (.flt score)))
    (h2 : assoc "cold_start_lift_to_rank" fl = some (optV u32V lift)) (topics lab : Bool) (P : Option (Payload α)) (W : Weights α) :
    requestFn fm lab P [.val h.enc, .val (.struct "PostCandidate" fc), .val (.struct "PostCandidate" fl),
      .val (if topics then .some (.struct "PostTopics" []) else .none), .val (.struct "PostLabels" [])] [] =
        .ok (rowV h c (some score) lift e cv (h.pays topics lab e) P) [] ∧
    ScoringInputs.fromRankFn fm [rowV h c (some score) lift e cv (h.pays topics lab e) P, i32V W.min_video_duration_ms] =
      .ok (ScoringInputs.candV (ForYou.Scoring.candInput (toW W) false (sent h.omitCached score lift (sentPayload (h.pays topics lab e) P) c)), [none, none]) :=
  ⟨request_run h hc hs (score := some score) h1 h2 topics lab P _ _ _, request_read R h c score lift e cv _ P W⟩

/-- **The parsed `compute` of the ranker** on the rows of the request, with its parsed weights and scorer, in both modes. The result is
`rankerOut`. The conditions are the published values of two switches, no debias, no perturbation, no class factors, no NaN among the
scores that are sorted, fewer than 128 posts by one author, and ranges of integers. -/
theorem ranker_source (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) (H : ScoringInputs.Host α) (hw : H.weights = rankerWeights fm)
    (hs : H.scores = rankerScores fm) (hd : H.debias = none) {t : List (String × Val α)} {K : Knobs α} (S : Full t K)
    (off : fm.le K.sigma (fm.lit 0 1) = true) {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x)
    (r : ScoringInputs.Req α) (is : List (Item α)) (hr : r.candidates.map (·.2) = rows K is) (D : Val α) (on : Bool)
    (hv : List (String × α × α) → Val α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none]))
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now H.clock ∧ r.now H.clock < 2 ^ 63) (hl : r.candidates.length < 2 ^ 32) (o : α)
    (hc : ForYou.Scoring.scoringContext p r.topic r.viewer_id (r.now H.clock) r.following = ctxS o)
    (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (hn : ∀ a, (is.map (·.post.author_id)).count a < 128) (hlift : ∀ i ∈ is, ∀ k, i.lift = some k → k < 2 ^ 32)
    (sorts : let far := farInputs K x (if on then some H.rules else none) is
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))) :
    ∃ v : ForYou.Scoring.VmOut α, ScoringInputs.computeFn fm H [ScoringInputs.reqV r, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV on, .bool true, D] =
        .ok (.some (ScoringInputs.outputV hv v), [none, none, none, none, none]) ∧
      v.toOut = rankerOut m K (ctxS o) x (if on then some H.rules else none) is ∧ v.debiased = false :=
  ranker_run R T h01 H hw hs hd S off ht r is hr D on hv head hh hid hnow hl o hc pre div hn hlift sorts

/-! ## 2. Weighted scores -/

/-- **The same weighted scores**, in any arithmetic, so for `f64` bit for bit. For each post `SameWeighted` asks for a cached score in
additive mode, or for `Agree`: each of the terms that the two sides treat differently is the same number for this post. -/
theorem same_weighted (m : Libm α) (K : Knobs α) (x bigV : Bool) (rules : Option (Nat → α)) (is : List (Item α))
    (h : ∀ i ∈ is, SameWeighted K x bigV is i) : (farInputs K x rules is).map (ForYou.Scoring.baseWeighted m (rankS K)) = localScores m K bigV is :=
  weighted_same m K x bigV rules is h
end

/-- **Posts without a cached score, at the published values, on `f64` and in both modes.** At those values three of the four dropped weights are not
zero. A post still has the same weighted score on both sides if no video time, no profile visit and no session time is predicted for it, it has
no new-to-you prediction out of network, and no mark clears a prediction. -/
theorem fresh_same (mode : String) (x bigV : Bool) (rules : Option (Nat → Float)) (is : List (Item Float))
    (h : ∀ i ∈ is, let p := i.post.phoenix_scores
      (p.video_open_score = none ∨ p.home_video_continuation_secs = none) ∧ (p.profile_click_score = none ∨ p.home_profile_visit_secs = none) ∧
      p.home_future_time_5m_secs = none ∧ (i.post.in_network = some true ∨ p.post_unexplored_score = none) ∧
      (x = false ∨ ForYou.Scoring.excludeHeads i.payload p = p)) :
    (∀ i ∈ is, SameWeighted (Witness.knobs (f64 Witness.pow) mode) x bigV is i) ∧
    (farInputs (Witness.knobs (f64 Witness.pow) mode) x rules is).map
      (ForYou.Scoring.baseWeighted (floatLibm Witness.pow) (rankS (Witness.knobs (f64 Witness.pow) mode))) =
        localScores (floatLibm Witness.pow) (Witness.knobs (f64 Witness.pow) mode) bigV is := by
  have a : ∀ i ∈ is, SameWeighted (Witness.knobs (f64 Witness.pow) mode) x bigV is i := fun i hi =>
    let ⟨h1, h2, h3, h4, h5⟩ := h i hi
    Witness.fresh_agrees mode x bigV is i h1 h2 h3 h4 h5
  exact ⟨a, weighted_same _ _ x bigV rules is a⟩

/-- **The exact difference of the raw sums** of one post: `gap`. `u` and `f` are the two numbers that the ranker takes from the pool. -/
theorem raw_difference (K : Knobs Rat) (x bigV : Bool) (c : Post' Rat) (P : Option (Payload Rat)) (u f : Option Rat) (o : Bool) (s : Rat)
    (l : Option Nat) (b : Rat) :
    ForYou.Scoring.weightedScore (rankS K) (remote (rankS K) x (sent o s l P c) u f b) =
      ForYou.Scoring.weightedScore (homeS K) (ForYou.Scoring.localInput (homeS K) bigV c) + gap K x bigV c P u f := raw_gap K x bigV c P u f o s l b

/-- **In additive mode** the weighted scores that the two sides compute are equal exactly when the gap is zero, and ordered as the gap is. -/
theorem weighted_order (m : Libm Rat) (K : Knobs Rat) (h : (homeS K).multiplicative = false) (hw : ForYou.Scoring.Healthy (homeS K)) (x bigV : Bool)
    (c : Post' Rat) (P : Option (Payload Rat)) (u f : Option Rat) (o : Bool) (s : Rat) (l : Option Nat) (b : Rat) :
    let far := ForYou.Scoring.fuseHeads m (rankS K) (remote (rankS K) x (sent o s l P c) u f b)
    let near := ForYou.Scoring.fuseHeads m (homeS K) (ForYou.Scoring.localInput (homeS K) bigV c)
    (far = near ↔ gap K x bigV c P u f = 0) ∧ (near < far ↔ 0 < gap K x bigV c P u f) := fuse_order m K h hw x bigV c P u f o s l b

/-- **In multiplicative mode** the same gap is added to the engagement sum, before the skip and the time factor, which are equal. -/
theorem multiplicative_difference (m : Libm Rat) (K : Knobs Rat) (h : (homeS K).multiplicative = true) (x bigV : Bool) (c : Post' Rat)
    (P : Option (Payload Rat)) (u f : Option Rat) (o : Bool) (s : Rat) (l : Option Nat) (b : Rat) :
    let near := ForYou.Scoring.localInput (homeS K) bigV c
    let engage := ForYou.Scoring.engageSum (homeS K) near + gap K x bigV c P u f + (homeS K).engage_bias
    ForYou.Scoring.fuseHeads m (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = ForYou.Scoring.offsetScore
      (if engage < 0 then engage else ForYou.Scoring.skipScore m (homeS K) near * engage * ForYou.Scoring.timeFactor (homeS K) near) (homeS K) :=
  fuse_gap_multiplicative m K h x bigV c P u f o s l b

/-! ## 3. Final scores -/

/-- **When the final scores are the same** too: no author repeats or author diversity is off, and every post is from a followed author
and is no reply or repost, or the network factor `o` is 1. -/
theorem same_final (m : Libm Rat) (hm : ForYou.Scoring.IntPow m) (K : Knobs Rat) (o : Rat) (x bigV : Bool) (is : List (Item Rat))
    (off : K.raw.multiplier_pre_offset = false) (h : ∀ i ∈ is, SameWeighted K x bigV is i)
    (once : K.raw.enable_author_diversity = false ∨ (is.map (·.post.author_id)).Nodup)
    (inside : o = 1 ∨ ∀ i ∈ is, i.post.in_network = some true ∧
      (K.raw.oon_rescore_in_network_replies_retweets = false ∨ i.post.in_reply_to = none ∧ i.post.retweeted = none)) :
    (rankerOut m K { effective_oon_weight := o } x none is).scores = localFinal m K bigV is := final_equal m hm K o x bigV is off h once inside

/-- **At the published values a local lead of 16/3 is safe**: with cached weighted scores and no topic request, the ranker never puts such a post
lower, and if its score is positive it stays strictly ahead. This is about exact numbers. -/
theorem published_lead {is : List (Item Rat)} (bigV : Bool) (h : ∀ i ∈ is, i.post.weighted_score.isSome = true) {i j : Nat} {a b a' b' : Rat}
    (ha : (localFinal ratLibm (Witness.knobs rat "weighted") bigV is)[i]? = some a) (hb : (localFinal ratLibm (Witness.knobs rat "weighted") bigV is)[j]? = some b)
    (nn : 0 ≤ b) (lead : 16 / 3 * b ≤ a)
    (ha' : (rankerOut ratLibm (Witness.knobs rat "weighted") (Witness.ctx rat) true none is).scores[i]? = some a')
    (hb' : (rankerOut ratLibm (Witness.knobs rat "weighted") (Witness.ctx rat) true none is).scores[j]? = some b') : b' ≤ a' ∧ (0 < a → b' < a') :=
  ⟨Witness.published_lead bigV h ha hb nn lead ha' hb', fun pos => Witness.published_lead_strict bigV h ha hb nn lead pos ha' hb'⟩

variable {pow : Float → Float → Float} {O : OutcomeProof.Outside Float} {q : OutcomeProof.Req Float} {cs : List (OutcomeProof.Cand Float)}
  {ps : List (Post' Float × Option (Payload Float))} {K : Knobs Float} {n : Option Int} {p : ColdProof.Switches Float} {k : OutcomeProof.Knobs Float}

/-- **One request, with an error and with an answer, on `f64`.** The answer is the ranker's value-model stage for this pool, which `ranker_source`
gets from the ranker's text. `o` is the outcome of the cold start for this request at this moment. It is the same in both runs (`Drawn.one`),
so the answer is about the pool that this run sends. If the weighted scores are the same (`SameWeighted`), then every post keeps its weighted
score, and its final score after the answer is the one after the error, times its author factor, times its network factor. No id repeats, no
author has a bonus, and `MultiplierPreOffset` is off, as published. -/
theorem answer_or_error (Q : Request pow O q cs ps K n p k) (nd : (cs.map OutcomeProof.Cand.id).Nodup) (off : K.raw.multiplier_pre_offset = false)
    (w : Float) (x : Bool) (same : ∀ o, ∀ i ∈ itemsOf ps o, SameWeighted K x (big n) (itemsOf ps o) i) (b : OutcomeProof.Built) (st e : Val Float) (t : OutcomeProof.Past Float) :
    ∃ o, ∃ (A B : List (OutcomeProof.Cand Float)), ∃ t1 t2, (RankerOutcome.Local (withText (f64 pow) O) q cs p o ∧ Drawn (withText (f64 pow) O) q cs t o) ∧
      RankerOutcome.stage (served (f64 pow) O (.error e)) b q cs st t = .ok (.list (A.map OutcomeProof.Cand.enc)) t1 ∧
      RankerOutcome.stage (served (f64 pow) O (.ok (replyOf cs (rankerOut (floatLibm pow) K { effective_oon_weight := w } x none (itemsOf ps o))))) b q cs st t =
        .ok (.list (B.map OutcomeProof.Cand.enc)) t2 ∧
      A.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧ B.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧
      A.map (·.weighted) = B.map (·.weighted) ∧
      ∀ i, i < cs.length → ∃ f mu, (factors (floatLibm pow) K { effective_oon_weight := w } x (big n) (itemsOf ps o))[i]? = some mu ∧
        (A.map (·.score))[i]? = some (some f) ∧ (B.map (·.score))[i]? = some (some (f * mu.author_diversity * mu.oon)) := by
  obtain ⟨o, A, t1, L, run, ids, s, u⟩ := stage_error Q b st t e
  have len : (itemsOf ps o).length = cs.length := by simp [itemsOf, Q.length]
  obtain ⟨l1, l2⟩ := ranker_lengths (floatLibm pow) K { effective_oon_weight := w } x none (itemsOf ps o)
  obtain ⟨-, B, t2, -, run', ids', s', u'⟩ := stage_answer Q nd b st t _ (l1.trans len) (l2.trans len)
  have z : Arith.beq (ForYou.Scoring.zero : Float) ForYou.Scoring.zero = true := by decide +kernel
  have f := final_same (floatLibm pow) K { effective_oon_weight := w } x (big n) (itemsOf ps o) z off (same o)
  refine ⟨o, A, B, t1, t2, L, run, run', ids, ids', ?_, fun i lt => ?_⟩
  · rw [u, u', f]
  · have a : i < (localFinal (floatLibm pow) K (big n) (itemsOf ps o)).length := by
      have := congrArg List.length s
      have m := congrArg List.length ids
      simp only [List.length_map] at this m; omega
    have c : i < (factors (floatLibm pow) K { effective_oon_weight := w } x (big n) (itemsOf ps o)).length := by
      have l := l1
      rw [f] at l
      simp only [ForYou.Scoring.zip3, List.length_zipWith, List.length_zip] at l
      unfold factors; omega
    refine ⟨(localFinal (floatLibm pow) K (big n) (itemsOf ps o))[i], _, List.getElem?_eq_getElem c, ?_, ?_⟩
    · rw [s, List.getElem?_map, List.getElem?_eq_getElem a]; rfl
    · rw [s', List.getElem?_map, final_at (floatLibm pow) K w x (big n) (itemsOf ps o) z off (same o) (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem c)]
      rfl

/-! ## 4. Without config sync -/

/-- **Without parameters**, which is the case without config sync, the parsed `compute` of the ranker has no output and `served_pre_dpp_scores`
returns the scores that it was sent. If the ranker answers with those and no weighted score, every post ends as after an error. The
DPP step can still reorder them. -/
theorem config_off {α : Type} [Arith α] (fm : FloatModel α) (H : ScoringInputs.Host α) (r : ScoringInputs.Req α) (is : List (Item α)) (K : Knobs α)
    (hr : r.candidates.map (·.2) = rows K is) (D : Val α) (on : Bool) {O : OutcomeProof.Outside α} {q : OutcomeProof.Req α}
    {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α} (P : Pool cs o is) (nd : (cs.map OutcomeProof.Cand.id).Nodup) (len : o.scores.length = cs.length) :
    ScoringInputs.computeFn fm H [ScoringInputs.reqV r, .none, ScoringInputs.rulesV on, .bool true, D] = .ok (.none, [none, none, none, none, none]) ∧
    ScoringInputs.servedFn fm [ScoringInputs.reqV r, .none] = .ok (.list (o.scores.map fun s => .some (.flt s)), [none, none]) ∧
    ∀ cs', RankerOutcome.Kept O q cs o (some (copyOf cs o.scores)) cs' → RankerOutcome.Kept O q cs o none cs' := by
  obtain ⟨a, b⟩ := ranker_off fm H r is K hr D on
  refine ⟨a, ?_, fun cs' h => copied nd len h⟩
  have : is.map (·.score) = o.scores := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    by_cases lt : i < is.length
    · rw [List.getElem?_eq_getElem lt, P.score i _ (List.getElem?_eq_getElem lt)]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [len, ← P.length]; omega)]; rfl
  rw [b, ← this, List.map_map]; rfl

/-! ## 5. Orders that differ -/

open Witness in
/-- **The order can change with equal parameters**, at the published values. Each `Turns` is about the whole stage of the home mixer after an
error, and after the answer that the parsed ranker computes. `topical` is a request about a topic, and without a topic it keeps its order. In `almost` the
post that falls behind had 5.3 times the score of the other. The predictions and the cached scores are made up. -/
theorem orders_change :
    Turns "weighted" (network (f64 Witness.pow)) 0 1 ∧ Turns "weighted" (author (f64 Witness.pow)) 1 2 ∧ Turns "weighted" (watch (f64 Witness.pow)) 0 1 ∧
    Turns "weighted" (profile (f64 Witness.pow)) 0 1 ∧ Turns "weighted" (marked (f64 Witness.pow)) 0 1 ∧ Turns "weighted" (Witness.cached (f64 Witness.pow)) 0 1 ∧
    Turns "weighted" (session (f64 Witness.pow)) 0 1 ∧ Turns "weighted" (topical (f64 Witness.pow)) 0 1 true ∧
    Turns "weighted" (almost (f64 Witness.pow)) 10 11 ∧
    Turns "multiplicative" (network (f64 Witness.pow)) 0 1 ∧ Turns "multiplicative" (watch (f64 Witness.pow)) 0 1 :=
  ⟨network_turns, author_turns, watch_turns, profile_turns, marked_turns, cached_turns, session_turns, topic_turns.1, almost_turns, multiplicative_turns⟩

open Witness in
/-- The numbers of nine pools in exact arithmetic: local weighted, local final, ranker weighted and ranker final scores. -/
theorem numbers :
    four ratLibm rat "weighted" (network rat) = ([0.355, 0.3196], [0.355, 0.3196], [0.355, 0.3196], [0.26625, 0.3196]) ∧
    four ratLibm rat "weighted" (author rat) = ([0.355, 0.3196, 0.2842], [0.355, 0.3196, 0.2842], [0.355, 0.3196, 0.2842], [0.355, 0.19975, 0.2842]) ∧
    four ratLibm rat "weighted" (watch rat) = ([0.355, 0.3196], [0.355, 0.3196], [0.355, 0.4696], [0.355, 0.4696]) ∧
    four ratLibm rat "weighted" (profile rat) = ([0.355, 0.3196], [0.355, 0.3196], [0.355, 0.4396], [0.355, 0.4396]) ∧
    four ratLibm rat "weighted" (marked rat) = ([0.5342, 0.3196], [0.5342, 0.3196], [0.2842, 0.3196], [0.2842, 0.3196]) ∧
    four ratLibm rat "weighted" (Witness.cached rat) = ([3.5, 3.3], [3.5, 3.3], [3.5, 3.3], [2.625, 3.3]) ∧
    four ratLibm rat "weighted" (session rat) = ([0.355, 0.3196], [0.355, 0.3196], [0.3325, 0.3421], [0.3325, 0.3421]) ∧
    four ratLibm rat "weighted" (topical rat) true = ([0.355, 0.2134], [0.355, 0.2134], [0.355, 0.2134], [0.1775, 0.2134]) ∧
    four ratLibm rat "weighted" (tied rat) = ([0.355, 0.355], [0.355, 0.355], [0.355, 0.355], [0.355, 0.221875]) := Witness.numbers

open Witness in
/-- A pool on which both sides give the same scores on `f64`, bit for bit. -/
theorem no_difference : let r := four (floatLibm Witness.pow) (f64 Witness.pow) "weighted" (alike (f64 Witness.pow))
    r.1.map Float.toBits = r.2.2.1.map Float.toBits ∧ r.2.1.map Float.toBits = r.2.2.2.map Float.toBits := alike_same

open Witness in
/-- There is a ranker and a request for which `ranker_source` applies, for each small pool without a NaN. -/
theorem ranker_example {mode : String} {ps : PoolOf Float} (few : ps.length < 16) (calm : tame mode ps = true) (D : Val Float) :
    ∃ v : ForYou.Scoring.VmOut Float, ScoringInputs.computeFn (f64 Witness.pow) host [ScoringInputs.reqV (ask mode ps), .some (ScoringInputs.paramsV (table (f64 Witness.pow) mode)),
      ScoringInputs.rulesV false, .bool true, D] = .ok (.some (ScoringInputs.outputV (fun _ => .list []) v), [none, none, none, none, none]) ∧
      v.toOut = rankerOut (floatLibm Witness.pow) (knobs (f64 Witness.pow) mode) (ctx (f64 Witness.pow)) true none (sentPool (floatLibm Witness.pow) (knobs (f64 Witness.pow) mode) ps) := asked few calm D

end LocalValue
