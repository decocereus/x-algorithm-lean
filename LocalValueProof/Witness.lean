import LocalValueProof.Stage

/-!
Concrete pools at the published defaults. The whole stage and the parsed ranker run on them, on `f64`.

The predictions are made up. They show that an order can change, not how often it does. Each pool is also checked in exact
arithmetic, so no order here comes from rounding.
-/
namespace LocalValueProof.Witness
open Bridge Bridge.Machine
open ForYou.Scoring (Arith Libm Post' Payload RankCand Scores)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {α : Type} [Arith α]

/-! ## 1. The published parameters -/

/-- `powf` is a parameter of the theorems. This one is exact for the exponents that occur here. -/
abbrev pow : Float → Float → Float := ForYou.ScoreBounds.modelF.pow

/-- The declared defaults, with one of the two modes. -/
def table (fm : FloatModel α) (mode : String) : List (String × Val α) := ("ValueModelMode", .str mode) :: ScoringInputs.publishedTable fm
def knobs (fm : FloatModel α) (mode : String) : Knobs α where
  raw := defaults fm
  mode := mode
  exponent := fm.lit 0 1
  offset := fm.lit 0 1
  bias := fm.lit 0 1
  sigma := fm.lit 0 1
  salt := ""
theorem full (fm : FloatModel α) (mode : String) : Full (table fm mode) (knobs fm mode) := by
  constructor <;> first | rfl | (constructor <;> rfl)
theorem context (fm : FloatModel α) (mode : String) : ScoringInputs.Table (table fm mode) (ScoringInputs.publishedCtx fm) true := by
  constructor <;> rfl

/-! ## 2. The pools -/

/-- A post of a followed author with one prediction, a like. -/
def liked (fm : FloatModel α) (id author : Nat) (percent : Nat) : Post' α :=
  { tweet_id := id, author_id := author, in_network := some true, phoenix_scores := { favorite_score := some (fm.lit percent 2) } }

abbrev PoolOf (α : Type) := List (Post' α × Option (Payload α))

/-- Two posts alike but for the network. -/
def network (fm : FloatModel α) : PoolOf α := [({ liked fm 1 11 50 with in_network := some false }, none), (liked fm 2 12 45, none)]
/-- Two posts of one author, and one of another. -/
def author (fm : FloatModel α) : PoolOf α := [(liked fm 1 11 50, none), (liked fm 2 11 45, none), (liked fm 3 12 40, none)]
/-- A post whose video is expected to be watched for a minute. -/
def watch (fm : FloatModel α) : PoolOf α := [(liked fm 1 11 50, none),
  ({ liked fm 2 12 45 with phoenix_scores := { favorite_score := some (fm.lit 45 2), video_open_score := some (fm.lit 5 1), home_video_continuation_secs := some (fm.lit 600 1) } }, none)]
/-- A post after which the viewer is expected to spend a minute on the profile. -/
def profile (fm : FloatModel α) : PoolOf α := [(liked fm 1 11 50, none),
  ({ liked fm 2 12 45 with phoenix_scores := { favorite_score := some (fm.lit 45 2), profile_click_score := some (fm.lit 2 1), home_profile_visit_secs := some (fm.lit 600 1) } }, none)]
/-- A post that is marked as not eligible for the reply prediction. -/
def marked (fm : FloatModel α) : PoolOf α := [
  ({ liked fm 1 11 40 with phoenix_scores := { favorite_score := some (fm.lit 40 2), reply_score := some (fm.lit 5 2) } }, some { reply_ineligible := true }),
  (liked fm 2 12 45, none)]
/-- Cached weighted scores. -/
def cached (fm : FloatModel α) : PoolOf α := [
  ({ liked fm 1 11 50 with in_network := some false, weighted_score := some (fm.lit 35 1) }, none), ({ liked fm 2 12 45 with weighted_score := some (fm.lit 33 1) }, none)]
/-- Two posts with nothing but a different session time after them: none, and 200 seconds. -/
def session (fm : FloatModel α) : PoolOf α := [
  ({ liked fm 1 11 50 with phoenix_scores := { favorite_score := some (fm.lit 50 2), home_future_time_5m_secs := some (fm.lit 0 1) } }, none),
  ({ liked fm 2 12 45 with phoenix_scores := { favorite_score := some (fm.lit 45 2), home_future_time_5m_secs := some (fm.lit 2000 1) } }, none)]
/-- A post out of network, far ahead. Only a topic request turns this. -/
def topical (fm : FloatModel α) : PoolOf α := [({ liked fm 1 11 50 with in_network := some false }, none), (liked fm 2 12 30, none)]
/-- Ten posts of one author, a post out of network of the same author with 5.3, and one of another author with 1. The lead is just under 16/3. -/
def almost (fm : FloatModel α) : PoolOf α := (List.range 10).map (fun i => ({ liked fm (i + 1) 11 50 with weighted_score := some (fm.lit 100 1) }, none)) ++ [
  ({ liked fm 11 11 50 with in_network := some false, weighted_score := some (fm.lit 53 1) }, none), ({ liked fm 12 12 45 with weighted_score := some (fm.lit 10 1) }, none)]
/-- Two posts of one author with the same prediction. -/
def tied (fm : FloatModel α) : PoolOf α := [(liked fm 1 11 50, none), (liked fm 2 11 50, none)]
/-- Nothing that the two sides treat differently. -/
def alike (fm : FloatModel α) : PoolOf α := [(liked fm 1 11 50, none), (liked fm 2 12 45, none)]

/-! ## 3. The request -/

/-- A pool of fewer than 16 posts gets no lift at the published values. Then the author cold start returns the weighted scores. -/
theorem no_lift {F : Type} {O : OutcomeProof.Outside F} {q : OutcomeProof.Req F} {cs : List (OutcomeProof.Cand F)} {o : ColdProof.Outcome F}
    (L : RankerOutcome.Local O q cs (ColdStartSelection.published O.cold.fm) o) (few : cs.length < 16) : o = ⟨cs.map (OutcomeProof.weigh O q), none⟩ := by
  have none' : o.lift = none := by
    cases e : o.lift with
    | none => rfl
    | some l =>
      obtain ⟨-, -, a, b, -⟩ := L.lifted l.1 l.2 e
      have := (ColdStartSelection.published_rank O.cold.fm _).2 l.2 a b
      simp only [List.length_map] at this
      omega
  obtain ⟨scores, lift⟩ := o
  simp only at none'; subst none'
  congr 1
  exact List.ext_getElem? fun i => L.kept i fun _ h => by cases h

/-- The candidate of the home mixer for a post. -/
def cand (p : Post' Float) : OutcomeProof.Cand Float where
  post := { tweet_id := p.tweet_id, author_id := p.author_id, in_reply_to_tweet_id := p.in_reply_to, retweeted_tweet_id := p.retweeted, rest := [
    ("phoenix_scores", homeScoresV p.phoenix_scores []), ("in_network", optV boolV p.in_network), ("is_mutual_follow_author", optV boolV p.mutual_follow),
    ("min_video_duration_ms", optV i32V p.min_video_duration_ms), ("quoted_video_duration_ms", optV i32V p.quoted_video_duration_ms)] }
  weighted := p.weighted_score
theorem cand_holds (p : Post' Float) : Holds (cand p) p := by constructor <;> first | rfl | exact ⟨_, rfl⟩

def cands (ps : PoolOf Float) : List (OutcomeProof.Cand Float) := ps.map fun p => cand p.1

/-- Everything outside the texts. The clock, the draws and the services are those of `OutcomeProof.Examples`. -/
def outside : OutcomeProof.Outside Float :=
  { ({ posts := [] } : OutcomeProof.Examples.Case).outside with cold := { OutcomeProof.Examples.cold with fm := f64 pow } }
/-- A request with the declared switches of the stage and of the value model. The viewer has 120 followers. -/
def query (mode : String) : OutcomeProof.Req Float where
  base := { params := RankerOutcome.declared outside ++ table (f64 pow) mode, rest := [("user_features", .struct "UserFeatures" [("follower_count", optV i64V (some 120))])] }

theorem machine : ColdStartSelection.Binary64 outside.cold pow := ⟨rfl, rfl, fun _ lo _ h => ⟨Nat.le_refl lo, h⟩⟩

theorem request (mode : String) (ps : PoolOf Float) : Request pow outside (query mode) (cands ps) ps (knobs (f64 pow) mode) (some 120)
    (ColdStartSelection.published outside.cold.fm) (RankerOutcome.defaults outside) where
  machine := machine
  setting := {
    laws := machine.laws
    cold := by constructor <;> first | rfl | simp [ColdStartSelection.published]
    knobs := by constructor <;> rfl
    counts := by
      intro c m f e
      simp only [cands, List.map_map, List.mem_map] at m
      obtain ⟨p, -, rfl⟩ := m
      cases e }
  answers := by constructor <;> intro _ _ <;> exact ⟨_, rfl⟩
  no_critic := by unfold OutcomeProof.wants RankerOutcome.defaults; simp
  no_reply := by
    cases ps with
    | nil => rfl
    | cons p ps => rfl
  asks := by
    constructor
    · constructor <;> rfl
    · exact ⟨_, _, rfl, rfl⟩
  length := by simp [cands]
  holds i c p hc hp := by
    simp only [cands, List.getElem?_map, hp, Option.map_some, Option.some.injEq] at hc
    subst hc; exact cand_holds p.1

/-! ## 4. One pool, both ways -/

/-- The pool as the ranker gets it. No post is lifted. -/
def sentPool (m : Libm α) (K : Knobs α) (ps : PoolOf α) : List (Item α) :=
  ps.map fun p => { post := p.1, score := ForYou.Scoring.localWeighted m (homeS K) false p.1, payload := p.2 }
/-- `scoring_context` at the published values: 0.75, or 0.5 for a request about a topic. -/
def ctx (fm : FloatModel α) (topic : Bool := false) : ForYou.Scoring.Ctx α := ctxS (if topic then fm.lit 5 1 else fm.lit 75 2)

theorem sent_is {mode : String} {ps : PoolOf Float} {o : ColdProof.Outcome Float} (few : ps.length < 16)
    (L : RankerOutcome.Local (withText (f64 pow) outside) (query mode) (cands ps) (ColdStartSelection.published outside.cold.fm) o) :
    itemsOf ps o = sentPool (floatLibm pow) (knobs (f64 pow) mode) ps := by
  have e : o = _ := no_lift L (by simpa [cands] using few)
  refine List.ext_getElem? fun i => ?_
  rw [items_at, sentPool, List.getElem?_map]
  cases h : ps[i]? with
  | none => rfl
  | some p =>
    have w := weigh_text (f64_reads pow) (unit_float pow) outside (request mode ps).asks (cand_holds p.1)
    have s : o.scores[i]? = some (ForYou.Scoring.localWeighted (floatLibm pow) (homeS (knobs (f64 pow) mode)) false p.1) := by
      rw [e]; simp only [cands, List.map_map, List.getElem?_map, h, Option.map_some, Function.comp]
      exact congrArg some w
    have l : OutcomeProof.liftOf o i = none := by rw [e]; rfl
    simp only [Option.map_some, s, l, Option.getD_some]

/-- Post `i` is before post `j`. -/
def Before (l : List (Option Float)) (i j : Nat) : Prop := ∃ x y, l[i]? = some (some x) ∧ l[j]? = some (some y) ∧ y < x

/-- **One request, two orders.** After an error of the ranker post `i` has the higher final score. The parsed ranker, with the same table, gives
`out` for the rows of this request, and after that answer post `j` has the higher one. -/
structure Turns (mode : String) (ps : PoolOf Float) (i j : Nat) (topic : Bool := false) : Prop where
  error : ∀ (b : OutcomeProof.Built) (st : Val Float) (t : OutcomeProof.Past Float) (e : Val Float), ∃ (cs' : List (OutcomeProof.Cand Float)), ∃ t',
    RankerOutcome.stage (served (f64 pow) outside (.error e)) b (query mode) (cands ps) st t = .ok (.list (cs'.map OutcomeProof.Cand.enc)) t' ∧
      cs'.map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) ∧ Before (cs'.map OutcomeProof.Cand.score) i j
  answer : ∃ out : ForYou.Scoring.Out Float,
    (∀ (H : ScoringInputs.Host Float) (r : ScoringInputs.Req Float) (D : Val Float) (hv : List (String × Float × Float) → Val Float)
        (head : ForYou.Scoring.Cand Float → List (String × Float × Float)),
      H.weights = rankerWeights (f64 pow) → H.scores = rankerScores (f64 pow) → H.debias = none →
      (∀ c, H.heads [(rankW (f64 pow) (knobs (f64 pow) mode)).enc, ScoringInputs.candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none])) →
      r.candidates.map (·.2) = rows (knobs (f64 pow) mode) (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps) → r.topic = topic →
      r.viewer_id < 2 ^ 64 → 0 ≤ r.now H.clock ∧ r.now H.clock < 2 ^ 63 →
      ∃ v : ForYou.Scoring.VmOut Float, ScoringInputs.computeFn (f64 pow) H [ScoringInputs.reqV r, .some (ScoringInputs.paramsV (table (f64 pow) mode)),
        ScoringInputs.rulesV false, .bool true, D] = .ok (.some (ScoringInputs.outputV hv v), [none, none, none, none, none]) ∧ v.toOut = out) ∧
    ∀ (b : OutcomeProof.Built) (st : Val Float) (t : OutcomeProof.Past Float), ∃ (cs' : List (OutcomeProof.Cand Float)), ∃ t',
      RankerOutcome.stage (served (f64 pow) outside (.ok (replyOf (cands ps) out))) b (query mode) (cands ps) st t = .ok (.list (cs'.map OutcomeProof.Cand.enc)) t' ∧
        cs'.map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) ∧ Before (cs'.map OutcomeProof.Cand.score) j i

/-- Post `i` has the higher number. -/
def above (lt : α → α → Bool) (l : List α) (i j : Nat) : Bool := match l[i]?, l[j]? with
  | some x, some y => lt y x
  | _, _ => false
/-- What has to be computed: the two orders. -/
def turned (m : Libm α) (fm : FloatModel α) (mode : String) (ps : PoolOf α) (i j : Nat) (topic : Bool := false) : Bool :=
  above fm.lt (localFinal m (knobs fm mode) false (sentPool m (knobs fm mode) ps)) i j &&
  above fm.lt (rankerOut m (knobs fm mode) (ctx fm topic) true none (sentPool m (knobs fm mode) ps)).scores j i
/-- No NaN is sorted. -/
def tame (mode : String) (ps : PoolOf Float) : Bool :=
  let K := knobs (f64 pow) mode
  let far := farInputs K true none (sentPool (floatLibm pow) K ps)
  (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted (floatLibm pow) (rankS K) c) c.author_exploration_bonus (rankS K))).all
    fun x => !x.isNaN

theorem above_before {l : List Float} {i j : Nat} (h : above (f64 pow).lt l i j = true) : Before (l.map some) i j := by
  unfold above at h
  cases a : l[i]? with
  | none => rw [a] at h; simp at h
  | some x =>
    cases b : l[j]? with
    | none => rw [a, b] at h; simp at h
    | some y =>
      rw [a, b] at h
      exact ⟨x, y, by simp [a], by simp [b], by simpa [f64] using h⟩

/-- **The parsed ranker on such a pool.** -/
theorem ranker_on {mode : String} {ps : PoolOf Float} {topic : Bool} (few : ps.length < 16) (calm : tame mode ps = true) (H : ScoringInputs.Host Float)
    (r : ScoringInputs.Req Float) (D : Val Float) (hv : List (String × Float × Float) → Val Float)
    (head : ForYou.Scoring.Cand Float → List (String × Float × Float)) (hw : H.weights = rankerWeights (f64 pow)) (hs : H.scores = rankerScores (f64 pow))
    (hd : H.debias = none)
    (hh : ∀ c, H.heads [(rankW (f64 pow) (knobs (f64 pow) mode)).enc, ScoringInputs.candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none]))
    (hr : r.candidates.map (·.2) = rows (knobs (f64 pow) mode) (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps)) (ht : r.topic = topic)
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now H.clock ∧ r.now H.clock < 2 ^ 63) :
    ∃ v : ForYou.Scoring.VmOut Float, ScoringInputs.computeFn (f64 pow) H [ScoringInputs.reqV r, .some (ScoringInputs.paramsV (table (f64 pow) mode)),
      ScoringInputs.rulesV false, .bool true, D] = .ok (.some (ScoringInputs.outputV hv v), [none, none, none, none, none]) ∧
      v.toOut = rankerOut (floatLibm pow) (knobs (f64 pow) mode) (ctx (f64 pow) topic) true none (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps) := by
  have len : r.candidates.length = ps.length := by have := congrArg List.length hr; simpa [rows, sentPool] using this
  obtain ⟨v, a, b, -⟩ := ranker_run (f64_reads pow) (totals_float pow) (unit_float pow) H hw hs hd (full (f64 pow) mode)
    (show (f64 pow).le ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true by decide +kernel) (context (f64 pow) mode) r
    (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps) hr D false hv head hh hid hnow (by omega) (if topic then (f64 pow).lit 5 1 else (f64 pow).lit 75 2)
    (by
      have := ScoringInputs.published_ctx (f64 pow) (show Arith.le (ForYou.Scoring.zero : Float) (-(Float.ofScientific 10 true 1)) = false from by decide +kernel)
        r.topic r.viewer_id (r.now H.clock) r.following
      rw [this, ht]) rfl rfl
    (by
      intro a
      refine Nat.lt_of_le_of_lt List.count_le_length ?_
      simp [sentPool]; omega)
    (by
      intro i hi k hk
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hi
      cases hk)
    (sortable_float pow _ (by
      intro x hx
      have := List.all_eq_true.mp calm x hx
      simpa using this))
  exact ⟨v, a, b⟩

theorem turns {mode : String} {ps : PoolOf Float} {i j : Nat} {topic : Bool} (few : ps.length < 16) (nd : (ps.map (·.1.tweet_id)).Nodup) (calm : tame mode ps = true)
    (h : turned (floatLibm pow) (f64 pow) mode ps i j topic = true) : Turns mode ps i j topic := by
  unfold turned at h
  rw [Bool.and_eq_true] at h
  have ids : (cands ps).map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) := by simp only [cands, List.map_map]; rfl
  refine ⟨fun b st t e => ?_, _, fun H r D hv head hw hs hd hh hr ht hid hnow => ranker_on few calm H r D hv head hw hs hd hh hr ht hid hnow, fun b st t => ?_⟩
  · obtain ⟨o, cs', t', L, run, is, s, -⟩ := stage_error (request mode ps) b st t e
    refine ⟨cs', t', run, is.trans ids, ?_⟩
    rw [sent_is few L.1] at s
    rw [s]; exact above_before h.1
  · obtain ⟨l1, l2⟩ := ranker_lengths (floatLibm pow) (knobs (f64 pow) mode) (ctx (f64 pow) topic) true none (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps)
    have len : (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps).length = (cands ps).length := by simp [sentPool, cands]
    obtain ⟨o, cs', t', L, run, is, s, -⟩ := stage_answer (request mode ps) (by rw [ids]; exact nd) b st t _ (l1.trans len) (l2.trans len)
    refine ⟨cs', t', run, is.trans ids, ?_⟩
    rw [s]; exact above_before h.2

/-- `List.mergeSort` does not run in the kernel, so it is replaced by an equal sort first. -/
macro "compute" : tactic => `(tactic|
  (simp only [turned, tame, localFinal, rankerOut, ForYou.Scoring.valueScores, ForYou.Scoring.valueScoresWith, ForYou.Scoring.multipliers,
      ForYou.Scoring.authorPoolCounts, ForYou.Scoring.coldStart, ForYou.Scoring.sortDesc, ForYou.Scoring.descOrder, ForYou.ScoreBounds.sort_fuel]
   decide +kernel))

/-! ## 5. The orders -/

/-- The network factor of 0.75. -/
theorem network_turns : Turns "weighted" (network (f64 pow)) 0 1 := turns (by decide) (by decide) (by compute) (by compute)
/-- The second post of an author is multiplied by 0.625. -/
theorem author_turns : Turns "weighted" (author (f64 pow)) 1 2 := turns (by decide) (by decide) (by compute) (by compute)
/-- The local weights drop the watch time. -/
theorem watch_turns : Turns "weighted" (watch (f64 pow)) 0 1 := turns (by decide) (by decide) (by compute) (by compute)
/-- And the time on the profile. -/
theorem profile_turns : Turns "weighted" (profile (f64 pow)) 0 1 := turns (by decide) (by decide) (by compute) (by compute)
/-- Only the ranker clears the reply prediction of a marked post. -/
theorem marked_turns : Turns "weighted" (marked (f64 pow)) 0 1 := turns (by decide) (by decide) (by compute) (by compute)
/-- Cached weighted scores do not prevent it. -/
theorem cached_turns : Turns "weighted" (Witness.cached (f64 pow)) 0 1 := turns (by decide) (by decide) (by compute) (by compute)
/-- Nor does the multiplicative mode. -/
theorem multiplicative_turns : Turns "multiplicative" (network (f64 pow)) 0 1 ∧ Turns "multiplicative" (watch (f64 pow)) 0 1 :=
  ⟨turns (by decide) (by decide) (by compute) (by compute), turns (by decide) (by decide) (by compute) (by compute)⟩

/-- The session time after a post is not a small matter: 200 seconds more are worth 0.045. -/
theorem session_turns : Turns "weighted" (session (f64 pow)) 0 1 := turns (by decide) (by decide) (by compute) (by compute)
/-- The network factor of 0.5 on a topic request. With 0.75 this pool keeps its order. -/
theorem topic_turns : Turns "weighted" (topical (f64 pow)) 0 1 true ∧ turned (floatLibm pow) (f64 pow) "weighted" (topical (f64 pow)) 0 1 = false :=
  ⟨turns (by decide) (by decide) (by compute) (by compute), by compute⟩
/-- A lead of 5.3 is not enough. -/
theorem almost_turns : Turns "weighted" (almost (f64 pow)) 10 11 := turns (by decide) (by decide) (by compute) (by compute)

/-- **The same orders in exact arithmetic.** So none of them comes from rounding. -/
theorem exact_turns : turned ratLibm rat "weighted" (network rat) 0 1 = true ∧ turned ratLibm rat "weighted" (author rat) 1 2 = true ∧
    turned ratLibm rat "weighted" (watch rat) 0 1 = true ∧ turned ratLibm rat "weighted" (profile rat) 0 1 = true ∧
    turned ratLibm rat "weighted" (marked rat) 0 1 = true ∧ turned ratLibm rat "weighted" (Witness.cached rat) 0 1 = true ∧
    turned ratLibm rat "weighted" (session rat) 0 1 = true ∧ turned ratLibm rat "weighted" (topical rat) 0 1 true = true ∧
    turned ratLibm rat "weighted" (almost rat) 10 11 = true ∧ turned ratLibm rat "multiplicative" (network rat) 0 1 = true ∧
    turned ratLibm rat "multiplicative" (watch rat) 0 1 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> compute

/-- The final and the weighted scores of both sides. -/
def four (m : Libm α) (fm : FloatModel α) (mode : String) (ps : PoolOf α) (topic : Bool := false) : List α × List α × List α × List α :=
  let is := sentPool m (knobs fm mode) ps
  let out := rankerOut m (knobs fm mode) (ctx fm topic) true none is
  (localScores m (knobs fm mode) false is, localFinal m (knobs fm mode) false is, out.weighted, out.scores)
/-- **The exact numbers**: local weighted, local final, ranker weighted, ranker final. In the pools `network`, `author`, `cached`, `topical` and
`tied` the weighted scores are the same and only the final scores differ. In the others the weighted scores already differ. -/
theorem numbers :
    four ratLibm rat "weighted" (network rat) = ([0.355, 0.3196], [0.355, 0.3196], [0.355, 0.3196], [0.26625, 0.3196]) ∧
    four ratLibm rat "weighted" (author rat) = ([0.355, 0.3196, 0.2842], [0.355, 0.3196, 0.2842], [0.355, 0.3196, 0.2842], [0.355, 0.19975, 0.2842]) ∧
    four ratLibm rat "weighted" (watch rat) = ([0.355, 0.3196], [0.355, 0.3196], [0.355, 0.4696], [0.355, 0.4696]) ∧
    four ratLibm rat "weighted" (profile rat) = ([0.355, 0.3196], [0.355, 0.3196], [0.355, 0.4396], [0.355, 0.4396]) ∧
    four ratLibm rat "weighted" (marked rat) = ([0.5342, 0.3196], [0.5342, 0.3196], [0.2842, 0.3196], [0.2842, 0.3196]) ∧
    four ratLibm rat "weighted" (Witness.cached rat) = ([3.5, 3.3], [3.5, 3.3], [3.5, 3.3], [2.625, 3.3]) ∧
    four ratLibm rat "weighted" (session rat) = ([0.355, 0.3196], [0.355, 0.3196], [0.3325, 0.3421], [0.3325, 0.3421]) ∧
    four ratLibm rat "weighted" (topical rat) true = ([0.355, 0.2134], [0.355, 0.2134], [0.355, 0.2134], [0.1775, 0.2134]) ∧
    four ratLibm rat "weighted" (tied rat) = ([0.355, 0.355], [0.355, 0.355], [0.355, 0.355], [0.355, 0.221875]) := by
  unfold four
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> compute

/-- **And a pool with no difference**, bit for bit: followed authors, one post each, no video, no profile visit and no marks. -/
theorem alike_same : let r := four (floatLibm pow) (f64 pow) "weighted" (alike (f64 pow))
    r.1.map Float.toBits = r.2.2.1.map Float.toBits ∧ r.2.1.map Float.toBits = r.2.2.2.map Float.toBits := by
  unfold four; compute

/-! ## 6. The conditions can be met -/

/-- A ranker with the parsed weights and scorer, without debias. -/
def host : ScoringInputs.Host Float where
  clock := 1790000000000
  coin := false
  rules _ := 0
  debias := none
  weights := rankerWeights (f64 pow)
  scores := rankerScores (f64 pow)
  heads _ := .ok (.list [], [none, none, none])
/-- The request for a pool. -/
def ask (mode : String) (ps : PoolOf Float) : ScoringInputs.Req Float where
  viewer_id := 1700000000000000000
  viewer := some 1790000000000
  following := 120
  topic := false
  include_top_heads := false
  include_all_heads := false
  candidates := (rows (knobs (f64 pow) mode) (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps)).map fun c => (true, c)
/-- So there is a ranker and a request for `Turns.answer`. -/
theorem asked {mode : String} {ps : PoolOf Float} (few : ps.length < 16) (calm : tame mode ps = true) (D : Val Float) :
    ∃ v : ForYou.Scoring.VmOut Float, ScoringInputs.computeFn (f64 pow) host [ScoringInputs.reqV (ask mode ps), .some (ScoringInputs.paramsV (table (f64 pow) mode)),
      ScoringInputs.rulesV false, .bool true, D] = .ok (.some (ScoringInputs.outputV (fun _ => .list []) v), [none, none, none, none, none]) ∧
      v.toOut = rankerOut (floatLibm pow) (knobs (f64 pow) mode) (ctx (f64 pow)) true none (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps) :=
  ranker_on few calm host (ask mode ps) D _ (fun _ => []) rfl rfl rfl (fun _ => rfl) (by simp only [ask, List.map_map]; exact List.map_id'' (fun _ => rfl) _) rfl
    (show 1700000000000000000 < 2 ^ 64 by decide) (show (0 : Int) ≤ 1790000000000 ∧ (1790000000000 : Int) < 2 ^ 63 by decide)

/-- **`SameWeighted` holds at the published values** for each post with a cached score, on `f64` and in exact arithmetic. So `final_same`, `final_at`,
`lead_survives` and `final_equal` apply there. -/
theorem cached_agrees (fm : FloatModel α) (x bigV : Bool) (is : List (Item α)) (i : Item α) (h : i.post.weighted_score.isSome = true) :
    SameWeighted (knobs fm "weighted") x bigV is i := .inl ⟨rfl, h⟩

/-- **A post without a cached score, at the published values on `f64`.** It has the same weighted score on both sides if no video and no profile
visit is predicted for it, it has no session time and no new-to-you prediction out of network, and no mark clears a prediction. Then `answer_or_error` applies to fresh scores too, in both modes. -/
theorem fresh_agrees (mode : String) (x bigV : Bool) (is : List (Item Float)) (i : Item Float)
    (video : i.post.phoenix_scores.video_open_score = none ∨ i.post.phoenix_scores.home_video_continuation_secs = none)
    (visit : i.post.phoenix_scores.profile_click_score = none ∨ i.post.phoenix_scores.home_profile_visit_secs = none)
    (session : i.post.phoenix_scores.home_future_time_5m_secs = none)
    (unexplored : i.post.in_network = some true ∨ i.post.phoenix_scores.post_unexplored_score = none)
    (heads : x = false ∨ ForYou.Scoring.excludeHeads i.payload i.post.phoenix_scores = i.post.phoenix_scores) :
    SameWeighted (knobs (f64 pow) mode) x bigV is i := by
  have none1 : ∀ {a b : Option Float}, a = none ∨ b = none → ForYou.Scoring.product a b = none := by
    rintro a b (rfl | rfl) <;> first | rfl | (cases a <;> rfl)
  have u : poolVideo (rankS (knobs (f64 pow) mode)) x (rows (knobs (f64 pow) mode) is) = none := by
    unfold poolVideo
    rw [ite_eq_left (show Arith.beq (rankS (knobs (f64 pow) mode)).user_video_continuation (ForYou.Scoring.zero : Float) = true by
      show Arith.beq (Float.ofScientific 0 true 1) (ForYou.Scoring.zero : Float) = true; decide +kernel)]
  have f : poolFuture (rankS (knobs (f64 pow) mode)) x (rows (knobs (f64 pow) mode) is) (i.row (knobs (f64 pow) mode)) = none := by
    have e : ForYou.Scoring.futureSecs (ForYou.Scoring.candInput (rankS (knobs (f64 pow) mode)) x (i.row (knobs (f64 pow) mode))) = none := by
      have h : (ForYou.Scoring.candInput (rankS (knobs (f64 pow) mode)) x (i.row (knobs (f64 pow) mode))).phoenix_scores.home_future_time_5m_secs = none := by
        show (if x = true then ForYou.Scoring.excludeHeads i.payload i.post.phoenix_scores else i.post.phoenix_scores).home_future_time_5m_secs = none
        rcases heads with rfl | h
        · exact session
        · rw [h]; cases x <;> exact session
      unfold ForYou.Scoring.futureSecs; rw [h]; rfl
    unfold poolFuture; rw [e]; split <;> rfl
  refine .inr ?_
  rw [u, f]
  refine { video := ?_, user := ?_, profile := ?_, future := ?_, unexplored := ?_, viewer := .inr (.inr ?_), quoted := .inr (.inr ?_), heads := heads }
  · rw [none1 video]; show (ForYou.Scoring.zero : Float) * Float.ofScientific 5 true 3 = ForYou.Scoring.zero * ForYou.Scoring.zero; decide +kernel
  · rw [none1 (.inr rfl)]; show (ForYou.Scoring.zero : Float) * Float.ofScientific 0 true 1 = ForYou.Scoring.zero * ForYou.Scoring.zero; decide +kernel
  · rw [none1 visit]; show (ForYou.Scoring.zero : Float) * Float.ofScientific 1 true 2 = ForYou.Scoring.zero * ForYou.Scoring.zero; decide +kernel
  · show (if ((ForYou.Scoring.zero : Float) * Float.ofScientific 225 true 6).isFinite = true then (ForYou.Scoring.zero : Float) * Float.ofScientific 225 true 6 else ForYou.Scoring.zero) =
      if ((ForYou.Scoring.zero : Float) * ForYou.Scoring.zero).isFinite = true then (ForYou.Scoring.zero : Float) * ForYou.Scoring.zero else ForYou.Scoring.zero
    decide +kernel
  · rcases unexplored with h | h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rw [h]; show (ForYou.Scoring.zero : Float) * Float.ofScientific 2 true 2 = ForYou.Scoring.zero * ForYou.Scoring.zero; decide +kernel
  · show Float.ofScientific 0 true 1 = (ForYou.Scoring.zero : Float); decide +kernel
  · show Float.ofScientific 0 true 1 = (ForYou.Scoring.zero : Float); decide +kernel

/-- `lead_survives` at the published values: a post with 16/3 of the local score of another stays ahead. -/
theorem published_lead {is : List (Item Rat)} (bigV : Bool) (h : ∀ i ∈ is, i.post.weighted_score.isSome = true) {i j : Nat} {a b a' b' : Rat}
    (ha : (localFinal ratLibm (knobs rat "weighted") bigV is)[i]? = some a) (hb : (localFinal ratLibm (knobs rat "weighted") bigV is)[j]? = some b)
    (nn : 0 ≤ b) (lead : 16 / 3 * b ≤ a)
    (ha' : (rankerOut ratLibm (knobs rat "weighted") (ctx rat) true none is).scores[i]? = some a')
    (hb' : (rankerOut ratLibm (knobs rat "weighted") (ctx rat) true none is).scores[j]? = some b') : b' ≤ a' := by
  have e1 : (knobs rat "weighted").raw.author_diversity_floor = 1 / 4 := by decide +kernel
  have e2 : (knobs rat "weighted").raw.author_diversity_decay = 1 / 2 := by decide +kernel
  have e3 : rat.lit 75 2 = 3 / 4 := by decide +kernel
  have c : ctx rat = { effective_oon_weight := 3 / 4 } := by unfold ctx; simp only [Bool.false_eq_true, ite_false]; rw [e3]; rfl
  rw [c] at ha' hb'
  exact lead_survives ratLibm (fun x k => by simp [ratLibm, rat]; intro h; exact absurd (Rat.natCast_nonneg (a := k)) h) (knobs rat "weighted") (3 / 4) (by decide +kernel) (by rw [e2]; decide +kernel) (by rw [e2]; decide +kernel) (by rw [e1]; decide +kernel)
    (by rw [e1]; decide +kernel) true bigV is rfl (fun i hi => cached_agrees rat true bigV is i (h i hi)) ha hb nn (by rw [e1]; grind) ha' hb' (by grind)

/-- The same with a positive score: strictly ahead. -/
theorem published_lead_strict {is : List (Item Rat)} (bigV : Bool) (h : ∀ i ∈ is, i.post.weighted_score.isSome = true) {i j : Nat} {a b a' b' : Rat}
    (ha : (localFinal ratLibm (knobs rat "weighted") bigV is)[i]? = some a) (hb : (localFinal ratLibm (knobs rat "weighted") bigV is)[j]? = some b)
    (nn : 0 ≤ b) (lead : 16 / 3 * b ≤ a) (pos : 0 < a)
    (ha' : (rankerOut ratLibm (knobs rat "weighted") (ctx rat) true none is).scores[i]? = some a')
    (hb' : (rankerOut ratLibm (knobs rat "weighted") (ctx rat) true none is).scores[j]? = some b') : b' < a' := by
  have e1 : (knobs rat "weighted").raw.author_diversity_floor = 1 / 4 := by decide +kernel
  have e2 : (knobs rat "weighted").raw.author_diversity_decay = 1 / 2 := by decide +kernel
  have e3 : rat.lit 75 2 = 3 / 4 := by decide +kernel
  have c : ctx rat = { effective_oon_weight := 3 / 4 } := by unfold ctx; simp only [Bool.false_eq_true, ite_false]; rw [e3]; rfl
  rw [c] at ha' hb'
  exact lead_strict ratLibm (fun x k => by simp [ratLibm, rat]; intro h; exact absurd (Rat.natCast_nonneg (a := k)) h) (knobs rat "weighted") (3 / 4) (by decide +kernel) (by rw [e2]; decide +kernel) (by rw [e2]; decide +kernel) (by rw [e1]; decide +kernel)
    (by rw [e1]; decide +kernel) true bigV is rfl (fun i hi => cached_agrees rat true bigV is i (h i hi)) ha hb nn (by rw [e1]; grind) ha' hb' pos

end LocalValueProof.Witness
