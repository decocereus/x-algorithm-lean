import ReplyPathProof.Round

/-!
A server and a request for which the conditions of the round hold, at the published parameters and on `f64`. The pools are those of
`LocalValueProof/Witness.lean`, with made-up predictions.
-/
namespace ReplyPathProof.Witness
open Bridge Bridge.Machine
open LocalValueProof
open LocalValueProof.Witness (pow table knobs PoolOf cands query sentPool host ask)
open ScoringInputs (Ans Fn Req Sent)
open OutcomeProof (Row)
open ForYou.Scoring (Arith Libm VmOut Post' Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]

/-! ## 1. The published switches -/

def switches (fm : FloatModel α) : Switches α where
  compute := true
  dpp := true
  topic_dpp := false
  theta := fm.lit 65 2
  max_rank := 150
  greedy := false
  window := 0
  half := fm.lit 25 1
  lambda := fm.lit 5 1
  demotion := false
  demotion_multiplier := fm.lit 3 1
  demotion_ratio := fm.lit 7 2
  demotion_likes := 50
  demotion_link := fm.lit 15 1
  demotion_size := 35
  demotion_both := false
  dedup := true
  md5 := true
  critic := fm.lit 0 1
  critic_top := 200

/-- The declared defaults of `vm-ranker/params.rs`, as parsed in `Bridge/SourceParams.lean`. -/
theorem published (fm : FloatModel α) (mode : String) : Has (table fm mode) (switches fm) := by
  constructor <;> first | rfl | exact ⟨by show 150 < 2 ^ 32; decide, by show 0 < 2 ^ 32; decide, by show 200 < 2 ^ 32; decide, by show 35 < 2 ^ 32; decide⟩

/-! ## 2. A server with a config -/

def outside (mode : String) : Outside Float where
  compute := linkCompute (f64 pow) host
  resolve _ := table (f64 pow) mode
  anonymous := table (f64 pow) mode
  demote := .ok
  dedup := .ok
  critic := .ok
  diversify := fun _ _ _ => .stuck "DPP"
  history _ := []
  codes _ := []
  dropped := false
/-- `--config-sync-enabled`, and no DPP. -/
def configured : Server Float := ⟨none, false, true⟩
def call (mode : String) (ps : PoolOf Float) : Call Float := ⟨ask mode ps, "", false, none⟩
/-- What the parsed ranker gives for the pool. -/
def out (mode : String) (ps : PoolOf Float) : ForYou.Scoring.Out Float :=
  rankerOut (floatLibm pow) (knobs (f64 pow) mode) (ctxS ((f64 pow).lit 75 2)) true (some host.rules) (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps)

/-- No NaN is sorted. -/
def tame (mode : String) (ps : PoolOf Float) : Bool :=
  let K := knobs (f64 pow) mode
  let far := farInputs K true (some host.rules) (sentPool (floatLibm pow) K ps)
  (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted (floatLibm pow) (rankS K) c) c.author_exploration_bonus (rankS K))).all
    fun x => !x.isNaN

/-- **All conditions hold** for each small pool without a NaN, at the published values and with content dedup that finds no repeat. -/
theorem values {mode : String} {ps : PoolOf Float} (few : ps.length < 16) (calm : tame mode ps = true) (D : Val Float) :
    Values (f64 pow) (floatLibm pow) (outside mode) host configured (call mode ps) D (knobs (f64 pow) mode) (switches (f64 pow)) ((f64 pow).lit 75 2) true
      (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps) (fun _ => []) where
  link := rfl
  weights := rfl
  scores := rfl
  debias := rfl
  config := rfl
  table := ⟨table (f64 pow) mode, ScoringInputs.publishedCtx (f64 pow), rfl, LocalValueProof.Witness.full _ mode, published _ mode, LocalValueProof.Witness.context _ mode,
    ScoringInputs.published_ctx (f64 pow) (show Arith.le (ForYou.Scoring.zero : Float) (-(Float.ofScientific 10 true 1)) = false from by decide +kernel) false _ _ _⟩
  asked := rfl
  no_dpp := rfl
  sigma := by show (f64 pow).le ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true; decide +kernel
  pool := by simp only [call, ask, List.map_map]; exact List.map_id'' (fun _ => rfl) _
  heads _ := rfl
  viewer := by show 1700000000000000000 < 2 ^ 64; decide
  now := by show (0 : Int) ≤ 1790000000000 ∧ (1790000000000 : Int) < 2 ^ 63; decide
  size := by simp [call, ask, rows, sentPool]; omega
  pre := rfl
  diversity := rfl
  authors a := by refine Nat.lt_of_le_of_lt List.count_le_length ?_; simp [sentPool]; omega
  lifts i hi k hk := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hi
    cases hk
  sorts := sortable_float pow _ (by
    intro x hx
    have := List.all_eq_true.mp calm x hx
    simpa using this)
  still := chain_dedup rfl rfl (.inr (.inl (by decide +kernel))) _

/-! ## 3. The round -/

/-- **An error and an answer for one request**, with the server above. Nothing is assumed about the reply: `r` is what the parsed `rank` returns. -/
theorem round {mode : String} {ps : PoolOf Float} (few : ps.length < 16) (nd : (ps.map (·.1.tweet_id)).Nodup) (calm : tame mode ps = true) (D : Val Float)
    (b : OutcomeProof.Built) (st e : Val Float) (t : OutcomeProof.Past Float) :
    ∃ (r : List (Row Float)) (A B : List (OutcomeProof.Cand Float)) (t1 : _) (t2 : _), Gives (f64 pow) (outside mode) configured (call mode ps) D r ∧
      RankerOutcome.stage (served (f64 pow) LocalValueProof.Witness.outside (.error e)) b (query mode) (cands ps) st t = .ok (.list (A.map OutcomeProof.Cand.enc)) t1 ∧
      RankerOutcome.stage (served (f64 pow) LocalValueProof.Witness.outside (.ok r)) b (query mode) (cands ps) st t = .ok (.list (B.map OutcomeProof.Cand.enc)) t2 ∧
      A.map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) ∧ B.map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) ∧
      A.map (·.score) = (localFinal (floatLibm pow) (knobs (f64 pow) mode) false (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps)).map some ∧
      B.map (·.score) = (out mode ps).scores.map some ∧ B.map (·.weighted) = (out mode ps).weighted.map some := by
  have ids : (cands ps).map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) := by simp only [cands, List.map_map]; rfl
  obtain ⟨o, L, ⟨A, t1, h1, h2, h3, -⟩, any⟩ := on_round (LocalValueProof.Witness.request mode ps) (by rw [ids]; exact nd) b st e t
  have same := LocalValueProof.Witness.sent_is few L.1
  rw [same] at h3 any
  obtain ⟨r, B, t2, g, h4, h5, h6, h7⟩ := any (values few calm D)
  exact ⟨r, A, B, t1, t2, g, h1, h4, h2.trans ids, h5.trans ids, h3, h6, h7⟩

/-- The author rules of a config are `some`, those of `LocalValueProof.Witness.turned` are `none`. So the orders are computed again. -/
def turns (mode : String) (ps : PoolOf Float) (i j : Nat) : Bool :=
  LocalValueProof.Witness.above (f64 pow).lt (localFinal (floatLibm pow) (knobs (f64 pow) mode) false (sentPool (floatLibm pow) (knobs (f64 pow) mode) ps)) i j &&
  LocalValueProof.Witness.above (f64 pow).lt (out mode ps).scores j i

macro "count" : tactic => `(tactic|
  (simp only [turns, tame, out, localFinal, rankerOut, ForYou.Scoring.valueScores, ForYou.Scoring.valueScoresWith, ForYou.Scoring.multipliers,
      ForYou.Scoring.authorPoolCounts, ForYou.Scoring.coldStart, ForYou.Scoring.sortDesc, ForYou.Scoring.descOrder, ForYou.ScoreBounds.sort_fuel]
   decide +kernel))

/-- **The order can change with the reply of the parsed `rank`.** After an error post `i` has the higher score. After the answer post `j` has it. -/
def Changes (mode : String) (ps : PoolOf Float) (i j : Nat) : Prop := ∀ (D : Val Float) (b : OutcomeProof.Built) (st e : Val Float) (t : OutcomeProof.Past Float),
  ∃ (r : List (Row Float)) (A B : List (OutcomeProof.Cand Float)) (t1 : _) (t2 : _), Gives (f64 pow) (outside mode) configured (call mode ps) D r ∧
    RankerOutcome.stage (served (f64 pow) LocalValueProof.Witness.outside (.error e)) b (query mode) (cands ps) st t = .ok (.list (A.map OutcomeProof.Cand.enc)) t1 ∧
    RankerOutcome.stage (served (f64 pow) LocalValueProof.Witness.outside (.ok r)) b (query mode) (cands ps) st t = .ok (.list (B.map OutcomeProof.Cand.enc)) t2 ∧
    A.map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) ∧ B.map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) ∧
    LocalValueProof.Witness.Before (A.map OutcomeProof.Cand.score) i j ∧ LocalValueProof.Witness.Before (B.map OutcomeProof.Cand.score) j i

theorem changes {mode : String} {ps : PoolOf Float} {i j : Nat} (few : ps.length < 16) (nd : (ps.map (·.1.tweet_id)).Nodup) (calm : tame mode ps = true)
    (h : turns mode ps i j = true) : Changes mode ps i j := by
  intro D b st e t
  unfold turns at h
  rw [Bool.and_eq_true] at h
  obtain ⟨r, A, B, t1, t2, g, h1, h2, h3, h4, h5, h6, -⟩ := round few nd calm D b st e t
  refine ⟨r, A, B, t1, t2, g, h1, h2, h3, h4, ?_, ?_⟩
  · rw [show A.map OutcomeProof.Cand.score = _ from h5]; exact LocalValueProof.Witness.above_before h.1
  · rw [show B.map OutcomeProof.Cand.score = _ from h6]; exact LocalValueProof.Witness.above_before h.2

theorem network_changes : Changes "weighted" (LocalValueProof.Witness.network (f64 pow)) 0 1 := changes (by decide) (by decide) (by count) (by count)
theorem author_changes : Changes "weighted" (LocalValueProof.Witness.author (f64 pow)) 1 2 := changes (by decide) (by decide) (by count) (by count)
theorem multiplicative_changes : Changes "multiplicative" (LocalValueProof.Witness.network (f64 pow)) 0 1 := changes (by decide) (by decide) (by count) (by count)

/-! ## 4. The release default -/

/-- The server without a config, for the same request. Its conditions are about the pool only. -/
theorem off_example {mode : String} {ps : PoolOf Float} (few : ps.length < 16) (nd : (ps.map (·.1.tweet_id)).Nodup) (D : Val Float) {o : ColdProof.Outcome Float}
    (L : RankerOutcome.Local (withText (f64 pow) LocalValueProof.Witness.outside) (query mode) (cands ps)
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) o) :
    ∃ r, Gives (f64 pow) (outside mode) ⟨none, false, false⟩ (call mode ps) D r ∧ r = copyOf (cands ps) o.scores ∧ r.length = ps.length ∧
      ∀ cs', RankerOutcome.Kept (withText (f64 pow) LocalValueProof.Witness.outside) (query mode) (cands ps) o (some r) cs' →
        RankerOutcome.Kept (withText (f64 pow) LocalValueProof.Witness.outside) (query mode) (cands ps) o none cs' := by
  have ids : (cands ps).map OutcomeProof.Cand.id = ps.map (·.1.tweet_id) := by simp only [cands, List.map_map]; rfl
  have Q := LocalValueProof.Witness.request mode ps
  have P := pool_of Q.length (RankerOutcome.scored_each L) Q.holds
  rw [LocalValueProof.Witness.sent_is few L] at P
  have len := RankerOutcome.scored_each L
  obtain ⟨r, g, e, k⟩ := off_round (fm := f64 pow) (O := outside mode) (H := host) rfl (v := ⟨none, false, false⟩) rfl rfl (call mode ps) D
    (K := knobs (f64 pow) mode) (by simp only [call, ask, List.map_map]; exact List.map_id'' (fun _ => rfl) _) (M := withText (f64 pow) LocalValueProof.Witness.outside)
    (hq := query mode) P (by rw [ids]; exact nd) len
  refine ⟨r, g, e, ?_, k⟩
  rw [e]; simp [copyOf, len, cands]

end ReplyPathProof.Witness
