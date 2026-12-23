import AttachProof.Pipeline

/-! The parsed scorer stage of the pipeline: which scorers run, and in which order. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within need stuck call metric optV u64 usz okV errV fieldOf setField mapF client result respV after)
set_option linter.unusedSimpArgs false
variable {F : Type} (A : Services F)

/-- A scorer of the pipeline, as a value and as a scorer, and whether it is on for this request. -/
structure Entry (F : Type) where
  name : String
  fields : List (String × Val F)
  scorer : Scorer F
  on : Bool

def Entry.value (e : Entry F) : Val F := .struct e.name e.fields

/-- The table has this scorer under its name, and `enable` gives `on`. -/
def Entry.Known (table : List (String × Scorer F)) (q : Val F) (e : Entry F) : Prop :=
  assoc e.name table = some e.scorer ∧ e.scorer.enable [e.value, q] = pure (.bool e.on)

/-- `run` and then `update_all`, scorer by scorer. -/
def rounds (q : Val F) : List (Entry F) → Val F → M F (Val F)
  | [], c => pure c
  | e :: es, c => do
    let rs ← e.scorer.run [e.value, q, c, stageV]
    let c ← e.scorer.updateAll [e.value, c, rs]
    rounds q es c

theorem byName_run {table : List (String × Scorer F)} {q : Val F} {e : Entry F} (h : e.Known table q) (m : Scorer F → Fn F) (vs : List (Val F)) :
    byName table m (e.value :: vs) = m e.scorer (e.value :: vs) := by
  unfold byName Entry.value; simp only [h.1]

theorem ours_value (e : Entry F) (vs : List (Val F)) : OutcomeProof.ours (e.value :: vs) = true := rfl

/-- The variables of the loop. -/
def loopEnv (c scorers all stats self q : Val F) : Env F :=
  [("scorers", scorers), ("all", all), ("stats", stats), ("candidates", c), ("query", q), ("self", self)]

theorem each_run (table : List (String × Scorer F)) (scorers all stats self q : Val F) (body : Env F → M F (Flow F (Val F)))
    (hb : ∀ e : Entry F, e.Known table q → ∀ c, body (("scorer", e.value) :: loopEnv c scorers all stats self q) = (do
      let rs ← e.scorer.run [e.value, q, c, stageV]
      let c' ← e.scorer.updateAll [e.value, c, rs]
      go (.tup []) (("scorer", e.value) :: loopEnv c' scorers all stats self q))) (es : List (Entry F)) (h : ∀ e ∈ es, e.Known table q) (c : Val F) :
    each (fun v s => within s (body (("scorer", v) :: s))) (es.map Entry.value) (loopEnv c scorers all stats self q) =
      rounds q es c >>= fun c => go (.tup []) (loopEnv c scorers all stats self q) := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, each, hb e (h e (by simp)) c, rounds]
    simp only [OutcomeProof.within_bind, OutcomeProof.next_bind, bind_assoc]
    refine after _ fun rs => after _ fun c' => ?_
    exact ih (fun e he => h e (by simp [he])) c'

open Lean Meta Elab Term in
/-- `body% f`: the body of the first `for` in the text `f`. -/
elab "body% " f:ident : term => do
  let some (.defnInfo d) := (← getEnv).find? (← realizeGlobalConstNoOverload f) | throwError "no text"
  let some e := d.value.find? (·.isAppOfArity ``Bridge.Rs.forE 3) | throwError "no for"
  return e.getArg! 2

/-- **The scorer stage.** Every scorer is asked first whether it is on. Those that are on then run in order, each on what the last one left. -/
theorem loop_run (table : List (String × Scorer F)) (name : String) (es : List (Entry F)) (q c : Val F) (h : ∀ e ∈ es, e.Known table q) :
    loopFn A table [.struct name [("scorers", .list (es.map Entry.value))], q, c] = (do
      let c ← rounds q (es.filter (·.on)) c
      let _ ← Lib.len c []
      pure c) := by
  have key : ∀ scorers all stats self, scorers = .list ((es.filter (·.on)).map Entry.value) →
      eval (.forE (.var "scorer") (.var "scorers") (body% Src.pipelineScore)) (base A [("enable", byName table Scorer.enable),
        ("run", byName table Scorer.run), ("update_all", byName table Scorer.updateAll)])
        [("scorers", scorers), ("all", all), ("stats", stats), ("candidates", c), ("query", q), ("self", self)] =
      rounds q (es.filter (·.on)) c >>= fun c => go (.tup []) (loopEnv c scorers all stats self q) := by
    intro scorers all stats self e
    subst e
    refine each_run table _ all stats self q _ ?_ (es.filter (·.on)) (fun e he => h e (List.mem_filter.mp he).1) c
    intro e he c
    unfold loopEnv
    runs [ours_value, byName_run he]
    refine after _ fun rs => ?_
    runs [ours_value, byName_run he]
    refine after _ fun c' => ?_
    runs []
  unfold loopFn Src.pipelineScore
  runs [fieldOf, assoc]
  rw [keepF_pure (p := (·.on))]
  · runs [↓key _ _ _ _ rfl]
    refine after _ fun c => ?_
    unfold loopEnv
    runs []
    refine after _ fun n => ?_
    runs []
  · intro e he
    exact quiet_pure _ _ (by runs [byName_run (h e he), (h e he).2])

/-! ## The first two scorers -/

def firstTwo (q : Query F) (k : Dials F) : List (Entry F) :=
  [⟨"PhoenixScorer", [("dispatch", client "phoenix")], phoenix A, phoenixOn A q⟩,
   ⟨"ImmersiveVideoScorer", [("dispatch", client "phoenix")], immersive A, immersiveOn A q k⟩]

theorem rounds_two {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) (ps : List (Post F)) (later : List (Entry F)) :
    rounds q.enc ((firstTwo A q k ++ later).filter (·.on)) (postsV ps) = pairM A q k ps >>= fun ps => rounds q.enc (later.filter (·.on)) (postsV ps) := by
  have p1 := phoenix_round A r
  have p2 := immersive_round A r
  have two : ∀ ps, rounds q.enc ((⟨"ImmersiveVideoScorer", [("dispatch", client "phoenix")], immersive A, immersiveOn A q k⟩ :: later).filter (·.on)) (postsV ps) =
      (if immersiveOn A q k then immersiveStage A q k ps else pure ps) >>= fun ps => rounds q.enc (later.filter (·.on)) (postsV ps) := by
    intro ps
    cases i : immersiveOn A q k
    · rfl
    · show ((immersive A).run [immersiveV, q.enc, postsV ps, stageV] >>= fun rs => (immersive A).updateAll [immersiveV, postsV ps, rs] >>= fun c => rounds q.enc _ c) = _
      rw [← bind_assoc, p2, OutcomeProof.map_bind']; rfl
  unfold pairM
  cases o : phoenixOn A q
  · unfold firstTwo; rw [o]; exact two ps
  · unfold firstTwo; rw [o]
    show ((phoenix A).run [phoenixV, q.enc, postsV ps, stageV] >>= fun rs => (phoenix A).updateAll [phoenixV, postsV ps, rs] >>= fun c => rounds q.enc _ c) = _
    rw [← bind_assoc, p1, OutcomeProof.map_bind']
    exact (after _ two).trans (bind_assoc _ _ _).symm

/-- **The parsed scorer stage is `pairM` and then the later scorers.** -/
theorem pipeline_run {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) (ps : List (Post F)) (more : List (String × Scorer F)) (later : List (Entry F))
    (h : ∀ e ∈ later, e.Known (("PhoenixScorer", phoenix A) :: ("ImmersiveVideoScorer", immersive A) :: more) q.enc) :
    pipelineFn A more [pipelineV (later.map Entry.value), q.enc, postsV ps] = (do
      let ps ← pairM A q k ps
      let c ← rounds q.enc (later.filter (·.on)) (postsV ps)
      let _ ← Lib.len c []
      pure c) := by
  have l := loop_run A (("PhoenixScorer", phoenix A) :: ("ImmersiveVideoScorer", immersive A) :: more) "PhoenixCandidatePipeline" (firstTwo A q k ++ later) q.enc
    (postsV ps) (by
      intro e he
      rcases List.mem_append.mp he with he | he
      · unfold firstTwo at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨rfl, phoenix_on A _ q⟩
        · exact ⟨rfl, immersive_on A _ r⟩
      · exact h e he)
  rw [rounds_two A r, bind_assoc] at l
  exact l

/-- With no later scorer. -/
theorem pipeline_two {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) (ps : List (Post F)) :
    pipelineFn A [] [pipelineV [], q.enc, postsV ps] = postsV <$> pairM A q k ps := by
  refine (pipeline_run A r ps [] [] (by simp)).trans ?_
  rw [OutcomeProof.map_as_bind]; rfl
end AttachProof
