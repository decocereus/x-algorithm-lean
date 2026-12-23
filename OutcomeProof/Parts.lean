import OutcomeProof.Laws
import ColdStartSelection

/-! The functions that `score` calls, run from their texts. -/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc setAssoc)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
variable {F : Type} (O : Outside F)

theorem reuses_run (q : Req F) : reusesFn O [q.enc] = pure (.bool q.reuses) := by
  unfold reusesFn Src.reuses
  cases a : q.hasCached <;> cases b : q.rescore <;> steps [Req.reuses, a, b]

theorem slates_run (q : Req F) (cs : List (Cand F)) :
    slatesFn O [q.enc, .list (cs.map Cand.enc)] = pure (optV .list (slates q cs)) := by
  unfold slatesFn Src.slates
  steps []
  rw [mapF_pure _ Cand.enc (fun c => optV _root_.id c.served) cs (fun c _ => by steps [])]
  steps [allSome_map]
  unfold slates
  cases a : cs.mapM fun c : Cand F => c.served with
  | some l => steps []
  | none =>
    cases r : q.reuses with
    | false => steps [reuses_run, r]
    | true =>
      steps [reuses_run, r]
      rw [mapF_pure _ Cand.enc (fun c => optV _root_.id c.slate) cs (fun c _ => by steps [])]
      steps [allSome_map]

theorem lift_ok (f : ColdProof.Fn F) (vs : List (Val F)) (t : Past F) {v t'} (h : f vs t.tick = .ok v t') :
    lift f vs t = .ok v { t with tick := t' } := by unfold lift; rw [h]

theorem local_run (h : ColdProof.Laws O.cold) (b : Built) (q : Req F) {p : ColdProof.Switches F} (tb : ColdProof.Table q.base.params p)
    (cs : List (Cand F)) (hf : ColdProof.Counts (cs.map Cand.full)) (t : Past F) :
    ∃ o t', ColdStartSelection.Contract O.cold p q.full (cs.map Cand.full) (cs.map (weigh O q)) o ∧
    localFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t =
      .ok (.struct "LocalScores" [("weighted", ColdProof.flts (cs.map (weigh O q))), ("cold_start", o.enc)]) { t with tick := t' } := by
  have w : localFn O [b.enc, q.enc, .list (cs.map Cand.enc)] = (do
      let v ← lift (ColdProof.coldStartFn O.cold) [ColdProof.scorer, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh O q))]
      pure (.struct "LocalScores" [("weighted", ColdProof.flts (cs.map (weigh O q))), ("cold_start", v)])) := by
    unfold localFn Src.localScores
    steps []
    rw [mapF_pure _ Cand.enc (fun c => .flt (weigh O q c)) cs]
    · steps [ColdProof.flts, Function.comp_def]
      refine after _ fun v => ?_
      steps [ColdProof.flts, Function.comp_def]
    · intro c _
      cases a : c.weighted <;> cases b : O.multiplicative q.enc <;> steps [a, b, weigh]
  obtain ⟨o, t', run, c⟩ := ColdStartSelection.contract O.cold h (q := q.full) tb (cs.map Cand.full) (cs.map (weigh O q)) (by simp) hf t.tick
  refine ⟨o, t', c, ?_⟩
  have run' : lift (ColdProof.coldStartFn O.cold) [ColdProof.scorer, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh O q))] t =
      .ok o.enc { t with tick := t' } := lift_ok _ _ t (by rw [List.map_map] at run; exact run)
  rw [w]
  show M.bind _ _ t = _
  unfold M.bind
  rw [run']; rfl

end OutcomeProof
