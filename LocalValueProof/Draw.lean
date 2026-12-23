import OutcomeProof.Parts

/-!
One outcome of the cold start for one request.

`RankerOutcome.lean` says that some outcome explains a run. Here the outcome is the one that the parsed cold start returns at that moment.
It does not depend on what the ranker answers, because `score` asks the ranker later. So two answers to one request can be compared.
-/
namespace LocalValueProof
open OutcomeProof
open Bridge (Rs Val FloatModel assoc setAssoc)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {α : Type}

/-- **What the parsed cold start returns when this request reaches it at this moment.** The clock readings and the draws depend on what
happened before, which `t` counts. -/
def Drawn (O : Outside α) (q : Req α) (cs : List (Cand α)) (t : Past α) (o : ColdProof.Outcome α) : Prop :=
  ∃ t', ColdProof.coldStartFn O.cold [ColdProof.scorer, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh O q))] t.tick =
    .ok o.enc t'

/-- There is one such outcome. -/
theorem Drawn.one {O : Outside α} {q : Req α} {cs : List (Cand α)} {t : Past α} {o o' : ColdProof.Outcome α}
    (h : Drawn O q cs t o) (h' : Drawn O q cs t o') : o = o' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  rw [h] at h'
  have e : o.enc = o'.enc := by injection h'
  obtain ⟨a, l⟩ := o
  obtain ⟨a', l'⟩ := o'
  simp only [ColdProof.Outcome.enc, ColdProof.flts, Val.struct.injEq, List.cons.injEq, Prod.mk.injEq, Val.list.injEq, true_and, and_true] at e
  obtain ⟨e1, e2⟩ := e
  have s : a = a' := (List.map_inj_right (fun x y h => by injection h)).mp e1
  subst s
  cases l with
  | none => cases l' with
    | none => rfl
    | some _ => cases e2
  | some x => cases l' with
    | none => cases e2
    | some y =>
      obtain ⟨i, r⟩ := x
      obtain ⟨j, s⟩ := y
      simp only [ColdProof.optV, ColdProof.usz, Val.some.injEq, Val.struct.injEq, List.cons.injEq, Prod.mk.injEq, Val.int.injEq, true_and, and_true,
        Int.natCast_inj] at e2
      rw [e2.1, e2.2]

/-- `OutcomeProof.local_run` for a given outcome of the cold start. The first part of the proof is that one. -/
theorem local_at (O : Outside α) (b : Built) (q : Req α) (cs : List (Cand α)) (t : Past α)
    {o : ColdProof.Outcome α} {t' : Nat} (run : ColdProof.coldStartFn O.cold [ColdProof.scorer, q.enc, .list (cs.map Cand.enc),
      ColdProof.flts (cs.map (weigh O q))] t.tick = .ok o.enc t') :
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
  rw [w]
  show M.bind _ _ t = _
  unfold M.bind
  rw [lift_ok _ _ t run]; rfl

end LocalValueProof
