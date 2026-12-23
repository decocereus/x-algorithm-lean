import AttachProof.Parts

/-! Running the parsed `ImmersiveVideoScorer::score` gives `immersiveM`. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within need stuck call metric optV u64 usz okV errV fieldOf setField mapF client result respV after)
set_option linter.unusedSimpArgs false
variable {F : Type} (A : Services F)

theorem over_immersive (p : Post F) (x : Option (Scores F)) : over p.enc [("immersive_scores", optV Scores.enc x)] = some { p with immersive := x }.enc := by
  unfold over
  simp only [List.foldlM_cons, List.foldlM_nil, s_immersive, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
theorem over_immersive' (p : Post F) (x : Scores F) : over p.enc [("immersive_scores", .some x.enc)] = some { p with immersive := some x }.enc :=
  over_immersive p (some x)

theorem over_none (p : Post F) : over p.enc [("immersive_scores", .none)] = some { p with immersive := none }.enc := over_immersive p none

/-- **`ImmersiveVideoScorer::score`: the parsed text gives `immersiveM`.** -/
theorem immersive_run {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) (ps : List (Post F)) :
    immersiveFn A [immersiveV, q.enc, .list (ps.map Post.enc)] = (fun rs => .list (rs.map (result Post.enc))) <$> immersiveM A q k ps := by
  unfold immersiveFn Src.immersiveScore immersiveM
  runs []
  rw [keepF_pure (p := Post.needs)]
  · cases f : ps.filter Post.needs with
    | nil =>
      runs []
      rw [OutcomeProof.mapF_pure (g := fun p => okV { A.blank with immersive := p.immersive }.enc)]
      · runs [result, Function.comp_def]
      · intro p _
        exact quiet_pure _ _ (by runs [over_immersive])
    | cons v vs =>
      runs [OutcomeProof.param, r.cluster]
      refine after _ fun req => ?_
      runs []
      refine after _ fun x => ?_
      cases x with
      | error e => runs [result, List.map_const']
      | ok a =>
        runs [result]
        rw [OutcomeProof.mapF_pure (g := fun p => okV { A.blank with immersive := immersiveOf (A.read a) p }.enc)]
        · runs [result, Function.comp_def]
        · intro p _
          refine quiet_pure _ _ ?_
          cases n : p.needs <;> cases v : p.video <;> cases i : p.immersive <;>
            first | (simp [Post.needs, v, i] at n; done) | runs [video_run, original_run, over_immersive, over_immersive', over_none, v, i, immersiveOf, n]
  · intro p _
    refine quiet_pure _ _ ?_
    cases v : p.video <;> runs [video_run, v, Post.needs]
end AttachProof
