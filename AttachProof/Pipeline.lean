import AttachProof.Phoenix
import AttachProof.Immersive
import AttachProof.Facts
import OutcomeProof.Results

/-! `update`, `Scorer::run`, `update_all` and the loop of the pipeline, run from their texts on the results of the two scorers. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within need stuck call metric optV u64 usz okV errV fieldOf setField mapF client result respV after)
set_option linter.unusedSimpArgs false
variable {F : Type} (A : Services F)

/-! ## `update` -/

/-- **`PhoenixScorer::update` copies the nine fields of `Marks`.** -/
theorem mark_run (self : Val F) (p x : Post F) : OutcomeProof.updateFn A.out OutcomeProof.Src.phoenixUpdate [self, p.enc, x.enc] = pure (p.mark x).enc := by
  unfold OutcomeProof.updateFn OutcomeProof.Src.phoenixUpdate
  runs [s_scores, s_backbone, s_served, s_request, s_at, s_tag, s_slot, s_prob, s_attached]
  rfl

/-- **`ImmersiveVideoScorer::update` copies `immersive_scores`.** -/
theorem immerse_run (self : Val F) (p x : Post F) : OutcomeProof.updateFn A.out OutcomeProof.Src.immersiveUpdate [self, p.enc, x.enc] = pure (p.immerse x).enc := by
  unfold OutcomeProof.updateFn OutcomeProof.Src.immersiveUpdate
  runs [s_immersive]
  rfl

/-! ## `Scorer::run` and `update_all` -/

abbrev postsV (ps : List (Post F)) : Val F := .list (ps.map Post.enc)
abbrev stageV : Val F := .ctor "PipelineStage::Scorer" []

/-- **The parsed `run` and `update_all` around a scorer**: each post is updated from its own result. -/
theorem round_run {score update : Fn F} {self q : Val F} {ps : List (Post F)} {m : M F (List (Except (Val F) (Post F)))} {g : Post F → Post F → Post F}
    (own : ∀ vs, OutcomeProof.ours (self :: vs) = true)
    (hs : score [self, q, postsV ps] = (fun rs => .list (rs.map (result Post.enc))) <$> m)
    (hm : ∀ h rs h', m h = .ok rs h' → rs.length = ps.length)
    (hu : ∀ a x : Post F, update [self, a.enc, x.enc] = pure (g a x).enc) :
    (OutcomeProof.runFn A.out score [self, q, postsV ps, stageV] >>= fun rs => OutcomeProof.updateAllFn A.out update [self, postsV ps, rs]) =
      (fun rs => postsV (writeBack g ps rs)) <$> m := by
  funext h
  rw [OutcomeProof.M.bind_eq, OutcomeProof.run_run _ _ _ _ _ own, hs, OutcomeProof.map_as_bind, OutcomeProof.map_as_bind, OutcomeProof.M.bind_eq, OutcomeProof.M.bind_eq]
  cases e : m h with
  | ok rs h' =>
    have l := hm h rs h' e
    have u := OutcomeProof.update_all_run A.out Post.enc Post.enc update g self hu ps rs
    simp only [OutcomeProof.M.pure_eq, List.length_map, l, ite_true]
    rw [u, l, List.drop_length, List.append_nil]; rfl
  | _ => rfl

theorem phoenix_round {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) (ps : List (Post F)) :
    ((phoenix A).run [phoenixV, q.enc, postsV ps, stageV] >>= fun rs => (phoenix A).updateAll [phoenixV, postsV ps, rs]) = postsV <$> phoenixStage A q k ps := by
  refine (round_run A (fun _ => rfl) (phoenix_run A r ps) (fun _ _ _ e => (ends_ok (phoenixM_ends A q k ps) e).length) (mark_run A phoenixV)).trans ?_
  unfold phoenixStage; rw [← comp_map]; rfl

theorem immersive_round {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) (ps : List (Post F)) :
    ((immersive A).run [immersiveV, q.enc, postsV ps, stageV] >>= fun rs => (immersive A).updateAll [immersiveV, postsV ps, rs]) =
      postsV <$> immersiveStage A q k ps := by
  refine (round_run A (fun _ => rfl) (immersive_run A r ps) (fun _ _ _ e => (ends_ok (immersiveM_ends A q k ps) e).length) (immerse_run A immersiveV)).trans ?_
  unfold immersiveStage; rw [← comp_map]; rfl
end AttachProof
