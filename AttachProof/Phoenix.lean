import AttachProof.PhoenixAnswer

/-! Running the parsed `PhoenixScorer::score` gives `phoenixM`. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within need stuck call metric optV u64 usz okV errV fieldOf setField mapF client result respV after)
set_option linter.unusedSimpArgs false
attribute [local irreducible] serveTime Bridge.wrap
variable {F : Type} (A : Services F)

set_option maxHeartbeats 1600000 in
/-- **`PhoenixScorer::score`: the parsed text gives `phoenixM`,** for every request, every list of posts and everything that comes from outside. -/
theorem phoenix_run {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) (ps : List (Post F)) :
    phoenixFn A [phoenixV, q.enc, .list (ps.map Post.enc)] = (fun rs => .list (rs.map (result Post.enc))) <$> phoenixM A q k ps := by
  have rest := fun (now : Option Nat) (a : Val F) (s : Env F) (h1 : assoc "query" s = some q.enc) (h2 : assoc "candidates" s = some (.list (ps.map Post.enc)))
    (h3 : assoc "last_scored_at_ms" s = some (optV u64 now)) => answered_run (A := A) (s := [("predictions", a)] ++ s) r ⟨h1, h2, h3, rfl⟩
  unfold phoenixFn Src.phoenixScore phoenixM
  unfold phoenixParts at rest ⊢
  runs []
  refine after _ fun now => ?_
  cases s : q.sequence with
  | none => runs [go_ite, s, List.map_const', result]
  | some v =>
    unfold askPhoenix
    runs [go_ite, ctor_ite, s, time_run]
    refine after _ fun c => ?_
    runs []
    refine after _ fun ⟨sets, context, d0, m0, others⟩ => ?_
    cases sets with
    | nil => runs [firstSet]
    | cons set l =>
    runs [firstSet]
    refine after _ fun _ => ?_
    rcases Nat.eq_zero_or_pos k.followed with f | f <;> rcases context with _ | _ | _ | _ <;> cases d : k.decode <;> cases m : k.vmRank <;>
    · runs [OutcomeProof.param, r.followed, r.decode, r.vmRank, f, d, m, sent, followedText]
      repeat
        refine after _ fun (_ : Unit) => ?_
        runs [OutcomeProof.param, r.followed, r.decode, r.vmRank, f, d, m, sent, followedText]
      refine after _ fun x => ?_
      cases x with
      | error x => runs [result, List.map_const']
      | ok a =>
        runs [result, ↓rest now a, d]
        repeat
          refine after _ fun (_ : Unit) => ?_
          runs [result, d]
        refine after _ fun vm => ?_
        runs [resultsV, result, Function.comp_def]
end AttachProof
