import RankerOutcome
import LocalValueProof.Draw

/-! The scorer stage from a given outcome of the cold start. -/
namespace LocalValueProof
open OutcomeProof
open Bridge (Rs Val FloatModel assoc)
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {α : Type}

/-- `OutcomeProof.stage_run` for a given outcome of the cold start, with the same proof. -/
theorem stage_at (O : Outside α) (b : Built) (q : Req α) (cs : List (Cand α))
    {p : ColdProof.Switches α} {k : Knobs α} (S : RankerOutcome.Setting O q cs p k) (st : Val α) (t : Past α)
    {o : ColdProof.Outcome α} (c : RankerOutcome.Local O q cs p o) {t' : Nat} (run : ColdProof.coldStartFn O.cold [ColdProof.scorer, q.enc,
      .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh O q))] t.tick = .ok o.enc t') :
    RankerOutcome.stage O b q cs st t =
      ((fun out => .list ((List.zipWith Cand.keep cs out).map Cand.enc)) <$> scoreM O b q k cs o) { t with tick := t' } := by
  have run := score_rest O b q cs o (ColdStartSelection.rank_small O.cold (q := q.full) S.cold c) S.knobs (by simpa using c.length) t t' (local_at O b q cs t run)
  have en := scoreM_ensures O b q k cs o { t with tick := t' }
  show M.bind _ _ t = M.bind _ (fun a => M.pure _) _
  have run' : scoreFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t = _ := run
  rw [show (fun out => Val.list (out.map fun c => okV c.enc)) <$> scoreM O b q k cs o =
    (M.bind (scoreM O b q k cs o) fun out => M.pure (.list (out.map fun c => okV c.enc))) from rfl] at run'
  unfold M.bind at run' ⊢
  rw [run_run O _ _ _ _ (fun vs => b_ours b vs), run']
  cases e : scoreM O b q k cs o { t with tick := t' } with
  | ok out h' =>
    rw [e] at en
    obtain ⟨ls, r, rfl⟩ := en
    simp only [M.pure, List.length_map, answer_length, ite_true]
    have u := update_all_run O Cand.enc Cand.enc (updateFn O Src.update) Cand.keep b.enc
      (update_run O b.enc) cs ((answer O q cs o ls r).map .ok)
    rw [List.map_map] at u
    rw [show (fun c : Cand α => okV c.enc) = result Cand.enc ∘ Except.ok from rfl, u]
    rw [List.length_map, answer_length, List.drop_length, List.append_nil, List.zipWith_map_right]
    rfl
  | panic _ => rfl
  | never _ => rfl
  | stuck _ => rw [e] at en

end LocalValueProof
