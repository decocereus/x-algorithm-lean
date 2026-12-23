import OutcomeProof.Laws

/-! `rank` and `rank_with_cached_critic`, run from their texts. -/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc setAssoc)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
variable {F : Type} (O : Outside F)

theorem dns_tail (k : Knobs F) (req : Val F) (f : Except (Val F) (List (Row F)) → M F (Val F)) (h : ∀ a, f a = pure (result respV (match a with
      | .ok rows => .ok rows
      | .error _ => .error (.ctor "format!" [.str "VMRanker gRPC call failed: {e}"])))) :
    ((call ⟨"rank", [client "dns", clusterV O k, req]⟩ (O.dns [client "dns", clusterV O k, req])) >>= f) =
      result respV <$> dnsM O k req := by
  unfold dnsM
  rw [map_bind]
  refine after _ fun a => ?_
  rw [h]
  cases a <;> rfl

theorem rank_run (b : Built) (q : Req F) {k : Knobs F} (r : Reads q.base.params k) (req : Val F) :
    rankFn O [b.enc, q.enc, clusterV O k, req] = result respV <$> rankM O b q k req := by
  unfold rankFn Src.rank rankM
  cases hb : b.xds <;> steps [hb, param, r.fallback]
  · exact dns_tail O k req _ (by intro a; cases a <;> steps [result, builtin])
  · refine after _ fun a => ?_
    cases a
    · steps [hb]
      exact dns_tail O k req _ (by intro a; cases a <;> steps [result, builtin])
    · steps [hb]
      refine after _ fun a => ?_
      cases a with
      | ok rows => steps [result, hb]
      | error e =>
        cases hf : k.fallback
        · steps [result, hb, hf, param, r.fallback]
        · steps [result, hb, hf, param, r.fallback]
          exact dns_tail O k req _ (by intro a; cases a <;> steps [result, builtin])

theorem ite_go {α : Type} (c : Prop) [Decidable c] (a b : α) (s : Env F) :
    (if c then go a s else go b s) = go (if c then a else b) s := by split <;> rfl

theorem iter_opt (o : Option (Val F)) : Lib.iter (optV _root_.id o) [] = pure (.list o.toList) := by cases o <;> rfl

theorem list_ite (c : Prop) [Decidable c] (a b : List (Val F)) : (if c then Val.list a else .list b) = .list (if c then a else b) := by
  split <;> rfl

theorem critic_run (b : Built) (q : Req F) {k : Knobs F} (r : Reads q.base.params k) (req : Val F) (blob : List (Val F)) :
    criticFn O [b.enc, client "phoenix", q.enc, clusterV O k, req, .list blob] = optV respV <$> criticM O q k req (.list blob) := by
  unfold criticFn Src.critic criticM criticReq
  steps [param, r.overrides, r.eta, r.tau, ite_go, iter_opt, list_ite]
  refine after _ fun _ => ?_
  generalize Val.struct "PredictNextActionsRequest" _ = P
  steps []
  refine after _ fun a => ?_
  match a with
  | .error e => steps [result]; ends
  | .ok none => steps [result]; ends
  | .ok (some ⟨e, bs⟩) =>
    by_cases he : e = "" <;> cases bs with
    | nil => steps [result, he]; ends
    | cons x xs => cases hd : O.decode (x :: xs) <;> steps [result, he, hd] <;> ends
end OutcomeProof
