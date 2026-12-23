import RankRequestPath
import ReplyPathProof.Round
import RankContentDedup

/-!
The parsed `rank`, linked to any function in the place of `content_dedup::apply`.

`ReplyPathProof.rankCtx` runs only the switches of that function and has its body as a parameter, a function of a list. Here the whole callee is open, so it can be the parsed text itself. That text gets
from `rank` what Rust gives it: the request, the parameters and the scores. `parameter_link` says that nothing else changes.

The steps of `ReplyPathProof/Rank.lean` that hold in any context are reused. Those that name `rankCtx` are proved again here for `ctxWith`, with the same proofs.
-/
namespace ContentReplyProof
open Bridge (Rs Val FloatModel assoc u64 optV)
open ScoringInputs (Fn Sent)
open ReplyPathProof
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

/-! ## 1. The link -/

section
variable (fm : FloatModel α) (O : Outside α) (F : Fn α)
/-- `ReplyPathProof.rankCtx` with `F` for `content_dedup::apply`. -/
def ctxWith : Ctx α where
  fm
  consts := names
  dropped := O.dropped
  fns := [("resolve_params", resolveFn fm O), ("dpp_enabled", enabledFn fm), ("apply_dpp_overrides", overridesFn fm), ("RankingConfig::author_rules", rulesFn fm),
    ("value_model::compute", O.compute), ("served_pre_dpp_scores", ScoringInputs.servedFn fm), ("negativity_demotion::apply", demotionFn fm O),
    ("content_dedup::apply", F), ("critic::apply", criticFn fm O), ("dpp_model::rank_with_memo", diversifyFn O), ("ranked_candidates", rowsFn fm),
    ("EmbeddingMemo::default", fun _ => .ok (.ctor "EmbeddingMemo" [], [])),
    ("dpp_model::window_history", fun vs => match vs with
      | [_, .int .usize n] => .ok (.list ((O.history n.toNat).map fun id => .struct "DppHistoryItem" [("tweet_id", u64 id)]), [none, none])
      | _ => .stuck "window_history")]
  meths := [("l1_codes", fun vs => match vs with | [_, .list ids] => .ok (.map (O.codes (ids.map natOf))) | _ => .stuck "l1_codes")]
/-- **The parsed `rank`** with `F` for `content_dedup::apply`. -/
def rankWith : Fn α := callFn (ctxWith fm O F) "Self" Src.rank

/-- With the entry of `ReplyPathProof` it is the `rank` of `RankReplyPath.lean`. So only that entry is another one. -/
theorem parameter_link : rankWith fm O (dedupFn fm O) = rankFn fm O := rfl
end

/-! ## 2. The statements of `rank` -/

/-- One stage, for one list. `ReplyPathProof.stage_step` asks for every list, and content dedup has an answer only if there is a post for each finite score. -/
theorem stage_once {G : Ctx α} {g : String} {F : Fn α} (hF : assoc g G.fns = some F) (hg : g ∈ called) {Q P : Val α} {l l' : List (Option α)}
    (run : F [Q, P, slotsV l] = .ok (unit, [none, none, some (slotsV l')]))
    {s : Env α} (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P)) (hn : ScoringInputs.look g s = none) :
    eval G (.semi (stageCall g)) (("served_pre_dpp", .val (slotsV l)) :: s) = .ok unit (("served_pre_dpp", .val (slotsV l')) :: s) := by
  have : g ≠ "served_pre_dpp" ∧ g ≠ "task::spawn_blocking" ∧ g ≠ "impl Drop" ∧ g ≠ "format!" ∧
      ¬ (g = "tracing::error!" ∨ g = "tracing::warn!" ∨ g = "tracing::info!" ∨ g = "tracing::debug!") := by
    simp only [called, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨n1, n2, n3, n4, n5⟩ := this
  simp [stageCall, sir, hq, hp, hn, hF, n1, Ne.symm n1, n2, n3, n4, n5, run]

/-- What each call gives in one run without DPP: `vm` is the answer of the value model, `l` are the scores after content dedup and `rs` are the rows. -/
structure Steps (fm : FloatModel α) (O : Outside α) (F : Fn α) (cf : Bool) (Q P D : Val α) (cs : List (Sent α)) (vm : Option (VmOut α)) (l : List (Option α)) (rs : List (Row α)) : Prop where
  model : O.compute [Q, P, if cf then .some (.ctor "AuthorRules" []) else .none, .bool true, D] = .ok (modelV vm, [none, none, none, none, none])
  served : ScoringInputs.servedFn fm [Q, modelV vm] = .ok (slotsV (before vm cs), [none, none])
  demotion : demotionFn fm O [Q, P, slotsV (before vm cs)] = .ok (unit, [none, none, some (slotsV (before vm cs))])
  dedup : F [Q, P, slotsV (before vm cs)] = .ok (unit, [none, none, some (slotsV l)])
  critic : criticFn fm O [Q, P, slotsV l] = .ok (unit, [none, none, some (slotsV l)])
  rows : rowsFn fm [Q, .list ((filled fm l).map .flt), modelV vm] = .ok (.list (rs.map Row.enc), [none, none, none])

section
variable {fm : FloatModel α} {O : Outside α} {F : Fn α} {cf : Bool} {Q P D : Val α} {cs : List (Sent α)} {vm : Option (VmOut α)} {l : List (Option α)} {rs : List (Row α)}

/-- The five statements after DPP is decided. -/
theorem shared_once (H : Steps fm O F cf Q P D cs vm l rs) {s : Env α} {cfg : Rs}
    (hc : eval (ctxWith fm O F) cfg s = .ok (if cf then .some configV else .none) s)
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hw : ScoringInputs.look "compute_value_model" s = some (.val (.bool true)))
    {cx : List (String × Val α)} (hx : ScoringInputs.look "ctx" s = some (.val (.struct "RankContext" cx))) (hd : assoc "debias" cx = some D)
    (hn : ∀ g ∈ called, ScoringInputs.look g s = none) (e t : Rs) :
    stmts (ctxWith fm O F) (shared cfg (.cons e t)) s =
      stmts (ctxWith fm O F) (.cons e t) (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val (modelV vm)) :: s) := by
  have m : eval (ctxWith fm O F) (modelCall cfg) s = .ok (modelV vm) s := by
    have a1 := hn "RankingConfig::author_rules" (by simp [called])
    have a2 := hn "value_model::compute" (by simp [called])
    have a3 := H.model
    have b1 : assoc "RankingConfig::author_rules" (ctxWith fm O F).fns = some (rulesFn fm) := rfl
    have b2 : assoc "value_model::compute" (ctxWith fm O F).fns = some O.compute := rfl
    cases cf <;> simp only [Bool.false_eq_true, reduceIte] at a3 hc <;> simp [modelCall, sir, hc, hq, hp, hw, hx, hd, a1, a2, a3, b1, b2, rules_run]
  have n : ∀ g ∈ called, ScoringInputs.look g (("value_model", .val (modelV vm)) :: s) = none := by
    intro g hg
    have : "value_model" ≠ g := by rintro rfl; simp [called] at hg
    simp [ScoringInputs.look, this, hn g hg]
  have sv : eval (ctxWith fm O F) servedCall (("value_model", .val (modelV vm)) :: s) = .ok (slotsV (before vm cs)) (("value_model", .val (modelV vm)) :: s) := by
    have a2 := hn "served_pre_dpp_scores" (by simp [called])
    have b : assoc "served_pre_dpp_scores" (ctxWith fm O F).fns = some (ScoringInputs.servedFn fm) := rfl
    simp [servedCall, sir, hq, a2, b, H.served]
  have hq' : ScoringInputs.look "req" (("value_model", .val (modelV vm)) :: s) = some (.val Q) := by simp [ScoringInputs.look, hq]
  have hp' : ScoringInputs.look "params" (("value_model", .val (modelV vm)) :: s) = some (.val P) := by simp [ScoringInputs.look, hp]
  have s1 := stage_once (G := ctxWith fm O F) (g := "negativity_demotion::apply") rfl (by simp [called]) H.demotion hq' hp' (n _ (by simp [called]))
  have s2 := stage_once (G := ctxWith fm O F) (g := "content_dedup::apply") rfl (by simp [called]) H.dedup hq' hp' (n _ (by simp [called]))
  have s3 := stage_once (G := ctxWith fm O F) (g := "critic::apply") rfl (by simp [called]) H.critic hq' hp' (n _ (by simp [called]))
  unfold shared
  rw [let_step, m]; simp only [ScoringInputs.Res.bind]
  rw [mut_step, sv]; simp only [ScoringInputs.Res.bind]
  rw [semi_step, s1]; simp only [ScoringInputs.Res.bind]
  rw [semi_step, s2]; simp only [ScoringInputs.Res.bind]
  rw [semi_step, s3] <;> rfl

/-- The last two statements without DPP: the missing scores become `0.0`, and `ranked_candidates` makes the rows. -/
theorem end_once (H : Steps fm O F cf Q P D cs vm l rs) {s : Env α}
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hn : ScoringInputs.look "ranked_candidates" s = none) :
    ∃ s', stmts (ctxWith fm O F) (after 9 (items Src.rank)) (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val (modelV vm)) :: s) =
      .ok (.ctor "Ok" [.list (rs.map Row.enc)]) (s' ++ s) := by
  have b1 : assoc "ranked_candidates" (ctxWith fm O F).fns = some (rowsFn fm) := rfl
  have R := H.rows
  generalize hs : (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val (modelV vm)) :: s : Env α) = s1
  have e : after 9 (items Src.rank) = .cons (.letS (.var "served") .nil (rhs (part 9 (items Src.rank))) .nil) (.cons (part 10 (items Src.rank)) .nil) := rfl
  have e1 : eval (ctxWith fm O F) (rhs (part 9 (items Src.rank))) s1 = .ok (.list ((filled fm l).map .flt)) s1 := by
    have x : ScoringInputs.look "served_pre_dpp" s1 = some (.val (.list (l.map (optV .flt)))) := by subst hs; rfl
    simp [rhs, part, items, Src.rank, sir, x]
    generalize hf : ScoringInputs.enclose _ _ = f
    rw [fill_run fm l (f := f)]
    · simp [sir]
    · intro y; subst hf; cases y <;> simp [ScoringInputs.enclose, sir, optV, ctxWith]
  refine ⟨[("served", .val (.list ((filled fm l).map .flt))), ("served_pre_dpp", .val (slotsV l)), ("value_model", .val (modelV vm))], ?_⟩
  rw [e, let_step, e1]
  subst hs
  simp [part, items, Src.rank, sir, hq, hn, b1, R, ScoringInputs.look]

/-- From the body to the function. -/
theorem call_once {X : Val α} {a : ScoringInputs.Ans (Val α × List (Option (Val α)))}
    (h : closes (stmts (ctxWith fm O F) ordered [("ctx", .val X), ("req", .val Q)]) [("ctx", .val X), ("req", .val Q)] a) : rankWith fm O F [Q, X] = a := by
  have shape : ∃ n ps rt, Src.rank = .fn n ps rt (.blk ordered) ∧ safe (.blk ordered) = true ∧
      ScoringInputs.frame ps [Q, X] = some [("req", .val Q), ("ctx", .val X)] ∧
      ScoringInputs.finals ps [("req", .val Q), ("ctx", .val X)] = some [none, none] := ⟨_, _, _, rfl, by decide +kernel, rfl, rfl⟩
  obtain ⟨n, ps, rt, e0, e1, e2, e3⟩ := shape
  unfold rankWith
  rw [e0]
  simp only [callFn, e1, e2, reduceIte, eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  generalize stmts (ctxWith fm O F) ordered [("ctx", .val X), ("req", .val Q)] = r at h ⊢
  cases r with
  | panic | stuck _ => exact h.symm
  | ok v s | ret v s =>
    obtain ⟨⟨s', rfl⟩, rfl⟩ := h
    simp [ScoringInputs.Res.pop, e3]

/-- Without DPP the fourth statement does nothing. -/
theorem skip_once (v : Server α) (D Q P : Val α) (on : Bool) (off : (v.dpp.isSome && on) = false) :
    eval (ctxWith fm O F) (part 3 (items Src.rank)) (start Q P (ctxFields v D) true on) = .ok unit (start Q P (ctxFields v D) true on) := by
  obtain ⟨dp, sid, cf⟩ := v
  cases dp with
  | none => cases on <;> simp [part, items, Src.rank, sir, start, ctxFields, Server.enc, optV]
  | some d =>
    simp at off; subst off
    simp [part, items, Src.rank, sir, start, ctxFields, Server.enc, optV]
end

end ContentReplyProof
