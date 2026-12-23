import ReplyPathProof.Rows

/-! `rank` from its text: the branch without DPP, and the one with it. -/
namespace ReplyPathProof
open Bridge (Rs Val FloatModel assoc u64 u32V i64V usz optV boolV)
open ScoringInputs (Ans Fn Req Sent sentV reqV outputV paramsV)
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

/-! ## 1. The value model and the stages after it -/

/-- One after another. The first that gives no list ends it. -/
def chain (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (l : List (Option α)) : Ans (List (Option α)) :=
  match demoted O k l with
  | .ok l => match deduped O k l with
    | .ok l => criticised fm O k l
    | r => r
  | r => r

/-- The scores before the stages: those of the value model, or else those that were sent. -/
def before (vm : Option (VmOut α)) (cs : List (Sent α)) : List (Option α) := match vm with
  | some v => v.scores.map some
  | none => cs.map fun c => c.2.score

/-- The value model gives `vm` for this request, server and set of parameters. -/
def Computes (O : Outside α) (v : Server α) (q : Call α) (D : Val α) (t : Option (List (String × Val α))) (on : Bool) (vm : Option (VmOut α)) : Prop :=
  O.compute [q.enc, paramsO t, if v.config then .some (.ctor "AuthorRules" []) else .none, .bool on, D] = .ok (modelV vm, [none, none, none, none, none])

/-- The value model panics on this request. -/
def Breaks (O : Outside α) (v : Server α) (q : Call α) (D : Val α) (t : Option (List (String × Val α))) (on : Bool) : Prop :=
  O.compute [q.enc, paramsO t, if v.config then .some (.ctor "AuthorRules" []) else .none, .bool on, D] = .panic

/-- Whether `rank` asks for a value model. -/
def wants (q : Call α) (k : Option (Switches α)) : Bool := q.compute || match k with | some k => k.compute | none => false

theorem served_at (fm : FloatModel α) (q : Call α) (vm : Option (VmOut α)) :
    ScoringInputs.servedFn fm [q.enc, modelV vm] = .ok (slotsV (before vm q.core.candidates), [none, none]) := by
  cases vm with
  | some v => simp only [modelV, optV, ScoringInputs.served_some, before, slotsV, List.map_map]; rfl
  | none =>
    obtain ⟨⟨id, viewer, f, tp, a, b, cs⟩, mid, comp, dpp⟩ := q
    simp [ScoringInputs.servedFn, sir, ScoringInputs.Src.servedPreDpp, Call.enc, reqV, modelV, optV, before, slotsV]
    generalize hf : ScoringInputs.enclose _ _ = f
    rw [ScoringInputs.mapF_pure (f := f) (g := fun c : Sent α => optV .flt c.2.score)]
    · simp [sir]
    · intro c; subst hf; simp [ScoringInputs.enclose, sir, sentV]

/-! ## 2. Without DPP -/

/-- What `rank` returns: the rows, or a failure. It changes no argument. -/
def told : Ans (List (Row α)) → Ans (Val α × List (Option (Val α)))
  | .ok r => .ok (.ctor "Ok" [.list (r.map Row.enc)], [none, none])
  | .panic => .panic
  | .stuck w => .stuck w

/-- DPP runs for this request: the server has it, and nothing turns it off. -/
def usesDpp (v : Server α) (q : Call α) (k : Option (Switches α)) : Bool := v.dpp.isSome && dppOn k q.core.topic

/-- The rows without DPP. -/
def plain (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (vm : Option (VmOut α)) (cs : List (Sent α)) : Ans (List (Row α)) :=
  match chain fm O k (before vm cs) with
  | .ok l => reply vm cs (filled fm l)
  | .panic => .panic
  | .stuck w => .stuck w

/-- What the texts read of a request, with the rest left open. -/
theorem call_shape (q : Call α) : ∃ rf, q.enc = .struct "RankRequest" rf ∧ assoc "compute_value_model" rf = some (.bool q.compute) ∧
    assoc "value_model_id" rf = some (.str q.model_id) ∧ assoc "dpp_params" rf = some (optV Overrides.enc q.dpp) :=
  ⟨_, rfl, by simp [coreFields, reqV, sir], by simp [coreFields, reqV, sir], by simp [coreFields, reqV, sir]⟩

/-! ### One statement at a time -/

section
variable {G : Ctx α}
abbrev Env (α : Type) := ScoringInputs.Env α

theorem let_step (x : String) (i t : Rs) (s : Env α) : stmts G (.cons (.letS (.var x) .nil i .nil) t) s =
    (eval G i s).bind fun v s => stmts G t ((x, .val v) :: s) := by simp [stmts, annotated, pat]
theorem mut_step (x : String) (i t : Rs) (s : Env α) : stmts G (.cons (.letS (.bindMut x) .nil i .nil) t) s =
    (eval G i s).bind fun v s => stmts G t ((x, .val v) :: s) := by simp [stmts, annotated, pat]
theorem semi_step (e c t : Rs) (s : Env α) : stmts G (.cons (.semi e) (.cons c t)) s = (eval G (.semi e) s).bind fun _ s => stmts G (.cons c t) s := by
  simp [stmts]
theorem last_step (e t : Rs) (s : Env α) : stmts G (.cons (.call e t) .nil) s = eval G (.call e t) s := by simp [stmts]
end

/-- The calls of a stage and of the value model, as `rank` writes them twice. -/
def stageCall (g : String) : Rs := .call (.var g) (.cons (.addr (.var "req")) (.cons (.mcall (.var "params") "as_ref" .nil .nil) (.cons (.addrMut (.var "served_pre_dpp")) .nil)))
def modelCall (cfg : Rs) : Rs := .call (.var "value_model::compute") (.cons (.addr (.var "req")) (.cons (.mcall (.var "params") "as_ref" .nil .nil)
  (.cons (.mcall (.mcall cfg "as_deref" .nil .nil) "map" .nil (.cons (.var "RankingConfig::author_rules") .nil)) (.cons (.var "compute_value_model")
  (.cons (.addr (.field (.var "ctx") "debias")) .nil)))))
def servedCall : Rs := .call (.var "served_pre_dpp_scores") (.cons (.addr (.var "req")) (.cons (.mcall (.var "value_model") "as_ref" .nil .nil) .nil))
/-- The five statements that both branches of `rank` have. -/
def shared (cfg rest : Rs) : Rs := .cons (.letS (.var "value_model") .nil (modelCall cfg) .nil) <| .cons (.letS (.bindMut "served_pre_dpp") .nil servedCall .nil) <|
  .cons (.semi (stageCall "negativity_demotion::apply")) <| .cons (.semi (stageCall "content_dedup::apply")) <| .cons (.semi (stageCall "critic::apply")) rest

/-- The names that must not be variables. -/
def called : List String := ["RankingConfig::author_rules", "value_model::compute", "served_pre_dpp_scores", "negativity_demotion::apply", "content_dedup::apply",
  "critic::apply", "ranked_candidates", "dpp_model::rank_with_memo", "EmbeddingMemo::default"]

theorem stage_step {G : Ctx α} {g : String} {F : Fn α} (hF : assoc g G.fns = some F) (hg : g ∈ called) {Q P : Val α} {f : List (Option α) → Ans (List (Option α))}
    (run : ∀ l, F [Q, P, slotsV l] = match f l with | .ok l => .ok (unit, [none, none, some (slotsV l)]) | .panic => .panic | .stuck w => .stuck w)
    {s : Env α} (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P)) (hn : ScoringInputs.look g s = none)
    (l : List (Option α)) : eval G (.semi (stageCall g)) (("served_pre_dpp", .val (slotsV l)) :: s) =
      match f l with | .ok l => .ok unit (("served_pre_dpp", .val (slotsV l)) :: s) | .panic => .panic | .stuck w => .stuck w := by
  have r := run l
  have : g ≠ "served_pre_dpp" ∧ g ≠ "task::spawn_blocking" ∧ g ≠ "impl Drop" ∧ g ≠ "format!" ∧
      ¬ (g = "tracing::error!" ∨ g = "tracing::warn!" ∨ g = "tracing::info!" ∨ g = "tracing::debug!") := by
    simp only [called, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨n1, n2, n3, n4, n5⟩ := this
  cases h : f l <;> rw [h] at r <;> simp [stageCall, sir, hq, hp, hn, hF, n1, Ne.symm n1, n2, n3, n4, n5, r]

/-- What both branches know of the request, the server and the value model. -/
structure Facts (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (cf w : Bool) (Q P D : Val α) (cs : List (Sent α)) (vm : Option (VmOut α)) : Prop where
  model : O.compute [Q, P, if cf then .some (.ctor "AuthorRules" []) else .none, .bool w, D] = .ok (modelV vm, [none, none, none, none, none])
  served : ScoringInputs.servedFn fm [Q, modelV vm] = .ok (slotsV (before vm cs), [none, none])
  demotion : ∀ l, demotionFn fm O [Q, P, slotsV l] = match demoted O k l with
    | .ok l => .ok (unit, [none, none, some (slotsV l)]) | .panic => .panic | .stuck w => .stuck w
  dedup : ∀ l, dedupFn fm O [Q, P, slotsV l] = match deduped O k l with
    | .ok l => .ok (unit, [none, none, some (slotsV l)]) | .panic => .panic | .stuck w => .stuck w
  critic : ∀ l, criticFn fm O [Q, P, slotsV l] = match criticised fm O k l with
    | .ok l => .ok (unit, [none, none, some (slotsV l)]) | .panic => .panic | .stuck w => .stuck w
  rows : ∀ l : List α, rowsFn fm [Q, .list (l.map .flt), modelV vm] = match reply vm cs l with
    | .ok r => .ok (.list (r.map Row.enc), [none, none, none]) | .panic => .panic | .stuck w => .stuck w

theorem shared_run {fm : FloatModel α} {O : Outside α} {k : Option (Switches α)} {cf w : Bool} {Q P D : Val α} {cs : List (Sent α)} {vm : Option (VmOut α)}
    (H : Facts fm O k cf w Q P D cs vm) {s : Env α} {cfg : Rs} (hc : eval (rankCtx fm O) cfg s = .ok (if cf then .some configV else .none) s)
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hw : ScoringInputs.look "compute_value_model" s = some (.val (.bool w)))
    {cx : List (String × Val α)} (hx : ScoringInputs.look "ctx" s = some (.val (.struct "RankContext" cx))) (hd : assoc "debias" cx = some D)
    (hn : ∀ g ∈ called, ScoringInputs.look g s = none) (e t : Rs) :
    stmts (rankCtx fm O) (shared cfg (.cons e t)) s = match chain fm O k (before vm cs) with
      | .ok l => stmts (rankCtx fm O) (.cons e t) (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val (modelV vm)) :: s)
      | .panic => .panic
      | .stuck w => .stuck w := by
  have m : eval (rankCtx fm O) (modelCall cfg) s = .ok (modelV vm) s := by
    have a1 := hn "RankingConfig::author_rules" (by simp [called])
    have a2 := hn "value_model::compute" (by simp [called])
    have a3 := H.model
    have b1 : assoc "RankingConfig::author_rules" (rankCtx fm O).fns = some (rulesFn fm) := rfl
    have b2 : assoc "value_model::compute" (rankCtx fm O).fns = some O.compute := rfl
    cases cf <;> simp only [Bool.false_eq_true, reduceIte] at a3 hc <;> simp [modelCall, sir, hc, hq, hp, hw, hx, hd, a1, a2, a3, b1, b2, rules_run]
  have n : ∀ g ∈ called, ScoringInputs.look g (("value_model", .val (modelV vm)) :: s) = none := by
    intro g hg
    have : "value_model" ≠ g := by rintro rfl; simp [called] at hg
    simp [ScoringInputs.look, this, hn g hg]
  have sv : eval (rankCtx fm O) servedCall (("value_model", .val (modelV vm)) :: s) = .ok (slotsV (before vm cs)) (("value_model", .val (modelV vm)) :: s) := by
    have a2 := hn "served_pre_dpp_scores" (by simp [called])
    simp [servedCall, sir, hq, a2, rankCtx, H.served]
  have hq' : ScoringInputs.look "req" (("value_model", .val (modelV vm)) :: s) = some (.val Q) := by simp [ScoringInputs.look, hq]
  have hp' : ScoringInputs.look "params" (("value_model", .val (modelV vm)) :: s) = some (.val P) := by simp [ScoringInputs.look, hp]
  have s1 := stage_step (G := rankCtx fm O) (g := "negativity_demotion::apply") rfl (by simp [called]) H.demotion hq' hp' (n _ (by simp [called]))
  have s2 := stage_step (G := rankCtx fm O) (g := "content_dedup::apply") rfl (by simp [called]) H.dedup hq' hp' (n _ (by simp [called]))
  have s3 := stage_step (G := rankCtx fm O) (g := "critic::apply") rfl (by simp [called]) H.critic hq' hp' (n _ (by simp [called]))
  unfold shared chain
  rw [let_step, m]; simp only [ScoringInputs.Res.bind]
  rw [mut_step, sv]; simp only [ScoringInputs.Res.bind]
  rw [semi_step, s1]
  cases demoted O k (before vm cs) with
  | panic | stuck _ => rfl
  | ok l =>
    simp only [ScoringInputs.Res.bind]
    rw [semi_step, s2]
    cases deduped O k l with
    | panic | stuck _ => rfl
    | ok l =>
      simp only [ScoringInputs.Res.bind]
      rw [semi_step, s3]
      cases criticised fm O k l <;> rfl

/-- If the value model panics, none of the later statements run. -/
theorem shared_panic {fm : FloatModel α} {O : Outside α} {cf w : Bool} {Q P D : Val α}
    (model : O.compute [Q, P, if cf then .some (.ctor "AuthorRules" []) else .none, .bool w, D] = .panic)
    {s : Env α} {cfg : Rs} (hc : eval (rankCtx fm O) cfg s = .ok (if cf then .some configV else .none) s)
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hw : ScoringInputs.look "compute_value_model" s = some (.val (.bool w)))
    {cx : List (String × Val α)} (hx : ScoringInputs.look "ctx" s = some (.val (.struct "RankContext" cx))) (hd : assoc "debias" cx = some D)
    (hn : ∀ g ∈ called, ScoringInputs.look g s = none) (rest : Rs) : stmts (rankCtx fm O) (shared cfg rest) s = .panic := by
  have m : eval (rankCtx fm O) (modelCall cfg) s = .panic := by
    have a1 := hn "RankingConfig::author_rules" (by simp [called])
    have a2 := hn "value_model::compute" (by simp [called])
    have b1 : assoc "RankingConfig::author_rules" (rankCtx fm O).fns = some (rulesFn fm) := rfl
    have b2 : assoc "value_model::compute" (rankCtx fm O).fns = some O.compute := rfl
    cases cf <;> simp only [Bool.false_eq_true, reduceIte] at model hc <;> simp [modelCall, sir, hc, hq, hp, hw, hx, hd, a1, a2, model, b1, b2, rules_run]
  unfold shared
  rw [let_step, m]; rfl

theorem fill_run (fm : FloatModel α) (l : List (Option α)) {s : ScoringInputs.Env α}
    {f : ScoringInputs.Fun α} (hf : ∀ v, f [optV Val.flt v] s = .ok (.flt (v.getD (fm.lit 0 1))) s) :
    ScoringInputs.mapF f (l.map (optV Val.flt)) s = .ok ((filled fm l).map Val.flt) s := by
  rw [ScoringInputs.mapF_pure hf, filled, List.map_map]; rfl

/-! ### The start of the body -/

def items : Rs → Rs
  | .fn _ _ _ (.blk ss) => ss
  | _ => .nil
def part : Nat → Rs → Rs
  | 0, .cons a _ => a
  | n + 1, .cons _ t => part n t
  | _, _ => .nil
def after : Nat → Rs → Rs
  | 0, t => t
  | n + 1, .cons _ t => after n t
  | _, _ => .nil
def rhs : Rs → Rs
  | .letS _ _ i _ => i
  | t => t

/-- The variables when DPP is decided. -/
def start (Q P : Val α) (x : List (String × Val α)) (w on : Bool) : Env α := [("dpp_enabled", .val (.bool on)), ("compute_value_model", .val (.bool w)),
  ("params", .val P), ("ctx", .val (.struct "RankContext" x)), ("req", .val Q)]
def ctxFields (v : Server α) (D : Val α) : List (String × Val α) := match v.enc D with | .struct _ fs => fs | _ => []

/-- The first four statements before `t`. -/
def opening (c t : Rs) : Rs := .cons (.letS (.var "params") .nil (rhs (part 0 (items Src.rank))) .nil) <|
  .cons (.letS (.var "compute_value_model") .nil (rhs (part 1 (items Src.rank))) .nil) <|
  .cons (.letS (.var "dpp_enabled") .nil (rhs (part 2 (items Src.rank))) .nil) (.cons c t)
/-- The body in order. The five statements after the fourth are those of the other branch. -/
def ordered : Rs := opening (part 3 (items Src.rank)) (shared (.field (.var "ctx") "config") (after 9 (items Src.rank)))

/-- From the body to the function. -/
def closes : ScoringInputs.Res α (Val α) → Env α → Ans (Val α × List (Option (Val α))) → Prop
  | .ok v s, e, a | .ret v s, e, a => (∃ s', s = s' ++ e) ∧ a = .ok (ScoringInputs.named "Self" v, [none, none])
  | .panic, _, a => a = .panic
  | .stuck w, _, a => a = .stuck w

theorem rank_call {fm : FloatModel α} {O : Outside α} {Q X : Val α} {a : Ans (Val α × List (Option (Val α)))}
    (h : closes (stmts (rankCtx fm O) ordered [("ctx", .val X), ("req", .val Q)]) [("ctx", .val X), ("req", .val Q)] a) : rankFn fm O [Q, X] = a := by
  have shape : ∃ n ps rt, Src.rank = .fn n ps rt (.blk ordered) ∧ safe (.blk ordered) = true ∧
      ScoringInputs.frame ps [Q, X] = some [("req", .val Q), ("ctx", .val X)] ∧
      ScoringInputs.finals ps [("req", .val Q), ("ctx", .val X)] = some [none, none] := ⟨_, _, _, rfl, by decide +kernel, rfl, rfl⟩
  obtain ⟨n, ps, rt, e0, e1, e2, e3⟩ := shape
  unfold rankFn
  rw [e0]
  simp only [callFn, e1, e2, reduceIte, eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  generalize stmts (rankCtx fm O) ordered [("ctx", .val X), ("req", .val Q)] = r at h ⊢
  cases r with
  | panic | stuck _ => exact h.symm
  | ok v s | ret v s =>
    obtain ⟨⟨s', rfl⟩, rfl⟩ := h
    simp [ScoringInputs.Res.pop, e3]

theorem any_step {a c t : Rs} {s : Env α} {G : Ctx α} (h : (match a with | .letS _ _ _ _ => false | _ => true) = true) :
    stmts G (.cons a (.cons c t)) s = (eval G a s).bind fun _ s => stmts G (.cons c t) s := by
  cases a <;> first | (simp at h; done) | simp [stmts]

section
variable {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)}

/-- The first three statements. -/
theorem start_run (h : Holding (resolved O v q) k) (c t : Rs) : stmts (rankCtx fm O) (opening c t) [("ctx", .val (v.enc D)), ("req", .val q.enc)] =
    stmts (rankCtx fm O) (.cons c t) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) := by
  have r := resolve_run fm O v q
  have en := enabled_run fm q h
  have b1 : assoc "resolve_params" (rankCtx fm O).fns = some (resolveFn fm O) := rfl
  have b2 : assoc "dpp_enabled" (rankCtx fm O).fns = some (enabledFn fm) := rfl
  have b3 : assoc "ComputeValueModel" (rankCtx fm O).consts = some (.ctor "ComputeValueModel" []) := rfl
  obtain ⟨rf, e, h1, -, -⟩ := call_shape q
  generalize dppOn k q.core.topic = on at *
  generalize resolved O v q = p at *
  rw [e] at r en ⊢
  have e0 : eval (rankCtx fm O) (rhs (part 0 (items Src.rank))) [("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok (paramsO p) [("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    obtain ⟨dp, sid, cf⟩ := v
    cases cf <;> simp [optV] at r <;> simp [rhs, part, items, Src.rank, sir, Server.enc, b1, r]
  have e1 : eval (rankCtx fm O) (rhs (part 1 (items Src.rank))) [("params", .val (paramsO p)), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok (.bool (wants q k)) [("params", .val (paramsO p)), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    unfold wants
    generalize q.compute = w at *
    match p, k, h with
    | none, none, _ => cases w <;> simp [rhs, part, items, Src.rank, sir, paramsO, optV, h1]
    | some p, some k, h =>
      have hk := h.compute
      cases w <;> cases z : k.compute <;> rw [z] at hk <;> simp [z, rhs, part, items, Src.rank, sir, paramsO, optV, paramsV, h1, hk, b3, ScoringInputs.enclose]
  have e2 : ∀ w, eval (rankCtx fm O) (rhs (part 2 (items Src.rank))) [("compute_value_model", .val w), ("params", .val (paramsO p)), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok (.bool on) [("compute_value_model", .val w), ("params", .val (paramsO p)), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    intro w; simp [rhs, part, items, Src.rank, sir, b2, en]
  unfold opening
  rw [let_step, e0]; simp only [ScoringInputs.Res.bind]
  rw [let_step, e1]; simp only [ScoringInputs.Res.bind]
  rw [let_step, e2]; rfl

/-- Without DPP the fourth statement does nothing. -/
theorem skip_run (Q P : Val α) (w : Bool) (off : usesDpp v q k = false) :
    eval (rankCtx fm O) (part 3 (items Src.rank)) (start Q P (ctxFields v D) w (dppOn k q.core.topic)) =
      .ok unit (start Q P (ctxFields v D) w (dppOn k q.core.topic)) := by
  unfold usesDpp at off
  generalize dppOn k q.core.topic = on at *
  obtain ⟨dp, sid, cf⟩ := v
  cases dp with
  | none => cases on <;> simp [part, items, Src.rank, sir, start, ctxFields, Server.enc, optV]
  | some d =>
    simp at off; subst off
    simp [part, items, Src.rank, sir, start, ctxFields, Server.enc, optV]

theorem facts (h : Holding (resolved O v q) k) {vm : Option (VmOut α)} (c : Computes O v q D (resolved O v q) (wants q k) vm) :
    Facts fm O k v.config (wants q k) q.enc (paramsO (resolved O v q)) D q.core.candidates vm where
  model := c
  served := served_at fm q vm
  demotion l := by rw [demotion_run fm O q.enc h l, on_slots]; cases demoted O k l <;> rfl
  dedup l := by rw [dedup_run fm O q.enc h l, on_slots]; cases deduped O k l <;> rfl
  critic l := by rw [critic_run fm O q.enc h l, on_slots]; cases criticised fm O k l <;> rfl
  rows l := reply_run fm q l vm

/-- The last two statements without DPP. -/
theorem end_run {cf w : Bool} {Q P : Val α} {cs : List (Sent α)} {vm : Option (VmOut α)} (H : Facts fm O k cf w Q P D cs vm) {s : Env α}
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hn : ScoringInputs.look "ranked_candidates" s = none) (l : List (Option α)) :
    ∃ s', stmts (rankCtx fm O) (after 9 (items Src.rank)) (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val (modelV vm)) :: s) =
      match reply vm cs (filled fm l) with
      | .ok r => .ok (.ctor "Ok" [.list (r.map Row.enc)]) (s' ++ s)
      | .panic => .panic
      | .stuck w => .stuck w := by
  have b1 : assoc "ranked_candidates" (rankCtx fm O).fns = some (rowsFn fm) := rfl
  have R := H.rows (filled fm l)
  generalize hs : (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val (modelV vm)) :: s : Env α) = s1
  have e : after 9 (items Src.rank) = .cons (.letS (.var "served") .nil (rhs (part 9 (items Src.rank))) .nil) (.cons (part 10 (items Src.rank)) .nil) := rfl
  have e1 : eval (rankCtx fm O) (rhs (part 9 (items Src.rank))) s1 = .ok (.list ((filled fm l).map .flt)) s1 := by
    have x : ScoringInputs.look "served_pre_dpp" s1 = some (.val (.list (l.map (optV .flt)))) := by subst hs; rfl
    simp [rhs, part, items, Src.rank, sir, x]
    generalize hf : ScoringInputs.enclose _ _ = f
    rw [fill_run fm l (f := f)]
    · simp [sir]
    · intro y; subst hf; cases y <;> simp [ScoringInputs.enclose, sir, optV, rankCtx]
  refine ⟨[("served", .val (.list ((filled fm l).map .flt))), ("served_pre_dpp", .val (slotsV l)), ("value_model", .val (modelV vm))], ?_⟩
  rw [e, let_step, e1]
  subst hs
  cases h : reply vm cs (filled fm l) <;> rw [h] at R <;> simp [part, items, Src.rank, sir, hq, hn, b1, R, ScoringInputs.look]
end

theorem plain_run (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)} (h : Holding (resolved O v q) k)
    (off : usesDpp v q k = false) {vm : Option (VmOut α)} (c : Computes O v q D (resolved O v q) (wants q k) vm) :
    rankFn fm O [q.enc, v.enc D] = told (plain fm O k vm q.core.candidates) := by
  have H := facts (fm := fm) h c
  refine rank_call ?_
  have start_ : ∀ w on, ∃ s', start q.enc (paramsO (resolved O v q)) (ctxFields v D) w on = s' ++ [("ctx", .val (v.enc D)), ("req", .val q.enc)] :=
    fun w on => ⟨[("dpp_enabled", .val (.bool on)), ("compute_value_model", .val (.bool w)), ("params", .val _)], rfl⟩
  unfold ordered
  have cfg : eval (rankCtx fm O) (.field (.var "ctx") "config") (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) =
      .ok (if v.config then .some configV else .none) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) := by
    simp [start, ctxFields, Server.enc, sir]
  rw [start_run h]
  show closes (stmts _ (.cons _ (.cons (.letS (.var "value_model") .nil _ .nil) _)) _) _ _
  rw [any_step rfl, skip_run _ _ _ off]
  simp only [ScoringInputs.Res.bind]
  show closes (stmts _ (shared (.field (.var "ctx") "config") (.cons (part 9 (items Src.rank)) (.cons (part 10 (items Src.rank)) .nil))) _) _ _
  rw [shared_run H cfg rfl rfl rfl rfl rfl (by simp [called, start, ScoringInputs.look])]
  unfold plain
  cases chain fm O k (before vm q.core.candidates) with
  | panic | stuck _ => rfl
  | ok l =>
    obtain ⟨s', e⟩ := end_run H (s := start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) rfl rfl l
    show closes (stmts _ (after 9 (items Src.rank)) _) _ (told (reply vm q.core.candidates (filled fm l)))
    rw [e]
    cases reply vm q.core.candidates (filled fm l) with
    | panic | stuck _ => rfl
    | ok r =>
      obtain ⟨s2, e2⟩ := start_ (wants q k) (dppOn k q.core.topic)
      rw [e2]
      exact ⟨⟨s' ++ s2, by simp⟩, rfl⟩

/-- **Without DPP a panic in the value model is no answer.** -/
theorem plain_model_panics (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)} (h : Holding (resolved O v q) k)
    (off : usesDpp v q k = false) (b : Breaks O v q D (resolved O v q) (wants q k)) : rankFn fm O [q.enc, v.enc D] = .panic := by
  refine rank_call ?_
  unfold ordered
  have cfg : eval (rankCtx fm O) (.field (.var "ctx") "config") (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) =
      .ok (if v.config then .some configV else .none) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) := by
    simp [start, ctxFields, Server.enc, sir]
  rw [start_run h]
  show closes (stmts _ (.cons _ (.cons (.letS (.var "value_model") .nil _ .nil) _)) _) _ _
  rw [any_step rfl, skip_run _ _ _ off]
  simp only [ScoringInputs.Res.bind]
  show closes (stmts _ (shared (.field (.var "ctx") "config") _) _) _ _
  rw [shared_panic b cfg rfl rfl rfl rfl rfl (by simp [called, start, ScoringInputs.look])]
  rfl

end ReplyPathProof
