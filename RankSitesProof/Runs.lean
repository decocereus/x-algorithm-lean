import RankOrderProof.Order
import RankSitesProof.Log

/-!
What the parsed `rank` calls, on each of its two paths, with every argument.

The results come from `ReplyPathProof/Rank.lean` and `Dpp.lean`. Here `log` is followed through the same statements. The list has the shape of
`RankOrderProof.inOrder`: a call stands behind the steps that must give something before it is made.
-/
namespace RankSitesProof
open ReplyPathProof RankOrderProof
open Bridge (Rs Val FloatModel assoc optV)
open ScoringInputs (Ans Sent paramsV)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## 1. One statement -/

section
variable {F : Type} {G : Ctx F}

/-- A call with nothing around it. -/
abbrev callOf (g : String) (vs : List (Val F)) : Entry F := ⟨⟨[], g⟩, vs⟩

/-- What is logged after a step that gives something. -/
def onward {β γ : Type} : Ans β → (β → List γ) → List γ
  | .ok a, f => f a
  | .panic, _ => []
  | .stuck _, _ => []

theorem onward_ok {β γ : Type} (a : β) (f : β → List γ) : onward (.ok a) f = f a := rfl
theorem onward_panic {β γ : Type} (f : β → List γ) : onward .panic f = [] := rfl

theorem append_empty {γ : Type} {l m : List γ} (h : m = []) : l ++ m = l := by rw [h, List.append_nil]

/-- `eval` treats a call of `g` as one of a linked function. -/
abbrev Ordinary (g : String) : Prop := g ≠ "task::spawn_blocking" ∧ g ≠ "impl Drop" ∧ logs.contains g = false ∧ g ≠ "format!"

theorem ordinary_called : ∀ g ∈ called, Ordinary g := by decide +kernel

theorem log_let (x : String) (i t : Rs) (s : ScoringInputs.Env F) : logStmts G (.cons (.letS (.var x) .nil i .nil) t) s =
    log G i s ++ next (eval G i s) fun v s => logStmts G t ((x, .val v) :: s) := by simp [logStmts, annotated, pat]
theorem log_mut (x : String) (i t : Rs) (s : ScoringInputs.Env F) : logStmts G (.cons (.letS (.bindMut x) .nil i .nil) t) s =
    log G i s ++ next (eval G i s) fun v s => logStmts G t ((x, .val v) :: s) := by simp [logStmts, annotated, pat]
theorem log_semi (e t : Rs) (s : ScoringInputs.Env F) : logStmts G (.cons (.semi e) t) s =
    log G (.semi e) s ++ next (eval G (.semi e) s) fun _ s => logStmts G t s := log_other G (a := .semi e) rfl t s
theorem log_last {a : Rs} (n : isLet a = false) (s : ScoringInputs.Env F) : logStmts G (.cons a .nil) s = log G a s := by
  have z : (next (eval G a s) fun _ s => logStmts G .nil s) = [] := next_nil fun _ _ => rfl
  rw [log_other G n, z, List.append_nil]

/-- `Ok(f(..))` as the last expression. -/
theorem log_ok (p : String) (f a : Rs) (s : ScoringInputs.Env F) : log G (.call (.path p) (.cons (.call f a) .nil)) s = log G (.call f a) s := by
  have z : (next (eval G (.call f a) s) fun _ s => logArgs G .nil s) = [] := next_nil fun _ _ => rfl
  show log G (.call f a) s ++ (next (eval G (.call f a) s) fun _ s => logArgs G .nil s) = _
  rw [z, List.append_nil]

/-- A call of a linked function whose arguments call nothing. -/
theorem log_call {g : String} (n : Ordinary g) {as : Rs} {s s' : ScoringInputs.Env F} {as' : List (ScoringInputs.Arg F)} {vs : List (Val F)}
    (h : sites as = []) (e : args G as s = .ok as' s') (l : ScoringInputs.look g s' = none) (v : ScoringInputs.vals as' = some vs) :
    log G (.call (.var g) as) s = [callOf g vs] := by
  obtain ⟨n1, n2, n3, n4⟩ := n
  rw [log.eq_def]
  simp only [n1, n2, n3, n4, Bool.false_eq_true, reduceIte, silent_args h, e, next_ok, l, v, List.nil_append]

theorem eval_call {g : String} (n : Ordinary g) {as : Rs} {s s' : ScoringInputs.Env F} {as' : List (ScoringInputs.Arg F)} {vs : List (Val F)}
    (e : args G as s = .ok as' s') (l : ScoringInputs.look g s' = none) (v : ScoringInputs.vals as' = some vs) :
    eval G (.call (.var g) as) s = callItem G g vs (dests as) s' := by
  obtain ⟨n1, n2, n3, n4⟩ := n
  rw [eval.eq_def]
  simp only [n1, n2, n3, n4, Bool.false_eq_true, reduceIte, e, ScoringInputs.Res.bind, l, v]

theorem item_ok {g : String} {f : ScoringInputs.Fn F} {vs : List (Val F)} {r : Val F} {o : List (Option (Val F))} {ds : List Dest}
    {s s' : ScoringInputs.Env F} (b : assoc g G.fns = some f) (run : f vs = .ok (r, o)) (w : writeBack ds o s = some s') :
    callItem G g vs ds s = .ok r s' := by
  unfold callItem
  simp only [b, run, ScoringInputs.Ans.res, ScoringInputs.Res.bind, w, ScoringInputs.need]
theorem item_panic {g : String} {f : ScoringInputs.Fn F} {vs : List (Val F)} {ds : List Dest} {s : ScoringInputs.Env F}
    (b : assoc g G.fns = some f) (run : f vs = .panic) : callItem G g vs ds s = .panic := by
  unfold callItem
  simp only [b, run, ScoringInputs.Ans.res, ScoringInputs.Res.bind]
theorem item_stuck {g w : String} {f : ScoringInputs.Fn F} {vs : List (Val F)} {ds : List Dest} {s : ScoringInputs.Env F}
    (b : assoc g G.fns = some f) (run : f vs = .stuck w) : callItem G g vs ds s = .stuck w := by
  unfold callItem
  simp only [b, run, ScoringInputs.Ans.res, ScoringInputs.Res.bind]

/-! ### The arguments that both paths write -/

def stageArgs : Rs := .cons (.addr (.var "req")) (.cons (.mcall (.var "params") "as_ref" .nil .nil) (.cons (.addrMut (.var "served_pre_dpp")) .nil))
def modelArgs (cfg : Rs) : Rs := .cons (.addr (.var "req")) (.cons (.mcall (.var "params") "as_ref" .nil .nil)
  (.cons (.mcall (.mcall cfg "as_deref" .nil .nil) "map" .nil (.cons (.var "RankingConfig::author_rules") .nil)) (.cons (.var "compute_value_model")
  (.cons (.addr (.field (.var "ctx") "debias")) .nil))))
def servedArgs : Rs := .cons (.addr (.var "req")) (.cons (.mcall (.var "value_model") "as_ref" .nil .nil) .nil)
def rowsArgs : Rs := .cons (.addr (.var "req")) (.cons (.var "served") (.cons (.mcall (.var "value_model") "as_ref" .nil .nil) .nil))
def memoArgs : Rs := .cons (.addr (.var "req")) (.cons (.addr (.var "served_pre_dpp")) (.cons (.addr (.var "dpp")) (.cons (.addr (.var "history_l1"))
  (.cons (.addrMut (.var "memo")) .nil))))

theorem stage_args {Q P V : Val F} {s : ScoringInputs.Env F} (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hs : ScoringInputs.look "served_pre_dpp" s = some (.val V)) : args G stageArgs s = .ok [.val Q, .val P, .val V] s := by
  simp [stageArgs, sir, hq, hp, hs]
theorem served_args {Q V : Val F} {s : ScoringInputs.Env F} (hq : ScoringInputs.look "req" s = some (.val Q))
    (hv : ScoringInputs.look "value_model" s = some (.val V)) : args G servedArgs s = .ok [.val Q, .val V] s := by
  simp [servedArgs, sir, hq, hv]
theorem rows_args {Q Y V : Val F} {s : ScoringInputs.Env F} (hq : ScoringInputs.look "req" s = some (.val Q)) (hs : ScoringInputs.look "served" s = some (.val Y))
    (hv : ScoringInputs.look "value_model" s = some (.val V)) : args G rowsArgs s = .ok [.val Q, .val Y, .val V] s := by
  simp [rowsArgs, sir, hq, hs, hv]
theorem memo_args {Q V W C M : Val F} {s : ScoringInputs.Env F} (hq : ScoringInputs.look "req" s = some (.val Q))
    (hs : ScoringInputs.look "served_pre_dpp" s = some (.val V)) (hd : ScoringInputs.look "dpp" s = some (.val W))
    (hc : ScoringInputs.look "history_l1" s = some (.val C)) (hm : ScoringInputs.look "memo" s = some (.val M)) :
    args G memoArgs s = .ok [.val Q, .val V, .val W, .val C, .val M] s := by
  simp [memoArgs, sir, hq, hs, hd, hc, hm]

theorem stage_log {g : String} (hg : g ∈ called) {Q P V : Val F} {s : ScoringInputs.Env F} (hq : ScoringInputs.look "req" s = some (.val Q))
    (hp : ScoringInputs.look "params" s = some (.val P)) (hs : ScoringInputs.look "served_pre_dpp" s = some (.val V)) (hn : ScoringInputs.look g s = none) :
    log G (.semi (stageCall g)) s = [callOf g [Q, P, V]] := by
  show log G (.call (.var g) stageArgs) s = _
  exact log_call (ordinary_called g hg) rfl (stage_args hq hp hs) hn rfl
theorem rows_log {Q Y V : Val F} {s : ScoringInputs.Env F} (hq : ScoringInputs.look "req" s = some (.val Q)) (hs : ScoringInputs.look "served" s = some (.val Y))
    (hv : ScoringInputs.look "value_model" s = some (.val V)) (hn : ScoringInputs.look "ranked_candidates" s = none) :
    log G (.call (.var "ranked_candidates") rowsArgs) s = [callOf "ranked_candidates" [Q, Y, V]] :=
  log_call (ordinary_called _ (by simp [called])) rfl (rows_args hq hs hv) hn rfl
end

/-- One stage, and what follows if it gives scores. -/
theorem stage_flow {α : Type} [Arith α] {G : Ctx α} {g : String} {F : ScoringInputs.Fn α} (hF : assoc g G.fns = some F) (hg : g ∈ called) {Q P : Val α}
    {f : List (Option α) → Ans (List (Option α))}
    (run : ∀ l, F [Q, P, slotsV l] = match f l with | .ok l => .ok (unit, [none, none, some (slotsV l)]) | .panic => .panic | .stuck w => .stuck w)
    {s : ScoringInputs.Env α} (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hn : ScoringInputs.look g s = none) (l : List (Option α)) (t : Rs) :
    logStmts G (.cons (.semi (stageCall g)) t) (("served_pre_dpp", .val (slotsV l)) :: s) =
      callOf g [Q, P, slotsV l] :: onward (f l) fun l => logStmts G t (("served_pre_dpp", .val (slotsV l)) :: s) := by
  have ne : "served_pre_dpp" ≠ g := by rintro rfl; simp [called] at hg
  have a : log G (.semi (stageCall g)) (("served_pre_dpp", .val (slotsV l)) :: s) = [callOf g [Q, P, slotsV l]] :=
    stage_log hg (by simp [ScoringInputs.look, hq]) (by simp [ScoringInputs.look, hp]) (by simp [ScoringInputs.look]) (by simp [ScoringInputs.look, ne, hn])
  rw [log_semi, a, stage_step hF hg run hq hp hn l]
  cases f l <;> rfl

/-! ## 2. The five shared statements -/

/-- What `rank` passes to the value model. -/
def modelGets {α : Type} (Q P D : Val α) (cf w : Bool) : List (Val α) := [Q, P, if cf then .some (.ctor "AuthorRules" []) else .none, .bool w, D]

/-- **The calls of the stages in order**, each with what it gets. A call is there only if the one before it gave something. `last` are the calls after the
critic. The sent scores are read out between the value model and demotion. -/
def flow {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (cs : List (Sent α)) (Q P D : Val α) (cf w : Bool)
    (m : Ans (Option (VmOut α))) (last : Option (VmOut α) → List (Option α) → List (Entry α)) : List (Entry α) :=
  callOf "value_model::compute" (modelGets Q P D cf w) :: onward m fun vm =>
  callOf "served_pre_dpp_scores" [Q, modelV vm] ::
  callOf "negativity_demotion::apply" [Q, P, slotsV (before vm cs)] :: onward (demoted O k (before vm cs)) fun a =>
  callOf "content_dedup::apply" [Q, P, slotsV a] :: onward (deduped O k a) fun b =>
  callOf "critic::apply" [Q, P, slotsV b] :: onward (criticised fm O k b) fun c => last vm c

theorem model_args {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {cf w : Bool} {Q P D : Val α} {s : ScoringInputs.Env α} {cfg : Rs}
    (hc : eval (rankCtx fm O) cfg s = .ok (if cf then .some configV else .none) s)
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hw : ScoringInputs.look "compute_value_model" s = some (.val (.bool w)))
    {cx : List (String × Val α)} (hx : ScoringInputs.look "ctx" s = some (.val (.struct "RankContext" cx))) (hd : assoc "debias" cx = some D)
    (hn : ScoringInputs.look "RankingConfig::author_rules" s = none) :
    args (rankCtx fm O) (modelArgs cfg) s =
      .ok [.val Q, .val P, .val (if cf then .some (.ctor "AuthorRules" []) else .none), .val (.bool w), .val D] s := by
  have b : assoc "RankingConfig::author_rules" (rankCtx fm O).fns = some (rulesFn fm) := rfl
  cases cf <;> simp only [Bool.false_eq_true, reduceIte] at hc ⊢ <;> simp [modelArgs, sir, hc, hq, hp, hw, hx, hd, hn, b, rules_run]

/-- The value model gives an output, or none, and nothing is written. -/
theorem model_ok {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {cf w : Bool} {Q P D : Val α} {vm : Option (VmOut α)}
    {s : ScoringInputs.Env α} {cfg : Rs} (model : O.compute (modelGets Q P D cf w) = .ok (modelV vm, [none, none, none, none, none]))
    (hc : eval (rankCtx fm O) cfg s = .ok (if cf then .some configV else .none) s)
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hw : ScoringInputs.look "compute_value_model" s = some (.val (.bool w)))
    {cx : List (String × Val α)} (hx : ScoringInputs.look "ctx" s = some (.val (.struct "RankContext" cx))) (hd : assoc "debias" cx = some D)
    (hn : ∀ g ∈ called, ScoringInputs.look g s = none) : eval (rankCtx fm O) (modelCall cfg) s = .ok (modelV vm) s := by
  show eval (rankCtx fm O) (.call (.var "value_model::compute") (modelArgs cfg)) s = _
  rw [eval_call (g := "value_model::compute") (vs := modelGets Q P D cf w) (ordinary_called _ (by simp [called])) (model_args hc hq hp hw hx hd (hn _ (by simp [called])))
    (hn _ (by simp [called])) rfl]
  exact item_ok rfl model rfl

theorem model_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {cf w : Bool} {Q P D : Val α} {s : ScoringInputs.Env α} {cfg : Rs}
    (hc : eval (rankCtx fm O) cfg s = .ok (if cf then .some configV else .none) s) (hs : sites cfg = [])
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hw : ScoringInputs.look "compute_value_model" s = some (.val (.bool w)))
    {cx : List (String × Val α)} (hx : ScoringInputs.look "ctx" s = some (.val (.struct "RankContext" cx))) (hd : assoc "debias" cx = some D)
    (hn : ∀ g ∈ called, ScoringInputs.look g s = none) :
    log (rankCtx fm O) (modelCall cfg) s = [callOf "value_model::compute" (modelGets Q P D cf w)] := by
  show log (rankCtx fm O) (.call (.var "value_model::compute") (modelArgs cfg)) s = _
  exact log_call (ordinary_called _ (by simp [called])) (by simp [modelArgs, sites, hs])
    (model_args hc hq hp hw hx hd (hn _ (by simp [called]))) (hn _ (by simp [called])) rfl

/-- What must hold of the value model and the stages for each of its three answers. -/
def Known {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (cf w : Bool) (Q P D : Val α) (cs : List (Sent α)) : Ans
    (Option (VmOut α)) → Prop
  | .ok vm => Facts fm O k cf w Q P D cs vm
  | .panic => O.compute (modelGets Q P D cf w) = .panic
  | .stuck _ => False

/-- The five statements, wherever they stand and whatever follows them. -/
theorem shared_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {k : Option (Switches α)} {cf w : Bool} {Q P D : Val α} {cs : List (Sent α)}
    {m : Ans (Option (VmOut α))}
    (H : Known fm O k cf w Q P D cs m) {s : ScoringInputs.Env α} {cfg : Rs}
    (hc : eval (rankCtx fm O) cfg s = .ok (if cf then .some configV else .none) s) (hs : sites cfg = [])
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hw : ScoringInputs.look "compute_value_model" s = some (.val (.bool w)))
    {cx : List (String × Val α)} (hx : ScoringInputs.look "ctx" s = some (.val (.struct "RankContext" cx))) (hd : assoc "debias" cx = some D)
    (hn : ∀ g ∈ called, ScoringInputs.look g s = none) (t : Rs) :
    logStmts (rankCtx fm O) (shared cfg t) s = flow fm O k cs Q P D cf w m fun vm c =>
      logStmts (rankCtx fm O) t (("served_pre_dpp", .val (slotsV c)) :: ("value_model", .val (modelV vm)) :: s) := by
  have ml := model_log (D := D) (w := w) hc hs hq hp hw hx hd hn
  cases m with
  | stuck _ => exact False.elim H
  | panic =>
    have H : O.compute (modelGets Q P D cf w) = .panic := H
    have me : eval (rankCtx fm O) (modelCall cfg) s = .panic := by
      show eval (rankCtx fm O) (.call (.var "value_model::compute") (modelArgs cfg)) s = _
      rw [eval_call (g := "value_model::compute") (vs := modelGets Q P D cf w) (ordinary_called _ (by simp [called]))
        (model_args hc hq hp hw hx hd (hn _ (by simp [called]))) (hn _ (by simp [called])) rfl]
      exact item_panic rfl H
    simp only [shared, flow, log_let, me, ml, next_panic, onward_panic, List.append_nil]
  | ok vm =>
    have H : Facts fm O k cf w Q P D cs vm := H
    have me := model_ok H.model hc hq hp hw hx hd hn
    have n : ∀ g ∈ called, ScoringInputs.look g (("value_model", .val (modelV vm)) :: s) = none := by
      intro g hg
      have ne : "value_model" ≠ g := by rintro rfl; simp [called] at hg
      simp [ScoringInputs.look, ne, hn g hg]
    have hq' : ScoringInputs.look "req" (("value_model", .val (modelV vm)) :: s) = some (.val Q) := by simp [ScoringInputs.look, hq]
    have hp' : ScoringInputs.look "params" (("value_model", .val (modelV vm)) :: s) = some (.val P) := by simp [ScoringInputs.look, hp]
    have sa := served_args (G := rankCtx fm O) (V := modelV vm) hq' rfl
    have o : Ordinary "served_pre_dpp_scores" := ordinary_called _ (by simp [called])
    have se : eval (rankCtx fm O) servedCall (("value_model", .val (modelV vm)) :: s) =
        .ok (slotsV (before vm cs)) (("value_model", .val (modelV vm)) :: s) := by
      show eval (rankCtx fm O) (.call (.var "served_pre_dpp_scores") servedArgs) _ = _
      rw [eval_call (vs := [Q, modelV vm]) o sa (n _ (by simp [called])) rfl]
      exact item_ok rfl H.served rfl
    have sl : log (rankCtx fm O) servedCall (("value_model", .val (modelV vm)) :: s) = [callOf "served_pre_dpp_scores" [Q, modelV vm]] :=
      log_call (as := servedArgs) o rfl sa (n _ (by simp [called])) rfl
    have s1 := stage_flow (G := rankCtx fm O) (g := "negativity_demotion::apply") rfl (by simp [called]) H.demotion hq' hp' (n _ (by simp [called]))
    have s2 := stage_flow (G := rankCtx fm O) (g := "content_dedup::apply") rfl (by simp [called]) H.dedup hq' hp' (n _ (by simp [called]))
    have s3 := stage_flow (G := rankCtx fm O) (g := "critic::apply") rfl (by simp [called]) H.critic hq' hp' (n _ (by simp [called]))
    simp only [shared, flow, log_let, me, ml, next_ok, List.cons_append, List.nil_append, log_mut, se, sl, s1, s2, s3, onward_ok]

/-! ## 3. The start -/

def resolveArgs : Rs := .cons (.addr (.var "req")) (.cons (.mcall (.field (.var "ctx") "config") "as_deref" .nil .nil) .nil)
def enabledArgs : Rs := .cons (.addr (.var "req")) (.cons (.mcall (.var "params") "as_ref" .nil .nil) .nil)

/-- The two calls before the paths part. -/
def opened {α : Type} [Arith α] (O : Outside α) (v : Server α) (q : Call α) : List (Entry α) :=
  [callOf "resolve_params" [q.enc, if v.config then .some configV else .none], callOf "dpp_enabled" [q.enc, paramsO (resolved O v q)]]

/-- `compute_value_model`. It calls nothing by name. -/
theorem wants_run {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {q : Call α} {k : Option (Switches α)} {p : Option (List (String × Val α))}
    (h : Holding p k) (X : Val α) :
    eval (rankCtx fm O) (rhs (part 1 (items Src.rank))) [("params", .val (paramsO p)), ("ctx", .val X), ("req", .val q.enc)] =
      .ok (.bool (wants q k)) [("params", .val (paramsO p)), ("ctx", .val X), ("req", .val q.enc)] := by
  have b : assoc "ComputeValueModel" (rankCtx fm O).consts = some (.ctor "ComputeValueModel" []) := rfl
  obtain ⟨rf, e, h1, -, -⟩ := call_shape q
  rw [e]
  unfold wants
  generalize q.compute = w at *
  match p, k, h with
  | none, none, _ => cases w <;> simp [rhs, part, items, Src.rank, sir, paramsO, optV, h1]
  | some p, some k, h =>
    have hk := h.compute
    cases w <;> cases z : k.compute <;> rw [z] at hk <;> simp [z, rhs, part, items, Src.rank, sir, paramsO, optV, paramsV, h1, hk, b, ScoringInputs.enclose]

theorem opening_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) (c t : Rs) :
    logStmts (rankCtx fm O) (opening c t) [("ctx", .val (v.enc D)), ("req", .val q.enc)] = opened O v q ++
      logStmts (rankCtx fm O) (.cons c t) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) := by
  have o0 : Ordinary "resolve_params" := by decide +kernel
  have o2 : Ordinary "dpp_enabled" := by decide +kernel
  have r0 : rhs (part 0 (items Src.rank)) = .call (.var "resolve_params") resolveArgs := rfl
  have r2 : rhs (part 2 (items Src.rank)) = .call (.var "dpp_enabled") enabledArgs := rfl
  have a0 : args (rankCtx fm O) resolveArgs [("ctx", .val (v.enc D)), ("req", .val q.enc)] =
      .ok [.val q.enc, .val (if v.config then .some configV else .none)] [("ctx", .val (v.enc D)), ("req", .val q.enc)] := by
    obtain ⟨dp, sid, cf⟩ := v
    simp [resolveArgs, sir, Server.enc]
  have e0 : eval (rankCtx fm O) (rhs (part 0 (items Src.rank))) [("ctx", .val (v.enc D)), ("req", .val q.enc)] =
      .ok (paramsO (resolved O v q)) [("ctx", .val (v.enc D)), ("req", .val q.enc)] := by
    rw [r0, eval_call o0 a0 rfl rfl]
    exact item_ok rfl (resolve_run fm O v q) rfl
  have l0 : log (rankCtx fm O) (rhs (part 0 (items Src.rank))) [("ctx", .val (v.enc D)), ("req", .val q.enc)] =
      [callOf "resolve_params" [q.enc, if v.config then .some configV else .none]] := by
    rw [r0]
    exact log_call o0 rfl a0 rfl rfl
  have e1 := wants_run (fm := fm) (O := O) (q := q) h (v.enc D)
  have l1 := silent (e := rhs (part 1 (items Src.rank))) (by decide +kernel) (rankCtx fm O)
    [("params", .val (paramsO (resolved O v q))), ("ctx", .val (v.enc D)), ("req", .val q.enc)]
  generalize hs : ([("compute_value_model", .val (.bool (wants q k))), ("params", .val (paramsO (resolved O v q))), ("ctx", .val (v.enc D)),
    ("req", .val q.enc)] : ScoringInputs.Env α) = s
  have a2 : args (rankCtx fm O) enabledArgs s = .ok [.val q.enc, .val (paramsO (resolved O v q))] s := by
    subst hs
    simp [enabledArgs, sir]
  have n2 : ScoringInputs.look "dpp_enabled" s = none := by subst hs; rfl
  have e2 : eval (rankCtx fm O) (rhs (part 2 (items Src.rank))) s = .ok (.bool (dppOn k q.core.topic)) s := by
    rw [r2, eval_call o2 a2 n2 rfl]
    exact item_ok rfl (enabled_run fm q h) rfl
  have l2 : log (rankCtx fm O) (rhs (part 2 (items Src.rank))) s = [callOf "dpp_enabled" [q.enc, paramsO (resolved O v q)]] := by
    rw [r2]
    exact log_call o2 rfl a2 n2 rfl
  unfold opening opened
  rw [log_let, e0, l0]
  simp only [next_ok, List.cons_append, List.nil_append]
  rw [log_let, e1, l1]
  simp only [next_ok, List.nil_append]
  rw [hs, log_let, e2, l2]
  subst hs
  rfl

/-- From the body to the function. -/
theorem rank_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} (Q X : Val α) :
    runLog (rankCtx fm O) Src.rank [Q, X] = logStmts (rankCtx fm O) ordered [("ctx", .val X), ("req", .val Q)] := by
  have shape : ∃ n ps rt, Src.rank = .fn n ps rt (.blk ordered) ∧ safe (.blk ordered) = true ∧
      ScoringInputs.frame ps [Q, X] = some [("req", .val Q), ("ctx", .val X)] := ⟨_, _, _, rfl, by decide +kernel, rfl⟩
  obtain ⟨n, ps, rt, e0, e1, e2⟩ := shape
  rw [e0]
  simp only [runLog, e1, e2, reduceIte]
  rfl

theorem known {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) :
    Known fm O k v.config (wants q k) q.enc (paramsO (resolved O v q)) D q.core.candidates m := by
  cases m with
  | ok vm => exact facts h a
  | panic => exact a
  | stuck _ => exact a

/-! ## 4. Without DPP -/

/-- The fourth statement calls nothing. -/
theorem skip_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)} (Q P : Val α)
    (w : Bool) (off : usesDpp v q k = false) :
    log (rankCtx fm O) (part 3 (items Src.rank)) (start Q P (ctxFields v D) w (dppOn k q.core.topic)) = [] := by
  have shape : ∃ p x z, part 3 (items Src.rank) = .ite (.letc p x) (.blk branch) z ∧ sites (.letc p x) = [] ∧ sites z = [] ∧
      eval (rankCtx fm O) (.letc p x) (start Q P (ctxFields v D) w (dppOn k q.core.topic)) =
        .ok (.bool false) (start Q P (ctxFields v D) w (dppOn k q.core.topic)) := by
    refine ⟨_, _, _, rfl, by decide +kernel, by decide +kernel, ?_⟩
    unfold usesDpp at off
    generalize dppOn k q.core.topic = on at *
    obtain ⟨dp, sid, cf⟩ := v
    cases dp with
    | none => cases on <;> simp [sir, start, ctxFields, Server.enc, optV]
    | some d =>
      simp at off
      subst off
      simp [sir, start, ctxFields, Server.enc, optV]
  obtain ⟨p, x, z, e, h1, h2, e1⟩ := shape
  generalize start Q P (ctxFields v D) w (dppOn k q.core.topic) = s at *
  rw [e]
  show log (rankCtx fm O) (.letc p x) s ++ next (eval (rankCtx fm O) (.letc p x) s) (fun y s' => next (ScoringInputs.asBool y s') fun y s' =>
    if y then (log (rankCtx fm O) (.blk branch) s').map (Entry.under .yes) else (log (rankCtx fm O) z (s'.drop (s'.length - s.length))).map (Entry.under .no)) = []
  rw [silent h1, e1]
  show (log (rankCtx fm O) z (s.drop (s.length - s.length))).map (Entry.under .no) = []
  rw [silent h2]
  rfl

/-- The last two statements. -/
theorem end_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {Q V : Val α} {s : ScoringInputs.Env α} (hq : ScoringInputs.look "req" s = some (.val Q))
    (hn : ScoringInputs.look "ranked_candidates" s = none) (l : List (Option α)) :
    logStmts (rankCtx fm O) (after 9 (items Src.rank)) (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val V) :: s) =
      [callOf "ranked_candidates" [Q, .list ((filled fm l).map .flt), V]] := by
  have e : after 9 (items Src.rank) = .cons (.letS (.var "served") .nil (rhs (part 9 (items Src.rank))) .nil)
    (.cons (.call (.path "Ok") (.cons (.call (.var "ranked_candidates") rowsArgs) .nil)) .nil) := rfl
  generalize hs : (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val V) :: s : ScoringInputs.Env α) = s1
  have e1 : eval (rankCtx fm O) (rhs (part 9 (items Src.rank))) s1 = .ok (.list ((filled fm l).map .flt)) s1 := by
    have x : ScoringInputs.look "served_pre_dpp" s1 = some (.val (.list (l.map (optV .flt)))) := by subst hs; rfl
    simp [rhs, part, items, Src.rank, sir, x]
    generalize hf : ScoringInputs.enclose _ _ = f
    rw [fill_run fm l (f := f)]
    · simp [sir]
    · intro y; subst hf; cases y <;> simp [ScoringInputs.enclose, sir, optV, rankCtx]
  rw [e, log_let, e1, silent (e := rhs (part 9 (items Src.rank))) (by decide +kernel)]
  simp only [next_ok, List.nil_append]
  rw [log_last (a := .call (.path "Ok") (.cons (.call (.var "ranked_candidates") rowsArgs) .nil)) rfl, log_ok]
  subst hs
  exact rows_log (by simp [ScoringInputs.look, hq]) rfl rfl (by simp [ScoringInputs.look, hn])

/-- What `rank` calls after the critic without DPP. -/
def plainLast {α : Type} [Arith α] (fm : FloatModel α) (q : Call α) (vm : Option (VmOut α)) (c : List (Option α)) : List (Entry α) :=
  [callOf "ranked_candidates" [q.enc, .list ((filled fm c).map .flt), modelV vm]]

/-- `flow` for one request to one server. -/
def stageLog {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) (k : Option (Switches α))
    (m : Ans (Option (VmOut α))) (last : Option (VmOut α) → List (Option α) → List (Entry α)) : List (Entry α) :=
  flow fm O k q.core.candidates q.enc (paramsO (resolved O v q)) D v.config (wants q k) m last

theorem plain_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) (off : usesDpp v q k = false) :
    runLog (rankCtx fm O) Src.rank [q.enc, v.enc D] = opened O v q ++ stageLog fm O v q D k m (plainLast fm q) := by
  have cfg : eval (rankCtx fm O) (.field (.var "ctx") "config") (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) =
      .ok (if v.config then .some configV else .none) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) := by
    simp [start, ctxFields, Server.enc, sir]
  rw [rank_log]
  unfold ordered
  rw [opening_log h, log_other (rankCtx fm O) (a := part 3 (items Src.rank)) rfl, skip_log _ _ _ off, skip_run _ _ _ off]
  simp only [next_ok, List.nil_append]
  rw [shared_log (known h a) cfg rfl rfl rfl rfl rfl rfl (by simp [called, start, ScoringInputs.look])]
  have last : (fun (vm : Option (VmOut α)) c => logStmts (rankCtx fm O) (after 9 (items Src.rank)) (("served_pre_dpp", .val (slotsV c)) ::
      ("value_model", .val (modelV vm)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic))) = plainLast fm q :=
    funext fun _ => funext fun c => end_log rfl rfl c
  rw [last]
  rfl

/-! ## 5. With DPP -/

/-- The calls between the choice of the path and the blocking task, in the order of the text. None of them is a stage. -/
def setup : List Site := [⟨[.yes, .yes], "tracing::error!"⟩, ⟨[.yes, .arm], "apply_dpp_overrides"⟩, ⟨[.yes, .arm], "dpp_model::window_history"⟩,
  ⟨[.yes, .arm], "HashMap::new"⟩]
theorem setup_is : (sites (part 0 branch) ++ (sites (part 2 branch) ++ sites (rhs (part 3 branch)))).map (Site.under .yes) = setup := by decide +kernel

/-- A call in the blocking task of the DPP path. -/
def inTask {α : Type} (c : Entry α) : Entry α := (c.under .task).under .yes

/-- What `rank` calls after the critic with DPP. -/
def dppLast {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (k : Option (Switches α)) (d : DppCfg α)
    (vm : Option (VmOut α)) (c : List (Option α)) : List (Entry α) :=
  callOf "EmbeddingMemo::default" [] ::
  callOf "dpp_model::rank_with_memo" [q.enc, slotsV c, dppV (tuned fm d k q.dpp) v.sid, .map (codesOf fm O v.sid (tuned fm d k q.dpp).window),
    .ctor "EmbeddingMemo" []] ::
  onward (O.diversify (tuned fm d k q.dpp) (codesOf fm O v.sid (tuned fm d k q.dpp).window) c) fun s =>
  [callOf "ranked_candidates" [q.enc, .list (s.map .flt), modelV vm]]

/-- The last three statements of the task. -/
theorem task_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {Q V : Val α} {d : DppCfg α} {sid : Bool} {codes : List (Val α × Val α)}
    {s : ScoringInputs.Env α}
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hd : ScoringInputs.look "dpp" s = some (.val (dppV d sid)))
    (hc : ScoringInputs.look "history_l1" s = some (.val (.map codes))) (hn : ∀ g ∈ called, ScoringInputs.look g s = none) (l : List (Option α)) :
    logStmts (rankCtx fm O) (after 5 task) (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val V) :: s) =
      callOf "EmbeddingMemo::default" [] :: callOf "dpp_model::rank_with_memo" [Q, slotsV l, dppV d sid, .map codes, .ctor "EmbeddingMemo" []] ::
      onward (O.diversify d codes l) fun x => [callOf "ranked_candidates" [Q, .list (x.map .flt), V]] := by
  have e : after 5 task = .cons (.letS (.bindMut "memo") .nil (.call (.var "EmbeddingMemo::default") .nil) .nil)
    (.cons (.letS (.var "served") .nil (.call (.var "dpp_model::rank_with_memo") memoArgs) .nil) (.cons (.call (.var "ranked_candidates") rowsArgs) .nil)) := rfl
  have o1 : Ordinary "EmbeddingMemo::default" := ordinary_called _ (by simp [called])
  have o2 : Ordinary "dpp_model::rank_with_memo" := ordinary_called _ (by simp [called])
  have n1 := hn "EmbeddingMemo::default" (by simp [called])
  have n2 := hn "dpp_model::rank_with_memo" (by simp [called])
  have n3 := hn "ranked_candidates" (by simp [called])
  generalize hs : (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val V) :: s : ScoringInputs.Env α) = s0
  have m0 : ScoringInputs.look "EmbeddingMemo::default" s0 = none := by subst hs; simp [ScoringInputs.look, n1]
  have me : eval (rankCtx fm O) (.call (.var "EmbeddingMemo::default") .nil) s0 = .ok (.ctor "EmbeddingMemo" []) s0 := by
    rw [eval_call (as := .nil) (s := s0) (s' := s0) (as' := []) (vs := []) o1 rfl m0 rfl]
    exact item_ok rfl rfl rfl
  have ml : log (rankCtx fm O) (.call (.var "EmbeddingMemo::default") .nil) s0 = [callOf "EmbeddingMemo::default" []] :=
    log_call (as := .nil) (s := s0) (s' := s0) (as' := []) (vs := []) o1 rfl rfl m0 rfl
  rw [e, log_mut, me, ml]
  simp only [next_ok, List.cons_append, List.nil_append]
  subst hs
  generalize hs : (("memo", .val (.ctor "EmbeddingMemo" [])) :: ("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val V) :: s : ScoringInputs.Env α) = s1
  have a : args (rankCtx fm O) memoArgs s1 =
      .ok [.val Q, .val (slotsV l), .val (dppV d sid), .val (.map codes), .val (.ctor "EmbeddingMemo" [])] s1 := by
    subst hs
    exact memo_args (by simp [ScoringInputs.look, hq]) rfl (by simp [ScoringInputs.look, hd]) (by simp [ScoringInputs.look, hc]) rfl
  have m1 : ScoringInputs.look "dpp_model::rank_with_memo" s1 = none := by subst hs; simp [ScoringInputs.look, n2]
  have b : assoc "dpp_model::rank_with_memo" (rankCtx fm O).fns = some (diversifyFn O) := rfl
  have run : diversifyFn O [Q, slotsV l, dppV d sid, .map codes, .ctor "EmbeddingMemo" []] = match O.diversify d codes l with
      | .ok l => .ok (.list (l.map .flt), [none, none, none, none, some (.ctor "EmbeddingMemo" [])]) | .panic => .panic | .stuck w => .stuck w := by
    simp only [diversifyFn, cfg_enc, slots_of]
    cases O.diversify d codes l <;> rfl
  rw [log_let, log_call (vs := [Q, slotsV l, dppV d sid, .map codes, .ctor "EmbeddingMemo" []]) o2 rfl a m1 rfl,
    eval_call (vs := [Q, slotsV l, dppV d sid, .map codes, .ctor "EmbeddingMemo" []]) o2 a m1 rfl]
  cases x : O.diversify d codes l with
  | panic => rw [x] at run; rw [item_panic b run]; rfl
  | stuck w => rw [x] at run; rw [item_stuck b run]; rfl
  | ok y =>
    rw [x] at run
    have w : writeBack (dests memoArgs) [none, none, none, none, some (.ctor "EmbeddingMemo" [])] s1 = some s1 := by subst hs; rfl
    rw [item_ok b run w]
    simp only [next_ok, onward_ok, List.cons_append, List.nil_append]
    rw [log_last (a := .call (.var "ranked_candidates") rowsArgs) rfl]
    have r : log (rankCtx fm O) (.call (.var "ranked_candidates") rowsArgs) (("served", .val (.list (y.map .flt))) :: s1) =
        [callOf "ranked_candidates" [Q, .list (y.map .flt), V]] := by
      subst hs
      exact rows_log (by simp [ScoringInputs.look, hq]) rfl rfl (by simp [ScoringInputs.look, n3])
    rw [r]

/-- The six statements of the branch, with their values given. -/
theorem branch_steps {F : Type} {G : Ctx F} {a0 x2 x3 x4 x5 : Rs} {s : ScoringInputs.Env F} {u u2 V V' H C : Val F} (n0 : isLet a0 = false)
    (n2 : isLet x2 = false) (n5 : isLet x5 = false) (h4 : sites x4 = []) (b0 : eval G a0 s = .ok u s) (b1 : eval G (.var "dpp") s = .ok V s)
    (b2 : eval G x2 (("dpp", .val V) :: s) = .ok u2 (("dpp", .val V') :: s)) (b3 : eval G x3 (("dpp", .val V') :: s) = .ok H (("dpp", .val V') :: s))
    (b4 : eval G x4 (("history_l1", .val H) :: ("dpp", .val V') :: s) = .ok C (("history_l1", .val H) :: ("dpp", .val V') :: s)) :
    logStmts G (.cons a0 (.cons (.letS (.bindMut "dpp") .nil (.var "dpp") .nil) (.cons x2 (.cons (.letS (.var "history_l1") .nil x3 .nil)
      (.cons (.letS (.var "config") .nil x4 .nil) (.cons x5 .nil)))))) s =
    (log G a0 s ++ (log G x2 (("dpp", .val V) :: s) ++ log G x3 (("dpp", .val V') :: s))) ++
      log G x5 (("config", .val C) :: ("history_l1", .val H) :: ("dpp", .val V') :: s) := by
  rw [log_other G n0, b0]
  simp only [next_ok]
  rw [log_mut, b1, silent (e := .var "dpp") rfl]
  simp only [next_ok, List.nil_append]
  rw [log_other G n2, b2]
  simp only [next_ok]
  rw [log_let, b3]
  simp only [next_ok]
  rw [log_let, b4, silent h4]
  simp only [next_ok, List.nil_append]
  rw [log_last n5]
  simp only [List.append_assoc]

/-- The blocking task and the `map_err` after it. -/
theorem spawn_log {F : Type} (G : Ctx F) (b ps c : Rs) (s : ScoringInputs.Env F) :
    log G (.semi (.ret (.mcall (.field (.call (.var "task::spawn_blocking") (.cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil)) "await")
      "map_err" .nil (.cons (.clos ps c) .nil)))) s = if G.dropped then [] else (log G b s).map (Entry.under .task) := by
  generalize hr : Rs.field (.call (.var "task::spawn_blocking") (.cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil)) "await" = r
  have y : log G r s = if G.dropped then [] else (log G b s).map (Entry.under .task) := by subst hr; exact log_task G b s
  have z : (next (eval G r s) fun _ s => logArgs G (.cons (.clos ps c) .nil) s) = [] := next_nil fun _ _ => rfl
  show (if "map_err" = "sort_by" then [] else log G r s ++ next (eval G r s) fun _ s => logArgs G (.cons (.clos ps c) .nil) s) = _
  rw [ite_eq_right (show ¬ "map_err" = "sort_by" by decide), y, z, List.append_nil]

/-- The whole fourth statement when DPP runs. -/
theorem branch_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) (F : ReplyPathProof.Fits fm q) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m)
    {d : DppCfg α} (hd : v.dpp = some d) : ∃ pre : List (Entry α), (pre.map Entry.site).Sublist setup ∧
    log (rankCtx fm O) (part 3 (items Src.rank)) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) =
      pre ++ if O.dropped then [] else (stageLog fm O v q D k m (dppLast fm O v q k d)).map inTask := by
  have shape : ∃ p x z, part 3 (items Src.rank) = .ite (.letc p x) (.blk branch) z ∧ sites (.letc p x) = [] ∧
      eval (rankCtx fm O) (.letc p x) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) =
        .ok (.bool true) (("dpp", .val (dppV d v.sid)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) := by
    refine ⟨_, _, _, rfl, by decide +kernel, ?_⟩
    obtain ⟨dp, sid, cf⟩ := v
    cases hd
    simp [sir, start, ctxFields, Server.enc, optV]
  obtain ⟨p, x, z, e, e0, e1⟩ := shape
  have b0 : eval (rankCtx fm O) (part 0 branch) (("dpp", .val (dppV d v.sid)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) =
      .ok unit (("dpp", .val (dppV d v.sid)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) := by
    obtain ⟨rf, e, -, h2, -⟩ := call_shape q
    rw [e]
    cases i : q.model_id != "dpp" <;> simp [part, branch, items, Src.rank, sir, start, h2, i]
  have b1 : eval (rankCtx fm O) (.var "dpp") (("dpp", .val (dppV d v.sid)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) =
      .ok (dppV d v.sid) (("dpp", .val (dppV d v.sid)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) := by
    simp [eval, ScoringInputs.look]
  have b2 := tune_run (fm := fm) (O := O) h F d v.sid (wants q k) true (ctxFields v D) (dppV d v.sid)
  have b3 := codes_run (fm := fm) (O := O) (tuned fm d k q.dpp) v.sid q.enc
    (s := ("dpp", .val (dppV d v.sid)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) rfl ⟨rfl, rfl⟩
  have b4 : eval (rankCtx fm O) (rhs (part 4 branch)) (("history_l1", .val (.map (codesOf fm O v.sid (tuned fm d k q.dpp).window))) ::
      ("dpp", .val (dppV (tuned fm d k q.dpp) v.sid)) :: ("dpp", .val (dppV d v.sid)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) =
      .ok (if v.config then .some configV else .none) (("history_l1", .val (.map (codesOf fm O v.sid (tuned fm d k q.dpp).window))) ::
      ("dpp", .val (dppV (tuned fm d k q.dpp) v.sid)) :: ("dpp", .val (dppV d v.sid)) :: start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) := by
    simp [rhs, part, branch, items, Src.rank, sir, start, ctxFields, Server.enc]
  have steps := branch_steps (a0 := part 0 branch) (x2 := part 2 branch) (x3 := rhs (part 3 branch)) (x4 := rhs (part 4 branch)) (x5 := part 5 branch)
    rfl rfl rfl (by decide +kernel) b0 b1 b2 b3 b4
  generalize hS : start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true = S at *
  generalize hS2 : (("config", .val (if v.config then .some configV else .none)) :: ("history_l1", .val (.map (codesOf fm O v.sid (tuned fm d k q.dpp).window))) ::
    ("dpp", .val (dppV (tuned fm d k q.dpp) v.sid)) :: ("dpp", .val (dppV d v.sid)) :: S : ScoringInputs.Env α) = S2 at *
  -- the task, if it is run
  have body : log (rankCtx fm O) (.blk task) S2 = stageLog fm O v q D k m (dppLast fm O v q k d) := by
    have q7 : ∀ g ∈ called, ScoringInputs.look g S2 = none := by subst hS2; subst hS; simp [called, start, ScoringInputs.look]
    have q8 : eval (rankCtx fm O) (.var "config") S2 = .ok (if v.config then .some configV else .none) S2 := by subst hS2; simp [eval, ScoringInputs.look]
    show logStmts (rankCtx fm O) (shared (.var "config") (after 5 task)) S2 = _
    rw [shared_log (cx := ctxFields v D) (known h a) q8 rfl (by subst hS2; subst hS; rfl) (by subst hS2; subst hS; rfl) (by subst hS2; subst hS; rfl)
      (by subst hS2; subst hS; rfl) rfl q7]
    have last : (fun (vm : Option (VmOut α)) c => logStmts (rankCtx fm O) (after 5 task) (("served_pre_dpp", .val (slotsV c)) ::
        ("value_model", .val (modelV vm)) :: S2)) = dppLast fm O v q k d :=
      funext fun _ => funext fun c => task_log (by subst hS2; subst hS; rfl) (by subst hS2; rfl) (by subst hS2; rfl) q7 c
    rw [last]
    rfl
  have spawn : log (rankCtx fm O) (part 5 branch) S2 = if O.dropped then [] else (log (rankCtx fm O) (.blk task) S2).map (Entry.under .task) :=
    spawn_log (rankCtx fm O) (.blk task) (.cons (.var "e") .nil) (.call (.var "format!") (.cons (.str "DPP spawn_blocking failed: {e}") .nil)) S2
  generalize ha : log (rankCtx fm O) (part 0 branch) (("dpp", .val (dppV d v.sid)) :: S) = l0 at steps
  generalize hb : log (rankCtx fm O) (part 2 branch) (("dpp", .val (dppV d v.sid)) :: ("dpp", .val (dppV d v.sid)) :: S) = l2 at steps
  generalize hc : log (rankCtx fm O) (rhs (part 3 branch)) (("dpp", .val (dppV (tuned fm d k q.dpp) v.sid)) :: ("dpp", .val (dppV d v.sid)) :: S) = l3 at steps
  refine ⟨(l0 ++ (l2 ++ l3)).map (Entry.under .yes), ?_, ?_⟩
  · have o : ((l0 ++ (l2 ++ l3)).map Entry.site).Sublist (sites (part 0 branch) ++ (sites (part 2 branch) ++ sites (rhs (part 3 branch)))) := by
      subst ha hb hc
      rw [List.map_append, List.map_append]
      exact (log_order _ _ _).append ((log_order _ _ _).append (log_order _ _ _))
    rw [under_sites, ← setup_is]
    exact o.map _
  · rw [e]
    show log (rankCtx fm O) (.letc p x) S ++ next (eval (rankCtx fm O) (.letc p x) S) (fun y s' => next (ScoringInputs.asBool y s') fun y s' =>
      if y then (logStmts (rankCtx fm O) branch s').map (Entry.under .yes) else (log (rankCtx fm O) z (s'.drop (s'.length - S.length))).map (Entry.under .no)) = _
    rw [silent e0, e1]
    show (logStmts (rankCtx fm O) branch (("dpp", .val (dppV d v.sid)) :: S)).map (Entry.under .yes) = _
    refine (congrArg (List.map (Entry.under .yes)) steps).trans ?_
    rw [List.map_append, spawn, body]
    refine congrArg (List.map (Entry.under .yes) (l0 ++ (l2 ++ l3)) ++ ·) ?_
    cases O.dropped with
    | true => rfl
    | false => exact List.map_map

theorem dpp_log {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) {d : DppCfg α} (hd : v.dpp = some d)
    (on : dppOn k q.core.topic = true) (F : ReplyPathProof.Fits fm q) : ∃ pre : List (Entry α), (pre.map Entry.site).Sublist setup ∧
    runLog (rankCtx fm O) Src.rank [q.enc, v.enc D] =
      opened O v q ++ (pre ++ if O.dropped then [] else (stageLog fm O v q D k m (dppLast fm O v q k d)).map inTask) := by
  obtain ⟨pre, o, e⟩ := branch_log h F a hd
  refine ⟨pre, o, ?_⟩
  have work : ∃ r, Works fm O v q D k (tuned fm d k q.dpp) r := by
    cases m with
    | ok vm => exact ⟨_, works_diverse h a _⟩
    | panic => exact ⟨_, works_panic a _⟩
    | stuck _ => exact False.elim a
  obtain ⟨r, work⟩ := work
  rw [rank_log]
  unfold ordered
  rw [opening_log h, on, log_other (rankCtx fm O) (a := part 3 (items Src.rank)) rfl, e, branch_run h F hd work]
  refine congrArg (opened O v q ++ ·) (append_empty ?_)
  cases settled O.dropped r <;> rfl

/-! ## 6. The places that a run comes to -/

/-- The calls that both paths make before they part again. -/
def firstFive : List String := ["value_model::compute", "served_pre_dpp_scores", "negativity_demotion::apply", "content_dedup::apply", "critic::apply"]

/-- Places with nothing around them. -/
def atTop (l : List String) : List Site := l.map fun g => ⟨[], g⟩
/-- The same places inside the blocking task of the DPP path. -/
def inBlocking (l : List Site) : List Site := (l.map (Site.under .task)).map (Site.under .yes)

/-- The four parts of the text: before the paths part, `setup`, the task, and the path without DPP. -/
def headSites : List Site := atTop ["resolve_params", "dpp_enabled"]
def plainSites : List Site := atTop firstFive ++ atTop ["ranked_candidates"]
def taskSites : List Site := inBlocking (atTop firstFive ++ atTop ["EmbeddingMemo::default", "dpp_model::rank_with_memo", "ranked_candidates"])

section
variable {F : Type}

theorem after_call {x : Entry F} {l : List (Entry F)} {L : List Site} (h : l.map Entry.site <+: L) : (x :: l).map Entry.site <+: x.site :: L := by
  obtain ⟨t, e⟩ := h
  exact ⟨t, congrArg (x.site :: ·) e⟩
theorem after_step {β : Type} {r : Ans β} {f : β → List (Entry F)} {L : List Site} (h : ∀ a, (f a).map Entry.site <+: L) :
    (onward r f).map Entry.site <+: L := by
  cases r with
  | ok a => exact h a
  | panic => exact List.nil_prefix
  | stuck _ => exact List.nil_prefix

theorem task_sites (l : List (Entry F)) : (l.map inTask).map Entry.site = inBlocking (l.map Entry.site) := by
  induction l with
  | nil => rfl
  | cons c t ih => exact congrArg ((inTask c).site :: ·) ih
end

/-- **A run never leaves this order.** It may stop early, at a panic. -/
theorem flow_prefix {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {D : Val α} {k : Option (Switches α)} {cs : List (Sent α)} {Q P : Val α}
    {cf w : Bool} {m : Ans (Option (VmOut α))} {last : Option (VmOut α) → List (Option α) → List (Entry α)} {L : List Site}
    (h : ∀ vm c, (last vm c).map Entry.site <+: L) : (flow fm O k cs Q P D cf w m last).map Entry.site <+: atTop firstFive ++ L := by
  show (flow fm O k cs Q P D cf w m last).map Entry.site <+: (⟨[], "value_model::compute"⟩ : Site) :: ⟨[], "served_pre_dpp_scores"⟩ ::
    ⟨[], "negativity_demotion::apply"⟩ :: ⟨[], "content_dedup::apply"⟩ :: ⟨[], "critic::apply"⟩ :: L
  unfold flow
  exact after_call (after_step fun vm => after_call (after_call (after_step fun _ => after_call (after_step fun _ => after_call (after_step fun c => h vm c)))))

/-- **If the scores get through, every stage was called, once and in order.** `closing` is the last step of `inOrder`. -/
theorem flow_sites {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {D : Val α} {k : Option (Switches α)} {cs : List (Sent α)} {Q P : Val α} {cf w : Bool}
    {m : Ans (Option (VmOut α))} {closing : List (Option α) → Ans (List α)}
    {rows : List (OutcomeProof.Row α)} (e : inOrder fm O k cs m closing = .ok rows) (last : Option (VmOut α) → List (Option α) → List (Entry α)) :
    ∃ vm c s, closing c = .ok s ∧
      (flow fm O k cs Q P D cf w m last).map Entry.site = atTop firstFive ++ (last vm c).map Entry.site := by
  unfold inOrder at e
  cases m with
  | panic => simp [followed] at e
  | stuck _ => simp [followed] at e
  | ok vm =>
    simp only [followed] at e
    cases h1 : demoted O k (before vm cs) with
    | panic => simp [h1] at e
    | stuck _ => simp [h1] at e
    | ok a =>
      simp only [h1] at e
      cases h2 : deduped O k a with
      | panic => simp [h2] at e
      | stuck _ => simp [h2] at e
      | ok b =>
        simp only [h2] at e
        cases h3 : criticised fm O k b with
        | panic => simp [h3] at e
        | stuck _ => simp [h3] at e
        | ok c =>
          simp only [h3] at e
          cases h4 : closing c with
          | panic => simp [h4] at e
          | stuck _ => simp [h4] at e
          | ok s =>
            refine ⟨vm, c, s, h4, ?_⟩
            simp only [flow, onward_ok, h1, h2, h3]
            rfl

/-- What `rank` returns if it returns rows. -/
theorem told_rows {α : Type} [Arith α] {r : Ans (List (OutcomeProof.Row α))} {x : Val α × List (Option (Val α))} (e : told r = .ok x) : ∃ l, r = .ok l := by
  cases r with
  | ok l => exact ⟨l, rfl⟩
  | panic => simp [told] at e
  | stuck _ => simp [told] at e
theorem settled_live {α : Type} [Arith α] {z : Bool} {r : Ans (List (OutcomeProof.Row α))} {vs : List (Val α)} {o : List (Option (Val α))}
    (e : settled z r = .ok (.ctor "Ok" vs, o)) : z = false := by
  cases z with
  | false => rfl
  | true =>
    have x := (settled_error true r (.inl rfl)).symm.trans e
    simp at x

/-- The places of a run without DPP. All of them, if it gives rows. -/
theorem plain_places {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) (off : usesDpp v q k = false) :
    (runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site <+: headSites ++ plainSites ∧
    ∀ rows o, rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" rows, o) →
      (runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site = headSites ++ plainSites := by
  rw [plain_log h a off, List.map_append]
  constructor
  · show headSites ++ _ <+: headSites ++ _
    exact (List.prefix_append_right_inj _).2 (flow_prefix (L := atTop ["ranked_candidates"]) fun _ _ => ⟨[], rfl⟩)
  · intro rows o e
    rw [plain_order fm O v q D h a off] at e
    obtain ⟨l, e⟩ := told_rows e
    have e : inOrder fm O k q.core.candidates m (fun c => .ok (filled fm c)) = .ok l := e
    obtain ⟨vm, c, s, -, n⟩ := flow_sites (Q := q.enc) (P := paramsO (resolved O v q)) (D := D) (cf := v.config) (w := wants q k) e (plainLast fm q)
    exact congrArg (headSites ++ ·) n

/-- The places of a run with DPP: the start, some of `setup`, and then the task. All of the task, if the run gives rows. -/
theorem dpp_places {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) {d : DppCfg α} (hd : v.dpp = some d)
    (on : dppOn k q.core.topic = true) (F : ReplyPathProof.Fits fm q) : ∃ pre rest : List Site,
    (runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site = headSites ++ (pre ++ rest) ∧ pre.Sublist setup ∧ rest <+: taskSites ∧
    ∀ rows o, rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" rows, o) → rest = taskSites := by
  obtain ⟨pre, sub, e⟩ := dpp_log h a hd on F
  refine ⟨pre.map Entry.site, (if O.dropped then [] else (stageLog fm O v q D k m (dppLast fm O v q k d)).map inTask).map Entry.site, ?_, sub, ?_, ?_⟩
  · rw [e, List.map_append, List.map_append]
    rfl
  · cases O.dropped with
    | true => exact List.nil_prefix
    | false =>
      show ((stageLog fm O v q D k m (dppLast fm O v q k d)).map inTask).map Entry.site <+: taskSites
      rw [task_sites]
      have p : ∀ vm c, (dppLast fm O v q k d vm c).map Entry.site <+: atTop ["EmbeddingMemo::default", "dpp_model::rank_with_memo", "ranked_candidates"] := by
        intro vm c
        show _ <+: (⟨[], "EmbeddingMemo::default"⟩ : Site) :: ⟨[], "dpp_model::rank_with_memo"⟩ :: [⟨[], "ranked_candidates"⟩]
        unfold dppLast
        exact after_call (after_call (after_step fun _ => ⟨[], rfl⟩))
      exact ((flow_prefix p).map (Site.under .task)).map (Site.under .yes)
  · intro rows o r
    rw [dpp_order fm O v q D h a hd on F] at r
    have z := settled_live r
    obtain ⟨l, r⟩ := settled_rows r
    have r : inOrder fm O k q.core.candidates m (fun c => O.diversify (tuned fm d k q.dpp) (codesOf fm O v.sid (tuned fm d k q.dpp).window) c) = .ok l := r
    obtain ⟨vm, c, s, g, n⟩ :=
      flow_sites (Q := q.enc) (P := paramsO (resolved O v q)) (D := D) (cf := v.config) (w := wants q k) r (dppLast fm O v q k d)
    have g : O.diversify (tuned fm d k q.dpp) (codesOf fm O v.sid (tuned fm d k q.dpp).window) c = .ok s := g
    have t : (dppLast fm O v q k d vm c).map Entry.site = atTop ["EmbeddingMemo::default", "dpp_model::rank_with_memo", "ranked_candidates"] := by
      unfold dppLast
      rw [g]
      rfl
    simp only [z, Bool.false_eq_true, reduceIte]
    rw [task_sites]
    exact congrArg inBlocking (n.trans (congrArg (atTop firstFive ++ ·) t))

/-! ## 7. The stages among them -/

/-- The names of the stages in a list of places. -/
def stagesIn (l : List Site) : List String := (l.map Site.name).filter stages.contains

theorem stages_append (l l' : List Site) : stagesIn (l ++ l') = stagesIn l ++ stagesIn l' := by simp only [stagesIn, List.map_append, List.filter_append]
theorem stages_prefix {l l' : List Site} (h : l <+: l') : stagesIn l <+: stagesIn l' := (h.map Site.name).filter _
/-- Nothing that prepares DPP is a stage. -/
theorem setup_stages {l : List Site} (h : l.Sublist setup) : stagesIn l = [] := by
  have z : stagesIn setup = [] := by decide +kernel
  have s : (stagesIn l).Sublist (stagesIn setup) := (h.map Site.name).filter _
  rw [z] at s
  exact List.sublist_nil.1 s

end RankSitesProof
