import ReplyPathProof.Model

/-! The small functions of `scoring/mod.rs`, and the switches of the three stages after the value model, run from their texts. -/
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

attribute [sir] names coreFields resolveCtx settingsCtx

/-! ## The switches -/

/-- The parameters that `rank` and the entries of the stages read. -/
structure Switches (α : Type) where
  compute : Bool
  dpp : Bool
  topic_dpp : Bool
  theta : α
  max_rank : Nat
  greedy : Bool
  window : Nat
  half : α
  lambda : α
  demotion : Bool
  demotion_multiplier : α
  demotion_ratio : α
  demotion_likes : Nat
  demotion_link : α
  demotion_size : Nat
  demotion_both : Bool
  dedup : Bool
  md5 : Bool
  critic : α
  critic_top : Nat

/-- The table has them, each with its declared type. -/
structure Has (t : List (String × Val α)) (k : Switches α) : Prop where
  compute : assoc "ComputeValueModel" t = some (.bool k.compute)
  dpp : assoc "DppEnabled" t = some (.bool k.dpp)
  topic_dpp : assoc "TopicDppEnabled" t = some (.bool k.topic_dpp)
  theta : assoc "DppTheta" t = some (.flt k.theta)
  max_rank : assoc "DppMaxSelectedRank" t = some (u32V k.max_rank)
  greedy : assoc "DppGreedyOrder" t = some (.bool k.greedy)
  window : assoc "DppWindow" t = some (u32V k.window)
  half : assoc "DppWindowHalfDistance" t = some (.flt k.half)
  lambda : assoc "DppWindowSidLambda" t = some (.flt k.lambda)
  demotion : assoc "NegativityDemotionEnabled" t = some (.bool k.demotion)
  demotion_multiplier : assoc "NegativityDemotionMultiplier" t = some (.flt k.demotion_multiplier)
  demotion_ratio : assoc "NegativityDemotionRepostLikeRatio" t = some (.flt k.demotion_ratio)
  demotion_likes : assoc "NegativityDemotionMinLikes" t = some (u32V k.demotion_likes)
  demotion_link : assoc "NegativityDemotionOpenLinkRatio" t = some (.flt k.demotion_link)
  demotion_size : assoc "NegativityDemotionReferenceSize" t = some (u32V k.demotion_size)
  demotion_both : assoc "NegativityDemotionRequireBoth" t = some (.bool k.demotion_both)
  dedup : assoc "ContentDedupEnabled" t = some (.bool k.dedup)
  md5 : assoc "ContentDedupUseMd5" t = some (.bool k.md5)
  critic : assoc "CriticWeight" t = some (.flt k.critic)
  critic_top : assoc "CriticPoolTopK" t = some (u32V k.critic_top)
  /-- Two values are cast to `usize`. -/
  small : k.max_rank < 2 ^ 32 ∧ k.window < 2 ^ 32 ∧ k.critic_top < 2 ^ 32 ∧ k.demotion_size < 2 ^ 32

/-- `Option<&Params>`. -/
def paramsO (t : Option (List (String × Val α))) : Val α := optV paramsV t

theorem wrap_u32 (n : Nat) (h : n < 2 ^ 32) : Bridge.wrap .usize (n : Int) = n := by
  simp only [Bridge.wrap, Bridge.IntTy.lo, Bridge.IntTy.hi]; omega

/-! ## `resolve_params` and `dpp_enabled` -/

/-- The parameters of a call: none without a config, those of the viewer if one was sent, and else the anonymous ones. -/
def resolved (O : Outside α) (v : Server α) (q : Call α) : Option (List (String × Val α)) :=
  if v.config then some (match q.core.viewer with
    | some now => O.resolve (.struct "ViewerContext" [("now_ms", i64V now)])
    | none => O.anonymous) else none

theorem resolve_run (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) :
    resolveFn fm O [q.enc, if v.config then .some configV else .none] = .ok (paramsO (resolved O v q), [none, none]) := by
  obtain ⟨d, s, c⟩ := v
  obtain ⟨⟨id, viewer, f, tp, a, b, cs⟩, mid, comp, dpp⟩ := q
  cases c <;> cases viewer <;>
    simp [resolveFn, sir, Src.resolveParams, Call.enc, reqV, optV, resolved, paramsO, configV, paramsV]

/-- DPP is on without parameters. With them it has a switch, and one more for a topic request. -/
def dppOn (k : Option (Switches α)) (topic : Bool) : Bool := match k with
  | none => true
  | some k => k.dpp && (!topic || k.topic_dpp)

/-- Parameters are there exactly if there is a config, and the table has them. -/
def Holding (t : Option (List (String × Val α))) (k : Option (Switches α)) : Prop :=
  match t, k with
  | none, none => True
  | some t, some k => Has t k
  | _, _ => False

theorem enabled_run (fm : FloatModel α) (q : Call α) {t : Option (List (String × Val α))} {k : Option (Switches α)} (h : Holding t k) :
    enabledFn fm [q.enc, paramsO t] = .ok (.bool (dppOn k q.core.topic), [none, none]) := by
  obtain ⟨⟨id, viewer, f, tp, a, b, cs⟩, mid, comp, dpp⟩ := q
  match t, k, h with
  | none, none, _ => simp [enabledFn, sir, Src.dppEnabled, Call.enc, reqV, optV, paramsO, dppOn]
  | some t, some k, h =>
    have hd := h.dpp
    have hx := h.topic_dpp
    simp only [dppOn]
    generalize k.dpp = d at hd ⊢
    generalize k.topic_dpp = x at hx ⊢
    cases d <;> cases x <;> cases tp <;> simp [enabledFn, sir, Src.dppEnabled, Call.enc, reqV, optV, paramsO, paramsV, hd, hx, ScoringInputs.enclose, boolV]

theorem rules_run (fm : FloatModel α) : rulesFn fm [configV] = .ok (.ctor "AuthorRules" [], [none]) := by
  simp [rulesFn, sir, Src.authorRules, configV]

/-! ## `apply_dpp_overrides` -/

/-- A zero in the request keeps the server's setting. -/
def applied (fm : FloatModel α) (c : DppCfg α) (o : Overrides α) : DppCfg α := { c with
  theta := if fm.eq o.theta (fm.lit 0 1) then c.theta else o.theta
  max_rank := if o.max_rank = 0 then c.max_rank else o.max_rank
  top_k := if o.top_k = 0 then c.top_k else o.top_k }

theorem overrides_run (fm : FloatModel α) (c : DppCfg α) (o : Overrides α) (h : o.max_rank < 2 ^ 32 ∧ o.top_k < 2 ^ 32) :
    overridesFn fm [c.enc, o.enc] = .ok (unit, [some (applied fm c o).enc, none]) := by
  obtain ⟨th, m, k⟩ := o
  obtain ⟨k0, th0, m0, d, g, w⟩ := c
  have h1 := wrap_u32 m h.1
  have h2 := wrap_u32 k h.2
  simp only [applied]
  cases e : fm.eq th (fm.lit 0 1) <;> by_cases a : m = 0 <;> by_cases b : k = 0 <;>
    simp [overridesFn, sir, Src.dppOverrides, Overrides.enc, DppCfg.enc, usz, u32V, e, a, b, h1, h2]

/-! ## The entries of the three later stages -/

/-- Negativity demotion runs only with parameters and with its switch on. -/
def demoted (O : Outside α) (k : Option (Switches α)) (l : List (Option α)) : Ans (List (Option α)) := match k with
  | some k => if k.demotion then O.demote l else .ok l
  | none => .ok l
/-- So does content dedup. -/
def deduped (O : Outside α) (k : Option (Switches α)) (l : List (Option α)) : Ans (List (Option α)) := match k with
  | some k => if k.dedup then O.dedup l else .ok l
  | none => .ok l
/-- The critic also needs a weight that is finite and not zero, a pool, and a post. -/
def criticised (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (l : List (Option α)) : Ans (List (Option α)) := match k with
  | some k => if !fm.finite k.critic || fm.eq k.critic (fm.lit 0 1) || k.critic_top == 0 || l.isEmpty then .ok l else O.critic l
  | none => .ok l

omit [Arith α] in
theorem on_slots (f : List (Option α) → Ans (List (Option α))) (a b : Val α) (l : List (Option α)) : onScores 2 f [a, b, slotsV l] =
    match f l with | .ok l => .ok (unit, [none, none, some (slotsV l)]) | .panic => .panic | .stuck w => .stuck w := by
  show (match f (slotsOf (slotsV l)) with | .ok l => _ | .panic => _ | .stuck w => _) = _
  rw [slots_of]; rfl
omit [Arith α] in
theorem empty_slots (G : Ctx α) (l : List (Option α)) (s : ScoringInputs.Env α) : M.isEmpty G (slotsV l) [] s = .ok (.bool l.isEmpty) s := by
  cases l <;> rfl

theorem demotion_run (fm : FloatModel α) (O : Outside α) (q : Val α) {t : Option (List (String × Val α))} {k : Option (Switches α)} (h : Holding t k)
    (l : List (Option α)) : demotionFn fm O [q, paramsO t, slotsV l] = onScores 2 (demoted O k) [q, paramsO t, slotsV l] := by
  rw [on_slots]
  match t, k, h with
  | none, none, _ => simp [demotionFn, sir, Src.demotionApply, onScores, paramsO, optV, demoted]
  | some t, some k, h =>
    have hd := h.demotion
    simp only [demoted]
    generalize k.demotion = d at hd ⊢
    cases d <;> simp [demotionFn, demotionParamsFn, sir, Src.demotionApply, Src.demotionParams, on_slots, paramsO, optV, paramsV, ScoringInputs.enclose, hd,
      h.demotion_multiplier, h.demotion_ratio, h.demotion_likes, h.demotion_link, h.demotion_size, h.demotion_both, u32V]
    all_goals cases O.demote l <;> simp [sir]

theorem dedup_run (fm : FloatModel α) (O : Outside α) (q : Val α) {t : Option (List (String × Val α))} {k : Option (Switches α)} (h : Holding t k)
    (l : List (Option α)) : dedupFn fm O [q, paramsO t, slotsV l] = onScores 2 (deduped O k) [q, paramsO t, slotsV l] := by
  rw [on_slots]
  match t, k, h with
  | none, none, _ => simp [dedupFn, sir, Src.dedupApply, onScores, paramsO, optV, deduped]
  | some t, some k, h =>
    have hd := h.dedup
    simp only [deduped]
    generalize k.dedup = d at hd ⊢
    cases d <;> simp [dedupFn, sir, Src.dedupApply, on_slots, paramsO, optV, paramsV, hd, h.md5]
    all_goals cases O.dedup l <;> simp [sir]

theorem critic_run (fm : FloatModel α) (O : Outside α) (q : Val α) {t : Option (List (String × Val α))} {k : Option (Switches α)} (h : Holding t k)
    (l : List (Option α)) : criticFn fm O [q, paramsO t, slotsV l] = onScores 2 (criticised fm O k) [q, paramsO t, slotsV l] := by
  rw [on_slots]
  match t, k, h with
  | none, none, _ => simp [criticFn, sir, Src.criticApply, onScores, paramsO, optV, criticised]
  | some t, some k, h =>
    have w := wrap_u32 _ h.small.2.2.1
    simp only [criticised]
    cases a : fm.finite k.critic <;> cases b : fm.eq k.critic (fm.lit 0 1) <;> by_cases c : k.critic_top = 0 <;> cases d : l.isEmpty <;>
      simp [criticFn, sir, Src.criticApply, on_slots, empty_slots, paramsO, optV, paramsV, h.critic, h.critic_top, u32V, w, a, b, c, d, (by decide : Bridge.wrap .usize 0 = 0)]
    cases O.critic l <;> simp [sir]

end ReplyPathProof
