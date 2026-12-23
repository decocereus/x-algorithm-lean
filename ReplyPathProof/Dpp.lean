import ReplyPathProof.Rank

/-! `rank` with DPP: the settings, the blocking task, and its failure. What DPP itself computes is a parameter. -/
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

/-- The settings of a call. Parameters replace four of them and make the overrides of the request unread. -/
def tuned (fm : FloatModel α) (c : DppCfg α) : Option (Switches α) → Option (Overrides α) → DppCfg α
  | some k, _ => { c with
      theta := k.theta
      max_rank := k.max_rank
      greedy := k.greedy
      window := if k.window = 0 then none else some ⟨k.window, k.half, clampF fm k.lambda (fm.lit 0 1) (fm.lit 10 1)⟩ }
  | none, some o => applied fm c o
  | none, none => c

/-- The semantic codes that are asked for: only with a client, a window and a positive weight. -/
def codesOf (fm : FloatModel α) (O : Outside α) (sid : Bool) (w : Option (Window α)) : List (Val α × Val α) := match sid, w with
  | true, some w => if fm.lt (fm.lit 0 1) w.lambda then O.codes (O.history w.size) else []
  | _, _ => []

/-- The rows with DPP, as the blocking task makes them. -/
def diverse (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (c : DppCfg α) (sid : Bool) (vm : Option (VmOut α)) (cs : List (Sent α)) : Ans (List (Row α)) :=
  match chain fm O k (before vm cs) with
  | .ok l => match O.diversify c (codesOf fm O sid c.window) l with
    | .ok s => reply vm cs s
    | .panic => .panic
    | .stuck w => .stuck w
  | .panic => .panic
  | .stuck w => .stuck w

/-- What `rank` returns after the blocking task. A panic in it, or a task that the runtime gives up, is an `Err` and not a panic. -/
def settled (dropped : Bool) (r : Ans (List (Row α))) : Ans (Val α × List (Option (Val α))) :=
  if dropped then .ok (.ctor "Err" [.ctor "String" []], [none, none]) else match r with
    | .ok r => .ok (.ctor "Ok" [.list (r.map Row.enc)], [none, none])
    | .panic => .ok (.ctor "Err" [.ctor "String" []], [none, none])
    | .stuck w => .stuck w

/-- The numbers of a request and of the parameters fit their types. -/
structure Fits (fm : FloatModel α) (q : Call α) : Prop where
  overrides : ∀ o, q.dpp = some o → o.max_rank < 2 ^ 32 ∧ o.top_k < 2 ^ 32
  /-- `clamp(0.0, 1.0)` does not panic. -/
  unit : fm.le (fm.lit 0 1) (fm.lit 10 1) = true

/-! ### The body of the branch -/

def branch : Rs := match part 3 (items Src.rank) with
  | .ite _ (.blk ss) _ => ss
  | _ => .nil
/-- The closure of the blocking task. -/
def task : Rs := match part 5 branch with
  | .semi (.ret (.mcall (.field (.call _ (.cons (.call _ (.cons (.clos _ (.blk b)) _)) _)) _) _ _ _)) => b
  | _ => .nil

section
variable {fm : FloatModel α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)} {t : Option (List (String × Val α))}

/-- The settings are changed in a copy. -/
theorem tune_run (h : Holding t k) (F : Fits fm q) (d : DppCfg α) (sid w on : Bool) (x : List (String × Val α)) (old : Val α) :
    eval (rankCtx fm O) (part 2 branch) (("dpp", .val (dppV d sid)) :: ("dpp", .val old) :: start q.enc (paramsO t) x w on) =
      .ok unit (("dpp", .val (dppV (tuned fm d k q.dpp) sid)) :: ("dpp", .val old) :: start q.enc (paramsO t) x w on) := by
  obtain ⟨rf, e, -, -, h3⟩ := call_shape q
  have ov := fun o ho => overrides_run fm d o (F.overrides o ho)
  have b0 : assoc "apply_dpp_overrides" (rankCtx fm O).fns = some (overridesFn fm) := rfl
  have c1 : assoc "DppTheta" (rankCtx fm O).consts = some (.ctor "DppTheta" []) := rfl
  have c2 : assoc "DppMaxSelectedRank" (rankCtx fm O).consts = some (.ctor "DppMaxSelectedRank" []) := rfl
  have c3 : assoc "DppGreedyOrder" (rankCtx fm O).consts = some (.ctor "DppGreedyOrder" []) := rfl
  have c4 : assoc "DppWindow" (rankCtx fm O).consts = some (.ctor "DppWindow" []) := rfl
  have c5 : assoc "DppWindowHalfDistance" (rankCtx fm O).consts = some (.ctor "DppWindowHalfDistance" []) := rfl
  have c6 : assoc "DppWindowSidLambda" (rankCtx fm O).consts = some (.ctor "DppWindowSidLambda" []) := rfl
  have fmq : (rankCtx fm O).fm = fm := rfl
  rw [e]
  match t, k, h with
  | none, none, _ =>
    cases ho : q.dpp with
    | none => rw [ho] at h3; simp [part, branch, items, Src.rank, sir, start, paramsO, optV, h3, tuned]
    | some o =>
      rw [ho] at h3
      have ov := ov o ho
      simp [part, branch, items, Src.rank, sir, start, paramsO, optV, h3, tuned, dppV, b0, ov]
  | some t, some k, h =>
    have w1 := wrap_u32 _ h.small.1
    have w2 := wrap_u32 _ h.small.2.1
    by_cases z : k.window = 0
    · simp [part, branch, items, Src.rank, sir, start, paramsO, optV, paramsV, h3, tuned, dppV, DppCfg.enc, c1, c2, c3, c4, h.theta, h.max_rank, h.greedy, h.window,
        u32V, w1, z]
    · have z' : ¬ (0 : Int) = (k.window : Int) := by omega
      simp [part, branch, items, Src.rank, sir, start, paramsO, optV, paramsV, h3, tuned, dppV, DppCfg.enc, Window.enc, c1, c2, c3, c4, c5, c6, h.theta, h.max_rank,
        h.greedy, h.window, h.half, h.lambda, u32V, w1, w2, z, z', fmq, F.unit]

theorem codes_run (d : DppCfg α) (sid : Bool) (Q : Val α) {s : Env α} (hq : ScoringInputs.look "req" s = some (.val Q))
    (hn : ScoringInputs.look "dpp_model::window_history" s = none ∧ ScoringInputs.look "HashMap::new" s = none) :
    eval (rankCtx fm O) (rhs (part 3 branch)) (("dpp", .val (dppV d sid)) :: s) = .ok (.map (codesOf fm O sid d.window)) (("dpp", .val (dppV d sid)) :: s) := by
  have b1 : assoc "dpp_model::window_history" (rankCtx fm O).fns = some fun vs => match vs with
      | [_, .int .usize n] => .ok (.list ((O.history n.toNat).map fun id => .struct "DppHistoryItem" [("tweet_id", u64 id)]), [none, none])
      | _ => .stuck "window_history" := rfl
  have b2 : assoc "HashMap::new" (rankCtx fm O).fns = none := rfl
  have b3 : assoc "l1_codes" (rankCtx fm O).meths = some fun vs => match vs with | [_, .list ids] => .ok (.map (O.codes (ids.map natOf))) | _ => .stuck "l1_codes" := rfl
  have fmq : (rankCtx fm O).fm = fm := rfl
  have ids : ∀ l : List Nat, (l.map fun i => (u64 i : Val α)).map natOf = l := fun l => by
    rw [List.map_map]; exact (List.map_congr_left fun x _ => rfl).trans (List.map_id' l)
  obtain ⟨tk, th, mr, db, g, w⟩ := d
  cases sid with
  | false => cases w <;> simp [rhs, part, branch, items, Src.rank, sir, dppV, DppCfg.enc, optV, codesOf, hn, b2, ScoringInputs.lib]
  | true => cases w with
    | none => simp [rhs, part, branch, items, Src.rank, sir, dppV, DppCfg.enc, optV, codesOf, hn, b2, ScoringInputs.lib]
    | some w => cases p : fm.lt (fm.lit 0 1) w.lambda with
      | false => simp [rhs, part, branch, items, Src.rank, sir, dppV, DppCfg.enc, Window.enc, optV, codesOf, hn, b2, ScoringInputs.lib, fmq, p]
      | true =>
        simp [rhs, part, branch, items, Src.rank, sir, dppV, DppCfg.enc, Window.enc, optV, codesOf, hn, b1, b3, hq, fmq, p]
        generalize hf : ScoringInputs.enclose _ _ = f
        rw [ScoringInputs.mapF_pure (f := f) (g := fun i : Nat => u64 i)]
        · simp [sir, b3, ids]
          generalize hm : (_ + _ : Nat) = m
          have : m = 3 := by omega
          subst this; rfl
        · intro i; subst hf; simp [ScoringInputs.enclose, sir]

theorem last_any {a : Rs} {s : Env α} {G : Ctx α} (h : (match a with | .letS _ _ _ _ => false | _ => true) = true) : stmts G (.cons a .nil) s = eval G a s := by
  cases a <;> first | (simp at h; done) | simp [stmts]

/-- The task after the five shared statements. -/
theorem task_end {cf w : Bool} {Q P : Val α} {cs : List (Sent α)} {vm : Option (VmOut α)} (H : Facts fm O k cf w Q P D cs vm) {d : DppCfg α} {sid : Bool}
    {codes : List (Val α × Val α)} {s : Env α} (hq : ScoringInputs.look "req" s = some (.val Q)) (hd : ScoringInputs.look "dpp" s = some (.val (dppV d sid)))
    (hc : ScoringInputs.look "history_l1" s = some (.val (.map codes))) (hn : ∀ g ∈ called, ScoringInputs.look g s = none) (l : List (Option α)) :
    ∃ s', stmts (rankCtx fm O) (after 5 task) (("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val (modelV vm)) :: s) =
      match (match O.diversify d codes l with | .ok x => reply vm cs x | .panic => .panic | .stuck w => .stuck w : Ans (List (Row α))) with
      | .ok r => .ok (.list (r.map Row.enc)) s'
      | .panic => .panic
      | .stuck w => .stuck w := by
  have b1 : assoc "ranked_candidates" (rankCtx fm O).fns = some (rowsFn fm) := rfl
  have b2 : assoc "dpp_model::rank_with_memo" (rankCtx fm O).fns = some (diversifyFn O) := rfl
  have b3 : assoc "EmbeddingMemo::default" (rankCtx fm O).fns = some fun _ => .ok (.ctor "EmbeddingMemo" [], []) := rfl
  have n1 := hn "ranked_candidates" (by simp [called])
  have n2 := hn "dpp_model::rank_with_memo" (by simp [called])
  have n3 := hn "EmbeddingMemo::default" (by simp [called])
  have cfg := cfg_enc d sid
  generalize dppV d sid = V at *
  have run : diversifyFn O [Q, slotsV l, V, .map codes, .ctor "EmbeddingMemo" []] = match O.diversify d codes l with
      | .ok l => .ok (.list (l.map .flt), [none, none, none, none, some (.ctor "EmbeddingMemo" [])]) | .panic => .panic | .stuck w => .stuck w := by
    simp only [diversifyFn, cfg, slots_of]
    cases O.diversify d codes l <;> rfl
  have R := H.rows
  have e : after 5 task = .cons (.letS (.bindMut "memo") .nil (rhs (part 5 task)) .nil) (.cons (.letS (.var "served") .nil (rhs (part 6 task)) .nil) (.cons (part 7 task) .nil)) := rfl
  have e1 : ∀ s : Env α, ScoringInputs.look "EmbeddingMemo::default" s = none → eval (rankCtx fm O) (rhs (part 5 task)) s = .ok (.ctor "EmbeddingMemo" []) s := by
    intro s h; simp [rhs, part, task, branch, items, Src.rank, sir, b3, h]
  rw [e, mut_step, e1 _ (by simp [ScoringInputs.look, n3])]
  simp only [ScoringInputs.Res.bind]
  rw [let_step]
  cases h : O.diversify d codes l with
  | panic | stuck _ => rw [h] at run; exact ⟨[], by simp [rhs, part, task, branch, items, Src.rank, sir, hq, hd, hc, n2, b2, run]⟩
  | ok x =>
    rw [h] at run
    have R := R x
    refine ⟨("served", .val (.list (x.map .flt))) :: ("memo", .val (.ctor "EmbeddingMemo" [])) :: ("served_pre_dpp", .val (slotsV l)) :: ("value_model", .val (modelV vm)) :: s, ?_⟩
    simp only []
    cases h' : reply vm cs x <;> rw [h'] at R <;> simp [rhs, part, task, branch, items, Src.rank, sir, hq, hd, hc, n1, n2, b1, b2, run, R]

/-- `map_err` around the blocking task. -/
theorem settle_step {s : Env α} {r : Ans (List (Row α))} (h : ∃ s', stmts (rankCtx fm O) task s = match r with
      | .ok r => .ok (.list (r.map Row.enc)) s' | .panic => .panic | .stuck w => .stuck w) :
    eval (rankCtx fm O) (part 5 branch) s = match settled O.dropped r with | .ok r => .ret r.1 s | .panic => .panic | .stuck w => .stuck w := by
  obtain ⟨s', h⟩ := h
  have e : part 5 branch = .semi (.ret (.mcall (.field (.call (.var "task::spawn_blocking") (.cons (.call (.var "move") (.cons (.clos .nil (.blk task)) .nil)) .nil)) "await")
    "map_err" .nil (.cons (.clos (.cons (.var "e") .nil) (.call (.var "format!") (.cons (.str "DPP spawn_blocking failed: {e}") .nil))) .nil))) := rfl
  have dr : (rankCtx fm O).dropped = O.dropped := rfl
  rw [e]
  unfold settled
  have one : s.length + 1 - s.length = 1 := by omega
  generalize O.dropped = z at dr ⊢
  cases z <;> cases r <;> simp only [] at h <;> simp [sir, dr, h, ScoringInputs.enclose, one]

/-- The task gives `r`, whatever else is in scope when it starts. -/
def Works (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) (k : Option (Switches α)) (d : DppCfg α) (r : Ans (List (Row α))) : Prop :=
  ∀ S : Env α, eval (rankCtx fm O) (.var "config") S = .ok (if v.config then .some configV else .none) S →
    ScoringInputs.look "req" S = some (.val q.enc) → ScoringInputs.look "params" S = some (.val (paramsO (resolved O v q))) →
    ScoringInputs.look "compute_value_model" S = some (.val (.bool (wants q k))) → ScoringInputs.look "ctx" S = some (.val (.struct "RankContext" (ctxFields v D))) →
    ScoringInputs.look "dpp" S = some (.val (dppV d v.sid)) → ScoringInputs.look "history_l1" S = some (.val (.map (codesOf fm O v.sid d.window))) →
    (∀ g ∈ called, ScoringInputs.look g S = none) →
    ∃ s', stmts (rankCtx fm O) task S = match r with | .ok r => .ok (.list (r.map Row.enc)) s' | .panic => .panic | .stuck w => .stuck w

theorem works_diverse (h : Holding (resolved O v q) k) {vm : Option (VmOut α)} (c : Computes O v q D (resolved O v q) (wants q k) vm) (d' : DppCfg α) :
    Works fm O v q D k d' (diverse fm O k d' v.sid vm q.core.candidates) := by
  intro S2 q8 q1 q2 q3 q4 q5 q6 q7
  have H := facts (fm := fm) h c
  show ∃ s', stmts _ (shared (.var "config") (.cons (part 5 task) (after 6 task))) _ = _
  rw [shared_run H q8 q1 q2 q3 q4 rfl q7]
  unfold diverse
  cases chain fm O k (before vm q.core.candidates) with
  | panic | stuck _ => exact ⟨[], rfl⟩
  | ok l =>
    obtain ⟨s', h⟩ := task_end H q1 q5 q6 q7 l
    refine ⟨s', Eq.trans h ?_⟩
    dsimp only
    cases O.diversify d' (codesOf fm O v.sid d'.window) l with
    | panic | stuck _ => rfl
    | ok y => dsimp only; cases reply vm q.core.candidates y <;> rfl

theorem works_panic (b : Breaks O v q D (resolved O v q) (wants q k)) (d' : DppCfg α) : Works fm O v q D k d' .panic := by
  intro S2 q8 q1 q2 q3 q4 _ _ q7
  exact ⟨[], shared_panic b q8 q1 q2 q3 q4 rfl q7 (.cons (part 5 task) (after 6 task))⟩

/-- The whole fourth statement when DPP runs. -/
theorem branch_run (h : Holding (resolved O v q) k) (F : Fits fm q) {d : DppCfg α} (hd : v.dpp = some d) {r : Ans (List (Row α))}
    (work : Works fm O v q D k (tuned fm d k q.dpp) r) :
    eval (rankCtx fm O) (part 3 (items Src.rank)) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true) =
      match settled O.dropped r with
      | .ok r => .ret r.1 (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true)
      | .panic => .panic
      | .stuck w => .stuck w := by
  generalize hS : start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) true = S
  have e : ∃ p x z, part 3 (items Src.rank) = .ite (.letc p x) (.blk branch) z ∧
      eval (rankCtx fm O) (.letc p x) S = .ok (.bool true) (("dpp", .val (dppV d v.sid)) :: S) := by
    refine ⟨_, _, _, rfl, ?_⟩
    subst hS
    obtain ⟨dp, sid, cf⟩ := v
    cases hd
    simp [sir, start, ctxFields, Server.enc, optV]
  obtain ⟨p, x, z, e, e1⟩ := e
  have b : branch = .cons (part 0 branch) (.cons (.letS (.bindMut "dpp") .nil (.var "dpp") .nil) (.cons (part 2 branch)
    (.cons (.letS (.var "history_l1") .nil (rhs (part 3 branch)) .nil) (.cons (.letS (.var "config") .nil (rhs (part 4 branch)) .nil) (.cons (part 5 branch) .nil))))) := rfl
  have b0 : eval (rankCtx fm O) (part 0 branch) (("dpp", .val (dppV d v.sid)) :: S) = .ok unit (("dpp", .val (dppV d v.sid)) :: S) := by
    subst hS
    obtain ⟨rf, e, -, h2, -⟩ := call_shape q
    rw [e]
    cases m : q.model_id != "dpp" <;> simp [part, branch, items, Src.rank, sir, start, h2, m]
  have b2 := tune_run (O := O) h F d v.sid (wants q k) true (ctxFields v D) (dppV d v.sid)
  rw [hS] at b2
  generalize hd' : tuned fm d k q.dpp = d' at b2 work
  have b3 := codes_run (fm := fm) (O := O) d' v.sid q.enc (s := ("dpp", .val (dppV d v.sid)) :: S) (by subst hS; rfl) (by subst hS; exact ⟨rfl, rfl⟩)
  generalize hS1 : (("history_l1", .val (.map (codesOf fm O v.sid d'.window))) :: ("dpp", .val (dppV d' v.sid)) :: ("dpp", .val (dppV d v.sid)) :: S : Env α) = S1
  have b4 : eval (rankCtx fm O) (rhs (part 4 branch)) S1 = .ok (if v.config then .some configV else .none) S1 := by
    subst hS1; subst hS
    simp [rhs, part, branch, items, Src.rank, sir, start, ctxFields, Server.enc]
  generalize hS2 : (("config", .val (if v.config then .some configV else .none)) :: S1 : Env α) = S2
  have q1 : ScoringInputs.look "req" S2 = some (.val q.enc) := by subst hS2; subst hS1; subst hS; rfl
  have q2 : ScoringInputs.look "params" S2 = some (.val (paramsO (resolved O v q))) := by subst hS2; subst hS1; subst hS; rfl
  have q3 : ScoringInputs.look "compute_value_model" S2 = some (.val (.bool (wants q k))) := by subst hS2; subst hS1; subst hS; rfl
  have q4 : ScoringInputs.look "ctx" S2 = some (.val (.struct "RankContext" (ctxFields v D))) := by subst hS2; subst hS1; subst hS; rfl
  have q5 : ScoringInputs.look "dpp" S2 = some (.val (dppV d' v.sid)) := by subst hS2; subst hS1; subst hS; rfl
  have q6 : ScoringInputs.look "history_l1" S2 = some (.val (.map (codesOf fm O v.sid d'.window))) := by subst hS2; subst hS1; subst hS; rfl
  have q7 : ∀ g ∈ called, ScoringInputs.look g S2 = none := by subst hS2; subst hS1; subst hS; simp [called, start, ScoringInputs.look]
  have q8 : eval (rankCtx fm O) (.var "config") S2 = .ok (if v.config then .some configV else .none) S2 := by subst hS2; simp [eval, ScoringInputs.look]
  have b5 := settle_step (fm := fm) (O := O) (s := S2) (r := r) (work S2 q8 q1 q2 q3 q4 q5 q6 q7)
  have b1 : eval (rankCtx fm O) (.var "dpp") (("dpp", .val (dppV d v.sid)) :: S) = .ok (dppV d v.sid) (("dpp", .val (dppV d v.sid)) :: S) := by simp [eval, ScoringInputs.look]
  have body : stmts (rankCtx fm O) branch (("dpp", .val (dppV d v.sid)) :: S) =
      match settled O.dropped r with
      | .ok r => .ret r.1 S2 | .panic => .panic | .stuck w => .stuck w := by
    rw [b, any_step rfl, b0]; simp only [ScoringInputs.Res.bind]
    rw [mut_step, b1]; simp only [ScoringInputs.Res.bind]
    rw [any_step rfl, b2]; simp only [ScoringInputs.Res.bind]
    rw [let_step, b3]; simp only [ScoringInputs.Res.bind]
    rw [hS1, let_step, b4]; simp only [ScoringInputs.Res.bind]
    rw [hS2, last_any rfl, b5]
  rw [e]
  simp only [eval] at e1 ⊢
  rw [e1]
  simp only [ScoringInputs.Res.bind, ScoringInputs.asBool, reduceIte, body]
  subst hS2; subst hS1; subst hS
  cases settled O.dropped r <;> rfl

theorem settled_named (dropped : Bool) (r : Ans (List (Row α))) {a : Val α × List (Option (Val α))} (h : settled dropped r = .ok a) :
    a = (ScoringInputs.named "Self" a.1, [none, none]) := by
  unfold settled at h
  split at h
  · cases h; rfl
  · split at h <;> first | (cases h; done) | (cases h; rfl)
end

theorem dpp_any (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)} (h : Holding (resolved O v q) k)
    (F : Fits fm q) {d : DppCfg α} (hd : v.dpp = some d) (on : dppOn k q.core.topic = true) {r : Ans (List (Row α))}
    (work : Works fm O v q D k (tuned fm d k q.dpp) r) : rankFn fm O [q.enc, v.enc D] = settled O.dropped r := by
  refine rank_call ?_
  unfold ordered
  rw [start_run h, on]
  show closes (stmts _ (.cons _ (.cons (.letS (.var "value_model") .nil _ .nil) _)) _) _ _
  rw [any_step rfl, branch_run h F hd work]
  cases e : settled O.dropped r with
  | panic | stuck _ => rfl
  | ok a => exact ⟨⟨[("dpp_enabled", .val (.bool true)), ("compute_value_model", .val (.bool _)), ("params", .val _)], rfl⟩, congrArg _ (settled_named _ _ e)⟩

/-- **`rank` with DPP.** -/
theorem dpp_run (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)} (h : Holding (resolved O v q) k)
    (F : Fits fm q) {vm : Option (VmOut α)} (c : Computes O v q D (resolved O v q) (wants q k) vm) {d : DppCfg α} (hd : v.dpp = some d)
    (on : dppOn k q.core.topic = true) :
    rankFn fm O [q.enc, v.enc D] = settled O.dropped (diverse fm O k (tuned fm d k q.dpp) v.sid vm q.core.candidates) :=
  dpp_any fm O v q D h F hd on (works_diverse h c _)

/-- **With DPP a panic in the value model is an `Err`.** It happens in the blocking task. -/
theorem dpp_model_panics (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)} (h : Holding (resolved O v q) k)
    (F : Fits fm q) {d : DppCfg α} (hd : v.dpp = some d) (on : dppOn k q.core.topic = true) (b : Breaks O v q D (resolved O v q) (wants q k)) :
    rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Err" [.ctor "String" []], [none, none]) := by
  rw [dpp_any fm O v q D h F hd on (works_panic b _)]; unfold settled; cases O.dropped <;> rfl

end ReplyPathProof
