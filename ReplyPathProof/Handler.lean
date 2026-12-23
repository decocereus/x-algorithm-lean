import ReplyPathProof.Results

/-! The gRPC method around `rank`, from its text: when it refuses, when it fails, and what it sends. -/
namespace ReplyPathProof
open Bridge (Rs Val FloatModel assoc u64 u32V i64V usz optV boolV)
open ScoringInputs (Ans Fn Req Sent sentV reqV)
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

/-! ## 1. The service -/

/-- What the method finds outside, for one call. -/
structure Around (α : Type) where
  /-- The semaphore has a permit. -/
  permit : Bool
  /-- One call in 1,000 is logged. -/
  coin : Bool
  /-- `UserDebiasStore::model`, for the two stores that may be there. -/
  user : Option (Option (Val α))
  user_alt : Option (Option (Val α))
  changed_at : Nat
  /-- `sort_by` with a closure. It may panic. -/
  sorts : Rs → List (Val α) → Ans (List (Val α))

def storeV (alt : Bool) (s : Option (Option (Val α))) : Val α := optV (fun _ => .ctor "UserDebiasStore" [.bool alt]) s

/-- `&self`. The other field of the service is not read. -/
def serviceV (v : Server α) (A : Around α) : Val α := .struct "VMRankerServiceImpl" [("request_semaphore", .ctor "Semaphore" []), ("dpp", optV (dppV · v.sid) v.dpp),
  ("user_debias", storeV false A.user), ("user_debias_alt", storeV true A.user_alt), ("config", if v.config then .some configV else .none)]

/-- The debias models that the call takes along. -/
def debiasV (A : Around α) : Val α := .struct "DebiasModels" [("user", optV id A.user.join), ("user_alt", optV id A.user_alt.join),
  ("user_changed_at_ms", if A.user.isSome then u64 A.changed_at else .int .lit 0)]

/-- What the method is linked against. `rank` is any function here. -/
def handlerCtx (fm : FloatModel α) (A : Around α) (rank : Fn α) : Ctx α where
  fm
  consts := names
  sorts := A.sorts
  fns := [("scoring::rank", rank), ("Timer::new", fun _ => .ok (.ctor "Timer" [], [none])), ("Response::new", fun vs => .ok (.ctor "Response" vs, [none])),
    ("Status::internal", fun vs => .ok (.ctor "Status::internal" vs, [none])), ("Status::resource_exhausted", fun vs => .ok (.ctor "Status::resource_exhausted" vs, [none])),
    ("rand::rng", fun _ => .ok (.ctor "Rng" [], []))]
  meths := [("into_inner", fun vs => match vs with | [.ctor "Request" [r]] => .ok r | _ => .stuck "into_inner"),
    ("try_acquire", fun _ => .ok (if A.permit then .ctor "Ok" [.ctor "Permit" []] else .ctor "Err" [.ctor "TryAcquireError" []])),
    ("model", fun vs => match vs with | [.ctor "UserDebiasStore" [.bool alt]] => .ok (optV id (if alt then A.user_alt.join else A.user.join)) | _ => .stuck "model"),
    ("changed_at_ms", fun _ => .ok (u64 A.changed_at)), ("random_ratio", fun _ => .ok (.bool A.coin))]

/-- **The parsed method.** -/
def handlerFn (fm : FloatModel α) (A : Around α) (rank : Fn α) : Fn α := callFn (handlerCtx fm A rank) "VMRankerServiceImpl" Src.handler

/-! ## 2. The body -/

def refused : Val α := .ctor "Err" [.ctor "Status::resource_exhausted" [.str "Server at capacity, please retry"]]
def failed (e : Val α) : Val α := .ctor "Err" [.ctor "Status::internal" [e]]
/-- The answer of the service: `OutcomeProof.respV` is the `RankResponse` that the home mixer reads. -/
def sentBack (r : List (Row α)) : Val α := .ctor "Ok" [.ctor "Response" [OutcomeProof.respV r]]

/-- The closure of the sort before the log lines. -/
def order : Rs := match part 16 (items Src.handler) with
  | .semi (.mcall _ _ _ (.cons c _)) => c
  | _ => .nil

/-- What the method makes of the answer of `rank`. The sort is only for the log, but a panic in it loses the reply. -/
def handled (A : Around α) : Ans (Val α × List (Option (Val α))) → Ans (Val α)
  | .ok (.ctor "Ok" [.list vs], [none, none]) => match A.sorts order vs with
    | .ok _ => .ok (.ctor "Ok" [.ctor "Response" [.struct "RankResponse" [("candidates", .list vs)]]])
    | .panic => .panic
    | .stuck w => .stuck w
  | .ok (.ctor "Err" [e], [none, none]) => .ok (failed e)
  | .panic => .panic
  | .stuck w => .stuck w
  | _ => .stuck "rank"

theorem loop_quiet {f : Val α → ScoringInputs.Env α → ScoringInputs.Res α (Val α)} {s : ScoringInputs.Env α} (h : ∀ v, f v s = .ok unit s) :
    ∀ l, ScoringInputs.loop f l s = .ok unit s
  | [] => rfl
  | v :: l => by simp only [ScoringInputs.loop, h, ScoringInputs.Res.bind]; exact loop_quiet h l

section
variable {fm : FloatModel α} {A : Around α} {rank : Fn α} {v : Server α} {q : Call α}

theorem typed_step {G : Ctx α} (x : String) (ty i t : Rs) (s : Env α) {l : List (Val α)} {s' : Env α} (h : eval G i s = .ok (.list l) s') :
    stmts G (.cons (.letS (.bindMut x) (.ty "Vec" ty) i .nil) t) s = stmts G t ((x, .val (.list l)) :: s') := by simp [stmts, annotated, pat, h, ScoringInputs.Res.bind]

/-- The variables when `rank` is called. -/
def early (v : Server α) (A : Around α) (q : Call α) (label : Val α) : Env α :=
  [("viewer_id", .val (u64 q.core.viewer_id)), ("model_id", .val label), ("value_model_id", .val (.str q.model_id)), ("req", .val q.enc),
    ("request", .val (.ctor "Request" [q.enc])), ("self", .val (serviceV v A))]
def ready (v : Server α) (A : Around α) (q : Call α) (label : Val α) : Env α :=
  [("ctx", .val (v.enc (debiasV A))), ("num_candidates", .val (.int .usize q.core.candidates.length)), ("_timer", .val (.ctor "Timer" [])),
    ("_guard", .val (.ctor "InFlightGuard" [])), ("_permit", .val (.ctor "Permit" []))] ++ early v A q label

def firstPart (t : Rs) : Rs := .cons (.letS (.var "req") .nil (rhs (part 0 (items Src.handler))) .nil) <| .cons (.letS (.var "value_model_id") .nil (rhs (part 1 (items Src.handler))) .nil) <|
  .cons (.letS (.var "model_id") .nil (rhs (part 2 (items Src.handler))) .nil) <| .cons (part 3 (items Src.handler)) <|
  .cons (.letS (.var "viewer_id") .nil (rhs (part 4 (items Src.handler))) .nil) <| .cons (.letS (.var "_permit") .nil (rhs (part 5 (items Src.handler))) .nil) t
def middle (t : Rs) : Rs := .cons (part 6 (items Src.handler)) <| .cons (part 7 (items Src.handler)) <| .cons (.letS (.var "_guard") .nil (rhs (part 8 (items Src.handler))) .nil) <|
  .cons (.letS (.var "_timer") .nil (rhs (part 9 (items Src.handler))) .nil) <| .cons (.letS (.var "num_candidates") .nil (rhs (part 10 (items Src.handler))) .nil) <|
  .cons (part 11 (items Src.handler)) <| .cons (.letS (.var "ctx") .nil (rhs (part 12 (items Src.handler))) .nil) t
def lastPart : Rs := .cons (.letS (.var "result") .nil (rhs (part 13 (items Src.handler))) .nil) <| .cons (part 14 (items Src.handler)) <|
  .cons (.letS (.bindMut "top") (.ty "Vec" (.cons (.addr (.ty "RankedCandidate" .nil)) .nil)) (rhs (part 15 (items Src.handler))) .nil) <|
  .cons (part 16 (items Src.handler)) <| .cons (part 17 (items Src.handler)) <| .cons (part 18 (items Src.handler)) .nil

theorem first_run (t : Rs) : ∃ label, stmts (handlerCtx fm A rank) (firstPart t) [("request", .val (.ctor "Request" [q.enc])), ("self", .val (serviceV v A))] =
    if A.permit then stmts (handlerCtx fm A rank) t (("_permit", .val (.ctor "Permit" [])) :: early v A q label) else .ret refused (early v A q label) := by
  let G := handlerCtx fm A rank
  have hG : G = handlerCtx fm A rank := rfl
  have c1 : assoc "SCORE_REQUESTS" G.consts = some (.ctor "metric" []) := rfl
  have c2 : assoc "IN_FLIGHT_REQUESTS" G.consts = some (.ctor "metric" []) := rfl
  have c3 : assoc "REJECTED_REQUESTS" G.consts = some (.ctor "metric" []) := rfl
  have m1 : assoc "into_inner" G.meths = some fun vs => match vs with | [.ctor "Request" [r]] => .ok r | _ => .stuck "into_inner" := rfl
  have m2 : assoc "try_acquire" G.meths = some fun _ => .ok (if A.permit then .ctor "Ok" [.ctor "Permit" []] else .ctor "Err" [.ctor "TryAcquireError" []]) := rfl
  have f1 : assoc "Status::resource_exhausted" G.fns = some fun vs => .ok (.ctor "Status::resource_exhausted" vs, [none]) := rfl
  obtain ⟨rf, e, h1, h2⟩ : ∃ rf, q.enc = .struct "RankRequest" rf ∧ assoc "value_model_id" rf = some (.str q.model_id) ∧ assoc "viewer_id" rf = some (u64 q.core.viewer_id) :=
    ⟨_, rfl, by simp [coreFields, reqV, sir], by simp [coreFields, reqV, sir]⟩
  rw [← hG]
  refine ⟨if q.model_id == "" then .str "unknown" else .str q.model_id, ?_⟩
  unfold firstPart early
  rw [e]
  generalize hR : (.struct "RankRequest" rf : Val α) = R
  generalize hL : (if q.model_id == "" then .str "unknown" else .str q.model_id : Val α) = L
  have a0 : ∀ s : Env α, eval G (rhs (part 0 (items Src.handler))) (("request", .val (.ctor "Request" [R])) :: s) = .ok R (("request", .val (.ctor "Request" [R])) :: s) := by
    intro s; simp [rhs, part, items, Src.handler, sir, m1]
  have a1 : ∀ s : Env α, eval G (rhs (part 1 (items Src.handler))) (("req", .val R) :: s) = .ok (.str q.model_id) (("req", .val R) :: s) := by
    intro s; subst hR; simp [rhs, part, items, Src.handler, sir, h1]
  have a2 : ∀ s : Env α, eval G (rhs (part 2 (items Src.handler))) (("value_model_id", .val (.str q.model_id)) :: s) = .ok L (("value_model_id", .val (.str q.model_id)) :: s) := by
    intro s; subst hL
    have one : ∀ n : Nat, n + 1 - (n + 1) = 0 := by omega
    cases z : q.model_id == "" <;> simp [rhs, part, items, Src.handler, sir, z]
  have a3 : ∀ s : Env α, eval G (part 3 (items Src.handler)) (("model_id", .val L) :: s) = .ok unit (("model_id", .val L) :: s) := by
    intro s; simp [part, items, Src.handler, sir, c1]
  have a4 : ∀ s : Env α, eval G (rhs (part 4 (items Src.handler))) (("model_id", .val L) :: ("value_model_id", .val (.str q.model_id)) :: ("req", .val R) :: s) =
      .ok (u64 q.core.viewer_id) (("model_id", .val L) :: ("value_model_id", .val (.str q.model_id)) :: ("req", .val R) :: s) := by
    intro s; subst hR; simp [rhs, part, items, Src.handler, sir, h2]
  have a5 : eval G (rhs (part 5 (items Src.handler))) [("viewer_id", .val (u64 q.core.viewer_id)), ("model_id", .val L), ("value_model_id", .val (.str q.model_id)), ("req", .val R),
      ("request", .val (.ctor "Request" [R])), ("self", .val (serviceV v A))] =
      if A.permit then .ok (.ctor "Permit" []) [("viewer_id", .val (u64 q.core.viewer_id)), ("model_id", .val L), ("value_model_id", .val (.str q.model_id)), ("req", .val R),
        ("request", .val (.ctor "Request" [R])), ("self", .val (serviceV v A))] else .ret refused [("viewer_id", .val (u64 q.core.viewer_id)), ("model_id", .val L),
          ("value_model_id", .val (.str q.model_id)), ("req", .val R), ("request", .val (.ctor "Request" [R])), ("self", .val (serviceV v A))] := by
    cases z : A.permit <;> rw [z] at m2 <;> simp [rhs, part, items, Src.handler, sir, serviceV, m2, c2, c3, f1, refused]
  rw [let_step, a0]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a1]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a2]; simp only [ScoringInputs.Res.bind]
  rw [any_step rfl, a3]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a4]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a5]
  cases A.permit <;> rfl

theorem middle_run (t : Rs) (label : Val α) : stmts (handlerCtx fm A rank) (middle t) (("_permit", .val (.ctor "Permit" [])) :: early v A q label) =
    stmts (handlerCtx fm A rank) t (ready v A q label) := by
  let G := handlerCtx fm A rank
  have hG : G = handlerCtx fm A rank := rfl
  have c1 : assoc "SCORE_DURATION" G.consts = some (.ctor "metric" []) := rfl
  have c2 : assoc "SCORE_CANDIDATES_IN" G.consts = some (.ctor "metric" []) := rfl
  have c3 : assoc "InFlightGuard" G.consts = some (.ctor "InFlightGuard" []) := rfl
  have m1 : assoc "model" G.meths = some fun vs => match vs with
    | [.ctor "UserDebiasStore" [.bool alt]] => .ok (optV id (if alt then A.user_alt.join else A.user.join)) | _ => .stuck "model" := rfl
  have m2 : assoc "changed_at_ms" G.meths = some fun _ => .ok (u64 A.changed_at) := rfl
  have f1 : assoc "Timer::new" G.fns = some fun _ => .ok (.ctor "Timer" [], [none]) := rfl
  obtain ⟨rf, e, h1⟩ : ∃ rf, q.enc = .struct "RankRequest" rf ∧ assoc "candidates" rf = some (.list (q.core.candidates.map sentV)) :=
    ⟨_, rfl, by simp [coreFields, reqV, sir]⟩
  rw [← hG]
  unfold middle ready
  have hq : ScoringInputs.look "req" (early v A q label) = some (.val q.enc) := rfl
  have hl : ScoringInputs.look "model_id" (early v A q label) = some (.val label) := rfl
  have hs : ScoringInputs.look "self" (early v A q label) = some (.val (serviceV v A)) := rfl
  have hn : ScoringInputs.look "Timer::new" (early v A q label) = none := rfl
  rw [e] at hq
  generalize early v A q label = E at *
  have a6 : ∀ s : Env α, eval G (part 6 (items Src.handler)) s = .ok unit s := by intro s; simp [part, items, Src.handler, sir]
  have a7 : ∀ s : Env α, eval G (part 7 (items Src.handler)) s = .ok unit s := by intro s; simp [part, items, Src.handler, sir]
  have a8 : ∀ s : Env α, eval G (rhs (part 8 (items Src.handler))) s = .ok (.ctor "InFlightGuard" []) s := by intro s; simp [rhs, part, items, Src.handler, sir, c3]
  have a9 : ∀ x y, eval G (rhs (part 9 (items Src.handler))) (("_guard", x) :: ("_permit", y) :: E) = .ok (.ctor "Timer" []) (("_guard", x) :: ("_permit", y) :: E) := by
    intro x y; simp [rhs, part, items, Src.handler, sir, c1, f1, hl, hn]
  have a10 : ∀ x y z, eval G (rhs (part 10 (items Src.handler))) (("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) =
      .ok (.int .usize q.core.candidates.length) (("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) := by
    intro x y z; simp [rhs, part, items, Src.handler, sir, hq, h1]
  have a11 : ∀ x y z, eval G (part 11 (items Src.handler)) (("num_candidates", .val (.int .usize q.core.candidates.length)) :: ("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) =
      .ok unit (("num_candidates", .val (.int .usize q.core.candidates.length)) :: ("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) := by
    intro x y z; simp [part, items, Src.handler, sir, hl, c2]
  have a12 : ∀ w x y z, eval G (rhs (part 12 (items Src.handler))) (("num_candidates", w) :: ("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) =
      .ok (v.enc (debiasV A)) (("num_candidates", w) :: ("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) := by
    intro w x y z
    obtain ⟨pm, cn, us, ua, ch, so⟩ := A
    obtain ⟨dp, sid, cf⟩ := v
    cases us <;> cases ua <;> simp [rhs, part, items, Src.handler, sir, hs, serviceV, storeV, optV, Server.enc, debiasV, ScoringInputs.enclose, m1, m2]
  rw [any_step rfl, a6]; simp only [ScoringInputs.Res.bind]
  rw [any_step rfl, a7]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a8]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a9]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a10]; simp only [ScoringInputs.Res.bind]
  rw [any_step rfl, a11]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a12]; rfl

theorem last_run {s : Env α} {Q C label : Val α} (hq : ScoringInputs.look "req" s = some (.val Q)) (hc : ScoringInputs.look "ctx" s = some (.val C))
    (hl : ScoringInputs.look "model_id" s = some (.val label))
    (hn : ScoringInputs.look "scoring::rank" s = none ∧ ScoringInputs.look "Status::internal" s = none ∧ ScoringInputs.look "rand::rng" s = none ∧
      ScoringInputs.look "Response::new" s = none) :
    match rank [Q, C] with
    | .ok (.ctor "Ok" [.list vs], [none, none]) => match A.sorts order vs with
      | .ok us => stmts (handlerCtx fm A rank) lastPart s = .ok (.ctor "Ok" [.ctor "Response" [.struct "RankResponse" [("candidates", .list vs)]]])
          (("top", .val (.list us)) :: ("result", .val (.list vs)) :: s)
      | .panic => stmts (handlerCtx fm A rank) lastPart s = .panic
      | .stuck w => stmts (handlerCtx fm A rank) lastPart s = .stuck w
    | .ok (.ctor "Err" [e], [none, none]) => stmts (handlerCtx fm A rank) lastPart s = .ret (failed e) s
    | .panic => stmts (handlerCtx fm A rank) lastPart s = .panic
    | .stuck w => stmts (handlerCtx fm A rank) lastPart s = .stuck w
    | _ => True := by
  let G := handlerCtx fm A rank
  have hG : G = handlerCtx fm A rank := rfl
  have c1 : assoc "SCORE_ERRORS" G.consts = some (.ctor "metric" []) := rfl
  have m1 : assoc "random_ratio" G.meths = some fun _ => .ok (.bool A.coin) := rfl
  have f1 : assoc "scoring::rank" G.fns = some rank := rfl
  have f2 : assoc "Status::internal" G.fns = some fun vs => .ok (.ctor "Status::internal" vs, [none]) := rfl
  have f3 : assoc "rand::rng" G.fns = some fun _ => .ok (.ctor "Rng" [], []) := rfl
  have f4 : assoc "Response::new" G.fns = some fun vs => .ok (.ctor "Response" vs, [none]) := rfl
  have so : G.sorts = A.sorts := rfl
  obtain ⟨n1, n2, n3, n4⟩ := hn
  rw [← hG]
  have one : ∀ n : Nat, n + 1 - n = 1 := by omega
  split
  · next vs h =>
    have a13 : eval G (rhs (part 13 (items Src.handler))) s = .ok (.list vs) s := by
      simp [rhs, part, items, Src.handler, sir, hq, hc, f1, h, n1]
    have a14 : eval G (part 14 (items Src.handler)) (("result", .val (.list vs)) :: s) = .ok unit (("result", .val (.list vs)) :: s) := by
      cases z : A.coin <;> rw [z] at m1 <;> simp [part, items, Src.handler, sir, f3, n3, m1]
    have a15 : eval G (rhs (part 15 (items Src.handler))) (("result", .val (.list vs)) :: s) = .ok (.list vs) (("result", .val (.list vs)) :: s) := by
      simp [rhs, part, items, Src.handler, sir]
    have p16 : part 16 (items Src.handler) = .semi (.mcall (.var "top") "sort_by" .nil (.cons order .nil)) := rfl
    have a16 : eval G (part 16 (items Src.handler)) (("top", .val (.list vs)) :: ("result", .val (.list vs)) :: s) = match A.sorts order vs with
        | .ok us => .ok unit (("top", .val (.list us)) :: ("result", .val (.list vs)) :: s) | .panic => .panic | .stuck w => .stuck w := by
      rw [p16]
      cases h : A.sorts order vs <;> simp [sir, so, h]
    unfold lastPart
    rw [let_step, a13]; simp only [ScoringInputs.Res.bind]
    rw [any_step rfl, a14]; simp only [ScoringInputs.Res.bind]
    rw [typed_step _ _ _ _ _ a15, any_step rfl, a16]
    cases h : A.sorts order vs with
    | panic | stuck _ => rfl
    | ok us =>
      simp only [ScoringInputs.Res.bind]
      have a17 : eval G (part 17 (items Src.handler)) (("top", .val (.list us)) :: ("result", .val (.list vs)) :: s) =
          .ok unit (("top", .val (.list us)) :: ("result", .val (.list vs)) :: s) := by
        simp [part, items, Src.handler, sir]
        refine loop_quiet (fun v => ?_) _
        simp [one]
      have a18 : eval G (part 18 (items Src.handler)) (("top", .val (.list us)) :: ("result", .val (.list vs)) :: s) =
          .ok (.ctor "Ok" [.ctor "Response" [.struct "RankResponse" [("candidates", .list vs)]]]) (("top", .val (.list us)) :: ("result", .val (.list vs)) :: s) := by
        simp [part, items, Src.handler, sir, f4, n4]
      rw [any_step rfl, a17]; simp only [ScoringInputs.Res.bind]
      rw [show part 18 (items Src.handler) = .call _ _ from rfl, last_step]; exact a18
  · next e' h =>
    have a13 : eval G (rhs (part 13 (items Src.handler))) s = .ret (failed e') s := by
      simp [rhs, part, items, Src.handler, sir, hq, hc, hl, f1, f2, h, n1, n2, c1, ScoringInputs.enclose, one, failed]
    unfold lastPart
    rw [let_step, a13]; rfl
  · next h =>
    have a13 : eval G (rhs (part 13 (items Src.handler))) s = .panic := by simp [rhs, part, items, Src.handler, sir, hq, hc, f1, h, n1]
    unfold lastPart
    rw [let_step, a13]; rfl
  · next w h =>
    have a13 : eval G (rhs (part 13 (items Src.handler))) s = .stuck w := by simp [rhs, part, items, Src.handler, sir, hq, hc, f1, h, n1]
    unfold lastPart
    rw [let_step, a13]; rfl
  · trivial

def Answered (r : Ans (Val α × List (Option (Val α)))) : Prop :=
  match r with
  | .ok (.ctor "Ok" [.list _], [none, none]) | .ok (.ctor "Err" [_], [none, none]) | .panic | .stuck _ => True
  | _ => False

/-- **The whole method.** Without a permit it refuses and does not call `rank`. With one it sends what `rank` returns. -/
theorem handler_run (ans : Answered (rank [q.enc, v.enc (debiasV A)])) : handlerFn fm A rank [serviceV v A, .ctor "Request" [q.enc]] =
    match (if A.permit then handled A (rank [q.enc, v.enc (debiasV A)]) else .ok refused) with
    | .ok a => .ok (a, [none, none])
    | .panic => .panic
    | .stuck w => .stuck w := by
  have shape : ∃ n ps rt, Src.handler = .fn n ps rt (.blk (firstPart (middle lastPart))) ∧ safe (.blk (firstPart (middle lastPart))) = true ∧
      ScoringInputs.frame ps [serviceV v A, .ctor "Request" [q.enc]] = some [("self", .val (serviceV v A)), ("request", .val (.ctor "Request" [q.enc]))] ∧
      ScoringInputs.finals ps [("self", .val (serviceV v A)), ("request", .val (.ctor "Request" [q.enc]))] = some [none, none] := ⟨_, _, _, rfl, by decide +kernel, rfl, rfl⟩
  obtain ⟨n, ps, rt, e0, e1, e2, e3⟩ := shape
  obtain ⟨label, first⟩ := first_run (fm := fm) (A := A) (rank := rank) (v := v) (q := q) (middle lastPart)
  have last := last_run (fm := fm) (A := A) (rank := rank) (s := ready v A q label) (Q := q.enc) (C := v.enc (debiasV A)) (label := label) rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨tail', ht'⟩ : ∃ tl, early v A q label = tl ++ [("request", .val (.ctor "Request" [q.enc])), ("self", .val (serviceV v A))] :=
    ⟨[("viewer_id", .val (u64 q.core.viewer_id)), ("model_id", .val label), ("value_model_id", .val (.str q.model_id)), ("req", .val q.enc)], rfl⟩
  obtain ⟨tail, ht⟩ : ∃ tl, ready v A q label = tl ++ [("request", .val (.ctor "Request" [q.enc])), ("self", .val (serviceV v A))] := by
    exact ⟨[("ctx", .val (v.enc (debiasV A))), ("num_candidates", .val (.int .usize q.core.candidates.length)), ("_timer", .val (.ctor "Timer" [])),
      ("_guard", .val (.ctor "InFlightGuard" [])), ("_permit", .val (.ctor "Permit" []))] ++ tail', by unfold ready; rw [ht']; rfl⟩
  have drops : ∀ (a : List (String × ScoringInputs.Ent α)) b c, (a ++ [b, c]).drop ((a ++ [b, c]).length - 2) = [b, c] := by intro a b c; simp
  unfold handlerFn
  rw [e0]
  simp only [callFn, e1, e2, reduceIte, eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, first]
  cases A.permit with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ht']
    simp [ScoringInputs.Res.pop, e3]; rfl
  | true =>
    simp only [ite_true]
    rw [middle_run]
    unfold Answered at ans
    split at ans
    · next vs h =>
      rw [h] at last ⊢
      simp only [handled]
      cases z : A.sorts order vs with
      | panic | stuck _ => simp only [z] at last; rw [last]; rfl
      | ok us =>
        simp only [z] at last
        rw [last, ht]
        simp only [ScoringInputs.Res.pop, List.length_cons, List.length_nil]
        have := drops (("top", .val (.list us)) :: ("result", .val (.list vs)) :: tail) ("request", .val (.ctor "Request" [q.enc])) ("self", .val (serviceV v A))
        simp only [List.cons_append, List.length_cons] at this
        rw [show 0 + 1 + 1 = 2 from rfl, this]
        simp [e3, ScoringInputs.named]
    · next e h =>
      rw [h] at last ⊢
      simp only at last
      rw [last, ht]
      simp only [ScoringInputs.Res.pop, List.length_cons, List.length_nil]
      rw [show 0 + 1 + 1 = 2 from rfl, drops]
      simp [e3, handled, failed, ScoringInputs.named]
    · next h => rw [h] at last ⊢; simp only at last; rw [last]; rfl
    · next w h => rw [h] at last ⊢; simp only at last; rw [last]; rfl
    · exact ans.elim

theorem told_answered (r : Ans (List (Row α))) : Answered (told r) := by cases r <;> exact True.intro
theorem settled_answered (dropped : Bool) (r : Ans (List (Row α))) : Answered (settled dropped r) := by cases dropped <;> cases r <;> exact True.intro

end
end ReplyPathProof
