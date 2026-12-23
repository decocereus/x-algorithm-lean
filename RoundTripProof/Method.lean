import RoundTripProof.Message
import ReplyPathProof.Handler

/-!
The gRPC method around `rank` on the message.

`ReplyPathProof.handler_run` is about `Call.enc`. The method itself reads only three fields of the request, so here it takes any value with those three. The
proofs are the ones of that file.
-/
namespace RoundTripProof
open Bridge (Rs Val FloatModel assoc u64 optV)
open ScoringInputs (Ans Fn)
open ReplyPathProof
open ForYou.Scoring (Arith)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

/-- A request value and the three fields that the method reads. -/
structure Asked (α : Type) where
  value : Val α
  viewer : Nat
  model : String
  lines : List (Val α)
  has : ∃ rf, value = .struct "RankRequest" rf ∧ assoc "value_model_id" rf = some (.str model) ∧ assoc "viewer_id" rf = some (u64 viewer) ∧
    assoc "candidates" rf = some (.list lines)

section
variable {fm : FloatModel α} {A : Around α} {rank : Fn α} {v : Server α} {Q : Asked α}

/-- The variables when `rank` is called. -/
def early' (v : Server α) (A : Around α) (Q : Asked α) (label : Val α) : Env α :=
  [("viewer_id", .val (u64 Q.viewer)), ("model_id", .val label), ("value_model_id", .val (.str Q.model)), ("req", .val Q.value),
    ("request", .val (.ctor "Request" [Q.value])), ("self", .val (serviceV v A))]
def ready' (v : Server α) (A : Around α) (Q : Asked α) (label : Val α) : Env α :=
  [("ctx", .val (v.enc (debiasV A))), ("num_candidates", .val (.int .usize Q.lines.length)), ("_timer", .val (.ctor "Timer" [])),
    ("_guard", .val (.ctor "InFlightGuard" [])), ("_permit", .val (.ctor "Permit" []))] ++ early' v A Q label

theorem first_message (t : Rs) : ∃ label, stmts (handlerCtx fm A rank) (firstPart t) [("request", .val (.ctor "Request" [Q.value])), ("self", .val (serviceV v A))] =
    if A.permit then stmts (handlerCtx fm A rank) t (("_permit", .val (.ctor "Permit" [])) :: early' v A Q label) else .ret refused (early' v A Q label) := by
  let G := handlerCtx fm A rank
  have hG : G = handlerCtx fm A rank := rfl
  have c1 : assoc "SCORE_REQUESTS" G.consts = some (.ctor "metric" []) := rfl
  have c2 : assoc "IN_FLIGHT_REQUESTS" G.consts = some (.ctor "metric" []) := rfl
  have c3 : assoc "REJECTED_REQUESTS" G.consts = some (.ctor "metric" []) := rfl
  have m1 : assoc "into_inner" G.meths = some fun vs => match vs with | [.ctor "Request" [r]] => .ok r | _ => .stuck "into_inner" := rfl
  have m2 : assoc "try_acquire" G.meths = some fun _ => .ok (if A.permit then .ctor "Ok" [.ctor "Permit" []] else .ctor "Err" [.ctor "TryAcquireError" []]) := rfl
  have f1 : assoc "Status::resource_exhausted" G.fns = some fun vs => .ok (.ctor "Status::resource_exhausted" vs, [none]) := rfl
  obtain ⟨rf, e, h1, h2⟩ : ∃ rf, Q.value = .struct "RankRequest" rf ∧ assoc "value_model_id" rf = some (.str Q.model) ∧ assoc "viewer_id" rf = some (u64 Q.viewer) :=
    let ⟨rf, e, a, b, _⟩ := Q.has; ⟨rf, e, a, b⟩
  rw [← hG]
  refine ⟨if Q.model == "" then .str "unknown" else .str Q.model, ?_⟩
  unfold firstPart early'
  rw [e]
  generalize hR : (.struct "RankRequest" rf : Val α) = R
  generalize hL : (if Q.model == "" then .str "unknown" else .str Q.model : Val α) = L
  have a0 : ∀ s : Env α, eval G (rhs (part 0 (items Src.handler))) (("request", .val (.ctor "Request" [R])) :: s) = .ok R (("request", .val (.ctor "Request" [R])) :: s) := by
    intro s; simp [rhs, part, items, Src.handler, sir, m1]
  have a1 : ∀ s : Env α, eval G (rhs (part 1 (items Src.handler))) (("req", .val R) :: s) = .ok (.str Q.model) (("req", .val R) :: s) := by
    intro s; subst hR; simp [rhs, part, items, Src.handler, sir, h1]
  have a2 : ∀ s : Env α, eval G (rhs (part 2 (items Src.handler))) (("value_model_id", .val (.str Q.model)) :: s) = .ok L (("value_model_id", .val (.str Q.model)) :: s) := by
    intro s; subst hL
    have one : ∀ n : Nat, n + 1 - (n + 1) = 0 := by omega
    cases z : Q.model == "" <;> simp [rhs, part, items, Src.handler, sir, z]
  have a3 : ∀ s : Env α, eval G (part 3 (items Src.handler)) (("model_id", .val L) :: s) = .ok unit (("model_id", .val L) :: s) := by
    intro s; simp [part, items, Src.handler, sir, c1]
  have a4 : ∀ s : Env α, eval G (rhs (part 4 (items Src.handler))) (("model_id", .val L) :: ("value_model_id", .val (.str Q.model)) :: ("req", .val R) :: s) =
      .ok (u64 Q.viewer) (("model_id", .val L) :: ("value_model_id", .val (.str Q.model)) :: ("req", .val R) :: s) := by
    intro s; subst hR; simp [rhs, part, items, Src.handler, sir, h2]
  have a5 : eval G (rhs (part 5 (items Src.handler))) [("viewer_id", .val (u64 Q.viewer)), ("model_id", .val L), ("value_model_id", .val (.str Q.model)), ("req", .val R),
      ("request", .val (.ctor "Request" [R])), ("self", .val (serviceV v A))] =
      if A.permit then .ok (.ctor "Permit" []) [("viewer_id", .val (u64 Q.viewer)), ("model_id", .val L), ("value_model_id", .val (.str Q.model)), ("req", .val R),
        ("request", .val (.ctor "Request" [R])), ("self", .val (serviceV v A))] else .ret refused [("viewer_id", .val (u64 Q.viewer)), ("model_id", .val L),
          ("value_model_id", .val (.str Q.model)), ("req", .val R), ("request", .val (.ctor "Request" [R])), ("self", .val (serviceV v A))] := by
    cases z : A.permit <;> rw [z] at m2 <;> simp [rhs, part, items, Src.handler, sir, serviceV, m2, c2, c3, f1, refused]
  rw [let_step, a0]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a1]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a2]; simp only [ScoringInputs.Res.bind]
  rw [any_step rfl, a3]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a4]; simp only [ScoringInputs.Res.bind]
  rw [let_step, a5]
  cases A.permit <;> rfl

theorem middle_message (t : Rs) (label : Val α) : stmts (handlerCtx fm A rank) (middle t) (("_permit", .val (.ctor "Permit" [])) :: early' v A Q label) =
    stmts (handlerCtx fm A rank) t (ready' v A Q label) := by
  let G := handlerCtx fm A rank
  have hG : G = handlerCtx fm A rank := rfl
  have c1 : assoc "SCORE_DURATION" G.consts = some (.ctor "metric" []) := rfl
  have c2 : assoc "SCORE_CANDIDATES_IN" G.consts = some (.ctor "metric" []) := rfl
  have c3 : assoc "InFlightGuard" G.consts = some (.ctor "InFlightGuard" []) := rfl
  have m1 : assoc "model" G.meths = some fun vs => match vs with
    | [.ctor "UserDebiasStore" [.bool alt]] => .ok (optV id (if alt then A.user_alt.join else A.user.join)) | _ => .stuck "model" := rfl
  have m2 : assoc "changed_at_ms" G.meths = some fun _ => .ok (u64 A.changed_at) := rfl
  have f1 : assoc "Timer::new" G.fns = some fun _ => .ok (.ctor "Timer" [], [none]) := rfl
  obtain ⟨rf, e, h1⟩ : ∃ rf, Q.value = .struct "RankRequest" rf ∧ assoc "candidates" rf = some (.list (Q.lines)) :=
    let ⟨rf, e, _, _, c⟩ := Q.has; ⟨rf, e, c⟩
  rw [← hG]
  unfold middle ready'
  have hq : ScoringInputs.look "req" (early' v A Q label) = some (.val Q.value) := rfl
  have hl : ScoringInputs.look "model_id" (early' v A Q label) = some (.val label) := rfl
  have hs : ScoringInputs.look "self" (early' v A Q label) = some (.val (serviceV v A)) := rfl
  have hn : ScoringInputs.look "Timer::new" (early' v A Q label) = none := rfl
  rw [e] at hq
  generalize early' v A Q label = E at *
  have a6 : ∀ s : Env α, eval G (part 6 (items Src.handler)) s = .ok unit s := by intro s; simp [part, items, Src.handler, sir]
  have a7 : ∀ s : Env α, eval G (part 7 (items Src.handler)) s = .ok unit s := by intro s; simp [part, items, Src.handler, sir]
  have a8 : ∀ s : Env α, eval G (rhs (part 8 (items Src.handler))) s = .ok (.ctor "InFlightGuard" []) s := by intro s; simp [rhs, part, items, Src.handler, sir, c3]
  have a9 : ∀ x y, eval G (rhs (part 9 (items Src.handler))) (("_guard", x) :: ("_permit", y) :: E) = .ok (.ctor "Timer" []) (("_guard", x) :: ("_permit", y) :: E) := by
    intro x y; simp [rhs, part, items, Src.handler, sir, c1, f1, hl, hn]
  have a10 : ∀ x y z, eval G (rhs (part 10 (items Src.handler))) (("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) =
      .ok (.int .usize Q.lines.length) (("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) := by
    intro x y z; simp [rhs, part, items, Src.handler, sir, hq, h1]
  have a11 : ∀ x y z, eval G (part 11 (items Src.handler)) (("num_candidates", .val (.int .usize Q.lines.length)) :: ("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) =
      .ok unit (("num_candidates", .val (.int .usize Q.lines.length)) :: ("_timer", x) :: ("_guard", y) :: ("_permit", z) :: E) := by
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

/-- **The whole method.** Without a permit it refuses and does not call `rank`. With one it sends what `rank` returns. -/
theorem handler_message (ans : Answered (rank [Q.value, v.enc (debiasV A)])) : handlerFn fm A rank [serviceV v A, .ctor "Request" [Q.value]] =
    match (if A.permit then handled A (rank [Q.value, v.enc (debiasV A)]) else .ok refused) with
    | .ok a => .ok (a, [none, none])
    | .panic => .panic
    | .stuck w => .stuck w := by
  have shape : ∃ n ps rt, Src.handler = .fn n ps rt (.blk (firstPart (middle lastPart))) ∧ safe (.blk (firstPart (middle lastPart))) = true ∧
      ScoringInputs.frame ps [serviceV v A, .ctor "Request" [Q.value]] = some [("self", .val (serviceV v A)), ("request", .val (.ctor "Request" [Q.value]))] ∧
      ScoringInputs.finals ps [("self", .val (serviceV v A)), ("request", .val (.ctor "Request" [Q.value]))] = some [none, none] := ⟨_, _, _, rfl, by decide +kernel, rfl, rfl⟩
  obtain ⟨n, ps, rt, e0, e1, e2, e3⟩ := shape
  obtain ⟨label, first⟩ := first_message (fm := fm) (A := A) (rank := rank) (v := v) (Q := Q) (middle lastPart)
  have last := last_run (fm := fm) (A := A) (rank := rank) (s := ready' v A Q label) (Q := Q.value) (C := v.enc (debiasV A)) (label := label) rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨tail', ht'⟩ : ∃ tl, early' v A Q label = tl ++ [("request", .val (.ctor "Request" [Q.value])), ("self", .val (serviceV v A))] :=
    ⟨[("viewer_id", .val (u64 Q.viewer)), ("model_id", .val label), ("value_model_id", .val (.str Q.model)), ("req", .val Q.value)], rfl⟩
  obtain ⟨tail, ht⟩ : ∃ tl, ready' v A Q label = tl ++ [("request", .val (.ctor "Request" [Q.value])), ("self", .val (serviceV v A))] := by
    exact ⟨[("ctx", .val (v.enc (debiasV A))), ("num_candidates", .val (.int .usize Q.lines.length)), ("_timer", .val (.ctor "Timer" [])),
      ("_guard", .val (.ctor "InFlightGuard" [])), ("_permit", .val (.ctor "Permit" []))] ++ tail', by unfold ready'; rw [ht']; rfl⟩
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
    rw [middle_message]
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
        have := drops (("top", .val (.list us)) :: ("result", .val (.list vs)) :: tail) ("request", .val (.ctor "Request" [Q.value])) ("self", .val (serviceV v A))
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
end

/-- The message. -/
def asked (r : Message α) : Asked α := ⟨r.seen, r.viewerId, "dpp", r.rows.map RequestPathProof.Row.enc,
  let ⟨rf, e, _, a, b, _, _, c⟩ := seen_fields r; ⟨rf, e, a, b, c⟩⟩

/-- **The parsed method around the parsed `rank`, on the message, when `rank` returns rows.** It has a permit, and the sort of a copy for the log ends. Then these
rows are sent back, in the order of `rank`. -/
theorem method_answers {fm : FloatModel α} {A : Around α} {O : Outside α} {v : Server α} {r : Message α} {rows : List (OutcomeProof.Row α)} (permit : A.permit = true)
    (run : rankFn fm O [r.seen, v.enc (debiasV A)] = .ok (.ctor "Ok" [.list (rows.map OutcomeProof.Row.enc)], [none, none]))
    (sorts : ∃ l, A.sorts order (rows.map OutcomeProof.Row.enc) = .ok l) :
    handlerFn fm A (rankFn fm O) [serviceV v A, .ctor "Request" [r.seen]] = .ok (sentBack rows, [none, none]) := by
  obtain ⟨l, so⟩ := sorts
  have h := handler_message (fm := fm) (A := A) (rank := rankFn fm O) (v := v) (Q := asked r) (by show Answered (rankFn fm O [r.seen, _]); rw [run]; trivial)
  rw [show (asked r).value = r.seen from rfl, run, permit] at h
  simp only [ite_true, handled, so] at h
  exact h

end RoundTripProof
