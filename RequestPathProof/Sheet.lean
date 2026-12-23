import RequestPathProof.Payload

/-! `candidate_payload` as a whole: its bytes hold `sheetOf`. -/
namespace RequestPathProof
open Bridge
open ForYou.Scoring (Arith Post')
open LocalValueProof (sourceV)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} (fm : FloatModel α)

variable [Arith α]
theorem coerce_topics (T : Option (Val α)) : coerce (Rs.ty "Option" ((Rs.ty "PostTopics" Rs.nil).addr.cons Rs.nil)) (optV id T) = optV id T := by
  cases T with
  | none => rfl
  | some v => cases v with
    | int t n => cases t <;> rfl
    | _ => rfl

/-- **The parsed `candidate_payload`.** -/
theorem payload_run (E : Elsewhere α) {fc : List (String × Val α)} {c : Post' α} {x : Extras α} (h : Carries fc c x) (d p k : Bool) (T : Option (Val α)) (l : Labels)
    (nc : String) (s : Env α) :
    payloadFn fm E [.val (.struct nc fc), .val (.bool d), .val (.bool p), .val (.bool k), .val (optV id T), .val l.enc] s =
      .ok (sheetOf E { debias := d, pacing := p, dedup := k } (.struct nc fc) x T l).bytes s := by
  let q : Sheet α := { sheetOf E { debias := d, pacing := p } (.struct nc fc) x T l with quoted := if d || k then x.quoted.getD 0 else 0 }
  let v : Val α := if d || k then sourceV x.quoted else u64 0
  have g := gate_run fm E h d p k nc q v l.enc (optV id T)
  have b := start_run fm E h d p k T l nc (gateOf Src.candidatePayload) (.cons (.mcall (.var "payload") "encode_to_vec" .nil .nil) .nil)
  have t1 : typed v = u64 q.quoted := by simp only [v, q]; by_cases o : (d || k) = true <;> simp only [o, ite_true, ite_false, Bool.false_eq_true] <;> first | exact typed_source _ | rfl
  have t2 : blankV v = decide (q.quoted = 0) := by simp only [v, q]; by_cases o : (d || k) = true <;> simp only [o, ite_true, ite_false, Bool.false_eq_true] <;> first | exact blank_source _ | rfl
  have r : (if k then (both x).foldl Sheet.add q else q) = sheetOf E { debias := d, pacing := p, dedup := k } (.struct nc fc) x T l := by
    cases k <;> simp [q, fold_add, sheetOf]
  have qk : (if k then (both x).foldl Sheet.add q else q).quoted = q.quoted := by cases k <;> simp [fold_add]
  have en := encode_sheet (if k then (both x).foldl Sheet.add q else q) v (by rw [qk]; exact t1) (by rw [qk]; exact t2)
  rw [r] at en g
  have two : ∀ s, stmts (payloadCtx fm E) (.cons (gateOf Src.candidatePayload) (.cons (.mcall (.var "payload") "encode_to_vec" .nil .nil) .nil)) s =
      (eval (payloadCtx fm E) (gateOf Src.candidatePayload) s).bind fun _ s => eval (payloadCtx fm E) (.mcall (.var "payload") "encode_to_vec" .nil .nil) s := fun _ => rfl
  rw [two, g] at b
  have whole : Src.candidatePayload = .fn "candidate_payload" _ _ (.blk (prefixOf Src.candidatePayload (.cons (gateOf Src.candidatePayload)
    (.cons (.mcall (.var "payload") "encode_to_vec" .nil .nil) .nil)))) := rfl
  have run : eval (payloadCtx fm E) (.blk (prefixOf Src.candidatePayload (.cons (gateOf Src.candidatePayload)
      (.cons (.mcall (.var "payload") "encode_to_vec" .nil .nil) .nil))))
      [("labels", l.enc), ("topics", optV id T), ("content_dedup_inputs", .bool k), ("pacing", .bool p), ("debias", .bool d), ("candidate", .struct nc fc)] =
      .ok (sheetOf E { debias := d, pacing := p, dedup := k } (.struct nc fc) x T l).bytes
        [("labels", l.enc), ("topics", optV id T), ("content_dedup_inputs", .bool k), ("pacing", .bool p), ("debias", .bool d), ("candidate", .struct nc fc)] := by
    rw [eval, b]
    simp [desk, eval, find, args, rd, need, payloadCtx, assoc, en, Res.pop, popTo]
  rw [payloadFn, whole]
  generalize Rs.blk _ = body at run
  have c1 := coerce_topics (α := α)
  have r1 : ∀ s, rd fm s (optV id T) = some (optV id T) := by intro s; cases T <;> rfl
  have f1 : (payloadCtx fm E).fm = fm := rfl
  have f3 : Ctx.mk fm (payloadCtx fm E).consts (payloadCtx fm E).fns (payloadCtx fm E).meths (payloadCtx fm E).decls [] "Self" = payloadCtx fm E := rfl
  clear whole two b g en r qk t1 t2
  simp only [Labels.enc, Sheet.bytes] at run ⊢
  simp [rust, f1, f3, r1, c1, run]

end RequestPathProof
