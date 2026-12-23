import RankRequestPath
import ReplyPathProof.Round

/-!
The parsed `rank` on the message of the home mixer.

`ReplyPathProof` runs it on an encoding with fewer fields (`Call.enc`). Here it gets `Request.seen`: every field that `RequestShape::build` sets. The steps
that take any request value are reused. Those that read the request are proved again for the message.
-/
namespace RoundTripProof
open Bridge (Rs Val FloatModel assoc u64 u32V i64V usz optV boolV)
open ScoringInputs (Ans Fn Sent paramsV)
open ReplyPathProof
open ForYou.Scoring (Arith VmOut)
open RequestPathProof (Viewer)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

/-- `pb::RankRequest` and `pb::RankCandidate` as the home mixer makes them. -/
abbrev Message := RequestPathProof.Request
abbrev Line := RequestPathProof.Row

/-- The posts of a message in the terms of the ranker's proofs. -/
def posts (r : Message α) : List (Sent α) := r.req.candidates
/-- What the ranker's proofs read of the message besides its value. -/
def asCall (r : Message α) : Call α := { core := r.req, model_id := "dpp", compute := true, dpp := none }
def Line.posted (x : Line α) : Sent α := (x.sheet.blank, x.rank)
theorem posts_eq (r : Message α) : posts r = r.rows.map Line.posted := rfl

/-- What the texts read of the message. -/
theorem seen_fields (r : Message α) : ∃ rf, r.seen = .struct "RankRequest" rf ∧ assoc "compute_value_model" rf = some (.bool true) ∧
    assoc "value_model_id" rf = some (.str "dpp") ∧ assoc "viewer_id" rf = some (u64 r.viewerId) ∧ assoc "viewer" rf = some (optV Viewer.sent r.viewer) ∧
    assoc "topic_request" rf = some (.bool r.topicRequest) ∧ assoc "candidates" rf = some (.list (r.rows.map RequestPathProof.Row.enc)) :=
  ⟨_, rfl, by simp [sir], by simp [sir], by simp [sir], by simp [sir], by simp [sir], by simp [sir]⟩

/-! ## 1. The functions that read the request -/

/-- The parameters for a message: none without a config, those of the viewer context that was sent, and else the anonymous ones. -/
def tableOf (O : Outside α) (v : Server α) (r : Message α) : Option (List (String × Val α)) :=
  if v.config then some (match r.viewer with | some w => O.resolve w.sent | none => O.anonymous) else none

theorem resolve_message (fm : FloatModel α) (O : Outside α) (v : Server α) (r : Message α) :
    resolveFn fm O [r.seen, if v.config then .some configV else .none] = .ok (paramsO (tableOf O v r), [none, none]) := by
  obtain ⟨rf, e, -, -, id, h, -, -⟩ := seen_fields r
  rw [e]
  unfold tableOf
  cases v.config <;> cases w : r.viewer <;> rw [w] at h <;>
    simp [resolveFn, sir, Src.resolveParams, optV, paramsO, configV, paramsV, h]

theorem enabled_message (fm : FloatModel α) (r : Message α) {t : Option (List (String × Val α))} {k : Option (Switches α)} (h : Holding t k) :
    enabledFn fm [r.seen, paramsO t] = .ok (.bool (dppOn k r.topicRequest), [none, none]) := by
  obtain ⟨rf, e, -, -, -, -, tp, -⟩ := seen_fields r
  rw [e]
  match t, k, h with
  | none, none, _ => simp [enabledFn, sir, Src.dppEnabled, optV, paramsO, dppOn]
  | some t, some k, h =>
    have hd := h.dpp
    have hx := h.topic_dpp
    simp only [dppOn]
    generalize k.dpp = d at hd ⊢
    generalize k.topic_dpp = x at hx ⊢
    cases z : r.topicRequest <;> rw [z] at tp <;> cases d <;> cases x <;>
      simp [enabledFn, sir, Src.dppEnabled, optV, paramsO, paramsV, hd, hx, tp, ScoringInputs.enclose, boolV]

theorem served_message (fm : FloatModel α) (r : Message α) (vm : Option (VmOut α)) :
    ScoringInputs.servedFn fm [r.seen, modelV vm] = .ok (slotsV (before vm (posts r)), [none, none]) := by
  cases vm with
  | some v => simp only [modelV, optV, ScoringInputs.served_some, before, slotsV, List.map_map]; rfl
  | none =>
    obtain ⟨rf, e, -, -, -, -, -, cs⟩ := seen_fields r
    rw [e]
    simp [ScoringInputs.servedFn, sir, ScoringInputs.Src.servedPreDpp, modelV, optV, before, slotsV, cs, posts_eq]
    generalize hf : ScoringInputs.enclose _ _ = f
    rw [ScoringInputs.mapF_pure (f := f) (g := fun c : Line α => optV .flt c.score)]
    · simp [sir]; intros; rfl
    · intro c; subst hf; simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc]

/-- `ReplyPathProof.numbered_rows` for the rows of the message, with the same proof. -/
theorem numbered_lines {f : ScoringInputs.Fun α} {s : ScoringInputs.Env α} {vm : Option (VmOut α)}
    (good : ∀ i (c : Line α) (x : α), CoversAt vm i → f [.tup [.int .usize (i : Int), .tup [c.enc, .flt x]]] s = .ok (rowAt' vm i (Line.posted c) x).enc s)
    (bad : ∀ i (c : Line α) (x : α), ¬ CoversAt vm i → f [.tup [.int .usize (i : Int), .tup [c.enc, .flt x]]] s = .panic)
    (cs : List (Line α)) : ∀ (l : List α) (i : Nat),
    ((∀ j < min cs.length l.length, CoversAt vm (i + j)) → ScoringInputs.mapF f (numbered i (List.zipWith (fun a b => .tup [RequestPathProof.Row.enc a, .flt b]) cs l)) s =
      .ok ((rowsFrom vm i (cs.map Line.posted) l).map OutcomeProof.Row.enc) s) ∧
    ((¬ ∀ j < min cs.length l.length, CoversAt vm (i + j)) → ScoringInputs.mapF f (numbered i (List.zipWith (fun a b => .tup [RequestPathProof.Row.enc a, .flt b]) cs l)) s =
      .panic) := by
  induction cs with
  | nil => intro l i; simp [numbered, ScoringInputs.mapF, rowsFrom]
  | cons c cs h =>
    intro l i
    cases l with
    | nil => simp [numbered, ScoringInputs.mapF, rowsFrom]
    | cons x l =>
      obtain ⟨h1, h2⟩ := h l (i + 1)
      have split : (∀ j < min (c :: cs).length (x :: l).length, CoversAt vm (i + j)) ↔
          CoversAt vm i ∧ ∀ j < min cs.length l.length, CoversAt vm (i + 1 + j) := by
        constructor
        · intro a; exact ⟨a 0 (by simp), fun j hj => by have := a (j + 1) (by simp; omega); rwa [show i + (j + 1) = i + 1 + j by omega] at this⟩
        · rintro ⟨a, b⟩ j hj
          cases j with
          | zero => exact a
          | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact b j (by simp at hj; omega)
      rw [split]
      simp only [List.zipWith_cons_cons, List.map_cons, numbered, ScoringInputs.mapF, rowsFrom]
      constructor
      · rintro ⟨a, b⟩
        rw [good i c x a]; simp only [ScoringInputs.Res.bind]; rw [h1 b]
      · intro n
        by_cases a : CoversAt vm i
        · rw [good i c x a]; simp only [ScoringInputs.Res.bind]; rw [h2 fun b => n ⟨a, b⟩]
        · rw [bad i c x a]; rfl

/-- **The parsed `ranked_candidates` on the message.** -/
theorem rows_message (fm : FloatModel α) (r : Message α) (l : List α) (vm : Option (VmOut α)) : rowsFn fm [r.seen, .list (l.map .flt), modelV vm] =
    match reply vm (posts r) l with
    | .ok r => .ok (.list (r.map OutcomeProof.Row.enc), [none, none, none]) | .panic => .panic | .stuck w => .stuck w := by
  obtain ⟨rf, e, -, -, -, -, -, hc⟩ := seen_fields r
  rw [e, posts_eq]
  generalize r.rows = cs at hc
  have key : ∀ X, ((∀ i < min cs.length l.length, CoversAt vm i) → X = .ok (.list ((rowsOf vm (cs.map Line.posted) l).map OutcomeProof.Row.enc), [none, none, none])) →
      ((¬ ∀ i < min cs.length l.length, CoversAt vm i) → X = .panic) → rowsFn fm [.struct "RankRequest" rf, .list (l.map .flt), modelV vm] = X := by
    intro X yes no
    simp [rowsFn, sir, Src.rankedCandidates, hc]
    generalize hf : ScoringInputs.enclose _ _ = f
    generalize hs : (_ :: _ : ScoringInputs.Env α) = s
    have good : ∀ i (c : Line α) (x : α), CoversAt vm i →
        f [.tup [.int .usize (i : Int), .tup [c.enc, .flt x]]] s = .ok (rowAt' vm i (Line.posted c) x).enc s := by
      intro i c x h
      subst hf; subst hs
      cases vm with
      | none => simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc, modelV, rowAt', OutcomeProof.Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV, optV, Line.posted, RequestPathProof.Row.rank]
      | some v =>
        obtain ⟨h1, h2⟩ := h v rfl
        obtain ⟨⟨we, sc⟩, db, th⟩ := v
        cases th with
        | none => simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc, modelV, rowAt', OutcomeProof.Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV, optV, Line.posted,
            RequestPathProof.Row.rank, ScoringInputs.outputV, at_map, List.getElem?_eq_getElem h1]
        | some hs => simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc, modelV, rowAt', OutcomeProof.Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV, optV, Line.posted,
            RequestPathProof.Row.rank, ScoringInputs.outputV, at_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (h2 hs rfl), headsV, headV]
    have bad : ∀ i (c : Line α) (x : α), ¬ CoversAt vm i → f [.tup [.int .usize (i : Int), .tup [c.enc, .flt x]]] s = .panic := by
      intro i c x h
      subst hf; subst hs
      cases vm with
      | none => exact absurd (fun v e => by cases e) h
      | some v =>
        obtain ⟨⟨we, sc⟩, db, th⟩ := v
        by_cases h1 : i < we.length
        · cases th with
          | none => exact absurd (fun w e => by cases e; exact ⟨h1, fun a b => by cases b⟩) h
          | some hs =>
            have h2 : ¬ i < hs.length := fun h2 => h fun w e => by cases e; exact ⟨h1, fun a b => by cases b; exact h2⟩
            simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc, modelV, optV, ScoringInputs.outputV, at_map, List.getElem?_eq_getElem h1, List.getElem?_eq_none (Nat.le_of_not_lt h2)]
        · simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc, modelV, optV, ScoringInputs.outputV, at_map, List.getElem?_eq_none (Nat.le_of_not_lt h1)]
    have go := numbered_lines good bad cs l 0
    simp only [Nat.zero_add] at go
    by_cases h : ∀ i < min cs.length l.length, CoversAt vm i
    · rw [yes h, go.1 h]; subst hs; simp [sir, rowsOf]
    · rw [no h, go.2 h]; simp [sir]
  unfold reply
  rw [List.length_map]
  by_cases h : Covers vm (min cs.length l.length)
  · rw [ite_eq_left h]; exact key _ (fun _ => rfl) fun n => absurd (covers_each.mp h) n
  · rw [ite_eq_right h]; exact key _ (fun n => absurd (covers_each.mpr n) h) fun _ => rfl

/-! ## 2. `rank` -/

section
variable {fm : FloatModel α} {O : Outside α} {v : Server α} {r : Message α} {D : Val α} {k : Option (Switches α)}

/-- The value model gives `vm` for this message. -/
def Computes (O : Outside α) (v : Server α) (r : Message α) (D : Val α) (vm : Option (VmOut α)) : Prop :=
  O.compute [r.seen, paramsO (tableOf O v r), if v.config then .some (.ctor "AuthorRules" []) else .none, .bool true, D] = .ok (modelV vm, [none, none, none, none, none])

/-- `ReplyPathProof.start_run` for the message. It asks for the value model itself, so `ComputeValueModel` is not read. -/
theorem start_message (h : Holding (tableOf O v r) k) (c t : Rs) : stmts (rankCtx fm O) (opening c t) [("ctx", .val (v.enc D)), ("req", .val r.seen)] =
    stmts (rankCtx fm O) (.cons c t) (start r.seen (paramsO (tableOf O v r)) (ctxFields v D) true (dppOn k r.topicRequest)) := by
  have a := resolve_message fm O v r
  have en := enabled_message fm r h
  have b1 : assoc "resolve_params" (rankCtx fm O).fns = some (resolveFn fm O) := rfl
  have b2 : assoc "dpp_enabled" (rankCtx fm O).fns = some (enabledFn fm) := rfl
  obtain ⟨rf, e, h1, -⟩ := seen_fields r
  generalize dppOn k r.topicRequest = on at *
  generalize tableOf O v r = p at *
  rw [e] at a en ⊢
  have e0 : eval (rankCtx fm O) (rhs (part 0 (items Src.rank))) [("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok (paramsO p) [("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    obtain ⟨dp, sid, cf⟩ := v
    cases cf <;> simp at a <;> simp [rhs, part, items, Src.rank, sir, Server.enc, b1, a]
  have e1 : eval (rankCtx fm O) (rhs (part 1 (items Src.rank))) [("params", .val (paramsO p)), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok (.bool true) [("params", .val (paramsO p)), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    simp [rhs, part, items, Src.rank, sir, h1]
  have e2 : ∀ w, eval (rankCtx fm O) (rhs (part 2 (items Src.rank))) [("compute_value_model", .val w), ("params", .val (paramsO p)), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok (.bool on) [("compute_value_model", .val w), ("params", .val (paramsO p)), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    intro w; simp [rhs, part, items, Src.rank, sir, b2, en]
  unfold opening
  rw [let_step, e0]; simp only [ScoringInputs.Res.bind]
  rw [let_step, e1]; simp only [ScoringInputs.Res.bind]
  rw [let_step, e2]; rfl

theorem message_facts (h : Holding (tableOf O v r) k) {vm : Option (VmOut α)} (c : Computes O v r D vm) :
    Facts fm O k v.config true r.seen (paramsO (tableOf O v r)) D (posts r) vm where
  model := c
  served := served_message fm r vm
  demotion l := by rw [demotion_run fm O r.seen h l, on_slots]; cases demoted O k l <;> rfl
  dedup l := by rw [dedup_run fm O r.seen h l, on_slots]; cases deduped O k l <;> rfl
  critic l := by rw [critic_run fm O r.seen h l, on_slots]; cases criticised fm O k l <;> rfl
  rows l := rows_message fm r l vm

/-- **The parsed `rank` on the message, without DPP.** -/
theorem rank_message (h : Holding (tableOf O v r) k) (off : usesDpp v (asCall r) k = false) {vm : Option (VmOut α)} (c : Computes O v r D vm) :
    rankFn fm O [r.seen, v.enc D] = told (plain fm O k vm (posts r)) := by
  have H := message_facts (fm := fm) h c
  refine rank_call ?_
  unfold ordered
  generalize hs : start r.seen (paramsO (tableOf O v r)) (ctxFields v D) true (dppOn k r.topicRequest) = s
  obtain ⟨s2, e2⟩ : ∃ s2, s = s2 ++ [("ctx", .val (v.enc D)), ("req", .val r.seen)] :=
    ⟨[("dpp_enabled", .val (.bool (dppOn k r.topicRequest))), ("compute_value_model", .val (.bool true)), ("params", .val _)], hs.symm⟩
  have cfg : eval (rankCtx fm O) (.field (.var "ctx") "config") s = .ok (if v.config then .some configV else .none) s := by
    subst hs; simp [start, ctxFields, Server.enc, sir]
  have skip : eval (rankCtx fm O) (part 3 (items Src.rank)) s = .ok unit s := by subst hs; exact skip_run (q := asCall r) _ _ _ off
  rw [start_message h, hs]
  show closes (stmts _ (.cons _ (.cons (.letS (.var "value_model") .nil _ .nil) _)) _) _ _
  rw [any_step rfl, skip]
  simp only [ScoringInputs.Res.bind]
  show closes (stmts _ (shared (.field (.var "ctx") "config") (.cons (part 9 (items Src.rank)) (.cons (part 10 (items Src.rank)) .nil))) _) _ _
  rw [shared_run H cfg (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (cx := ctxFields v D) (by subst hs; rfl) rfl
    (by subst hs; simp [called, start, ScoringInputs.look])]
  unfold plain
  cases chain fm O k (before vm (posts r)) with
  | panic | stuck _ => rfl
  | ok l =>
    obtain ⟨s', e⟩ := end_run H (s := s) (by subst hs; rfl) (by subst hs; rfl) l
    show closes (stmts _ (after 9 (items Src.rank)) _) _ (told (reply vm (posts r) (filled fm l)))
    rw [e]
    cases reply vm (posts r) (filled fm l) with
    | panic | stuck _ => rfl
    | ok r => rw [e2]; exact ⟨⟨s' ++ s2, by simp⟩, rfl⟩

/-! ## 3. Without a config -/

/-- The parsed `compute` without parameters, on any request that has a viewer field. -/
theorem compute_nothing (fm : FloatModel α) (H : ScoringInputs.Host α) (r : Message α) (D : Val α) (on : Bool) :
    ScoringInputs.computeFn fm H [r.seen, .none, ScoringInputs.rulesV on, .bool true, D] = .ok (.none, [none, none, none, none, none]) := by
  obtain ⟨rf, e, -, -, id, h, -, -⟩ := seen_fields r
  have t : ScoringInputs.tryFn fm H [r.seen, .none, ScoringInputs.rulesV on, D] = .ok (.ctor "Err" [.struct "Fallback"
      [("reason", .str "no_config"), ("detail", .str "")]], [none, none, none, none]) := by
    rw [e]
    cases on <;> simp [ScoringInputs.tryFn, sir, ScoringInputs.Src.computeOrFallback, ScoringInputs.entryCtx, ScoringInputs.enclose, ScoringInputs.fallbackFn,
      ScoringInputs.Src.fallbackNew, ScoringInputs.rulesV]
  rw [e] at t ⊢
  cases w : r.viewer <;> rw [w] at h <;>
    simp [ScoringInputs.computeFn, ScoringInputs.computeWith, sir, ScoringInputs.Src.compute, ScoringInputs.silent, List.replicate, t, id, h, optV]

/-- **No config and no DPP: `rank` copies the message.** One row for each post, in order, with the score that was sent, no weighted score and no heads. -/
theorem rank_copies {H : ScoringInputs.Host α} (link : O.compute = ScoringInputs.computeFn fm H) (c : v.config = false) (d : v.dpp = none) (r : Message α) (D : Val α) :
    rankFn fm O [r.seen, v.enc D] = .ok (.ctor "Ok" [.list ((copies fm (posts r)).map OutcomeProof.Row.enc)], [none, none]) := by
  have t : tableOf O v r = none := by simp [tableOf, c]
  have cp : Computes O v r D none := by
    unfold Computes; rw [t, link, c]; exact compute_nothing fm H r D false
  rw [rank_message (k := none) (by rw [t]; trivial) (by simp [usesDpp, d]) cp]
  have l : (filled fm (before none (posts r))).length = (posts r).length := by simp [filled, before]
  simp only [plain, chain_none, reply, l, Nat.min_self, (Even.none _).covers, ite_true, copies_eq, told]
end

end RoundTripProof
