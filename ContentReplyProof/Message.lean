import ContentReplyProof.Link

/-!
What the ranker's texts read of the message that the home mixer makes.

The request of `RankReplyPath.lean` (`Call.enc`) has no original id, no quoted post and no media, so the text of content dedup has nothing to read in it. The message here is `RequestPathProof.Request.seen`,
with every field that `RequestShape::build` sets. One value goes to all functions that `rank` calls.

* `message_holds`: this message holds the posts in the sense of `RankContentDedup.lean`. No condition is left.
* The rest runs the functions of `rank` that read the request. `RoundTripProof/Message.lean` has the same facts for `rankFn`. They are proved again here, because that file is not finished.
-/
namespace ContentReplyProof
open Bridge (Rs Val FloatModel assoc u64 optV boolV)
open ScoringInputs (Fn Sent paramsV)
open ReplyPathProof
open ForYou.Scoring (Arith VmOut RankCand)
open RequestPathProof (Viewer)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

/-- `pb::RankRequest` and `pb::RankCandidate` as the home mixer makes them. -/
abbrev Wire := RequestPathProof.Request
abbrev Line := RequestPathProof.Row

/-- A row in the terms of `ReplyPathProof`. -/
def posted (x : Line α) : Sent α := (x.sheet.blank, x.rank)
def posts (r : Wire α) : List (Sent α) := r.rows.map posted
/-- The rows in the terms of `ContentProof`: ids, and the payload that the bytes decode to. -/
def keys (r : Wire α) : List (RankCand α) := r.rows.map RequestPathProof.Row.rank

/-! ## 1. Content dedup can read it -/

/-- The bytes of a row decode to its payload. That `decode` undoes `encode_to_vec` is part of `Sheet.bytes`. -/
theorem bytes_hold (x : Line α) : ContentProof.Decodes x.sheet.bytes x.rank.payload := by
  show ContentProof.Decodes (.ctor "Bytes" [.bool x.sheet.blank, .ctor "Ok" [x.sheet.enc]]) x.payload
  unfold RequestPathProof.Row.payload
  cases x.sheet.blank with
  | true => exact .empty _ _
  | false =>
    refine .message _ _ _ _ ?_
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The original of a repost is sent as a `u64`. For every other post the text writes the literal zero. -/
theorem source_cases (o : Option Nat) : LocalValueProof.sourceV o = (u64 (o.getD 0) : Val α) ∨ (o.getD 0 = 0 ∧ (LocalValueProof.sourceV o : Val α) = .int .lit 0) := by
  cases o with
  | none => exact .inr ⟨rfl, rfl⟩
  | some n => exact .inl rfl

theorem line_holds (x : Line α) : ContentProof.Post x.enc x.rank := by
  refine .mk "pb::RankCandidate" _ x.rank x.sheet.bytes ?_ ?_ ?_ (bytes_hold x)
  · rfl
  · rcases source_cases (α := α) x.post.retweeted with h | ⟨z, h⟩
    · exact .inl (show some (LocalValueProof.sourceV x.post.retweeted) = _ from congrArg some h)
    · exact .inr ⟨z, show some (LocalValueProof.sourceV x.post.retweeted) = _ from congrArg some h⟩
  · rfl

/-- **Every message holds its own posts**, so what `RankContentDedup.lean` proves is about this request. -/
theorem message_holds (r : Wire α) : ContentProof.Message r.seen (keys r) := by
  refine .mk "RankRequest" _ (r.rows.map RequestPathProof.Row.enc) (keys r) ?_ ?_
  · rfl
  · exact ContentProof.posts_map RequestPathProof.Row.enc RequestPathProof.Row.rank r.rows fun x _ => line_holds x

/-! ## 2. The other functions that read it -/

theorem seen_fields (r : Wire α) : ∃ rf, r.seen = .struct "RankRequest" rf ∧ assoc "compute_value_model" rf = some (.bool true) ∧
    assoc "viewer_id" rf = some (u64 r.viewerId) ∧ assoc "viewer" rf = some (optV Viewer.sent r.viewer) ∧
    assoc "topic_request" rf = some (.bool r.topicRequest) ∧ assoc "candidates" rf = some (.list (r.rows.map RequestPathProof.Row.enc)) :=
  ⟨_, rfl, by simp [sir], by simp [sir], by simp [sir], by simp [sir], by simp [sir]⟩

/-- The parameters that a server with a config takes: those for the viewer that was sent, and else the anonymous ones. -/
def tableFor (O : Outside α) (r : Wire α) : List (String × Val α) := match r.viewer with
  | some w => O.resolve w.sent
  | none => O.anonymous

theorem resolve_message (fm : FloatModel α) (O : Outside α) (r : Wire α) :
    resolveFn fm O [r.seen, .some configV] = .ok (paramsO (some (tableFor O r)), [none, none]) := by
  obtain ⟨rf, e, -, id, h, -, -⟩ := seen_fields r
  rw [e]
  unfold tableFor
  cases w : r.viewer <;> rw [w] at h <;> simp [resolveFn, sir, Src.resolveParams, optV, paramsO, configV, paramsV, h]

theorem enabled_message (fm : FloatModel α) (r : Wire α) {t : List (String × Val α)} {k : Switches α} (h : Has t k) :
    enabledFn fm [r.seen, paramsO (some t)] = .ok (.bool (dppOn (some k) r.topicRequest), [none, none]) := by
  obtain ⟨rf, e, -, -, -, tp, -⟩ := seen_fields r
  rw [e]
  have hd := h.dpp
  have hx := h.topic_dpp
  simp only [dppOn]
  generalize k.dpp = d at hd ⊢
  generalize k.topic_dpp = x at hx ⊢
  cases z : r.topicRequest <;> rw [z] at tp <;> cases d <;> cases x <;>
    simp [enabledFn, sir, Src.dppEnabled, optV, paramsO, paramsV, hd, hx, tp, ScoringInputs.enclose, boolV]

theorem served_message (fm : FloatModel α) (r : Wire α) (vm : Option (VmOut α)) :
    ScoringInputs.servedFn fm [r.seen, modelV vm] = .ok (slotsV (before vm (posts r)), [none, none]) := by
  cases vm with
  | some v => simp only [modelV, optV, ScoringInputs.served_some, before, slotsV, List.map_map]; rfl
  | none =>
    obtain ⟨rf, e, -, -, -, -, cs⟩ := seen_fields r
    rw [e]
    simp [ScoringInputs.servedFn, sir, ScoringInputs.Src.servedPreDpp, modelV, optV, before, slotsV, cs, posts]
    generalize hf : ScoringInputs.enclose _ _ = f
    rw [ScoringInputs.mapF_pure (f := f) (g := fun c : Line α => optV .flt c.score)]
    · simp [sir]; intros; rfl
    · intro c; subst hf; simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc]

/-- `ReplyPathProof.numbered_rows` for the rows of the message, if the value model is long enough. -/
theorem numbered_lines {f : ScoringInputs.Fun α} {s : ScoringInputs.Env α} {vm : Option (VmOut α)}
    (good : ∀ i (c : Line α) (x : α), CoversAt vm i → f [.tup [.int .usize (i : Int), .tup [c.enc, .flt x]]] s = .ok (rowAt' vm i (posted c) x).enc s)
    (cs : List (Line α)) : ∀ (l : List α) (i : Nat), (∀ j < min cs.length l.length, CoversAt vm (i + j)) →
    ScoringInputs.mapF f (numbered i (List.zipWith (fun a b => .tup [RequestPathProof.Row.enc a, .flt b]) cs l)) s =
      .ok ((rowsFrom vm i (cs.map posted) l).map OutcomeProof.Row.enc) s := by
  induction cs with
  | nil => intro l i _; simp [numbered, ScoringInputs.mapF, rowsFrom]
  | cons c cs h =>
    intro l i a
    cases l with
    | nil => simp [numbered, ScoringInputs.mapF, rowsFrom]
    | cons x l =>
      have a0 : CoversAt vm i := a 0 (by simp)
      have b : ∀ j < min cs.length l.length, CoversAt vm (i + 1 + j) := by
        intro j hj
        have := a (j + 1) (by simp; omega)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this
      simp only [List.zipWith_cons_cons, List.map_cons, numbered, ScoringInputs.mapF, rowsFrom]
      rw [good i c x a0]; simp only [ScoringInputs.Res.bind]; rw [h l (i + 1) b]

/-- **The parsed `ranked_candidates` on the message**: one row for each post that has a score. -/
theorem rows_message (fm : FloatModel α) (r : Wire α) (l : List α) (vm : Option (VmOut α)) (long : Covers vm (min r.rows.length l.length)) :
    rowsFn fm [r.seen, .list (l.map .flt), modelV vm] = .ok (.list ((rowsOf vm (posts r) l).map OutcomeProof.Row.enc), [none, none, none]) := by
  obtain ⟨rf, e, -, -, -, -, hc⟩ := seen_fields r
  rw [e]
  unfold posts
  generalize r.rows = cs at hc long ⊢
  have long := covers_each.mp long
  suffices key : ∀ X, X = .ok (.list ((rowsOf vm (cs.map posted) l).map OutcomeProof.Row.enc), [none, none, none]) →
      rowsFn fm [.struct "RankRequest" rf, .list (l.map .flt), modelV vm] = X from key _ rfl
  intro X yes
  simp [rowsFn, sir, Src.rankedCandidates, hc]
  generalize hf : ScoringInputs.enclose _ _ = f
  generalize hs : (_ :: _ : ScoringInputs.Env α) = s
  have good : ∀ i (c : Line α) (x : α), CoversAt vm i →
      f [.tup [.int .usize (i : Int), .tup [c.enc, .flt x]]] s = .ok (rowAt' vm i (posted c) x).enc s := by
    intro i c x h
    subst hf; subst hs
    cases vm with
    | none => simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc, modelV, rowAt', OutcomeProof.Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV, optV, posted, RequestPathProof.Row.rank]
    | some v =>
      obtain ⟨h1, h2⟩ := h v rfl
      obtain ⟨⟨we, sc⟩, db, th⟩ := v
      cases th with
      | none => simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc, modelV, rowAt', OutcomeProof.Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV, optV, posted,
          RequestPathProof.Row.rank, ScoringInputs.outputV, at_map, List.getElem?_eq_getElem h1]
      | some hs => simp [ScoringInputs.enclose, sir, RequestPathProof.Row.enc, modelV, rowAt', OutcomeProof.Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV, optV, posted,
          RequestPathProof.Row.rank, ScoringInputs.outputV, at_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (h2 hs rfl), headsV, headV]
  have go := numbered_lines good cs l 0
  simp only [Nat.zero_add] at go
  rw [yes, go long]; subst hs; simp [sir, rowsOf]

/-- The first three statements of `rank` on the message, for a server with a config. -/
theorem start_message {fm : FloatModel α} {O : Outside α} {F : Fn α} {v : Server α} {r : Wire α} {D : Val α} {k : Switches α} (on : v.config = true) (h : Has (tableFor O r) k) (c t : Rs) :
    stmts (ctxWith fm O F) (opening c t) [("ctx", .val (v.enc D)), ("req", .val r.seen)] =
      stmts (ctxWith fm O F) (.cons c t) (start r.seen (paramsO (some (tableFor O r))) (ctxFields v D) true (dppOn (some k) r.topicRequest)) := by
  have a := resolve_message fm O r
  have en := enabled_message fm r h
  have b1 : assoc "resolve_params" (ctxWith fm O F).fns = some (resolveFn fm O) := rfl
  have b2 : assoc "dpp_enabled" (ctxWith fm O F).fns = some (enabledFn fm) := rfl
  obtain ⟨rf, e, h1, -⟩ := seen_fields r
  generalize dppOn (some k) r.topicRequest = d at *
  generalize paramsO (some (tableFor O r)) = p at *
  rw [e] at a en ⊢
  have e0 : eval (ctxWith fm O F) (rhs (part 0 (items Src.rank))) [("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok p [("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    obtain ⟨dp, sid, cf⟩ := v
    obtain rfl : cf = true := on
    simp [rhs, part, items, Src.rank, sir, Server.enc, b1, a]
  have e1 : eval (ctxWith fm O F) (rhs (part 1 (items Src.rank))) [("params", .val p), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok (.bool true) [("params", .val p), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    simp [rhs, part, items, Src.rank, sir, h1]
  have e2 : ∀ w, eval (ctxWith fm O F) (rhs (part 2 (items Src.rank))) [("compute_value_model", .val w), ("params", .val p), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] =
      .ok (.bool d) [("compute_value_model", .val w), ("params", .val p), ("ctx", .val (v.enc D)), ("req", .val (.struct "RankRequest" rf))] := by
    intro w; simp [rhs, part, items, Src.rank, sir, b2, en]
  unfold opening
  rw [let_step, e0]; simp only [ScoringInputs.Res.bind]
  rw [let_step, e1]; simp only [ScoringInputs.Res.bind]
  rw [let_step, e2]; rfl

end ContentReplyProof
