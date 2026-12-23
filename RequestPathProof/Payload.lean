import RequestPathProof.Small

/-! `candidate_payload`, run from its text. -/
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

/-- `u64::try_from` on an integer. `Ok` and `Err` are read as `Some` and `None`, so `ok()` changes nothing. -/
def tryU64 : List (Arg α) → Env α → Res α (Val α)
  | [.val (.int _ n)], s => .ok (optV u64 (natOf n)) s
  | _, _ => .stuck "u64::try_from"
def sameFn : List (Arg α) → Env α → Res α (Val α)
  | [.val v], s => .ok v s
  | _, _ => .stuck "same"
/-- `Iterator::flatten` over options. -/
def flattenFn : List (Arg α) → Env α → Res α (Val α)
  | [.val (.list vs)], s => need ((catOptions vs).map .list) s "flatten"
  | _, _ => .stuck "flatten"
/-- A function of one value from elsewhere. -/
def outer (g : Val α → Val α) : List (Arg α) → Env α → Res α (Val α)
  | [.val v], s => .ok (g v) s
  | _, _ => .stuck "outer"
/-- `CandidatePayload::default()` -/
def blankSheet : Val α := Sheet.enc {}

def payloadCtx (E : Elsewhere α) : Ctx α where
  fm := fm
  fns := [("CandidatePayload::default", fun _ s => .ok blankSheet s), ("content_features::build", outer E.features),
    ("content_features::build_quoted", outer fun v => optV id (E.quotedFeatures v)), ("content_features_proto", outer E.wire), ("u64::try_from", tryU64)]
  meths := [("ok", false, sameFn), ("flatten", false, flattenFn), ("encode_to_vec", false, fun as s => match as with | [.val v] => .ok (encodeV v) s | _ => .stuck "encode")]
/-- The parsed `candidate_payload`. -/
def payloadFn (E : Elsewhere α) := callFn (payloadCtx fm E) "Self" Src.candidatePayload

theorem orZero (x : Option Nat) (s : Env α) [Arith α] : M.unwrapOr fm (optV u64 x) [.val (.int .lit 0)] s = .ok (sourceV x) s := by cases x <;> rfl
theorem orFalse (x : Option Bool) (s : Env α) : M.unwrapOr fm (optV boolV x) [.val (.bool false)] s = .ok (.bool (x.getD false)) s := by cases x <;> rfl

/-- The stack while the payload is filled. -/
def desk (P L T : Val α) (k p d : Bool) (nc : String) (fc : List (String × Val α)) : Env α :=
  [("payload", P), ("labels", L), ("topics", T), ("content_dedup_inputs", .bool k), ("pacing", .bool p), ("debias", .bool d), ("candidate", .struct nc fc)]

/-- One round of the loop over the media. -/
def Sheet.add (q : Sheet α) (m : Media) : Sheet α := { q with mediaIds := q.mediaIds ++ m.ids, md5s := q.md5s ++ m.md5s, sources := q.sources ++ m.sources }

/-- The loop, as a term of the text. -/
def loopOf : Rs → Rs
  | .fn _ _ _ (.blk b) => go b
  | _ => .nil
where go : Rs → Rs
  | .cons (.ite _ (.blk (.cons (.forE a b c) .nil)) _) _ => .forE a b c
  | .cons _ t => go t
  | _ => .nil

theorem options (x y : Option Media) : catOptions [optV (Media.enc (α := α)) x, optV Media.enc y] = some ((x.toList ++ y.toList).map Media.enc) := by
  cases x <;> cases y <;> rfl

theorem loop_run (E : Elsewhere α) {fc : List (String × Val α)} {c : Post' α} {x : Extras α} (h : Carries fc c x) (q : Sheet α) (v L T : Val α) (k p d : Bool) (nc : String) :
    eval (payloadCtx fm E) (loopOf Src.candidatePayload) (desk (.struct "CandidatePayload" (q.fields v)) L T k p d nc fc) =
      .ok .unit (desk (.struct "CandidatePayload" (((both x).foldl Sheet.add q).fields v)) L T k p d nc fc) := by
  have m1 := h.media
  have m2 := h.quotedMedia
  have o := options (α := α) x.media x.quotedMedia
  rw [show loopOf Src.candidatePayload = Rs.forE _ _ (Rs.blk _) from rfl]
  generalize hb : Rs.blk _ = body
  generalize hi : Rs.mcall _ "flatten" _ _ = it
  have step : ∀ (q : Sheet α) (m : Media), eval (payloadCtx fm E) body (("media", m.enc) :: desk (.struct "CandidatePayload" (q.fields v)) L T k p d nc fc) =
      .ok .unit (("media", m.enc) :: desk (.struct "CandidatePayload" ((q.add m).fields v)) L T k p d nc fc) := by
    intro q m
    subst hb
    simp [payloadCtx, rust, desk, Media.enc, Sheet.fields, Sheet.add]
  have list : eval (payloadCtx fm E) it (desk (.struct "CandidatePayload" (q.fields v)) L T k p d nc fc) =
      .ok (.list ((both x).map Media.enc)) (desk (.struct "CandidatePayload" (q.fields v)) L T k p d nc fc) := by
    subst hi
    simp [payloadCtx, rust, desk, m1, m2, flattenFn, o, both]
  clear hb hi
  have all : ∀ (ms : List Media) (q : Sheet α), forLoop (fun v s => match bindPat (payloadCtx fm E).fm s (.var "media") v with
          | .some (.some bs) => Res.pop s.length (eval (payloadCtx fm E) body (bs ++ s))
          | _ => .stuck "for") (ms.map Media.enc) (desk (.struct "CandidatePayload" (q.fields v)) L T k p d nc fc) =
      .ok .unit (desk (.struct "CandidatePayload" ((ms.foldl Sheet.add q).fields v)) L T k p d nc fc) := by
    intro ms
    induction ms with
    | nil => intro q; rfl
    | cons m ms ih =>
      intro q
      show (match Res.pop _ (eval (payloadCtx fm E) body (("media", m.enc) :: desk (.struct "CandidatePayload" (q.fields v)) L T k p d nc fc)) with
        | .ok _ s => _ | .cont s => _ | .brk s => _ | .ret v s => _ | .panic => _ | .stuck w => _) = _
      rw [step]
      exact ih _
  rw [eval, list]
  exact all (both x) q

theorem fold_add (ms : List Media) (q : Sheet α) : ms.foldl Sheet.add q =
    { q with mediaIds := q.mediaIds ++ ms.flatMap (·.ids), md5s := q.md5s ++ ms.flatMap (·.md5s), sources := q.sources ++ ms.flatMap (·.sources) } := by
  induction ms generalizing q with
  | nil => simp
  | cons m ms ih => simp [ih, Sheet.add]

/-! ## The bytes -/

theorem typed_opt {β : Type} (e : β → Val α) (x : Option β) : typed (optV e x) = optV e x := by cases x <;> rfl
theorem blank_opt {β : Type} (e : β → Val α) (x : Option β) : blankV (optV e x) = x.isNone := by cases x <;> rfl
theorem typed_source [Arith α] (x : Option Nat) : typed (sourceV x : Val α) = u64 (x.getD 0) := by cases x <;> rfl
theorem blank_source [Arith α] (x : Option Nat) : blankV (sourceV x : Val α) = decide (x.getD 0 = 0) := by
  cases x with
  | none => rfl
  | some n => simp [sourceV, blankV, u64]

/-- Encoding a payload gives its bytes. There are none exactly if every field has its default. -/
theorem encode_sheet (p : Sheet α) (v : Val α) (h1 : typed v = u64 p.quoted) (h2 : blankV v = decide (p.quoted = 0)) :
    encodeV (.struct "CandidatePayload" (p.fields v)) = p.bytes := by
  obtain ⟨_, _, _, _, _, _, _, ⟨⟨a, b, c⟩, d, e, f, g⟩, _, _, _⟩ := p
  simp only [encodeV, Sheet.bytes, Sheet.fields, List.all_cons, List.all_nil, List.map_cons, List.map_nil, h1, h2, typed_opt, blank_opt]
  congr 3
  simp only [blankV, Sheet.blank, Labels.any, Marks.any, Quality.isEmpty, List.isEmpty_map]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> simp [Bool.and_assoc]

section
variable [Arith α]
/-- The last `if` of the text, and what is before it with something else after. -/
def gateOf : Rs → Rs
  | .fn _ _ _ (.blk b) => go b
  | _ => .nil
where go : Rs → Rs
  | .cons (.ite a (.blk (.cons (.forE b c d) .nil)) e) _ => .ite a (.blk (.cons (.forE b c d) .nil)) e
  | .cons _ t => go t
  | _ => .nil
def prefixOf (t rest : Rs) : Rs := match t with
  | .fn _ _ _ (.blk b) => go b
  | _ => .nil
where go : Rs → Rs
  | .cons (.ite _ (.blk (.cons (.forE _ _ _) .nil)) _) _ => rest
  | .cons h t => .cons h (go t)
  | _ => .nil
/-- Everything up to the loop. `quoted_tweet_id` is the raw value: the evaluator does not type the literal of `unwrap_or(0)`. -/
def rawSheet (E : Elsewhere α) (d p k : Bool) (cv : Val α) (x : Extras α) (T : Option (Val α)) (l : Labels) : Sheet α :=
  { sheetOf E { debias := d, pacing := p, dedup := k } cv x T l with mediaIds := [], md5s := [], sources := [] }

theorem isRef_source (x : Option Nat) : isRef (sourceV x : Val α) = false := by cases x <;> rfl
theorem map_wire (g : Fun α) (w : Val α → Val α) (hg : ∀ v s, g [v] s = .ok (w v) s) (x : Option (Val α)) (s : Env α) :
    M.map fm (optV id x) [.fn true g] s = .ok (optV id (x.map w)) s := by
  cases x with
  | none => rfl
  | some v => show (g [v] s).bind _ = _; rw [hg]; rfl

theorem gate_run (E : Elsewhere α) {fc : List (String × Val α)} {c : Post' α} {x : Extras α} (h : Carries fc c x) (d p k : Bool) (nc : String)
    (q : Sheet α) (v L T : Val α) :
    eval (payloadCtx fm E) (gateOf Src.candidatePayload) (desk (.struct "CandidatePayload" (q.fields v)) L T k p d nc fc) =
      .ok .unit (desk (.struct "CandidatePayload" ((if k then (both x).foldl Sheet.add q else q).fields v)) L T k p d nc fc) := by
  have lp := loop_run fm E h q v L T k p d nc
  rw [show gateOf Src.candidatePayload = Rs.ite _ (Rs.blk (Rs.cons (loopOf Src.candidatePayload) .nil)) _ from rfl]
  obtain ⟨y1, y2, y3, e⟩ : ∃ a b c, loopOf Src.candidatePayload = .forE a b c := ⟨_, _, _, rfl⟩
  rw [e] at lp ⊢
  have one : ∀ s, stmts (payloadCtx fm E) (.cons (Rs.forE y1 y2 y3) .nil) s = eval (payloadCtx fm E) (Rs.forE y1 y2 y3) s := by intro s; simp only [stmts]
  generalize Rs.forE y1 y2 y3 = loop at lp one
  clear e
  simp only [desk] at lp ⊢
  cases k
  · simp [rust, payloadCtx]
  · simp [eval, find, asBool, one, lp, Res.pop, popTo]

/-- Everything before the last `if`. The evaluator does not type the literal of `quoted_tweet_id.unwrap_or(0)`. -/
theorem start_run (E : Elsewhere α) {fc : List (String × Val α)} {c : Post' α} {x : Extras α} (h : Carries fc c x) (d p k : Bool) (T : Option (Val α)) (l : Labels)
    (nc : String) (u w : Rs) :
    stmts (payloadCtx fm E) (prefixOf Src.candidatePayload (.cons u w))
      [("labels", l.enc), ("topics", optV id T), ("content_dedup_inputs", .bool k), ("pacing", .bool p), ("debias", .bool d), ("candidate", .struct nc fc)] =
    stmts (payloadCtx fm E) (.cons u w) (desk (.struct "CandidatePayload"
      ({ sheetOf E { debias := d, pacing := p } (.struct nc fc) x T l with quoted := if d || k then x.quoted.getD 0 else 0 }.fields
        (if d || k then sourceV x.quoted else u64 0))) l.enc (optV id T) k p d nc fc) := by
  have a1 := h.quoted; have a2 := h.hasMedia; have a3 := h.views; have a4 := h.followers
  simp only [Src.candidatePayload, prefixOf, prefixOf.go]
  obtain ⟨⟨m1, m2, m3⟩, n, q1, q2, q3⟩ := l
  cases d <;> cases p <;> cases k <;> cases hf : x.followers <;>
    simp [payloadCtx, rust, desk, blankSheet, Sheet.enc, Sheet.fields, sheetOf, Labels.enc, Marks.enc, Quality.enc, a1, a2, a3, a4, orZero, orFalse, sameFn, tryU64, outer, isRef_source, i32V, hf, natOf, map_wire]
end

end RequestPathProof
