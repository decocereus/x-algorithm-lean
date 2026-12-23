import RequestPathProof.Sheet

/-! `RequestShape::candidate`, run from its text with the parsed payload, labels and heads. -/
namespace RequestPathProof
open Bridge
open ForYou.Scoring (Arith Post')
open LocalValueProof (sourceV sentScoresV homeScoresV protoFn proto_run)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] (fm : FloatModel α)

/-- `pb::RankCandidate::default()` -/
def blankRow : Val α := .struct "pb::RankCandidate" [("tweet_id", u64 0), ("author_id", u64 0), ("retweeted_tweet_id", u64 0), ("score", .none),
  ("in_network", .bool false), ("is_retweet", .bool false), ("is_reply", .bool false), ("is_mutual_follow_author", .bool false),
  ("cold_start_lift_to_rank", .none), ("min_video_duration_ms", .none), ("phoenix_scores", .none), ("weighted_score", .none),
  ("semantic_ids", .list []), ("fav_count", .none), ("repost_count", .none), ("experiment_payload", (Sheet.bytes {} : Val α))]

def rowCtx (E : Elsewhere α) : Ctx α where
  fm := fm
  self := "RequestShape"
  fns := [("phoenix_scores_proto", protoFn fm), ("candidate_payload", payloadFn fm E), ("Default::default", fun _ s => .ok blankRow s)]
  meths := [("any", false, labelsAnyFn fm), ("into", false, sameFn),
    ("unwrap_or_default", false, fun as s => match as with
      | [.val (.some v)] => .ok v s | [.val .none] => .ok (.list []) s | _ => .stuck "unwrap_or_default")]
/-- The parsed `RequestShape::candidate`. -/
def rowFn (E : Elsewhere α) := callFn (rowCtx fm E) "RequestShape" LocalValueProof.Src.requestCandidate

theorem some_eq {β : Type} (e : β → Val α) (x : Option β) (as : List (Arg α)) (s : Env α) : M.isSome fm (optV e x) as s = .ok (.bool x.isSome) s := by
  cases x <;> rfl
theorem rd_opt {β : Type} (e : β → Val α) (x : Option β) (s : Env α) : rd fm s (optV e x) = some (optV e x) := by cases x <;> rfl
theorem is_true (x : Option Bool) : valEq fm (optV boolV x) (.some (.bool true)) = some (x == some true) := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

/-- The row before the counts and the payload. -/
def plainRow (h : Shape) (g : Given α) (n : Near α) : Row α :=
  { post := g.post, score := n.score, lift := n.lift, extra := g.more.extra, weighted := if h.omitCached then none else g.post.weighted_score,
    ids := g.more.ids.getD [], favs := none, reposts := none, sheet := {} }

/-- **The parsed `RequestShape::candidate`** builds this row, for any post, shape, topics and labels. -/
theorem row_run (E : Elsewhere α) (h : Shape) (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) (s : Env α) :
    rowFn fm E [.val h.enc, .val g.enc, .val n.enc, .val (optV id T), .val l.enc] s = .ok (rowOf E h g n T l).enc s := by
  obtain ⟨fc, c, x, C⟩ := g
  obtain ⟨fl, score, lift, neg, qual, N⟩ := n
  obtain ⟨more, p1, p2⟩ := C.scores
  have p := fun s => proto_run (fm := fm) c.phoenix_scores p2 s
  have lab := fun s => labels_run fm l s
  have pay := fun d p k s => payload_run fm E C d p k T l "PostCandidate" s
  have b1 := C.id; have a1 := C.author; have a2 := C.network; have a3 := C.reply; have a4 := C.repost; have a5 := C.mutual_follow; have a6 := C.video
  have b3 := C.weighted; have b4 := C.ids; have b5 := C.favs; have b6 := C.reposts; have b7 := C.quoted; have b8 := C.media
  have h1 := N.score; have h2 := N.lift
  rw [rowFn, LocalValueProof.Src.requestCandidate]
  generalize hi : Rs.struct "pb::RankCandidate" _ _ = init
  generalize hk : Rs.ite (.field (.var "self") "engagement_counts") _ _ = counts
  generalize hd : Rs.and (.field (.var "self") "content_dedup_inputs") _ = dedup
  generalize hp : Rs.ite (.or _ _) _ _ = payload
  let env : List (String × Val α) := [("labels", l.enc), ("topics", optV id T), ("local", .struct "PostCandidate" fl), ("c", .struct "PostCandidate" fc), ("self", h.enc)]
  let r0 : Row α := plainRow h ⟨fc, c, x, C⟩ ⟨fl, score, lift, neg, qual, N⟩
  let r1 : Row α := { r0 with favs := if h.counts then x.favs else none, reposts := if h.counts then x.reposts else none }
  have first : eval (rowCtx fm E) init env = .ok r0.enc env := by
    subst hi
    obtain ⟨-, -, -, -, -, o, -, -, -⟩ := h
    simp only [env, r0]
    cases o <;> cases r3 : x.ids <;>
      simp [rowCtx, rust, Shape.enc, Labels.enc, blankRow, plainRow, Row.enc, p, p1, a1, a2, a3, a4, a5, a6, b1, b3, b4, h1, h2, r3, some_eq, orFalse, orZero, is_true, boolV, overlay]
  have second : eval (rowCtx fm E) counts (("out", r0.enc) :: env) = .ok .unit (("out", r1.enc) :: env) := by
    subst hk
    obtain ⟨-, -, -, -, -, -, -, k, -⟩ := h
    simp only [env, r0, r1]
    cases k <;> simp [rowCtx, rust, Shape.enc, Labels.enc, plainRow, Row.enc, b5, b6]
  have third : eval (rowCtx fm E) dedup (("out", r1.enc) :: env) = .ok (.bool (h.dedup && (x.quoted.isSome || x.media.isSome))) (("out", r1.enc) :: env) := by
    subst hd
    obtain ⟨-, -, -, -, -, -, -, -, d⟩ := h
    simp only [env]
    generalize r1.enc = V
    cases d <;> cases q1 : x.quoted <;> simp [rowCtx, rust, Shape.enc, Labels.enc, b7, b8, some_eq, rd_opt, q1]
  have rl : ∀ s, rd fm s l.enc = some l.enc := fun _ => rfl
  have rb : ∀ (y : Sheet α) s, rd fm s y.bytes = some y.bytes := fun _ _ => rfl
  have ib : ∀ y : Sheet α, isRef y.bytes = false := fun _ => rfl
  have fourth : ∀ D : Bool, eval (rowCtx fm E) payload (("content_dedup", .bool D) :: ("out", r1.enc) :: env) =
      .ok .unit (("content_dedup", .bool D) :: ("out", ({ r1 with sheet := (if h.debias || h.pacing || T.isSome || l.any || D then
        (sheetOf E h (.struct "PostCandidate" fc) x T l) else {}) } : Row α).enc) :: env) := by
    intro D
    subst hp
    have same : sheetOf E h (.struct "PostCandidate" fc) x T l = sheetOf E { debias := h.debias, pacing := h.pacing, dedup := h.dedup } (.struct "PostCandidate" fc) x T l := rfl
    rw [same]
    obtain ⟨b, g, -, -, -, -, -, -, d⟩ := h
    simp only [env, r1, Row.enc]
    generalize l.enc = L at *
    cases b
    · cases g
      · cases tt : T.isSome
        · cases ll : l.any
          · cases D <;> simp [rowCtx, rust, Shape.enc, some_eq, rd_opt, lab, pay, rl, rb, ib, tt, ll, sameFn, r0, plainRow]
          · simp [rowCtx, rust, Shape.enc, some_eq, rd_opt, lab, pay, rl, rb, ib, tt, ll, sameFn, r0, plainRow]
        · simp [rowCtx, rust, Shape.enc, some_eq, rd_opt, lab, pay, rl, rb, ib, tt, sameFn, r0, plainRow]
      · simp [rowCtx, rust, Shape.enc, some_eq, rd_opt, lab, pay, rl, rb, ib, sameFn, r0, plainRow]
    · simp [rowCtx, rust, Shape.enc, some_eq, rd_opt, lab, pay, rl, rb, ib, sameFn, r0, plainRow]
  have s1 : ∀ x y s, stmts (rowCtx fm E) (.cons counts (.cons x y)) s = (eval (rowCtx fm E) counts s).bind fun _ s => stmts (rowCtx fm E) (.cons x y) s := by
    intro x y s; subst hk; simp only [stmts]
  have s2 : ∀ x y s, stmts (rowCtx fm E) (.cons payload (.cons x y)) s = (eval (rowCtx fm E) payload s).bind fun _ s => stmts (rowCtx fm E) (.cons x y) s := by
    intro x y s; subst hp; simp only [stmts]
  have goal := fourth (h.dedup && (x.quoted.isSome || x.media.isSome))
  have last : ({ r1 with sheet := if h.debias || h.pacing || T.isSome || l.any || (h.dedup && (x.quoted.isSome || x.media.isSome)) then
      (sheetOf E h (.struct "PostCandidate" fc) x T l) else {} } : Row α) = rowOf E h ⟨fc, c, x, C⟩ ⟨fl, score, lift, neg, qual, N⟩ T l := rfl
  rw [last] at goal
  clear hi hk hd hp fourth last
  have f1 : (rowCtx fm E).fm = fm := rfl
  have f4 : (rowCtx fm E).clos = [] := rfl
  have whole : Ctx.mk fm (rowCtx fm E).consts (rowCtx fm E).fns (rowCtx fm E).meths (rowCtx fm E).decls [] "RequestShape" = rowCtx fm E := rfl
  have c1 := coerce_topics T
  have hh : ∃ hs, (h.enc : Val α) = .struct "RequestShape" hs := ⟨_, rfl⟩
  have hl : ∃ ls, (l.enc : Val α) = .struct "PostLabels" ls := ⟨_, rfl⟩
  have e0 : ∃ rs, r0.enc = .struct "pb::RankCandidate" rs := ⟨_, rfl⟩
  have e1 : ∃ rs, (rowOf E h ⟨fc, c, x, C⟩ ⟨fl, score, lift, neg, qual, N⟩ T l).enc = .struct "pb::RankCandidate" rs := ⟨_, rfl⟩
  simp only [env] at first second third goal
  clear env
  generalize r0.enc = V0 at *
  generalize r1.enc = V1 at *
  generalize (rowOf E h _ _ T l).enc = V2 at *
  obtain ⟨hs, hh⟩ := hh
  obtain ⟨ls, hl⟩ := hl
  obtain ⟨rs0, e0⟩ := e0
  obtain ⟨rs1, e1⟩ := e1
  rw [hh, hl] at first second third goal
  rw [hh, hl]
  subst e0 e1
  have r1 := rd_opt fm id T
  simp [Given.enc, Near.enc, rust, f1, f4, whole, c1, first, second, third, goal, s1, s2, r1]

end RequestPathProof
