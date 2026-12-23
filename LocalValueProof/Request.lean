import LocalValueProof.Final
import ScoringInputProof.Candidates

/-!
`RequestShape::candidate`: what the home mixer sends to the ranker about one post, run from its text, and what the parsed
`from_rank_candidate` and `exclude_ineligible_heads` of the ranker read there.

The types of the message are generated from a schema that is not in the release. `blankRow` is its default value, as `prost` makes it.
-/
namespace LocalValueProof
open Bridge Bridge.Machine
open ForYou.Scoring (Arith Libm Post' Payload RankCand)
open ScoringInputs (ofS bytesV candV sentV fromRankFn excludeFn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- `parseItem` refuses this text for one name: `labels.any()` looks like `Iterator::any`. With another name it accepts the same tree. -/
def otherName : Rs → Rs
  | .fn n ps rt b => .fn n ps rt (go b)
  | e => e
where go : Rs → Rs
  | .mcall r m ts as => .mcall (go r) (if m = "any" then "post_labels_any" else m) ts (go as)
  | .cons a b => .cons (go a) (go b)
  | .or a b => .or (go a) (go b)
  | .and a b => .and (go a) (go b)
  | .ite a b c => .ite (go a) (go b) (go c)
  | .blk a => .blk (go a)
  | .semi a => .semi (go a)
  | .letS a b c d => .letS a b (go c) (go d)
  | e => e
theorem only_a_name : accepts Src.requestCandidate = false ∧ accepts (otherName Src.requestCandidate) = true := by decide +kernel

/-! ## The heads -/

def protoFn (fm : FloatModel α) := callFn { fm } "Self" Src.requestScores
/-- `pb::PhoenixScores` as sent. -/
def sentScoresV (p : ForYou.Scoring.Scores α) (cv : List α) : Val α := .struct "pb::PhoenixScores" [
  ("favorite_score", optV .flt p.favorite_score), ("reply_score", optV .flt p.reply_score),
  ("retweet_score", optV .flt p.retweet_score), ("photo_expand_score", optV .flt p.photo_expand_score),
  ("click_score", optV .flt p.click_score), ("profile_click_score", optV .flt p.profile_click_score),
  ("vqv_score", optV .flt p.vqv_score), ("share_score", optV .flt p.share_score),
  ("share_via_dm_score", optV .flt p.share_via_dm_score), ("share_via_copy_link_score", optV .flt p.share_via_copy_link_score),
  ("dwell_score", optV .flt p.dwell_score), ("quote_score", optV .flt p.quote_score),
  ("quoted_click_score", optV .flt p.quoted_click_score), ("follow_author_score", optV .flt p.follow_author_score),
  ("not_interested_score", optV .flt p.not_interested_score), ("block_author_score", optV .flt p.block_author_score),
  ("mute_author_score", optV .flt p.mute_author_score), ("report_score", optV .flt p.report_score),
  ("dwell_time", optV .flt p.dwell_time), ("click_dwell_time", optV .flt p.click_dwell_time),
  ("not_dwelled_score", optV .flt p.not_dwelled_score), ("video_open_score", optV .flt p.video_open_score),
  ("open_link_score", optV .flt p.open_link_score), ("quoted_vqv_score", optV .flt p.quoted_vqv_score),
  ("post_unexplored_score", optV .flt p.post_unexplored_score), ("post_video_score", optV .flt p.post_video_score),
  ("grok_analyze_score", optV .flt p.grok_analyze_score), ("completion_score", optV .flt p.completion_score),
  ("home_video_continuation_secs", optV .flt p.home_video_continuation_secs),
  ("home_profile_visit_secs", optV .flt p.home_profile_visit_secs), ("continuous_values", .list (cv.map .flt)),
  ("home_future_time_5m_secs", optV .flt p.home_future_time_5m_secs)]

set_option maxRecDepth 20000 in
theorem proto_run (p : ForYou.Scoring.Scores α) {more : List (String × Val α)} {cv : List α}
    (h : assoc "continuous_values" more = some (.list (cv.map .flt))) (s : Env α) :
    protoFn fm [.val (homeScoresV p more)] s = .ok (sentScoresV p cv) s := by
  simp [protoFn, homeScoresV, rust, Src.requestScores, sentScoresV, Scores.fields, ofS, h]

set_option maxRecDepth 20000 in
/-- The parsed `PhoenixScores::from` of the ranker gets back every head. -/
theorem proto_read (p : ForYou.Scoring.Scores α) (cv : List α) : ScoringInputs.phoenixFn fm [sentScoresV p cv] = .ok ((ofS p).enc, [none]) := by
  simp [ScoringInputs.phoenixFn, sir, ScoringInputs.Src.phoenixFrom, sentScoresV, Scores.fields, Scores.enc, ofS]

/-! ## One row -/

/-- The fields of a post that only the request reads. -/
structure Extra where
  ids : Option (List Int)
  favs : Option Int
  reposts : Option Int
  quoted : Option Nat
  media : Bool

structure SentHas (fc : List (String × Val α)) (c : Post' α) (e : Extra) (cv : List α) : Prop where
  id : assoc "tweet_id" fc = some (u64 c.tweet_id)
  scores : ∃ more, assoc "phoenix_scores" fc = some (homeScoresV c.phoenix_scores more) ∧
    assoc "continuous_values" more = some (.list (cv.map .flt))
  weighted : assoc "weighted_score" fc = some (optV .flt c.weighted_score)
  ids : assoc "semantic_ids" fc = some (optV (fun l : List Int => .list (l.map i32V)) e.ids)
  favs : assoc "fav_count" fc = some (optV i64V e.favs)
  reposts : assoc "repost_count" fc = some (optV i64V e.reposts)
  quoted : assoc "quoted_tweet_id" fc = some (optV u64 e.quoted)
  media : assoc "content_media" fc = some (if e.media then .some (.struct "ContentMedia" []) else .none)

/-- `RequestShape`, as far as `candidate` reads it. -/
structure ShapeOf where
  omitCached : Bool
  counts : Bool
  dedup : Bool
  debias : Bool
  pacing : Bool
def ShapeOf.enc (h : ShapeOf) : Val α := .struct "RequestShape" [("omit_cached_weighted_score", boolV h.omitCached), ("engagement_counts", boolV h.counts),
  ("content_dedup_inputs", boolV h.dedup), ("debias", boolV h.debias), ("pacing", boolV h.pacing)]

/-- `pb::RankCandidate::default()` -/
def blankRow : Val α := .struct "pb::RankCandidate" [("tweet_id", u64 0), ("author_id", u64 0), ("retweeted_tweet_id", u64 0), ("score", .none),
  ("in_network", .bool false), ("is_retweet", .bool false), ("is_reply", .bool false), ("is_mutual_follow_author", .bool false),
  ("cold_start_lift_to_rank", .none), ("min_video_duration_ms", .none), ("phoenix_scores", .none), ("weighted_score", .none),
  ("semantic_ids", .list []), ("fav_count", .none), ("repost_count", .none), ("experiment_payload", bytesV true none)]

/-- What `candidate` is linked against. `PostLabels::any` returns `lab`. The bytes that `candidate_payload` returns are not empty and
decode to `P`. Both are arbitrary: their texts are not run here. -/
def requestCtx (fm : FloatModel α) (lab : Bool) (P : Option (Payload α)) : Ctx α where
  fm := fm
  self := "RequestShape"
  fns := [("phoenix_scores_proto", protoFn fm), ("candidate_payload", fun _ s => .ok (bytesV false P) s), ("Default::default", fun _ s => .ok blankRow s)]
  meths := [("any", false, fun _ s => .ok (.bool lab) s), ("into", false, fun as s => match as with | [.val v] => .ok v s | _ => .stuck "into"),
    ("unwrap_or_default", false, fun as s => match as with
      | [.val (.some v)] => .ok v s | [.val .none] => .ok (.list []) s | _ => .stuck "unwrap_or_default")]
/-- The parsed `RequestShape::candidate`. -/
def requestFn (fm : FloatModel α) (lab : Bool) (P : Option (Payload α)) := callFn (requestCtx fm lab P) "RequestShape" Src.requestCandidate

/-- A payload is sent if one of these asks for it. -/
def ShapeOf.pays (h : ShapeOf) (topics lab : Bool) (e : Extra) : Bool :=
  h.debias || h.pacing || topics || lab || (h.dedup && (e.quoted.isSome || e.media))

/-- `c.retweeted_tweet_id.unwrap_or(0)`. The evaluator does not give the literal the type of the field. The value model does not read it. -/
def sourceV : Option Nat → Val α
  | some n => u64 n
  | none => .int .lit 0

theorem some_eq {β : Type} (e : β → Val α) (x : Option β) (as : List (Arg α)) (s : Env α) : M.isSome fm (optV e x) as s = .ok (.bool x.isSome) s := by
  cases x <;> rfl
theorem or_false (x : Option Bool) (s : Env α) : M.unwrapOr fm (optV boolV x) [.val (.bool false)] s = .ok (.bool (x.getD false)) s := by
  cases x <;> rfl
theorem or_zero (x : Option Nat) (s : Env α) : M.unwrapOr fm (optV u64 x) [.val (.int .lit 0)] s = .ok (sourceV x) s := by
  cases x <;> rfl
theorem is_true (x : Option Bool) : valEq fm (optV boolV x) (.some (.bool true)) = some (x == some true) := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

/-- The row of the request. -/
def rowV (h : ShapeOf) (c : Post' α) (score : Option α) (lift : Option Nat) (e : Extra) (cv : List α) (pays : Bool) (P : Option (Payload α)) : Val α :=
  .struct "pb::RankCandidate" [("tweet_id", u64 c.tweet_id), ("author_id", u64 c.author_id), ("retweeted_tweet_id", sourceV c.retweeted),
    ("score", optV .flt score), ("in_network", .bool (c.in_network.getD false)), ("is_retweet", .bool c.retweeted.isSome),
    ("is_reply", .bool c.in_reply_to.isSome), ("is_mutual_follow_author", .bool (c.mutual_follow == some true)),
    ("cold_start_lift_to_rank", optV u32V lift), ("min_video_duration_ms", optV i32V c.min_video_duration_ms),
    ("phoenix_scores", .some (sentScoresV c.phoenix_scores cv)), ("weighted_score", if h.omitCached then .none else optV .flt c.weighted_score),
    ("semantic_ids", .list ((e.ids.getD []).map i32V)), ("fav_count", if h.counts then optV i64V e.favs else .none),
    ("repost_count", if h.counts then optV i64V e.reposts else .none), ("experiment_payload", if pays then bytesV false P else bytesV true none)]

/-- The row before the counts and the payload. -/
def firstRow (o : Bool) (c : Post' α) (score : Option α) (lift : Option Nat) (e : Extra) (cv : List α) : Val α :=
  rowV ⟨o, false, false, false, false⟩ c score lift e cv false none

set_option maxRecDepth 20000 in
/-- **The parsed `candidate`** builds this row, for any post, shape, topics and labels. -/
theorem request_run (h : ShapeOf) {fc fl : List (String × Val α)} {c : Post' α} {l0 : Option Nat} {e : Extra} {cv : List α} (hc : PostHas fc c l0)
    (hs : SentHas fc c e cv) {score : Option α} {lift : Option Nat} (h1 : assoc "score" fl = some (optV .flt score))
    (h2 : assoc "cold_start_lift_to_rank" fl = some (optV u32V lift)) (topics lab : Bool) (P : Option (Payload α)) (nc nl : String) (s : Env α) :
    requestFn fm lab P [.val h.enc, .val (.struct nc fc), .val (.struct nl fl), .val (if topics then .some (.struct "PostTopics" []) else .none),
      .val (.struct "PostLabels" [])] s = .ok (rowV h c score lift e cv (h.pays topics lab e) P) s := by
  obtain ⟨more, p1, p2⟩ := hs.scores
  have p := fun s => proto_run (fm := fm) c.phoenix_scores p2 s
  obtain ⟨-, a1, a2, a3, a4, a5, a6, -, -⟩ := hc
  obtain ⟨b1, -, b3, b4, b5, b6, b7, b8⟩ := hs
  rw [requestFn, Src.requestCandidate]
  generalize hi : Rs.struct "pb::RankCandidate" _ _ = init
  generalize hk : Rs.ite (.field (.var "self") "engagement_counts") _ _ = counts
  generalize hd : Rs.and (.field (.var "self") "content_dedup_inputs") _ = dedup
  generalize hp : Rs.ite (.or _ _) _ _ = payload
  have first : ∀ T L : Val α, eval (requestCtx fm lab P) init [("labels", L), ("topics", T), ("local", .struct nl fl), ("c", .struct nc fc), ("self", h.enc)] =
      .ok (firstRow h.omitCached c score lift e cv) [("labels", L), ("topics", T), ("local", .struct nl fl), ("c", .struct nc fc), ("self", h.enc)] := by
    intro T L
    subst hi
    obtain ⟨o, -, -, -, -⟩ := h
    cases o <;> cases r3 : e.ids <;>
      simp [requestCtx, rust, ShapeOf.enc, blankRow, firstRow, rowV, p, p1, a1, a2, a3, a4, a5, a6, b1, b3, b4, h1, h2, r3, some_eq, or_false, or_zero, is_true, boolV, overlay]
  clear hi
  have w : ∀ s, M.isSome fm (if e.media then (.some (.struct "ContentMedia" []) : Val α) else .none) [] s = .ok (.bool e.media) s := by
    intro s; cases e.media <;> rfl
  have r : ∀ s, rd fm s (if e.media then (.some (.struct "ContentMedia" []) : Val α) else .none) =
      some (if e.media then .some (.struct "ContentMedia" []) else .none) := by intro s; cases e.media <;> rfl
  obtain ⟨o, k, d, b, g⟩ := h
  generalize hT : (if topics then .some (.struct "PostTopics" []) else .none : Val α) = T
  have t : ∀ s, M.isSome fm T [] s = .ok (.bool topics) s := by intro s; subst hT; cases topics <;> rfl
  have t' : ∀ s, rd fm s T = some T := by intro s; subst hT; cases topics <;> rfl
  have t'' : isRef T = false := by subst hT; cases topics <;> rfl
  have u : ∀ s, rd fm s (bytesV false P) = some (bytesV false P) := by intro s; cases P <;> rfl
  have u' : isRef (bytesV false P) = false := by cases P <;> rfl
  have second : ∀ L : Val α, eval (requestCtx fm lab P) counts [("out", firstRow o c score lift e cv), ("labels", L), ("topics", T), ("local", .struct nl fl), ("c", .struct nc fc), ("self", ShapeOf.enc ⟨o, k, d, b, g⟩)] =
      .ok .unit [("out", rowV ⟨o, k, d, b, g⟩ c score lift e cv false none), ("labels", L), ("topics", T), ("local", .struct nl fl), ("c", .struct nc fc), ("self", ShapeOf.enc ⟨o, k, d, b, g⟩)] := by
    intro L; subst hk
    cases k <;> simp [requestCtx, rust, ShapeOf.enc, firstRow, rowV, b5, b6, boolV]
  have third : ∀ (V L : Val α), eval (requestCtx fm lab P) dedup [("out", V), ("labels", L), ("topics", T), ("local", .struct nl fl), ("c", .struct nc fc), ("self", ShapeOf.enc ⟨o, k, d, b, g⟩)] =
      .ok (.bool (d && (e.quoted.isSome || e.media))) [("out", V), ("labels", L), ("topics", T), ("local", .struct nl fl), ("c", .struct nc fc), ("self", ShapeOf.enc ⟨o, k, d, b, g⟩)] := by
    intro V L; subst hd
    cases d <;> cases q1 : e.quoted <;> simp [requestCtx, rust, ShapeOf.enc, b7, b8, w, r, q1, boolV]
  have fourth : ∀ D : Bool, eval (requestCtx fm lab P) payload [("content_dedup", .bool D), ("out", rowV ⟨o, k, d, b, g⟩ c score lift e cv false none), ("labels", .struct "PostLabels" []), ("topics", T), ("local", .struct nl fl), ("c", .struct nc fc), ("self", ShapeOf.enc ⟨o, k, d, b, g⟩)] =
      .ok .unit [("content_dedup", .bool D), ("out", rowV ⟨o, k, d, b, g⟩ c score lift e cv (b || g || topics || lab || D) P), ("labels", .struct "PostLabels" []), ("topics", T), ("local", .struct nl fl), ("c", .struct nc fc), ("self", ShapeOf.enc ⟨o, k, d, b, g⟩)] := by
    intro D; subst hp
    cases b
    · cases g
      · cases topics
        · cases lab
          · cases D <;> simp [requestCtx, rust, ShapeOf.enc, rowV, t, t', t'', u, u', boolV]
          · simp [requestCtx, rust, ShapeOf.enc, rowV, t, t', t'', u, u', boolV]
        · simp [requestCtx, rust, ShapeOf.enc, rowV, t, t', t'', u, u', boolV]
      · simp [requestCtx, rust, ShapeOf.enc, rowV, t, t', t'', u, u', boolV]
    · simp [requestCtx, rust, ShapeOf.enc, rowV, t, t', t'', u, u', boolV]
  have s1 : ∀ x y s, stmts (requestCtx fm lab P) (.cons counts (.cons x y)) s = (eval (requestCtx fm lab P) counts s).bind fun _ s => stmts (requestCtx fm lab P) (.cons x y) s := by
    intro x y s; subst hk; simp only [stmts]
  have s2 : ∀ x y s, stmts (requestCtx fm lab P) (.cons payload (.cons x y)) s = (eval (requestCtx fm lab P) payload s).bind fun _ s => stmts (requestCtx fm lab P) (.cons x y) s := by
    intro x y s; subst hp; simp only [stmts]
  clear hk hd hp
  have f1 : (requestCtx fm lab P).fm = fm := rfl
  have f4 : (requestCtx fm lab P).clos = [] := rfl
  simp only [ShapeOf.enc] at first second third fourth ⊢
  have goal := fourth (d && (e.quoted.isSome || e.media))
  have whole : Ctx.mk fm (requestCtx fm lab P).consts (requestCtx fm lab P).fns (requestCtx fm lab P).meths (requestCtx fm lab P).decls []
      "RequestShape" = requestCtx fm lab P := rfl
  have c1 : coerce (Rs.ty "Option" ((Rs.ty "PostTopics" Rs.nil).addr.cons Rs.nil)) T = T := by subst hT; cases topics <;> rfl
  have c2 : ∀ x y : Bool, coerce (Rs.ty "pb::RankCandidate" Rs.nil) (rowV ⟨o, k, d, b, g⟩ c score lift e cv x P) = rowV ⟨o, k, d, b, g⟩ c score lift e cv x P := fun _ _ => rfl
  have c3 := c2 (b || g || topics || lab || (d && (e.quoted.isSome || e.media))) true
  have v1 : isRef (firstRow o c score lift e cv) = false := rfl
  have v3 : ∀ s, rd fm s (rowV ⟨o, k, d, b, g⟩ c score lift e cv (b || g || topics || lab || (d && (e.quoted.isSome || e.media))) P) = some _ := fun _ => rfl
  clear c2
  simp only [ShapeOf.pays]
  generalize firstRow o c score lift e cv = V₁ at *
  generalize rowV ⟨o, k, d, b, g⟩ c score lift e cv false none = V₂ at *
  generalize rowV ⟨o, k, d, b, g⟩ c score lift e cv (b || g || topics || lab || (d && (e.quoted.isSome || e.media))) P = V₃ at *
  simp [rust, f1, f4, first, second, third, goal, t', t'', whole, c1, c3, v1, v3, s1, s2]

/-! ## What the ranker reads there -/

/-- Whether bytes are sent, and what they decode to. -/
def sentPayload (pays : Bool) (P : Option (Payload α)) : Option (Payload α) := if pays then P else none

/-- **The parsed `from_rank_candidate`** reads the row as `Scoring.toRank` says, so `candInput` is what the ranker's value model gets. -/
theorem request_read (R : Reads fm m) (h : ShapeOf) (c : Post' α) (score : α) (lift : Option Nat) (e : Extra) (cv : List α) (pays : Bool)
    (P : Option (Payload α)) (W : Weights α) :
    fromRankFn fm [rowV h c (some score) lift e cv pays P, i32V W.min_video_duration_ms] =
      .ok (candV (ForYou.Scoring.candInput (toW W) false (sent h.omitCached score lift (sentPayload pays P) c)), [none, none]) := by
  have r := proto_read (fm := fm) c.phoenix_scores cv
  obtain ⟨o, k, d, b, g⟩ := h
  cases o <;> cases hd : c.min_video_duration_ms <;>
    simp [fromRankFn, sir, ScoringInputs.enclose, ScoringInputs.Src.fromRankCandidate, rowV, r, hd, optV, i32V, boolV, candV, ScoringInputs.ofC,
      Inputs.enc, Inputs.fields, ForYou.Scoring.candInput, sent, ForYou.Scoring.toRank, toW, R.lit, R.zero]

/-- **The parsed `exclude_ineligible_heads`** reads the same payload. -/
theorem request_exclude (h : ShapeOf) (c : Post' α) (score : Option α) (lift : Option Nat) (e : Extra) (cv : List α) (pays : Bool)
    (P : Option (Payload α)) (p : ForYou.Scoring.Scores α) :
    ∃ marks, excludeFn fm [rowV h c score lift e cv pays P, (ofS p).enc] =
      .ok (marks, [none, some (ofS (ForYou.Scoring.excludeHeads (sentPayload pays P) p)).enc]) := by
  cases pays with
  | false => exact ⟨_, by simp [excludeFn, sir, ScoringInputs.Src.excludeHeads, rowV, bytesV, ScoringInputs.decodeFn, sentPayload, ForYou.Scoring.excludeHeads]; rfl⟩
  | true =>
    cases P with
    | none => exact ⟨_, by simp [excludeFn, sir, ScoringInputs.Src.excludeHeads, rowV, bytesV, ScoringInputs.decodeFn, sentPayload, ForYou.Scoring.excludeHeads]; rfl⟩
    | some p =>
      obtain ⟨r, s, k, _⟩ := p
      cases r <;> cases s <;> cases k <;> exact ⟨_, by simp [excludeFn, sir, ScoringInputs.Src.excludeHeads, rowV, bytesV, ScoringInputs.decodeFn, sentPayload,
        ForYou.Scoring.excludeHeads, ScoringInputs.payloadV, boolV, ofS, Scores.enc, Scores.fields]; rfl⟩

end LocalValueProof
