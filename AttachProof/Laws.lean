import AttachProof.Model

/-! How the evaluator steps on these texts, and how the encoded values are read and written. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within alone need stuck call optV u64 usz okV errV fieldOf setField mapF silent client result respV
  mapFind mapDrop mapF_pure bind_bind_)
set_option linter.unusedSimpArgs false
variable {F α β γ : Type}

/-! ## Steps -/

@[attach] theorem closed_go (v : Val F) (s : Env F) : closed (go v s) = pure v := rfl
@[attach] theorem closed_ret (v : Val F) : closed (pure (.ret v)) = pure v := rfl
@[attach] theorem closed_bind (m : M F γ) (g : γ → M F (Flow F (Val F))) : closed (m >>= g) = m >>= fun a => closed (g a) := by
  unfold closed; rw [bind_assoc]
@[attach] theorem closed_panic : closed (OutcomeProof.panic : M F (Flow F (Val F))) = OutcomeProof.panic := rfl
@[attach] theorem map_panic (f : α → β) : f <$> (OutcomeProof.panic : M F α) = OutcomeProof.panic := rfl
@[attach] theorem quiet_pure (f : Fn F) (vs : List (Val F)) {v : Val F} (h : f vs = pure v) : quiet f vs = pure v := by
  unfold quiet; rw [h]; exact OutcomeProof.silent_pure v

attach_eqns cast builtin asyncs enums vals rebinds rebinds.named eval args inits arms seq frame callFn constV enclose
  Lib.same Lib.len Lib.isEmpty Lib.isSome Lib.isNone Lib.isSomeAnd Lib.isNoneOr Lib.unwrapOr Lib.mapOr Lib.andThen Lib.then_ Lib.flatten Lib.ok
  Lib.mapErr Lib.map Lib.filter Lib.filterMap methods Bridge.intTyOf

@[attach] theorem shaped_ty (n : String) (a : Rs) (v : Val F) (h : n ≠ "HashMap") (g : n ≠ "BTreeMap") : shaped (.ty n a) v = pure v := by
  simp [shaped, h, g]

@[attach] theorem shaped_nil (v : Val F) : shaped .nil v = pure v := rfl
@[attach] theorem isSome_opt (e : α → Val F) (x : Option α) : Lib.isSome (optV e x) [] = pure (.bool x.isSome) := by cases x <;> rfl
@[attach] theorem isNone_opt (e : α → Val F) (x : Option α) : Lib.isNone (optV e x) [] = pure (.bool x.isNone) := by cases x <;> rfl
@[attach] theorem isSome_flt (x : Option F) : Lib.isSome (fltV x) [] = pure (.bool x.isSome) := by cases x <;> rfl

@[attach] theorem cast_u64 (W : World F) (n : Nat) : cast W "i64" (u64 n) = some (.int .i64 (Bridge.wrap .i64 n)) := rfl
@[attach] theorem cast_slot (W : World F) (n : Nat) : cast W "u32" (usz n) = some (slotV (n % 4294967296)) := by
  show some (Val.int .u32 (Bridge.wrap .u32 (n : Int))) = _
  rw [show Bridge.wrap .u32 (n : Int) = (n : Int) % 2 ^ 32 from by simp [Bridge.wrap, Bridge.IntTy.lo, Bridge.IntTy.hi]]; rfl

@[attach] theorem positive_run (fm : FloatModel F) (n : Nat) : binary fm ">" (usz n) (.int .lit 0) = some (.bool (decide (0 < n))) := by
  show some (Val.bool (decide ((0 : Int) < (n : Int)))) = _
  simp

@[attach] theorem fill_run (v : Val F) (n : Nat) : fill v (usz n) = some (.list (List.replicate n v)) := rfl
@[attach] theorem enumerate_run (e : α → Val F) (l : List α) :
    Lib.enumerate (.list (l.map e)) [] = pure (.list ((l.mapIdx Prod.mk).map fun x => .tup [usz x.1, e x.2])) := by
  rw [Lib.enumerate]; congr 2; apply List.ext_getElem? ; intro i; simp [Function.comp_def]

@[attach] theorem lookup_run (m : List (Val F × Val F)) (n : Nat) : lookup (.map m) [.val (u64 n)] = some (optV id (mapFind n m)) := rfl
@[attach] theorem cast_tag (W : World F) (n : Int) : cast W "u32" (.int .i64 n) = some (.int .u32 (n % 4294967296)) := by
  show some (Val.int .u32 (Bridge.wrap .u32 n)) = _
  rw [show Bridge.wrap .u32 n = n % 4294967296 from by simp [Bridge.wrap, Bridge.IntTy.lo, Bridge.IntTy.hi]]

@[attach] theorem flatten_opt (e : α → Val F) (x : Option α) : Lib.flatten (.some (optV e x)) [] = pure (optV e x) := by cases x <;> rfl

/-- Runs a text up to the next answer from outside. -/
macro "runs" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [↓OutcomeProof.lazyBind, ↓OutcomeProof.lazyNext, outcome, attach, -bind_pure_comp, -bind_assoc, -pure_bind, $l,*])

/-! ## Lists -/

theorem keepF_pure {β : Type} (f : Fn F) (e : β → Val F) (p : β → Bool) (l : List β) (h : ∀ x ∈ l, f [e x] = pure (.bool (p x))) :
    keepF f (l.map e) = pure ((l.filter p).map e) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, keepF, h x (by simp), pure_bind, ih fun y m => h y (by simp [m])]
    simp only [OutcomeProof.truth_bool, pure_bind, List.filter_cons]
    cases p x <;> rfl

theorem pickF_pure {β : Type} (f : Fn F) (e : β → Val F) (g : β → Option (Val F)) (l : List β) (h : ∀ x ∈ l, f [e x] = pure (optV _root_.id (g x))) :
    pickF f (l.map e) = pure (l.filterMap g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, pickF, h x (by simp), pure_bind, ih fun y m => h y (by simp [m]), pure_bind, List.filterMap_cons]
    cases g x <;> rfl

/-! ## Fields -/

theorem post_eq (p : Post F) : p.enc = .struct "PostCandidate" ([
  ("tweet_id", u64 p.post.tweet_id), ("author_id", ColdProof.u64 p.post.author_id),
  ("in_reply_to_tweet_id", ColdProof.optV ColdProof.u64 p.post.in_reply_to_tweet_id),
  ("retweeted_tweet_id", ColdProof.optV ColdProof.u64 p.post.retweeted_tweet_id),
  ("author_followers_count", ColdProof.optV (.int .i32) p.post.author_followers_count),
  ("view_count_on_home", ColdProof.optV ColdProof.u64 p.post.view_count_on_home),
  ("fav_count", ColdProof.optV (.int .i64) p.post.fav_count),
  ("language_code", ColdProof.optV .str p.post.language_code)] ++ (p.fields ++ (p.extra ++ p.post.rest))) := rfl

section
variable (p : Post F)
local macro "field" : tactic => `(tactic| (rw [post_eq]; simp [Post.fields, Post.extra, fieldOf, setField, assoc, setAssoc]))
@[attach] theorem f_id : fieldOf "tweet_id" p.enc = some (u64 p.post.tweet_id) := by field
@[attach] theorem f_reply : fieldOf "in_reply_to_tweet_id" p.enc = some (ColdProof.optV ColdProof.u64 p.post.in_reply_to_tweet_id) := by field
@[attach] theorem f_repost : fieldOf "retweeted_tweet_id" p.enc = some (ColdProof.optV ColdProof.u64 p.post.retweeted_tweet_id) := by field
@[attach] theorem f_scores : fieldOf "phoenix_scores" p.enc = some p.marks.scores.enc := by field
@[attach] theorem f_backbone : fieldOf "backbone_scores" p.enc = some (optV _root_.id p.marks.backbone) := by field
@[attach] theorem f_served : fieldOf "served_slate_context" p.enc = some (optV _root_.id p.marks.served) := by field
@[attach] theorem f_request : fieldOf "prediction_request_id" p.enc = some (optV u64 p.marks.request) := by field
@[attach] theorem f_at : fieldOf "last_scored_at_ms" p.enc = some (optV u64 p.marks.at_) := by field
@[attach] theorem f_tag : fieldOf "reranker_head_tag" p.enc = some (optV (.int .u32) p.marks.tag) := by field
@[attach] theorem f_slot : fieldOf "page_decode_slot" p.enc = some (optV slotV p.marks.slot) := by field
@[attach] theorem f_prob : fieldOf "page_decode_prob" p.enc = some (fltV p.marks.prob) := by field
@[attach] theorem f_attached : fieldOf "ranker_vm_rank" p.enc = some (optV Attach.enc p.marks.attached) := by field
@[attach] theorem f_immersive : fieldOf "immersive_scores" p.enc = some (optV Scores.enc p.immersive) := by field
@[attach] theorem f_video : fieldOf "has_video" p.enc = some (optV .bool p.hasVideo) := by field
@[attach] theorem f_media : fieldOf "media_count" p.enc = some (optV (.int .i32) p.media) := by field

theorem s_scores (x : Scores F) : setField "phoenix_scores" x.enc p.enc = some { p with marks := { p.marks with scores := x } }.enc := by field; rfl
theorem s_backbone (x : Option (Val F)) : setField "backbone_scores" (optV _root_.id x) p.enc =
    some { p with marks := { p.marks with backbone := x } }.enc := by field; rfl
theorem s_served (x : Option (Val F)) : setField "served_slate_context" (optV _root_.id x) p.enc =
    some { p with marks := { p.marks with served := x } }.enc := by field; rfl
theorem s_request (x : Option Nat) : setField "prediction_request_id" (optV u64 x) p.enc =
    some { p with marks := { p.marks with request := x } }.enc := by field; rfl
theorem s_at (x : Option Nat) : setField "last_scored_at_ms" (optV u64 x) p.enc = some { p with marks := { p.marks with at_ := x } }.enc := by field; rfl
theorem s_tag (x : Option Int) : setField "reranker_head_tag" (optV (.int .u32) x) p.enc =
    some { p with marks := { p.marks with tag := x } }.enc := by field; rfl
theorem s_slot (x : Option Nat) : setField "page_decode_slot" (optV slotV x) p.enc =
    some { p with marks := { p.marks with slot := x } }.enc := by field; rfl
theorem s_prob (x : Option F) : setField "page_decode_prob" (fltV x) p.enc = some { p with marks := { p.marks with prob := x } }.enc := by field; rfl
theorem s_attached (x : Option (Attach F)) : setField "ranker_vm_rank" (optV Attach.enc x) p.enc =
    some { p with marks := { p.marks with attached := x } }.enc := by field; rfl
theorem s_immersive (x : Option (Scores F)) : setField "immersive_scores" (optV Scores.enc x) p.enc = some { p with immersive := x }.enc := by field; rfl
end

section
variable (s : Scores F)
local macro "field" : tactic => `(tactic| simp [Scores.enc, fieldOf, setField, assoc, setAssoc])
@[attach] theorem v_open : fieldOf "video_open_score" s.enc = some (fltV s.videoOpen) := by field
theorem v_completion (x : Option F) : setField "completion_score" (fltV x) s.enc = some { s with completion := x }.enc := by field
theorem v_values (x : List (Val F × Val F)) : setField "continuous_values" (.map x) s.enc = some { s with values := x }.enc := by field
theorem v_video (x : Option F) : setField "home_video_continuation_secs" (fltV x) s.enc = some { s with videoSecs := x }.enc := by field
theorem v_profile (x : Option F) : setField "home_profile_visit_secs" (fltV x) s.enc = some { s with profileSecs := x }.enc := by field
theorem v_future (x : Option F) : setField "home_future_time_5m_secs" (fltV x) s.enc = some { s with futureSecs := x }.enc := by field
end

section
variable (q : Query F)
theorem q_eq : q.enc = .struct "ScoredPostsQuery" ([
  ("topic_ids", .list (q.req.base.topic_ids.map (.int .i64))), ("understood_languages", ColdProof.optV ColdProof.strs q.req.base.understood_languages),
  ("params", .struct "Params" q.req.base.params)] ++ q.full.full.rest) := rfl
local macro "field" : tactic => `(tactic| (rw [q_eq]; simp [Query.full, OutcomeProof.Req.full, fieldOf, assoc]))
@[attach] theorem q_params : fieldOf "params" q.enc = some (.struct "Params" q.req.base.params) := by field
@[attach] theorem q_cached : fieldOf "has_cached_posts" q.enc = some (.bool q.req.hasCached) := by field
@[attach] theorem q_rescore : fieldOf "rescore_cached_posts" q.enc = some (.bool q.req.rescore) := by field
@[attach] theorem q_network : fieldOf "in_network_only" q.enc = some (.bool q.inNetwork) := by field
@[attach] theorem q_sequence : fieldOf "scoring_sequence" q.enc = some (optV _root_.id q.sequence) := by field
@[attach] theorem q_immersive : fieldOf "immersive_columnar_scoring_sequence" q.enc = some (optV _root_.id q.immersive) := by field
@[attach] theorem q_decider : fieldOf "decider" q.enc = some (optV _root_.id q.decider) := by field
@[attach] theorem q_prediction : fieldOf "prediction_id" q.enc = some (u64 q.prediction) := by field
@[attach] theorem q_time : fieldOf "request_time_ms" q.enc = some (.int .i64 q.time) := by field
@[attach] theorem q_kind : fieldOf "request_type" q.enc = some (.ctor q.kind []) := by field
@[attach] theorem q_hidden : fieldOf "video_carousel_hidden" q.enc = some (.bool q.hidden) := by field
@[attach] theorem q_bottom : fieldOf "is_bottom_request" q.enc = some (.bool q.bottom) := by field
@[attach] theorem q_eligible : fieldOf "video_carousel_eligible" q.enc = some (.bool q.eligible) := by field
end

section
variable (r : Request F)
local macro "field" : tactic => `(tactic| simp [Request.enc, fieldOf, setField, assoc, setAssoc])
@[attach] theorem r_sets : fieldOf "candidate_sets" r.enc = some (.list (r.sets.map fun v => .struct "CandidateSet" [("candidates", v)])) := by field
@[attach] theorem r_context : fieldOf "user_context" r.enc = some (optV (fun f => .struct "UserContext" [("followed_users",
    optV (fun ids => .struct "FollowedUsers" [("user_ids", .list ids)]) f)]) r.context) := by field
@[attach] theorem r_decode (v : Val F) : setField "page_decode" (.some v) r.enc = some { r with pageDecode := some v }.enc := by field; rfl
@[attach] theorem r_vm (v : Val F) : setField "vm_rank" (.some v) r.enc = some { r with vmRank := some v }.enc := by field; rfl
end

section
variable (r : VmResult F) (p : Pick F)
local macro "field" : tactic => `(tactic| simp [VmResult.enc, Pick.enc, fieldOf, assoc])
@[attach] theorem w_error : fieldOf "error" r.enc = some (.str r.error) := by field
@[attach] theorem w_bytes : fieldOf "rank_response" r.enc = some (.list r.bytes) := by field
@[attach] theorem w_blob : fieldOf "critic_cache_blob" r.enc = some r.blob := by field
@[attach] theorem k_id : fieldOf "tweet_id" p.enc = some (u64 p.id) := by field
@[attach] theorem k_prob : fieldOf "prob" p.enc = some (.flt p.prob) := by field
@[attach] theorem c_dispatch : fieldOf "dispatch" (phoenixV : Val F) = some (client "phoenix") := by simp [phoenixV, fieldOf, assoc]
@[attach] theorem i_dispatch : fieldOf "dispatch" (immersiveV : Val F) = some (client "phoenix") := by simp [immersiveV, fieldOf, assoc]
end

@[attach] theorem over_scores (s : Scores F) (c f : Option F) (m : List (Val F × Val F)) : over s.enc [("completion_score", fltV c),
    ("continuous_values", .map m), ("home_future_time_5m_secs", fltV f)] = some { s with completion := c, values := m, futureSecs := f }.enc := by
  unfold over
  simp only [List.foldlM_cons, List.foldlM_nil, v_completion, v_values, v_future, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The nine fields together. -/
theorem over_marks (p : Post F) (m : Marks F) : over p.enc [("phoenix_scores", m.scores.enc), ("backbone_scores", optV _root_.id m.backbone),
    ("served_slate_context", optV _root_.id m.served), ("prediction_request_id", optV u64 m.request), ("last_scored_at_ms", optV u64 m.at_),
    ("reranker_head_tag", optV (.int .u32) m.tag), ("page_decode_slot", optV slotV m.slot),
    ("page_decode_prob", fltV m.prob), ("ranker_vm_rank", optV Attach.enc m.attached)] = some { p with marks := m }.enc := by
  unfold over
  simp only [List.foldlM_cons, List.foldlM_nil, s_scores, s_backbone, s_served, s_request, s_at, s_tag, s_slot, s_prob, s_attached,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## The world -/

section
variable (A : Services F) (fns : List (String × Fn F))
@[attach] theorem base_fm : (base A fns).fm = A.core.cold.fm := rfl
@[attach] theorem base_blank : (base A fns).blank = A.blank.enc := rfl
@[attach] theorem base_fns : (base A fns).fns = fns := rfl
@[attach] theorem base_pures : (base A fns).pures = A.pures := rfl
@[attach] theorem base_ask : (base A fns).ask = A.ask := rfl
@[attach] theorem base_consts : (base A fns).consts = [("PHOENIX_RANKER_KILL_SWITCH_DECIDER", .str "disable_home_mixer_phoenix_ranker"),
  ("VIDEO_COMPLETED_COLUMN", .int .usize 58), ("HOME_FUTURE_TIME_5M_INDEX", .int .usize 4),
  ("HOME_FUTURE_TIME_5M_SCALE_SECS", .flt (A.core.cold.fm.lit 3000 1))] := rfl

@[attach] theorem p_enabled (d : Val F) (n : String) : A.pures "enabled" [d, .str n] = some (.bool (A.decided d n)) := rfl
@[attach] theorem p_column (c : String) : A.pures "as usize" [.ctor c []] = some (usz (A.column c)) := rfl
@[attach] theorem p_into (v : Val F) : A.pures "into" [v] = some (A.slateOf v) := rfl
@[attach] theorem p_picks (a : Val F) : A.pures "page_decode_picks" [a] = some (.list ((A.read a).picks.map Pick.enc)) := rfl
@[attach] theorem p_vm (a : Val F) : A.pures "vm_rank_result" [a] = some (optV VmResult.enc (A.read a).vm) := rfl
@[attach] theorem p_scores (a : Val F) (i : Nat) : A.pures "candidate_scores" [a, u64 i] = some ((A.read a).scores i).enc := rfl
@[attach] theorem p_prob (a : Val F) (i : Nat) (t) (c : Int) : A.pures "candidate_action_prob" [a, u64 i, .int t c] = some (fltV ((A.read a).prob i c)) := rfl
@[attach] theorem p_value (a : Val F) (i : Nat) (t) (c : Int) :
    A.pures "candidate_continuous_value" [a, u64 i, .int t c] = some (fltV ((A.read a).value i c)) := rfl
@[attach] theorem p_value' (a : Val F) (i c : Nat) : A.pures "candidate_continuous_value" [a, u64 i, usz c] = some (fltV ((A.read a).value i c)) := rfl
@[attach] theorem p_backbone (a : Val F) (i : Nat) : A.pures "candidate_backbone_scores" [a, u64 i] = some (optV _root_.id ((A.read a).backbone i)) := rfl
@[attach] theorem p_slate (a : Val F) (i : Nat) : A.pures "candidate_slate_context" [a, u64 i] = some (optV _root_.id ((A.read a).slate i)) := rfl
@[attach] theorem p_decode (b : List (Val F)) : A.pures "RankResponse::decode" [.list b] =
    some (match A.core.decode b with | some rows => okV (respV rows) | none => errV (.tup [])) := rfl
@[attach] theorem p_carousel (q : Val F) : A.pures "CarouselScoring::from_query" [q] = carouselScoring q := rfl
@[attach] theorem p_scorers (v : Val F) : A.pures "scorers" [v] = fieldOf "scorers" v := rfl
@[attach] theorem p_resolve (vs : List (Val F)) : A.pures "Self::resolve_cluster" vs = some (A.helper "Self::resolve_cluster" vs) := rfl
@[attach] theorem p_parse (vs : List (Val F)) : A.pures "PhoenixCluster::parse" vs = some (A.helper "PhoenixCluster::parse" vs) := rfl
@[attach] theorem p_page (vs : List (Val F)) : A.pures "page_decode_params" vs = some (A.helper "page_decode_params" vs) := rfl
@[attach] theorem p_spec (vs : List (Val F)) : A.pures "ranker_vm_rank_spec" vs = some (A.helper "ranker_vm_rank_spec" vs) := rfl
@[attach] theorem p_begin (vs : List (Val F)) : A.pures "StageStats::begin" vs = some (A.helper "StageStats::begin" vs) := rfl
@[attach] theorem p_record (vs : List (Val F)) : A.pures "record_components" vs = some (A.helper "record_components" vs) := rfl
@[attach] theorem p_finish (vs : List (Val F)) : A.pures "finish_with_size" vs = some (A.helper "finish_with_size" vs) := rfl

@[attach] theorem a_followed (vs : List (Val F)) : A.pures "record_ranker_followed_users" vs = none ∧
    A.ask "record_ranker_followed_users" vs = some fun _ => .gave (.tup []) := ⟨rfl, rfl⟩
@[attach] theorem a_decode (vs : List (Val F)) : A.pures "record_decode_request_sent" vs = none ∧
    A.ask "record_decode_request_sent" vs = some fun _ => .gave (.tup []) := ⟨rfl, rfl⟩
@[attach] theorem a_vm (vs : List (Val F)) : A.pures "record_ranker_vm_rank" vs = none ∧
    A.ask "record_ranker_vm_rank" vs = some fun _ => .gave (.tup []) := ⟨rfl, rfl⟩
@[attach] theorem a_returned (vs : List (Val F)) : A.pures "record_decode_picks_returned" vs = none ∧
    A.ask "record_decode_picks_returned" vs = some fun _ => .gave (.tup []) := ⟨rfl, rfl⟩
@[attach] theorem a_clock (vs : List (Val F)) : A.pures "current_timestamp_millis" vs = none ∧
    A.ask "current_timestamp_millis" vs = some fun p => (A.clock p).map (optV u64) := ⟨rfl, rfl⟩
@[attach] theorem a_counts (vs : List (Val F)) : A.pures "author_counts_for" vs = none ∧
    A.ask "author_counts_for" vs = some fun p => (A.counts vs p).map .bool := ⟨rfl, rfl⟩
@[attach] theorem a_build (vs : List (Val F)) : A.pures "build_prediction_request" vs = none ∧
    A.ask "build_prediction_request" vs = some fun p => (A.build vs p).map Request.enc := ⟨rfl, rfl⟩
@[attach] theorem a_engagers (vs : List (Val F)) : A.pures "record_sent_post_engagers" vs = none ∧
    A.ask "record_sent_post_engagers" vs = some fun p => (A.engagers vs p).map fun _ => .tup [] := ⟨rfl, rfl⟩
@[attach] theorem a_immersive (vs : List (Val F)) : A.pures "build_immersive_prediction_request" vs = none ∧
    A.ask "build_immersive_prediction_request" vs = some (A.buildImmersive vs) := ⟨rfl, rfl⟩
@[attach] theorem a_predict (vs : List (Val F)) : A.pures "predict" vs = none ∧
    A.ask "predict" vs = some fun p => (A.predict vs p).map (result _root_.id) := ⟨rfl, rfl⟩
end

@[attach] theorem fltV_none : (fltV none : Val F) = .none := rfl
@[attach] theorem fltV_some (x : F) : fltV (some x) = .some (.flt x) := rfl
@[attach] theorem cold_none (e : α → Val F) : ColdProof.optV e none = .none := rfl
@[attach] theorem cold_some (e : α → Val F) (a : α) : ColdProof.optV e (some a) = .some (e a) := rfl
@[attach] theorem cold_u64 (n : Nat) : (ColdProof.u64 n : Val F) = u64 n := rfl

/-! ## Operators. The operands are written as in the texts. -/

theorem wrap_u32 (n : Int) : Bridge.wrap .u32 n = n % 2 ^ 32 := by simp [Bridge.wrap, Bridge.IntTy.lo, Bridge.IntTy.hi]
theorem wrap_usize {n : Int} (h : 0 ≤ n) (l : n < 2 ^ 64) : Bridge.wrap .usize n = n := by
  simp only [Bridge.wrap, Bridge.IntTy.lo, Bridge.IntTy.hi, Int.sub_zero, Int.add_zero]; exact Int.emod_eq_of_lt h l
end AttachProof
