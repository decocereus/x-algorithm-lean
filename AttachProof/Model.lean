import AttachProof.Eval
import OutcomeProof.Results

/-!
What the first two scorers compute, written out, how their inputs are encoded, and what they ask from outside.

Nothing here is assumed about the texts. `Phoenix.lean`, `Immersive.lean` and `Pipeline.lean` prove that running them gives these
definitions.
-/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc)
open OutcomeProof (M Fn Past Event Reply Row Cand Req Outside call metric u64 usz optV okV errV fieldOf result client respV)
variable {F : Type}

/-! ## Posts -/

/-- `PhoenixScores`: the fields that these texts read or write, and all others in `rest`. `values` is `continuous_values`. -/
structure Scores (F : Type) where
  videoOpen : Option F := none
  completion : Option F := none
  values : List (Val F × Val F) := []
  videoSecs : Option F := none
  profileSecs : Option F := none
  futureSecs : Option F := none
  rest : List (String × Val F) := []

def fltV : Option F → Val F := optV .flt
/-- A place in the picks, a `u32`. -/
def slotV (n : Nat) : Val F := .int .u32 (n : Int)

def Scores.enc (s : Scores F) : Val F := .struct "PhoenixScores" ([("video_open_score", fltV s.videoOpen), ("completion_score", fltV s.completion),
  ("continuous_values", .map s.values), ("home_video_continuation_secs", fltV s.videoSecs), ("home_profile_visit_secs", fltV s.profileSecs),
  ("home_future_time_5m_secs", fltV s.futureSecs)] ++ s.rest)

/-- `RankerVmRank`: a ranking that Phoenix sent along, and a blob for the cache. -/
structure Attach (F : Type) where
  rows : List (Row F)
  blob : Val F

def Attach.enc (a : Attach F) : Val F := .struct "RankerVmRank" [("response", respV a.rows), ("critic_cache_blob", a.blob)]

/-- **The nine fields that `PhoenixScorer::update` writes.** -/
structure Marks (F : Type) where
  scores : Scores F
  backbone : Option (Val F) := none
  /-- `served_slate_context` -/
  served : Option (Val F) := none
  /-- `prediction_request_id` -/
  request : Option Nat := none
  /-- `last_scored_at_ms` -/
  at_ : Option Nat := none
  /-- `reranker_head_tag` -/
  tag : Option Int := none
  /-- `page_decode_slot` -/
  slot : Option Nat := none
  /-- `page_decode_prob` -/
  prob : Option F := none
  /-- `ranker_vm_rank` -/
  attached : Option (Attach F) := none

/-- `PostCandidate`. `post` has the ids and, in `rest`, every field that is not named here. The six after it belong to `VMRanker`. -/
structure Post (F : Type) where
  post : ColdProof.Post F
  weighted : Option F := none
  score : Option F := none
  lift : Option Nat := none
  negative : Bool := false
  quality : Val F := .tup []
  slate : Option (Val F) := none
  heads : List (Val F) := []
  hasVideo : Option Bool := none
  media : Option Int := none
  marks : Marks F
  /-- `immersive_scores` -/
  immersive : Option (Scores F) := none

abbrev Post.id (p : Post F) : Nat := p.post.tweet_id
/-- `get_original_tweet_id`: for a repost the post that was reposted, otherwise the post itself. -/
def Post.original (p : Post F) : Nat := p.post.retweeted_tweet_id.getD p.post.tweet_id

/-- The fields that `OutcomeProof.Cand` does not name. -/
def Post.extra (p : Post F) : List (String × Val F) := [
  ("phoenix_scores", p.marks.scores.enc), ("backbone_scores", optV _root_.id p.marks.backbone), ("prediction_request_id", optV u64 p.marks.request),
  ("last_scored_at_ms", optV u64 p.marks.at_), ("reranker_head_tag", optV (.int .u32) p.marks.tag),
  ("page_decode_slot", optV slotV p.marks.slot), ("page_decode_prob", fltV p.marks.prob),
  ("immersive_scores", optV Scores.enc p.immersive), ("has_video", optV .bool p.hasVideo), ("media_count", optV (.int .i32) p.media)]

/-- The post as `VMRanker` sees it in `OutcomeProof`. That model has no `critic_cache_blob`, so `ranker_vm_rank` loses its blob here. -/
def Post.view (p : Post F) : Cand F where
  post := { p.post with rest := p.extra ++ p.post.rest }
  weighted := p.weighted
  score := p.score
  lift := p.lift
  negative := p.negative
  quality := p.quality
  slate := p.slate
  served := p.marks.served
  heads := p.heads
  attached := p.marks.attached.map (·.rows)

/-- The fields of `OutcomeProof.Cand.fields`, with all of `ranker_vm_rank`. -/
def Post.fields (p : Post F) : List (String × Val F) := [
  ("weighted_score", optV .flt p.weighted), ("score", optV .flt p.score),
  ("cold_start_lift_to_rank", optV (fun n : Nat => .int .u32 (n : Int)) p.lift), ("negative_sentiment", .bool p.negative),
  ("video_quality", p.quality), ("slate_context", optV _root_.id p.slate), ("served_slate_context", optV _root_.id p.marks.served),
  ("top_heads", .list p.heads), ("ranker_vm_rank", optV Attach.enc p.marks.attached)]
def Post.full (p : Post F) : ColdProof.Post F := { p.post with rest := p.fields ++ (p.extra ++ p.post.rest) }
/-- **A candidate as the texts see it.** -/
def Post.enc (p : Post F) : Val F := p.full.enc

/-- Nothing is lost in `view` if nothing is attached. -/
theorem view_enc {p : Post F} (h : p.marks.attached = none) : p.view.enc = p.enc := by
  unfold Cand.enc Cand.full Cand.fields Post.view Post.enc Post.full Post.fields
  rw [h]; rfl

/-! ## The request -/

/-- `ScoredPostsQuery`: what `VMRanker` reads, and what these two scorers read. `kind` is `request_type`. -/
structure Query (F : Type) where
  req : Req F
  inNetwork : Bool := false
  /-- `scoring_sequence`: the actions of the viewer. `none` is a lookup that was off or failed. A viewer without history has `some` empty sequence. -/
  sequence : Option (Val F) := none
  /-- `immersive_columnar_scoring_sequence` -/
  immersive : Option (Val F) := none
  decider : Option (Val F) := none
  prediction : Nat := 0
  time : Int := 0
  kind : String := "RequestType::ForYou"
  hidden : Bool := false
  bottom : Bool := false
  eligible : Bool := false

def Query.full (q : Query F) : Req F := { q.req with base := { q.req.base with rest := [
  ("in_network_only", .bool q.inNetwork), ("scoring_sequence", optV id q.sequence), ("immersive_columnar_scoring_sequence", optV id q.immersive),
  ("decider", optV id q.decider), ("prediction_id", u64 q.prediction), ("request_time_ms", .int .i64 q.time), ("request_type", .ctor q.kind []),
  ("video_carousel_hidden", .bool q.hidden), ("is_bottom_request", .bool q.bottom), ("video_carousel_eligible", .bool q.eligible)] ++
  q.req.base.rest } }
def Query.enc (q : Query F) : Val F := q.full.enc

/-- The switches that these texts read. -/
structure Dials (F : Type) where
  followed : Nat
  decode : Bool
  vmRank : Bool
  excursion : Bool
  indices : List Nat
  tag : Int
  cluster : Val F
  carousel : Bool
  vqv : F
  dwell : F

/-- The table holds these values, with the types that `param.rs` declares. -/
structure Reads (tbl : List (String × Val F)) (k : Dials F) : Prop where
  followed : assoc "PhoenixRankerFollowedUsersSize" tbl = some (usz k.followed)
  decode : assoc "EnablePageDecodeRerank" tbl = some (.bool k.decode)
  vmRank : assoc "EnableRankerVmRank" tbl = some (.bool k.vmRank)
  excursion : assoc "EnableHomeExcursionScores" tbl = some (.bool k.excursion)
  indices : assoc "VMRankerContinuousIndices" tbl = some (.list (k.indices.map u64))
  tag : assoc "RerankerHeadTag" tbl = some (.int .i64 k.tag)
  cluster : assoc "VideoCarouselImmersiveClusterId" tbl = some k.cluster
  carousel : assoc "EnableVideoCarousel" tbl = some (.bool k.carousel)
  vqv : assoc "VideoCarouselImmersiveVqvWeight" tbl = some (.flt k.vqv)
  dwell : assoc "VideoCarouselOpenTimesImmersiveDwellWeight" tbl = some (.flt k.dwell)

/-! ## The outside -/

/-- One entry of `page_decode_picks`. -/
structure Pick (F : Type) where
  id : Nat
  prob : F

def Pick.enc (p : Pick F) : Val F := .struct "PageDecodePick" [("tweet_id", u64 p.id), ("prob", .flt p.prob)]

/-- `VmRankResult` -/
structure VmResult (F : Type) where
  error : String
  bytes : List (Val F)
  blob : Val F

def VmResult.enc (r : VmResult F) : Val F := .struct "VmRankResult" [("error", .str r.error), ("rank_response", .list r.bytes),
  ("critic_cache_blob", r.blob)]

/-- **A good answer of Phoenix**, as the methods of `PredictNextActions` give it. The type is not published, so each method is any function
of its arguments. In particular nothing says what `scores` gives for an id that the answer does not have. -/
structure Answer (F : Type) where
  picks : List (Pick F)
  vm : Option (VmResult F)
  /-- `candidate_scores` -/
  scores : Nat → Scores F
  /-- `candidate_action_prob` -/
  prob : Nat → Int → Option F
  /-- `candidate_continuous_value` -/
  value : Nat → Int → Option F
  /-- `candidate_backbone_scores` -/
  backbone : Nat → Option (Val F)
  /-- `candidate_slate_context` -/
  slate : Nat → Option (Val F)

/-- `PredictNextActionsRequest`: what `score` reads or writes. `context` is `user_context`, and in it `followed_users`. -/
structure Request (F : Type) where
  sets : List (Val F)
  context : Option (Option (List (Val F))) := none
  pageDecode : Option (Val F) := none
  vmRank : Option (Val F) := none
  rest : List (String × Val F) := []

def Request.enc (r : Request F) : Val F := .struct "PredictNextActionsRequest" ([
  ("candidate_sets", .list (r.sets.map fun v => .struct "CandidateSet" [("candidates", v)])),
  ("user_context", optV (fun f => .struct "UserContext" [("followed_users", optV (fun ids => .struct "FollowedUsers" [("user_ids", .list ids)]) f)]) r.context),
  ("page_decode", optV id r.pageDecode), ("vm_rank", optV id r.vmRank)] ++ r.rest)

/-- **Everything that the two scorers get from outside their texts.** Each field is any function. One with `Reply` may also panic or never
come back, and may depend on its arguments and on all earlier calls. -/
structure Services (F : Type) where
  /-- What `VMRanker` gets, with the numbers and `RankResponse::decode`. -/
  core : Outside F
  /-- `PostCandidate::default()`. All its fields that these texts name are `Option`, so they are `None`, except the scores. -/
  empty : ColdProof.Post F
  emptyScores : Scores F
  emptyQuality : Val F
  /-- `Decider::enabled`. Each scorer asks at most once, so a draw is covered too. -/
  decided : Val F → String → Bool
  /-- What the methods of an answer give. The value stands for the answer. -/
  read : Val F → Answer F
  /-- `ContinuousActionName::A as usize` -/
  column : String → Nat
  /-- `SlateContext::from` -/
  slateOf : Val F → Val F
  /-- Functions whose results the texts only pass on. -/
  helper : String → List (Val F) → Val F
  clock : List (Event F) → Reply (Option Nat)
  /-- `author_counts_for` -/
  counts : List (Val F) → List (Event F) → Reply Bool
  /-- `build_prediction_request` -/
  build : List (Val F) → List (Event F) → Reply (Request F)
  /-- `record_sent_post_engagers` -/
  engagers : List (Val F) → List (Event F) → Reply Unit
  /-- `build_immersive_prediction_request` -/
  buildImmersive : List (Val F) → List (Event F) → Reply (Val F)
  /-- `PredictionDispatch::predict`. An error may be a timeout. -/
  predict : List (Val F) → List (Event F) → Reply (Except (Val F) (Val F))

def Services.blank (A : Services F) : Post F := { post := A.empty, quality := A.emptyQuality, marks := { scores := A.emptyScores } }

/-- The outside for `VMRanker`, with the same `PostCandidate::default()`. -/
def Services.out (A : Services F) : Outside F := { A.core with blank := A.blank.view }

def helpers : List String := ["Self::resolve_cluster", "PhoenixCluster::parse", "page_decode_params", "ranker_vm_rank_spec",
  "StageStats::begin", "record_components", "finish_with_size"]
def metrics : List String := ["record_ranker_followed_users", "record_decode_request_sent", "record_ranker_vm_rank", "record_decode_picks_returned"]

/-- `CarouselScoring::from_query`, as far as `needs_immersive_scores` reads it. Written by hand from two lines of that function. -/
def carouselScoring (q : Val F) : Option (Val F) := do
  let ps ← fieldOf "params" q
  let a ← OutcomeProof.param "VideoCarouselImmersiveVqvWeight" ps
  let b ← OutcomeProof.param "VideoCarouselOpenTimesImmersiveDwellWeight" ps
  pure (.struct "CarouselScoring" [("immersive_vqv_weight", a), ("open_times_immersive_dwell_weight", b)])

def Services.pures (A : Services F) (g : String) (vs : List (Val F)) : Option (Val F) :=
  if g = "enabled" then match vs with | [d, .str n] => some (.bool (A.decided d n)) | _ => none
  else if g = "as usize" then match vs with | [.ctor c []] => some (usz (A.column c)) | _ => none
  else if g = "into" then match vs with | [v] => some (A.slateOf v) | _ => none
  else if g = "page_decode_picks" then match vs with | [a] => some (.list ((A.read a).picks.map Pick.enc)) | _ => none
  else if g = "vm_rank_result" then match vs with | [a] => some (optV VmResult.enc (A.read a).vm) | _ => none
  else if g = "candidate_scores" then match vs with | [a, .int _ i] => some ((A.read a).scores i.toNat).enc | _ => none
  else if g = "candidate_action_prob" then match vs with | [a, .int _ i, .int _ c] => some (fltV ((A.read a).prob i.toNat c)) | _ => none
  else if g = "candidate_continuous_value" then match vs with | [a, .int _ i, .int _ c] => some (fltV ((A.read a).value i.toNat c)) | _ => none
  else if g = "candidate_backbone_scores" then match vs with | [a, .int _ i] => some (optV id ((A.read a).backbone i.toNat)) | _ => none
  else if g = "candidate_slate_context" then match vs with | [a, .int _ i] => some (optV id ((A.read a).slate i.toNat)) | _ => none
  else if g = "RankResponse::decode" then match vs with
    | [.list b] => some (match A.core.decode b with | some rows => okV (respV rows) | none => errV (.tup []))
    | _ => none
  else if g = "CarouselScoring::from_query" then match vs with | [q] => carouselScoring q | _ => none
  else if g = "scorers" then match vs with | [p] => fieldOf "scorers" p | _ => none
  else if helpers.contains g then some (A.helper g vs)
  else none

def Services.ask (A : Services F) (g : String) (vs : List (Val F)) : Option (List (Event F) → Reply (Val F)) :=
  if metrics.contains g then some fun _ => .gave (.tup [])
  else if g = "current_timestamp_millis" then some fun p => (A.clock p).map (optV u64)
  else if g = "author_counts_for" then some fun p => (A.counts vs p).map .bool
  else if g = "build_prediction_request" then some fun p => (A.build vs p).map Request.enc
  else if g = "record_sent_post_engagers" then some fun p => (A.engagers vs p).map fun _ => .tup []
  else if g = "build_immersive_prediction_request" then some (A.buildImmersive vs)
  else if g = "predict" then some fun p => (A.predict vs p).map (result id)
  else none

/-! ## Linking -/

section
variable (A : Services F)

def base (fns : List (String × Fn F)) : World F where
  fm := A.core.cold.fm
  blank := A.blank.enc
  fns := fns
  pures := A.pures
  ask := A.ask
  consts := [constV A.core.cold.fm Src.killSwitch, constV A.core.cold.fm Src.completedColumn, constV A.core.cold.fm Src.futureIndex,
    constV A.core.cold.fm Src.futureScale]

def reusesFn : Fn F := callFn (base A []) OutcomeProof.Src.reuses
def originalFn : Fn F := callFn (base A []) Src.originalId
def videoFn : Fn F := callFn (base A []) Src.carouselVideo
def phoenixOnFn : Fn F := callFn (base A [("reuses_cached_scores", reusesFn A)]) Src.phoenixEnable
def rankedFn : Fn F := callFn (base A []) Src.rankedByRanker
def excursionFn : Fn F := callFn (base A []) Src.homeExcursion
def valuesFn : Fn F := callFn (base A []) Src.continuousValues
def futureFn : Fn F := callFn (base A []) Src.homeFuture

def phoenixParts : List (String × Fn F) := [("get_original_tweet_id", originalFn A), ("ranked_by_ranker", rankedFn A),
  ("with_home_excursion_heads", excursionFn A), ("continuous_values", valuesFn A), ("home_future_time_5m_secs", futureFn A)]
/-- **The parsed `PhoenixScorer::score`.** -/
def phoenixFn : Fn F := callFn (base A (phoenixParts A)) Src.phoenixScore

def wantedFn : Fn F := callFn (base A []) Src.carouselWanted
def needsFn : Fn F := callFn (base A []) Src.needsImmersive
def enabledFn : Fn F := callFn (base A [("is_wanted", wantedFn A)]) Src.carouselEnabled
def ranksFn : Fn F := callFn (base A [("needs_immersive_scores", needsFn A)]) Src.ranksByImmersive
def immersiveOnFn : Fn F := callFn (base A [("video_carousel::is_enabled", enabledFn A),
  ("video_carousel::ranks_by_immersive_scores", ranksFn A)]) Src.immersiveEnable
/-- **The parsed `ImmersiveVideoScorer::score`.** -/
def immersiveFn : Fn F := callFn (base A [("get_original_tweet_id", originalFn A), ("video_carousel::is_carousel_video", videoFn A)]) Src.immersiveScore

/-! ### The pipeline -/

/-- A scorer as the loop of the pipeline sees it. -/
structure Scorer (F : Type) where
  enable : Fn F
  run : Fn F
  updateAll : Fn F

/-- A scorer whose `run` and `update_all` are the parsed default methods of the trait. No scorer replaces them. -/
def scorer (enable score update : Fn F) : Scorer F where
  enable := enable
  run := OutcomeProof.runFn A.out score
  updateAll := OutcomeProof.updateAllFn A.out update

def phoenix : Scorer F := scorer A (phoenixOnFn A) (phoenixFn A) (OutcomeProof.updateFn A.out OutcomeProof.Src.phoenixUpdate)
def immersive : Scorer F := scorer A (immersiveOnFn A) (immersiveFn A) (OutcomeProof.updateFn A.out OutcomeProof.Src.immersiveUpdate)
/-- `VMRanker`, from `OutcomeProof`. -/
def ranker : Scorer F := scorer A (OutcomeProof.callFn (OutcomeProof.base A.out []) OutcomeProof.Src.enable) (OutcomeProof.scoreFn A.out)
  (OutcomeProof.updateFn A.out OutcomeProof.Src.update)

/-- A method of the scorer that comes first in the arguments. -/
def byName (table : List (String × Scorer F)) (m : Scorer F → Fn F) : Fn F := fun vs => match vs with
  | .struct n _ :: _ => (match assoc n table with | some s => m s vs | none => OutcomeProof.stuck n)
  | _ => OutcomeProof.stuck "scorer"

/-- The parsed scorer stage of the pipeline, with any scorers. -/
def loopFn (table : List (String × Scorer F)) : Fn F :=
  callFn (base A [("enable", byName table Scorer.enable), ("run", byName table Scorer.run), ("update_all", byName table Scorer.updateAll)])
    Src.pipelineScore

/-- **The parsed scorer stage of the pipeline.** `more` are the scorers after the first two. -/
def pipelineFn (more : List (String × Scorer F)) : Fn F := loopFn A (("PhoenixScorer", phoenix A) :: ("ImmersiveVideoScorer", immersive A) :: more)
end

def phoenixV : Val F := .struct "PhoenixScorer" [("dispatch", client "phoenix")]
def immersiveV : Val F := .struct "ImmersiveVideoScorer" [("dispatch", client "phoenix")]
/-- The pipeline with its list of scorers. -/
def pipelineV (more : List (Val F)) : Val F := .struct "PhoenixCandidatePipeline" [("scorers", .list (phoenixV :: immersiveV :: more))]

/-! ## What Phoenix's scorer computes -/

section
variable (A : Services F)

/-- `PhoenixScorer::enable` -/
def phoenixOn (q : Query F) : Bool := !q.req.reuses && !q.decider.any (A.decided · "disable_home_mixer_phoenix_ranker")

/-- The place and probability of the last pick with this id. -/
def slotOf (picks : List (Pick F)) (id : Nat) : Option (Nat × F) :=
  ((picks.mapIdx fun i p => (i, p)).reverse.find? (·.2.id = id)).map fun x => (x.1, x.2.prob)

/-- `continuous_values` before `collect`: an index that is no `i32`, or that has no value, is left out. -/
def valuePairs (r : Answer F) (id : Nat) (indices : List Nat) : List (Val F × Val F) := indices.filterMap fun i : Nat =>
  if i < 2 ^ 31 then (r.value id (i : Int)).map fun x => (.int .i32 (i : Int), .ctor "as" [.str "f32", .flt x]) else none

/-- A later pair replaces an earlier one. -/
def collected (ps : List (Val F × Val F)) : List (Val F × Val F) := (mapFrom (ps.map fun p => .tup [p.1, p.2]) []).getD []

/-- `phoenix_scores` for the post `id`. -/
def scoresOf (k : Dials F) (r : Answer F) (id : Nat) : Scores F :=
  let s := r.scores id
  { s with
    completion := r.prob id 58
    values := collected (valuePairs r id k.indices)
    futureSecs := (r.value id 4).map fun x => A.core.cold.fm.mul x (A.core.cold.fm.lit 3000 1)
    videoSecs := if k.excursion then r.value id (A.column "ContinuousActionName::HomeVideoContinuationSecs") else s.videoSecs
    profileSecs := if k.excursion then r.value id (A.column "ContinuousActionName::HomeProfileVisitSecs") else s.profileSecs }

/-- **What Phoenix's answer means for one post.** Everything is looked up under its original id. -/
def marksOf (q : Query F) (k : Dials F) (now : Option Nat) (r : Answer F) (vm : Option (Attach F)) (p : Post F) : Marks F where
  scores := scoresOf A k r p.original
  backbone := r.backbone p.original
  served := (r.slate p.original).map A.slateOf
  request := some q.prediction
  at_ := now
  tag := some (k.tag % 2 ^ 32)
  slot := (slotOf r.picks p.original).map (·.1 % 2 ^ 32)
  prob := (slotOf r.picks p.original).map (·.2)
  attached := vm

abbrev note (s : String) : M F Unit := metric "record_ranker_vm_rank" [.str s]

/-- `ranked_by_ranker`, if its switch is on. -/
def attachM (k : Dials F) (r : Answer F) : M F (Option (Attach F)) :=
  if k.vmRank then match r.vm with
    | none => do note "missing"; pure none
    | some v => if v.error = "" ∧ v.bytes ≠ [] then match A.core.decode v.bytes with
        | some rows => do note "received"; pure (some ⟨rows, v.blob⟩)
        | none => do note "decode_error"; pure none
      else do note "error"; pure none
  else pure none

/-- `request.candidate_sets[0].candidates`. Without a set Rust panics. -/
def firstSet (r : Request F) : M F (Val F) := match r.sets with | v :: _ => pure v | [] => OutcomeProof.panic

/-- What is known about the users that the viewer follows. -/
def followedText : Option (Option (List (Val F))) → String
  | some (some []) => "empty"
  | some (some _) => "sent"
  | _ => "unknown"

/-- The request as it leaves. -/
def sent (q : Query F) (k : Dials F) (r : Request F) : Request F :=
  { r with pageDecode := if k.decode then some (A.helper "page_decode_params" [q.enc]) else r.pageDecode
           vmRank := if k.vmRank then some (A.helper "ranker_vm_rank_spec" [q.enc]) else r.vmRank }

abbrev clusterV (q : Query F) : Val F := A.helper "Self::resolve_cluster" [q.enc]

/-- `serve_time_ms` -/
def serveTime (q : Query F) (now : Option Nat) : Val F := .int .i64 (now.elim q.time fun n => Bridge.wrap .i64 n)

/-- Everything before the answer. -/
def askPhoenix (q : Query F) (k : Dials F) (now : Option Nat) (ps : List (Post F)) : M F (Except (Val F) (Val F)) := do
  let c ← (let vs := [q.enc, clusterV A q]; call ⟨"author_counts_for", vs⟩ (A.counts vs))
  let r ← (let vs := [q.enc, .list (ps.map Post.enc), .ctor (if q.inNetwork then "ProductSurface::HomeTimelineRankedFollowing"
      else "ProductSurface::HomeTimelineRanking") [], serveTime q now, .bool c]
    call ⟨"build_prediction_request", vs⟩ (A.build vs))
  let set ← firstSet r
  let vs := [.list (ps.map Post.enc), set]
  call ⟨"record_sent_post_engagers", vs⟩ (A.engagers vs)
  if 0 < k.followed then metric "record_ranker_followed_users" [.str (followedText r.context)]
  if k.decode then metric "record_decode_request_sent" []
  if k.vmRank then note "sent"
  let vs := [client "phoenix", q.enc, clusterV A q, (sent A q k r).enc]
  call ⟨"predict", vs⟩ (A.predict vs)

/-- `PostCandidate { .., ..Default::default() }`, as `score` returns it. -/
def fromMarks (m : Marks F) : Post F := { A.blank with marks := m }

/-- **`PhoenixScorer::score`.** One result for each post, in order. -/
def phoenixM (q : Query F) (k : Dials F) (ps : List (Post F)) : M F (List (Except (Val F) (Post F))) := do
  let now ← call ⟨"current_timestamp_millis", []⟩ A.clock
  if q.sequence.isNone then pure (ps.map fun _ => .ok A.blank)
  else match ← askPhoenix A q k now ps with
    | .error e => pure (ps.map fun _ => .error (.ctor "format!" [.str "Phoenix prediction failed: {}", e]))
    | .ok a => do
      if k.decode then metric "record_decode_picks_returned" [usz (A.read a).picks.length]
      let vm ← attachM A k (A.read a)
      pure (ps.map fun p => .ok (fromMarks A (marksOf A q k now (A.read a) vm p)))

/-! ## What the immersive scorer computes -/

/-- `is_carousel_video`. It reads what Phoenix's scorer has just written. -/
def Post.video (p : Post F) : Bool :=
  p.hasVideo == some true && p.media.all (· ≤ 1) && p.post.in_reply_to_tweet_id.isNone && p.marks.scores.videoOpen.isSome

/-- Whether the immersive scorer asks about a post. -/
def Post.needs (p : Post F) : Bool := p.video && p.immersive.isNone

/-- `ImmersiveVideoScorer::enable` -/
def immersiveOn (q : Query F) (k : Dials F) : Bool :=
  let zero := A.core.cold.fm.lit 0 1
  q.kind == "RequestType::ForYou" && k.carousel && !q.hidden && !q.bottom && q.eligible &&
    (!A.core.cold.fm.eq k.vqv zero || !A.core.cold.fm.eq k.dwell zero) && q.immersive.isSome

/-- `immersive_scores` after a good answer. -/
def immersiveOf (r : Answer F) (p : Post F) : Option (Scores F) := if p.needs then some (r.scores p.original) else p.immersive

/-- **`ImmersiveVideoScorer::score`.** -/
def immersiveM (q : Query F) (k : Dials F) (ps : List (Post F)) : M F (List (Except (Val F) (Post F))) :=
  match ps.filter Post.needs with
  | [] => pure (ps.map fun p => .ok { A.blank with immersive := p.immersive })
  | v :: vs => do
    let args := [q.enc, .list ((v :: vs).map Post.enc)]
    let r ← call ⟨"build_immersive_prediction_request", args⟩ (A.buildImmersive args)
    let args := [client "phoenix", q.enc, A.helper "PhoenixCluster::parse" [k.cluster], r]
    match ← call ⟨"predict", args⟩ (A.predict args) with
    | .error _ => pure (ps.map fun _ => .error (.ctor "format!" [.str "Immersive prediction failed: {err}"]))
    | .ok a => pure (ps.map fun p => .ok { A.blank with immersive := immersiveOf (A.read a) p })

/-! ## Writing back -/

/-- `PhoenixScorer::update` -/
def Post.mark (p x : Post F) : Post F := { p with marks := x.marks }
/-- `ImmersiveVideoScorer::update` -/
def Post.immerse (p x : Post F) : Post F := { p with immersive := x.immersive }

/-- `update_all` on a list of the right length. -/
def writeBack (g : Post F → Post F → Post F) (ps : List (Post F)) (rs : List (Except (Val F) (Post F))) : List (Post F) :=
  List.zipWith (OutcomeProof.written g) ps rs

def phoenixStage (q : Query F) (k : Dials F) (ps : List (Post F)) : M F (List (Post F)) := writeBack Post.mark ps <$> phoenixM A q k ps
def immersiveStage (q : Query F) (k : Dials F) (ps : List (Post F)) : M F (List (Post F)) := writeBack Post.immerse ps <$> immersiveM A q k ps

/-- **The first two scorers, one after the other.** Both are switched on or off before the first one runs. -/
def pairM (q : Query F) (k : Dials F) (ps : List (Post F)) : M F (List (Post F)) := do
  let ps ← if phoenixOn A q then phoenixStage A q k ps else pure ps
  if immersiveOn A q k then immersiveStage A q k ps else pure ps
end
end AttachProof
