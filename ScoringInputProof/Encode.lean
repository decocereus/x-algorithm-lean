import ScoringInputProof.Source
import ScoringInputProof.Semantics
import MachineBridge

/-!
How the records of `Scoring.lean` look as Rust values.

The value-model input is encoded as in `Bridge/ValueTypes.lean`, whose field lists
are checked against the parsed declarations. `RankRequest`, `RankCandidate` and
`CandidatePayload` are generated from a protobuf file that is not in the release.
Their fields here are those that the parsed functions read.
-/
namespace ScoringInputs
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
variable {α : Type} [Arith α]

/-- `MachineBridge.toS`, backwards. -/
def ofS (p : ForYou.Scoring.Scores α) : Bridge.Scores α where
  favorite_score := p.favorite_score
  reply_score := p.reply_score
  retweet_score := p.retweet_score
  photo_expand_score := p.photo_expand_score
  video_open_score := p.video_open_score
  click_score := p.click_score
  open_link_score := p.open_link_score
  profile_click_score := p.profile_click_score
  vqv_score := p.vqv_score
  share_score := p.share_score
  share_via_dm_score := p.share_via_dm_score
  share_via_copy_link_score := p.share_via_copy_link_score
  dwell_score := p.dwell_score
  quote_score := p.quote_score
  quoted_click_score := p.quoted_click_score
  quoted_vqv_score := p.quoted_vqv_score
  follow_author_score := p.follow_author_score
  not_interested_score := p.not_interested_score
  block_author_score := p.block_author_score
  mute_author_score := p.mute_author_score
  report_score := p.report_score
  not_dwelled_score := p.not_dwelled_score
  post_unexplored_score := p.post_unexplored_score
  post_video_score := p.post_video_score
  grok_analyze_score := p.grok_analyze_score
  completion_score := p.completion_score
  dwell_time := p.dwell_time
  click_dwell_time := p.click_dwell_time
  home_video_continuation_secs := p.home_video_continuation_secs
  home_profile_visit_secs := p.home_profile_visit_secs
  home_future_time_5m_secs := p.home_future_time_5m_secs

/-- `MachineBridge.toC`, backwards. -/
def ofC (c : Cand α) : Bridge.Inputs α where
  phoenix_scores := ofS c.phoenix_scores
  author_id := c.author_id
  in_network := c.in_network
  is_reply := c.is_reply
  is_retweet := c.is_retweet
  is_mutual_follow_author := c.is_mutual_follow_author
  vqv_eligible := c.vqv_eligible
  quoted_vqv_eligible := c.quoted_vqv_eligible
  min_video_duration_ms := c.min_video_duration_ms
  cold_start_lift_to_rank := c.cold_start_lift_to_rank
  weighted_score := c.weighted_score
  author_exploration_bonus := c.author_exploration_bonus
  user_video_continuation_secs := c.user_video_continuation_secs
  future_time_5m_centered_secs := c.future_time_5m_centered_secs

theorem toC_ofC (c : Cand α) : toC (ofC c) = c := rfl

/-- `CandidateScoringInputs`. -/
def candV (c : Cand α) : Val α := (ofC c).enc

/-- `ClassFactors`. -/
def factorV (f : Factors α) : Val α :=
  .struct "ClassFactors" [("engagement", .flt f.engagement), ("dwell_time", .flt f.dwell_time)]

/-- `QueryScoringContext`. -/
def ctxV (x : ForYou.Scoring.Ctx α) : Val α := .struct "QueryScoringContext"
  [("effective_oon_weight", .flt x.effective_oon_weight), ("oon_factors", optV factorV x.oon_factors),
   ("in_network_factors", optV factorV x.in_network_factors)]

/-- The protobuf `PhoenixScores`, with the fields that `From` reads. -/
def wireScoresV (p : ForYou.Scoring.Scores α) : Val α := .struct "pb::PhoenixScores" (ofS p).fields

/-- `CandidatePayload`, with the fields that `exclude_ineligible_heads` reads. -/
def payloadV (p : Payload α) : Val α := .struct "CandidatePayload"
  [("reply_ineligible", boolV p.reply_ineligible), ("share_ineligible", boolV p.share_ineligible),
   ("click_ineligible", boolV p.click_ineligible)]

/-- The payload bytes: whether there are none, and what `CandidatePayload::decode` makes of
them. `RankCand.payload` is `none` in two cases, which `empty` tells apart. -/
def bytesV (empty : Bool) : Option (Payload α) → Val α
  | some p => .ctor "Bytes" [.bool false, .ctor "Ok" [payloadV p]]
  | none => .ctor "Bytes" [.bool empty, .ctor "Err" [unit]]

/-- A candidate of the request. The flag is that of `bytesV`. -/
abbrev Sent (α : Type) := Bool × RankCand α

/-- `RankCandidate`. -/
def sentV (c : Sent α) : Val α := .struct "RankCandidate"
  [("tweet_id", u64 c.2.tweet_id), ("author_id", u64 c.2.author_id), ("score", optV .flt c.2.score),
   ("in_network", boolV c.2.in_network), ("is_reply", boolV c.2.is_reply), ("is_retweet", boolV c.2.is_retweet),
   ("is_mutual_follow_author", boolV c.2.is_mutual_follow_author),
   ("cold_start_lift_to_rank", optV u32V c.2.cold_start_lift_to_rank),
   ("min_video_duration_ms", optV i32V c.2.min_video_duration_ms),
   ("phoenix_scores", optV wireScoresV c.2.phoenix_scores), ("weighted_score", optV .flt c.2.weighted_score),
   ("experiment_payload", bytesV c.1 c.2.payload)]

/-- `RankRequest`. `viewer` is the viewer's `now_ms`, if a viewer was sent. -/
structure Req (α : Type) where
  viewer_id : Nat
  viewer : Option Int
  following : Nat
  topic : Bool
  include_top_heads : Bool
  include_all_heads : Bool
  candidates : List (Sent α)

def reqV (r : Req α) : Val α := .struct "RankRequest"
  [("viewer_id", u64 r.viewer_id),
   ("viewer", optV (fun now => .struct "ViewerContext" [("now_ms", i64V now)]) r.viewer),
   ("viewer_following_count", u32V r.following), ("topic_request", boolV r.topic),
   ("include_top_heads", boolV r.include_top_heads), ("include_all_heads", boolV r.include_all_heads),
   ("candidates", .list (r.candidates.map sentV))]

/-- The parameters that `scoring_context` and `candidate_inputs` read. -/
structure Table (t : List (String × Val α)) (p : CtxParams α) (exclude : Bool) : Prop where
  topic : Bridge.assoc "TopicOonWeightFactor" t = some (.flt p.topic_oon)
  age : Bridge.assoc "NewUserAgeThresholdSecs" t = some (u64 p.new_user_age_secs)
  newUser : Bridge.assoc "NewUserOonWeightFactor" t = some (.flt p.new_user_oon)
  oon : Bridge.assoc "OonWeightFactor" t = some (.flt p.oon)
  oonEngagement : Bridge.assoc "OonEngagementWeightFactor" t = some (.flt p.oon_engagement)
  oonDwell : Bridge.assoc "OonDwellTimeWeightFactor" t = some (.flt p.oon_dwell)
  inEngagement : Bridge.assoc "InNetworkEngagementWeightFactor" t = some (.flt p.in_engagement)
  inDwell : Bridge.assoc "InNetworkDwellTimeWeightFactor" t = some (.flt p.in_dwell)
  exclude : Bridge.assoc "ExcludeIneligibleEngagementHeads" t = some (.bool exclude)

/-- `Params`. -/
def paramsV (t : List (String × Val α)) : Val α := .struct "Params" t

/-- Feature types and metrics are names without a value of their own. -/
def features : List (String × Val α) :=
  (["TopicOonWeightFactor", "NewUserAgeThresholdSecs", "NewUserOonWeightFactor", "OonWeightFactor",
    "OonEngagementWeightFactor", "OonDwellTimeWeightFactor", "InNetworkEngagementWeightFactor",
    "InNetworkDwellTimeWeightFactor", "ExcludeIneligibleEngagementHeads", "AuthorExplorationBonus"].map
      fun n => (n, .ctor n [])) ++
  (["INELIGIBLE_HEAD_CANDIDATES", "AUTHOR_EXPLORATION_CANDIDATES", "VALUE_MODEL_CLASS_FACTORS",
    "VALUE_MODEL_STAGE"].map fun n => (n, .ctor "metric" []))

attribute [sir] List.map_cons List.map_nil features

end ScoringInputs
