import RequestPathProof.Pool
import LocalValueProof.Witness

/-! Posts and queries for the requests that `RankRequestPath.lean` writes out in exact numbers. -/
namespace RequestPathProof
open Bridge
open ForYou.Scoring (Arith Post')
set_option autoImplicit false
variable {α : Type}

/-! ## Any post is a candidate -/

/-- The fields of a candidate that hold `p` and `x`. -/
def fieldsOf (p : Post' α) (x : Extras α) : List (String × Val α) := [("tweet_id", u64 p.tweet_id), ("author_id", u64 p.author_id),
  ("retweeted_tweet_id", optV u64 p.retweeted), ("in_network", optV boolV p.in_network), ("in_reply_to_tweet_id", optV u64 p.in_reply_to),
  ("is_mutual_follow_author", optV boolV p.mutual_follow), ("min_video_duration_ms", optV i32V p.min_video_duration_ms),
  ("phoenix_scores", LocalValueProof.homeScoresV p.phoenix_scores [("continuous_values", .list (x.extra.map .flt))]), ("weighted_score", optV .flt p.weighted_score),
  ("semantic_ids", optV (fun l : List Int => .list (l.map i32V)) x.ids), ("fav_count", optV i64V x.favs), ("repost_count", optV i64V x.reposts),
  ("quoted_tweet_id", optV u64 x.quoted), ("content_media", optV Media.enc x.media), ("quoted_content_media", optV Media.enc x.quotedMedia),
  ("has_media", optV boolV x.hasMedia), ("view_count", optV u64 x.views), ("author_followers_count", optV i32V x.followers)]
def given (p : Post' α) (x : Extras α := {}) : Given α := ⟨fieldsOf p x, p, x, by constructor <;> first | rfl | exact ⟨_, rfl, rfl⟩⟩
/-- What the home mixer computed for a post. -/
def near (score : α) (weighted : Option α := none) (lift : Option Nat := none) (negative : Bool := false) (quality : Quality := {}) : Near α :=
  ⟨[("score", .some (.flt score)), ("weighted_score", optV .flt weighted), ("cold_start_lift_to_rank", optV u32V lift), ("negative_sentiment", .bool negative),
    ("video_quality", quality.enc)], some score, lift, negative, quality, by constructor <;> rfl⟩

/-- Features that are only a name. -/
def named : Elsewhere α where
  features := fun _ => .str "features"
  quotedFeatures := fun _ => some (.str "quoted features")
  wire := id
  history := fun _ => []
  servedType := fun _ => .int .i32 0
  wireType := id
  payload := fun _ _ _ _ _ => (false, .str "request payload")

/-! ## What the examples share -/

def pair : List (Given Rat) := [given { tweet_id := 1 }, given { tweet_id := 2 }]

def cachedAsk : Ask Rat where
  user := 9
  time := 1000
  cached := true
  rescore := false
  topicIds := []
  hoodRequest := false
  hoodSetting := false
  kind := "RequestType::ForYou"
  historyTopics := none
  recentViews := []
  viewer := none

def showing : Flags := { hood := true, frame := true, card := true, exact := true }

/-! ## A request for every pool

It has the defaults of the release and the outside of `LocalValueProof/Witness.lean`. -/

section
open LocalValueProof (homeScoresV Holds Asks)
open Bridge.Machine (f64)
open LocalValueProof.Witness (pow outside table knobs)
set_option maxHeartbeats 1000000

/-- A candidate of `RankerOutcome.lean` that holds `p` and `x`. -/
def whole (p : Post' Float) (x : Extras Float) (negative : Bool) (quality : Quality) : OutcomeProof.Cand Float where
  post := { tweet_id := p.tweet_id, author_id := p.author_id, in_reply_to_tweet_id := p.in_reply_to, retweeted_tweet_id := p.retweeted, fav_count := x.favs
            author_followers_count := x.followers, rest := [("phoenix_scores", homeScoresV p.phoenix_scores [("continuous_values", .list (x.extra.map .flt))]),
    ("in_network", optV boolV p.in_network), ("is_mutual_follow_author", optV boolV p.mutual_follow), ("min_video_duration_ms", optV i32V p.min_video_duration_ms),
    ("quoted_video_duration_ms", optV i32V p.quoted_video_duration_ms), ("semantic_ids", optV (fun l : List Int => .list (l.map i32V)) x.ids),
    ("repost_count", optV i64V x.reposts), ("quoted_tweet_id", optV u64 x.quoted), ("content_media", optV Media.enc x.media),
    ("quoted_content_media", optV Media.enc x.quotedMedia), ("has_media", optV boolV x.hasMedia), ("view_count", optV u64 x.views)] }
  weighted := p.weighted_score
  negative := negative
  quality := quality.enc
theorem whole_holds (p : Post' Float) (x : Extras Float) (n : Bool) (y : Quality) : Holds (whole p x n y) p ∧ Rest (whole p x n y) p x :=
  ⟨by constructor <;> first | rfl | exact ⟨_, rfl⟩, by constructor <;> first | rfl | exact ⟨_, rfl⟩ | exact ⟨_, rfl, rfl⟩⟩

/-- The table with these switches. -/
def Flags.table (f : Flags) : List (String × Val Float) := [("ValueModelMode", .str f.mode), ("VMRankerSendDebiasInputs", .bool f.debias), ("VMRankerSendPacingInputs", .bool f.pacing),
  ("VMRankerSendHistoryTopics", .bool f.historyTopics), ("VMRankerSendPostTopics", .bool f.postTopics), ("VMRankerSendDppHistory", .bool f.dppHistory),
  ("VMRankerSendEngagementIneligible", .bool f.ineligible), ("VMRankerNegativityDemotionEnabled", .bool f.counts), ("VMRankerSendContentDedupInputs", .bool f.dedup),
  ("EnableUnderTheHood", .bool f.hood), ("EnableUnderTheHoodFrame", .bool f.frame), ("EnablePostHeadsCard", .bool f.card), ("EnableRanking", .bool f.ranking),
  ("EnableUnderTheHoodSetting", .bool f.setting), ("EnableExactPostHeads", .bool f.exact)]
/-- A query that holds `a`. The viewer has 120 followers. -/
def asking (f : Flags) (a : Ask Float) : OutcomeProof.Req Float where
  base := { params := f.table ++ RankerOutcome.declared outside ++ table (f64 pow) f.mode, topic_ids := a.topicIds, rest := [
    ("user_features", .struct "UserFeatures" [("follower_count", optV i64V (some 120))]), ("user_id", u64 a.user), ("request_time_ms", i64V a.time),
    ("is_under_the_hood_request", .bool a.hoodRequest), ("under_the_hood_setting_enabled", .bool a.hoodSetting), ("request_type", .ctor a.kind []),
    ("history_topics", optV id a.historyTopics), ("recent_views", .list a.recentViews), ("fs_recipient_inputs", optV Viewer.enc a.viewer)] }
  hasCached := a.cached
  rescore := a.rescore
theorem asking_reads (f : Flags) (a : Ask Float) : Reads' (asking f a) f a := by constructor <;> first | rfl | (constructor <;> rfl)
theorem asking_asks (f : Flags) (a : Ask Float) : Asks (asking f a) (knobs (f64 pow) f.mode) (some 120) := by
  constructor
  · constructor <;> rfl
  · exact ⟨_, _, rfl, rfl⟩
/-- `outside` with any topics and labels, which may depend on the arguments and on all earlier calls. -/
def answering (topics : List (Val Float) → List (OutcomeProof.Event Float) → List (Option (Val Float))) (labels : List (Val Float) → List (OutcomeProof.Event Float) → List (Bool × Quality)) :
    OutcomeProof.Outside Float :=
  { outside with topics := fun vs past => .gave ((topics vs past).map (optV id)), labels := fun vs past => .gave ((labels vs past).map fun l => ⟨l.1, l.2.enc⟩) }
theorem answering_typed {tp lb} : Typed (answering tp lb) where
  topics vs past ts e := by cases e; exact ⟨_, rfl⟩
  labels vs past ls e l m := by
    cases e
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp m
    exact ⟨_, rfl⟩
theorem answering_answers {tp lb} : (answering tp lb).Answers := by constructor <;> intro _ _ <;> exact ⟨_, rfl⟩

/-- The conditions of `RankerOutcome.score_source` hold for this query, if the follower counts are `i32`, with the clock and draws of `outside` and any services. -/
theorem asking_set {O : OutcomeProof.Outside Float} (same : O.cold = outside.cold) (E : Elsewhere Float) (marks : List (Val Float) → List (OutcomeProof.Event Float) → Nat → Marks) (f : Flags) (a : Ask Float) (cs : List (OutcomeProof.Cand Float))
    (c : ColdProof.Counts (cs.map OutcomeProof.Cand.full)) :
    RankerOutcome.Setting (withRequest (f64 pow) (LocalValueProof.withText (f64 pow) O) E marks) (asking f a) cs (ColdStartSelection.published outside.cold.fm)
      (RankerOutcome.defaults outside) where
  laws := by show ColdProof.Laws O.cold; rw [same]; exact LocalValueProof.Witness.machine.laws
  cold := by constructor <;> first | rfl | simp [ColdStartSelection.published]
  knobs := by constructor <;> rfl
  counts := c
end

end RequestPathProof
