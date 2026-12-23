import RequestPathProof.Source
import LocalValueProof.Request

/-!
What the home mixer sends to the ranker, written out: the shape of a request, its rows and its payloads, and how each looks as a Rust value.

Nothing here is assumed about the texts. `Small.lean`, `Payload.lean`, `Row.lean` and `Build.lean` prove that running them gives these values.
The messages are generated from a schema that is not in the release. Their fields here are those that the texts set, plus one that the
ranker reads and the home mixer never sets. A field that is not set has the default of `prost`: zero, `false`, empty or `None`.
-/
namespace RequestPathProof
open Bridge
open ForYou.Scoring (Arith Post' Payload RankCand)
open LocalValueProof (sourceV sentScoresV homeScoresV)
set_option autoImplicit false
variable {α : Type}

/-! ## 1. Labels and media -/

/-- `EngagementIneligible` -/
structure Marks where
  reply : Bool := false
  share : Bool := false
  click : Bool := false
  deriving DecidableEq, Repr
def Marks.enc (m : Marks) : Val α := .struct "EngagementIneligible" [("reply", .bool m.reply), ("share", .bool m.share), ("click", .bool m.click)]
def Marks.any (m : Marks) : Bool := m.reply || m.share || m.click

/-- `VideoQualityLabels` -/
structure Quality where
  watermark : Bool := false
  still : Bool := false
  lowRes : Bool := false
  deriving DecidableEq, Repr
def Quality.enc (q : Quality) : Val α := .struct "VideoQualityLabels" [("third_party_watermark", .bool q.watermark),
  ("static_or_near_static", .bool q.still), ("not_high_res", .bool q.lowRes)]
def Quality.isEmpty (q : Quality) : Bool := !(q.watermark || q.still || q.lowRes)
def Quality.union (a b : Quality) : Quality := ⟨a.watermark || b.watermark, a.still || b.still, a.lowRes || b.lowRes⟩

/-- `PostLabels` -/
structure Labels where
  marks : Marks := {}
  negative : Bool := false
  quality : Quality := {}
  deriving DecidableEq, Repr
def Labels.enc (l : Labels) : Val α := .struct "PostLabels" [("ineligible", l.marks.enc), ("negative_sentiment", .bool l.negative), ("video_quality", l.quality.enc)]
def Labels.any (l : Labels) : Bool := l.marks.any || l.negative || !l.quality.isEmpty

/-- `ContentMedia` -/
structure Media where
  ids : List Nat := []
  md5s : List String := []
  sources : List Nat := []
  deriving DecidableEq, Repr
def Media.enc (m : Media) : Val α := .struct "ContentMedia" [("media_ids", .list (m.ids.map u64)), ("md5_hashes", .list (m.md5s.map .str)),
  ("source_post_ids", .list (m.sources.map u64))]

/-! ## 2. A post -/

/-- The fields of a candidate that only the request reads. -/
structure Extras (α : Type) where
  /-- `continuous_values` -/
  extra : List α := []
  ids : Option (List Int) := none
  favs : Option Int := none
  reposts : Option Int := none
  quoted : Option Nat := none
  media : Option Media := none
  quotedMedia : Option Media := none
  hasMedia : Option Bool := none
  views : Option Nat := none
  followers : Option Int := none

/-- The fields `fc` of a `PostCandidate` hold the post `c` and the rest `x`. -/
structure Carries (fc : List (String × Val α)) (c : Post' α) (x : Extras α) : Prop where
  id : assoc "tweet_id" fc = some (u64 c.tweet_id)
  author : assoc "author_id" fc = some (u64 c.author_id)
  repost : assoc "retweeted_tweet_id" fc = some (optV u64 c.retweeted)
  network : assoc "in_network" fc = some (optV boolV c.in_network)
  reply : assoc "in_reply_to_tweet_id" fc = some (optV u64 c.in_reply_to)
  mutual_follow : assoc "is_mutual_follow_author" fc = some (optV boolV c.mutual_follow)
  video : assoc "min_video_duration_ms" fc = some (optV i32V c.min_video_duration_ms)
  scores : ∃ more, assoc "phoenix_scores" fc = some (homeScoresV c.phoenix_scores more) ∧ assoc "continuous_values" more = some (.list (x.extra.map .flt))
  weighted : assoc "weighted_score" fc = some (optV .flt c.weighted_score)
  ids : assoc "semantic_ids" fc = some (optV (fun l : List Int => .list (l.map i32V)) x.ids)
  favs : assoc "fav_count" fc = some (optV i64V x.favs)
  reposts : assoc "repost_count" fc = some (optV i64V x.reposts)
  quoted : assoc "quoted_tweet_id" fc = some (optV u64 x.quoted)
  media : assoc "content_media" fc = some (optV Media.enc x.media)
  quotedMedia : assoc "quoted_content_media" fc = some (optV Media.enc x.quotedMedia)
  hasMedia : assoc "has_media" fc = some (optV boolV x.hasMedia)
  views : assoc "view_count" fc = some (optV u64 x.views)
  followers : assoc "author_followers_count" fc = some (optV i32V x.followers)

/-- An element of `candidates`: its fields and what they hold. -/
structure Given (α : Type) where
  fields : List (String × Val α)
  post : Post' α
  more : Extras α
  carries : Carries fields post more
def Given.enc (g : Given α) : Val α := .struct "PostCandidate" g.fields

/-- The fields `fl` of a `PostCandidate` hold what the home mixer computed itself. -/
structure Computed (fl : List (String × Val α)) (score : Option α) (lift : Option Nat) (negative : Bool) (quality : Quality) : Prop where
  score : assoc "score" fl = some (optV .flt score)
  lift : assoc "cold_start_lift_to_rank" fl = some (optV u32V lift)
  negative : assoc "negative_sentiment" fl = some (.bool negative)
  quality : assoc "video_quality" fl = some quality.enc

/-- An element of `local`. -/
structure Near (α : Type) where
  fields : List (String × Val α)
  score : Option α
  lift : Option Nat
  negative : Bool
  quality : Quality
  computed : Computed fields score lift negative quality
def Near.enc (n : Near α) : Val α := .struct "PostCandidate" n.fields

/-! ## 3. The shape of a request -/

/-- `RequestShape` -/
structure Shape where
  debias : Bool := false
  pacing : Bool := false
  historyTopics : Bool := false
  postTopics : Bool := false
  dppHistory : Bool := false
  omitCached : Bool := false
  ineligible : Bool := false
  counts : Bool := false
  dedup : Bool := false
  deriving DecidableEq, Repr
def Shape.enc (h : Shape) : Val α := .struct "RequestShape" [("debias", .bool h.debias), ("pacing", .bool h.pacing), ("history_topics", .bool h.historyTopics),
  ("post_topics", .bool h.postTopics), ("dpp_history", .bool h.dppHistory), ("omit_cached_weighted_score", .bool h.omitCached),
  ("engagement_ineligible", .bool h.ineligible), ("engagement_counts", .bool h.counts), ("content_dedup_inputs", .bool h.dedup)]

/-- The feature switches that the texts of this file read. Their values are not in the release, only defaults. -/
structure Flags where
  mode : String := "weighted"
  debias : Bool := true
  pacing : Bool := false
  historyTopics : Bool := false
  postTopics : Bool := false
  dppHistory : Bool := false
  ineligible : Bool := true
  counts : Bool := false
  dedup : Bool := true
  hood : Bool := false
  frame : Bool := false
  card : Bool := false
  ranking : Bool := true
  setting : Bool := false
  exact : Bool := false
  deriving DecidableEq, Repr
/-- The parameter table has these values under the names of the features. -/
structure Flags.In (f : Flags) (t : List (String × Val α)) : Prop where
  mode : assoc "ValueModelMode" t = some (.str f.mode)
  debias : assoc "VMRankerSendDebiasInputs" t = some (.bool f.debias)
  pacing : assoc "VMRankerSendPacingInputs" t = some (.bool f.pacing)
  historyTopics : assoc "VMRankerSendHistoryTopics" t = some (.bool f.historyTopics)
  postTopics : assoc "VMRankerSendPostTopics" t = some (.bool f.postTopics)
  dppHistory : assoc "VMRankerSendDppHistory" t = some (.bool f.dppHistory)
  ineligible : assoc "VMRankerSendEngagementIneligible" t = some (.bool f.ineligible)
  counts : assoc "VMRankerNegativityDemotionEnabled" t = some (.bool f.counts)
  dedup : assoc "VMRankerSendContentDedupInputs" t = some (.bool f.dedup)
  hood : assoc "EnableUnderTheHood" t = some (.bool f.hood)
  frame : assoc "EnableUnderTheHoodFrame" t = some (.bool f.frame)
  card : assoc "EnablePostHeadsCard" t = some (.bool f.card)
  ranking : assoc "EnableRanking" t = some (.bool f.ranking)
  setting : assoc "EnableUnderTheHoodSetting" t = some (.bool f.setting)
  exact : assoc "EnableExactPostHeads" t = some (.bool f.exact)

/-- `FsRecipientInputs`. `rest` holds two fields that the request does not read. -/
structure Viewer (α : Type) where
  user : Nat
  country : String
  language : String
  app : Int
  version : Option String
  roles : List String
  datacenter : String
  phone : Bool
  resurrection : Option Int
  product : String
  now : Int
  overrides : List (Val α × Val α)
  rest : List (String × Val α) := []
def Viewer.fields (v : Viewer α) : List (String × Val α) := [("user_id", u64 v.user), ("country_code", .str v.country), ("language_code", .str v.language),
  ("client_app_id", i64V v.app), ("client_version", optV .str v.version), ("user_roles", .list (v.roles.map .str)), ("datacenter", .str v.datacenter),
  ("has_phone_number", .bool v.phone), ("resurrection_time_ms", optV i64V v.resurrection), ("product", .str v.product), ("now_ms", i64V v.now),
  ("fs_overrides", .map v.overrides)]
def Viewer.enc (v : Viewer α) : Val α := .struct "FsRecipientInputs" (v.fields ++ v.rest)
/-- `pb::ViewerContext` -/
def Viewer.sent (v : Viewer α) : Val α := .struct "pb::ViewerContext" v.fields

/-- What the request reads of a `ScoredPostsQuery`. -/
structure Ask (α : Type) where
  user : Nat
  /-- `request_time_ms` -/
  time : Int
  cached : Bool
  rescore : Bool
  topicIds : List Int
  hoodRequest : Bool
  hoodSetting : Bool
  /-- The variant of `RequestType`. -/
  kind : String
  historyTopics : Option (Val α)
  recentViews : List (Val α)
  viewer : Option (Viewer α)

structure Ask.In (a : Ask α) (t fq : List (String × Val α)) : Prop where
  params : assoc "params" fq = some (.struct "Params" t)
  user : assoc "user_id" fq = some (u64 a.user)
  time : assoc "request_time_ms" fq = some (i64V a.time)
  cached : assoc "has_cached_posts" fq = some (.bool a.cached)
  rescore : assoc "rescore_cached_posts" fq = some (.bool a.rescore)
  topicIds : assoc "topic_ids" fq = some (.list (a.topicIds.map i64V))
  hoodRequest : assoc "is_under_the_hood_request" fq = some (.bool a.hoodRequest)
  hoodSetting : assoc "under_the_hood_setting_enabled" fq = some (.bool a.hoodSetting)
  kind : assoc "request_type" fq = some (.ctor a.kind [])
  historyTopics : assoc "history_topics" fq = some (optV id a.historyTopics)
  recentViews : assoc "recent_views" fq = some (.list a.recentViews)
  viewer : assoc "fs_recipient_inputs" fq = some (optV Viewer.enc a.viewer)

/-- `query.request_type == RequestType::ForYou` -/
def Ask.forYou (a : Ask α) : Bool := decide (a.kind = "RequestType::ForYou")
/-- `reuses_cached_scores` -/
def Ask.reuses (a : Ask α) : Bool := a.cached && !a.rescore
/-- `heads_card::eligible` -/
def eligible (f : Flags) (a : Ask α) : Bool := a.forYou && !a.hoodRequest && decide (a.user ≠ 0) && f.hood && f.frame && f.card && f.ranking
/-- `heads_card::shows` -/
def shows (f : Flags) (a : Ask α) : Bool := eligible f a && (!f.setting || a.hoodSetting)
/-- `heads_card::shows_exact` -/
def exact (f : Flags) (a : Ask α) : Bool := shows f a && f.exact
/-- `under_the_hood::includes_top_heads` -/
def topHeads (f : Flags) (a : Ask α) : Bool := a.hoodRequest || shows f a
def multiplicative (f : Flags) : Bool := decide (f.mode = "multiplicative")
/-- `ranker_reads_heads`: whether the ranker will need the predictions and not only a cached score. -/
def readsHeads (f : Flags) (a : Ask α) : Bool := !a.reuses || topHeads f a || multiplicative f

/-- What `from_query` returns. -/
def shapeOf (f : Flags) (a : Ask α) : Shape where
  debias := readsHeads f a && f.debias
  pacing := f.pacing
  historyTopics := f.historyTopics && a.historyTopics.isSome
  postTopics := f.postTopics && !a.recentViews.isEmpty
  dppHistory := a.forYou && f.dppHistory
  omitCached := multiplicative f
  ineligible := readsHeads f a && f.ineligible
  counts := f.counts
  dedup := f.dedup

/-! ## 4. What comes from elsewhere -/

/-- **Everything that `build` gets from texts that are not run here.** Each field is any function of its arguments. -/
structure Elsewhere (α : Type) where
  /-- `content_features::build` -/
  features : Val α → Val α
  /-- `content_features::build_quoted` -/
  quotedFeatures : Val α → Option (Val α)
  /-- `content_features_proto` -/
  wire : Val α → Val α
  /-- `dpp_history` -/
  history : Val α → List (Val α)
  /-- `served_request_type` -/
  servedType : Val α → Val α
  /-- `proto_request_type` -/
  wireType : Val α → Val α
  /-- `request_payload`, for the three flags debias, history topics and post topics: whether there are no bytes, and what `decode` gives back. -/
  payload : Val α → List (Val α) → Bool → Bool → Bool → Bool × Val α

/-! ## 5. Payload bytes -/

/-- A protobuf field that is not written: it has its default and no presence of its own. `Some(0)` is written. -/
def blankV : Val α → Bool
  | .none => true
  | .bool b => !b
  | .int _ n => decide (n = 0)
  | .list vs => vs.isEmpty
  | _ => false
/-- An integer literal gets the type of its field. The payload has only `u64` integers. -/
def typed : Val α → Val α
  | .int .lit n => .int .u64 n
  | v => v
/-- `encode_to_vec`: whether there are no bytes, and what `decode` gives back. **That `decode` undoes `encode_to_vec` is assumed**, as it is by
`ScoringInputs`. A message with only defaults has no bytes. -/
def encodeV : Val α → Val α
  | .struct n fs => .ctor "Bytes" [.bool (fs.all fun f => blankV f.2), .ctor "Ok" [.struct n (fs.map fun f => (f.1, typed f.2))]]
  | v => v

/-- `CandidatePayload` -/
structure Sheet (α : Type) where
  features : Option (Val α) := none
  quotedFeatures : Option (Val α) := none
  hasMedia : Option Bool := none
  quoted : Nat := 0
  views : Option Nat := none
  followers : Option Nat := none
  topics : Option (Val α) := none
  labels : Labels := {}
  mediaIds : List Nat := []
  md5s : List String := []
  sources : List Nat := []
def Sheet.fields (p : Sheet α) (quoted : Val α) : List (String × Val α) := [("content_features", optV id p.features),
  ("quoted_content_features", optV id p.quotedFeatures), ("has_media", optV .bool p.hasMedia), ("quoted_tweet_id", quoted), ("view_count", optV u64 p.views),
  ("author_followers_count", optV u64 p.followers), ("topics", optV id p.topics), ("reply_ineligible", .bool p.labels.marks.reply),
  ("share_ineligible", .bool p.labels.marks.share), ("click_ineligible", .bool p.labels.marks.click), ("negative_sentiment", .bool p.labels.negative),
  ("video_third_party_watermark", .bool p.labels.quality.watermark), ("video_static_or_near_static", .bool p.labels.quality.still),
  ("video_not_high_res", .bool p.labels.quality.lowRes), ("content_media_ids", .list (p.mediaIds.map u64)), ("content_media_md5s", .list (p.md5s.map .str)),
  ("content_media_source_post_ids", .list (p.sources.map u64))]
def Sheet.enc (p : Sheet α) : Val α := .struct "CandidatePayload" (p.fields (u64 p.quoted))
/-- Nothing in it differs from the default. -/
def Sheet.blank (p : Sheet α) : Bool := p.features.isNone && p.quotedFeatures.isNone && p.hasMedia.isNone && decide (p.quoted = 0) && p.views.isNone &&
  p.followers.isNone && p.topics.isNone && !p.labels.any && p.mediaIds.isEmpty && p.md5s.isEmpty && p.sources.isEmpty
/-- `experiment_payload` of a row. -/
def Sheet.bytes (p : Sheet α) : Val α := .ctor "Bytes" [.bool p.blank, .ctor "Ok" [p.enc]]

/-- `u64::try_from` -/
def natOf (n : Int) : Option Nat := if 0 ≤ n then some n.toNat else none
/-- `[&a, &b].into_iter().flatten()` -/
def both (x : Extras α) : List Media := x.media.toList ++ x.quotedMedia.toList

/-- What `candidate_payload` returns. The media of the post come before those of the quoted post, and nothing is deduplicated here. -/
def sheetOf (E : Elsewhere α) (h : Shape) (cv : Val α) (x : Extras α) (topics : Option (Val α)) (l : Labels) : Sheet α where
  features := if h.debias then some (E.wire (E.features cv)) else none
  quotedFeatures := if h.debias then (E.quotedFeatures cv).map E.wire else none
  hasMedia := if h.debias then some (x.hasMedia.getD false) else none
  quoted := if h.debias || h.dedup then x.quoted.getD 0 else 0
  views := if h.debias || h.pacing then x.views else none
  followers := if h.debias || h.pacing then x.followers.bind natOf else none
  topics := topics
  labels := l
  mediaIds := if h.dedup then (both x).flatMap (·.ids) else []
  md5s := if h.dedup then (both x).flatMap (·.md5s) else []
  sources := if h.dedup then (both x).flatMap (·.sources) else []

/-! ## 6. Rows and the request -/

/-- `pb::RankCandidate` -/
structure Row (α : Type) where
  post : Post' α
  score : Option α
  lift : Option Nat
  extra : List α
  weighted : Option α
  ids : List Int
  favs : Option Int
  reposts : Option Int
  /-- What the payload decodes to. A row without a payload has the empty one. -/
  sheet : Sheet α

def Row.enc [Arith α] (r : Row α) : Val α := .struct "pb::RankCandidate" [("tweet_id", u64 r.post.tweet_id), ("author_id", u64 r.post.author_id),
  ("retweeted_tweet_id", sourceV r.post.retweeted), ("score", optV .flt r.score), ("in_network", .bool (r.post.in_network.getD false)),
  ("is_retweet", .bool r.post.retweeted.isSome), ("is_reply", .bool r.post.in_reply_to.isSome),
  ("is_mutual_follow_author", .bool (r.post.mutual_follow == some true)), ("cold_start_lift_to_rank", optV u32V r.lift),
  ("min_video_duration_ms", optV i32V r.post.min_video_duration_ms), ("phoenix_scores", .some (sentScoresV r.post.phoenix_scores r.extra)),
  ("weighted_score", optV .flt r.weighted), ("semantic_ids", .list (r.ids.map i32V)), ("fav_count", optV i64V r.favs), ("repost_count", optV i64V r.reposts),
  ("experiment_payload", r.sheet.bytes)]

/-- Whether `candidate` calls `candidate_payload`. -/
def pays (h : Shape) (x : Extras α) (topics : Option (Val α)) (l : Labels) : Bool :=
  h.debias || h.pacing || topics.isSome || l.any || (h.dedup && (x.quoted.isSome || x.media.isSome))

/-- What `RequestShape::candidate` returns. -/
def rowOf (E : Elsewhere α) (h : Shape) (g : Given α) (n : Near α) (topics : Option (Val α)) (l : Labels) : Row α where
  post := g.post
  score := n.score
  lift := n.lift
  extra := g.more.extra
  weighted := if h.omitCached then none else g.post.weighted_score
  ids := g.more.ids.getD []
  favs := if h.counts then g.more.favs else none
  reposts := if h.counts then g.more.reposts else none
  sheet := if pays h g.more topics l then sheetOf E h g.enc g.more topics l else {}

/-- The labels of post `i`: only the three marks are from `labels`. The other two fields are the local ones. A missing entry has no marks. -/
def labelsAt (ls : List Labels) (n : Near α) (i : Nat) : Labels := { marks := (ls[i]?.getD {}).marks, negative := n.negative, quality := n.quality }

/-- **The rows of the request.** `zip` stops at the shorter list. A missing topic entry is no topic. -/
def rowsOf (E : Elsewhere α) (h : Shape) (gs : List (Given α)) (ns : List (Near α)) (ts : List (Option (Val α))) (ls : List Labels) : List (Row α) :=
  (gs.zip ns).zipIdx.map fun p => rowOf E h p.1.1 p.1.2 (ts[p.2]?.join) (labelsAt ls p.1.2 p.2)

/-- `u64::try_from(t).unwrap_or(0)`. The evaluator does not give the literal the type of the field. -/
def stampV [Arith α] (t : Int) : Val α := sourceV (natOf t)

/-- `pb::RankRequest` -/
structure Request (α : Type) where
  viewerId : Nat
  time : Int
  rows : List (Row α)
  viewer : Option (Viewer α)
  topicRequest : Bool
  topHeads : Bool
  allHeads : Bool
  history : List (Val α)
  servedType : Val α
  /-- `experiment_payload`, if it is set. -/
  payload : Option (Bool × Val α)

def noBytes : Val α := .ctor "Bytes" [.bool true, .ctor "Ok" [.tup []]]
def bytesOf (p : Bool × Val α) : Val α := .ctor "Bytes" [.bool p.1, .ctor "Ok" [p.2]]

/-- `viewer_following_count` is a field that the ranker reads. The home mixer does not set it, so it is zero. -/
def Request.enc [Arith α] (r : Request α) : Val α := .struct "pb::RankRequest" [("viewer_id", u64 r.viewerId), ("request_timestamp_ms", stampV r.time),
  ("candidates", .list (r.rows.map Row.enc)), ("value_model_id", .str "dpp"), ("compute_value_model", .bool true), ("viewer", optV Viewer.sent r.viewer),
  ("topic_request", .bool r.topicRequest), ("include_top_heads", .bool r.topHeads), ("include_all_heads", .bool r.allHeads), ("dpp_history", .list r.history),
  ("request_type", r.servedType), ("viewer_following_count", u32V 0), ("experiment_payload", (r.payload.map bytesOf).getD noBytes)]

/-- **What `build` returns.** -/
def requestOf (E : Elsewhere α) (h : Shape) (f : Flags) (a : Ask α) (qv : Val α) (gs : List (Given α)) (ns : List (Near α)) (ts : List (Option (Val α)))
    (ls : List Labels) : Request α where
  viewerId := a.user
  time := a.time
  rows := rowsOf E h gs ns ts ls
  viewer := a.viewer
  topicRequest := !a.topicIds.isEmpty
  topHeads := topHeads f a
  allHeads := exact f a
  history := if h.dppHistory then E.history qv else []
  servedType := E.wireType (E.servedType qv)
  payload := if h.debias || h.historyTopics || h.postTopics then some (E.payload qv (gs.map Given.enc) h.debias h.historyTopics h.postTopics) else none

end RequestPathProof
