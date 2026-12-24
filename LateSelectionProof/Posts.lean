import Bridge.Stateful
import FiveProof.Select

/-!
A post as the five late filters read it, and the request.

After the selection twelve hydrators write to the posts. What they write comes from services. So a late post is any `PostCandidate` in which the fields
that the filters read can be found by name (`Late`). Their values are arbitrary. `Facts` lists them. No law says what a service wrote, only that a field has
the type of its declaration.
-/
namespace LateSelectionProof
open Bridge SelectorProof
open PageProof (oflt queryV)
variable {F : Type}

/-- `SafetyLabelInfo`. `kind` is `label_type`, a number. -/
structure Label (F : Type) where
  kind : Int
  rest : List (String × Val F) := []
def Label.enc (l : Label F) : Val F := .struct "SafetyLabelInfo" (("label_type", i32V l.kind) :: l.rest)

/-- What the five late filters read of a post. -/
structure Facts (F : Type) where
  tweet_id : Nat
  retweeted_tweet_id : Option Nat := none
  ancestors : List Nat := []
  score : Option F := none
  /-- `VFCandidateHydrator` writes these two. An action is a variant name and its arguments. -/
  visibility_action : Option (String × List (Val F)) := none
  drop_ancillary_posts : Option Bool := none
  /-- `AncestorVideoHydrator` -/
  ancestor_has_video : Option Bool := none
  /-- `video_carousel_extra`: `select` appended this copy for the video carousel. -/
  extra : Bool := false
  sources : List (Source F) := []
  /-- `AdsBrandSafetyVfHydrator` writes these two. `verdict` is a variant of `BrandSafetyVerdict`. -/
  verdict : Option String := none
  labels : List (Label F) := []
  /-- `VideoMediaHydrator` writes these two. -/
  media : Option Nat := none
  hashes : Option (List String) := none

/-- The fields `fs` have these facts. -/
structure Facts.In (x : Facts F) (fs : List (String × Val F)) : Prop where
  id : assoc "tweet_id" fs = some (u64 x.tweet_id)
  repost : assoc "retweeted_tweet_id" fs = some (optV u64 x.retweeted_tweet_id)
  ancestors : assoc "ancestors" fs = some (.list (x.ancestors.map u64))
  score : assoc "score" fs = some (oflt x.score)
  action : assoc "visibility_action" fs = some (optV (fun a => .ctor a.1 a.2) x.visibility_action)
  ancillary : assoc "drop_ancillary_posts" fs = some (optV boolV x.drop_ancillary_posts)
  video : assoc "ancestor_has_video" fs = some (optV boolV x.ancestor_has_video)
  extra : assoc "video_carousel_extra" fs = some (.bool x.extra)
  sources : assoc "retrieval_sources" fs = some (.list (x.sources.map Source.enc))
  verdict : assoc "brand_safety_verdict" fs = some (optV ctorV x.verdict)
  labels : assoc "safety_labels" fs = some (.list (x.labels.map Label.enc))
  media : assoc "video_media_id" fs = some (optV u64 x.media)
  hashes : assoc "video_md5_hashes" fs = some (optV (fun l => .list (l.map .str)) x.hashes)
  /-- The action is one of upstream's enum. -/
  known : ∀ a, x.visibility_action = some a → actionWf a

/-- **A post after the late hydrators.** `fields` may have any other fields, in any order. -/
structure Late (F : Type) where
  fields : List (String × Val F)
  facts : Facts F
  has : facts.In fields

def Late.enc (p : Late F) : Val F := .struct "PostCandidate" p.fields
abbrev Late.id (p : Late F) : Nat := p.facts.tweet_id
/-- `get_original_tweet_id` -/
def Late.original (p : Late F) : Nat := p.facts.retweeted_tweet_id.getD p.facts.tweet_id
/-- `get_conversation_id`: the oldest known ancestor, else the reposted post, else the post. -/
def Late.convo (p : Late F) : Nat := p.facts.ancestors.min?.getD p.original

@[rust] theorem Late.isRef (p : Late F) : Bridge.isRef p.enc = false := rfl
@[rust] theorem Late.rd (fm : FloatModel F) (s : Env F) (p : Late F) : Bridge.rd fm s p.enc = some p.enc := rfl
@[rust] theorem Late.field (f : String) (p : Late F) : fieldV f p.enc = assoc f p.fields := rfl
@[rust] theorem Late.coerce (t : Rs) (p : Late F) : Bridge.coerce t p.enc = p.enc := by
  induction t <;> simp_all [Bridge.coerce, Late.enc]

section
variable (p : Late F)
@[rust] theorem late_id : assoc "tweet_id" p.fields = some (u64 p.facts.tweet_id) := p.has.id
@[rust] theorem late_repost : assoc "retweeted_tweet_id" p.fields = some (optV u64 p.facts.retweeted_tweet_id) := p.has.repost
@[rust] theorem late_ancestors : assoc "ancestors" p.fields = some (.list (p.facts.ancestors.map u64)) := p.has.ancestors
@[rust] theorem late_score : assoc "score" p.fields = some (optV .flt p.facts.score) := p.has.score
@[rust] theorem late_action : assoc "visibility_action" p.fields = some (optV (fun a => .ctor a.1 a.2) p.facts.visibility_action) := p.has.action
@[rust] theorem late_ancillary : assoc "drop_ancillary_posts" p.fields = some (optV boolV p.facts.drop_ancillary_posts) := p.has.ancillary
@[rust] theorem late_video : assoc "ancestor_has_video" p.fields = some (optV boolV p.facts.ancestor_has_video) := p.has.video
@[rust] theorem late_extra : assoc "video_carousel_extra" p.fields = some (.bool p.facts.extra) := p.has.extra
@[rust] theorem late_sources : assoc "retrieval_sources" p.fields = some (.list (p.facts.sources.map Source.enc)) := p.has.sources
@[rust] theorem late_verdict : assoc "brand_safety_verdict" p.fields = some (optV ctorV p.facts.verdict) := p.has.verdict
@[rust] theorem late_labels : assoc "safety_labels" p.fields = some (.list (p.facts.labels.map Label.enc)) := p.has.labels
@[rust] theorem late_media : assoc "video_media_id" p.fields = some (optV u64 p.facts.media) := p.has.media
@[rust] theorem late_hashes : assoc "video_md5_hashes" p.fields = some (optV (fun l => .list (l.map .str)) p.facts.hashes) := p.has.hashes
end

/-! ## The request -/

/-- The switches that `VideoCarouselFilter` alone reads. -/
structure Tuning (F : Type) where
  takeFromFeed : Bool := false
  position : Nat := 6
  highRisk : Bool := true
  mediumRisk : Bool := true
  authorDedupe : Bool := true
  levels : Nat := 3
  embeddingDedupe : Bool := true
  threshold : F

/-- **One request, with all that the five late filters read of it.** `fs` are its fields and `ps` its feature table. `r` is what `select` reads
(`FiveProof.Wants`), so both read one and the same request. -/
structure Asks (fs ps : List (String × Val F)) (r : TopKProof.Request F) (noVideos : Bool) (k : Tuning F) (cell : Option (Val F)) : Prop where
  wants : FiveProof.Wants fs ps r
  noVideos : assoc "exclude_videos" fs = some (.bool noVideos)
  /-- The `OnceLock` for the carousel: empty, or set to a value. -/
  cell : assoc "video_carousel" fs = some (optV id cell)
  takeFromFeed : assoc "EnableVideoCarouselTakeFromFeed" ps = some (.bool k.takeFromFeed)
  position : assoc "VideoCarouselPosition" ps = some (.int .u32 k.position)
  highRisk : assoc "EnableVideoCarouselHighRiskFilter" ps = some (.bool k.highRisk)
  mediumRisk : assoc "EnableVideoCarouselMediumRiskFilter" ps = some (.bool k.mediumRisk)
  authorDedupe : assoc "EnableVideoCarouselAuthorDedupe" ps = some (.bool k.authorDedupe)
  levels : assoc "VideoCarouselSemanticIdDedupeLevels" ps = some (.int .u32 k.levels)
  embeddingDedupe : assoc "EnableVideoCarouselEmbeddingDedupe" ps = some (.bool k.embeddingDedupe)
  threshold : assoc "VideoCarouselEmbeddingDedupeThreshold" ps = some (.flt k.threshold)
  /-- They are `u32`. -/
  small : k.position < 2 ^ 32 ∧ k.levels < 2 ^ 32
end LateSelectionProof
