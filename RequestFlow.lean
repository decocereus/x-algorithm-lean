import Entry
import FilterComposition
import Filters
import Retrieval

/-!
One connected For You path at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122: request, query, source gates,
candidate hydration, filters, wire posts, feed filters and response.

`Entry.lean` takes the candidate pipeline as an argument. `Connected` below is
that argument, built from the gates in `Retrieval.lean`, the filter lists in
`Filters.lean` and the middle stages in `FilterComposition.lean`. The projections
between those models are written out here. Remote answers are arbitrary values in
`Answers`.

`Stages` holds the two stages that other modules own, each with one contract.
`published` fills the first from `FilterComposition`. The blender's contract is
still an assumption. See notes/RequestFlow.md. checks/RequestFlow.py compares the
new projections with the source.
-/
namespace ForYou.RequestFlow
open XFilters (Cand survivors phoenixPre phoenixPost Selects settled Eligible strip Conserves)
open Retrieval.Pipeline (SourceId sourceOrder Flags enabled fetch hydrate Hydrator applyAll checkedLen)

abbrev FQuery := XFilters.Query
abbrev FeedItem := Entry.FeedItem

def u64 (n : Nat) : UInt64 := UInt64.ofNat n

@[simp] theorem u64_toNat (i : UInt64) : u64 i.toNat = i := UInt64.ofNat_toNat

/-! ## 1. What the deployment and the other services supply -/

/-- Switches read by the source gates and by two query hydrators, with the
published defaults of params/param.rs. The filters' own switches are `filters`. -/
structure Settings where
  phoenix : Bool := true
  moe : Bool := false
  sid : Bool := false
  mixer : Bool := false
  popular : Bool := true
  popularVideo : Bool := false
  carouselMoe : Bool := false
  cachedPosts : Bool := true
  skipCacheOnRefresh : Bool := false
  /-- `EnableUrtMigrationComponents`, which turns on the served-history hydrator. -/
  servedHistory : Bool := true
  adsOnly : Bool := false
  filters : XFilters.Params := {}

/-- Functions that live outside the release or in another module. -/
structure Config where
  settings : Entry.SwitchInputs → Settings := fun _ => {}
  ext : XFilters.Ext := {}
  /-- `RequestContext::parse`, as the filters and the cache hydrator read it. -/
  context : String → XFilters.ReqCtx := fun _ => .other
  explicitRefresh : String → Bool := fun _ => false
  /-- `PostCandidate::carousel_only` of a cached post. -/
  carouselOnly : Cand → Bool := fun _ => false
  /-- `safety_label_to_proto`. -/
  label : Int → Option Int := fun _ => none
  /-- What the feed filters read from an ad, a verdict and an `sfa_score`. -/
  ad : String → XFilters.Ad := fun _ => { postId := 0 }
  verdict : Int → XFilters.Verdict := fun _ => .medium
  sfa : Nat → XFilters.F64 := fun _ => .nan
  /-- util/video_carousel.rs sorts the videos, so ranking adds none. -/
  ranks : ∀ xs, ∀ v ∈ ext.rankVideos xs, v ∈ xs := by exact fun _ _ h => h

/-- Items from the feed sources that return no post. -/
inductive Extra where
  | ad (entryId : String)
  | whoToFollow (hasResponse : Bool)
  | prompt (p : Entry.Prompt)
  | frame (f : Entry.Frame)
  | survey

def Extra.item : Extra → Entry.Item
  | ad s => .ad s
  | whoToFollow b => .whoToFollow b
  | prompt p => .prompt p
  | frame f => .frame f
  | survey => .survey

/-- The feed sources of for_you_candidate_pipeline.rs, in order. -/
inductive FeedSource where
  | scoredPosts | ads | whoToFollow | prompts | pushToHome | jetfuelFrame | jetfuelDirectFrame
  | feedSurvey
  deriving DecidableEq, Repr

def feedSources : List FeedSource := [.scoredPosts, .ads, .whoToFollow, .prompts, .pushToHome,
  .jetfuelFrame, .jetfuelDirectFrame, .feedSurvey]

/-- The candidate hydrators of phoenix_candidate_pipeline.rs, in order. -/
inductive HydratorId where
  | quote | coreData | phoenixReplyAncestors | bidirectionalFollow | subscription | mediaInfo
  | blockedBy | filteredTopics | gizmoduck | languageCode | engagementCounts
  | authorEngagementCounts | semanticId | postEngagers | softNsfwLabel | inNetwork
  deriving DecidableEq, Repr

def hydratorOrder : List HydratorId := [.quote, .coreData, .phoenixReplyAncestors,
  .bidirectionalFollow, .subscription, .mediaInfo, .blockedBy, .filteredTopics, .gizmoduck,
  .languageCode, .engagementCounts, .authorEngagementCounts, .semanticId, .postEngagers,
  .softNsfwLabel, .inNetwork]

/-- Every remote answer after the query is built. `none` and `error` are failures. -/
structure Answers where
  /-- Served-history IDs, and whether the carousel may be shown. -/
  servedHistory : Option (List Nat × Bool) := none
  carouselTapped : Bool := false
  /-- Under-the-hood setting and trace limit. -/
  hoodSetting : Option (Bool × Bool) := none
  blocked : Option (List Int64) := none
  muted : Option (List Int64) := none
  followed : Option (List Int64) := none
  subscribed : Option (List Int64) := none
  /-- The decoded Redis entry. A missing key is `some []`. -/
  cached : Option (List Cand) := none
  ownBloom : List (UInt64 → Bool) := []
  crossBloom : List (UInt64 → Bool) := []
  hasSequence : Bool := false
  sequenceLength : Option Nat := none
  signals : Bool := false
  rankerKilled : Bool := false
  moeKilled : Bool := false
  nsfwLevel : Option XFilters.NsfwLevel := none
  carouselHidden : Bool := false
  seenVideos : List UInt64 := []
  /-- The reply of each retrieval source other than the cache. -/
  source : SourceId → FQuery → Except String (List Cand) := fun _ _ => .ok []
  /-- One answer per candidate for each hydrator other than the in-network one. -/
  hydrator : HydratorId → FQuery → List Cand → List (Option Cand) := fun _ _ _ => []
  /-- Response fields that no filter reads, such as scores and screen names. -/
  dress : FQuery → Cand → Entry.Candidate := fun _ _ => { tweetId := 0 }
  extra : FeedSource → Except String (List (Int × Extra)) := fun _ => .ok []
  /-- The pushed post, if the tweet service knows it. -/
  pushed : Except String (Option Entry.Push) := .ok none
  trace : Option Entry.Trace := none

/-! ## 2. Query projections -/

def requestType : Entry.RequestType → XFilters.RequestType
  | .forYou => .forYou
  | .rankedFollowing => .rankedFollowing
  | .following => .following
  | .scoredPosts => .scoredPosts
  | .phoenixScores => .phoenixScores

/-- What the filters see of a query before any social list is loaded. -/
def feedQuery (cfg : Config) (q : Entry.Query) : FQuery where
  user := u64 q.userId
  requestType := requestType q.requestType
  isBottom := q.isBottomRequest
  context := cfg.context q.requestContext
  servedIds := q.servedIds.map u64
  seenIds := q.seenIds.map u64
  mutedKeywords := q.mutedKeywords
  topics := q.topicIds
  excludedTopics := q.excludedTopicIds
  excludeVideos := q.excludeVideos
  resurrection := q.resurrectionTimeMs
  requestTimeMs := q.requestTimeMs
  pushToHome := q.pushToHomePostId.map u64
  p := (cfg.settings q.switchInputs).filters
  x := { cfg.ext with sidEnabled := (cfg.settings q.switchInputs).sid }

/-- `MIN_CACHED_POSTS_THRESHOLD`. -/
def cacheThreshold : Nat := 500

/-- The list that `CachedPostsQueryHydrator` leaves in the query. -/
def cachedPosts (cfg : Config) (a : Answers) (q : Entry.Query) : List Cand :=
  let s := cfg.settings q.switchInputs
  if s.cachedPosts && !(s.skipCacheOnRefresh && cfg.explicitRefresh q.requestContext) then
    a.cached.getD [] else []

def hasCached (cfg : Config) (a : Answers) (q : Entry.Query) : Bool :=
  decide (cacheThreshold ≤ (cachedPosts cfg a q).countP (!cfg.carouselOnly ·))

/-- The query after the 28 query hydrators of the inner pipeline. A failed one
leaves the empty value from `QueryBuilder`. -/
def innerQuery (cfg : Config) (a : Answers) (q : Entry.Query) : FQuery :=
  { feedQuery cfg q with
    blocked := a.blocked.getD []
    muted := a.muted.getD []
    followed := a.followed.getD []
    subscribed := a.subscribed.getD []
    ownBloom := a.ownBloom
    crossBloom := a.crossBloom
    hasCached := hasCached cfg a q
    hasSequence := a.hasSequence
    sequenceLength := a.sequenceLength
    rankerKilled := a.rankerKilled
    nsfwLevel := a.nsfwLevel
    carouselEligible := (cfg.settings q.switchInputs).servedHistory &&
      (a.servedHistory.any fun h => h.2) || a.carouselTapped
    carouselHidden := a.carouselHidden
    seenVideos := a.seenVideos }

/-- The For You pipeline's own query hydrators. The served-history answer
replaces `served_ids`. -/
def outerQuery (cfg : Config) (a : Answers) (q : Entry.Query) : Entry.Query :=
  { q with
    servedIds := if (cfg.settings q.switchInputs).servedHistory then
      (a.servedHistory.map (·.1)).getD q.servedIds else q.servedIds
    underTheHoodSettingEnabled := (a.hoodSetting.map (·.1)).getD q.underTheHoodSettingEnabled
    underTheHoodTraceLimited := (a.hoodSetting.map (·.2)).getD q.underTheHoodTraceLimited }

/-- The facts read by the ten `enable` methods. -/
def flags (cfg : Config) (a : Answers) (q : Entry.Query) : Flags :=
  let s := cfg.settings q.switchInputs
  { cached := hasCached cfg a q, inNetworkOnly := q.inNetworkOnly, topics := q.topicIds.length
    signals := a.signals, phoenix := s.phoenix, moe := s.moe
    simclusters := s.filters.enableSimclustersSource, sid := s.sid, mixer := s.mixer
    popular := s.popular, popularVideo := s.popularVideo
    carousel := XFilters.carouselEnabled (innerQuery cfg a q), carouselMoe := s.carouselMoe
    moeKilled := a.moeKilled }

/-! ## 3. Retrieval and candidate hydration -/

/-- `CachedPostsSource` returns the query's list. The others call a service. -/
def answer (cfg : Config) (a : Answers) (q : Entry.Query) : SourceId → Except String (List Cand)
  | .cachedPosts => .ok (cachedPosts cfg a q)
  | s => a.source s (innerQuery cfg a q)

def retrieved (cfg : Config) (a : Answers) (q : Entry.Query) : List Cand :=
  fetch sourceOrder (enabled (flags cfg a q)) (answer cfg a q)

/-- The modelled fields that each hydrator's `apply` copies from its answer `v`. -/
def write : HydratorId → Cand → Cand → Cand
  | .quote, c, v => { c with
      quoted := v.quoted, quotedUser := v.quotedUser, quotedBlocksViewer := v.quotedBlocksViewer
      quotedText := v.quotedText, quotedMaxVideoMs := v.quotedMaxVideoMs }
  | .coreData, c, v => { c with
      author := if c.author = 0 ∧ v.author ≠ 0 then v.author else c.author
      retweetUser := v.retweetUser, retweetOf := v.retweetOf, replyTo := v.replyTo
      ancestorUsers := v.ancestorUsers, text := v.text }
  | .phoenixReplyAncestors, c, v => { c with
      ancestors := v.ancestors, ancestorUsers := v.ancestorUsers, conversation := v.conversation }
  | .subscription, c, v => { c with subscription := v.subscription }
  | .mediaInfo, c, v => { c with
      hasVideo := v.hasVideo, mediaCount := v.mediaCount, minVideoMs := v.minVideoMs }
  | .blockedBy, c, v => { c with authorBlocksViewer := v.authorBlocksViewer }
  | .filteredTopics, c, v => { c with topics := v.topics, rawTopics := v.rawTopics }
  | .gizmoduck, c, v => { c with nsfwAuthor := v.nsfwAuthor }
  | .engagementCounts, c, v => { c with
      favs := v.favs, replies := v.replies, reposts := v.reposts, quotes := v.quotes
      views := v.views, reports := v.reports, notInterested := v.notInterested }
  | .semanticId, c, v => { c with semanticIds := v.semanticIds }
  | .softNsfwLabel, c, v => { c with softNsfw := v.softNsfw }
  | .inNetwork, c, v => { c with inNetwork := v.inNetwork }
  | .bidirectionalFollow, c, _ | .languageCode, c, _ | .authorEngagementCounts, c, _
  | .postEngagers, c, _ => c

/-- Hydrators that are skipped when the cache is used. Other conditions need no
model, because a disabled hydrator is one that answers nothing. -/
def skipsCached : HydratorId → Bool
  | .filteredTopics | .engagementCounts | .authorEngagementCounts | .postEngagers
  | .softNsfwLabel => false
  | _ => true

/-- in_network_candidate_hydrator.rs `fetch`, for one candidate. -/
def follows (q : FQuery) (author : UInt64) : Bool :=
  author == q.user || (q.followed.map Int64.toUInt64).contains author

def hydrator (a : Answers) (q : FQuery) (h : HydratorId) : Hydrator Cand where
  run := if h = .inNetwork then fun cs => cs.map fun c =>
      some { c with inNetwork := some (follows q c.author) }
    else a.hydrator h q
  update := write h

def hydrators (a : Answers) (q : FQuery) : List (Hydrator Cand) :=
  (hydratorOrder.filter fun h => !(skipsCached h && q.hasCached)).map (hydrator a q)

def hydrated (cfg : Config) (a : Answers) (q : Entry.Query) : List Cand :=
  hydrate (hydrators a (innerQuery cfg a q)) (retrieved cfg a q)

/-! ## 4. The stages that other modules own -/

/-- The posts that an item shows to the viewer. -/
def posts : Entry.Item → List Entry.Post
  | .post p => [p]
  | .carousel vs => vs
  | _ => []

/-- The items that show posts, without their positions. -/
def postItems (xs : List FeedItem) : List Entry.Item :=
  (xs.map (·.item)).filter fun i => !(posts i).isEmpty

/-- What the rest of the proof needs from the stages that other modules own.
`mid` runs from the scorers to the last late hydrator. `blend` is `BlenderSelector`. -/
structure Stages where
  mid : FQuery → List Cand → List Cand
  blend : Entry.Query → List FeedItem → List FeedItem
  /-- Scoring, selection and late hydration invent and repeat no candidate. -/
  mid_selects : ∀ q, Selects settled (mid q)
  /-- The blender invents, repeats and edits no post item. It may drop some. -/
  blend_selects : ∀ q xs, ∃ rest, (postItems (blend q xs) ++ rest).Perm (postItems xs)

/-- X's scorers, top-50 selection and late hydrators, for any service answers `s`.
Only the blender contract is left to supply. -/
def published (s : FilterComposition.Services)
    (blend : Entry.Query → List FeedItem → List FeedItem)
    (blend_selects : ∀ q xs, ∃ rest, (postItems (blend q xs) ++ rest).Perm (postItems xs)) :
    Stages where
  mid := FilterComposition.phoenixMid s
  blend
  mid_selects := FilterComposition.phoenix_mid_selects s
  blend_selects

/-! ## 5. Filters, wire posts and the feed -/

/-- phoenix_candidate_pipeline.rs from the filters to the final cut. -/
def innerPosts (cfg : Config) (st : Stages) (a : Answers) (q : Entry.Query) : List Cand :=
  XFilters.execute phoenixPre phoenixPost XFilters.resultSize (st.mid (innerQuery cfg a q))
    (innerQuery cfg a q) (hydrated cfg a q)

/-- What `VideoCarouselFilter`, the last filter, leaves in `query.video_carousel`. -/
def carousel (cfg : Config) (st : Stages) (a : Answers) (q : Entry.Query) : List Cand :=
  let i := innerQuery cfg a q
  if XFilters.carouselEnabled i then
    XFilters.carousel i (survivors (phoenixPost.take 4) i (st.mid i (survivors phoenixPre i
      (hydrated cfg a q))))
  else []

/-- One filter candidate as the server's `PostCandidate`. -/
def wire (a : Answers) (q : FQuery) (c : Cand) : Entry.Candidate :=
  { a.dress q c with
    tweetId := c.id.toNat, authorId := c.author.toNat
    retweetedTweetId := c.retweetOf.map (·.toNat), retweetedUserId := c.retweetUser.map (·.toNat)
    inReplyToTweetId := c.replyTo.map (·.toNat), inNetwork := c.inNetwork
    ancestors := c.ancestors.map (·.toNat), ancestorUsers := c.ancestorUsers.map (·.toNat)
    quotedTweetId := c.quoted.map (·.toNat), quotedUserId := c.quotedUser.map (·.toNat)
    tweetText := c.text }

/-- `ScoredPostsSource`. -/
def scoredItems (cfg : Config) (st : Stages) (a : Answers) (q : Entry.Query) : List FeedItem :=
  Entry.sourceItems q cfg.label ((innerPosts cfg st a q).map (wire a (innerQuery cfg a q)))
    (some ((carousel cfg st a q).map (wire a (innerQuery cfg a q))))

def feedSourceOn (cfg : Config) (q : Entry.Query) : FeedSource → Bool
  | .scoredPosts => !(cfg.settings q.switchInputs).adsOnly
  | .pushToHome => q.pushToHomePostId.isSome
  | _ => true

def feedAnswer (cfg : Config) (st : Stages) (a : Answers) (q : Entry.Query) :
    FeedSource → Except String (List FeedItem)
  | .scoredPosts => .ok (scoredItems cfg st a q)
  | .pushToHome => a.pushed.map fun p => p.toList.map fun p =>
      { item := .pushToHome { p with tweetId := q.pushToHomePostId.getD 0 } }
  | s => (a.extra s).map (·.map fun e => { position := e.1, item := e.2.item })

def feedItems (cfg : Config) (st : Stages) (a : Answers) (q : Entry.Query) : List FeedItem :=
  fetch feedSources (feedSourceOn cfg q) (feedAnswer cfg st a q)

/-- What the feed filters read of an item. -/
def facts (cfg : Config) (x : FeedItem) : XFilters.Item :=
  match x.item with
  | .post p => .post {
      id := u64 p.tweetId, author := u64 p.authorId, retweetOf := u64 p.retweetedTweetId
      retweetUser := u64 p.retweetedUserId, quotedUser := u64 p.quotedUserId
      replyTo := u64 p.inReplyToTweetId, ancestors := p.ancestors.map u64
      ancestorUsers := p.ancestorUsers.map u64, verdict := cfg.verdict p.brandSafetyVerdict
      sfa := p.sfaScore.map cfg.sfa, text := p.tweetText }
  | .ad s => .ad (cfg.ad s)
  | _ => .other 0

/-- `ys` is a result of running `fs` on `xs`: the same items, moved and dropped
as the filter model says. Items with equal facts are interchangeable here. -/
def Runs {C D Q : Type} (view : C → D) (fs : List (XFilters.Filter Q D)) (q : Q) (xs ys : List C) :
    Prop :=
  ys.map view = survivors fs q (xs.map view) ∧ ∃ rest, (ys ++ rest).Perm xs

/-- `FOR_YOU_MAX_RESULT_SIZE`. -/
def feedSize : Nat := 48

/-- for_you_candidate_pipeline.rs around the inner pipeline: what may be returned
for `q0`, given the answers. This fills the `Pipeline` argument of `Entry.Serves`. -/
def Connected (cfg : Config) (st : Stages) (a : Answers) : Entry.Pipeline := fun q0 out =>
  let q := outerQuery cfg a q0
  out.query = q ∧ out.trace = a.trace ∧ ∃ kept shown,
    Runs (facts cfg) XFilters.forYouPre (feedQuery cfg q) (feedItems cfg st a q) kept ∧
    Runs (facts cfg) XFilters.forYouPost (feedQuery cfg q) (st.blend q kept) shown ∧
    out.selected = shown.take feedSize

/-! ## 6. Hydration changes only what its writers write -/

/-- Each current candidate is related by `R` to the snapshot at its position. -/
def Tracks (R : Cand → Cand → Prop) (snapshot current : List Cand) : Prop :=
  ∀ (i : Nat) (c : Cand), current[i]? = some c → ∃ x, snapshot[i]? = some x ∧ R x c

theorem Tracks.mem {R : Cand → Cand → Prop} {xs ys : List Cand} (h : Tracks R xs ys) {y : Cand}
    (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
  obtain ⟨x, hx, r⟩ := h i y hi
  exact ⟨x, List.mem_of_getElem? hx, r⟩

theorem applyAll_at {h : Hydrator Cand} {cs : List Cand} {out : List (Option Cand)} {i : Nat}
    {c : Cand} (hc : (applyAll h cs out)[i]? = some c) :
    ∃ b o, cs[i]? = some b ∧ out[i]? = some o ∧
      c = o.elim b (h.update b) := by
  unfold applyAll at hc
  rw [List.getElem?_zipWith] at hc
  cases hb : cs[i]? with
  | none => simp [hb] at hc
  | some b =>
    cases ho : out[i]? with
    | none => simp [hb, ho] at hc
    | some o =>
      simp only [hb, ho, Option.some.injEq] at hc
      exact ⟨b, o, rfl, rfl, by cases o <;> exact hc.symm⟩

theorem fold_tracks {R : Cand → Cand → Prop} (snapshot : List Cand) :
    ∀ (hs : List (Hydrator Cand)) (acc : List Cand),
      (∀ h ∈ hs, ∀ x c v, R x c → R x (h.update c v)) → Tracks R snapshot acc →
      Tracks R snapshot (hs.foldl (fun cs h =>
        applyAll h cs (checkedLen snapshot.length (h.run snapshot))) acc)
  | [], _, _, ha => ha
  | h :: hs, acc, step, ha => by
    refine fold_tracks snapshot hs _ (fun g hg => step g (List.mem_cons_of_mem _ hg)) fun i c hc => ?_
    obtain ⟨b, o, hb, -, rfl⟩ := applyAll_at hc
    obtain ⟨x, hx, r⟩ := ha i b hb
    refine ⟨x, hx, ?_⟩
    cases o with
    | none => exact r
    | some v => exact step h List.mem_cons_self x b v r

/-- With a used cache, only topics, counts and the soft-NSFW label can change. -/
def cachedView (c : Cand) : Cand :=
  { c with
    topics := none, rawTopics := none, favs := none, replies := none, reposts := none
    quotes := none, views := none, reports := none, notInterested := none, softNsfw := none }

theorem write_cached (h : HydratorId) (k : skipsCached h = false) (c v : Cand) :
    cachedView (write h c v) = cachedView c := by
  cases h <;> first | rfl | cases k

theorem hydrated_cached {cfg : Config} {a : Answers} {q : Entry.Query}
    (h : hasCached cfg a q = true) {c : Cand} (hc : c ∈ hydrated cfg a q) :
    ∃ x ∈ retrieved cfg a q, cachedView x = cachedView c := by
  refine Tracks.mem (R := fun x c => cachedView x = cachedView c)
    (fold_tracks _ _ _ ?_ fun i c hi => ⟨c, hi, rfl⟩) hc
  intro g hg x c v e
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  have on : (innerQuery cfg a q).hasCached = true := h
  have k := (List.mem_filter.1 hi).2
  rw [on, Bool.and_true, Bool.not_eq_true'] at k
  exact e.trans (write_cached i k c v).symm

theorem write_author (h : HydratorId) (c v : Cand) :
    (write h c v).id = c.id ∧ (c.author ≠ 0 → (write h c v).author = c.author) := by
  cases h <;> refine ⟨rfl, fun nz => ?_⟩ <;> first | rfl | exact ite_eq_right fun k => nz k.1

theorem network_run (a : Answers) (q : FQuery) (cs : List Cand) :
    (hydrator a q .inNetwork).run cs =
      cs.map fun c => some { c with inNetwork := some (follows q c.author) } := rfl

theorem hydrators_fresh (a : Answers) (q : FQuery) (h : q.hasCached = false) :
    hydrators a q = hydratorOrder.dropLast.map (hydrator a q) ++ [hydrator a q .inNetwork] := by
  have all : (hydratorOrder.filter fun h => !(skipsCached h && q.hasCached)) =
      hydratorOrder.dropLast ++ [.inNetwork] := by
    rw [h]; decide
  rw [hydrators, all, List.map_append]
  rfl

/-- Without the cache, the in-network flag is recomputed for every candidate
from the author ID that its source returned. -/
theorem hydrated_fresh {cfg : Config} {a : Answers} {q : Entry.Query}
    (h : hasCached cfg a q = false) {c : Cand} (hc : c ∈ hydrated cfg a q) :
    ∃ x ∈ retrieved cfg a q, c.id = x.id ∧ (x.author ≠ 0 → c.author = x.author) ∧
      c.inNetwork = some (follows (innerQuery cfg a q) x.author) := by
  unfold hydrated at hc
  generalize innerQuery cfg a q = i, retrieved cfg a q = xs,
    (show (innerQuery cfg a q).hasCached = false from h) = off at hc ⊢
  rw [hydrate, hydrators_fresh a i off, List.foldl_append] at hc
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hc
  obtain ⟨b, o, hb, ho, e⟩ := applyAll_at hn
  have tracks := fold_tracks (R := fun x c => c.id = x.id ∧ (x.author ≠ 0 → c.author = x.author))
    xs (hydratorOrder.dropLast.map (hydrator a i)) xs
    (by
      intro g hg x c v e
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
      have w := write_author k c v
      exact ⟨w.1.trans e.1, fun nz => (w.2 (e.2 nz ▸ nz)).trans (e.2 nz)⟩)
    (fun i c hi => ⟨c, hi, rfl, fun _ => rfl⟩)
  obtain ⟨x, hx, id, author⟩ := tracks n b hb
  rw [network_run, checkedLen, ite_eq_left (by simp), List.getElem?_map, hx] at ho
  rw [e, ← Option.some.inj ho]
  exact ⟨x, List.mem_of_getElem? hx, id, author, rfl⟩

/-! ## 7. The inner pipeline -/

/-- A candidate that passed every filter before scoring, and that is a hydrated
candidate up to the fields that later stages write. -/
def Passed (cfg : Config) (a : Answers) (q : Entry.Query) (y : Cand) : Prop :=
  Eligible (innerQuery cfg a q) y ∧ ∃ x ∈ hydrated cfg a q, settled x = settled y

theorem mid_passed {cfg : Config} {st : Stages} {a : Answers} {q : Entry.Query} {y : Cand}
    (h : y ∈ st.mid (innerQuery cfg a q) (survivors phoenixPre (innerQuery cfg a q)
      (hydrated cfg a q))) : Passed cfg a q y := by
  obtain ⟨x, hx, e⟩ := (st.mid_selects _).mem h
  obtain ⟨w, hw, e'⟩ := XFilters.survivor_mem strip XFilters.phoenix_pre_conserves hx
  exact ⟨XFilters.eligible_settled _ x y e (XFilters.phoenix_pre_contract _ _ x hx), w, hw,
    (congrArg settled e' : settled (strip w) = settled (strip x)).trans e⟩

theorem inner_passed {cfg : Config} {st : Stages} {a : Answers} {q : Entry.Query} {y : Cand}
    (h : y ∈ innerPosts cfg st a q) : Passed cfg a q y :=
  mid_passed (XFilters.execute_mem XFilters.phoenix_post_conserves h).2

theorem takeDistinct_mem (q : FQuery) (above : List Cand) :
    ∀ (vs picked : List Cand), ∀ v ∈ XFilters.takeDistinct q above picked vs, v ∈ picked ∨ v ∈ vs
  | [], _, _, h => .inl h
  | w :: vs, picked, v, h => by
    unfold XFilters.takeDistinct at h
    split at h
    · exact .inl h
    · split at h
      · rcases takeDistinct_mem q above vs _ v h with h | h
        · rcases List.mem_append.1 h with h | h
          · exact .inl h
          · exact .inr (by simp [List.mem_singleton.1 h])
        · exact .inr (List.mem_cons_of_mem _ h)
      · exact (takeDistinct_mem q above vs _ v h).imp_right (List.mem_cons_of_mem _)

theorem selectVideos_mem {q : FQuery} (ranks : ∀ xs, ∀ v ∈ q.x.rankVideos xs, v ∈ xs)
    {above pool : List Cand} {v : Cand} (h : v ∈ XFilters.selectVideos q above pool) : v ∈ pool := by
  unfold XFilters.selectVideos at h
  dsimp only at h
  split at h
  · exact absurd h List.not_mem_nil
  · rcases takeDistinct_mem _ _ _ _ _ h with h | h
    · exact absurd h List.not_mem_nil
    · exact (List.mem_filter.1 (ranks _ _ h)).1

theorem carousel_mem {q : FQuery} (ranks : ∀ xs, ∀ v ∈ q.x.rankVideos xs, v ∈ xs) {xs : List Cand}
    {v : Cand} (h : v ∈ XFilters.carousel q xs) : v ∈ xs := by
  have h := (List.mem_filter.1 (selectVideos_mem ranks h)).1
  rcases List.mem_append.1 h with h | h
  · exact (List.mem_filter.1 (List.mem_of_mem_drop h)).1
  · exact (List.mem_filter.1 h).1

theorem carousel_passed {cfg : Config} {st : Stages} {a : Answers} {q : Entry.Query} {y : Cand}
    (h : y ∈ carousel cfg st a q) : Passed cfg a q y := by
  unfold carousel at h
  dsimp only at h
  split at h
  · have := carousel_mem (q := innerQuery cfg a q) cfg.ranks h
    obtain ⟨x, hx, e⟩ := XFilters.survivor_mem id
      (fun f hf => XFilters.phoenix_post_conserves f (List.mem_of_mem_take hf)) this
    exact mid_passed ((show x = y from e) ▸ hx)
  · cases h

theorem inner_size (cfg : Config) (st : Stages) (a : Answers) (q : Entry.Query) :
    (innerPosts cfg st a q).length ≤ 35 ∧ ((innerPosts cfg st a q).map Cand.id).Nodup := by
  constructor
  · simp only [innerPosts, XFilters.execute, List.length_take, XFilters.resultSize]; omega
  · exact XFilters.execute_nodup Cand.id XFilters.phoenix_post_conserves
      ((st.mid_selects _).key Cand.id) (XFilters.phoenix_pre_unique _ _).1

/-! ## 8. From the inner pipeline to the response -/

/-- `p` is the wire form of a candidate that passed every filter. -/
def From (cfg : Config) (a : Answers) (q : Entry.Query) (p : Entry.Post) : Prop :=
  ∃ y, Passed cfg a q y ∧ p = Entry.toPost q cfg.label (wire a (innerQuery cfg a q) y)

theorem Extra.no_posts (e : Extra) : posts e.item = [] := by cases e <;> rfl

theorem feed_item_posts {cfg : Config} {st : Stages} {a : Answers} {q : Entry.Query} {x : FeedItem}
    (hx : x ∈ feedItems cfg st a q) : ∀ p ∈ posts x.item, From cfg a q p := by
  intro p hp
  obtain ⟨s, -, -, xs, hs, hx⟩ := Retrieval.Pipeline.mem_fetch.1 hx
  have other (h : (a.extra s).map (·.map fun e =>
      ({ position := e.1, item := e.2.item } : FeedItem)) = .ok xs) : False := by
    cases he : a.extra s with
    | error e => rw [he] at h; cases h
    | ok es =>
      rw [he] at h
      cases h
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      rw [Extra.no_posts] at hp
      cases hp
  cases s <;> try exact (other hs).elim
  · cases hs
    unfold scoredItems Entry.sourceItems at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hx
      rw [List.mem_singleton.1 (show p ∈ [p'] from hp)]
      simp only [Entry.toPosts, List.mem_map] at hp'
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hp'
      exact ⟨y, inner_passed hy, rfl⟩
    · split at hx
      · next v vs e =>
        rw [List.mem_singleton.1 hx] at hp
        rw [← Option.some.inj e] at hp
        simp only [posts, Entry.toPosts, List.mem_map] at hp
        obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hp
        exact ⟨y, carousel_passed hy, rfl⟩
      · cases hx
  · simp only [feedAnswer] at hs
    cases hp' : a.pushed with
    | error e => rw [hp'] at hs; cases hs
    | ok o =>
      rw [hp'] at hs
      cases hs
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      cases hp

theorem mem_postItems {xs : List FeedItem} {i : Entry.Item} :
    i ∈ postItems xs ↔ posts i ≠ [] ∧ ∃ x ∈ xs, x.item = i := by
  simp only [postItems, List.mem_filter, List.mem_map, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact And.comm

/-- Every post and carousel video that the connected pipeline selects. -/
theorem selected_posts {cfg : Config} {st : Stages} {a : Answers} {q0 : Entry.Query}
    {out : Entry.PipelineOutput} (h : Connected cfg st a q0 out) {x : FeedItem}
    (hx : x ∈ out.selected) : ∀ p ∈ posts x.item, From cfg a (outerQuery cfg a q0) p := by
  obtain ⟨-, -, kept, shown, ⟨-, r1, h1⟩, ⟨-, r2, h2⟩, e⟩ := h
  intro p hp
  rw [e] at hx
  have hb := h2.mem_iff.1 (List.mem_append_left _ (List.mem_of_mem_take hx))
  obtain ⟨r3, h3⟩ := st.blend_selects (outerQuery cfg a q0) kept
  have hi := h3.mem_iff.1 (List.mem_append_left _
    (mem_postItems.2 ⟨List.ne_nil_of_mem hp, x, hb, rfl⟩))
  obtain ⟨-, w, hw, e'⟩ := mem_postItems.1 hi
  exact feed_item_posts (h1.mem_iff.1 (List.mem_append_left _ hw)) p (e' ▸ hp)

/-- The composition. Every post and carousel video in a For You response is a
candidate that passed every filter, whatever the services answer. The server can
attach a frame to a post, and that field is left out here. -/
theorem response_posts {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed}
    (h : Entry.Serves env client (Connected cfg st a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      ∀ y ∈ feed.items, ∀ p ∈ posts y.item,
        From cfg a (outerQuery cfg a q0) { p with supplementaryFrame := none } := by
  obtain ⟨q0, ha, k⟩ := Entry.pipeline_property_reaches_client
    (fun q x => ∀ p ∈ posts x.item,
      From cfg a (outerQuery cfg a q) { p with supplementaryFrame := none }) (by
      intro q out hc x hx p hp
      have key := selected_posts hc hx
      obtain ⟨pos, item⟩ := x
      cases item with
      | post b =>
        obtain rfl := List.mem_singleton.1 (show p ∈ [_] from hp)
        obtain ⟨y, hy, rfl⟩ := key b List.mem_cons_self
        exact ⟨y, hy, rfl⟩
      | carousel vs =>
        obtain ⟨y, hy, rfl⟩ := key p hp
        exact ⟨y, hy, rfl⟩
      | _ => cases hp) h
  refine ⟨q0, ha, fun y hy p hp => ?_⟩
  obtain ⟨pos, item⟩ := y
  rcases k _ hy with k | k
  · cases item <;> first | exact absurd k Bool.false_ne_true | cases hp
  · cases item with
    | post b =>
      obtain rfl := List.mem_singleton.1 (show p ∈ [b] from hp)
      exact k { p with supplementaryFrame := none } List.mem_cons_self
    | carousel vs => exact k p hp
    | _ => cases hp

/-! ## 9. What a request can rely on -/

/-- The two query fields taken from the profile, for any profile `d`. A failed
call stands for `ViewerData::default()`, which is outside the release. So what a
failure does to the opt-out is what this says about that default. -/
theorem profile_decides {env : Entry.Env} {e : Entry.Endpoint} {r : Entry.Request}
    {p : Entry.ProtoQuery} {d : Entry.ViewerData} {t : Entry.Outcome (Option Int)} {q : Entry.Query}
    (hq : r.query = some p) (h : Entry.admit env e r (.ok d) t = .ok q) :
    q.mutedKeywords = d.mutedKeywords ∧ (q.inNetworkOnly = true ↔ p.inNetworkOnly = true ∨
      e.followingOnly = true ∨ d.allowForYouRecommendations = some false) := by
  refine ⟨?_, by simpa using Entry.in_network_only_iff hq h⟩
  obtain ⟨_, rfl⟩ := (Entry.admit_ok hq).1 h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, k⟩ := Entry.adjust_shape env e r p
    (Entry.buildQuery env e.requestType (if e.debug then r.overrides else []) p (.ok d) t)
  rw [k]
  rfl

theorem early_profile {env : Entry.Env} {e : Entry.Endpoint} {r : Entry.Request}
    {viewer : Entry.Remote Entry.ViewerData} {ms : Nat} {d : Entry.ViewerData}
    {resurrection : Entry.Remote (Option Int)} {q : Entry.Query}
    (hv : viewer = .returns ms (some d)) (fast : ms < Entry.viewerTimeoutMs)
    (h : Entry.Admits env e r viewer resurrection (.ok q)) :
    ∃ t, Entry.admit env e r (.ok d) t = .ok q := by
  obtain ⟨v, t, hs, -, k⟩ := h
  obtain rfl : v = .ok d := Entry.early_reply_is_used fast (hv ▸ hs)
  exact ⟨t, k.symm⟩

/-- **Muted words, end to end.** If the profile arrives in time, no post or
carousel video in the response has text that the matcher flags. The matcher and
its prefilter are outside the release. `sound` says the prefilter skips no text
that the matcher would flag. -/
theorem muted_words_stay_out {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} {p : Entry.ProtoQuery} {ms : Nat} {d : Entry.ViewerData}
    (hq : r.query = some p) (hv : calls.viewer = .returns ms (some d))
    (fast : ms < Entry.viewerTimeoutMs) (words : d.mutedKeywords ≠ [])
    (sound : ∀ t, cfg.ext.mutes d.mutedKeywords t = true → cfg.ext.mayMatch d.mutedKeywords t = true)
    (h : Entry.Serves env client (Connected cfg st a) e r calls (.ok feed)) :
    ∀ y ∈ feed.items, ∀ b ∈ posts y.item, cfg.ext.mutes d.mutedKeywords b.tweetText = false := by
  obtain ⟨q0, ha, k⟩ := response_posts h
  obtain ⟨t, had⟩ := early_profile hv fast ha
  have mk := (profile_decides hq had).1
  intro y hy b hb
  obtain ⟨c, ⟨el, -⟩, e⟩ := k y hy b hb
  have text : b.tweetText = c.text := congrArg Entry.Post.tweetText e
  have := el.words (show q0.mutedKeywords ≠ [] from mk ▸ words)
  rw [XFilters.prefilter_sound (innerQuery cfg a (outerQuery cfg a q0)) c.text
    (show ∀ t, cfg.ext.mutes q0.mutedKeywords t = true → cfg.ext.mayMatch q0.mutedKeywords t = true
      from mk ▸ sound)] at this
  rw [text, ← mk]
  exact this

/-- The viewer's followed accounts as Rust's `id as u64`. -/
def followedIds (a : Answers) : List UInt64 := (a.followed.getD []).map Int64.toUInt64

/-- What the feed needs from Thunder: a real author that the request named. -/
def FollowsOnly (a : Answers) : Prop :=
  ∀ i : FQuery, i.followed = a.followed.getD [] → ∀ xs, a.source .thunder i = .ok xs →
    ∀ x ∈ xs, x.author ≠ 0 ∧ x.author ∈ followedIds a

/-- thunder_source.rs, for the fields that the filters read. -/
def fromThunder (served : XFilters.Served) (p : Retrieval.Thunder.Post) : Cand where
  id := u64 p.id
  author := u64 p.author
  replyTo := p.replyTo.map u64
  retweetOf := p.source.map u64
  retweetUser := p.sourceUser.map u64
  ancestors := match p.replyTo with
    | none => []
    | some r => u64 r :: ((p.conversation.filter (· != r)).map u64).toList
  served := some served
  sources := [served]

/-- A reply that the Thunder model in `Retrieval.lean` can give to the source's
request. -/
def ThunderReply (i : FQuery) (xs : List Cand) : Prop :=
  ∃ f s r scan o c limit most blocked r₁ r₂ out served,
    Retrieval.Thunder.Consistent f s ∧ Retrieval.Thunder.Buried s ∧
    Retrieval.TopK Retrieval.Thunder.Post.created most (Retrieval.Thunder.allPosts s r scan o c
      (Retrieval.Thunder.requestUsers limit blocked (i.followed.map (·.toUInt64.toNat))) r₁ r₂) out ∧
    xs = out.map (fromThunder served)

/-- The Thunder model meets `FollowsOnly`, unless the viewer follows account 0. -/
theorem thunder_follows_only {a : Answers} (zero : (0 : Int64) ∉ a.followed.getD [])
    (h : ∀ i xs, a.source .thunder i = .ok xs → ThunderReply i xs) : FollowsOnly a := by
  intro i hi xs hx x hm
  obtain ⟨f, s, r, scan, o, c, limit, most, blocked, r₁, r₂, out, served, hc, hb, ht, rfl⟩ := h i xs hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  have nz : 0 ∉ i.followed.map (·.toUInt64.toNat) := by
    intro k
    obtain ⟨j, hj, e⟩ := List.mem_map.1 k
    have e' : j.toUInt64 = 0 := UInt64.toNat_inj.1 e
    have : j = 0 := by rw [← Int64.toInt64_toUInt64 j, e']; rfl
    exact zero (hi ▸ this ▸ hj)
  have author := ((Retrieval.Thunder.thunder_contract hc hb r scan o c limit most blocked _ nz
    r₁ r₂ ht).2.2.2 p hp).1
  obtain ⟨j, hj, e⟩ := List.mem_map.1 author
  have back : u64 p.author = j.toUInt64 := by rw [← e]; exact u64_toNat _
  refine ⟨fun k => nz (List.mem_map.2 ⟨j, hj, ?_⟩), List.mem_map.2 ⟨j, hi ▸ hj, back.symm⟩⟩
  rw [← back]
  exact (congrArg UInt64.toNat (show u64 p.author = 0 from k)).trans rfl

/-- `b` is a post from the viewer's Redis entry, with the entry's own author, text
and in-network flag. -/
def Stored (cfg : Config) (a : Answers) (q : Entry.Query) (b : Entry.Post) : Prop :=
  hasCached cfg a q = true ∧ ∃ x ∈ cachedPosts cfg a q, b.tweetId = x.id.toNat ∧
    b.authorId = x.author.toNat ∧ b.tweetText = x.text ∧ b.inNetwork = x.inNetwork.getD false

/-- One in-network-only query: a returned post is by a followed author, or it is
a stored post. -/
theorem from_in_network {cfg : Config} {a : Answers} {q : Entry.Query} {b : Entry.Post}
    (h : From cfg a q b) (on : q.inNetworkOnly = true) (thunder : FollowsOnly a) :
    (b.inNetwork = true ∧ u64 b.authorId ∈ followedIds a) ∨ Stored cfg a q b := by
  obtain ⟨y, ⟨el, w, hw, e⟩, rfl⟩ := h
  have eid : w.id = y.id := (congrArg Cand.id e :)
  have eauthor : w.author = y.author := (congrArg Cand.author e :)
  have etext : w.text = y.text := (congrArg Cand.text e :)
  have enet : w.inNetwork = y.inNetwork := (congrArg Cand.inNetwork e :)
  have source {x} (hx : x ∈ retrieved cfg a q) : ∃ s ∈ sourceOrder.filter (enabled (flags cfg a q)),
      ∃ xs, answer cfg a q s = .ok xs ∧ x ∈ xs := by
    obtain ⟨s, h1, h2, h3⟩ := Retrieval.Pipeline.mem_fetch.1 hx
    exact ⟨s, List.mem_filter.2 ⟨h1, h2⟩, h3⟩
  cases hc : hasCached cfg a q with
  | true =>
    obtain ⟨x, hx, k⟩ := hydrated_cached hc hw
    obtain ⟨s, hs, xs, h1, h2⟩ := source hx
    rw [Retrieval.Pipeline.cached_request_only_reads_cache (f := flags cfg a q) hc,
      List.mem_singleton] at hs
    subst hs
    cases h1
    have kid : x.id = w.id := (congrArg Cand.id k :)
    have kauthor : x.author = w.author := (congrArg Cand.author k :)
    have ktext : x.text = w.text := (congrArg Cand.text k :)
    have knet : x.inNetwork = w.inNetwork := (congrArg Cand.inNetwork k :)
    refine .inr ⟨hc, x, h2, ?_, ?_, ?_, ?_⟩
    · rw [kid, eid]; rfl
    · rw [kauthor, eauthor]; rfl
    · rw [ktext, etext]; rfl
    · rw [knet, enet]; rfl
  | false =>
    obtain ⟨x, hx, -, k, net⟩ := hydrated_fresh hc hw
    obtain ⟨s, hs, xs, h1, h2⟩ := source hx
    rw [Retrieval.Pipeline.in_network_request_only_reads_thunder (f := flags cfg a q) on hc,
      List.mem_singleton] at hs
    subst hs
    obtain ⟨nz, mem⟩ := thunder (innerQuery cfg a q) rfl xs h1 x h2
    have hit : follows (innerQuery cfg a q) x.author = true := by
      have : ((innerQuery cfg a q).followed.map Int64.toUInt64).contains x.author = true :=
        List.contains_iff_mem.2 mem
      rw [follows, this, Bool.or_true]
    refine .inl ⟨?_, ?_⟩
    · show y.inNetwork.getD false = true
      rw [← enet, net, hit]; rfl
    · show u64 y.author.toNat ∈ _
      rw [u64_toNat, ← eauthor, k nz]; exact mem

/-- **In-network only, end to end.** `on` says every query this request can
become is in-network only. The next two theorems supply it. -/
theorem in_network_response {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (thunder : FollowsOnly a)
    (on : ∀ q, Entry.Admits env e r calls.viewer calls.resurrection (.ok q) → q.inNetworkOnly = true)
    (h : Entry.Serves env client (Connected cfg st a) e r calls (.ok feed)) :
    ∃ q, Entry.Admits env e r calls.viewer calls.resurrection (.ok q) ∧
      ∀ y ∈ feed.items, ∀ b ∈ posts y.item,
        (b.inNetwork = true ∧ u64 b.authorId ∈ followedIds a) ∨ Stored cfg a q b := by
  obtain ⟨q0, ha, k⟩ := response_posts h
  exact ⟨q0, ha, fun y hy b hb =>
    (from_in_network (q := outerQuery cfg a q0) (k y hy b hb) (on q0 ha) thunder :)⟩

/-- The flag in the request itself holds whatever the profile service does. This
needs nothing about `ViewerData::default()`. -/
theorem request_flag_reaches_feed {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} {p : Entry.ProtoQuery} (thunder : FollowsOnly a)
    (hq : r.query = some p) (flag : p.inNetworkOnly = true)
    (h : Entry.Serves env client (Connected cfg st a) e r calls (.ok feed)) :
    ∃ q, Entry.Admits env e r calls.viewer calls.resurrection (.ok q) ∧
      ∀ y ∈ feed.items, ∀ b ∈ posts y.item,
        (b.inNetwork = true ∧ u64 b.authorId ∈ followedIds a) ∨ Stored cfg a q b :=
  in_network_response thunder (fun _ ⟨_, _, _, _, k⟩ =>
    (Entry.in_network_only_iff hq k.symm).2 (.inl flag)) h

/-- The stored opt-out holds when the profile arrives in time. -/
theorem opt_out_reaches_feed {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} {p : Entry.ProtoQuery} {ms : Nat} {d : Entry.ViewerData}
    (thunder : FollowsOnly a) (hq : r.query = some p) (hv : calls.viewer = .returns ms (some d))
    (fast : ms < Entry.viewerTimeoutMs) (off : d.allowForYouRecommendations = some false)
    (h : Entry.Serves env client (Connected cfg st a) e r calls (.ok feed)) :
    ∃ q, Entry.Admits env e r calls.viewer calls.resurrection (.ok q) ∧
      ∀ y ∈ feed.items, ∀ b ∈ posts y.item,
        (b.inNetwork = true ∧ u64 b.authorId ∈ followedIds a) ∨ Stored cfg a q b :=
  in_network_response thunder (fun _ k => Entry.opt_out_honoured hq off fast (hv ▸ k)) h

/-- Posts that no response contains, whatever the services answer. The block and
mute lists are the ones that were loaded, so a failed load removes nobody. The
served list is the one from `outerQuery`. -/
theorem never_returned {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} {p : Entry.ProtoQuery} (hq : r.query = some p)
    (h : Entry.Serves env client (Connected cfg st a) e r calls (.ok feed)) :
    ∃ q, Entry.Admits env e r calls.viewer calls.resurrection (.ok q) ∧
      ∀ y ∈ feed.items, ∀ b ∈ posts y.item,
        b.authorId ≠ p.viewerId ∧ b.tweetId ∉ p.seenIds ∧
        (b.retweetedTweetId ≠ 0 → b.retweetedTweetId ∉ p.seenIds) ∧
        (∀ i ∈ a.blocked.getD [] ++ a.muted.getD [], (u64 b.authorId).toInt64 ≠ i) ∧
        ((cfg.settings q.switchInputs).filters.enableServedFilterAllRequests = true →
          b.tweetId ∉ (outerQuery cfg a q).servedIds) := by
  obtain ⟨q0, ha, k⟩ := response_posts h
  obtain ⟨v, t, -, -, had⟩ := id ha
  obtain ⟨user, -, seen, -⟩ := Entry.request_fields_kept hq had.symm
  refine ⟨q0, ha, fun y hy b hb => ?_⟩
  obtain ⟨c, ⟨el, -⟩, e⟩ := k y hy b hb
  have tweet : b.tweetId = c.id.toNat := congrArg Entry.Post.tweetId e
  have author : b.authorId = c.author.toNat := congrArg Entry.Post.authorId e
  have repost : b.retweetedTweetId = (c.retweetOf.map (·.toNat)).getD 0 :=
    congrArg Entry.Post.retweetedTweetId e
  have fresh : ∀ i ∈ XFilters.related c, i.toNat ∉ p.seenIds := by
    intro i hi hm
    have un := el.unseen
    simp only [XFilters.unseen, Bool.not_eq_true', List.any_eq_false] at un
    refine un i hi ?_
    have : (innerQuery cfg a (outerQuery cfg a q0)).seenIds.contains i = true := by
      refine List.contains_iff_mem.2 (List.mem_map.2 ⟨i.toNat, ?_, u64_toNat i⟩)
      show i.toNat ∈ q0.seenIds
      rw [seen]; exact hm
    rw [this, Bool.true_or, Bool.true_or]
  refine ⟨fun k => ?_, ?_, fun nz => ?_, fun i hi k => ?_, fun on hm => ?_⟩
  · refine el.not_self ?_
    show c.author = u64 q0.userId
    rw [user, ← k, author, u64_toNat]
  · rw [tweet]; exact fresh _ List.mem_cons_self
  · cases o : c.retweetOf with
    | none => rw [repost, o] at nz; exact absurd rfl nz
    | some i =>
      rw [repost, o]
      exact fresh i (by simp [XFilters.related, o])
  · rw [author, u64_toNat] at k
    have ok := el.social
    simp only [XFilters.socialOk, Bool.not_eq_true', Bool.or_eq_false_iff] at ok
    rcases List.mem_append.1 hi with hi | hi
    · exact Bool.false_ne_true (ok.1.1.1.1.2.symm.trans (List.contains_iff_mem.2 (k ▸ hi)))
    · exact Bool.false_ne_true (ok.1.1.1.1.1.symm.trans (List.contains_iff_mem.2 (k ▸ hi)))
  · have ns := el.served (by
      show (_ || _) = true
      rw [show (innerQuery cfg a (outerQuery cfg a q0)).p.enableServedFilterAllRequests = true from on,
        Bool.true_or])
    simp only [XFilters.notServed, Bool.not_eq_true', List.any_eq_false] at ns
    refine ns c.id List.mem_cons_self (List.contains_iff_mem.2 (List.mem_map.2
      ⟨c.id.toNat, ?_, u64_toNat _⟩))
    rw [← tweet]; exact hm

/-! ## 10. How many posts, and the timeline -/

open Entry (shownPosts)

theorem shown_postItems (xs : List FeedItem) : shownPosts (postItems xs) = shownPosts (xs.map (·.item)) := by
  unfold postItems shownPosts
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨pos, item⟩ := x
    cases item with
    | carousel vs => cases vs <;> simpa [posts] using ih
    | _ => simpa [posts] using ih

theorem Runs.shown {fs : List XFilters.FeedFilter} {view : FeedItem → XFilters.Item} {q : FQuery}
    {xs ys : List FeedItem} (h : Runs view fs q xs ys) : ∃ rest,
    (shownPosts (ys.map (·.item)) ++ rest).Perm (shownPosts (xs.map (·.item))) := by
  obtain ⟨-, rest, p⟩ := h
  refine ⟨shownPosts (rest.map (·.item)), ?_⟩
  have := (p.map (·.item)).filterMap (fun | .post p => some (Entry.i64 p.tweetId) | _ => none)
  rwa [List.map_append, List.filterMap_append] at this

theorem feed_ids (cfg : Config) (st : Stages) (a : Answers) (q : Entry.Query) :
    shownPosts ((feedItems cfg st a q).map (·.item)) = [] ∨
    shownPosts ((feedItems cfg st a q).map (·.item)) =
      (innerPosts cfg st a q).map fun c => Entry.i64 c.id.toNat := by
  have rest : shownPosts ((fetch (feedSources.drop 1) (feedSourceOn cfg q)
      (feedAnswer cfg st a q)).map (·.item)) = [] := by
    refine List.filterMap_eq_nil_iff.2 fun i hi => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    obtain ⟨s, hs, -, xs, h, hx⟩ := Retrieval.Pipeline.mem_fetch.1 hx
    have other (k : (a.extra s).map (·.map fun e =>
        ({ position := e.1, item := e.2.item } : FeedItem)) = .ok xs) :
        (match x.item with | .post p => some (Entry.i64 p.tweetId) | _ => none) = none := by
      cases he : a.extra s with
      | error e => rw [he] at k; cases k
      | ok es =>
        rw [he] at k
        cases k
        obtain ⟨⟨_, e⟩, -, rfl⟩ := List.mem_map.1 hx
        cases e <;> rfl
    cases s with
    | scoredPosts => exact absurd hs (by decide)
    | pushToHome =>
      simp only [feedAnswer] at h
      cases hp : a.pushed with
      | error e => rw [hp] at h; cases h
      | ok o =>
        rw [hp] at h
        cases h
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
        rfl
    | _ => exact other h
  have split : feedItems cfg st a q = fetch [.scoredPosts] (feedSourceOn cfg q) (feedAnswer cfg st a q) ++
      fetch (feedSources.drop 1) (feedSourceOn cfg q) (feedAnswer cfg st a q) :=
    Retrieval.Pipeline.fetch_append (σ := FeedSource) [.scoredPosts] (feedSources.drop 1)
      (feedSourceOn cfg q) (feedAnswer cfg st a q)
  have two (xs ys : List FeedItem) (h : shownPosts (ys.map (·.item)) = []) :
      shownPosts ((xs ++ ys).map (·.item)) = shownPosts (xs.map (·.item)) := by
    unfold shownPosts at h ⊢
    rw [List.map_append, List.filterMap_append, h, List.append_nil]
  rw [split, two _ _ rest]
  cases on : feedSourceOn cfg q .scoredPosts with
  | false => left; simp [fetch, on, shownPosts]
  | true =>
    right
    have : fetch [.scoredPosts] (feedSourceOn cfg q) (feedAnswer cfg st a q) = scoredItems cfg st a q := by
      simp [fetch, on, feedAnswer]
    rw [this, scoredItems, Entry.sourceItems_posts, List.map_map]
    rfl

/-- At most 35 posts are selected and no post ID is repeated. Carousel videos are
not counted, and they can repeat a post. -/
theorem selected_ids {cfg : Config} {st : Stages} {a : Answers} {q0 : Entry.Query}
    {out : Entry.PipelineOutput} (h : Connected cfg st a q0 out) :
    (shownPosts (out.selected.map (·.item))).length ≤ 35 ∧
    (shownPosts (out.selected.map (·.item))).Nodup := by
  obtain ⟨-, -, kept, shown, h1, h2, e⟩ := h
  obtain ⟨r1, p1⟩ := h1.shown
  obtain ⟨r2, p2⟩ := h2.shown
  obtain ⟨r3, p3⟩ := st.blend_selects (outerQuery cfg a q0) kept
  have p3 := p3.filterMap (fun | .post p => some (Entry.i64 p.tweetId) | _ => none)
  rw [List.filterMap_append] at p3
  change (shownPosts _ ++ _).Perm (shownPosts _) at p3
  rw [shown_postItems, shown_postItems] at p3
  have size := inner_size cfg st a (outerQuery cfg a q0)
  have base : (shownPosts ((feedItems cfg st a (outerQuery cfg a q0)).map (·.item))).length ≤ 35 ∧
      (shownPosts ((feedItems cfg st a (outerQuery cfg a q0)).map (·.item))).Nodup := by
    rcases feed_ids cfg st a (outerQuery cfg a q0) with k | k <;> rw [k]
    · simp
    · refine ⟨by simpa using size.1, ?_⟩
      refine XFilters.nodup_of_inj size.2 fun x hx y hy k => ?_
      exact XFilters.nodup_map_inj size.2 hx hy
        (UInt64.toNat_inj.1 (Entry.i64_injective x.id.toNat_lt y.id.toNat_lt k))
  have down {xs ys rest : List Int} (p : (xs ++ rest).Perm ys) (k : ys.length ≤ 35 ∧ ys.Nodup) :
      xs.length ≤ 35 ∧ xs.Nodup := by
    have l := p.length_eq
    rw [List.length_append] at l
    exact ⟨by omega, (List.nodup_append.1 (p.nodup_iff.2 k.2)).1⟩
  have all := down p2 (down p3 (down p1 base))
  have cut : (shownPosts ((shown.take feedSize).map (·.item))).Sublist (shownPosts (shown.map (·.item))) :=
    ((List.take_sublist ..).map _).filterMap _
  rw [e]
  exact ⟨Nat.le_trans cut.length_le all.1, all.2.sublist cut⟩

/-- The same two facts for a For You timeline, and each focal post in it is the
wire form of a candidate that passed every filter. -/
theorem timeline_posts_passed {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {nowId : Int} {serializes : Entry.Timeline → Bool} {e : Entry.Endpoint}
    {r : Entry.Request} {calls : Entry.Calls} {t : Entry.Timeline}
    (h : Entry.ServesUrt env client nowId serializes (Connected cfg st a) e r calls (.ok t)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      (t.entries.filterMap Entry.Entry.focal).length ≤ 35 ∧
      (t.entries.filterMap Entry.Entry.focal).Nodup ∧
      ∀ i ∈ t.entries.filterMap Entry.Entry.focal, ∃ p, From cfg a (outerQuery cfg a q0) p ∧
        i = Entry.i64 p.tweetId := by
  obtain ⟨q0, ha, ⟨-, k⟩ | ⟨out, hc, k⟩⟩ := Entry.timeline_shows_pipeline_posts h
  · rw [k]; exact ⟨q0, ha, by simp⟩
  · rw [k]
    refine ⟨q0, ha, (selected_ids hc).1, (selected_ids hc).2, fun i hi => ?_⟩
    obtain ⟨item, hm, e⟩ := List.mem_filterMap.1 hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    split at e
    · next p hp =>
      exact ⟨p, selected_posts hc hx p (by rw [hp]; exact List.mem_cons_self), (Option.some.inj e).symm⟩
    · cases e

/-! ## 11. A response exists -/

theorem perm_of_map {C D : Type} (f : C → D) {l m : List D} (h : l.Perm m) :
    ∀ xs : List C, m = xs.map f → ∃ ys : List C, ys.map f = l ∧ ys.Perm xs := by
  induction h with
  | nil => intro xs e; exact ⟨xs, e.symm, .refl _⟩
  | cons d _ ih =>
    intro xs e
    cases xs with
    | nil => cases e
    | cons x xs =>
      obtain ⟨rfl, e'⟩ := List.cons.inj (e.trans List.map_cons)
      obtain ⟨ys, k, p⟩ := ih xs e'
      exact ⟨x :: ys, by rw [List.map_cons, k], p.cons x⟩
  | swap b c l =>
    intro xs e
    match xs, e with
    | x :: y :: xs, e =>
      simp only [List.map_cons, List.cons.injEq] at e
      exact ⟨y :: x :: xs, by simp [e], .swap ..⟩
  | trans _ _ ih1 ih2 =>
    intro xs e
    obtain ⟨ys, k, p⟩ := ih2 xs e
    obtain ⟨zs, k', p'⟩ := ih1 ys k.symm
    exact ⟨zs, k', p'.trans p⟩

/-- Filters that only move and drop items always have a run on wire items. -/
theorem runs_exist {C D Q : Type} (view : C → D) {fs : List (XFilters.Filter Q D)}
    (h : ∀ f ∈ fs, Conserves id f) (q : Q) (xs : List C) : ∃ ys, Runs view fs q xs ys := by
  have p := XFilters.runner_conserves id fs q (xs.map view) h
  rw [List.map_id, List.map_id] at p
  obtain ⟨zs, k, p'⟩ := perm_of_map view p xs rfl
  obtain ⟨ys, rest, rfl, k1, -⟩ := List.map_eq_append_iff.1 k
  exact ⟨ys, k1, rest, p'⟩

theorem connected_exists (cfg : Config) (st : Stages) (a : Answers) (q0 : Entry.Query) :
    ∃ out, Connected cfg st a q0 out ∧ out.trace = a.trace := by
  obtain ⟨kept, h1⟩ := runs_exist (facts cfg) (fs := XFilters.forYouPre)
    (fun f hf => XFilters.feed_conserves f (by simp [hf])) (feedQuery cfg (outerQuery cfg a q0))
    (feedItems cfg st a (outerQuery cfg a q0))
  obtain ⟨shown, h2⟩ := runs_exist (facts cfg) (fs := XFilters.forYouPost)
    (fun f hf => XFilters.feed_conserves f (by simp [hf])) (feedQuery cfg (outerQuery cfg a q0))
    (st.blend (outerQuery cfg a q0) kept)
  exact ⟨⟨_, _, _⟩, ⟨rfl, rfl, kept, shown, h1, h2, rfl⟩, rfl⟩

/-- Every valid request gets a response, for all service answers and all stages
that meet the contracts, if there is no trace to draw or Jetfuel ends its trace call. So the
theorems above are not about an empty set of responses. -/
theorem request_gets_feed {env : Entry.Env} {client : Entry.Client} {e : Entry.Endpoint}
    {r : Entry.Request} {p : Entry.ProtoQuery} (cfg : Config) (st : Stages) (a : Answers)
    (calls : Entry.Calls) (hq : r.query = some p) (hv : p.viewerId ≠ 0)
    (trace : a.trace = none ∨ ∃ o, Entry.Awaited calls.traceFrame o) :
    ∃ feed, Entry.Serves env client (Connected cfg st a) e r calls (.ok feed) :=
  Entry.response_exists calls hq hv fun q => by
    obtain ⟨out, h, t⟩ := connected_exists cfg st a q
    refine ⟨out, h, fun k => ?_⟩
    rcases trace with n | w
    · rw [Entry.requestsTraceFrame, t, n] at k
      exact absurd k (by simp)
    · exact w

/-! ## 12. Examples

`straight` runs the published middle stages with services that answer nothing, so
posts keep their order. Its blender passes items through, which meets the contract
but is not X's blending. The IDs, texts and matcher are made up. Everything else
runs the definitions above, with published defaults. -/

def straight : Stages :=
  published FilterComposition.silent (fun _ xs => xs) fun _ _ => ⟨[], by simp⟩

/-- The response items when no feed filter and no frame changes anything. -/
theorem serves_straight {cfg : Config} {a : Answers} {env : Entry.Env} {client : Entry.Client}
    {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls} {q0 : Entry.Query}
    (ha : Entry.Admits env e r calls.viewer calls.resurrection (.ok q0))
    (user : q0.userId ∉ Entry.testUsers) (trace : a.trace = none)
    (cards : Entry.headsShown (outerQuery cfg a q0) = false)
    (pre : (feedItems cfg straight a (outerQuery cfg a q0)).map (facts cfg) =
      survivors XFilters.forYouPre (feedQuery cfg (outerQuery cfg a q0))
        ((feedItems cfg straight a (outerQuery cfg a q0)).map (facts cfg)))
    (post : (feedItems cfg straight a (outerQuery cfg a q0)).map (facts cfg) =
      survivors XFilters.forYouPost (feedQuery cfg (outerQuery cfg a q0))
        ((feedItems cfg straight a (outerQuery cfg a q0)).map (facts cfg))) :
    ∃ feed, Entry.Serves env client (Connected cfg straight a) e r calls (.ok feed) ∧
      feed.items = (feedItems cfg straight a (outerQuery cfg a q0)).take feedSize := by
  let items := feedItems cfg straight a (outerQuery cfg a q0)
  let out : Entry.PipelineOutput := ⟨outerQuery cfg a q0, items.take feedSize, a.trace⟩
  have quiet : Entry.requestsTraceFrame client out = false := by
    rw [Entry.requestsTraceFrame, show out.trace = none from trace]; simp
  refine ⟨Entry.finish client out .failed fun i => Entry.settled Entry.cardBudgetMs (calls.card i),
    ⟨_, ha, _, ?_, rfl⟩, ?_⟩
  · rw [Entry.FeedFor, ite_eq_right user]
    exact ⟨out, ⟨rfl, rfl, items, items, ⟨pre, [], by simp [items]⟩, ⟨post, [], by simp [straight, published]⟩, rfl⟩,
      _, _, fun k => absurd (quiet.symm.trans k) Bool.false_ne_true,
      fun i => Entry.settled_settles _ _, rfl⟩
  · have none1 : out.trace = none := trace
    simp only [Entry.finish, none1, Option.map_none, ite_self, Option.isSome_none, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [show Entry.headsShown out.query = false from cards]
    rfl

def env : Entry.Env where
  datacenter := "test"
  switchClockMs := 0
  requestClockMs := 0
  predictionId := 1
  resolveRequestId := id
  evalSwitches := fun _ => {}
  isShadow := fun _ _ => false
  timeZone := fun _ => 0
  networkType := fun _ => 0
  decodeCursor := fun _ => none

def client : Entry.Client where
  context := fun _ => .other
  isIos := fun _ => false
  isAndroid := fun _ => false

/-- A clock at which every post is new. The matcher flags a text equal to a word. -/
def cfg : Config where
  ext := { now := XFilters.nowNs, created := fun _ => some 0, mutes := fun ws t => ws.contains t }

/-- Viewer 9 follows account 1. Account 2 is out of network. -/
def ask : Entry.ProtoQuery := { viewerId := 9 }

/-- The viewer turned recommendations off and muted one word. -/
def profile : Entry.ViewerData :=
  { mutedKeywords := ["spoiler"], allowForYouRecommendations := some false }

/-- Thunder has two posts by account 1. Phoenix has one by account 2. -/
def world : Answers where
  followed := some [1]
  source := fun
    | .thunder, _ => .ok [{ id := 100, author := 1, text := "hello" },
        { id := 101, author := 1, text := "spoiler" }]
    | .phoenix, _ => .ok [{ id := 200, author := 2, text := "hello" }]
    | _, _ => .ok []

def calls (viewer : Entry.Remote Entry.ViewerData) : Entry.Calls where
  viewer
  resurrection := .returns 0 (some none)
  traceFrame := .hangs
  card := fun _ => .hangs

def answers : Entry.Remote Entry.ViewerData := .returns 10 (some profile)

/-- Post IDs in a feed, with the in-network flag that the client sees. -/
def shows (feed : Entry.Feed) : List (Nat × Bool) :=
  feed.items.flatMap fun y => (posts y.item).map fun p => (p.tweetId, p.inNetwork)

def queryOf (p : Entry.ProtoQuery) (v : Entry.Outcome Entry.ViewerData) : Entry.Query :=
  Entry.adjust env .forYou { query := some p } p (Entry.buildQuery env .forYou [] p v (.ok none))

/-- The response to `p` holds these posts. -/
def Shows (a : Answers) (p : Entry.ProtoQuery) (viewer : Entry.Remote Entry.ViewerData)
    (ids : List (Nat × Bool)) : Prop :=
  ∃ feed, Entry.Serves env client (Connected cfg straight a) .forYou { query := some p }
    (calls viewer) (.ok feed) ∧ shows feed = ids

theorem shows_of {a : Answers} {p : Entry.ProtoQuery} {viewer : Entry.Remote Entry.ViewerData}
    {v : Entry.Outcome Entry.ViewerData} {ids : List (Nat × Bool)}
    (hv : Entry.Settles Entry.viewerTimeoutMs viewer v) (viewerId : p.viewerId = 9)
    (trace : a.trace = none)
    (pre : (feedItems cfg straight a (outerQuery cfg a (queryOf p v))).map (facts cfg) =
      survivors XFilters.forYouPre (feedQuery cfg (outerQuery cfg a (queryOf p v)))
        ((feedItems cfg straight a (outerQuery cfg a (queryOf p v))).map (facts cfg)))
    (post : (feedItems cfg straight a (outerQuery cfg a (queryOf p v))).map (facts cfg) =
      survivors XFilters.forYouPost (feedQuery cfg (outerQuery cfg a (queryOf p v)))
        ((feedItems cfg straight a (outerQuery cfg a (queryOf p v))).map (facts cfg)))
    (e : shows ⟨(feedItems cfg straight a (outerQuery cfg a (queryOf p v))).take feedSize, none⟩ = ids) :
    Shows a p viewer ids := by
  have ha : Entry.Admits env .forYou { query := some p } viewer (.returns 0 (some none))
      (.ok (queryOf p v)) :=
    ⟨v, .ok none, hv, .inl rfl, ((Entry.admit_ok rfl).2 ⟨by rw [viewerId]; decide, rfl⟩).symm⟩
  obtain ⟨feed, h, k⟩ := serves_straight (cfg := cfg) (a := a) (client := client)
    (calls := calls viewer) ha
    (show p.viewerId ∉ Entry.testUsers by rw [viewerId]; decide) trace
    (by
      have off : (outerQuery cfg a (queryOf p v)).switches.underTheHood = false := rfl
      simp [Entry.headsShown, Entry.headsEligible, off]) pre post
  exact ⟨feed, h, by rw [← e, shows, k]; rfl⟩

/-- **One failed call, end to end.** The stored opt-out and the muted word hold
when the profile arrives. When that call hangs, the same request in the same world
returns the out-of-network post and the muted post. The second half uses the
defaults that `Entry.lean` assumes for the unpublished `ViewerData::default()`. -/
theorem lost_profile_changes_feed :
    Shows world ask answers [(100, true)] ∧
    Shows world ask .hangs [(100, true), (101, true), (200, false)] :=
  ⟨shows_of (v := .ok profile) (.inl rfl) rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    shows_of (v := .timedOut) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- With the flag in the request, the hung call no longer lets account 2 in. It
still loses the muted word. -/
theorem request_flag_survives_failure :
    Shows world { ask with inNetworkOnly := true } .hangs [(100, true), (101, true)] :=
  shows_of (v := .timedOut) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The examples' world meets the hypothesis of the in-network theorems. -/
theorem world_follows_only : FollowsOnly world := by
  intro i _ xs h x hx
  cases h
  revert x
  decide

/-- A For You request can list post 100 as already served. The served history
replaces that list, so post 100 is dropped only when the history call fails. -/
theorem served_history_replaces_request :
    Shows world { ask with servedIds := [100] } answers [] ∧
    Shows { world with servedHistory := some ([], false) } { ask with servedIds := [100] } answers
      [(100, true)] :=
  ⟨shows_of (v := .ok profile) (.inl rfl) rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    shows_of (v := .ok profile) (.inl rfl) rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩

/-- 500 posts by account 1, stored while the viewer followed it. -/
def stored : List Cand := (List.range 500).map fun n =>
  { id := u64 (1000 + n), author := 1, text := "hello", inNetwork := some true }

/-- The viewer now follows only account 3. -/
def unfollowed : Answers := { world with followed := some [3], cached := some stored }

theorem stored_feed : feedItems cfg straight unfollowed
    (outerQuery cfg unfollowed (queryOf ask (.ok profile))) = (List.range 35).map fun n =>
      { item := .post { tweetId := 1000 + n, authorId := 1, inNetwork := true, brandSafetyVerdict := 3
                        tweetText := "hello" } } := by decide +kernel

/-- **A used cache skips the follow check.** Every post is by an account that the
viewer no longer follows, is marked in-network, and is returned although the
viewer opted out and every call answered. -/
theorem cached_unfollowed_author :
    ∃ feed, Entry.Serves env client (Connected cfg straight unfollowed) .forYou { query := some ask }
      (calls answers) (.ok feed) ∧ (shows feed).length = 35 ∧
      ∀ y ∈ feed.items, ∀ p ∈ posts y.item, p.inNetwork = true ∧ u64 p.authorId ∉ followedIds unfollowed := by
  have ha : Entry.Admits env .forYou { query := some ask } (calls answers).viewer
      (calls answers).resurrection (.ok (queryOf ask (.ok profile))) :=
    ⟨.ok profile, .ok none, .inl rfl, .inl rfl, rfl⟩
  obtain ⟨feed, h, k⟩ := serves_straight (cfg := cfg) (a := unfollowed) (client := client) ha
    (by decide) rfl rfl (by rw [stored_feed]; decide +kernel) (by rw [stored_feed]; decide +kernel)
  rw [stored_feed] at k
  exact ⟨feed, h, by rw [shows, k]; decide +kernel, by rw [k]; decide +kernel⟩

/-- **A pushed post is outside the opt-out.** Its source has no in-network gate.
Here the profile arrives, and pushed post 700 is returned all the same. -/
theorem pushed_post_ignores_opt_out :
    ∃ feed, Entry.Serves env client
      (Connected cfg straight { world with pushed := .ok (some { tweetId := 700 }) }) .forYou
      { query := some { ask with pushToHomePostId := 700 } } (calls answers) (.ok feed) ∧
      { item := .pushToHome { tweetId := 700 } } ∈ feed.items := by
  have ha : Entry.Admits env .forYou { query := some { ask with pushToHomePostId := 700 } }
      (calls answers).viewer (calls answers).resurrection
      (.ok (queryOf { ask with pushToHomePostId := 700 } (.ok profile))) :=
    ⟨.ok profile, .ok none, .inl rfl, .inl rfl, rfl⟩
  obtain ⟨feed, h, k⟩ := serves_straight (cfg := cfg)
    (a := { world with pushed := .ok (some { tweetId := 700 }) }) (client := client) ha
    (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
  exact ⟨feed, h, by rw [k]; decide +kernel⟩

end ForYou.RequestFlow
