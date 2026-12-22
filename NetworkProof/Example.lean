import NetworkProof.Cache

/-!
Requests that the kernel runs through both pipelines, with the published updates.

All components of both constructors are there, each under the condition in its text, with the published switches. The conditions read
the query. What the components do is made up:

* Every query hydrator returns a new query, whose flag is off, as the published `hydrate` methods do. Those in `fails` return an `Err`.
* `ThunderSource` finds the posts 1 and 2, `PopularPostsSource` 40 and `PhoenixSource` 50. `CachedPostsSource` answers with `cached_posts`.
* `PushToHomeSource` of For You gives the post of the request. In Rust it is an `Item::PushToHome` and no `Item::Post`, so it is `other` here.

Phoenix adds 100 to a post on its way to For You.
-/
namespace NetworkProof
open Bridge (Rs)
open ServerProof HandlerProof WiringProof RouteProof PathProof
open ForYou

namespace Edited
-- Upstream does not have this text. The last line is new.
flag_item losesFlag r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_features.blocked_user_ids = hydrated.user_features.blocked_user_ids;
        query.in_network_only = hydrated.in_network_only;
    }"##
end Edited

namespace Example

abbrev X := Nat

structure Setting where
  /-- The answer of the profile service. -/
  viewer : ServerProof.Remote (Option Entry.ViewerData) := .returns 10 false (some {})
  /-- The query hydrators that fail. -/
  fails : String → Bool := fun _ => false
  /-- What the cache holds for the key of this request. The threshold of 500 posts is not part of the example. -/
  stored : Option (List Nat) := none
  thunderFails : Bool := false
  /-- `BlockedUserIdsQueryHydrator` has the text `Edited.losesFlag`. -/
  edited : Bool := false

/-- A query with these two fields and no topics. -/
def fields (flag cached : Bool) : Store where
  field f := if f = flagName then .ofBool flag else if f = "has_cached_posts" then .ofBool cached
    else if f = "topic_ids" then .empty else .ofBool false
  switch p := (Activation.published p).getD (.ofBool false)

def isCached (q : Query X) : Bool := match q.hidden.hasCachedPosts with | .bool b => b | _ => false

/-- What a condition of the component `name` reads that is no field and no switch: all false, except `push_to_home_post_id.is_some()`. -/
def rest? (name : String) (pushed : Bool) (_ : List Nat) : Activation.V := .ofBool (name == "PushToHomeSource" && pushed)

/-- The components that are on. The kernel would run each text again for each request, so `on_right` runs them once. -/
def always : List String := [
  "FrameDismissalQueryHydrator", "RetrievalSequenceQueryHydrator", "BlockedUserIdsQueryHydrator", "MutedUserIdsQueryHydrator",
  "SubscribedUserIdsQueryHydrator", "CachedPostsQueryHydrator", "UnderstoodLanguagesQueryHydrator",
  "ExplicitEngagementSignalsQueryHydrator", "ImplicitEngagementSignalsQueryHydrator", "FilteredTopicsHydrator",
  "EngagementCountsHydrator", "AuthorEngagementCountsHydrator", "DropDuplicatesFilter", "AgeFilter", "SelfTweetFilter",
  "OONRetweetReplyFilter", "OONNsfwSimclustersFilter", "RetweetDeduplicationFilter", "IneligibleSubscriptionFilter",
  "PreviouslySeenPostsFilter", "PreviouslySeenPostsBackupFilter", "PreviouslyServedPostsFilter", "ViewerMutedKeywordFilter",
  "TopicIdsFilter", "VMRanker", "TopKScoreSelector", "VFCandidateHydrator", "ImmersiveAuthorEngagementCountsHydrator",
  "ImmersivePostEngagementCountsHydrator", "DedupConversationFilter", "ResponseDiversityStatsSideEffect",
  "SerendipityStatsSideEffect", "AuthorServedMetricsSideEffect", "DebugSideEffect", "ScoredPostsSource", "BlenderSelector",
  "ServedHistoryQueryHydrator", "PastRequestTimestampsQueryHydrator", "ReverseChronPostsSource", "AdsSource", "PromptsSource",
  "OrganicSameAuthorAdFilter", "InvalidConversationModuleFilter", "FollowingBlenderSelector", "ResponseStatsSideEffect",
  "FollowingNightOwlSource", "ConversationGapAncestorHydrator", "QuotedPostTextHydrator",
  "FollowingRetweetDeduplicationFilter", "FollowingViewerMutedKeywordFilter", "SelfReplyChainFilter",
  "FollowingBlockedByHydrator", "VFFollowingCandidateHydrator", "AdsBrandSafetyVfHydrator", "TweetTypeMetricsHydrator",
  "AuthorSocialgraphFilter", "VFFilter", "AncillaryVFFilter", "ScoringSequenceQueryHydrator", "UserDemographicsQueryHydrator",
  "UserInferredGenderQueryHydrator", "FollowedGrokTopicsQueryHydrator", "FollowedStarterPacksQueryHydrator",
  "UserInstalledAppsQueryHydrator", "IpQueryHydrator", "SeedCandidatesSource", "CoreDataHydrationFilter",
  "PhoenixScoresRankingScorer", "PassthroughSelector", "ResultSizeFilter", "ScoredStatsSideEffect"]
/-- Those that are on without cached posts. -/
def freshOnly : List String := [
  "ThunderSource", "BidirectionalFollowHydrator", "SubscriptionHydrator", "BlockedByHydrator", "CoreDataCandidateHydrator",
  "InNetworkCandidateHydrator", "GizmoduckCandidateHydrator", "MediaInfoHydrator", "LanguageCodeHydrator", "QuoteHydrator",
  "SemanticIdHydrator", "FairShareRankingFilter", "PhoenixScorer"]

def isOn (flag cached pushed : Bool) (name : String) : Bool :=
  if name = "PushToHomeSource" then pushed
  else if name = "CachedPostsSource" || name = "PhoenixExperimentsSideEffect" then cached
  else if name = "PopularPostsSource" || name = "PhoenixSource" then !flag && !cached
  else always.contains name || (!cached && freshOnly.contains name)

/-- **`isOn` is what the texts of all conditions say.** -/
theorem on_right : (∀ c ∈ components, c.name ≠ "PushToHomeSource" → ∀ flag cached,
      (fields flag cached).enabled (fun _ => .ofBool false) c = some (isOn flag cached false c.name)) ∧
    ∀ c ∈ components, c.name = "PushToHomeSource" → ∀ flag cached pushed,
      (fields flag cached).enabled (fun _ => .ofBool pushed) c = some (isOn flag cached pushed c.name) := by decide +kernel

theorem on_all {c : Activation.Component} (h : c ∈ components) (flag cached pushed : Bool) :
    (fields flag cached).enabled (rest? c.name pushed) c = some (isOn flag cached pushed c.name) := by
  by_cases n : c.name = "PushToHomeSource"
  · have : rest? c.name pushed = fun _ => .ofBool pushed := by funext π; simp [rest?, n]
    rw [this]; exact on_right.2 c h n flag cached pushed
  · have : rest? c.name pushed = fun _ => .ofBool false := by funext π; simp [rest?, n]
    rw [this, on_right.1 c h n flag cached]
    simp only [isOn, n, ite_false]

theorem condition_name {k : Built} {c : Activation.Component} (h : condition k = some c) : c.name = k.type := by
  have := List.find?_some h
  simpa using this

def blank : Query X := PathProof.Example.base.queryAt {} [] .scoredPosts {} none []

def hydrated (c : Setting) (type : String) : Query X :=
  if type = "CachedPostsQueryHydrator" then match c.stored with
    | some ps => { blank with hidden.cachedPosts := .list (ps.map .nat), hidden.hasCachedPosts := .bool true }
    | none => blank
  else blank

def update (c : Setting) (type : String) (q h : Query X) : Query X :=
  if c.edited && type == "BlockedUserIdsQueryHydrator" then { effect type q h with inNetworkOnly := h.inNetworkOnly } else effect type q h

def nats : V X → List Nat
  | .list vs => vs.filterMap fun | .nat n => some n | _ => none
  | _ => []

def works (c : Setting) (C : Type) (source : String → Query X → Option (List C)) : Works (Query X) C where
  store q := fields q.inNetworkOnly (isCached q)
  other k q := rest? k.type q.pushToHomePostId.isSome
  on k q := isOn q.inNetworkOnly (isCached q) q.pushToHomePostId.isSome k.type
  on_text k x q b h e := by
    rw [← condition_name h, on_all (condition_mem h)] at e
    rw [← condition_name h]; exact Option.some.inj e
  flag f q := (fields q.inNetworkOnly (isCached q)).field f == .ofBool true
  flag_store f q b h := by rw [h]; cases b <;> rfl
  query k := { hydrate := fun _ => some (if c.fails k.type then .error "down" else .ok (hydrated c k.type)), update := update c k.type }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source k := source k.type
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

def outer (c : Setting) : Works (Query X) (FeedItem X) := works c _ fun type q =>
  some (if type = "PushToHomeSource" then (q.pushToHomePostId.map fun p => ⟨0, .other p⟩).toList else [])

def inner (c : Setting) : Works (Query X) X := works c _ fun type q =>
  if type = "ThunderSource" then (if c.thunderFails then none else some [1, 2])
  else if type = "PopularPostsSource" then some [40]
  else if type = "PhoenixSource" then some [50]
  else if type = "CachedPostsSource" then some (nats q.hidden.cachedPosts)
  else some []

def site (c : Setting) : Site X where
  servers := { PathProof.Example.site.servers with base := { PathProof.Example.base with viewer := fun _ _ => c.viewer } }
  ads := PathProof.Example.ads none
  post x := { tweetId := x }
  carousel vs := vs.sum
  outer _ := outer c
  inner _ := inner c
  outerRun _ := calmRun (outer c)
  innerRun _ := calmRun (inner c)
  cells _ _ _ := {}

set_option maxRecDepth 100000 in
/-- The other text does what `update` does for it, and that is not the published effect. -/
theorem edited_text (q h : Query X) : run (fun _ _ => none) Edited.losesFlag (queryV q) (queryV h) =
    some (queryV { effect "BlockedUserIdsQueryHydrator" q h with inNetworkOnly := h.inNetworkOnly }) := by computes

/-! ## It meets the assumptions -/

theorem sound (c : Setting) : (site c).running.Sound := Site.running_sound fun _ q => by
  show isOn q.inNetworkOnly (isCached q) q.pushToHomePostId.isSome scoredPosts.type = true
  generalize q.inNetworkOnly = a
  generalize isCached q = b
  generalize q.pushToHomePostId.isSome = c
  revert a b c
  decide +kernel

theorem reads (c : Setting) (src : String → Query X → Option (List X)) : Reads (works c X src) where
  flag _ := rfl
  cached q b h := by show Activation.V.ofBool (isCached q) = _; rw [isCached, h]

theorem follows {C : Type} (c : Setting) (e : c.edited = false) (src : String → Query X → Option (List C)) {w : Wiring} (m : w ∈ pipelines) :
    Follows (works c C src) w := by
  intro k hk q h
  show _ = some (queryV (update c k.type q h))
  rw [update_text k.type (wired_have_text.1 w m k hk), update, e]; rfl

theorem faithful (c : Setting) (e : c.edited = false) : Faithful (site c).running where
  outer _ := show Follows (outer c) forYou from follows c e _ (by decide +kernel)
  inner _ := show Follows (inner c) phoenix from follows c e _ (by decide +kernel)
  reads _ := show Reads (inner c) from reads c _

theorem typed (c : Setting) (h : History X Built) : CacheTyped ((site c).running.inner h) := by
  intro k _ type q r e
  change some (if c.fails k.type = true then _ else _) = _ at e
  injection e with e
  split at e
  · cases e
  · injection e with e
    subst e
    rw [hydrated, ite_eq_left type]
    generalize c.stored = o
    cases o <;> exact ⟨_, rfl⟩

theorem keeps (c : Setting) : KeepsKey (site c).running (id : X → X) := by
  intro h
  refine ⟨fun x hx q cs o => ?_, fun x hx c r => ?_, fun x hx q cs => ?_, fun q cs => ?_, fun _ _ => rfl⟩
  · have : ∃ k, x = (((inner c).hydrator k).comp).toDelivery := by
      rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx <;> exact ⟨k, rfl⟩
    obtain ⟨k, rfl⟩ := this
    cases o with
    | none => rfl
    | some o => exact Hydration.Part.Keeps.apply (p := (inner c).hydrator k) (key := id) (fun _ _ => rfl) q cs o
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; rfl
  · have : ∃ k, x = (inner c).filterOf k := by
      rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx <;> exact ⟨k, rfl⟩
    obtain ⟨k, rfl⟩ := this
    show List.Perm ((cs ++ []).map id) _
    rw [List.append_nil]
  · show List.Perm ((cs ++ []).map id) _
    rw [List.append_nil]

/-! ## The requests -/

/-- The posts in the response and the post of the notification, in order, or how the request ended. -/
inductive Got
  | posts (ids : List Nat)
  | other
  deriving DecidableEq, Repr

/-- `get_for_you_feed` with this message. -/
def ask (c : Setting) (p : Entry.ProtoQuery) : Got :=
  let S := (site c).running.server
  match PathProof.Example.got (ServerProof.run (S.world 5) ServerProof.Src.forYouHandler [S.server, requestV 1 (some p) none] []) with
  | .items is => .posts (is.filterMap fun i => match i.2 with | .post n | .other n => some n | _ => none)
  | _ => .other

def optedOut : Entry.ViewerData := { allowForYouRecommendations := some false }
def five : Entry.ProtoQuery := { viewerId := 5 }
/-- The opt-out of the account, answered after `ms`. -/
def out (ms : Nat) : Setting := { viewer := .returns ms false (some optedOut) }

end Example
end NetworkProof
