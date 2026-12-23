import NetworkProof.Source
import ServerProof.Laws
import ServerProof.NewQuery

/-!
What the `update` of a query hydrator does to a query, from its text.

`run` is a small evaluator for the statements in these texts: assignments, `|=`, and the one `if let` that fills a
`OnceLock`. It works on the values of `ServerProof`, so on every field of `ScoredPostsQuery`. `effect` is the same
as a Lean record update, one line per hydrator, and `update_text` says that the text of each does exactly that, for all
queries. `Same` is what follows for the fields that no hydrator assigns.
-/
namespace NetworkProof
open Bridge (Rs)
open ServerProof
variable {X : Type}

/-! ## The evaluator -/

/-- `a |= b`. The fields are Booleans in Rust. Other values cannot occur there, and are kept as an expression. -/
def _root_.ServerProof.V.or : V X → V X → V X
  | .bool a, .bool b => .bool (a || b)
  | a, b => .con "|=" (.tup [a, b])

/-- `OnceLock::get`. As in `ServerProof`, an empty cell is `list []`. A full one is `list [m]`. -/
def cellGet : V X → V X
  | .list [m] => .some m
  | _ => .none

/-- `OnceLock::set` changes only an empty cell. -/
def cellSet (cell m : V X) : V X :=
  match cell with
  | .list [] => .list [m]
  | _ => cell

/-- The cell of `new` copied into `old`, if `new` is full and `old` is empty. -/
def setOnce (old new : V X) : V X :=
  match cellGet new with
  | .some m => cellSet old m
  | _ => old

/-- An expression without effects. A reference is what it refers to. -/
def value (env : Env X) : Rs → Option (V X)
  | .addr e => value env e
  | .var x => lookup x env
  | .field e f => (value env e).bind (fieldOf f)
  | .mcall e "get" .nil .nil => (value env e).map cellGet
  | .call (.var "Arc::clone") (.cons e .nil) => value env e
  | _ => none

def place : Rs → Option (String × List Step)
  | .var x => some (x, [])
  | .field e f => (place e).map fun (x, p) => (x, p ++ [.field f])
  | _ => none

/-- Write `v` to the place `p`. The place must be there already. -/
def store (env : Env X) (p : Rs) (v : V X) : Option (Env X) :=
  (place p).bind fun (x, path) => (lookup x env).bind fun old => (writeAt path v old).bind fun new => replace x new env

/-- `inner q h` is `self.inner.update(q, h)`. -/
def exec (inner : V X → V X → Option (V X)) : Rs → Env X → Option (Env X)
  | .nil, env | .tup .nil, env => some env
  | .blk s, env | .semi s, env => exec inner s env
  | .cons a b, env => (exec inner a env).bind (exec inner b)
  | .assign p e, env => (value env e).bind (store env p)
  | .opAssign "|" p e, env => (value env p).bind fun a => (value env e).bind fun b => store env p (a.or b)
  | .ite (.letc pat e) t f, env => (value env e).bind fun v => match matchPat pat v none with
    | some b => (exec inner t (b ++ env)).map (·.drop b.length)
    | none => (matchPat pat v (some .fails)).bind fun _ => exec inner f env
  | .letS .wild .nil (.mcall p "set" .nil (.cons e .nil)) .nil, env =>
    (value env p).bind fun cell => (value env e).bind fun m => store env p (cellSet cell m)
  | .mcall (.field (.var "self") "inner") "update" .nil (.cons q (.cons h .nil)), env =>
    (value env q).bind fun a => (value env h).bind fun b => (inner a b).bind (store env q)
  | _, _ => none

/-- `update(&self, query, hydrated)`: the query afterwards. `none` means that this file gives the text no meaning. -/
def run (inner : V X → V X → Option (V X)) (text : Rs) (q h : V X) : Option (V X) :=
  match text with
  | .fn "update" (.cons (.param (.var "self") _) (.cons (.param (.var x) (.addrMut _)) (.cons (.param (.var y) _) .nil))) _ body =>
    (exec inner body [(x, q), (y, h)]).bind (lookup x)
  | _ => none

/-- The type of `self.inner`. Only this hydrator has one. -/
def innerType (type : String) : Option String :=
  if type = "AdsUserStateQueryHydrator" then some "UserDemographicsQueryHydrator" else none

/-- The `update` of the component `type`, from its text. -/
def applied (type : String) (q h : V X) : Option (V X) :=
  (lookup type Src.updates).bind fun text => run (fun q h =>
    ((innerType type).bind (lookup · Src.updates)).bind fun text => run (fun _ _ => none) text q h) text q h

/-! ## What each update does -/

/-- **Every `update` of the release.** `q` is the query so far and `h` what this hydrator returned. -/
def effect (type : String) (q h : Query X) : Query X :=
  match type with
  | "AdsUserStateQueryHydrator" => { q with hidden.userDemographics := h.hidden.userDemographics }
  | "BlockedUserIdsQueryHydrator" => { q with userFeatures.blockedUserIds := h.userFeatures.blockedUserIds }
  | "CachedPostsQueryHydrator" => { q with
      hidden.cachedPosts := h.hidden.cachedPosts, hidden.hasCachedPosts := h.hidden.hasCachedPosts,
      hidden.rescoreCachedPosts := h.hidden.rescoreCachedPosts, hidden.cachedCriticBlob := h.hidden.cachedCriticBlob }
  | "CrossAccountSeenQueryHydrator" => { q with
      hidden.crossAccountBloomFilterEntries := h.hidden.crossAccountBloomFilterEntries,
      hidden.deviceAccountSeenMs := h.hidden.deviceAccountSeenMs, hidden.deviceAccountsRead := h.hidden.deviceAccountsRead }
  | "ExplicitEngagementSignalsQueryHydrator" => { q with
      hidden.explicitEngagementSignals := h.hidden.explicitEngagementSignals }
  | "FollowedGrokTopicsQueryHydrator" => { q with hidden.followedGrokTopics := h.hidden.followedGrokTopics }
  | "FollowedStarterPacksQueryHydrator" => { q with hidden.followedStarterPacks := h.hidden.followedStarterPacks }
  | "FollowedUserIdsQueryHydrator" => { q with
      userFeatures.followedUserIds := h.userFeatures.followedUserIds,
      hidden.followedUserIdsHydrated := h.hidden.followedUserIdsHydrated }
  | "FrameDismissalQueryHydrator" => { q with hidden.frameDismissals := h.hidden.frameDismissals }
  | "ImmersiveScoringSequenceQueryHydrator" => { q with
      hidden.immersiveColumnarScoringSequence := h.hidden.immersiveColumnarScoringSequence }
  | "ImplicitEngagementSignalsQueryHydrator" => { q with
      hidden.implicitEngagementSignals := h.hidden.implicitEngagementSignals }
  | "ImpressedPostsQueryHydrator" => { q with hidden.impressedPostIds := h.hidden.impressedPostIds }
  | "ImpressionBloomFilterQueryHydrator" => { q with hidden.bloomFilterEntries := h.hidden.bloomFilterEntries }
  | "IpQueryHydrator" => { q with hidden.ipLocation := h.hidden.ipLocation }
  | "MutedUserIdsQueryHydrator" => { q with userFeatures.mutedUserIds := h.userFeatures.mutedUserIds }
  | "MutualFollowQueryHydrator" => { q with hidden.viewerMinhash := h.hidden.viewerMinhash }
  | "PastRequestTimestampsQueryHydrator" => { q with hidden.nonPollingTimestamps := h.hidden.nonPollingTimestamps }
  | "RecentSearchQueriesQueryHydrator" => { q with hidden.recentSearchQueries := h.hidden.recentSearchQueries }
  | "RecentViewsQueryHydrator" => { q with
      hidden.recentViews := h.hidden.recentViews, hidden.recentViewTopics := h.hidden.recentViewTopics }
  | "RetrievalSequenceQueryHydrator" => { q with
      hidden.retrievalSequence := h.hidden.retrievalSequence,
      hidden.columnarRetrievalSequence := h.hidden.columnarRetrievalSequence }
  | "ScoringSequenceQueryHydrator" => { q with
      hidden.scoringSequence := h.hidden.scoringSequence,
      hidden.columnarScoringSequence := h.hidden.columnarScoringSequence, hidden.historyTopics := h.hidden.historyTopics,
      hidden.statsHistoryTopics := h.hidden.statsHistoryTopics }
  | "ServedHistoryQueryHydrator" => { q with
      hidden.servedHistory := h.hidden.servedHistory, servedIds := h.servedIds,
      hidden.whoToFollowEligible := h.hidden.whoToFollowEligible, hidden.feedSurveyEligible := h.hidden.feedSurveyEligible,
      hidden.videoCarouselEligible := h.hidden.videoCarouselEligible }
  | "SubscribedUserIdsQueryHydrator" => { q with userFeatures.subscribedUserIds := h.userFeatures.subscribedUserIds }
  | "UnderTheHoodSettingQueryHydrator" => { q with
      underTheHoodSettingEnabled := h.underTheHoodSettingEnabled, underTheHoodTraceLimited := h.underTheHoodTraceLimited }
  | "UnderstoodLanguagesQueryHydrator" => { q with hidden.understoodLanguages := h.hidden.understoodLanguages }
  | "UserDemographicsQueryHydrator" => { q with hidden.userDemographics := h.hidden.userDemographics }
  | "UserInferredGenderQueryHydrator" => { q with
      hidden.userInferredGender := h.hidden.userInferredGender,
      hidden.userInferredGenderScore := h.hidden.userInferredGenderScore }
  | "UserInstalledAppsQueryHydrator" => { q with hidden.userInstalledApps := h.hidden.userInstalledApps }
  | "UserNsfwConsumptionQueryHydrator" => { q with hidden.viewerNsfwConsumption := h.hidden.viewerNsfwConsumption }
  | "VideoCarouselBackoffQueryHydrator" => { q with
      hidden.videoCarouselHidden := q.hidden.videoCarouselHidden.or h.hidden.videoCarouselHidden }
  | "VideoCarouselBackoffScheduleQueryHydrator" => { q with
      hidden.videoCarouselHidden := q.hidden.videoCarouselHidden.or h.hidden.videoCarouselHidden }
  | "VideoCarouselCtrModelQueryHydrator" => { q with
      hidden.videoCarouselCtrModel := setOnce q.hidden.videoCarouselCtrModel h.hidden.videoCarouselCtrModel }
  | "VideoCarouselSeeLessOftenQueryHydrator" => { q with
      hidden.videoCarouselHidden := q.hidden.videoCarouselHidden.or h.hidden.videoCarouselHidden }
  | "VideoCarouselSeenQueryHydrator" => { q with hidden.seenCarouselVideoIds := h.hidden.seenCarouselVideoIds }
  | "VideoCarouselTapperQueryHydrator" => { q with
      hidden.videoCarouselEligible := q.hidden.videoCarouselEligible.or h.hidden.videoCarouselEligible }
  | _ => q

set_option maxRecDepth 100000 in
/-- The one text that looks at a value. -/
theorem ctr_text (q h : Query X) (c : V X) :
    applied "VideoCarouselCtrModelQueryHydrator" (queryV q) (queryV { h with hidden.videoCarouselCtrModel := c }) =
      some (queryV { q with hidden.videoCarouselCtrModel := setOnce q.hidden.videoCarouselCtrModel c }) := by
  cases c with
  | list vs => rcases vs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> computes
  | _ => computes

set_option maxRecDepth 100000 in
/-- **The texts do that and nothing else**, whatever the two queries hold. -/
theorem update_text (type : String) (known : type ∈ Src.updates.map (·.1)) (q h : Query X) :
    applied type (queryV q) (queryV h) = some (queryV (effect type q h)) := by
  simp only [Src.updates, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    exact ctr_text q h _
  all_goals computes

/-! ## What no update does -/

/-- A query without the fields that some hydrator assigns. -/
def rest (q : Query X) : Query X := { q with
  servedIds := [], underTheHoodSettingEnabled := false, underTheHoodTraceLimited := false,
  userFeatures := ⟨q.userFeatures.mutedKeywords, .unit, .unit, .unit, .unit, q.userFeatures.followerCount⟩,
  hidden := Services.emptyHidden }

/-- `a` and `b` agree on every field that no hydrator of the release assigns. -/
def Same (a b : Query X) : Prop := rest a = rest b

theorem Same.refl (a : Query X) : Same a a := rfl
theorem Same.trans {a b c : Query X} (x : Same a b) (y : Same b c) : Same a c := Eq.trans x y

/-- **The flag is such a field.** -/
theorem Same.flag {a b : Query X} (x : Same a b) : a.inNetworkOnly = b.inNetworkOnly := congrArg (·.inNetworkOnly) x

/-- **No update touches the other fields**, whatever the hydrator returned, for every type name. -/
theorem effect_same (type : String) (q h : Query X) : Same (effect type q h) q := by
  unfold effect; split <;> rfl

/-- The flag of what a hydrator returned is not used. -/
theorem effect_ignores (type : String) (q h : Query X) (b : Bool) : effect type q { h with inNetworkOnly := b } = effect type q h := by
  unfold effect; split <;> rfl

end NetworkProof
