import GuardProof.Program

/-!
# Rust values of the model's data

`Visibility.lean` holds the model of a request, an author, a post, a rule and a guard. Each function
here gives the Rust value of one of them. A field that the embedded code never reads is left out. A
read of it would have no value, and no theorem could follow.
-/
namespace GuardProof
open Visibility

/-- A value of a type with one unnamed field. -/
def wrap (t : String) (v : Val) : Val := .data t t [("0", v)]
def optV {α} (f : α → Val) (o : Option α) : Val := .opt (o.map f)

/-! ## Sets as words -/

/-- The word with the bits of `l`, where `i` numbers them. -/
def bitsOf {α} (i : α → Nat) (l : List α) : Nat := l.foldr (fun a n => 2 ^ i a ||| n) 0

theorem testBit_bitsOf {α} (i : α → Nat) (l : List α) (k : Nat) :
    (bitsOf i l).testBit k = l.any (i · == k) := by
  induction l with
  | nil => simp [bitsOf]
  | cons a l ih =>
    simp only [bitsOf, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, List.any_cons] at *
    rw [ih]; rfl
theorem and_two_pow_ne {n k : Nat} : (n &&& 2 ^ k != 0) = n.testBit k := by
  cases h : n.testBit k with
  | true =>
    have : (n &&& 2 ^ k).testBit k = true := by simp [Nat.testBit_and, h]
    exact bne_iff_ne.2 fun z => by rw [z] at this; simp at this
  | false =>
    have : n &&& 2 ^ k = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases e : k = i
      · subst e; simp [h]
      · simp [e]
    simp [this]
/-- The test `set.0 & (1 << x as u8) != 0`. -/
theorem bitsOf_test {α} [BEq α] [LawfulBEq α] {i : α → Nat} (inj : ∀ a b, i a = i b → a = b)
    (l : List α) (a : α) : (bitsOf i l &&& 2 ^ i a != 0) = l.contains a := by
  rw [and_two_pow_ne, testBit_bitsOf, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.contains_iff_mem, beq_iff_eq]
  exact ⟨fun ⟨b, m, e⟩ => inj b a e ▸ m, fun m => ⟨a, m, rfl⟩⟩
theorem bitsOf_zero {α} (i : α → Nat) (l : List α) : (bitsOf i l == 0) = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons a l =>
    have : bitsOf i (a :: l) ≠ 0 := fun h => by
      have := testBit_bitsOf i (a :: l) (i a)
      rw [h] at this; simp at this
    simpa using this
theorem bitsOf_lt {α} {i : α → Nat} {n : Nat} (h : ∀ a, i a < n) (l : List α) : bitsOf i l < 2 ^ n := by
  induction l with
  | nil => simp [bitsOf, Nat.two_pow_pos]
  | cons a l ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (h a)) ih

/-! ## Post labels

The numbers of the labels are in an unpublished crate. A `World` is any numbering of them, together with
the `LabelSet` that holds each list of labels. It also says how a request without a search is written. -/

/-- A `LabelSet`: four words and the labels that do not fit there. -/
structure RawSet where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  overflow : List Int
def RawSet.word (r : RawSet) : Nat → Nat | 0 => r.w0 | 1 => r.w1 | 2 => r.w2 | _ => r.w3
/-- `LabelSet::insert`. -/
def RawSet.insert (r : RawSet) (k : Int) : RawSet :=
  if 0 ≤ k ∧ k < 2 ^ 32 ∧ k.toNat / 64 < 4 then
    let b := 2 ^ (k.toNat % 64)
    match k.toNat / 64 with
    | 0 => { r with w0 := r.w0 ||| b } | 1 => { r with w1 := r.w1 ||| b }
    | 2 => { r with w2 := r.w2 ||| b } | _ => { r with w3 := r.w3 ||| b }
  else if r.overflow.contains k then r else { r with overflow := r.overflow ++ [k] }

structure World where
  code : Label → Int
  inj : ∀ a b, code a = code b → a = b
  /-- Whether a request with the default search facts carries no `SearchContext`. Only `FilterSearch` calls
  `with_search`, so this is so for every request of `FilterTweets` and `EvaluateTweets`, which serve the
  two timeline levels. -/
  bare : Bool

def World.set (w : World) (ls : List Label) : RawSet :=
  ls.foldl (fun r l => r.insert (w.code l)) ⟨0, 0, 0, 0, []⟩

variable (w : World)

def labelV (l : Label) : Val := wrap "SafetyLabelType" (.i32 (w.code l))
def RawSet.val (r : RawSet) : Val := .data "LabelSet" "LabelSet"
  [("words", .list [.int r.w0, .int r.w1, .int r.w2, .int r.w3]),
   ("overflow", .list (r.overflow.map fun k => wrap "SafetyLabelType" (.i32 k)))]
def labelsV (m : Labels) : Val := .data "SafetyLabelMap" "SafetyLabelMap" [("types", (w.set m.types).val)]

/-! ## Enums -/

name_of hydratorName Hydrator "Hydrator"
name_of authorLabelName AuthorLabel "AuthorLabel"
name_of countryListName CountryList "CountryList"
name_of blurName VerifyBlurSupport "VerifyBlurSupport"
name_of clientSwitchName ClientSwitch "ClientSwitch"
name_of ruleSwitchName RuleSwitch "RuleSwitch"
name_of armName ControlArm "ConversationControlArm"
name_of userLeafName UserLeaf "UserLeaf"
name_of postLeafName PostLeaf "PostLeaf"
name_of audienceName Audience "Audience"
name_of kindName ActionKind "ActionKind"
name_of lifecycleName ArticleLifecycle "ArticleLifecycle"
name_of takedownName TakedownReason "TakedownReason"

def hydratorV (h : Hydrator) : Val := .data "Hydrator" (hydratorName h) []
def authorLabelV (l : AuthorLabel) : Val := .data "AuthorLabel" (authorLabelName l) []
def countryListV (l : CountryList) : Val := .data "CountryList" (countryListName l) []
def blurV (s : VerifyBlurSupport) : Val := .data "VerifyBlurSupport" (blurName s) []
def clientSwitchV (s : ClientSwitch) : Val := .data "ClientSwitch" (clientSwitchName s) []
def ruleSwitchV (s : RuleSwitch) : Val := .data "RuleSwitch" (ruleSwitchName s) []
def armV (a : ControlArm) : Val := .data "ConversationControlArm" (armName a) []
def audienceV (a : Audience) : Val := .data "Audience" (audienceName a) []
def kindV (k : ActionKind) : Val := .data "ActionKind" (kindName k) []
def lifecycleV (l : ArticleLifecycle) : Val := .data "ArticleLifecycle" (lifecycleName l) []
def takedownV (r : TakedownReason) : Val := .data "TakedownReason" (takedownName r) <| match r with
  | .LegalRequest cc | .UnspecifiedReason cc | .BystanderReport cc => [("country_code", .str cc)]
  | _ => []

/-! ## Conditions and rules -/

def userLeafV (l : UserLeaf) : Val := .data "UserLeaf" (userLeafName l) <| match l with
  | .RequestCountryIn x | .ViewerAccountOrRequestCountryIn x => [("0", countryListV x)]
  | .RequestCountryIs s => [("0", .str s)]
  | .ClientVerifyBlurSupportIs x => [("0", blurV x)]
  | .ClientHas x => [("0", clientSwitchV x)]
  | .RuleSwitchEnabled x => [("0", ruleSwitchV x)]
  | .AuthorHasLabel x => [("0", authorLabelV x)]
  | _ => []
def postLeafV (l : PostLeaf) : Val := .data "PostLeaf" (postLeafName l) <| match l with
  | .TweetCreatedAfter n => [("0", .int n)]
  | .TweetHasLabel x | .ReactedToPostHasLabel x => [("0", labelV w x)]
  | .TweetHasConversationControl a => [("0", armV a)]
  | _ => []
def leafV : Leaf → Val
  | .user l => .data "Predicate" "Predicate::User" [("0", userLeafV l)]
  | .post l => .data "Predicate" "Predicate::Post" [("0", postLeafV w l)]

/-- A condition as it is written, with the names of its parts. The model's `Cond` drops the names. -/
inductive SCond
  | leaf (l : Leaf) | all (cs : List SCond) | any (cs : List SCond) | no (c : SCond)
  | named (name : String) (c : SCond)

mutual
def SCond.cond : SCond → Cond
  | .leaf l => .leaf l | .all cs => .all (SCond.conds cs) | .any cs => .any (SCond.conds cs)
  | .no c => .no c.cond | .named _ c => c.cond
def SCond.conds : List SCond → List Cond
  | [] => [] | c :: cs => c.cond :: SCond.conds cs
end

mutual
def SCond.val : SCond → Val
  | .leaf l => .data "RuleCond" "RuleCond::Leaf" [("0", leafV w l)]
  | .all cs => .data "RuleCond" "RuleCond::All" [("0", .list (SCond.vals cs))]
  | .any cs => .data "RuleCond" "RuleCond::Any" [("0", .list (SCond.vals cs))]
  | .no c => .data "RuleCond" "RuleCond::Not" [("0", c.val)]
  | .named n c => .data "RuleCond" "RuleCond::Named"
      [("0", .data "NamedCond" "NamedCond" [("name", .str n), ("condition", c.val)])]
def SCond.vals : List SCond → List Val
  | [] => [] | c :: cs => c.val :: SCond.vals cs
end

/-- The payload of an action is not read here, so it is any value. -/
def actionV (a : Action) (payload : Val) : Val := .data "ActionSpec" (match a with
  | .drop _ => "ActionSpec::Drop" | .tombstone _ => "ActionSpec::Tombstone"
  | .limit _ => "ActionSpec::LimitedEngagement" | .label _ => "ActionSpec::LabelInterstitial"
  | .media _ => "ActionSpec::MediaRestriction" | .soft _ => "ActionSpec::SoftIntervention"
  | .appeal _ => "ActionSpec::Appealable") [("0", payload)]

/-- A rule as it is written. Nothing here reads its `id`, so that is any value. -/
structure SRule where
  rule : Rule
  id : Val
  cond : SCond
  payload : Val
  same : cond.cond = rule.cond
def SRule.val (r : SRule) : Val := .data "Rule" "Rule"
  [("id", r.id), ("audience", audienceV r.rule.audience), ("when", r.cond.val w), ("action", actionV r.rule.action r.payload)]

/-! ## Requests, authors and posts -/

def hydratorsV (h : Hydrators) : Val := wrap "Hydrators" (.int h.toNat)
def edgesV (h : Hydrators) : Val := wrap "EdgeSet" (hydratorsV h)

def ageV : ViewerAge → Val
  | .Known y => .data "ViewerAge" "ViewerAge::Known" [("0", .i32 y)]
  | .NotStated => .data "ViewerAge" "ViewerAge::NotStated" []
  | .Unknown => .data "ViewerAge" "ViewerAge::Unknown" []
def profileV (p : Profile) : Val := .data "ViewerProfile" "ViewerProfile"
  [("allows_sensitive_media", .bool p.allowsSensitiveMedia), ("viewer_age", ageV p.age),
   ("has_verified_badge", .bool p.verifiedBadge), ("has_idv_premium", .bool p.idvPremium),
   ("is_read_only", .bool p.readOnly), ("is_suspended", .bool p.suspended),
   ("is_deactivated", .bool p.deactivated), ("has_uqf_enabled", .bool p.uqf),
   ("mention_filter_is_following", .bool p.mentionFollowing), ("has_blink_label", .bool p.blinkLabel),
   ("notification_filters", .data "NotificationFilters" "NotificationFilters"
     [("no_confirmed_email", .bool p.noEmail), ("no_confirmed_phone", .bool p.noPhone),
      ("default_profile_image", .bool p.defaultImage), ("new_users", .bool p.newUsers),
      ("not_followed_by", .bool p.notFollowedBy)]),
   ("notification_muted_keywords", .data "NotificationMutedKeywords" "NotificationMutedKeywords"
     [("from_anyone", .pred p.mutesFromAnyone), ("excluding_followed", .pred p.mutesExcludingFollowed)])]
def viewerV : Viewer → Val
  | .LoggedOut => .data "Viewer" "Viewer::LoggedOut" []
  | .LoggedIn i p v => .data "Viewer" "Viewer::LoggedIn"
      [("id", .int i), ("profile", profileV p), ("has_age_verified_18_label", .bool v)]

/-- A set of client switches, rule switches or country lists: `1 << x as u8` for each. -/
def switchesV (l : List ClientSwitch) : Val := wrap "ClientSwitchSet" (.int (bitsOf (·.ctorIdx) l))
def ruleSwitchesV (l : List RuleSwitch) : Val := wrap "RuleSwitchSet" (.int (bitsOf (·.ctorIdx) l))
def allLists : List CountryList := [.NsfwGating, .AgeVerification, .Tombstone, .LocalRegulations]
def listsV (p : CountryList → Bool) : Val :=
  wrap "CountryListSet" (.int (bitsOf (·.ctorIdx) (allLists.filter p)))
def clientV (f : Facts) : Val := .data "ClientCapability" "ClientCapability"
  [("verify_blur_support", optV blurV f.blur), ("switches_on", switchesV f.switches)]
def scopeV (toAuthor : Bool) : Val :=
  .data "SearchQueryScope" (if toAuthor then "SearchQueryScope::FromAuthor" else "SearchQueryScope::Unspecified") []
/-- `SearchContext::default()`. -/
def Facts.noSearch (f : Facts) : Bool := f.safeSearch && f.hideBlockedAndMuted && !f.scopedToAuthor
def searchContextV (f : Facts) : Val := .data "SearchContext" "SearchContext"
  [("preferences", .data "SearchPreferences" "SearchPreferences"
     [("safe_search", .bool f.safeSearch), ("hide_blocked_and_muted", .bool f.hideBlockedAndMuted)]),
   ("query_scope", scopeV f.scopedToAuthor)]
/-- The field `search`. If it is `None`, the facts are those of `SearchContext::default()`. -/
def searchV (f : Facts) : Val := .opt (if w.bare && Facts.noSearch f then none else some (searchContextV f))
def requestV (f : Facts) : Val := .data "RequestFacts" "RequestFacts"
  [("request_country", optV .str f.country), ("client_capability", clientV f),
   ("rule_switches", ruleSwitchesV f.ruleSwitches),
   ("search", searchV w f)]
def viewerFeaturesV (f : Facts) : Val :=
  .data "ViewerFeatures" "ViewerFeatures" [("viewer", viewerV f.viewer), ("facts", requestV w f)]
/-- `ViewerCountryMatch`, the result of `CountryLists::match_viewer`. -/
def countriesV (f : Facts) : Val := .data "ViewerCountryMatch" "ViewerCountryMatch"
  [("request", listsV (f.listed · f.country)), ("account_or_request", listsV f.accountOrRequest)]

def authorV (a : Author) : Val := .data "UserEntity" "UserEntity"
  [("id", .int a.id),
   ("features", .data "AuthorFeatures" "AuthorFeatures"
     [("is_suspended", .bool a.suspended), ("is_deactivated", .bool a.deactivated),
      ("is_protected", .bool a.protected_), ("is_nsfw_user", .bool a.nsfwUser),
      ("is_nsfw_admin", .bool a.nsfwAdmin), ("is_erased", .bool a.erased),
      ("is_offboarded", .bool a.offboarded)]),
   ("labels", wrap "AuthorLabelSet" (.int (bitsOf (·.ctorIdx) a.labels))),
   ("profile", .data "AuthorProfile" "AuthorProfile"
     [("has_default_profile_image", .bool a.defaultImage), ("is_new_account", .bool a.newAccount)]),
   ("lacks_confirmed_email", .bool a.lacksEmail), ("lacks_verified_phone", .bool a.lacksPhone)]

def tweetV (t : Tweet) : Val := .data "TweetFeatures" "TweetFeatures"
  [("text", .str t.text),
   ("media", .data "MediaFeature" "MediaFeature"
     [("has_media", .bool t.media), ("has_dmca_media", .bool t.dmcaMedia),
      ("geo_allow_list", .list (t.geoAllow.map .str)), ("geo_deny_list", .list (t.geoDeny.map .str))]),
   ("takedown_reasons", .list (t.takedowns.map takedownV)),
   ("nsfw", .data "NsfwFeature" "NsfwFeature" [("user", .bool t.nsfwUser), ("admin", .bool t.nsfwAdmin)]),
   ("is_nullcast", .bool t.nullcast), ("community_id", optV .int t.community),
   ("trusted_friends_list_id", optV .int t.trustedFriends), ("latest_edit_tweet_id", optV .int t.latestEdit),
   ("exclusive_conversation_author_id", optV .int t.exclusiveAuthor), ("article_id", optV .int t.article),
   ("narrowcast_place_id", optV .int t.narrowcast)]
def controlV (k : Control) : Val := .data "ConversationControlFeatures" "ConversationControlFeatures"
  [("control", .data "ConversationControl" "ConversationControl"
     [("arm", armV k.arm), ("conversation_tweet_author_id", .int k.rootAuthor),
      ("invited_user_ids", .list (k.invited.map .int)),
      ("allowed_country_codes", .list (k.allowedCodes.map .str))]),
   ("viewer_country", optV .str k.viewerCountry)]
def postV (p : Post) : Val := .data "PostEntity" "PostEntity"
  [("tweet_id", .int p.id), ("source_tweet_id", optV .int p.source), ("tweet_features", tweetV p.tweet),
   ("safety_labels", labelsV w p.labels), ("conversation_control", optV controlV p.control),
   ("community_moderation", .data "CommunityModeration" "CommunityModeration"
     [("is_hidden", .bool p.communityHidden), ("is_author_removed", .bool p.communityAuthorRemoved)]),
   ("viewer_is_community_moderator", optV .bool p.viewerIsModerator),
   ("viewer_is_removed_from_community", .bool p.viewerRemoved),
   ("article_lifecycle", optV lifecycleV p.lifecycle), ("article_has_media", .bool p.articleMedia),
   ("reacted_to_post_safety_labels", labelsV w p.reactedLabels),
   ("reacted_to_author_is_protected", .bool p.reactedAuthorProtected),
   ("conversation_root_author_blocks_viewer", .bool p.rootBlocksViewer)]

def placementV : Placement → Val
  | .Standalone => .data "Placement" "Placement::Standalone" []
  | .InnerQuoted o => .data "Placement" "Placement::InnerQuoted" [("outer", wrap "TweetId" (.int o))]
  | .RetweetSource => .data "Placement" "Placement::RetweetSource" []
def quoteV (q : Nat × Hydrators) : Val := .data "Quote" "Quote"
  [("link", .data "QuoteLink" "QuoteLink" [("quoting_author", .int q.1)]), ("pair_edges", edgesV q.2)]

/-- `RuleContext`. -/
def ctxV (c : Ctx) : Val := .data "RuleContext" "RuleContext"
  [("viewer", viewerFeaturesV w c.facts), ("author", authorV c.author), ("edges", edgesV c.edges),
   ("quote", optV quoteV c.quote), ("post", optV (postV w) c.post), ("failed", hydratorsV c.failed),
   ("placement", placementV c.placement), ("countries", countriesV c.facts)]

/-- `PostCandidate`: an author, the edges of the pair, a post, and the hydrators that failed. -/
def candidateV (c : Ctx) (p : Post) : Val := .data "PostCandidate" "PostCandidate"
  [("author", authorV c.author), ("edges", edgesV c.edges), ("post", postV w p), ("failed", hydratorsV c.failed)]

end GuardProof
