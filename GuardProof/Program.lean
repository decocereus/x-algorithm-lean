import GuardProof.Semantics
import GuardProof.SourceModels
import GuardProof.SourceRules
import GuardProof.SourceCompiled

/-!
# The program

`functions` and `constants` give each embedded item the name that the Rust code calls it by.
`G n` is the program with calls nested at most `n` deep. A theorem that holds for every large enough
`n` is about the program itself.
-/
namespace GuardProof
open Bridge (Rs)

/-- `#[derive(Default)]` of `SearchContext`: each field has the default of its type. That of
`SearchQueryScope` is the variant marked `#[default]`. The check pins both declarations. -/
def searchContextDefault : Rs :=
  .fn "default" .nil (.ty "SearchContext" .nil) (.blk (.cons (.struct "SearchContext"
    (.cons (.init "preferences" (.call (.var "SearchPreferences::default") .nil))
      (.cons (.init "query_scope" (.path "SearchQueryScope::Unspecified")) .nil)) .nil) .nil))

def functions : List (String × Rs) := [
  ("Hydrators::empty", Src.hydratorsEmpty.code), ("Hydrators::of", Src.hydratorsOf.code),
  ("Hydrators::with", Src.hydratorsWith.code), ("Hydrators::union", Src.hydratorsUnion.code),
  ("Hydrators::contains", Src.hydratorsContains.code), ("Hydrators::intersection", Src.hydratorsIntersection.code),
  ("Hydrators::is_empty", Src.hydratorsIsEmpty.code), ("EdgeSet::contains", Src.edgeSetContains.code),
  ("tweet_timestamp_ms", Src.tweetTimestampMs.code), ("AuthorLabelSet::has_label", Src.authorLabelSetHasLabel.code),
  ("AuthorLabelSet::is_empty", Src.authorLabelSetIsEmpty.code), ("LabelSet::slot", Src.labelSetSlot.code),
  ("LabelSet::contains", Src.labelSetContains.code), ("LabelSet::is_empty", Src.labelSetIsEmpty.code),
  ("SafetyLabelMap::is_empty", Src.safetyLabelMapIsEmpty.code), ("SafetyLabelMap::has_label", Src.safetyLabelMapHasLabel.code),
  ("allows_country", Src.allowsCountry.code), ("is_worldwide_code", Src.isWorldwideCode.code),
  ("legal_takedown_country", Src.legalTakedownCountry.code), ("local_laws_takedown_country", Src.localLawsTakedownCountry.code),
  ("TweetFeatures::has_media", Src.tweetFeaturesHasMedia.code), ("TweetFeatures::has_dmca_media", Src.tweetFeaturesHasDmcaMedia.code),
  ("TweetFeatures::is_superseded_edit", Src.tweetFeaturesIsSupersededEdit.code), ("TweetFeatures::legal_takedown_in", Src.tweetFeaturesLegalTakedownIn.code),
  ("TweetFeatures::local_laws_takedown_in", Src.tweetFeaturesLocalLawsTakedownIn.code), ("TweetFeatures::takedown_in", Src.tweetFeaturesTakedownIn.code),
  ("TweetFeatures::media_restricted_in", Src.tweetFeaturesMediaRestrictedIn.code), ("Viewer::user_id", Src.viewerUserId.code),
  ("RequestFacts::request_country", Src.requestFactsRequestCountry.code), ("RequestFacts::client_capability", Src.requestFactsClientCapability.code),
  ("RequestFacts::rule_switches", Src.requestFactsRuleSwitches.code), ("RequestFacts::search", Src.requestFactsSearch.code),
  ("ViewerProfile::is_underage", Src.viewerProfileIsUnderage.code), ("ViewerProfile::has_no_stated_age", Src.viewerProfileHasNoStatedAge.code),
  ("ClientSwitch::bit", Src.clientSwitchBit.code), ("ClientSwitchSet::contains", Src.clientSwitchSetContains.code),
  ("ClientCapability::has", Src.clientCapabilityHas.code), ("RuleSwitch::bit", Src.ruleSwitchBit.code),
  ("RuleSwitchSet::contains", Src.ruleSwitchSetContains.code), ("CountryListSet::contains", Src.countryListSetContains.code),
  ("RuleContext::for_post", Src.ruleContextForPost.code), ("RuleContext::for_post_author", Src.ruleContextForPostAuthor.code),
  ("RuleContext::narrow", Src.ruleContextNarrow.code), ("RuleContext::check", Src.ruleContextCheck.code),
  ("RuleContext::failed", Src.ruleContextFailed.code), ("RuleContext::request_facts", Src.ruleContextRequestFacts.code),
  ("RuleContext::viewer_id", Src.ruleContextViewerId.code), ("RuleContext::request_country", Src.ruleContextRequestCountry.code),
  ("RuleContext::client_capability", Src.ruleContextClientCapability.code), ("RuleContext::rule_switches", Src.ruleContextRuleSwitches.code),
  ("RuleContext::search", Src.ruleContextSearch.code), ("RuleContext::placement", Src.ruleContextPlacement.code),
  ("RuleContext::request_country_in", Src.ruleContextRequestCountryIn.code), ("RuleContext::account_or_request_country_in", Src.ruleContextAccountOrRequestCountryIn.code),
  ("RuleContext::author_id", Src.ruleContextAuthorId.code), ("RuleContext::quote", Src.ruleContextQuote.code),
  ("RuleContext::tweet_id", Src.ruleContextTweetId.code), ("RuleContext::author", Src.ruleContextAuthor.code),
  ("RuleContext::viewer", Src.ruleContextViewer.code), ("RuleContext::viewer_profile", Src.ruleContextViewerProfile.code),
  ("RuleContext::post", Src.ruleContextPost.code), ("RuleContext::post_for", Src.ruleContextPostFor.code),
  ("RuleContext::author_raw", Src.ruleContextAuthorRaw.code), ("RuleContext::post_raw", Src.ruleContextPostRaw.code),
  ("RuleContext::edges_raw", Src.ruleContextEdgesRaw.code), ("RuleContext::edge", Src.ruleContextEdge.code),
  ("RuleContext::pair_edge", Src.ruleContextPairEdge.code), ("ActionSpec::requirements", Src.actionSpecRequirements.code),
  ("ActionSpec::kind", Src.actionSpecKind.code), ("Truth::resolves_true", Src.truthResolvesTrue.code),
  ("Truth::and", Src.truthAnd.code), ("Truth::or", Src.truthOr.code),
  ("Truth::not", Src.truthNot.code), ("Audience::condition", Src.audienceCondition.code),
  ("Rule::requirements", Src.ruleRequirements.code), ("Rule::leaves", Src.ruleLeaves.code),
  ("RuleCond::leaf", Src.ruleCondLeaf.code), ("RuleCond::leaves", Src.ruleCondLeaves.code),
  ("UserLeaf::leaf", Src.userLeafLeaf.code), ("UserLeaf::requirements", Src.userLeafRequirements.code),
  ("UserLeaf::holds", Src.userLeafHolds.code), ("PostLeaf::leaf", Src.postLeafLeaf.code),
  ("PostLeaf::requirements", Src.postLeafRequirements.code), ("PostLeaf::holds", Src.postLeafHolds.code),
  ("Predicate::requirements", Src.predicateRequirements.code), ("truth_of", Src.truthOf.code),
  ("evaluate", Src.evaluate.code), ("group", Src.group.code),
  ("evaluate_rule", Src.evaluateRule.code), ("bit", Src.bit.code),
  ("RuleGuard::compile", Src.ruleGuardCompile.code), ("RuleGuard::rejects_labels", Src.ruleGuardRejectsLabels.code),
  ("GuardAcc::and", Src.guardAccAnd.code), ("GuardAcc::or", Src.guardAccOr.code),
  ("compile_cond", Src.compileCond.code), ("compile_leaf", Src.compileLeaf.code),
  ("flag", Src.flag.code), ("request_facts", Src.requestFacts.code),
  ("candidate_facts", Src.candidateFacts.code),
  ("SearchPreferences::default", Src.searchPreferencesDefault.code), ("SearchContext::default", searchContextDefault)
  ]

def constants : List (String × Rs) := [
  ("Hydrators::BLOCKED_BY_CONVERSATION_ROOT_AUTHOR", Src.hydratorsBlockedByConversationRootAuthor.code), ("REGIONS", Src.regions.code),
  ("WORLDWIDE_COUNTRY_CODE", Src.worldwideCountryCode.code), ("WORLDWIDE_COPYRIGHT_COUNTRY_CODE", Src.worldwideCopyrightCountryCode.code),
  ("ADULT_AGE_YEARS", Src.adultAgeYears.code), ("NON_AUTHORS", Src.nonAuthors.code),
  ("NON_FOLLOWERS", Src.nonFollowers.code), ("VIEWER_LOGGED_OUT", Src.viewerLoggedOut.code),
  ("VIEWER_UNDERAGE", Src.viewerUnderage.code), ("VIEWER_NO_STATED_AGE", Src.viewerNoStatedAge.code),
  ("VIEWER_ALLOWS_SENSITIVE", Src.viewerAllowsSensitive.code), ("VIEWER_AGE_VERIFIED", Src.viewerAgeVerified.code),
  ("VIEWER_READ_ONLY", Src.viewerReadOnly.code), ("VIEWER_IS_SUSPENDED", Src.viewerIsSuspended.code),
  ("VIEWER_IS_DEACTIVATED", Src.viewerIsDeactivated.code), ("VIEWER_HAS_UQF", Src.viewerHasUqf.code),
  ("VIEWER_MENTION_FOLLOWING", Src.viewerMentionFollowing.code), ("VIEWER_HAS_VERIFIED_BADGE", Src.viewerHasVerifiedBadge.code),
  ("CLIENT_MODERN_BLUR", Src.clientModernBlur.code), ("CLIENT_FOSNR_RULES", Src.clientFosnrRules.code),
  ("CLIENT_FOSNR_FALLBACK", Src.clientFosnrFallback.code), ("CLIENT_GORE_IGNORES_SETTINGS", Src.clientGoreIgnoresSettings.code),
  ("CLIENT_STALE_LIMITS", Src.clientStaleLimits.code), ("CLIENT_COMMUNITY_REMOVED_LIMITS", Src.clientCommunityRemovedLimits.code),
  ("VERIFY_BLUR_SUPPORTED", Src.verifyBlurSupported.code), ("VERIFY_BLUR_UNSUPPORTED", Src.verifyBlurUnsupported.code),
  ("VERIFY_BLUR_IOS", Src.verifyBlurIos.code), ("VERIFY_BLUR_ANDROID", Src.verifyBlurAndroid.code),
  ("COUNTRY_AGE_VERIFICATION", Src.countryAgeVerification.code), ("COUNTRY_TOMBSTONE", Src.countryTombstone.code),
  ("COUNTRY_LOCAL_REGS", Src.countryLocalRegs.code), ("COUNTRY_NSFW_GATING", Src.countryNsfwGating.code),
  ("SWITCH_GAMBLING", Src.switchGambling.code), ("VIEWER_HAS_NOTIF_FILTERS", Src.viewerHasNotifFilters.code),
  ("REQUEST_FACT_MASK", Src.requestFactMask.code), ("VIEWER_IS_AUTHOR", Src.viewerIsAuthor.code),
  ("VIEWER_FOLLOWS_AUTHOR", Src.viewerFollowsAuthor.code), ("VIEWER_BLOCKS_AUTHOR", Src.viewerBlocksAuthor.code),
  ("VIEWER_MUTES_AUTHOR", Src.viewerMutesAuthor.code), ("VIEWER_BLOCKED_BY_AUTHOR", Src.viewerBlockedByAuthor.code),
  ("AUTHOR_FOLLOWS_VIEWER", Src.authorFollowsViewer.code), ("AUTHOR_SUSPENDED", Src.authorSuspended.code),
  ("AUTHOR_DEACTIVATED", Src.authorDeactivated.code), ("AUTHOR_ERASED", Src.authorErased.code),
  ("AUTHOR_OFFBOARDED", Src.authorOffboarded.code), ("AUTHOR_PROTECTED", Src.authorProtected.code),
  ("AUTHOR_NSFW_USER", Src.authorNsfwUser.code), ("AUTHOR_NSFW_ADMIN", Src.authorNsfwAdmin.code),
  ("AUTHOR_HAS_ANY_LABEL", Src.authorHasAnyLabel.code), ("AUTHOR_HAS_ANY_LABEL_OR_NSFW", Src.authorHasAnyLabelOrNsfw.code),
  ("POST_HAS_ANY_LABEL", Src.postHasAnyLabel.code), ("POST_HAS_MEDIA", Src.postHasMedia.code),
  ("POST_NSFW_USER", Src.postNsfwUser.code), ("POST_NSFW_ADMIN", Src.postNsfwAdmin.code),
  ("ANY_NSFW_FLAG", Src.anyNsfwFlag.code), ("POST_HAS_NSFW_LABEL_OR_FLAG", Src.postHasNsfwLabelOrFlag.code),
  ("POST_IS_RETWEET", Src.postIsRetweet.code), ("POST_IS_COMMUNITY", Src.postIsCommunity.code),
  ("POST_HAS_EXCLUSIVE", Src.postHasExclusive.code), ("POST_IS_TRUSTED_FRIENDS", Src.postIsTrustedFriends.code),
  ("POST_HAS_ARTICLE", Src.postHasArticle.code), ("POST_HAS_NARROWCAST", Src.postHasNarrowcast.code),
  ("POST_HAS_CONVO_CONTROL", Src.postHasConvoControl.code), ("POST_IS_SUPERSEDED_EDIT", Src.postIsSupersededEdit.code),
  ("POST_HAS_TAKEDOWN", Src.postHasTakedown.code), ("POST_HAS_DMCA_MEDIA", Src.postHasDmcaMedia.code),
  ("POST_HAS_GEO_MEDIA", Src.postHasGeoMedia.code), ("POST_IS_NULLCAST", Src.postIsNullcast.code),
  ("POST_HAS_REACTED_TO_LABEL", Src.postHasReactedToLabel.code), ("POST_REACTED_TO_PROTECTED", Src.postReactedToProtected.code),
  ("POST_ROOT_BLOCKS_VIEWER", Src.postRootBlocksViewer.code), ("IS_QUOTED_INNER", Src.isQuotedInner.code),
  ("POST_FACT_MASK", Src.postFactMask.code), ("GuardAcc::TAUTOLOGY", Src.guardAccTautology.code),
  ("GuardAcc::UNSATISFIABLE", Src.guardAccUnsatisfiable.code)]

/-- The enums among the embedded items. -/
def enums : List (String × Rs) := [
  ("Hydrator", Src.enumHydrator.code), ("AuthorLabel", Src.enumAuthorLabel.code),
  ("ViewerAge", Src.enumViewerAge.code), ("VerifyBlurSupport", Src.enumVerifyBlurSupport.code),
  ("ClientSwitch", Src.enumClientSwitch.code), ("RuleSwitch", Src.enumRuleSwitch.code),
  ("CountryList", Src.enumCountryList.code), ("ActionKind", Src.enumActionKind.code),
  ("ActionSpec", Src.enumActionSpec.code), ("Truth", Src.enumTruth.code),
  ("RuleCond", Src.enumRuleCond.code), ("Audience", Src.enumAudience.code),
  ("Predicate", Src.enumPredicate.code), ("UserLeaf", Src.enumUserLeaf.code),
  ("PostLeaf", Src.enumPostLeaf.code)]

/-- The enums that the embedded items name but do not declare, with their variants. The check compares
`TakedownReason` with nothing, since its crate is not published, and the others with their files.
`ConversationControlArm` is not published either, and no embedded item names a variant of it. -/
def foreign : List (String × List String) := [
  ("Viewer", ["LoggedIn", "LoggedOut"]), ("Placement", ["Standalone", "InnerQuoted", "RetweetSource"]),
  ("ArticleLifecycle", ["Published", "SoftDeleted", "Draft"]),
  ("TakedownReason", ["LegalRequest", "UnspecifiedReason", "Dmca", "BystanderReport", "HatefulImagery",
    "SensitiveImagery", "Unknown"]),
  ("SearchQueryScope", ["Unspecified", "FromAuthor"])]
/-- The structs whose values the program builds. -/
def structs : List String := ["Hydrators", "RuleContext", "GuardAcc", "RuleGuard", "SearchPreferences", "SearchContext"]

def variantsOf : Rs → List String
  | .structDecl _ vs => names vs
  | _ => []
where names : Rs → List String
  | .cons (.path v) t => v :: names t
  | _ => []

/-- The variants of each enum in order. `enumVariants_eq` compares them with the text. -/
def enumVariants : List (String × List String) := [
  ("Hydrator", ["PureCore", "Tweet", "ConversationControl", "TweetSafetyLabels", "ViewerAccount", "ViewerExtendedProfile", "ViewerSafety", "ViewerLabels", "AuthorSafety", "AuthorLabels", "Blocks", "Mutes", "Follows", "MuteRetweets", "BlockedByAuthor", "BlockedByReplyRoot", "SuperFollowsExclusive", "RootFollowsViewer", "RootFollowsViewerSecondDegree", "SuperFollowsRoot", "ViewerFollowsRoot", "BlockedByConversationRoot", "ConversationRootPost", "BlockedByConversationRootPost", "ViewerCountry", "CommunityModeration", "CommunityModerator", "CommunityViewerRemoved", "ArticleLifecycle", "ArticleMedia", "TrustedFriends", "OutsideNarrowcastPlace", "QuotedTweet", "AuthorBlocksOuterAuthor", "OuterAuthorFollowsAuthor", "ReactedToPostSafetyLabels", "ReactedToAuthorSafety", "ViewerNotificationFilters", "ViewerMutedKeywords", "AuthorProfile", "AuthorFollowsViewer", "AuthorConfirmedEmail", "AuthorVerifiedPhone", "TweetState"]),
  ("AuthorLabel", ["NsfwHighRecall", "NsfwHighPrecision", "NsfwNearPerfect", "NsfwAvatarImage", "NsfwBannerImage", "SpamHighRecall", "AbusiveHighRecall", "Compromised", "ReadOnly", "ImpersonationHighPrecision", "DoNotAmplify", "NotGraduated", "AgathaSpamTopUser", "EngagementSpammer", "BlinkWorst", "DownrankSpamReply", "SearchBlacklist", "NsfwText", "EgregiousNsfw", "SpammyUserModelHighPrecision", "DelayedRemediation"]),
  ("ViewerAge", ["Known", "NotStated", "Unknown"]),
  ("VerifyBlurSupport", ["Unsupported", "IosNeedsUpdate", "AndroidNeedsUpdate", "Supported"]),
  ("ClientSwitch", ["ModernBlur", "StaleTweetLimits", "CommunityViewerRemovedLimits", "GoreBlurIgnoresSettings", "FosnrRules", "FosnrFallbackDrops"]),
  ("RuleSwitch", ["RegulatedGoodsGambling"]),
  ("CountryList", ["NsfwGating", "AgeVerification", "Tombstone", "LocalRegulations"]),
  ("ActionKind", ["Appealable", "Drop", "Tombstone", "LabelInterstitial", "MediaRestriction", "SoftIntervention", "LimitedEngagement"]),
  ("ActionSpec", ["Drop", "Tombstone", "MediaRestriction", "SoftIntervention", "LimitedEngagement", "Appealable", "LabelInterstitial"]),
  ("Truth", ["True", "False", "Unknown"]),
  ("RuleCond", ["Leaf", "All", "Any", "Not", "Named"]),
  ("Audience", ["Everyone", "NonAuthors", "NonFollowers", "OnlyAuthor"]),
  ("Predicate", ["User", "Post"]),
  ("UserLeaf", ["ViewerLoggedOut", "IsQuotedInnerTweet", "IsSourceTweet", "RequestCountryIn", "RequestCountryIs", "ClientVerifyBlurSupportIs", "ClientHas", "RuleSwitchEnabled", "ViewerOptInSafeSearch", "ViewerOptInHideBlockedAndMuted", "SearchQueryScopedToAuthor", "ViewerUnderage", "ViewerNoStatedAge", "ViewerAllowsSensitiveMedia", "ViewerAccountOrRequestCountryIn", "ViewerHasVerifiedBadge", "ViewerReadOnly", "ViewerIsSuspended", "ViewerIsDeactivated", "ViewerHasUqfEnabled", "ViewerMentionFilterIsFollowing", "ViewerHasBlinkLabel", "ViewerFiltersNoConfirmedEmail", "ViewerFiltersNoConfirmedPhone", "ViewerFiltersDefaultProfileImage", "ViewerFiltersNewUsers", "ViewerFiltersNotFollowedBy", "ViewerIsAuthor", "IsSelfQuote", "AuthorIsSuspended", "AuthorIsDeactivated", "AuthorIsErased", "AuthorIsOffboarded", "AuthorIsProtected", "AuthorIsNsfwUser", "AuthorIsNsfwAdmin", "AuthorHasLabel", "AuthorHasDefaultProfileImage", "AuthorIsNewAccount", "AuthorHasConfirmedEmail", "AuthorHasVerifiedPhone", "ViewerFollowsAuthor", "ViewerBlocksAuthor", "ViewerMutesAuthor", "ViewerIsBlockedByAuthor", "AuthorFollowsViewer", "AuthorBlocksOuterAuthor", "OuterAuthorFollowsAuthor"]),
  ("PostLeaf", ["TweetCreatedAfter", "TweetIsRetweet", "TweetHasLabel", "TweetNsfwUserFlag", "TweetNsfwAdminFlag", "TweetHasDmcaMedia", "TweetLegalTakedownInRequestCountry", "TweetLocalLawsTakedownInRequestCountry", "TweetMediaGeoRestrictedInRequestCountry", "TweetIsNullcast", "TweetIsCommunityTweet", "TweetHasExclusiveContent", "TweetIsTrustedFriendsTweet", "TweetHasArticle", "TweetHasNarrowcastPlace", "ViewerIsConversationAuthor", "TweetHasConversationControl", "ViewerIsConversationRootAuthor", "ViewerIsInvitedToConversation", "TweetCommunityTweetIsHidden", "TweetCommunityTweetAuthorIsRemoved", "ViewerIsCommunityModerator", "ViewerIsRemovedFromCommunity", "TweetArticleIsPublished", "ReactedToPostHasLabel", "ReactedToAuthorIsProtected", "TweetHasMedia", "TweetIsSupersededEdit", "ViewerAgeVerified", "ViewerSuperFollowsAuthor", "ViewerIsInConversationRootAuthorNetwork", "ViewerIsBlockedByConversationRootAuthor", "ViewerHasMatchingMutedKeyword", "ViewerHasMatchingMutedKeywordExcludingFollowed", "ViewerIsInAllowedCountry", "ViewerMutesRetweetsFromAuthor", "ViewerIsFollowedByConversationRootAuthor", "ViewerFollowsConversationRootAuthor", "ViewerSuperFollowsConversationRootAuthor", "ViewerIsTrustedFriendsListMemberOrOwner", "ViewerIsOutsideNarrowcastPlace"])]
kernel_eq enumVariants_eq : enums.map (fun e => (e.1, variantsOf e.2)) = enumVariants

/-- Every variant by its full name: its enum, that name and its position. The short names in the last line
are those that `rule.rs` imports. -/
def allCtors : List (String × String × String × Nat) :=
  (enumVariants ++ foreign).flatMap (fun e => (e.2.zipIdx.map fun v => (e.1 ++ "::" ++ v.1, e.1, e.1 ++ "::" ++ v.1, v.2))) ++
  structs.map (fun t => (t, t, t, 0)) ++
  [("ViewerIsAuthor", "UserLeaf", "UserLeaf::ViewerIsAuthor", 0),
   ("ViewerFollowsAuthor", "UserLeaf", "UserLeaf::ViewerFollowsAuthor", 0)]

literal ctors := allCtors

/-- Functions of the standard library, and the muted keyword matcher, which tokenizes a text with an
unpublished crate and is a supplied test of the text here. A `Result` is an `Option`. -/
def library (f : String) (vs : List Val) : Option Val :=
  match vs with
  | [] => if f = "Vec::new" then some (.list []) else none
  | [.i32 k] => if f = "u32::try_from" then some (.opt (if 0 ≤ k ∧ k < 2 ^ 32 then some (.int k.toNat) else none))
      else none
  | [.int n] => if f = "usize::try_from" then some (.opt (if n < 2 ^ 64 then some (.int n) else none))
      else none
  | [.data _ _ fs, .str t] =>
    if f = "NotificationMutedKeywords::mutes_from_anyone" then match assoc "from_anyone" fs with
      | some (.pred p) => some (.bool (p t))
      | _ => none
    else if f = "NotificationMutedKeywords::mutes_excluding_followed" then
      match assoc "excluding_followed" fs with
      | some (.pred p) => some (.bool (p t))
      | _ => none
    else none
  | _ => none

/-- One more level of calls. -/
def link (S : Sem) : Sem where
  call f vs := match assoc f functions with
    | some r => runFn S r vs
    | none => library f vs
  out f vs := (assoc f functions).bind (runOut S · vs)
  const c := (assoc c constants).bind fun r => (constOf S r).map (·.2)
  ctor c := assoc c ctors

def G : Nat → Sem
  | 0 => ⟨fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none⟩
  | n + 1 => link (G n)

end GuardProof
