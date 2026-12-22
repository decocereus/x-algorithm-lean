/-!
A model of the public visibility filter that ranking calls, at
xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122.

It covers `visibility-filtering/`, `visibility-filtering-client/` and `takedowns/`: the rules of all
14 levels, conditions over failed lookups, the fold to one verdict, retweets and quotes, what the
service sends, limited actions, and what the client gives to ranking.

The blocks marked GENERATED are printed from the Rust source by `checks/Visibility.py`. The rest is
written by hand from the cited lines. The theorems are about these definitions. They do not prove
that the Rust or Scala code behaves this way. `checks/Visibility.py` runs the original Rust and
these definitions on the same random inputs, and `notes/Visibility.md` lists what is not covered.
Paths without a directory of their own are under `visibility-filtering/`.
-/

namespace Visibility

set_option maxHeartbeats 400000

-- BEGIN GENERATED names
/-- `hydration/hydrator.rs`, in discriminant order. -/
inductive Hydrator | PureCore | Tweet | ConversationControl | TweetSafetyLabels | ViewerAccount
  | ViewerExtendedProfile | ViewerSafety | ViewerLabels | AuthorSafety | AuthorLabels | Blocks
  | Mutes | Follows | MuteRetweets | BlockedByAuthor | BlockedByReplyRoot | SuperFollowsExclusive
  | RootFollowsViewer | RootFollowsViewerSecondDegree | SuperFollowsRoot | ViewerFollowsRoot
  | BlockedByConversationRoot | ConversationRootPost | BlockedByConversationRootPost
  | ViewerCountry | CommunityModeration | CommunityModerator | CommunityViewerRemoved
  | ArticleLifecycle | ArticleMedia | TrustedFriends | OutsideNarrowcastPlace | QuotedTweet
  | AuthorBlocksOuterAuthor | OuterAuthorFollowsAuthor | ReactedToPostSafetyLabels
  | ReactedToAuthorSafety | ViewerNotificationFilters | ViewerMutedKeywords | AuthorProfile
  | AuthorFollowsViewer | AuthorConfirmedEmail | AuthorVerifiedPhone | TweetState
  deriving DecidableEq, Repr

/-- `rules/rule_spec.rs`. -/
inductive RuleId | FilterAll | SuspendedAuthor | DeactivatedAuthor | ErasedAuthor
  | OffboardedAuthor | ProtectedAuthor | ViewerBlocksAuthor | ViewerMutesAuthor
  | ViewerMutesRetweets | QuotedViewerMutesAuthorNotFollowing | QuotedAuthorBlocksQuotingAuthor
  | ProtectedQuotedAuthor | DeactivatedViewer | SuspendedViewer | NoConfirmedEmail
  | NoConfirmedPhone | NoDefaultProfileImage | NoNewUsers | NoNotFollowedBy | OnlyPeopleIFollow
  | OnlyPeopleIFollowOutsideCommunity | MutedKeyword | Pdna | Bounce | BounceQuoted | Spam
  | ForEmergencyUseOnly | PublicInterest | FosnrHatefulConduct | FosnrViolentSpeech | FosnrAbuse
  | FosnrCivicIntegrity | FosnrAbuseInsults | FosnrAbuseInsultsNonFollower
  | FosnrAbuseInsultsFollower | FosnrAuthor | FosnrFallback | NullcastedTweet | StaleTweet
  | LegalTakedown | LocalLawsTakedown | RegulatedGoodsGambling | ArticleTweetContent
  | ProtectedCommunityTweet | HiddenCommunityTweet | AuthorRemovedCommunityTweet
  | SensitiveViewerLoggedOut | SensitiveViewerUnderage | SensitiveViewerNoStatedAge
  | NsfwSensitiveViewerTweet | NsfwSensitiveViewerUser | ExclusiveTweet | AllExclusiveTweets
  | AuthorBlocksViewerExclusiveContent | CreatorTweetNsfw | TrustedFriendsTweet
  | AllTrustedFriendsTweets | NsfwHighPrecision | GoreAndViolenceHighPrecision
  | GoreAndViolenceIgnoringSettings | NsfwCardImage | NsfwAdmin | NsfwUser | NsfwAccount
  | OriginalTweetAdultMediaPropagation | OriginalTweetGoreMediaPropagation
  | ProtectedOriginalAuthor | DmcaMedia | GeoRestrictedMedia | NsfwUserAuthor | NsfwAdminAuthor
  | NsfwUserTweetFlag | NsfwAdminTweetFlag | NsfwHighRecall | DoNotAmplify | MaliciousUrl
  | SpamHighRecall | BrazilElectionLegal | LowQuality | DuplicateContent | SmyteSpamTweet
  | DuplicateMentionUqf | AbusiveUqf | UntrustedUrlUqf | DownrankSpamReplyUqf | SpamHighRecallOon
  | RiskyHighVizReplyOon | NsfwHighRecallUserLabel | NsfwHighPrecisionUserLabel
  | NsfwAvatarImageUserLabel | NsfwBannerImageUserLabel | NsfwNearPerfectUserLabel
  | SpamHighRecallUserLabel | CompromisedUserLabel | ReadOnlyUserLabel
  | ImpersonationHighPrecisionUserLabel | AbusiveHighRecallUserLabel | DoNotAmplifyUserLabel
  | NotGraduatedUserLabel | AgathaSpamTopUserUserLabel | EngagementSpammerUserLabel
  | BlinkWorstUserLabel | DownrankSpamReplyUserLabel | SearchBlacklistUserLabel
  | DelayedRemediationUserLabel | EgregiousNsfwUserLabel | SpammyUserModelHighPrecisionUserLabel
  | SearchViewerBlocksAuthor | SearchViewerMutesAuthor | SafeSearchNsfwAdminAuthor
  | SafeSearchNsfwUserAuthor | SafeSearchNsfwHighPrecisionUserLabel
  | SafeSearchNsfwHighRecallUserLabel | SafeSearchNsfwAvatarUserLabel
  | SafeSearchNsfwBannerUserLabel | SafeSearchNsfwTextUserLabel
  | SafeSearchAbusiveHighRecallUserLabel | SafeSearchNotGraduatedUserLabel
  | SafeSearchDownrankSpamReplyUserLabel | RiskyHighVizReply | CopypastaSpamAllViewers
  | CopypastaSpamNonFollower | SearchBlacklistTweet | SearchBlacklistHighRecallTweet
  | SafeSearchNsfwAdminTweetFlag | SafeSearchNsfwUserTweetFlag | SafeSearchNsfwHighPrecision
  | SafeSearchNsfwHighRecall | SafeSearchNsfwText | SafeSearchNsfwTextHighPrecision
  | SafeSearchNsfwVideo | SafeSearchNsfwCardImage | SafeSearchNsfwReportedHeuristics
  | SafeSearchGoreAndViolenceHighPrecision | SafeSearchGoreAndViolenceReportedHeuristics
  | SafeSearchGoreAndViolenceTopicHighRecall | SafeSearchGoreAndViolence | SafeSearchAbusive
  | SafeSearchBystanderAbusive | SafeSearchDownrankSpamReply | SafeSearchUntrustedUrl
  | BlockedViewer | LimitRepliesByInvitation | LimitRepliesCommunity | LimitRepliesFollowers
  | LimitRepliesSubscribers | LimitRepliesVerified | LimitRepliesMyNetwork | LimitRepliesCo
  | CommunityTweetViewerRemoved | DynamicProductAd | LocalTweet | ReadOnlyViewer | NotFound
  | LookupFailed
  deriving DecidableEq, Repr

/-- Post safety labels named by the rules. The Rust type is an open `i32`. -/
inductive Label | ABUSIVE | BOUNCE | BRAZIL_ELECTION_LEGAL | BYSTANDER_ABUSIVE | COPYPASTA_SPAM
  | DOWNRANK_SPAM_REPLY | DO_NOT_AMPLIFY | DUPLICATE_CONTENT | DUPLICATE_MENTION
  | DYNAMIC_PRODUCT_AD | FOR_EMERGENCY_USE_ONLY | FOSNR_ABUSE | FOSNR_ABUSE_INSULTS
  | FOSNR_APPEAL_SUBMITTED | FOSNR_CIVIC_INTEGRITY | FOSNR_HATEFUL_CONDUCT | FOSNR_VIOLENT_SPEECH
  | GORE_AND_VIOLENCE | GORE_AND_VIOLENCE_HIGH_PRECISION | GORE_AND_VIOLENCE_REPORTED_HEURISTICS
  | GORE_AND_VIOLENCE_TOPIC_HIGH_RECALL | IPI_DEVELOPMENT_ONLY | LOW_QUALITY | MALICIOUS_URL
  | MISINFO_CIVIC | MISINFO_CRISIS | MISINFO_GENERIC | MISINFO_MEDICAL | NSFW_CARD_IMAGE
  | NSFW_HIGH_PRECISION | NSFW_HIGH_RECALL | NSFW_REPORTED_HEURISTICS | NSFW_TEXT
  | NSFW_TEXT_HIGH_PRECISION | NSFW_VIDEO | PDNA | REGULATED_GOODS_GAMBLING | RISKY_HIGH_VIZ_REPLY
  | SEARCH_BLACKLIST | SEARCH_BLACKLIST_HIGH_RECALL | SMYTE_SPAM_TWEET | SPAM | SPAM_HIGH_RECALL
  | UNTRUSTED_URL
  | other (code : Int)
  deriving DecidableEq, Repr

/-- `models/author.rs`. -/
inductive AuthorLabel | NsfwHighRecall | NsfwHighPrecision | NsfwNearPerfect | NsfwAvatarImage
  | NsfwBannerImage | SpamHighRecall | AbusiveHighRecall | Compromised | ReadOnly
  | ImpersonationHighPrecision | DoNotAmplify | NotGraduated | AgathaSpamTopUser
  | EngagementSpammer | BlinkWorst | DownrankSpamReply | SearchBlacklist | NsfwText
  | EgregiousNsfw | SpammyUserModelHighPrecision | DelayedRemediation
  deriving DecidableEq, Repr

/-- `params.rs`. -/
inductive CountryList | NsfwGating | AgeVerification | Tombstone | LocalRegulations
  deriving DecidableEq, Repr

/-- `models/viewer.rs`, in search order. -/
inductive VerifyBlurSupport | Unsupported | IosNeedsUpdate | AndroidNeedsUpdate | Supported
  deriving DecidableEq, Repr

/-- `models/viewer.rs`. -/
inductive ClientSwitch | ModernBlur | StaleTweetLimits | CommunityViewerRemovedLimits
  | GoreBlurIgnoresSettings | FosnrRules | FosnrFallbackDrops
  deriving DecidableEq, Repr

/-- `models/viewer.rs`. The test-only variant is absent. -/
inductive RuleSwitch | RegulatedGoodsGambling
  deriving DecidableEq, Repr

/-- The conversation control arms the rules name. -/
inductive ControlArm | ByInvitation | Co | Community | Followers | MyNetwork | Subscribers
  | Verified
  | otherArm
  deriving DecidableEq, Repr

/-- `rules/rule_spec/predicates.rs`. -/
inductive UserLeaf | ViewerLoggedOut | IsQuotedInnerTweet | IsSourceTweet
  | RequestCountryIn (x : CountryList) | RequestCountryIs (x : String)
  | ClientVerifyBlurSupportIs (x : VerifyBlurSupport) | ClientHas (x : ClientSwitch)
  | RuleSwitchEnabled (x : RuleSwitch) | ViewerOptInSafeSearch | ViewerOptInHideBlockedAndMuted
  | SearchQueryScopedToAuthor | ViewerUnderage | ViewerNoStatedAge | ViewerAllowsSensitiveMedia
  | ViewerAccountOrRequestCountryIn (x : CountryList) | ViewerHasVerifiedBadge | ViewerReadOnly
  | ViewerIsSuspended | ViewerIsDeactivated | ViewerHasUqfEnabled | ViewerMentionFilterIsFollowing
  | ViewerHasBlinkLabel | ViewerFiltersNoConfirmedEmail | ViewerFiltersNoConfirmedPhone
  | ViewerFiltersDefaultProfileImage | ViewerFiltersNewUsers | ViewerFiltersNotFollowedBy
  | ViewerIsAuthor | IsSelfQuote | AuthorIsSuspended | AuthorIsDeactivated | AuthorIsErased
  | AuthorIsOffboarded | AuthorIsProtected | AuthorIsNsfwUser | AuthorIsNsfwAdmin
  | AuthorHasLabel (x : AuthorLabel) | AuthorHasDefaultProfileImage | AuthorIsNewAccount
  | AuthorHasConfirmedEmail | AuthorHasVerifiedPhone | ViewerFollowsAuthor | ViewerBlocksAuthor
  | ViewerMutesAuthor | ViewerIsBlockedByAuthor | AuthorFollowsViewer | AuthorBlocksOuterAuthor
  | OuterAuthorFollowsAuthor
  deriving DecidableEq, Repr

/-- `rules/rule_spec/predicates.rs`. -/
inductive PostLeaf | TweetCreatedAfter (x : Nat) | TweetIsRetweet | TweetHasLabel (x : Label)
  | TweetNsfwUserFlag | TweetNsfwAdminFlag | TweetHasDmcaMedia
  | TweetLegalTakedownInRequestCountry | TweetLocalLawsTakedownInRequestCountry
  | TweetMediaGeoRestrictedInRequestCountry | TweetIsNullcast | TweetIsCommunityTweet
  | TweetHasExclusiveContent | TweetIsTrustedFriendsTweet | TweetHasArticle
  | TweetHasNarrowcastPlace | ViewerIsConversationAuthor
  | TweetHasConversationControl (x : ControlArm) | ViewerIsConversationRootAuthor
  | ViewerIsInvitedToConversation | TweetCommunityTweetIsHidden
  | TweetCommunityTweetAuthorIsRemoved | ViewerIsCommunityModerator | ViewerIsRemovedFromCommunity
  | TweetArticleIsPublished | ReactedToPostHasLabel (x : Label) | ReactedToAuthorIsProtected
  | TweetHasMedia | TweetIsSupersededEdit | ViewerAgeVerified | ViewerSuperFollowsAuthor
  | ViewerIsInConversationRootAuthorNetwork | ViewerIsBlockedByConversationRootAuthor
  | ViewerHasMatchingMutedKeyword | ViewerHasMatchingMutedKeywordExcludingFollowed
  | ViewerIsInAllowedCountry | ViewerMutesRetweetsFromAuthor
  | ViewerIsFollowedByConversationRootAuthor | ViewerFollowsConversationRootAuthor
  | ViewerSuperFollowsConversationRootAuthor | ViewerIsTrustedFriendsListMemberOrOwner
  | ViewerIsOutsideNarrowcastPlace
  deriving DecidableEq, Repr

/-- `rules/rule_spec.rs`. -/
inductive DropAs | UnspecifiedReason | PossiblyUndesirable | ContainNsfwMedia
  | AuthorAccountIsInactive | AuthorIsSuspended | AuthorIsDeactivated | AuthorIsProtected
  | AuthorBlockViewer | ViewerBlocksAuthor | ViewerMutesAuthor | TweetIsBounced | TweetIsNullcast
  | ExclusiveTweet | NsfwHighPrecisionSafetyResult | NsfwViewerLoggedOut | NsfwViewerIsUnderage
  | NsfwViewerHasNoStatedAge | LocalLawsWithheld | TrustedFriendsTweet
  deriving DecidableEq, Repr

/-- `models/verdict.rs`. -/
inductive TombstoneReason | Bounced | SensitiveViewerAgeVerification | UpdateAppIos
  | UpdateAppAndroid | LocalRegulations
  deriving DecidableEq, Repr

/-- `models/verdict.rs`. -/
inductive LimitReason | NonCompliant | ConversationControl | ReadonlyViewer | BlockedViewer
  | RootAuthorBlockedViewer | StaleTweet | CommunityTweetHidden | CommunityTweetMemberRemoved
  | CommunityTweetCommunityNotFound | CommunityTweetCommunityDeleted
  | CommunityTweetCommunitySuspended | CommunityTweetViewerRemoved | DynamicProductAd | LocalTweet
  deriving DecidableEq, Repr

/-- `PUBLIC_INTEREST_REASONS`, in search order. -/
inductive PublicReason | EPISODIC | ABUSE_EPISODIC_ENCOURAGE_SELF_HARM
  | ABUSE_EPISODIC_HATEFUL_CONDUCT | ABUSE_GLORIFICATION_OF_VIOLENCE | ABUSE_GRATUITOUS_GORE
  | ABUSE_MOB_HARASSMENT | ABUSE_MOMENT_OF_DEATH_OR_DECEASED_USER | ABUSE_PRIVATE_INFORMATION
  | ABUSE_RIGHT_TO_PRIVACY | ABUSE_THREAT_TO_EXPOSE | ABUSE_VIOLENT_SEXUAL_CONDUCT
  | ABUSE_VIOLENT_THREAT_HATEFUL_CONDUCT | ABUSE_VIOLENT_THREAT_OR_BOUNTY | ONE_OFF
  | VOTING_MISINFORMATION | HACKED_MATERIALS | SCAMS | PLATFORM_MANIPULATION | MISINFO_CIVIC
  | MISINFO_CRISIS | MISINFO_GENERIC | MISINFO_MEDICAL | DEVELOPMENT_ONLY_PUBLIC_INTEREST
  | NSFW_HIGH_PRECISION | GORE_AND_VIOLENCE_HIGH_PRECISION | FOSNR_SYNTHETIC_AND_MANIPULATED_MEDIA
  | FOSNR_CIVIC_INTEGRITY | FOSNR_ABUSE | FOSNR_HATEFUL_CONDUCT | FOSNR_VIOLENT_SPEECH
  deriving DecidableEq, Repr

/-- `rules/safety_level.rs`. -/
inductive SafetyLevel | FilterAll | TimelineHome | TimelineHomeRecommendations
  | TimelineHomeHydration | TimelineHomePromotedHydration | DesTweetDetail
  | ImmersiveExpandedRecommendations | QuotedTweetRules | NotificationsFollow
  | NotificationsWriterV2 | SearchTop | SearchLatest | SearchPhoto | SearchVideo
  deriving DecidableEq, Repr

/-- `rules/safety_level.rs`. -/
inductive RerenderReason | AuthorDeactivated | AuthorInactive | AuthorSuspended
  | AuthorBlocksViewer | AuthorProtected | Unspecified
  deriving DecidableEq, Repr

/-- `rules/action_kind.rs`. -/
inductive Bucket | Withholding | Media | Engagement
  deriving DecidableEq, Repr

/-- `rules/action_kind.rs`. -/
inductive ActionKind | Appealable | Drop | Tombstone | LabelInterstitial | MediaRestriction
  | SoftIntervention | LimitedEngagement
  deriving DecidableEq, Repr

def ActionKind.severity : ActionKind → Nat
  | .Appealable => 18 | .Drop => 17 | .Tombstone => 16 | .LabelInterstitial => 11
  | .MediaRestriction => 10 | .SoftIntervention => 8 | .LimitedEngagement => 6

/-- Nodes whose declared stake is in the best-effort tier. -/
def Hydrator.bestEffort : List Hydrator :=
  [.ConversationControl, .Follows, .BlockedByAuthor, .BlockedByReplyRoot, .RootFollowsViewer,
   .RootFollowsViewerSecondDegree, .SuperFollowsRoot, .ViewerFollowsRoot,
   .BlockedByConversationRoot, .ConversationRootPost, .BlockedByConversationRootPost,
   .ViewerCountry, .CommunityViewerRemoved, .OutsideNarrowcastPlace, .QuotedTweet,
   .OuterAuthorFollowsAuthor, .ReactedToPostSafetyLabels, .ReactedToAuthorSafety, .TweetState]

/-- The other tier, which makes an evaluation partial when it fails. -/
def Hydrator.mustHave : List Hydrator :=
  [.PureCore, .Tweet, .TweetSafetyLabels, .ViewerAccount, .ViewerExtendedProfile, .ViewerSafety,
   .ViewerLabels, .AuthorSafety, .AuthorLabels, .Blocks, .Mutes, .MuteRetweets,
   .SuperFollowsExclusive, .CommunityModeration, .CommunityModerator, .ArticleLifecycle,
   .ArticleMedia, .TrustedFriends, .AuthorBlocksOuterAuthor, .ViewerNotificationFilters,
   .ViewerMutedKeywords, .AuthorProfile, .AuthorFollowsViewer, .AuthorConfirmedEmail,
   .AuthorVerifiedPhone]

/-- Nodes that need a logged-in viewer. -/
def Hydrator.needsViewer : List Hydrator :=
  [.ConversationControl, .ViewerAccount, .ViewerExtendedProfile, .ViewerSafety, .ViewerLabels,
   .Blocks, .Mutes, .Follows, .MuteRetweets, .BlockedByAuthor, .BlockedByReplyRoot,
   .SuperFollowsExclusive, .RootFollowsViewer, .RootFollowsViewerSecondDegree, .SuperFollowsRoot,
   .ViewerFollowsRoot, .BlockedByConversationRoot, .ConversationRootPost,
   .BlockedByConversationRootPost, .ViewerCountry, .CommunityModerator, .CommunityViewerRemoved,
   .TrustedFriends, .OutsideNarrowcastPlace, .ViewerNotificationFilters, .ViewerMutedKeywords,
   .AuthorFollowsViewer]

def UserLeaf.requirements : UserLeaf → List Hydrator
  | .ViewerLoggedOut => []
  | .IsQuotedInnerTweet => []
  | .IsSourceTweet => []
  | .RequestCountryIn _ => []
  | .RequestCountryIs _ => []
  | .ClientVerifyBlurSupportIs _ => []
  | .ClientHas _ => []
  | .RuleSwitchEnabled _ => []
  | .ViewerOptInSafeSearch => []
  | .ViewerOptInHideBlockedAndMuted => []
  | .SearchQueryScopedToAuthor => []
  | .ViewerIsAuthor => []
  | .IsSelfQuote => []
  | .ViewerUnderage => [.ViewerExtendedProfile]
  | .ViewerNoStatedAge => [.ViewerExtendedProfile]
  | .ViewerAllowsSensitiveMedia => [.ViewerAccount]
  | .ViewerAccountOrRequestCountryIn _ => [.ViewerAccount]
  | .ViewerMentionFilterIsFollowing => [.ViewerAccount]
  | .ViewerHasVerifiedBadge => [.ViewerSafety]
  | .ViewerReadOnly => [.ViewerSafety]
  | .ViewerIsSuspended => [.ViewerSafety]
  | .ViewerIsDeactivated => [.ViewerSafety]
  | .ViewerHasUqfEnabled => [.ViewerSafety]
  | .ViewerHasBlinkLabel => [.ViewerLabels]
  | .ViewerFiltersNoConfirmedEmail => [.ViewerNotificationFilters]
  | .ViewerFiltersNoConfirmedPhone => [.ViewerNotificationFilters]
  | .ViewerFiltersDefaultProfileImage => [.ViewerNotificationFilters]
  | .ViewerFiltersNewUsers => [.ViewerNotificationFilters]
  | .ViewerFiltersNotFollowedBy => [.ViewerNotificationFilters]
  | .AuthorIsSuspended => [.AuthorSafety]
  | .AuthorIsDeactivated => [.AuthorSafety]
  | .AuthorIsErased => [.AuthorSafety]
  | .AuthorIsOffboarded => [.AuthorSafety]
  | .AuthorIsProtected => [.AuthorSafety]
  | .AuthorIsNsfwUser => [.AuthorSafety]
  | .AuthorIsNsfwAdmin => [.AuthorSafety]
  | .AuthorHasLabel _ => [.AuthorLabels]
  | .AuthorHasDefaultProfileImage => [.AuthorProfile]
  | .AuthorIsNewAccount => [.AuthorProfile]
  | .AuthorHasConfirmedEmail => [.AuthorConfirmedEmail]
  | .AuthorHasVerifiedPhone => [.AuthorVerifiedPhone]
  | .ViewerFollowsAuthor => [.Follows]
  | .ViewerBlocksAuthor => [.Blocks]
  | .ViewerMutesAuthor => [.Mutes]
  | .ViewerIsBlockedByAuthor => [.BlockedByAuthor]
  | .AuthorFollowsViewer => [.AuthorFollowsViewer]
  | .AuthorBlocksOuterAuthor => [.AuthorBlocksOuterAuthor]
  | .OuterAuthorFollowsAuthor => [.OuterAuthorFollowsAuthor]

def PostLeaf.requirements : PostLeaf → List Hydrator
  | .TweetCreatedAfter _ => []
  | .TweetIsRetweet => [.PureCore]
  | .TweetHasLabel _ => [.TweetSafetyLabels]
  | .TweetNsfwUserFlag => [.Tweet]
  | .TweetNsfwAdminFlag => [.Tweet]
  | .TweetHasDmcaMedia => [.Tweet]
  | .TweetLegalTakedownInRequestCountry => [.Tweet]
  | .TweetLocalLawsTakedownInRequestCountry => [.Tweet]
  | .TweetMediaGeoRestrictedInRequestCountry => [.Tweet]
  | .TweetIsNullcast => [.Tweet]
  | .TweetIsCommunityTweet => [.Tweet]
  | .TweetHasExclusiveContent => [.Tweet]
  | .TweetIsTrustedFriendsTweet => [.Tweet]
  | .TweetHasArticle => [.Tweet]
  | .TweetHasNarrowcastPlace => [.Tweet]
  | .ViewerIsConversationAuthor => [.Tweet]
  | .TweetIsSupersededEdit => [.Tweet]
  | .TweetHasConversationControl _ => [.ConversationControl]
  | .ViewerIsConversationRootAuthor => [.ConversationControl]
  | .ViewerIsInvitedToConversation => [.ConversationControl]
  | .TweetCommunityTweetIsHidden => [.CommunityModeration]
  | .TweetCommunityTweetAuthorIsRemoved => [.CommunityModeration]
  | .ViewerIsCommunityModerator => [.CommunityModerator]
  | .ViewerIsRemovedFromCommunity => [.CommunityViewerRemoved]
  | .TweetArticleIsPublished => [.ArticleLifecycle]
  | .ReactedToPostHasLabel _ => [.ReactedToPostSafetyLabels]
  | .ReactedToAuthorIsProtected => [.ReactedToAuthorSafety]
  | .TweetHasMedia => [.Tweet, .ArticleMedia]
  | .ViewerAgeVerified => [.ViewerSafety, .ViewerLabels]
  | .ViewerSuperFollowsAuthor => [.Tweet, .SuperFollowsExclusive]
  | .ViewerIsInConversationRootAuthorNetwork => [.RootFollowsViewer, .RootFollowsViewerSecondDegree]
  | .ViewerIsBlockedByConversationRootAuthor => [.BlockedByReplyRoot, .BlockedByConversationRoot, .BlockedByConversationRootPost]
  | .ViewerHasMatchingMutedKeyword => [.Tweet, .ViewerMutedKeywords]
  | .ViewerHasMatchingMutedKeywordExcludingFollowed => [.Tweet, .ViewerMutedKeywords]
  | .ViewerIsInAllowedCountry => [.ConversationControl, .ViewerCountry]
  | .ViewerMutesRetweetsFromAuthor => [.MuteRetweets]
  | .ViewerIsFollowedByConversationRootAuthor => [.RootFollowsViewer]
  | .ViewerFollowsConversationRootAuthor => [.ViewerFollowsRoot]
  | .ViewerSuperFollowsConversationRootAuthor => [.SuperFollowsRoot]
  | .ViewerIsTrustedFriendsListMemberOrOwner => [.TrustedFriends]
  | .ViewerIsOutsideNarrowcastPlace => [.OutsideNarrowcastPlace]

def CountryList.defaults : CountryList → List String
  | .NsfwGating => ["ar", "au", "br", "ca", "de", "es", "fr", "gb", "id", "it", "kr", "mx", "nl",
      "ph", "pt", "th"]
  | .AgeVerification => ["at", "au", "be", "bg", "br", "cy", "cz", "de", "dk", "ee", "es", "fi",
      "fr", "gb", "gr", "hr", "hu", "ie", "it", "lt", "lu", "lv", "mt", "nl", "pl", "pt", "ro",
      "se", "si", "sk"]
  | .Tombstone => ["at", "au", "be", "bg", "br", "cy", "cz", "de", "dk", "ee", "es", "fi", "fr",
      "gb", "gr", "hr", "hu", "ie", "it", "lt", "lu", "lv", "mt", "nl", "pl", "pt", "ro", "se",
      "si", "sk"]
  | .LocalRegulations => ["in"]

def ClientSwitch.defaultOn : List ClientSwitch := [.StaleTweetLimits, .FosnrRules]

def RuleSwitch.defaultOn : List RuleSwitch := []

def PublicReason.named : List (String × PublicReason) :=
  [("EPISODIC", .EPISODIC),
   ("ABUSE_EPISODIC_ENCOURAGE_SELF_HARM", .ABUSE_EPISODIC_ENCOURAGE_SELF_HARM),
   ("ABUSE_EPISODIC_HATEFUL_CONDUCT", .ABUSE_EPISODIC_HATEFUL_CONDUCT),
   ("ABUSE_GLORIFICATION_OF_VIOLENCE", .ABUSE_GLORIFICATION_OF_VIOLENCE),
   ("ABUSE_GRATUITOUS_GORE", .ABUSE_GRATUITOUS_GORE),
   ("ABUSE_MOB_HARASSMENT", .ABUSE_MOB_HARASSMENT),
   ("ABUSE_MOMENT_OF_DEATH_OR_DECEASED_USER", .ABUSE_MOMENT_OF_DEATH_OR_DECEASED_USER),
   ("ABUSE_PRIVATE_INFORMATION", .ABUSE_PRIVATE_INFORMATION),
   ("ABUSE_RIGHT_TO_PRIVACY", .ABUSE_RIGHT_TO_PRIVACY),
   ("ABUSE_THREAT_TO_EXPOSE", .ABUSE_THREAT_TO_EXPOSE),
   ("ABUSE_VIOLENT_SEXUAL_CONDUCT", .ABUSE_VIOLENT_SEXUAL_CONDUCT),
   ("ABUSE_VIOLENT_THREAT_HATEFUL_CONDUCT", .ABUSE_VIOLENT_THREAT_HATEFUL_CONDUCT),
   ("ABUSE_VIOLENT_THREAT_OR_BOUNTY", .ABUSE_VIOLENT_THREAT_OR_BOUNTY), ("ONE_OFF", .ONE_OFF),
   ("VOTING_MISINFORMATION", .VOTING_MISINFORMATION), ("HACKED_MATERIALS", .HACKED_MATERIALS),
   ("SCAMS", .SCAMS), ("PLATFORM_MANIPULATION", .PLATFORM_MANIPULATION),
   ("MISINFO_CIVIC", .MISINFO_CIVIC), ("MISINFO_CRISIS", .MISINFO_CRISIS),
   ("MISINFO_GENERIC", .MISINFO_GENERIC), ("MISINFO_MEDICAL", .MISINFO_MEDICAL),
   ("DEVELOPMENT_ONLY_PUBLIC_INTEREST", .DEVELOPMENT_ONLY_PUBLIC_INTEREST),
   ("NSFW_HIGH_PRECISION", .NSFW_HIGH_PRECISION),
   ("GORE_AND_VIOLENCE_HIGH_PRECISION", .GORE_AND_VIOLENCE_HIGH_PRECISION),
   ("FOSNR_SYNTHETIC_AND_MANIPULATED_MEDIA", .FOSNR_SYNTHETIC_AND_MANIPULATED_MEDIA),
   ("FOSNR_CIVIC_INTEGRITY", .FOSNR_CIVIC_INTEGRITY), ("FOSNR_ABUSE", .FOSNR_ABUSE),
   ("FOSNR_HATEFUL_CONDUCT", .FOSNR_HATEFUL_CONDUCT),
   ("FOSNR_VIOLENT_SPEECH", .FOSNR_VIOLENT_SPEECH)]

def publicInterestLabels : List Label :=
  [.LOW_QUALITY, .MISINFO_CIVIC, .MISINFO_GENERIC, .MISINFO_MEDICAL, .MISINFO_CRISIS,
   .IPI_DEVELOPMENT_ONLY]

def LimitReason.name : LimitReason → String
  | .NonCompliant => "non_compliant"
  | .ConversationControl => "limited_replies"
  | .ReadonlyViewer => "readonly_viewer"
  | .BlockedViewer => "blocked_viewer"
  | .RootAuthorBlockedViewer => "root_author_blocked_viewer"
  | .StaleTweet => "stale_tweet"
  | .CommunityTweetHidden => "community_tweet_hidden"
  | .CommunityTweetMemberRemoved => "community_tweet_member_removed"
  | .CommunityTweetCommunityNotFound => "community_tweet_community_not_found"
  | .CommunityTweetCommunityDeleted => "community_tweet_community_deleted"
  | .CommunityTweetCommunitySuspended => "community_tweet_community_suspended"
  | .CommunityTweetViewerRemoved => "community_tweet_viewer_removed"
  | .DynamicProductAd => "dynamic_product_ad"
  | .LocalTweet => "local_tweet"

def LimitReason.fromSource : List LimitReason :=
  [.NonCompliant, .ConversationControl, .CommunityTweetHidden, .CommunityTweetMemberRemoved,
   .CommunityTweetViewerRemoved, .DynamicProductAd, .StaleTweet, .LocalTweet, .ReadonlyViewer,
   .BlockedViewer, .RootAuthorBlockedViewer]

/-- `models/verdict.rs`. -/
inductive LimitedActionType | Reply | Retweet | QuoteTweet | Like | React | SendViaDm
  | AddToBookmarks | AddToMoment | PinToProfile | ViewTweetActivity | ShareTweetVia | Follow
  | ListsAddRemove | MuteConversation | Embed | ViewHiddenReplies | HideCommunityTweet | CopyLink
  | VoteOnPoll | RemoveFromCommunity | ShowRetweetActionMenu | ReplyDownVote | Autoplay
  | EditTweet | Highlight | ViewPostEngagements
  deriving DecidableEq, Repr

def LimitedActionType.named : List (String × LimitedActionType) :=
  [("Reply", .Reply), ("Retweet", .Retweet), ("QuoteTweet", .QuoteTweet), ("Like", .Like),
   ("React", .React), ("SendViaDm", .SendViaDm), ("AddToBookmarks", .AddToBookmarks),
   ("AddToMoment", .AddToMoment), ("PinToProfile", .PinToProfile),
   ("ViewTweetActivity", .ViewTweetActivity), ("ShareTweetVia", .ShareTweetVia),
   ("Follow", .Follow), ("ListsAddRemove", .ListsAddRemove),
   ("MuteConversation", .MuteConversation), ("Embed", .Embed),
   ("ViewHiddenReplies", .ViewHiddenReplies), ("HideCommunityTweet", .HideCommunityTweet),
   ("CopyLink", .CopyLink), ("VoteOnPoll", .VoteOnPoll),
   ("RemoveFromCommunity", .RemoveFromCommunity),
   ("ShowRetweetActionMenu", .ShowRetweetActionMenu), ("ReplyDownVote", .ReplyDownVote),
   ("Autoplay", .Autoplay), ("EditTweet", .EditTweet), ("Highlight", .Highlight),
   ("ViewPostEngagements", .ViewPostEngagements)]

def regions : List (String × List String) :=
  [("AFR", ["AO", "BF", "BI", "BJ", "BW", "CD", "CF", "CG", "CI", "CM", "CV", "DJ", "DZ", "EG",
      "EH", "ER", "ET", "GA", "GH", "GM", "GN", "GQ", "GW", "IO", "KE", "KM", "LR", "LS", "LY",
      "MA", "MG", "ML", "MR", "MU", "MW", "MZ", "NA", "NE", "NG", "RE", "RW", "SC", "SD", "SH",
      "SL", "SN", "SO", "SS", "ST", "SZ", "TD", "TG", "TN", "TZ", "UG", "YT", "ZA", "ZM", "ZW"]),
   ("AUS", ["AQ", "AS", "AU", "BV", "CC", "CK", "CX", "FJ", "FM", "GS", "GU", "HM", "KI", "MH",
      "MP", "NC", "NF", "NR", "NU", "NZ", "PF", "PG", "PN", "PW", "SB", "TF", "TK", "TO", "TV",
      "UM", "VU", "WF", "WS"]),
   ("CAS", ["AF", "KG", "KZ", "TJ", "TM", "UZ"]),
   ("EAS", ["CN", "HK", "JP", "KP", "KR", "MN", "MO", "TW"]),
   ("EUR", ["AD", "AL", "AT", "AX", "BA", "BE", "BG", "BY", "CH", "CZ", "DE", "DK", "EE", "ES",
      "FI", "FO", "FR", "GB", "GG", "GI", "GL", "GR", "HR", "HU", "IE", "IM", "IS", "IT", "JE",
      "KV", "LI", "LT", "LU", "LV", "MC", "MD", "ME", "MK", "MT", "NL", "NO", "PL", "PT", "RO",
      "RS", "RU", "SE", "SI", "SJ", "SK", "SM", "UA", "VA", "XK"]),
   ("NAM", ["AG", "AI", "AW", "BB", "BL", "BM", "BQ", "BS", "BZ", "CA", "CR", "CU", "CW", "DM",
      "DO", "GD", "GP", "GT", "HN", "HT", "JM", "KN", "KY", "LC", "MF", "MQ", "MS", "MX", "NI",
      "PA", "PM", "PR", "SV", "SX", "TC", "TT", "US", "VC", "VG", "VI"]),
   ("SAM", ["AR", "BO", "BR", "CL", "CO", "EC", "FK", "GF", "GY", "PE", "PY", "SR", "UY", "VE"]),
   ("SAS", ["BD", "BT", "IN", "LK", "MV", "NP", "PK"]),
   ("SEA", ["BN", "ID", "KH", "LA", "MM", "MY", "PH", "SG", "TH", "TL", "VN"]),
   ("WES", ["AE", "AM", "AZ", "BH", "CY", "GE", "IL", "IQ", "IR", "JO", "KW", "LB", "OM", "PS",
      "QA", "SA", "SY", "TR", "YE"])]

/-- The 64 bits of `rules/rule_spec/compiled.rs`, in bit order. -/
inductive Fact | VIEWER_LOGGED_OUT | VIEWER_UNDERAGE | VIEWER_NO_STATED_AGE
  | VIEWER_ALLOWS_SENSITIVE | VIEWER_AGE_VERIFIED | VIEWER_READ_ONLY | VIEWER_IS_SUSPENDED
  | VIEWER_IS_DEACTIVATED | VIEWER_HAS_UQF | VIEWER_MENTION_FOLLOWING | VIEWER_HAS_VERIFIED_BADGE
  | CLIENT_MODERN_BLUR | CLIENT_FOSNR_RULES | CLIENT_FOSNR_FALLBACK | CLIENT_GORE_IGNORES_SETTINGS
  | CLIENT_STALE_LIMITS | CLIENT_COMMUNITY_REMOVED_LIMITS | VERIFY_BLUR_SUPPORTED
  | VERIFY_BLUR_UNSUPPORTED | VERIFY_BLUR_IOS | VERIFY_BLUR_ANDROID | COUNTRY_AGE_VERIFICATION
  | COUNTRY_TOMBSTONE | COUNTRY_LOCAL_REGS | COUNTRY_NSFW_GATING | SWITCH_GAMBLING
  | VIEWER_HAS_NOTIF_FILTERS | VIEWER_IS_AUTHOR | VIEWER_FOLLOWS_AUTHOR | VIEWER_BLOCKS_AUTHOR
  | VIEWER_MUTES_AUTHOR | VIEWER_BLOCKED_BY_AUTHOR | AUTHOR_FOLLOWS_VIEWER | AUTHOR_SUSPENDED
  | AUTHOR_DEACTIVATED | AUTHOR_ERASED | AUTHOR_OFFBOARDED | AUTHOR_PROTECTED | AUTHOR_NSFW_USER
  | AUTHOR_NSFW_ADMIN | AUTHOR_HAS_ANY_LABEL | AUTHOR_HAS_ANY_LABEL_OR_NSFW | POST_HAS_ANY_LABEL
  | POST_HAS_MEDIA | POST_NSFW_USER | POST_NSFW_ADMIN | ANY_NSFW_FLAG
  | POST_HAS_NSFW_LABEL_OR_FLAG | POST_IS_RETWEET | POST_IS_COMMUNITY | POST_HAS_EXCLUSIVE
  | POST_IS_TRUSTED_FRIENDS | POST_HAS_ARTICLE | POST_HAS_NARROWCAST | POST_HAS_CONVO_CONTROL
  | POST_IS_SUPERSEDED_EDIT | POST_HAS_TAKEDOWN | POST_HAS_DMCA_MEDIA | POST_HAS_GEO_MEDIA
  | POST_IS_NULLCAST | POST_HAS_REACTED_TO_LABEL | POST_REACTED_TO_PROTECTED
  | POST_ROOT_BLOCKS_VIEWER | IS_QUOTED_INNER
  deriving DecidableEq, Repr
-- END GENERATED names

/-! ## Nodes, truth values and conditions -/

/-- `hydration/hydrator.rs`. One bit for each node in a `u64`. -/
abbrev Hydrators := BitVec 64
def Hydrator.bit (h : Hydrator) : Hydrators := 1#64 <<< h.ctorIdx
def nodes (hs : List Hydrator) : Hydrators := hs.foldr (fun h s => h.bit ||| s) 0
def MUST_HAVE : Hydrators := nodes Hydrator.mustHave
def hasMustHave (s : Hydrators) : Bool := s &&& MUST_HAVE != 0

/-- `rules/rule_spec.rs`. The value a condition has when some of its inputs failed. -/
inductive Truth | yes | no | unknown (dflt : Bool) (failed : Hydrators)
  deriving DecidableEq, Repr
namespace Truth
def resolves : Truth → Bool | yes => true | no => false | unknown d _ => d
def and : Truth → Truth → Truth
  | no, _ => no | _, no => no | yes, b => b | a, yes => a
  | unknown a x, unknown b y => unknown (a && b) (x ||| y)
def or : Truth → Truth → Truth
  | yes, _ => yes | _, yes => yes | no, b => b | a, no => a
  | unknown a x, unknown b y => unknown (a || b) (x ||| y)
def not : Truth → Truth | yes => no | no => yes | unknown d f => unknown (!d) f
end Truth

inductive Leaf | user (l : UserLeaf) | post (l : PostLeaf)
  deriving DecidableEq, Repr
def Leaf.requirements : Leaf → Hydrators
  | user l => nodes l.requirements | post l => nodes l.requirements

/-- `rules/rule_spec/rule.rs`. A named condition is its definition. -/
inductive Cond | leaf (l : Leaf) | all (cs : List Cond) | any (cs : List Cond) | no (c : Cond)
def usr (l : UserLeaf) : Cond := .leaf (.user l)
def pst (l : PostLeaf) : Cond := .leaf (.post l)

mutual
/-- `rules/rule_spec/observed.rs:evaluate`, with the early exits of `group`. -/
def Cond.eval (t : Leaf → Truth) : Cond → Truth
  | .leaf l => t l
  | .all cs => Cond.evalAll t .yes cs
  | .any cs => Cond.evalAny t .no cs
  | .no c => (c.eval t).not
def Cond.evalAll (t : Leaf → Truth) (acc : Truth) : List Cond → Truth
  | [] => acc
  | c :: cs => if c.eval t = .no then .no else Cond.evalAll t (acc.and (c.eval t)) cs
def Cond.evalAny (t : Leaf → Truth) (acc : Truth) : List Cond → Truth
  | [] => acc
  | c :: cs => if c.eval t = .yes then .yes else Cond.evalAny t (acc.or (c.eval t)) cs
end

mutual
/-- Ordinary two-valued evaluation. -/
def Cond.holds (v : Leaf → Bool) : Cond → Bool
  | .leaf l => v l | .all cs => Cond.holdsAll v cs | .any cs => Cond.holdsAny v cs
  | .no c => !c.holds v
def Cond.holdsAll (v : Leaf → Bool) : List Cond → Bool
  | [] => true | c :: cs => c.holds v && Cond.holdsAll v cs
def Cond.holdsAny (v : Leaf → Bool) : List Cond → Bool
  | [] => false | c :: cs => c.holds v || Cond.holdsAny v cs
end

mutual
def Cond.leaves : Cond → List Leaf
  | .leaf l => [l] | .all cs => Cond.leavesOf cs | .any cs => Cond.leavesOf cs | .no c => c.leaves
def Cond.leavesOf : List Cond → List Leaf
  | [] => [] | c :: cs => c.leaves ++ Cond.leavesOf cs
end

/-! ## Rules -/

inductive Audience | Everyone | NonAuthors | NonFollowers | OnlyAuthor
  deriving DecidableEq, Repr
def Audience.cond : Audience → Cond
  | Everyone => .all []
  | NonAuthors => .no (usr .ViewerIsAuthor)
  | NonFollowers => .all [.no (usr .ViewerIsAuthor), .no (usr .ViewerFollowsAuthor)]
  | OnlyAuthor => usr .ViewerIsAuthor

inductive AppealablePolicy | ABUSE | CIVIC_INTEGRITY | HATEFUL_CONDUCT | VIOLENT_SPEECH
  deriving DecidableEq, Repr
/-- `FosnrNotice`. -/
structure Notice where
  label : Label
  policy : AppealablePolicy
  level : Nat
  deriving DecidableEq, Repr
inductive BlurReason | Nudity | Sensitive | Violence | SensitiveUser
  deriving DecidableEq, Repr
/-- `models/verdict.rs:MediaRestriction`. The flag is the age verification prompt. -/
inductive Media | blur (reason : BlurReason) (agePrompt : Bool) | legacyNsfw
  deriving DecidableEq, Repr
inductive LabelSpec | PublicInterest | EmergencyDynamic
  deriving DecidableEq, Repr
/-- `rules/rule_spec.rs:ActionSpec`. -/
inductive Action
  | drop (r : DropAs) | tombstone (r : TombstoneReason) | limit (r : LimitReason)
  | label (s : LabelSpec) | media (m : Media) | soft (n : Notice) | appeal (ns : List Notice)
  deriving DecidableEq, Repr

structure Rule where
  id : RuleId
  audience : Audience
  cond : Cond
  action : Action
structure PostRules where
  user : List Rule
  post : List Rule

inductive NotificationDrop | Unspecified | ActorNotFound | ActorSuspended | ActorProtected
  | RecipientBlocksActor | RecipientMutesActor | PostNotFound | MutedKeyword
  deriving DecidableEq, Repr
inductive SearchDrop | Unspecified | AuthorInactive | AuthorProtected | ViewerBlocksAuthor
  | ViewerMutesAuthor | SafeSearch | Spam | Takedown
  deriving DecidableEq, Repr

/-! ## Request, viewer, author and post facts -/

/-- `to_ascii_lowercase` and `eq_ignore_ascii_case`. -/
def lower (s : String) : List Char := s.toList.map Char.toLower
def sameCode (a b : String) : Bool := lower a == lower b

/-- `models/safety_labels.rs:SafetyLabelMap`. A label set is a list read by membership. -/
structure Labels where
  types : List Label := []
  byAgent : List Label := []
  sources : List (Label × String) := []
def Labels.has (m : Labels) (l : Label) : Bool := m.types.contains l
def Labels.source (m : Labels) (l : Label) : Option String :=
  (m.sources.find? (·.1 == l)).map (·.2)

inductive ViewerAge | Known (years : Int) | NotStated | Unknown
  deriving DecidableEq, Repr
/-- `models/viewer.rs:ViewerProfile`. Muted keyword matching is a supplied predicate on the text. -/
structure Profile where
  allowsSensitiveMedia : Bool := false
  age : ViewerAge := .Unknown
  verifiedBadge : Bool := false
  idvPremium : Bool := false
  readOnly : Bool := false
  accountCountry : Option String := none
  suspended : Bool := false
  deactivated : Bool := false
  uqf : Bool := false
  mentionFollowing : Bool := false
  blinkLabel : Bool := false
  noEmail : Bool := false
  noPhone : Bool := false
  defaultImage : Bool := false
  newUsers : Bool := false
  notFollowedBy : Bool := false
  mutesFromAnyone : String → Bool := fun _ => false
  mutesExcludingFollowed : String → Bool := fun _ => false
inductive Viewer | LoggedOut | LoggedIn (id : Nat) (profile : Profile) (ageVerified18 : Bool)
def Viewer.id : Viewer → Option Nat | LoggedOut => none | LoggedIn i _ _ => some i
def Viewer.profile : Viewer → Option Profile | LoggedOut => none | LoggedIn _ p _ => some p

/-- `ClientCapability::DEFAULT`, `RuleSwitchSet::DEFAULT_ON` and `SearchContext::default`. -/
structure Facts where
  viewer : Viewer := .LoggedOut
  country : Option String := none
  lists : CountryList → List String := CountryList.defaults
  blur : Option VerifyBlurSupport := some .Unsupported
  switches : List ClientSwitch := ClientSwitch.defaultOn
  ruleSwitches : List RuleSwitch := RuleSwitch.defaultOn
  safeSearch : Bool := true
  hideBlockedAndMuted : Bool := true
  scopedToAuthor : Bool := false

/-- `params.rs:CountryCodes::bit`: only two lowercase ASCII letters name a code. -/
def isCode (s : String) : Bool :=
  s.toList.length == 2 && s.toList.all fun c => 'a' ≤ c && c ≤ 'z'
/-- `CountryLists::refresh`: an absent list, or one with an entry that is not two letters, falls
back to the default. -/
def loadCodes (l : CountryList) : Option (List String) → List String
  | none => l.defaults
  | some cs => if cs.all (fun c => isCode (String.ofList (lower c)))
      then cs.map (fun c => String.ofList (lower c)) else l.defaults
def Facts.listed (f : Facts) (l : CountryList) (c : Option String) : Bool :=
  c.any fun c => isCode c && (f.lists l).contains c
/-- `CountryLists::match_viewer`: an account country replaces the request country. -/
def Facts.accountOrRequest (f : Facts) (l : CountryList) : Bool :=
  f.listed l ((f.viewer.profile.bind (·.accountCountry)).or f.country)

/-- `RequestViewer::new` and `RequestFacts::new`. The raw ID is a `u64` read as signed. -/
def viewerId (raw : Option Nat) : Option Nat := raw.filter fun i => 0 < i && i < 2 ^ 63
def requestCountry (raw : Option String) : Option String :=
  (raw.filter (· != "")).map fun c => String.ofList (lower c)

structure Author where
  id : Nat := 0
  suspended : Bool := false
  deactivated : Bool := false
  protected_ : Bool := false
  nsfwUser : Bool := false
  nsfwAdmin : Bool := false
  erased : Bool := false
  offboarded : Bool := false
  labels : List AuthorLabel := []
  defaultImage : Bool := false
  newAccount : Bool := false
  lacksEmail : Bool := false
  lacksPhone : Bool := false

inductive TakedownReason | LegalRequest (cc : String) | UnspecifiedReason (cc : String) | Dmca
  | BystanderReport (cc : String) | HatefulImagery | SensitiveImagery | Unknown
  deriving DecidableEq, Repr

/-- `models/tweet.rs:TweetFeatures`. -/
structure Tweet where
  text : String := ""
  media : Bool := false
  dmcaMedia : Bool := false
  geoAllow : List String := []
  geoDeny : List String := []
  takedowns : List TakedownReason := []
  nsfwUser : Bool := false
  nsfwAdmin : Bool := false
  nullcast : Bool := false
  community : Option Nat := none
  trustedFriends : Option Nat := none
  latestEdit : Option Nat := none
  exclusiveAuthor : Option Nat := none
  article : Option Nat := none
  narrowcast : Option Nat := none
  quoted : Option Nat := none

structure Control where
  arm : ControlArm
  rootAuthor : Nat
  invited : List Nat := []
  allowedCodes : List String := []
  viewerCountry : Option String := none

inductive ArticleLifecycle | Published | SoftDeleted | Draft
  deriving DecidableEq, Repr

/-- `models/mod.rs:PostEntity`. -/
structure Post where
  id : Nat := 0
  source : Option Nat := none
  tweet : Tweet := {}
  labels : Labels := {}
  control : Option Control := none
  communityHidden : Bool := false
  communityAuthorRemoved : Bool := false
  viewerIsModerator : Option Bool := none
  viewerRemoved : Bool := false
  lifecycle : Option ArticleLifecycle := none
  articleMedia : Bool := false
  reactedLabels : Labels := {}
  reactedAuthorProtected : Bool := false
  rootBlocksViewer : Bool := false

inductive Placement | Standalone | InnerQuoted (outer : Nat) | RetweetSource
  deriving DecidableEq, Repr

/-- `rules/context.rs:RuleContext`. `quote` is the quoting author and the edges of the pair. -/
structure Ctx where
  facts : Facts := {}
  author : Author := {}
  edges : Hydrators := 0
  quote : Option (Nat × Hydrators) := none
  post : Option Post := none
  failed : Hydrators := 0
  placement : Placement := .Standalone

def hasEdge (s : Hydrators) (h : Hydrator) : Bool := s &&& h.bit != 0
def Ctx.edge (c : Ctx) (h : Hydrator) : Bool := hasEdge c.edges h
def Ctx.pairEdge (c : Ctx) (h : Hydrator) : Bool := c.quote.any fun q => hasEdge q.2 h
def Ctx.tweet (c : Ctx) : Option Tweet := c.post.map (·.tweet)
def Ctx.viewerIs (c : Ctx) (id : Nat) : Bool := c.facts.viewer.id == some id
def Ctx.profile (c : Ctx) (p : Profile → Bool) : Bool := c.facts.viewer.profile.any p

/-! ## Takedowns, media restrictions and edits: `models/tweet.rs` -/

def worldwide (cc : String) : Bool := sameCode cc "xx" || sameCode cc "xy"
def legalCountry : TakedownReason → Option String
  | .LegalRequest cc => if sameCode cc "xy" then none else some cc
  | .UnspecifiedReason cc => some cc
  | .Dmca => some "xy"
  | _ => none
def localLawsCountry : TakedownReason → Option String
  | .BystanderReport cc => if worldwide cc then none else some cc
  | _ => none
/-- `takedown_in`. -/
def takedownIn (country : Option String) (f : TakedownReason → Option String)
    (rs : List TakedownReason) : Bool :=
  (rs.filterMap f).any fun c => worldwide c || country.any (sameCode c)
def Tweet.legalTakedown (t : Tweet) (c : Option String) : Bool := takedownIn c legalCountry t.takedowns
def Tweet.localLaws (t : Tweet) (c : Option String) : Bool := takedownIn c localLawsCountry t.takedowns
def Tweet.geoRestricted (t : Tweet) (c : Option String) : Bool :=
  let country := c.getD "xx"
  (!t.geoAllow.isEmpty && !t.geoAllow.any (sameCode · country)) || t.geoDeny.any (sameCode · country)
def Tweet.superseded (t : Tweet) (id : Nat) : Bool := t.latestEdit.any (id < ·)
/-- `models/mod.rs:tweet_timestamp_ms`. -/
def timestampMs (id : Nat) : Nat := id / 2 ^ 22 + 1288834974657
/-- `models/region.rs`. -/
def allowsCountry (codes : List String) (country : String) : Bool :=
  codes.any fun code => match regions.find? (sameCode ·.1 code) with
    | some (_, cs) => cs.any (sameCode · country)
    | none => sameCode code country

/-! ## What each leaf reads: `rules/rule_spec/predicates.rs` -/

def UserLeaf.holds (c : Ctx) : UserLeaf → Bool
  | .ViewerLoggedOut => c.facts.viewer.id.isNone
  | .IsQuotedInnerTweet => match c.placement with | .InnerQuoted _ => true | _ => false
  | .IsSourceTweet => c.placement == .RetweetSource
  | .RequestCountryIn l => c.facts.listed l c.facts.country
  | .RequestCountryIs s => c.facts.country == some s
  | .ClientVerifyBlurSupportIs s => c.facts.blur == some s
  | .ClientHas s => c.facts.switches.contains s
  | .RuleSwitchEnabled s => c.facts.ruleSwitches.contains s
  | .ViewerOptInSafeSearch => c.facts.safeSearch
  | .ViewerOptInHideBlockedAndMuted => c.facts.hideBlockedAndMuted
  | .SearchQueryScopedToAuthor => c.facts.scopedToAuthor
  | .ViewerUnderage => c.profile fun p => match p.age with | .Known y => y < 18 | _ => false
  | .ViewerNoStatedAge => c.profile (·.age == .NotStated)
  | .ViewerAllowsSensitiveMedia => c.profile (·.allowsSensitiveMedia)
  | .ViewerAccountOrRequestCountryIn l => c.facts.accountOrRequest l
  | .ViewerHasVerifiedBadge => c.profile (·.verifiedBadge)
  | .ViewerReadOnly => c.profile (·.readOnly)
  | .ViewerIsSuspended => c.profile (·.suspended)
  | .ViewerIsDeactivated => c.profile (·.deactivated)
  | .ViewerHasUqfEnabled => c.profile (·.uqf)
  | .ViewerMentionFilterIsFollowing => c.profile (·.mentionFollowing)
  | .ViewerHasBlinkLabel => c.profile (·.blinkLabel)
  | .ViewerFiltersNoConfirmedEmail => c.profile (·.noEmail)
  | .ViewerFiltersNoConfirmedPhone => c.profile (·.noPhone)
  | .ViewerFiltersDefaultProfileImage => c.profile (·.defaultImage)
  | .ViewerFiltersNewUsers => c.profile (·.newUsers)
  | .ViewerFiltersNotFollowedBy => c.profile (·.notFollowedBy)
  | .ViewerIsAuthor => c.viewerIs c.author.id
  | .IsSelfQuote => c.quote.any (·.1 == c.author.id)
  | .AuthorIsSuspended => c.author.suspended
  | .AuthorIsDeactivated => c.author.deactivated
  | .AuthorIsErased => c.author.erased
  | .AuthorIsOffboarded => c.author.offboarded
  | .AuthorIsProtected => c.author.protected_
  | .AuthorIsNsfwUser => c.author.nsfwUser
  | .AuthorIsNsfwAdmin => c.author.nsfwAdmin
  | .AuthorHasLabel l => c.author.labels.contains l
  | .AuthorHasDefaultProfileImage => c.author.defaultImage
  | .AuthorIsNewAccount => c.author.newAccount
  | .AuthorHasConfirmedEmail => !c.author.lacksEmail
  | .AuthorHasVerifiedPhone => !c.author.lacksPhone
  | .ViewerFollowsAuthor => c.edge .Follows
  | .ViewerBlocksAuthor => c.edge .Blocks
  | .ViewerMutesAuthor => c.edge .Mutes
  | .ViewerIsBlockedByAuthor => c.edge .BlockedByAuthor
  | .AuthorFollowsViewer => c.edge .AuthorFollowsViewer
  | .AuthorBlocksOuterAuthor => c.pairEdge .AuthorBlocksOuterAuthor
  | .OuterAuthorFollowsAuthor => c.pairEdge .OuterAuthorFollowsAuthor

def PostLeaf.holds (c : Ctx) : PostLeaf → Bool
  | .TweetCreatedAfter ms => c.post.any fun p => ms < timestampMs p.id
  | .TweetIsRetweet => c.post.any (·.source.isSome)
  | .TweetHasLabel l => c.post.any (·.labels.has l)
  | .TweetNsfwUserFlag => c.tweet.any (·.nsfwUser)
  | .TweetNsfwAdminFlag => c.tweet.any (·.nsfwAdmin)
  | .TweetHasDmcaMedia => c.tweet.any (·.dmcaMedia)
  | .TweetLegalTakedownInRequestCountry => c.tweet.any (·.legalTakedown c.facts.country)
  | .TweetLocalLawsTakedownInRequestCountry => c.tweet.any (·.localLaws c.facts.country)
  | .TweetMediaGeoRestrictedInRequestCountry => c.tweet.any (·.geoRestricted c.facts.country)
  | .TweetIsNullcast => c.tweet.any (·.nullcast)
  | .TweetIsCommunityTweet => c.tweet.any (·.community.isSome)
  | .TweetHasExclusiveContent => c.tweet.any (·.exclusiveAuthor.isSome)
  | .TweetIsTrustedFriendsTweet => c.tweet.any (·.trustedFriends.isSome)
  | .TweetHasArticle => c.tweet.any (·.article.isSome)
  | .TweetHasNarrowcastPlace => c.tweet.any (·.narrowcast.isSome)
  | .ViewerIsConversationAuthor => c.tweet.any (·.exclusiveAuthor.any c.viewerIs)
  | .TweetHasConversationControl a => c.post.any (·.control.any (·.arm == a))
  | .ViewerIsConversationRootAuthor => c.post.any (·.control.any (c.viewerIs ·.rootAuthor))
  | .ViewerIsInvitedToConversation =>
      c.post.any (·.control.any fun k => c.facts.viewer.id.any k.invited.contains)
  | .TweetCommunityTweetIsHidden => c.post.any (·.communityHidden)
  | .TweetCommunityTweetAuthorIsRemoved => c.post.any (·.communityAuthorRemoved)
  | .ViewerIsCommunityModerator =>
      c.facts.viewer.id.isSome && (c.post.bind (·.viewerIsModerator)).getD true
  | .ViewerIsRemovedFromCommunity => c.post.any (·.viewerRemoved)
  | .TweetArticleIsPublished => c.post.bind (·.lifecycle) == some .Published
  | .ReactedToPostHasLabel l => c.post.any (·.reactedLabels.has l)
  | .ReactedToAuthorIsProtected => c.post.any (·.reactedAuthorProtected)
  | .TweetHasMedia => c.tweet.any (·.media) || c.post.any (·.articleMedia)
  | .TweetIsSupersededEdit => c.post.any fun p => p.tweet.superseded p.id
  | .ViewerAgeVerified =>
      (match c.facts.viewer with | .LoggedIn _ _ v => v | .LoggedOut => false) ||
      c.profile (·.idvPremium)
  | .ViewerSuperFollowsAuthor =>
      c.tweet.any (·.exclusiveAuthor.isSome) && c.edge .SuperFollowsExclusive
  | .ViewerIsInConversationRootAuthorNetwork =>
      c.edge .RootFollowsViewer || c.edge .RootFollowsViewerSecondDegree
  | .ViewerIsBlockedByConversationRootAuthor => c.post.any (·.rootBlocksViewer)
  | .ViewerHasMatchingMutedKeyword =>
      c.tweet.any fun t => c.profile (·.mutesFromAnyone t.text)
  | .ViewerHasMatchingMutedKeywordExcludingFollowed =>
      c.tweet.any fun t => c.profile (·.mutesExcludingFollowed t.text)
  | .ViewerIsInAllowedCountry =>
      c.post.any (·.control.any fun k => k.viewerCountry.any (allowsCountry k.allowedCodes))
  | .ViewerMutesRetweetsFromAuthor => c.edge .MuteRetweets
  | .ViewerIsFollowedByConversationRootAuthor => c.edge .RootFollowsViewer
  | .ViewerFollowsConversationRootAuthor => c.edge .ViewerFollowsRoot
  | .ViewerSuperFollowsConversationRootAuthor => c.edge .SuperFollowsRoot
  | .ViewerIsTrustedFriendsListMemberOrOwner => c.edge .TrustedFriends
  | .ViewerIsOutsideNarrowcastPlace => c.edge .OutsideNarrowcastPlace

def Leaf.holds (c : Ctx) : Leaf → Bool | .user l => l.holds c | .post l => l.holds c

/-- `truth_of`: a leaf that needs a failed node is unknown, with its present value as default. -/
def Truth.of (failed : Hydrators) (value : Bool) : Truth :=
  if failed = 0 then (if value then .yes else .no) else .unknown value failed
def Ctx.truth (c : Ctx) (l : Leaf) : Truth := .of (c.failed &&& l.requirements) (l.holds c)

/-- `observed.rs:evaluate_rule`. -/
def Rule.truth (r : Rule) (c : Ctx) : Truth :=
  let a := r.audience.cond.eval c.truth
  if a = .no then .no else a.and (r.cond.eval c.truth)

/-! ## Verdicts and the fold: `rules/engine.rs`, `rules/action_kind.rs` -/

/-- `models/verdict.rs:FosnrReason`. -/
structure Fosnr where
  policy : AppealablePolicy
  level : Nat
  proactive : Bool
  appealSubmitted : Bool
  deriving DecidableEq, Repr
inductive LabelInterstitial
  | PublicInterest (reason : PublicReason) (limit : Option LimitReason)
  | Emergency (copy : String) (link : Option String)
  deriving DecidableEq, Repr
inductive Withholding | drop (r : DropAs) | tombstone (r : TombstoneReason)
  deriving DecidableEq, Repr
inductive NoticeKind | soft | appeal
  deriving DecidableEq, Repr
/-- `LimitedEngagement`: a first reason and later distinct ones, in order. -/
structure Limits where
  first : LimitReason
  rest : List LimitReason := []
  deriving DecidableEq, Repr
def Limits.reasons (l : Limits) : List LimitReason := l.first :: l.rest
def Limits.add (l : Limits) (r : LimitReason) : Limits :=
  if l.reasons.contains r then l else { l with rest := l.rest ++ [r] }

/-- `Decided` without the metric name, which `rule_name` derives from the ID and the action. -/
structure Decided (α : Type) where
  value : α
  id : RuleId
  deriving DecidableEq, Repr
inductive Verdict
  | Withheld (w : Decided Withholding)
  | Fosnr (kind : NoticeKind) (n : Decided Fosnr)
  | Shown (label : Option (Decided LabelInterstitial)) (media : Option (Decided Media))
      (engagement : Option (Decided Limits))
  deriving DecidableEq, Repr
def Verdict.withheld : Verdict → Bool | .Withheld _ => true | _ => false
def Verdict.plain : Verdict := .Shown none none none

def Action.kind : Action → ActionKind
  | .drop _ => .Drop | .tombstone _ => .Tombstone | .limit _ => .LimitedEngagement
  | .label _ => .LabelInterstitial | .media _ => .MediaRestriction
  | .soft _ => .SoftIntervention | .appeal _ => .Appealable
def Action.requirements : Action → List Hydrator
  | .label _ | .soft _ | .appeal _ => [.TweetSafetyLabels] | _ => []
def Rule.requirements (r : Rule) : Hydrators :=
  ((r.audience.cond.leaves ++ r.cond.leaves).map Leaf.requirements).foldr (· ||| ·)
    (nodes r.action.requirements)

def fosnr (n : Notice) (m : Labels) : Fosnr :=
  ⟨n.policy, n.level, !m.byAgent.contains n.label, m.has .FOSNR_APPEAL_SUBMITTED⟩
/-- `spells`: the source in upper case is the identifier without its underscores. -/
def spells (source ident : String) : Bool :=
  source.toList.map Char.toUpper == ident.toList.filter (· != '_')
def fromMisinfoSource (s : String) : Option LimitReason := LimitReason.fromSource.find? (·.name == s)
def publicInterest (m : Labels) : Option LabelInterstitial := do
  let label ← publicInterestLabels.find? m.has
  let source := m.source label
  let misinfo r := LabelInterstitial.PublicInterest r (source.bind fromMisinfoSource)
  return match label with
    | .LOW_QUALITY => .PublicInterest
        (((source.bind fun s => PublicReason.named.find? (spells s ·.1)).map (·.2)).getD .ONE_OFF)
        (some .NonCompliant)
    | .MISINFO_CIVIC => misinfo .MISINFO_CIVIC
    | .MISINFO_GENERIC => misinfo .MISINFO_GENERIC
    | .MISINFO_MEDICAL => misinfo .MISINFO_MEDICAL
    | .MISINFO_CRISIS => misinfo .MISINFO_CRISIS
    | _ => .PublicInterest .DEVELOPMENT_ONLY_PUBLIC_INTEREST (some .NonCompliant)
/-- `emergency_dynamic`. A source that names a system carries no copy. -/
def emergency (m : Labels) : Option LabelInterstitial := do
  let source ← m.source .FOR_EMERGENCY_USE_ONLY
  if ["bot_id_", "Abuse", "hse"].any (fun p => p.toList.isPrefixOf source.toList) ||
    ["A", "B", "AB", "OneOff", "VotingMisinformation", "HackedMaterials", "Scams",
     "PlatformManipulation"].contains source then none
  else
    let link := (source.toList.dropWhile (· != '|')).drop 1
    return .Emergency (String.ofList (source.toList.takeWhile (· != '|')))
      (if link.isEmpty then none else some (String.ofList link))
def LabelInterstitial.limit : LabelInterstitial → LimitReason
  | PublicInterest _ l => l.getD .NonCompliant | Emergency _ _ => .NonCompliant

inductive Contribution
  | withholding (w : Withholding) | notice (k : NoticeKind) (n : Fosnr)
  | label (l : LabelInterstitial) | media (m : Media) | engagement (r : LimitReason)
  deriving DecidableEq, Repr
/-- `ActionSpec::complete`. -/
def Action.complete (c : Ctx) : Action → Option Contribution
  | .drop r => some (.withholding (.drop r))
  | .tombstone r => some (.withholding (.tombstone r))
  | .media m => some (.media m)
  | .limit r => some (.engagement r)
  | .soft n => c.post.map fun p => .notice .soft (fosnr n p.labels)
  | .appeal ns => c.post.bind fun p =>
      (ns.find? (p.labels.has ·.label)).map fun n => .notice .appeal (fosnr n p.labels)
  | .label .PublicInterest => c.post.bind fun p => (publicInterest p.labels).map .label
  | .label .EmergencyDynamic => c.post.bind fun p => (emergency p.labels).map .label

def ActionKind.bucket : ActionKind → Bucket
  | .Appealable | .Drop | .Tombstone => .Withholding
  | .LabelInterstitial | .MediaRestriction | .SoftIntervention => .Media
  | .LimitedEngagement => .Engagement

/-- `Decision` and the terminal verdict of `Folded`. -/
structure Folded where
  label : Option (Decided LabelInterstitial) := none
  media : Option (Decided Media) := none
  engagement : Option (Decided Limits) := none
  onWithholding : Hydrators := 0
  onMedia : Hydrators := 0
  onEngagement : Hydrators := 0
  terminal : Option Verdict := none
  deriving DecidableEq

def Folded.suppresses (s : Folded) : ActionKind → Bool
  | .LabelInterstitial => s.label.isSome
  | .MediaRestriction => s.media.isSome
  | .SoftIntervention => s.label.isSome || s.media.isSome
  | _ => false
def Folded.admits (s : Folded) (k : ActionKind) : Bool :=
  !(match k with
    | .LabelInterstitial => s.label.isSome | .MediaRestriction => s.media.isSome
    | .LimitedEngagement => s.engagement.isSome | _ => false) && !s.suppresses k
def Folded.admit (s : Folded) (b : Bucket) (f : Hydrators) : Folded :=
  match b with
  | .Withholding => { s with onWithholding := s.onWithholding ||| f }
  | .Media => { s with onMedia := s.onMedia ||| f }
  | .Engagement => { s with onEngagement := s.onEngagement ||| f }
def Folded.apply (s : Folded) (id : RuleId) : Contribution → Folded
  | .withholding w => { s with terminal := some (.Withheld ⟨w, id⟩) }
  | .notice k n => { s with terminal := some (.Fosnr k ⟨n, id⟩) }
  | .label l => { s with label := some ⟨l, id⟩ }
  | .media m => { s with media := some ⟨m, id⟩ }
  | .engagement r => { s with engagement := match s.engagement with
      | none => some ⟨⟨r, []⟩, id⟩ | some d => some { d with value := d.value.add r } }

/-- `Decision::step` for a rule whose truth value is `t`. -/
def Folded.step (s : Folded) (c : Ctx) (r : Rule) (t : Truth) : Folded :=
  let k := r.action.kind
  let s' := match t with
    | .unknown _ f => if s.admits k then s.admit k.bucket f else s
    | _ => s
  if t.resolves && !s.suppresses k then
    match r.action.complete c with | some x => s'.apply r.id x | none => s'
  else s'

/-- `fold_uncompiled`. The loop stops at the first terminal verdict. -/
def foldRules (c : Ctx) (rs : List Rule) (s : Folded) : Folded :=
  rs.foldl (fun s r => if s.terminal.isSome then s else s.step c r (r.truth c)) s

/-- Kinds in descending severity. `Policy::gated` sorts rules by it, and the sort is stable. -/
def bySeverity : List ActionKind :=
  [.Appealable, .Drop, .Tombstone, .LabelInterstitial, .MediaRestriction, .SoftIntervention,
   .LimitedEngagement]
def rank (rs : List Rule) : List Rule :=
  bySeverity.flatMap fun k => rs.filter (·.action.kind == k)

/-- `Defaults::relied_on_by`. -/
def Folded.reliedOn (s : Folded) : Verdict → Hydrators
  | .Withheld _ | .Fosnr .appeal _ => s.onWithholding
  | .Fosnr .soft _ => s.onWithholding ||| s.onMedia
  | .Shown .. => s.onWithholding ||| s.onMedia ||| s.onEngagement
def Folded.verdict (s : Folded) : Verdict := s.terminal.getD (.Shown s.label s.media s.engagement)

inductive Lookup | Tweet | Author | SharedTweet | SharedAuthor
  deriving DecidableEq, Repr
inductive Deletion | Deleted | BounceDeleted
  deriving DecidableEq, Repr
/-- `models/verdict.rs:Evaluation`. -/
inductive Evaluation
  | Complete (v : Verdict) (defaults : Hydrators)
  | Partial (v : Verdict) (defaults : Hydrators)
  | NotFound (l : Lookup) | Deleted (d : Deletion) | Failed (l : Lookup)
  deriving DecidableEq, Repr
def notFound : Verdict := .Withheld ⟨.drop .UnspecifiedReason, .NotFound⟩
def lookupFailed : Verdict := .Withheld ⟨.drop .UnspecifiedReason, .LookupFailed⟩
def Evaluation.verdict : Evaluation → Verdict
  | Complete v _ | Partial v _ => v
  | NotFound _ | Deleted _ => _root_.Visibility.notFound
  | Failed _ => lookupFailed
def Evaluation.defaults : Evaluation → Hydrators
  | Complete _ d | Partial _ d => d | _ => 0

/-- `finish`. -/
def finish (s : Folded) (failed : Hydrators) : Evaluation :=
  if hasMustHave failed then .Partial s.verdict (s.reliedOn s.verdict)
  else .Complete s.verdict (s.reliedOn s.verdict)

/-- The nodes a list of rules reads. -/
def reads (rs : List Rule) : Hydrators := (rs.map Rule.requirements).foldr (· ||| ·) 0
/-- `RuleContext::for_post_author`. -/
def Ctx.authorView (c : Ctx) (us : List Rule) : Ctx :=
  { c with quote := none, post := none, failed := c.failed &&& reads us }

/-- `PostPolicy::fold_post`: author rules, then post rules from the state they leave. -/
def PostRules.evaluate (p : PostRules) (c : Ctx) : Evaluation :=
  let s := foldRules (c.authorView p.user) (rank p.user) {}
  finish (if s.terminal.isSome then s else foldRules c (rank p.post) s) c.failed
/-- `AdmittedUser::evaluate`: only the author rules. -/
def PostRules.evaluateUser (p : PostRules) (c : Ctx) : Evaluation :=
  finish (foldRules { c with post := none } (rank p.user) {}) c.failed

-- BEGIN GENERATED rules
def HAS_NSFW_MEDIA_LABEL : Cond := .any [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (pst (.TweetHasLabel .NSFW_HIGH_RECALL)), (pst (.TweetHasLabel .GORE_AND_VIOLENCE_HIGH_PRECISION))]

def IS_NSFW_FLAGGED : Cond := .any [(usr .AuthorIsNsfwUser), (usr .AuthorIsNsfwAdmin), (pst .TweetNsfwUserFlag), (pst .TweetNsfwAdminFlag)]

def HAS_NSFW_TEXT_OR_CARD_LABEL : Cond := .any [(pst (.TweetHasLabel .NSFW_TEXT)), (pst (.TweetHasLabel .NSFW_CARD_IMAGE))]

def IS_NSFW_ADMIN : Cond := .any [(usr .AuthorIsNsfwAdmin), (pst .TweetNsfwAdminFlag)]

def IS_NSFW_USER : Cond := .any [(usr .AuthorIsNsfwUser), (pst .TweetNsfwUserFlag)]

def TWEET_IS_NSFW_FLAGGED : Cond := .any [(pst .TweetNsfwAdminFlag), (pst .TweetNsfwUserFlag)]

def IS_NSFW_SENSITIVE_TWEET : Cond := .any [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (pst (.TweetHasLabel .NSFW_HIGH_RECALL)), (pst (.TweetHasLabel .NSFW_TEXT)), (pst (.TweetHasLabel .NSFW_TEXT_HIGH_PRECISION)), (pst (.TweetHasLabel .NSFW_VIDEO)), (pst .TweetNsfwAdminFlag), (pst .TweetNsfwUserFlag)]

def IS_NSFW_SENSITIVE_AUTHOR : Cond := .any [(usr (.AuthorHasLabel .NsfwAvatarImage)), (usr (.AuthorHasLabel .NsfwBannerImage)), (usr (.AuthorHasLabel .NsfwHighPrecision)), (usr (.AuthorHasLabel .NsfwHighRecall)), (usr (.AuthorHasLabel .NsfwNearPerfect)), (usr .AuthorIsNsfwAdmin), (usr .AuthorIsNsfwUser)]

def HAS_FOSNR_LABEL : Cond := .any [(pst (.TweetHasLabel .FOSNR_HATEFUL_CONDUCT)), (pst (.TweetHasLabel .FOSNR_VIOLENT_SPEECH)), (pst (.TweetHasLabel .FOSNR_ABUSE)), (pst (.TweetHasLabel .FOSNR_CIVIC_INTEGRITY)), (pst (.TweetHasLabel .FOSNR_ABUSE_INSULTS))]

def VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES : Cond := .all [(usr (.RequestCountryIn .AgeVerification)), (.no (pst .ViewerAgeVerified))]

def VIEWER_IS_NOT_AGE_VERIFIED_IN_TOMBSTONE_COUNTRIES : Cond := .all [(usr (.RequestCountryIn .Tombstone)), (.no (pst .ViewerAgeVerified))]

def VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED : Cond := .no (.any [(pst .ViewerIsConversationRootAuthor), (pst .ViewerIsInvitedToConversation)])

def SAFE_SEARCH_ACTIVE : Cond := .all [(usr .ViewerOptInSafeSearch), (.no (usr .SearchQueryScopedToAuthor))]

def SUSPENDED_AUTHOR_DROP : Rule :=
  ⟨.SuspendedAuthor, .NonAuthors, .all [(usr .AuthorIsSuspended)], .drop .AuthorIsSuspended⟩

def DEACTIVATED_AUTHOR_DROP : Rule :=
  ⟨.DeactivatedAuthor, .NonAuthors, .all [(usr .AuthorIsDeactivated)], .drop .AuthorIsDeactivated⟩

def ERASED_AUTHOR_DROP_INACTIVE : Rule :=
  ⟨.ErasedAuthor, .NonAuthors, .all [(usr .AuthorIsErased)], .drop .AuthorAccountIsInactive⟩

def OFFBOARDED_AUTHOR_DROP_INACTIVE : Rule :=
  ⟨.OffboardedAuthor, .NonAuthors, .all [(usr .AuthorIsOffboarded)], .drop
    .AuthorAccountIsInactive⟩

def PROTECTED_AUTHOR_DROP : Rule :=
  ⟨.ProtectedAuthor, .NonFollowers, .all [(usr .AuthorIsProtected)], .drop .AuthorIsProtected⟩

def VIEWER_BLOCKS_AUTHOR_DROP : Rule :=
  ⟨.ViewerBlocksAuthor, .Everyone, .all [(.no (usr .ViewerLoggedOut)), (usr .ViewerBlocksAuthor)],
    .drop .ViewerBlocksAuthor⟩

def VIEWER_MUTES_AUTHOR_DROP : Rule :=
  ⟨.ViewerMutesAuthor, .Everyone, .all [(.no (usr .ViewerLoggedOut)), (usr .ViewerMutesAuthor)],
    .drop .ViewerMutesAuthor⟩

def VIEWER_MUTES_RETWEETS_DROP_UNSPECIFIED : Rule :=
  ⟨.ViewerMutesRetweets, .Everyone, .all [(.no (usr .ViewerLoggedOut)), (pst .TweetIsRetweet),
    (pst .ViewerMutesRetweetsFromAuthor)], .drop .UnspecifiedReason⟩

def QUOTED_VIEWER_MUTES_AUTHOR_NOT_FOLLOWING_DROP : Rule :=
  ⟨.QuotedViewerMutesAuthorNotFollowing, .NonAuthors, .all [(.no (usr .ViewerLoggedOut)), (usr
    .ViewerMutesAuthor), (.no (usr .ViewerFollowsAuthor))], .drop .ViewerMutesAuthor⟩

def QUOTED_AUTHOR_BLOCKS_QUOTING_AUTHOR_DROP_AUTHOR_BLOCK_VIEWER : Rule :=
  ⟨.QuotedAuthorBlocksQuotingAuthor, .Everyone, .all [(.no (usr .IsSelfQuote)), (usr
    .AuthorBlocksOuterAuthor)], .drop .AuthorBlockViewer⟩

def PROTECTED_QUOTED_AUTHOR_DROP : Rule :=
  ⟨.ProtectedQuotedAuthor, .Everyone, .all [(.no (usr .IsSelfQuote)), (.no (usr
    .OuterAuthorFollowsAuthor)), (usr .AuthorIsProtected)], .drop .AuthorIsProtected⟩

def DEACTIVATED_VIEWER_DROP_UNSPECIFIED : Rule :=
  ⟨.DeactivatedViewer, .NonAuthors, .all [(usr .ViewerIsDeactivated)], .drop .UnspecifiedReason⟩

def SUSPENDED_VIEWER_DROP_UNSPECIFIED : Rule :=
  ⟨.SuspendedViewer, .NonAuthors, .all [(usr .ViewerIsSuspended)], .drop .UnspecifiedReason⟩

def NO_CONFIRMED_EMAIL_DROP_UNSPECIFIED : Rule :=
  ⟨.NoConfirmedEmail, .NonFollowers, .all [(usr .ViewerFiltersNoConfirmedEmail), (.no (usr
    .AuthorHasConfirmedEmail))], .drop .UnspecifiedReason⟩

def NO_CONFIRMED_PHONE_DROP_UNSPECIFIED : Rule :=
  ⟨.NoConfirmedPhone, .NonFollowers, .all [(usr .ViewerFiltersNoConfirmedPhone), (.no (usr
    .AuthorHasVerifiedPhone))], .drop .UnspecifiedReason⟩

def NO_DEFAULT_PROFILE_IMAGE_DROP_UNSPECIFIED : Rule :=
  ⟨.NoDefaultProfileImage, .NonFollowers, .all [(usr .ViewerFiltersDefaultProfileImage), (usr
    .AuthorHasDefaultProfileImage)], .drop .UnspecifiedReason⟩

def NO_NEW_USERS_DROP_UNSPECIFIED : Rule :=
  ⟨.NoNewUsers, .NonFollowers, .all [(usr .ViewerFiltersNewUsers), (usr .AuthorIsNewAccount)],
    .drop .UnspecifiedReason⟩

def NO_NOT_FOLLOWED_BY_DROP_UNSPECIFIED : Rule :=
  ⟨.NoNotFollowedBy, .NonFollowers, .all [(usr .ViewerFiltersNotFollowedBy), (.no (usr
    .AuthorFollowsViewer))], .drop .UnspecifiedReason⟩

def ONLY_PEOPLE_I_FOLLOW_DROP_UNSPECIFIED : Rule :=
  ⟨.OnlyPeopleIFollow, .NonFollowers, .all [(usr .ViewerMentionFilterIsFollowing)], .drop
    .UnspecifiedReason⟩

def NSFW_USER_AUTHOR_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwUserAuthor, .NonAuthors, .all [(usr .AuthorIsNsfwUser)], .drop .ContainNsfwMedia⟩

def NSFW_ADMIN_AUTHOR_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwAdminAuthor, .NonAuthors, .all [(usr .AuthorIsNsfwAdmin)], .drop .ContainNsfwMedia⟩

def NSFW_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.NsfwHighRecallUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .NsfwHighRecall))], .drop
    .UnspecifiedReason⟩

def NSFW_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.NsfwHighPrecisionUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .NsfwHighPrecision))],
    .drop .UnspecifiedReason⟩

def NSFW_AVATAR_IMAGE_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.NsfwAvatarImageUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .NsfwAvatarImage))], .drop
    .UnspecifiedReason⟩

def NSFW_BANNER_IMAGE_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.NsfwBannerImageUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .NsfwBannerImage))], .drop
    .UnspecifiedReason⟩

def NSFW_NEAR_PERFECT_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.NsfwNearPerfectUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .NsfwNearPerfect))], .drop
    .UnspecifiedReason⟩

def SPAM_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.SpamHighRecallUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .SpamHighRecall))], .drop
    .UnspecifiedReason⟩

def COMPROMISED_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.CompromisedUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .Compromised))], .drop
    .UnspecifiedReason⟩

def READ_ONLY_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.ReadOnlyUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .ReadOnly))], .drop
    .UnspecifiedReason⟩

def IMPERSONATION_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.ImpersonationHighPrecisionUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel
    .ImpersonationHighPrecision))], .drop .UnspecifiedReason⟩

def ABUSIVE_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.AbusiveHighRecallUserLabel, .NonFollowers, .all [(usr (.AuthorHasLabel .AbusiveHighRecall))],
    .drop .UnspecifiedReason⟩

def DO_NOT_AMPLIFY_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.DoNotAmplifyUserLabel, .NonFollowers, .all [(usr (.AuthorHasLabel .DoNotAmplify))], .drop
    .UnspecifiedReason⟩

def NOT_GRADUATED_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.NotGraduatedUserLabel, .NonFollowers, .all [(usr (.AuthorHasLabel .NotGraduated))], .drop
    .UnspecifiedReason⟩

def AGATHA_SPAM_TOP_USER_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.AgathaSpamTopUserUserLabel, .NonFollowers, .all [(usr (.AuthorHasLabel .AgathaSpamTopUser))],
    .drop .UnspecifiedReason⟩

def ENGAGEMENT_SPAMMER_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.EngagementSpammerUserLabel, .NonFollowers, .all [(usr (.AuthorHasLabel .EngagementSpammer))],
    .drop .UnspecifiedReason⟩

def BLINK_WORST_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.BlinkWorstUserLabel, .NonFollowers, .all [(usr (.AuthorHasLabel .BlinkWorst)), (usr
    .ViewerHasUqfEnabled), (.no (usr .ViewerHasBlinkLabel))], .drop .UnspecifiedReason⟩

def DOWNRANK_SPAM_REPLY_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.DownrankSpamReplyUserLabel, .NonFollowers, .all [(usr (.AuthorHasLabel .DownrankSpamReply))],
    .drop .UnspecifiedReason⟩

def FOSNR_AUTHOR_VIOLATIONS : List Notice :=
  [⟨.FOSNR_ABUSE, .ABUSE, 3⟩,
   ⟨.FOSNR_CIVIC_INTEGRITY, .CIVIC_INTEGRITY, 3⟩,
   ⟨.FOSNR_HATEFUL_CONDUCT, .HATEFUL_CONDUCT, 3⟩,
   ⟨.FOSNR_VIOLENT_SPEECH, .VIOLENT_SPEECH, 3⟩,
   ⟨.FOSNR_ABUSE_INSULTS, .ABUSE, 1⟩]

def FILTER_ALL_DROP_UNSPECIFIED : Rule :=
  ⟨.FilterAll, .Everyone, .all [], .drop .UnspecifiedReason⟩

def ONLY_PEOPLE_I_FOLLOW_OUTSIDE_COMMUNITY_DROP_UNSPECIFIED : Rule :=
  ⟨.OnlyPeopleIFollowOutsideCommunity, .NonFollowers, .all [(usr .ViewerMentionFilterIsFollowing),
    (.no (pst .TweetIsCommunityTweet))], .drop .UnspecifiedReason⟩

def MUTED_KEYWORD_DROP_UNSPECIFIED : Rule :=
  ⟨.MutedKeyword, .NonAuthors, .any [(pst .ViewerHasMatchingMutedKeyword), (.all [(pst
    .ViewerHasMatchingMutedKeywordExcludingFollowed), (.no (usr .ViewerFollowsAuthor))])], .drop
    .UnspecifiedReason⟩

def PDNA_DROP_SAFETY_RESULT : Rule :=
  ⟨.Pdna, .NonAuthors, .all [(pst (.TweetHasLabel .PDNA))], .drop .NsfwHighPrecisionSafetyResult⟩

def BOUNCE_DROP_BOUNCED : Rule :=
  ⟨.Bounce, .NonAuthors, .all [(pst (.TweetHasLabel .BOUNCE))], .drop .TweetIsBounced⟩

def BOUNCE_QUOTED_TOMBSTONE_BOUNCED : Rule :=
  ⟨.BounceQuoted, .Everyone, .all [(usr .IsQuotedInnerTweet), (pst (.TweetHasLabel .BOUNCE))],
    .tombstone .Bounced⟩

def SPAM_DROP_UNDESIRABLE : Rule :=
  ⟨.Spam, .NonAuthors, .all [(pst (.TweetHasLabel .SPAM))], .drop .PossiblyUndesirable⟩

def FOR_EMERGENCY_USE_ONLY_DROP_UNSPECIFIED : Rule :=
  ⟨.ForEmergencyUseOnly, .Everyone, .all [(pst (.TweetHasLabel .FOR_EMERGENCY_USE_ONLY))], .drop
    .UnspecifiedReason⟩

def FOR_EMERGENCY_USE_ONLY_LABEL_INTERSTITIAL : Rule :=
  ⟨.ForEmergencyUseOnly, .Everyone, .all [(pst (.TweetHasLabel .FOR_EMERGENCY_USE_ONLY))], .label
    .EmergencyDynamic⟩

def PUBLIC_INTEREST_LABEL_INTERSTITIAL : Rule :=
  ⟨.PublicInterest, .Everyone, .all [(pst (.TweetCreatedAfter 1554076800000)), (.any [(pst
    (.TweetHasLabel .LOW_QUALITY)), (pst (.TweetHasLabel .MISINFO_CIVIC)), (pst (.TweetHasLabel
    .MISINFO_GENERIC)), (pst (.TweetHasLabel .MISINFO_MEDICAL)), (pst (.TweetHasLabel
    .MISINFO_CRISIS)), (pst (.TweetHasLabel .IPI_DEVELOPMENT_ONLY))])], .label .PublicInterest⟩

def FOSNR_HATEFUL_CONDUCT_DROP_UNDESIRABLE : Rule :=
  ⟨.FosnrHatefulConduct, .NonAuthors, .all [(pst (.TweetHasLabel .FOSNR_HATEFUL_CONDUCT))], .drop
    .PossiblyUndesirable⟩

def FOSNR_VIOLENT_SPEECH_DROP_UNDESIRABLE : Rule :=
  ⟨.FosnrViolentSpeech, .NonAuthors, .all [(pst (.TweetHasLabel .FOSNR_VIOLENT_SPEECH))], .drop
    .PossiblyUndesirable⟩

def FOSNR_ABUSE_DROP_UNDESIRABLE : Rule :=
  ⟨.FosnrAbuse, .NonAuthors, .all [(pst (.TweetHasLabel .FOSNR_ABUSE))], .drop
    .PossiblyUndesirable⟩

def FOSNR_CIVIC_INTEGRITY_DROP_UNDESIRABLE : Rule :=
  ⟨.FosnrCivicIntegrity, .NonAuthors, .all [(pst (.TweetHasLabel .FOSNR_CIVIC_INTEGRITY))], .drop
    .PossiblyUndesirable⟩

def FOSNR_ABUSE_INSULTS_DROP_UNDESIRABLE : Rule :=
  ⟨.FosnrAbuseInsults, .NonAuthors, .all [(pst (.TweetHasLabel .FOSNR_ABUSE_INSULTS))], .drop
    .PossiblyUndesirable⟩

def FOSNR_ABUSE_INSULTS_SOFT_INTERVENTION_ABUSE : Rule :=
  ⟨.FosnrAbuseInsults, .NonAuthors, .all [(pst (.TweetHasLabel .FOSNR_ABUSE_INSULTS)), (usr
    (.ClientHas .FosnrRules))], .soft ⟨.FOSNR_ABUSE_INSULTS, .ABUSE, 1⟩⟩

def FOSNR_ABUSE_INSULTS_NON_FOLLOWER_DROP_UNDESIRABLE : Rule :=
  ⟨.FosnrAbuseInsultsNonFollower, .NonFollowers, .all [(pst (.TweetHasLabel
    .FOSNR_ABUSE_INSULTS)), (usr (.ClientHas .FosnrRules))], .drop .PossiblyUndesirable⟩

def FOSNR_ABUSE_INSULTS_FOLLOWER_SOFT_INTERVENTION_ABUSE : Rule :=
  ⟨.FosnrAbuseInsultsFollower, .NonAuthors, .all [(pst (.TweetHasLabel .FOSNR_ABUSE_INSULTS)),
    (usr .ViewerFollowsAuthor), (usr (.ClientHas .FosnrRules))], .soft ⟨.FOSNR_ABUSE_INSULTS,
    .ABUSE, 1⟩⟩

def FOSNR_AUTHOR_APPEALABLE : Rule :=
  ⟨.FosnrAuthor, .OnlyAuthor, .all [(usr (.ClientHas .FosnrRules)), HAS_FOSNR_LABEL], .appeal
    FOSNR_AUTHOR_VIOLATIONS⟩

def FOSNR_FALLBACK_DROP_UNDESIRABLE : Rule :=
  ⟨.FosnrFallback, .Everyone, .all [(usr (.ClientHas .FosnrFallbackDrops)), HAS_FOSNR_LABEL],
    .drop .PossiblyUndesirable⟩

def NULLCASTED_TWEET_DROP : Rule :=
  ⟨.NullcastedTweet, .Everyone, .all [(pst .TweetIsNullcast), (.no (pst .TweetIsRetweet)), (.no
    (pst .TweetIsCommunityTweet))], .drop .TweetIsNullcast⟩

def STALE_TWEET_DROP_UNSPECIFIED : Rule :=
  ⟨.StaleTweet, .Everyone, .all [(pst .TweetIsSupersededEdit), (.no (usr .IsQuotedInnerTweet)),
    (.no (pst .TweetIsRetweet)), (.no (usr .IsSourceTweet))], .drop .UnspecifiedReason⟩

def STALE_TWEET_LIMITED_ENGAGEMENT : Rule :=
  ⟨.StaleTweet, .Everyone, .all [(pst .TweetIsSupersededEdit), (usr (.ClientHas
    .StaleTweetLimits))], .limit .StaleTweet⟩

def LEGAL_TAKEDOWN_DROP_UNSPECIFIED : Rule :=
  ⟨.LegalTakedown, .NonAuthors, .all [(pst .TweetLegalTakedownInRequestCountry)], .drop
    .UnspecifiedReason⟩

def LOCAL_LAWS_TAKEDOWN_DROP_UNSPECIFIED : Rule :=
  ⟨.LocalLawsTakedown, .NonAuthors, .all [(pst .TweetLocalLawsTakedownInRequestCountry)], .drop
    .UnspecifiedReason⟩

def REGULATED_GOODS_GAMBLING_DROP_LOCAL_LAWS_WITHHELD : Rule :=
  ⟨.RegulatedGoodsGambling, .NonAuthors, .all [(usr (.RuleSwitchEnabled .RegulatedGoodsGambling)),
    (pst (.TweetHasLabel .REGULATED_GOODS_GAMBLING))], .drop .LocalLawsWithheld⟩

def ARTICLE_TWEET_CONTENT_DROP_UNSPECIFIED : Rule :=
  ⟨.ArticleTweetContent, .Everyone, .all [(pst .TweetHasArticle), (.no (pst
    .TweetArticleIsPublished))], .drop .UnspecifiedReason⟩

def PROTECTED_COMMUNITY_TWEET_DROP_UNSPECIFIED : Rule :=
  ⟨.ProtectedCommunityTweet, .NonAuthors, .all [(pst .TweetIsCommunityTweet), (usr
    .AuthorIsProtected)], .drop .UnspecifiedReason⟩

def HIDDEN_COMMUNITY_TWEET_DROP_UNSPECIFIED : Rule :=
  ⟨.HiddenCommunityTweet, .NonAuthors, .all [(pst .TweetIsCommunityTweet), (pst
    .TweetCommunityTweetIsHidden), (.no (pst .ViewerIsCommunityModerator))], .drop
    .UnspecifiedReason⟩

def AUTHOR_REMOVED_COMMUNITY_TWEET_DROP_UNSPECIFIED : Rule :=
  ⟨.AuthorRemovedCommunityTweet, .NonAuthors, .all [(pst .TweetIsCommunityTweet), (pst
    .TweetCommunityTweetAuthorIsRemoved), (.no (pst .ViewerIsCommunityModerator))], .drop
    .UnspecifiedReason⟩

def SENSITIVE_VIEWER_LOGGED_OUT_DROP_MEDIA_LABEL : Rule :=
  ⟨.SensitiveViewerLoggedOut, .NonAuthors, .all [(usr .ViewerLoggedOut), (pst .TweetHasMedia),
    HAS_NSFW_MEDIA_LABEL], .drop .NsfwViewerLoggedOut⟩

def SENSITIVE_VIEWER_LOGGED_OUT_DROP_NSFW_FLAG : Rule :=
  ⟨.SensitiveViewerLoggedOut, .NonAuthors, .all [(usr .ViewerLoggedOut), (pst .TweetHasMedia),
    (.no (pst .TweetIsRetweet)), IS_NSFW_FLAGGED], .drop .NsfwViewerLoggedOut⟩

def SENSITIVE_VIEWER_LOGGED_OUT_DROP_TEXT_OR_CARD_LABEL : Rule :=
  ⟨.SensitiveViewerLoggedOut, .NonAuthors, .all [(usr .ViewerLoggedOut),
    HAS_NSFW_TEXT_OR_CARD_LABEL], .drop .NsfwViewerLoggedOut⟩

def SENSITIVE_VIEWER_UNDERAGE_DROP_MEDIA_LABEL : Rule :=
  ⟨.SensitiveViewerUnderage, .NonAuthors, .all [(usr .ViewerUnderage), (pst .TweetHasMedia),
    HAS_NSFW_MEDIA_LABEL], .drop .NsfwViewerIsUnderage⟩

def SENSITIVE_VIEWER_UNDERAGE_DROP_NSFW_FLAG : Rule :=
  ⟨.SensitiveViewerUnderage, .NonAuthors, .all [(usr .ViewerUnderage), (pst .TweetHasMedia), (.no
    (pst .TweetIsRetweet)), IS_NSFW_FLAGGED], .drop .NsfwViewerIsUnderage⟩

def SENSITIVE_VIEWER_UNDERAGE_DROP_TEXT_OR_CARD_LABEL : Rule :=
  ⟨.SensitiveViewerUnderage, .NonAuthors, .all [(usr .ViewerUnderage),
    HAS_NSFW_TEXT_OR_CARD_LABEL], .drop .NsfwViewerIsUnderage⟩

def SENSITIVE_VIEWER_NO_STATED_AGE_DROP_MEDIA_LABEL : Rule :=
  ⟨.SensitiveViewerNoStatedAge, .NonAuthors, .all [(usr .ViewerNoStatedAge), (usr
    (.ViewerAccountOrRequestCountryIn .NsfwGating)), (pst .TweetHasMedia), HAS_NSFW_MEDIA_LABEL],
    .drop .NsfwViewerHasNoStatedAge⟩

def SENSITIVE_VIEWER_NO_STATED_AGE_DROP_NSFW_FLAG : Rule :=
  ⟨.SensitiveViewerNoStatedAge, .NonAuthors, .all [(usr .ViewerNoStatedAge), (usr
    (.ViewerAccountOrRequestCountryIn .NsfwGating)), (pst .TweetHasMedia), (.no (pst
    .TweetIsRetweet)), IS_NSFW_FLAGGED], .drop .NsfwViewerHasNoStatedAge⟩

def SENSITIVE_VIEWER_NO_STATED_AGE_DROP_TEXT_OR_CARD_LABEL : Rule :=
  ⟨.SensitiveViewerNoStatedAge, .NonAuthors, .all [(usr .ViewerNoStatedAge), (usr
    (.ViewerAccountOrRequestCountryIn .NsfwGating)), HAS_NSFW_TEXT_OR_CARD_LABEL], .drop
    .NsfwViewerHasNoStatedAge⟩

def NSFW_SENSITIVE_VIEWER_TWEET_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwSensitiveViewerTweet, .NonAuthors, .all [(.no (usr .ViewerAllowsSensitiveMedia)),
    IS_NSFW_SENSITIVE_TWEET], .drop .ContainNsfwMedia⟩

def NSFW_SENSITIVE_VIEWER_USER_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwSensitiveViewerUser, .NonAuthors, .all [(.no (usr .ViewerAllowsSensitiveMedia)),
    IS_NSFW_SENSITIVE_AUTHOR], .drop .ContainNsfwMedia⟩

def EXCLUSIVE_TWEET_DROP_LOGGED_OUT : Rule :=
  ⟨.ExclusiveTweet, .Everyone, .all [(pst .TweetHasExclusiveContent), (usr .ViewerLoggedOut)],
    .drop .ExclusiveTweet⟩

def EXCLUSIVE_TWEET_DROP_RETWEET : Rule :=
  ⟨.ExclusiveTweet, .Everyone, .all [(pst .TweetHasExclusiveContent), (.no (pst
    .ViewerIsConversationAuthor)), (.no (pst .ViewerSuperFollowsAuthor)), (pst .TweetIsRetweet)],
    .drop .ExclusiveTweet⟩

def EXCLUSIVE_TWEET_DROP_NON_SUPER_FOLLOWER : Rule :=
  ⟨.ExclusiveTweet, .NonAuthors, .all [(pst .TweetHasExclusiveContent), (.no (pst
    .ViewerIsConversationAuthor)), (.no (pst .ViewerSuperFollowsAuthor))], .drop .ExclusiveTweet⟩

def ALL_EXCLUSIVE_TWEETS_DROP : Rule :=
  ⟨.AllExclusiveTweets, .Everyone, .all [(pst .TweetHasExclusiveContent)], .drop .ExclusiveTweet⟩

def AUTHOR_BLOCKS_VIEWER_EXCLUSIVE_CONTENT_DROP_UNSPECIFIED : Rule :=
  ⟨.AuthorBlocksViewerExclusiveContent, .NonAuthors, .all [(usr .ViewerIsBlockedByAuthor), (pst
    .TweetHasExclusiveContent)], .drop .UnspecifiedReason⟩

def CREATOR_TWEET_NSFW_DROP_NSFW_MEDIA : Rule :=
  ⟨.CreatorTweetNsfw, .NonAuthors, .all [(pst .TweetHasMedia), (pst (.TweetHasLabel
    .NSFW_HIGH_PRECISION)), (pst .TweetHasExclusiveContent)], .drop .ContainNsfwMedia⟩

def TRUSTED_FRIENDS_TWEET_DROP_UNSPECIFIED : Rule :=
  ⟨.TrustedFriendsTweet, .NonAuthors, .all [(pst .TweetIsTrustedFriendsTweet), (.no (pst
    .ViewerIsTrustedFriendsListMemberOrOwner))], .drop .UnspecifiedReason⟩

def ALL_TRUSTED_FRIENDS_TWEETS_DROP : Rule :=
  ⟨.AllTrustedFriendsTweets, .Everyone, .all [(pst .TweetIsTrustedFriendsTweet)], .drop
    .TrustedFriendsTweet⟩

def NSFW_HIGH_PRECISION_BLUR_NUDITY : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (pst
    (.TweetCreatedAfter 1705536000000)), (.no (usr .ViewerAllowsSensitiveMedia))], .media (.blur
    .Nudity false)⟩

def NSFW_HIGH_PRECISION_BLUR_SENSITIVE : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (.no (pst
    (.TweetCreatedAfter 1705536000000))), (.no (usr .ViewerAllowsSensitiveMedia))], .media (.blur
    .Sensitive false)⟩

def NSFW_HIGH_PRECISION_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION))], .drop
    .ContainNsfwMedia⟩

def NSFW_HIGH_PRECISION_TOMBSTONE_LOCAL_REGULATIONS : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (usr
    (.RequestCountryIn .LocalRegulations))], .tombstone .LocalRegulations⟩

def NSFW_HIGH_PRECISION_TOMBSTONE_AGE_VERIFICATION : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (usr
    (.ClientVerifyBlurSupportIs .Unsupported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_TOMBSTONE_COUNTRIES], .tombstone
    .SensitiveViewerAgeVerification⟩

def NSFW_HIGH_PRECISION_TOMBSTONE_UPDATE_APP_IOS : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (usr
    (.ClientVerifyBlurSupportIs .IosNeedsUpdate)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_TOMBSTONE_COUNTRIES], .tombstone .UpdateAppIos⟩

def NSFW_HIGH_PRECISION_TOMBSTONE_UPDATE_APP_ANDROID : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (usr
    (.ClientVerifyBlurSupportIs .AndroidNeedsUpdate)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_TOMBSTONE_COUNTRIES], .tombstone .UpdateAppAndroid⟩

def NSFW_HIGH_PRECISION_BLUR_SENSITIVE_AGE_PROMPT : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (.no (pst
    (.TweetCreatedAfter 1705536000000))), (usr (.ClientVerifyBlurSupportIs .Supported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .media (.blur .Sensitive true)⟩

def NSFW_HIGH_PRECISION_BLUR_SENSITIVE_ALL_USERS : Rule :=
  ⟨.NsfwHighPrecision, .Everyone, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (.no (pst
    (.TweetCreatedAfter 1705536000000))), (.no (usr .ViewerAllowsSensitiveMedia)), (usr
    (.ClientHas .ModernBlur))], .media (.blur .Sensitive false)⟩

def NSFW_HIGH_PRECISION_BLUR_NUDITY_AGE_PROMPT : Rule :=
  ⟨.NsfwHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (pst
    (.TweetCreatedAfter 1705536000000)), (usr (.ClientVerifyBlurSupportIs .Supported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .media (.blur .Nudity true)⟩

def NSFW_HIGH_PRECISION_BLUR_NUDITY_ALL_USERS : Rule :=
  ⟨.NsfwHighPrecision, .Everyone, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (pst
    (.TweetCreatedAfter 1705536000000)), (.no (usr .ViewerAllowsSensitiveMedia)), (usr (.ClientHas
    .ModernBlur))], .media (.blur .Nudity false)⟩

def NSFW_HIGH_PRECISION_LEGACY_INTERSTITIAL : Rule :=
  ⟨.NsfwHighPrecision, .Everyone, .all [(pst (.TweetHasLabel .NSFW_HIGH_PRECISION)), (.no (usr
    (.ClientHas .ModernBlur)))], .media .legacyNsfw⟩

def GORE_AND_VIOLENCE_HIGH_PRECISION_BLUR : Rule :=
  ⟨.GoreAndViolenceHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION)), (.no (usr .ViewerAllowsSensitiveMedia))], .media (.blur
    .Violence false)⟩

def GORE_AND_VIOLENCE_HIGH_PRECISION_DROP_NSFW_MEDIA : Rule :=
  ⟨.GoreAndViolenceHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION))], .drop .ContainNsfwMedia⟩

def GORE_AND_VIOLENCE_HIGH_PRECISION_TOMBSTONE_UPDATE_APP_IOS : Rule :=
  ⟨.GoreAndViolenceHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION)), (usr (.ClientVerifyBlurSupportIs .IosNeedsUpdate)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_TOMBSTONE_COUNTRIES], .tombstone .UpdateAppIos⟩

def GORE_AND_VIOLENCE_HIGH_PRECISION_TOMBSTONE_UPDATE_APP_ANDROID : Rule :=
  ⟨.GoreAndViolenceHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION)), (usr (.ClientVerifyBlurSupportIs .AndroidNeedsUpdate)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_TOMBSTONE_COUNTRIES], .tombstone .UpdateAppAndroid⟩

def GORE_AND_VIOLENCE_HIGH_PRECISION_BLUR_ALL_USERS : Rule :=
  ⟨.GoreAndViolenceHighPrecision, .Everyone, .all [(pst (.TweetHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION)), (.no (usr .ViewerAllowsSensitiveMedia)), (usr (.ClientHas
    .ModernBlur))], .media (.blur .Violence false)⟩

def GORE_AND_VIOLENCE_HIGH_PRECISION_LEGACY_INTERSTITIAL : Rule :=
  ⟨.GoreAndViolenceHighPrecision, .Everyone, .all [(pst (.TweetHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION)), (.no (usr (.ClientHas .ModernBlur)))], .media
    .legacyNsfw⟩

def GORE_AND_VIOLENCE_HIGH_PRECISION_BLUR_AGE_PROMPT : Rule :=
  ⟨.GoreAndViolenceHighPrecision, .NonAuthors, .all [(pst (.TweetHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION)), (usr (.ClientVerifyBlurSupportIs .Supported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .media (.blur .Violence true)⟩

def GORE_AND_VIOLENCE_IGNORING_SETTINGS_BLUR : Rule :=
  ⟨.GoreAndViolenceIgnoringSettings, .NonAuthors, .all [(pst (.TweetHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION)), (usr (.ClientHas .GoreBlurIgnoresSettings))], .media
    (.blur .Violence false)⟩

def NSFW_CARD_IMAGE_BLUR_SENSITIVE : Rule :=
  ⟨.NsfwCardImage, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_CARD_IMAGE)), (.no (usr
    .ViewerAllowsSensitiveMedia))], .media (.blur .Sensitive false)⟩

def NSFW_CARD_IMAGE_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwCardImage, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_CARD_IMAGE))], .drop
    .ContainNsfwMedia⟩

def NSFW_CARD_IMAGE_TOMBSTONE_AGE_VERIFICATION : Rule :=
  ⟨.NsfwCardImage, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_CARD_IMAGE)), (usr
    (.ClientVerifyBlurSupportIs .Unsupported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .tombstone
    .SensitiveViewerAgeVerification⟩

def NSFW_CARD_IMAGE_TOMBSTONE_UPDATE_APP_IOS : Rule :=
  ⟨.NsfwCardImage, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_CARD_IMAGE)), (usr
    (.ClientVerifyBlurSupportIs .IosNeedsUpdate)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .tombstone .UpdateAppIos⟩

def NSFW_CARD_IMAGE_TOMBSTONE_UPDATE_APP_ANDROID : Rule :=
  ⟨.NsfwCardImage, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_CARD_IMAGE)), (usr
    (.ClientVerifyBlurSupportIs .AndroidNeedsUpdate)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .tombstone .UpdateAppAndroid⟩

def NSFW_CARD_IMAGE_BLUR_SENSITIVE_AGE_PROMPT : Rule :=
  ⟨.NsfwCardImage, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_CARD_IMAGE)), (usr
    (.ClientVerifyBlurSupportIs .Supported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .media (.blur .Sensitive true)⟩

def NSFW_CARD_IMAGE_BLUR_SENSITIVE_ALL_USERS : Rule :=
  ⟨.NsfwCardImage, .Everyone, .all [(pst (.TweetHasLabel .NSFW_CARD_IMAGE)), (.no (usr
    .ViewerAllowsSensitiveMedia)), (usr (.ClientHas .ModernBlur))], .media (.blur .Sensitive
    false)⟩

def NSFW_CARD_IMAGE_LEGACY_INTERSTITIAL : Rule :=
  ⟨.NsfwCardImage, .Everyone, .all [(pst (.TweetHasLabel .NSFW_CARD_IMAGE)), (.no (usr (.ClientHas
    .ModernBlur)))], .media .legacyNsfw⟩

def NSFW_ADMIN_BLUR_SENSITIVE : Rule :=
  ⟨.NsfwAdmin, .NonAuthors, .all [IS_NSFW_ADMIN, (pst .TweetHasMedia), (.no (usr
    .ViewerAllowsSensitiveMedia))], .media (.blur .Sensitive false)⟩

def NSFW_ADMIN_BLUR_SENSITIVE_AGE_PROMPT : Rule :=
  ⟨.NsfwAdmin, .NonAuthors, .all [(pst .TweetNsfwAdminFlag), (pst .TweetHasMedia), (usr
    (.ClientVerifyBlurSupportIs .Supported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .media (.blur .Sensitive true)⟩

def NSFW_ADMIN_BLUR_SENSITIVE_ALL_USERS : Rule :=
  ⟨.NsfwAdmin, .Everyone, .all [(pst .TweetNsfwAdminFlag), (pst .TweetHasMedia), (.no (usr
    .ViewerAllowsSensitiveMedia)), (usr (.ClientHas .ModernBlur))], .media (.blur .Sensitive
    false)⟩

def NSFW_USER_BLUR_SENSITIVE_USER : Rule :=
  ⟨.NsfwUser, .NonAuthors, .all [IS_NSFW_USER, (pst .TweetHasMedia), (.no (usr
    .ViewerAllowsSensitiveMedia))], .media (.blur .SensitiveUser false)⟩

def NSFW_USER_BLUR_SENSITIVE_USER_AGE_PROMPT : Rule :=
  ⟨.NsfwUser, .NonAuthors, .all [(pst .TweetNsfwUserFlag), (pst .TweetHasMedia), (usr
    (.ClientVerifyBlurSupportIs .Supported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .media (.blur .SensitiveUser true)⟩

def NSFW_USER_BLUR_SENSITIVE_USER_ALL_USERS : Rule :=
  ⟨.NsfwUser, .Everyone, .all [(pst .TweetNsfwUserFlag), (pst .TweetHasMedia), (.no (usr
    .ViewerAllowsSensitiveMedia)), (usr (.ClientHas .ModernBlur))], .media (.blur .SensitiveUser
    false)⟩

def NSFW_ACCOUNT_TOMBSTONE_AGE_VERIFICATION : Rule :=
  ⟨.NsfwAccount, .NonAuthors, .all [TWEET_IS_NSFW_FLAGGED, (pst .TweetHasMedia), (usr
    (.ClientVerifyBlurSupportIs .Unsupported)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .tombstone
    .SensitiveViewerAgeVerification⟩

def NSFW_ACCOUNT_TOMBSTONE_UPDATE_APP_IOS : Rule :=
  ⟨.NsfwAccount, .NonAuthors, .all [TWEET_IS_NSFW_FLAGGED, (pst .TweetHasMedia), (usr
    (.ClientVerifyBlurSupportIs .IosNeedsUpdate)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .tombstone .UpdateAppIos⟩

def NSFW_ACCOUNT_TOMBSTONE_UPDATE_APP_ANDROID : Rule :=
  ⟨.NsfwAccount, .NonAuthors, .all [TWEET_IS_NSFW_FLAGGED, (pst .TweetHasMedia), (usr
    (.ClientVerifyBlurSupportIs .AndroidNeedsUpdate)),
    VIEWER_IS_NOT_AGE_VERIFIED_IN_AGE_VERIFICATION_COUNTRIES], .tombstone .UpdateAppAndroid⟩

def NSFW_ACCOUNT_LEGACY_INTERSTITIAL : Rule :=
  ⟨.NsfwAccount, .Everyone, .all [TWEET_IS_NSFW_FLAGGED, (pst .TweetHasMedia), (.no (usr
    .ViewerAllowsSensitiveMedia)), (.no (usr (.ClientHas .ModernBlur)))], .media .legacyNsfw⟩

def ORIGINAL_TWEET_ADULT_MEDIA_PROPAGATION_BLUR_SENSITIVE : Rule :=
  ⟨.OriginalTweetAdultMediaPropagation, .Everyone, .all [(pst (.ReactedToPostHasLabel
    .NSFW_HIGH_PRECISION))], .media (.blur .Sensitive false)⟩

def ORIGINAL_TWEET_GORE_MEDIA_PROPAGATION_BLUR_VIOLENCE : Rule :=
  ⟨.OriginalTweetGoreMediaPropagation, .Everyone, .all [(pst (.ReactedToPostHasLabel
    .GORE_AND_VIOLENCE_HIGH_PRECISION))], .media (.blur .Violence false)⟩

def PROTECTED_ORIGINAL_AUTHOR_DROP : Rule :=
  ⟨.ProtectedOriginalAuthor, .Everyone, .all [(pst .ReactedToAuthorIsProtected)], .drop
    .AuthorIsProtected⟩

def DMCA_MEDIA_DROP_UNSPECIFIED : Rule :=
  ⟨.DmcaMedia, .Everyone, .all [(pst .TweetHasDmcaMedia)], .drop .UnspecifiedReason⟩

def GEO_RESTRICTED_MEDIA_DROP_UNSPECIFIED : Rule :=
  ⟨.GeoRestrictedMedia, .NonAuthors, .all [(pst .TweetMediaGeoRestrictedInRequestCountry)], .drop
    .UnspecifiedReason⟩

def NSFW_USER_TWEET_FLAG_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwUserTweetFlag, .Everyone, .all [(pst .TweetNsfwUserFlag)], .drop .ContainNsfwMedia⟩

def NSFW_ADMIN_TWEET_FLAG_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwAdminTweetFlag, .Everyone, .all [(pst .TweetNsfwAdminFlag)], .drop .ContainNsfwMedia⟩

def NSFW_HIGH_RECALL_DROP_NSFW_MEDIA : Rule :=
  ⟨.NsfwHighRecall, .NonAuthors, .all [(pst (.TweetHasLabel .NSFW_HIGH_RECALL))], .drop
    .ContainNsfwMedia⟩

def DO_NOT_AMPLIFY_DROP_UNDESIRABLE : Rule :=
  ⟨.DoNotAmplify, .NonFollowers, .all [(pst (.TweetHasLabel .DO_NOT_AMPLIFY))], .drop
    .PossiblyUndesirable⟩

def MALICIOUS_URL_DROP_UNDESIRABLE : Rule :=
  ⟨.MaliciousUrl, .NonFollowers, .all [(pst (.TweetHasLabel .MALICIOUS_URL))], .drop
    .PossiblyUndesirable⟩

def SPAM_HIGH_RECALL_DROP_UNDESIRABLE : Rule :=
  ⟨.SpamHighRecall, .NonAuthors, .all [(pst (.TweetHasLabel .SPAM_HIGH_RECALL))], .drop
    .PossiblyUndesirable⟩

def BRAZIL_ELECTION_LEGAL_DROP_UNDESIRABLE : Rule :=
  ⟨.BrazilElectionLegal, .NonAuthors, .all [(pst (.TweetHasLabel .BRAZIL_ELECTION_LEGAL)), (usr
    (.RequestCountryIs "br"))], .drop .PossiblyUndesirable⟩

def LOW_QUALITY_DROP_UNSPECIFIED : Rule :=
  ⟨.LowQuality, .NonAuthors, .all [(pst (.TweetHasLabel .LOW_QUALITY)), (.no (pst
    (.TweetCreatedAfter 1554076800000)))], .drop .UnspecifiedReason⟩

def DUPLICATE_CONTENT_DROP_UNSPECIFIED : Rule :=
  ⟨.DuplicateContent, .NonAuthors, .all [(pst (.TweetHasLabel .DUPLICATE_CONTENT))], .drop
    .UnspecifiedReason⟩

def SMYTE_SPAM_TWEET_DROP_UNSPECIFIED : Rule :=
  ⟨.SmyteSpamTweet, .NonAuthors, .all [(pst (.TweetHasLabel .SMYTE_SPAM_TWEET))], .drop
    .UnspecifiedReason⟩

def DUPLICATE_MENTION_UQF_DROP_UNSPECIFIED : Rule :=
  ⟨.DuplicateMentionUqf, .NonFollowers, .all [(pst (.TweetHasLabel .DUPLICATE_MENTION)), (usr
    .ViewerHasUqfEnabled)], .drop .UnspecifiedReason⟩

def ABUSIVE_UQF_DROP_UNSPECIFIED : Rule :=
  ⟨.AbusiveUqf, .NonFollowers, .all [(pst (.TweetHasLabel .ABUSIVE)), (usr .ViewerHasUqfEnabled)],
    .drop .UnspecifiedReason⟩

def UNTRUSTED_URL_UQF_DROP_UNSPECIFIED : Rule :=
  ⟨.UntrustedUrlUqf, .NonFollowers, .all [(pst (.TweetHasLabel .UNTRUSTED_URL)), (usr
    .ViewerHasUqfEnabled)], .drop .UnspecifiedReason⟩

def DOWNRANK_SPAM_REPLY_UQF_DROP_UNSPECIFIED : Rule :=
  ⟨.DownrankSpamReplyUqf, .NonFollowers, .all [(pst (.TweetHasLabel .DOWNRANK_SPAM_REPLY)), (usr
    .ViewerHasUqfEnabled)], .drop .UnspecifiedReason⟩

def SPAM_HIGH_RECALL_OON_DROP_UNDESIRABLE : Rule :=
  ⟨.SpamHighRecallOon, .NonFollowers, .all [(pst (.TweetHasLabel .SPAM_HIGH_RECALL))], .drop
    .PossiblyUndesirable⟩

def RISKY_HIGH_VIZ_REPLY_OON_DROP_UNSPECIFIED : Rule :=
  ⟨.RiskyHighVizReplyOon, .NonFollowers, .all [(pst (.TweetHasLabel .RISKY_HIGH_VIZ_REPLY))],
    .drop .UnspecifiedReason⟩

def BLOCKED_VIEWER_LIMITED_ENGAGEMENT : Rule :=
  ⟨.BlockedViewer, .NonAuthors, .all [(usr .ViewerIsBlockedByAuthor)], .limit .BlockedViewer⟩

def BLOCKED_VIEWER_LIMITED_ENGAGEMENT_ROOT_AUTHOR_BLOCKED_VIEWER : Rule :=
  ⟨.BlockedViewer, .Everyone, .all [(pst .ViewerIsBlockedByConversationRootAuthor)], .limit
    .RootAuthorBlockedViewer⟩

def LIMIT_REPLIES_BY_INVITATION_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL : Rule :=
  ⟨.LimitRepliesByInvitation, .Everyone, .all [(pst (.TweetHasConversationControl .ByInvitation)),
    (.no (usr .ViewerLoggedOut)), (.no (pst .TweetIsRetweet)),
    VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED], .limit .ConversationControl⟩

def LIMIT_REPLIES_COMMUNITY_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL : Rule :=
  ⟨.LimitRepliesCommunity, .Everyone, .all [(pst (.TweetHasConversationControl .Community)), (.no
    (usr .ViewerLoggedOut)), (.no (pst .TweetIsRetweet)),
    VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED, (.no (pst
    .ViewerIsFollowedByConversationRootAuthor))], .limit .ConversationControl⟩

def LIMIT_REPLIES_FOLLOWERS_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL : Rule :=
  ⟨.LimitRepliesFollowers, .Everyone, .all [(pst (.TweetHasConversationControl .Followers)), (.no
    (usr .ViewerLoggedOut)), (.no (pst .TweetIsRetweet)),
    VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED, (.no (pst .ViewerFollowsConversationRootAuthor))],
    .limit .ConversationControl⟩

def LIMIT_REPLIES_SUBSCRIBERS_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL : Rule :=
  ⟨.LimitRepliesSubscribers, .Everyone, .all [(pst (.TweetHasConversationControl .Subscribers)),
    (.no (usr .ViewerLoggedOut)), (.no (pst .TweetIsRetweet)),
    VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED, (.no (pst
    .ViewerSuperFollowsConversationRootAuthor))], .limit .ConversationControl⟩

def LIMIT_REPLIES_VERIFIED_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL : Rule :=
  ⟨.LimitRepliesVerified, .Everyone, .all [(pst (.TweetHasConversationControl .Verified)), (.no
    (usr .ViewerLoggedOut)), (.no (pst .TweetIsRetweet)),
    VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED, (.no (usr .ViewerHasVerifiedBadge))], .limit
    .ConversationControl⟩

def LIMIT_REPLIES_MY_NETWORK_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL : Rule :=
  ⟨.LimitRepliesMyNetwork, .Everyone, .all [(pst (.TweetHasConversationControl .MyNetwork)), (.no
    (usr .ViewerLoggedOut)), (.no (pst .TweetIsRetweet)),
    VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED, (.no (pst
    .ViewerIsInConversationRootAuthorNetwork))], .limit .ConversationControl⟩

def LIMIT_REPLIES_CO_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL : Rule :=
  ⟨.LimitRepliesCo, .Everyone, .all [(pst (.TweetHasConversationControl .Co)), (.no (usr
    .ViewerLoggedOut)), (.no (pst .TweetIsRetweet)), VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED,
    (.no (pst .ViewerIsInAllowedCountry))], .limit .ConversationControl⟩

def COMMUNITY_TWEET_VIEWER_REMOVED_LIMITED_ENGAGEMENT : Rule :=
  ⟨.CommunityTweetViewerRemoved, .Everyone, .all [(pst .TweetIsCommunityTweet), (pst
    .ViewerIsRemovedFromCommunity), (usr (.ClientHas .CommunityViewerRemovedLimits))], .limit
    .CommunityTweetViewerRemoved⟩

def DYNAMIC_PRODUCT_AD_LIMITED_ENGAGEMENT : Rule :=
  ⟨.DynamicProductAd, .Everyone, .all [(pst (.TweetHasLabel .DYNAMIC_PRODUCT_AD))], .limit
    .DynamicProductAd⟩

def LOCAL_TWEET_LIMITED_ENGAGEMENT : Rule :=
  ⟨.LocalTweet, .Everyone, .all [(pst .TweetHasNarrowcastPlace), (.no (usr .ViewerLoggedOut)),
    VIEWER_IS_NEITHER_ROOT_AUTHOR_NOR_INVITED, (pst .ViewerIsOutsideNarrowcastPlace)], .limit
    .LocalTweet⟩

def READ_ONLY_VIEWER_LIMITED_ENGAGEMENT : Rule :=
  ⟨.ReadOnlyViewer, .Everyone, .all [(usr .ViewerReadOnly)], .limit .ReadonlyViewer⟩

def SEARCH_VIEWER_BLOCKS_AUTHOR_DROP : Rule :=
  ⟨.SearchViewerBlocksAuthor, .Everyone, .all [(.no (usr .ViewerLoggedOut)), (usr
    .ViewerOptInHideBlockedAndMuted), (usr .ViewerBlocksAuthor)], .drop .ViewerBlocksAuthor⟩

def SEARCH_VIEWER_MUTES_AUTHOR_DROP : Rule :=
  ⟨.SearchViewerMutesAuthor, .Everyone, .all [(.no (usr .ViewerLoggedOut)), (usr
    .ViewerOptInHideBlockedAndMuted), (usr .ViewerMutesAuthor)], .drop .ViewerMutesAuthor⟩

def SEARCH_BLACKLIST_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.SearchBlacklistUserLabel, .NonAuthors, .all [(.no (usr .SearchQueryScopedToAuthor)), (usr
    (.AuthorHasLabel .SearchBlacklist))], .drop .UnspecifiedReason⟩

def DELAYED_REMEDIATION_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.DelayedRemediationUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .DelayedRemediation))],
    .drop .UnspecifiedReason⟩

def EGREGIOUS_NSFW_USER_LABEL_DROP_NSFW_MEDIA : Rule :=
  ⟨.EgregiousNsfwUserLabel, .NonAuthors, .all [(usr (.AuthorHasLabel .EgregiousNsfw))], .drop
    .ContainNsfwMedia⟩

def SPAMMY_USER_MODEL_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.SpammyUserModelHighPrecisionUserLabel, .NonFollowers, .all [(.no (usr
    .SearchQueryScopedToAuthor)), (usr (.AuthorHasLabel .SpammyUserModelHighPrecision))], .drop
    .UnspecifiedReason⟩

def SAFE_SEARCH_NSFW_ADMIN_AUTHOR_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwAdminAuthor, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (usr .AuthorIsNsfwAdmin)],
    .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_USER_AUTHOR_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwUserAuthor, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (usr .AuthorIsNsfwUser)],
    .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_HIGH_PRECISION_USER_LABEL_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwHighPrecisionUserLabel, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (usr
    (.AuthorHasLabel .NsfwHighPrecision))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_HIGH_RECALL_USER_LABEL_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwHighRecallUserLabel, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (usr
    (.AuthorHasLabel .NsfwHighRecall))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_AVATAR_USER_LABEL_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwAvatarUserLabel, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (usr (.AuthorHasLabel
    .NsfwAvatarImage))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_BANNER_USER_LABEL_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwBannerUserLabel, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (usr (.AuthorHasLabel
    .NsfwBannerImage))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_TEXT_USER_LABEL_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwTextUserLabel, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (usr (.AuthorHasLabel
    .NsfwText))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_ABUSIVE_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchAbusiveHighRecallUserLabel, .NonFollowers, .all [SAFE_SEARCH_ACTIVE, (usr
    (.AuthorHasLabel .AbusiveHighRecall))], .drop .UnspecifiedReason⟩

def SAFE_SEARCH_NOT_GRADUATED_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchNotGraduatedUserLabel, .NonFollowers, .all [SAFE_SEARCH_ACTIVE, (usr
    (.AuthorHasLabel .NotGraduated))], .drop .UnspecifiedReason⟩

def SAFE_SEARCH_DOWNRANK_SPAM_REPLY_USER_LABEL_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchDownrankSpamReplyUserLabel, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (usr
    (.AuthorHasLabel .DownrankSpamReply))], .drop .UnspecifiedReason⟩

def RISKY_HIGH_VIZ_REPLY_DROP_UNSPECIFIED : Rule :=
  ⟨.RiskyHighVizReply, .NonAuthors, .all [(pst (.TweetHasLabel .RISKY_HIGH_VIZ_REPLY))], .drop
    .UnspecifiedReason⟩

def COPYPASTA_SPAM_ALL_VIEWERS_DROP_UNSPECIFIED : Rule :=
  ⟨.CopypastaSpamAllViewers, .Everyone, .all [(.no (usr .SearchQueryScopedToAuthor)), (pst
    (.TweetHasLabel .COPYPASTA_SPAM))], .drop .UnspecifiedReason⟩

def COPYPASTA_SPAM_NON_FOLLOWER_DROP_UNSPECIFIED : Rule :=
  ⟨.CopypastaSpamNonFollower, .NonFollowers, .all [(.no (usr .SearchQueryScopedToAuthor)), (pst
    (.TweetHasLabel .COPYPASTA_SPAM))], .drop .UnspecifiedReason⟩

def SEARCH_BLACKLIST_TWEET_DROP_UNSPECIFIED : Rule :=
  ⟨.SearchBlacklistTweet, .NonAuthors, .all [(.no (usr .SearchQueryScopedToAuthor)), (pst
    (.TweetHasLabel .SEARCH_BLACKLIST))], .drop .UnspecifiedReason⟩

def SEARCH_BLACKLIST_HIGH_RECALL_TWEET_DROP_UNSPECIFIED : Rule :=
  ⟨.SearchBlacklistHighRecallTweet, .NonAuthors, .all [(.no (usr .SearchQueryScopedToAuthor)),
    (pst (.TweetHasLabel .SEARCH_BLACKLIST_HIGH_RECALL))], .drop .UnspecifiedReason⟩

def SAFE_SEARCH_NSFW_ADMIN_TWEET_FLAG_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwAdminTweetFlag, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst
    .TweetNsfwAdminFlag)], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_USER_TWEET_FLAG_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwUserTweetFlag, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst .TweetNsfwUserFlag)],
    .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_HIGH_PRECISION_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwHighPrecision, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .NSFW_HIGH_PRECISION))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_HIGH_RECALL_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwHighRecall, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .NSFW_HIGH_RECALL))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_TEXT_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwText, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel .NSFW_TEXT))],
    .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_TEXT_HIGH_PRECISION_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwTextHighPrecision, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .NSFW_TEXT_HIGH_PRECISION))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_VIDEO_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwVideo, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .NSFW_VIDEO))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_CARD_IMAGE_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwCardImage, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .NSFW_CARD_IMAGE))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_NSFW_REPORTED_HEURISTICS_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchNsfwReportedHeuristics, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .NSFW_REPORTED_HEURISTICS))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_GORE_AND_VIOLENCE_HIGH_PRECISION_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchGoreAndViolenceHighPrecision, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst
    (.TweetHasLabel .GORE_AND_VIOLENCE_HIGH_PRECISION))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_GORE_AND_VIOLENCE_REPORTED_HEURISTICS_DROP_NSFW_MEDIA : Rule :=
  ⟨.SafeSearchGoreAndViolenceReportedHeuristics, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst
    (.TweetHasLabel .GORE_AND_VIOLENCE_REPORTED_HEURISTICS))], .drop .ContainNsfwMedia⟩

def SAFE_SEARCH_GORE_AND_VIOLENCE_TOPIC_HIGH_RECALL_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchGoreAndViolenceTopicHighRecall, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst
    (.TweetHasLabel .GORE_AND_VIOLENCE_TOPIC_HIGH_RECALL))], .drop .UnspecifiedReason⟩

def SAFE_SEARCH_GORE_AND_VIOLENCE_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchGoreAndViolence, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .GORE_AND_VIOLENCE))], .drop .UnspecifiedReason⟩

def SAFE_SEARCH_ABUSIVE_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchAbusive, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel .ABUSIVE))],
    .drop .UnspecifiedReason⟩

def SAFE_SEARCH_BYSTANDER_ABUSIVE_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchBystanderAbusive, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .BYSTANDER_ABUSIVE))], .drop .UnspecifiedReason⟩

def SAFE_SEARCH_DOWNRANK_SPAM_REPLY_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchDownrankSpamReply, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .DOWNRANK_SPAM_REPLY))], .drop .UnspecifiedReason⟩

def SAFE_SEARCH_UNTRUSTED_URL_DROP_UNSPECIFIED : Rule :=
  ⟨.SafeSearchUntrustedUrl, .NonAuthors, .all [SAFE_SEARCH_ACTIVE, (pst (.TweetHasLabel
    .UNTRUSTED_URL))], .drop .UnspecifiedReason⟩

def AUTHOR_STATE_DROPS_RULES : List Rule :=
  [SUSPENDED_AUTHOR_DROP, DEACTIVATED_AUTHOR_DROP, ERASED_AUTHOR_DROP_INACTIVE,
   OFFBOARDED_AUTHOR_DROP_INACTIVE, PROTECTED_AUTHOR_DROP]

def VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS_RULES : List Rule :=
  [VIEWER_BLOCKS_AUTHOR_DROP, VIEWER_MUTES_AUTHOR_DROP]

def OON_AUTHOR_LABEL_DROPS_RULES : List Rule :=
  [SPAM_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED, COMPROMISED_USER_LABEL_DROP_UNSPECIFIED,
   READ_ONLY_USER_LABEL_DROP_UNSPECIFIED,
   IMPERSONATION_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED,
   ABUSIVE_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED, DO_NOT_AMPLIFY_USER_LABEL_DROP_UNSPECIFIED]

def NOTIFICATION_AUTHOR_STATE_DROPS_RULES : List Rule :=
  [DEACTIVATED_AUTHOR_DROP, ERASED_AUTHOR_DROP_INACTIVE, PROTECTED_AUTHOR_DROP,
   SUSPENDED_AUTHOR_DROP]

def NOTIFICATION_VIEWER_DROPS_RULES : List Rule :=
  [DEACTIVATED_VIEWER_DROP_UNSPECIFIED, SUSPENDED_VIEWER_DROP_UNSPECIFIED,
   VIEWER_BLOCKS_AUTHOR_DROP, VIEWER_MUTES_AUTHOR_DROP]

def ADVANCED_FILTER_DROPS_RULES : List Rule :=
  [NO_CONFIRMED_EMAIL_DROP_UNSPECIFIED, NO_CONFIRMED_PHONE_DROP_UNSPECIFIED,
   NO_DEFAULT_PROFILE_IMAGE_DROP_UNSPECIFIED, NO_NEW_USERS_DROP_UNSPECIFIED,
   NO_NOT_FOLLOWED_BY_DROP_UNSPECIFIED]

def NOTIFICATION_AUTHOR_LABEL_DROPS_RULES : List Rule :=
  [READ_ONLY_USER_LABEL_DROP_UNSPECIFIED, COMPROMISED_USER_LABEL_DROP_UNSPECIFIED,
   SPAM_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED,
   IMPERSONATION_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED,
   ABUSIVE_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED, NOT_GRADUATED_USER_LABEL_DROP_UNSPECIFIED,
   AGATHA_SPAM_TOP_USER_USER_LABEL_DROP_UNSPECIFIED,
   ENGAGEMENT_SPAMMER_USER_LABEL_DROP_UNSPECIFIED, BLINK_WORST_USER_LABEL_DROP_UNSPECIFIED,
   DOWNRANK_SPAM_REPLY_USER_LABEL_DROP_UNSPECIFIED]

def HOME_CORE_DROPS_RULES : List Rule :=
  [VIEWER_MUTES_RETWEETS_DROP_UNSPECIFIED, PDNA_DROP_SAFETY_RESULT, BOUNCE_DROP_BOUNCED,
   SPAM_DROP_UNDESIRABLE, FOR_EMERGENCY_USE_ONLY_DROP_UNSPECIFIED]

def FOSNR_DROPS_RULES : List Rule :=
  [FOSNR_HATEFUL_CONDUCT_DROP_UNDESIRABLE, FOSNR_VIOLENT_SPEECH_DROP_UNDESIRABLE,
   FOSNR_ABUSE_DROP_UNDESIRABLE, FOSNR_CIVIC_INTEGRITY_DROP_UNDESIRABLE]

def TAKEDOWN_DROPS_RULES : List Rule :=
  [LEGAL_TAKEDOWN_DROP_UNSPECIFIED, LOCAL_LAWS_TAKEDOWN_DROP_UNSPECIFIED]

def AGE_GATING_DROPS_RULES : List Rule :=
  [SENSITIVE_VIEWER_LOGGED_OUT_DROP_MEDIA_LABEL, SENSITIVE_VIEWER_LOGGED_OUT_DROP_NSFW_FLAG,
   SENSITIVE_VIEWER_LOGGED_OUT_DROP_TEXT_OR_CARD_LABEL,
   SENSITIVE_VIEWER_UNDERAGE_DROP_MEDIA_LABEL, SENSITIVE_VIEWER_UNDERAGE_DROP_NSFW_FLAG,
   SENSITIVE_VIEWER_UNDERAGE_DROP_TEXT_OR_CARD_LABEL,
   SENSITIVE_VIEWER_NO_STATED_AGE_DROP_MEDIA_LABEL, SENSITIVE_VIEWER_NO_STATED_AGE_DROP_NSFW_FLAG,
   SENSITIVE_VIEWER_NO_STATED_AGE_DROP_TEXT_OR_CARD_LABEL]

def EXCLUSIVE_CONTENT_DROPS_RULES : List Rule :=
  [EXCLUSIVE_TWEET_DROP_LOGGED_OUT, EXCLUSIVE_TWEET_DROP_RETWEET,
   EXCLUSIVE_TWEET_DROP_NON_SUPER_FOLLOWER, TRUSTED_FRIENDS_TWEET_DROP_UNSPECIFIED]

def ARTICLE_AND_BLOCKED_EXCLUSIVE_DROPS_RULES : List Rule :=
  [ARTICLE_TWEET_CONTENT_DROP_UNSPECIFIED,
   AUTHOR_BLOCKS_VIEWER_EXCLUSIVE_CONTENT_DROP_UNSPECIFIED]

def COMMUNITY_AND_SPAM_DROPS_RULES : List Rule :=
  [PROTECTED_COMMUNITY_TWEET_DROP_UNSPECIFIED, HIDDEN_COMMUNITY_TWEET_DROP_UNSPECIFIED,
   AUTHOR_REMOVED_COMMUNITY_TWEET_DROP_UNSPECIFIED, SPAM_DROP_UNDESIRABLE,
   PDNA_DROP_SAFETY_RESULT, BOUNCE_DROP_BOUNCED]

def LOW_QUALITY_AND_UQF_DROPS_RULES : List Rule :=
  [LOW_QUALITY_DROP_UNSPECIFIED, SPAM_HIGH_RECALL_DROP_UNDESIRABLE,
   DUPLICATE_CONTENT_DROP_UNSPECIFIED, DUPLICATE_MENTION_UQF_DROP_UNSPECIFIED,
   SMYTE_SPAM_TWEET_DROP_UNSPECIFIED, ABUSIVE_UQF_DROP_UNSPECIFIED,
   UNTRUSTED_URL_UQF_DROP_UNSPECIFIED, DOWNRANK_SPAM_REPLY_UQF_DROP_UNSPECIFIED]

def HOME_BLURS_RULES : List Rule :=
  [NSFW_HIGH_PRECISION_BLUR_NUDITY, NSFW_HIGH_PRECISION_BLUR_SENSITIVE,
   GORE_AND_VIOLENCE_HIGH_PRECISION_BLUR, NSFW_CARD_IMAGE_BLUR_SENSITIVE,
   NSFW_ADMIN_BLUR_SENSITIVE, NSFW_USER_BLUR_SENSITIVE_USER]

def MEDIA_TAKEDOWN_DROPS_RULES : List Rule :=
  [DMCA_MEDIA_DROP_UNSPECIFIED, GEO_RESTRICTED_MEDIA_DROP_UNSPECIFIED]

def OON_POST_DROPS_RULES : List Rule :=
  [DO_NOT_AMPLIFY_DROP_UNDESIRABLE, MALICIOUS_URL_DROP_UNDESIRABLE,
   SPAM_HIGH_RECALL_DROP_UNDESIRABLE, BRAZIL_ELECTION_LEGAL_DROP_UNDESIRABLE]

def QUOTED_TWEET_RULES_RULES : List Rule :=
  [DEACTIVATED_AUTHOR_DROP, ERASED_AUTHOR_DROP_INACTIVE, OFFBOARDED_AUTHOR_DROP_INACTIVE,
   SUSPENDED_AUTHOR_DROP, QUOTED_AUTHOR_BLOCKS_QUOTING_AUTHOR_DROP_AUTHOR_BLOCK_VIEWER,
   VIEWER_BLOCKS_AUTHOR_DROP, QUOTED_VIEWER_MUTES_AUTHOR_NOT_FOLLOWING_DROP,
   PROTECTED_QUOTED_AUTHOR_DROP]

def NOTIFICATIONS_WRITER_V2_RULES : List Rule :=
  NOTIFICATION_AUTHOR_STATE_DROPS_RULES ++ NOTIFICATION_VIEWER_DROPS_RULES ++
   ADVANCED_FILTER_DROPS_RULES ++ [ONLY_PEOPLE_I_FOLLOW_DROP_UNSPECIFIED] ++
   NOTIFICATION_AUTHOR_LABEL_DROPS_RULES

def NOTIFICATIONS_FOLLOW_RULES : List Rule :=
  [DEACTIVATED_AUTHOR_DROP, ERASED_AUTHOR_DROP_INACTIVE, SUSPENDED_AUTHOR_DROP] ++
   NOTIFICATION_VIEWER_DROPS_RULES ++ ADVANCED_FILTER_DROPS_RULES ++
   [ONLY_PEOPLE_I_FOLLOW_DROP_UNSPECIFIED] ++ NOTIFICATION_AUTHOR_LABEL_DROPS_RULES

def SEARCH_USER_DROPS_RULES : List Rule :=
  [SEARCH_VIEWER_BLOCKS_AUTHOR_DROP, SEARCH_VIEWER_MUTES_AUTHOR_DROP,
   READ_ONLY_USER_LABEL_DROP_UNSPECIFIED, SEARCH_BLACKLIST_USER_LABEL_DROP_UNSPECIFIED,
   COMPROMISED_USER_LABEL_DROP_UNSPECIFIED, SPAM_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED,
   IMPERSONATION_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED,
   DELAYED_REMEDIATION_USER_LABEL_DROP_UNSPECIFIED, EGREGIOUS_NSFW_USER_LABEL_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_ADMIN_AUTHOR_DROP_NSFW_MEDIA, SAFE_SEARCH_NSFW_USER_AUTHOR_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_HIGH_PRECISION_USER_LABEL_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_HIGH_RECALL_USER_LABEL_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_AVATAR_USER_LABEL_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_BANNER_USER_LABEL_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_TEXT_USER_LABEL_DROP_NSFW_MEDIA,
   SAFE_SEARCH_ABUSIVE_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED,
   SAFE_SEARCH_DOWNRANK_SPAM_REPLY_USER_LABEL_DROP_UNSPECIFIED]

def SEARCH_BASE_POST_DROPS_RULES : List Rule :=
  [STALE_TWEET_DROP_UNSPECIFIED, RISKY_HIGH_VIZ_REPLY_DROP_UNSPECIFIED,
   LOW_QUALITY_DROP_UNSPECIFIED, SPAM_HIGH_RECALL_DROP_UNDESIRABLE,
   BRAZIL_ELECTION_LEGAL_DROP_UNDESIRABLE, DUPLICATE_CONTENT_DROP_UNSPECIFIED,
   SEARCH_BLACKLIST_TWEET_DROP_UNSPECIFIED, SEARCH_BLACKLIST_HIGH_RECALL_TWEET_DROP_UNSPECIFIED,
   SMYTE_SPAM_TWEET_DROP_UNSPECIFIED]

def SAFE_SEARCH_POST_DROPS_RULES : List Rule :=
  [SAFE_SEARCH_NSFW_ADMIN_TWEET_FLAG_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_USER_TWEET_FLAG_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_HIGH_PRECISION_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_TEXT_HIGH_PRECISION_DROP_NSFW_MEDIA,
   SAFE_SEARCH_GORE_AND_VIOLENCE_HIGH_PRECISION_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_REPORTED_HEURISTICS_DROP_NSFW_MEDIA,
   SAFE_SEARCH_GORE_AND_VIOLENCE_REPORTED_HEURISTICS_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_CARD_IMAGE_DROP_NSFW_MEDIA, SAFE_SEARCH_NSFW_HIGH_RECALL_DROP_NSFW_MEDIA,
   SAFE_SEARCH_NSFW_VIDEO_DROP_NSFW_MEDIA, SAFE_SEARCH_NSFW_TEXT_DROP_NSFW_MEDIA,
   SAFE_SEARCH_ABUSIVE_DROP_UNSPECIFIED, SAFE_SEARCH_GORE_AND_VIOLENCE_DROP_UNSPECIFIED,
   SAFE_SEARCH_UNTRUSTED_URL_DROP_UNSPECIFIED, SAFE_SEARCH_DOWNRANK_SPAM_REPLY_DROP_UNSPECIFIED,
   SAFE_SEARCH_BYSTANDER_ABUSIVE_DROP_UNSPECIFIED]

def HYDRATION_INJECTED_RULES_RULES : List Rule :=
  [FOSNR_ABUSE_INSULTS_NON_FOLLOWER_DROP_UNDESIRABLE,
   FOSNR_ABUSE_INSULTS_FOLLOWER_SOFT_INTERVENTION_ABUSE, FOSNR_AUTHOR_APPEALABLE,
   FOSNR_FALLBACK_DROP_UNDESIRABLE, CREATOR_TWEET_NSFW_DROP_NSFW_MEDIA,
   PROTECTED_COMMUNITY_TWEET_DROP_UNSPECIFIED, HIDDEN_COMMUNITY_TWEET_DROP_UNSPECIFIED,
   AUTHOR_REMOVED_COMMUNITY_TWEET_DROP_UNSPECIFIED, SPAM_DROP_UNDESIRABLE,
   PDNA_DROP_SAFETY_RESULT, BOUNCE_DROP_BOUNCED, BOUNCE_QUOTED_TOMBSTONE_BOUNCED,
   PUBLIC_INTEREST_LABEL_INTERSTITIAL, FOR_EMERGENCY_USE_ONLY_LABEL_INTERSTITIAL]

def HYDRATION_MEDIA_AND_LIMITS_RULES : List Rule :=
  [NSFW_HIGH_PRECISION_BLUR_SENSITIVE_AGE_PROMPT, NSFW_HIGH_PRECISION_BLUR_SENSITIVE_ALL_USERS,
   NSFW_HIGH_PRECISION_BLUR_NUDITY_AGE_PROMPT, NSFW_HIGH_PRECISION_BLUR_NUDITY_ALL_USERS,
   NSFW_HIGH_PRECISION_TOMBSTONE_LOCAL_REGULATIONS, NSFW_HIGH_PRECISION_LEGACY_INTERSTITIAL,
   NSFW_HIGH_PRECISION_TOMBSTONE_AGE_VERIFICATION, NSFW_HIGH_PRECISION_TOMBSTONE_UPDATE_APP_IOS,
   NSFW_HIGH_PRECISION_TOMBSTONE_UPDATE_APP_ANDROID, NSFW_ADMIN_BLUR_SENSITIVE_AGE_PROMPT,
   NSFW_ADMIN_BLUR_SENSITIVE_ALL_USERS, NSFW_USER_BLUR_SENSITIVE_USER_AGE_PROMPT,
   NSFW_USER_BLUR_SENSITIVE_USER_ALL_USERS, NSFW_ACCOUNT_LEGACY_INTERSTITIAL,
   NSFW_ACCOUNT_TOMBSTONE_AGE_VERIFICATION, NSFW_ACCOUNT_TOMBSTONE_UPDATE_APP_IOS,
   NSFW_ACCOUNT_TOMBSTONE_UPDATE_APP_ANDROID, GORE_AND_VIOLENCE_HIGH_PRECISION_BLUR_ALL_USERS,
   GORE_AND_VIOLENCE_IGNORING_SETTINGS_BLUR, GORE_AND_VIOLENCE_HIGH_PRECISION_LEGACY_INTERSTITIAL,
   NSFW_CARD_IMAGE_BLUR_SENSITIVE_AGE_PROMPT, NSFW_CARD_IMAGE_BLUR_SENSITIVE_ALL_USERS,
   NSFW_CARD_IMAGE_LEGACY_INTERSTITIAL, NSFW_CARD_IMAGE_TOMBSTONE_AGE_VERIFICATION,
   NSFW_CARD_IMAGE_TOMBSTONE_UPDATE_APP_IOS, NSFW_CARD_IMAGE_TOMBSTONE_UPDATE_APP_ANDROID,
   GORE_AND_VIOLENCE_HIGH_PRECISION_BLUR_AGE_PROMPT,
   GORE_AND_VIOLENCE_HIGH_PRECISION_TOMBSTONE_UPDATE_APP_IOS,
   GORE_AND_VIOLENCE_HIGH_PRECISION_TOMBSTONE_UPDATE_APP_ANDROID,
   BLOCKED_VIEWER_LIMITED_ENGAGEMENT_ROOT_AUTHOR_BLOCKED_VIEWER, STALE_TWEET_LIMITED_ENGAGEMENT,
   LIMIT_REPLIES_BY_INVITATION_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL,
   LIMIT_REPLIES_COMMUNITY_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL,
   LIMIT_REPLIES_FOLLOWERS_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL,
   LIMIT_REPLIES_SUBSCRIBERS_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL,
   LIMIT_REPLIES_VERIFIED_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL,
   LIMIT_REPLIES_MY_NETWORK_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL,
   LIMIT_REPLIES_CO_LIMITED_ENGAGEMENT_CONVERSATION_CONTROL,
   COMMUNITY_TWEET_VIEWER_REMOVED_LIMITED_ENGAGEMENT, DYNAMIC_PRODUCT_AD_LIMITED_ENGAGEMENT,
   LOCAL_TWEET_LIMITED_ENGAGEMENT, READ_ONLY_VIEWER_LIMITED_ENGAGEMENT]

def REACTED_TO_RULES_RULES : List Rule :=
  [PROTECTED_ORIGINAL_AUTHOR_DROP, ORIGINAL_TWEET_ADULT_MEDIA_PROPAGATION_BLUR_SENSITIVE,
   ORIGINAL_TWEET_GORE_MEDIA_PROPAGATION_BLUR_VIOLENCE]

def NOTIFICATIONS_WRITER_V2_MENTION : PostRules where
  user := NOTIFICATION_AUTHOR_STATE_DROPS_RULES ++ NOTIFICATION_VIEWER_DROPS_RULES ++
    ADVANCED_FILTER_DROPS_RULES ++ NOTIFICATION_AUTHOR_LABEL_DROPS_RULES
  post := [ONLY_PEOPLE_I_FOLLOW_OUTSIDE_COMMUNITY_DROP_UNSPECIFIED, STALE_TWEET_DROP_UNSPECIFIED]
    ++ COMMUNITY_AND_SPAM_DROPS_RULES ++ EXCLUSIVE_CONTENT_DROPS_RULES ++ TAKEDOWN_DROPS_RULES ++
    ARTICLE_AND_BLOCKED_EXCLUSIVE_DROPS_RULES ++ AGE_GATING_DROPS_RULES ++
    LOW_QUALITY_AND_UQF_DROPS_RULES ++ [MUTED_KEYWORD_DROP_UNSPECIFIED,
    RISKY_HIGH_VIZ_REPLY_OON_DROP_UNSPECIFIED]

def NOTIFICATIONS_WRITER_V2_REPLY : PostRules := NOTIFICATIONS_WRITER_V2_MENTION

def NOTIFICATIONS_WRITER_V2_MEDIA_TAGGED : PostRules where
  user := NOTIFICATION_AUTHOR_STATE_DROPS_RULES ++ NOTIFICATION_VIEWER_DROPS_RULES ++
    ADVANCED_FILTER_DROPS_RULES ++ NOTIFICATION_AUTHOR_LABEL_DROPS_RULES
  post := [ONLY_PEOPLE_I_FOLLOW_OUTSIDE_COMMUNITY_DROP_UNSPECIFIED,
    SPAM_HIGH_RECALL_OON_DROP_UNDESIRABLE, RISKY_HIGH_VIZ_REPLY_OON_DROP_UNSPECIFIED]

def NOTIFICATIONS_WRITER_V2_QUOTE : PostRules where
  user := NOTIFICATION_AUTHOR_STATE_DROPS_RULES ++ NOTIFICATION_VIEWER_DROPS_RULES ++
    ADVANCED_FILTER_DROPS_RULES ++ NOTIFICATION_AUTHOR_LABEL_DROPS_RULES
  post := [ONLY_PEOPLE_I_FOLLOW_OUTSIDE_COMMUNITY_DROP_UNSPECIFIED]

def NOTIFICATIONS_WRITER_V2_RETWEET_SOURCE : PostRules where
  user := []
  post := COMMUNITY_AND_SPAM_DROPS_RULES ++ EXCLUSIVE_CONTENT_DROPS_RULES ++ TAKEDOWN_DROPS_RULES
    ++ ARTICLE_AND_BLOCKED_EXCLUSIVE_DROPS_RULES ++ AGE_GATING_DROPS_RULES ++
    LOW_QUALITY_AND_UQF_DROPS_RULES

def FILTER_ALL : PostRules where
  user := []
  post := [FILTER_ALL_DROP_UNSPECIFIED]

def SEARCH_TOP : PostRules where
  user := AUTHOR_STATE_DROPS_RULES ++
    [SPAMMY_USER_MODEL_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED,
    NOT_GRADUATED_USER_LABEL_DROP_UNSPECIFIED, DO_NOT_AMPLIFY_USER_LABEL_DROP_UNSPECIFIED] ++
    SEARCH_USER_DROPS_RULES
  post := COMMUNITY_AND_SPAM_DROPS_RULES ++ FOSNR_DROPS_RULES ++ TAKEDOWN_DROPS_RULES ++
    AGE_GATING_DROPS_RULES ++ EXCLUSIVE_CONTENT_DROPS_RULES ++ SEARCH_BASE_POST_DROPS_RULES ++
    [COPYPASTA_SPAM_ALL_VIEWERS_DROP_UNSPECIFIED, DO_NOT_AMPLIFY_DROP_UNDESIRABLE,
    MALICIOUS_URL_DROP_UNDESIRABLE,
    SAFE_SEARCH_GORE_AND_VIOLENCE_TOPIC_HIGH_RECALL_DROP_UNSPECIFIED] ++
    SAFE_SEARCH_POST_DROPS_RULES

def SEARCH_PHOTO : PostRules := SEARCH_TOP

def SEARCH_VIDEO : PostRules := SEARCH_TOP

def SEARCH_LATEST : PostRules where
  user := AUTHOR_STATE_DROPS_RULES ++ SEARCH_USER_DROPS_RULES ++
    [SAFE_SEARCH_NOT_GRADUATED_USER_LABEL_DROP_UNSPECIFIED]
  post := COMMUNITY_AND_SPAM_DROPS_RULES ++ FOSNR_DROPS_RULES ++ TAKEDOWN_DROPS_RULES ++
    AGE_GATING_DROPS_RULES ++ EXCLUSIVE_CONTENT_DROPS_RULES ++ SEARCH_BASE_POST_DROPS_RULES ++
    [COPYPASTA_SPAM_NON_FOLLOWER_DROP_UNSPECIFIED] ++ SAFE_SEARCH_POST_DROPS_RULES

def TIMELINE_HOME : PostRules where
  user := AUTHOR_STATE_DROPS_RULES ++ VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS_RULES
  post := HOME_CORE_DROPS_RULES ++ FOSNR_DROPS_RULES ++ [NULLCASTED_TWEET_DROP,
    STALE_TWEET_DROP_UNSPECIFIED] ++ TAKEDOWN_DROPS_RULES ++
    [REGULATED_GOODS_GAMBLING_DROP_LOCAL_LAWS_WITHHELD] ++ AGE_GATING_DROPS_RULES ++
    EXCLUSIVE_CONTENT_DROPS_RULES ++ [GEO_RESTRICTED_MEDIA_DROP_UNSPECIFIED] ++ HOME_BLURS_RULES

def TIMELINE_HOME_RECOMMENDATIONS : PostRules where
  user := AUTHOR_STATE_DROPS_RULES ++ VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS_RULES ++
    [NSFW_USER_AUTHOR_DROP_NSFW_MEDIA, NSFW_ADMIN_AUTHOR_DROP_NSFW_MEDIA,
    NSFW_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED, NSFW_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED,
    NSFW_AVATAR_IMAGE_USER_LABEL_DROP_UNSPECIFIED, NSFW_BANNER_IMAGE_USER_LABEL_DROP_UNSPECIFIED,
    NSFW_NEAR_PERFECT_USER_LABEL_DROP_UNSPECIFIED] ++ OON_AUTHOR_LABEL_DROPS_RULES
  post := HOME_CORE_DROPS_RULES ++ FOSNR_DROPS_RULES ++ [NULLCASTED_TWEET_DROP,
    STALE_TWEET_DROP_UNSPECIFIED] ++ TAKEDOWN_DROPS_RULES ++
    [REGULATED_GOODS_GAMBLING_DROP_LOCAL_LAWS_WITHHELD] ++ AGE_GATING_DROPS_RULES ++
    EXCLUSIVE_CONTENT_DROPS_RULES ++ [GEO_RESTRICTED_MEDIA_DROP_UNSPECIFIED] ++ HOME_BLURS_RULES
    ++ [DMCA_MEDIA_DROP_UNSPECIFIED] ++ [NSFW_USER_TWEET_FLAG_DROP_NSFW_MEDIA,
    NSFW_ADMIN_TWEET_FLAG_DROP_NSFW_MEDIA, GORE_AND_VIOLENCE_HIGH_PRECISION_DROP_NSFW_MEDIA,
    NSFW_HIGH_RECALL_DROP_NSFW_MEDIA, NSFW_HIGH_PRECISION_DROP_NSFW_MEDIA,
    NSFW_CARD_IMAGE_DROP_NSFW_MEDIA] ++ OON_POST_DROPS_RULES ++
    [FOSNR_ABUSE_INSULTS_DROP_UNDESIRABLE]

def TIMELINE_HOME_HYDRATION : PostRules where
  user := [ERASED_AUTHOR_DROP_INACTIVE, DEACTIVATED_AUTHOR_DROP, SUSPENDED_AUTHOR_DROP,
    OFFBOARDED_AUTHOR_DROP_INACTIVE, PROTECTED_AUTHOR_DROP, BLOCKED_VIEWER_LIMITED_ENGAGEMENT]
  post := FOSNR_DROPS_RULES ++ HYDRATION_INJECTED_RULES_RULES ++ EXCLUSIVE_CONTENT_DROPS_RULES ++
    TAKEDOWN_DROPS_RULES ++ [REGULATED_GOODS_GAMBLING_DROP_LOCAL_LAWS_WITHHELD] ++
    ARTICLE_AND_BLOCKED_EXCLUSIVE_DROPS_RULES ++ AGE_GATING_DROPS_RULES ++ REACTED_TO_RULES_RULES
    ++ HYDRATION_MEDIA_AND_LIMITS_RULES

def TIMELINE_HOME_PROMOTED_HYDRATION : PostRules where
  user := [BLOCKED_VIEWER_LIMITED_ENGAGEMENT]
  post := FOSNR_DROPS_RULES ++ HYDRATION_INJECTED_RULES_RULES ++ EXCLUSIVE_CONTENT_DROPS_RULES ++
    TAKEDOWN_DROPS_RULES ++ ARTICLE_AND_BLOCKED_EXCLUSIVE_DROPS_RULES ++ AGE_GATING_DROPS_RULES ++
    HYDRATION_MEDIA_AND_LIMITS_RULES

def DES_TWEET_DETAIL : PostRules where
  user := [ERASED_AUTHOR_DROP_INACTIVE, DEACTIVATED_AUTHOR_DROP, SUSPENDED_AUTHOR_DROP,
    OFFBOARDED_AUTHOR_DROP_INACTIVE, PROTECTED_AUTHOR_DROP, BLOCKED_VIEWER_LIMITED_ENGAGEMENT]
  post := FOSNR_DROPS_RULES ++ [FOSNR_ABUSE_INSULTS_SOFT_INTERVENTION_ABUSE,
    FOSNR_AUTHOR_APPEALABLE, FOSNR_FALLBACK_DROP_UNDESIRABLE, ALL_EXCLUSIVE_TWEETS_DROP,
    ALL_TRUSTED_FRIENDS_TWEETS_DROP] ++ COMMUNITY_AND_SPAM_DROPS_RULES ++ TAKEDOWN_DROPS_RULES ++
    [ARTICLE_TWEET_CONTENT_DROP_UNSPECIFIED, PUBLIC_INTEREST_LABEL_INTERSTITIAL,
    FOR_EMERGENCY_USE_ONLY_LABEL_INTERSTITIAL] ++ HYDRATION_MEDIA_AND_LIMITS_RULES

def IMMERSIVE_EXPANDED_RECOMMENDATIONS : PostRules where
  user := AUTHOR_STATE_DROPS_RULES ++ VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS_RULES ++
    OON_AUTHOR_LABEL_DROPS_RULES ++ [NSFW_SENSITIVE_VIEWER_USER_DROP_NSFW_MEDIA]
  post := HOME_CORE_DROPS_RULES ++ FOSNR_DROPS_RULES ++ [STALE_TWEET_DROP_UNSPECIFIED] ++
    TAKEDOWN_DROPS_RULES ++ AGE_GATING_DROPS_RULES ++ EXCLUSIVE_CONTENT_DROPS_RULES ++
    MEDIA_TAKEDOWN_DROPS_RULES ++ [GORE_AND_VIOLENCE_HIGH_PRECISION_DROP_NSFW_MEDIA] ++
    OON_POST_DROPS_RULES ++ [NSFW_SENSITIVE_VIEWER_TWEET_DROP_NSFW_MEDIA]

def SafetyLevel.rules : SafetyLevel → PostRules
  | .FilterAll => FILTER_ALL
  | .TimelineHome => TIMELINE_HOME
  | .TimelineHomeRecommendations => TIMELINE_HOME_RECOMMENDATIONS
  | .TimelineHomeHydration => TIMELINE_HOME_HYDRATION
  | .TimelineHomePromotedHydration => TIMELINE_HOME_PROMOTED_HYDRATION
  | .DesTweetDetail => DES_TWEET_DETAIL
  | .ImmersiveExpandedRecommendations => IMMERSIVE_EXPANDED_RECOMMENDATIONS
  | .QuotedTweetRules => ⟨QUOTED_TWEET_RULES_RULES, []⟩
  | .NotificationsFollow => ⟨NOTIFICATIONS_FOLLOW_RULES, []⟩
  | .NotificationsWriterV2 => ⟨NOTIFICATIONS_WRITER_V2_RULES, []⟩
  | .SearchTop => SEARCH_TOP
  | .SearchLatest => SEARCH_LATEST
  | .SearchPhoto => SEARCH_PHOTO
  | .SearchVideo => SEARCH_VIDEO

def SafetyLevel.proto : SafetyLevel → Option String
  | .FilterAll => some "FilterAll"
  | .TimelineHome => some "TimelineHome"
  | .TimelineHomeRecommendations => some "TimelineHomeRecommendations"
  | .ImmersiveExpandedRecommendations => some "ImmersiveExpandedRecommendations"
  | _ => none

def SafetyLevel.evaluateTweets : SafetyLevel → Option String
  | .FilterAll => some "FILTER_ALL"
  | .TimelineHome => some "TIMELINE_HOME"
  | .TimelineHomeRecommendations => some "TIMELINE_HOME_RECOMMENDATIONS"
  | .TimelineHomeHydration => some "TIMELINE_HOME_HYDRATION"
  | .TimelineHomePromotedHydration => some "TIMELINE_HOME_PROMOTED_HYDRATION"
  | .DesTweetDetail => some "DES_TWEET_DETAIL"
  | _ => none

def SafetyLevel.filterSearch : SafetyLevel → Option String
  | .SearchTop => some "SEARCH_TOP"
  | .SearchLatest => some "SEARCH_LATEST"
  | .SearchPhoto => some "SEARCH_PHOTO"
  | .SearchVideo => some "SEARCH_VIDEO"
  | _ => none

def SafetyLevel.notifications : SafetyLevel → Option String
  | .NotificationsFollow => some "NOTIFICATIONS_FOLLOW"
  | .NotificationsWriterV2 => some "NOTIFICATIONS_WRITER_V2"
  | _ => none

def SafetyLevel.unspecifiedDropIsExact : List SafetyLevel := [.FilterAll]

def SafetyLevel.judgesQuotes : List SafetyLevel := [.TimelineHomeHydration, .TimelineHomePromotedHydration, .DesTweetDetail]

def SafetyLevel.runsQuotePass : List SafetyLevel := [.TimelineHomeHydration, .DesTweetDetail]

/-- `rules/safety_level.rs`. -/
def quoteRerenders : List (RuleId × RerenderReason) :=
  [(.DeactivatedAuthor, .AuthorDeactivated), (.ErasedAuthor, .AuthorDeactivated),
   (.OffboardedAuthor, .AuthorInactive), (.SuspendedAuthor, .AuthorSuspended),
   (.QuotedAuthorBlocksQuotingAuthor, .AuthorBlocksViewer), (.ViewerBlocksAuthor, .Unspecified),
   (.QuotedViewerMutesAuthorNotFollowing, .Unspecified),
   (.ProtectedQuotedAuthor, .AuthorProtected)]

/-- `treatment/rpc.rs`. -/
def notificationDropReasons : List (RuleId × NotificationDrop) :=
  [(.SuspendedAuthor, .ActorSuspended), (.ProtectedAuthor, .ActorProtected),
   (.ViewerBlocksAuthor, .RecipientBlocksActor), (.ViewerMutesAuthor, .RecipientMutesActor),
   (.MutedKeyword, .MutedKeyword)]

/-- `treatment/rpc.rs`. -/
def searchDropReasons : List (RuleId × SearchDrop) :=
  [(.SuspendedAuthor, .AuthorInactive), (.DeactivatedAuthor, .AuthorInactive),
   (.ErasedAuthor, .AuthorInactive), (.OffboardedAuthor, .AuthorInactive),
   (.ProtectedAuthor, .AuthorProtected), (.SearchViewerBlocksAuthor, .ViewerBlocksAuthor),
   (.SearchViewerMutesAuthor, .ViewerMutesAuthor), (.SafeSearchNsfwAdminAuthor, .SafeSearch),
   (.SafeSearchNsfwUserAuthor, .SafeSearch), (.SafeSearchNsfwHighPrecisionUserLabel, .SafeSearch),
   (.SafeSearchNsfwHighRecallUserLabel, .SafeSearch),
   (.SafeSearchNsfwAvatarUserLabel, .SafeSearch), (.SafeSearchNsfwBannerUserLabel, .SafeSearch),
   (.SafeSearchNsfwTextUserLabel, .SafeSearch),
   (.SafeSearchAbusiveHighRecallUserLabel, .SafeSearch),
   (.SafeSearchNotGraduatedUserLabel, .SafeSearch),
   (.SafeSearchDownrankSpamReplyUserLabel, .SafeSearch),
   (.SafeSearchNsfwAdminTweetFlag, .SafeSearch), (.SafeSearchNsfwUserTweetFlag, .SafeSearch),
   (.SafeSearchNsfwHighPrecision, .SafeSearch), (.SafeSearchNsfwHighRecall, .SafeSearch),
   (.SafeSearchNsfwText, .SafeSearch), (.SafeSearchNsfwTextHighPrecision, .SafeSearch),
   (.SafeSearchNsfwVideo, .SafeSearch), (.SafeSearchNsfwCardImage, .SafeSearch),
   (.SafeSearchNsfwReportedHeuristics, .SafeSearch),
   (.SafeSearchGoreAndViolenceHighPrecision, .SafeSearch),
   (.SafeSearchGoreAndViolenceReportedHeuristics, .SafeSearch),
   (.SafeSearchGoreAndViolenceTopicHighRecall, .SafeSearch),
   (.SafeSearchGoreAndViolence, .SafeSearch), (.SafeSearchAbusive, .SafeSearch),
   (.SafeSearchBystanderAbusive, .SafeSearch), (.SafeSearchDownrankSpamReply, .SafeSearch),
   (.SafeSearchUntrustedUrl, .SafeSearch), (.Spam, .Spam), (.SpamHighRecall, .Spam),
   (.SmyteSpamTweet, .Spam), (.CopypastaSpamAllViewers, .Spam),
   (.CopypastaSpamNonFollower, .Spam), (.LegalTakedown, .Takedown),
   (.LocalLawsTakedown, .Takedown)]
-- END GENERATED rules

/-! ## Conditions: three-valued evaluation against ordinary logic -/

theorem yes_resolves : Truth.yes.resolves = true := rfl
theorem no_resolves : Truth.no.resolves = false := rfl
theorem resolves_and (a b : Truth) : (a.and b).resolves = (a.resolves && b.resolves) := by
  cases a <;> cases b <;> simp [Truth.and, Truth.resolves]
theorem resolves_or (a b : Truth) : (a.or b).resolves = (a.resolves || b.resolves) := by
  cases a <;> cases b <;> simp [Truth.or, Truth.resolves]
theorem resolves_not (a : Truth) : a.not.resolves = !a.resolves := by
  cases a <;> simp [Truth.not, Truth.resolves]
theorem and_yes {a b : Truth} : a.and b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> simp [Truth.and]
theorem and_no {a b : Truth} : a.and b = .no ↔ a = .no ∨ b = .no := by
  cases a <;> cases b <;> simp [Truth.and]
theorem or_yes {a b : Truth} : a.or b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> simp [Truth.or]
theorem or_no {a b : Truth} : a.or b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> simp [Truth.or]
theorem not_yes {a : Truth} : a.not = .yes ↔ a = .no := by cases a <;> simp [Truth.not]
theorem not_no {a : Truth} : a.not = .no ↔ a = .yes := by cases a <;> simp [Truth.not]

mutual
theorem evalAll_resolves (t : Leaf → Truth) (acc : Truth) : (cs : List Cond) →
    (Cond.evalAll t acc cs).resolves =
      (acc.resolves && Cond.holdsAll (fun l => (t l).resolves) cs)
  | [] => by simp [Cond.evalAll, Cond.holdsAll]
  | c :: cs => by
      have h := eval_resolves t c
      simp only [Cond.evalAll, Cond.holdsAll]
      split
      next e => rw [e, no_resolves] at h; simp [← h, no_resolves]
      next => rw [evalAll_resolves t _ cs, resolves_and, h, Bool.and_assoc]
theorem evalAny_resolves (t : Leaf → Truth) (acc : Truth) : (cs : List Cond) →
    (Cond.evalAny t acc cs).resolves =
      (acc.resolves || Cond.holdsAny (fun l => (t l).resolves) cs)
  | [] => by simp [Cond.evalAny, Cond.holdsAny]
  | c :: cs => by
      have h := eval_resolves t c
      simp only [Cond.evalAny, Cond.holdsAny]
      split
      next e => rw [e, yes_resolves] at h; simp [← h, yes_resolves]
      next => rw [evalAny_resolves t _ cs, resolves_or, h, Bool.or_assoc]
/-- A condition acts on its defaults exactly as ordinary logic does. The early exits and the
unknown value do not change the outcome. -/
theorem eval_resolves (t : Leaf → Truth) : (c : Cond) →
    (c.eval t).resolves = c.holds (fun l => (t l).resolves)
  | .leaf l => by simp [Cond.eval, Cond.holds]
  | .all cs => by simp [Cond.eval, Cond.holds, evalAll_resolves t _ cs, yes_resolves]
  | .any cs => by simp [Cond.eval, Cond.holds, evalAny_resolves t _ cs, no_resolves]
  | .no c => by simp [Cond.eval, Cond.holds, resolves_not, eval_resolves t c]
end

/-- `v` agrees with every decided leaf of `t`. -/
def Settles (t : Leaf → Truth) (v : Leaf → Bool) : Prop :=
  ∀ l, (t l = .yes → v l = true) ∧ (t l = .no → v l = false)

mutual
theorem evalAll_decided {t : Leaf → Truth} {v : Leaf → Bool} (h : Settles t v) (acc : Truth) :
    (cs : List Cond) →
    (Cond.evalAll t acc cs = .yes → acc = .yes ∧ Cond.holdsAll v cs = true) ∧
    (Cond.evalAll t acc cs = .no → acc = .no ∨ Cond.holdsAll v cs = false)
  | [] => by simp [Cond.evalAll, Cond.holdsAll]
  | c :: cs => by
      have hc := eval_decided h c
      simp only [Cond.evalAll, Cond.holdsAll]
      split
      next e => simp [hc.2 e]
      next e =>
        have ih := evalAll_decided h (acc.and (c.eval t)) cs
        constructor
        · intro x; have := ih.1 x; simp [and_yes] at this; simp [this, hc.1 this.1.2]
        · intro x; rcases ih.2 x with y | y
          · rcases and_no.1 y with z | z
            · exact .inl z
            · exact absurd z e
          · simp [y]
theorem evalAny_decided {t : Leaf → Truth} {v : Leaf → Bool} (h : Settles t v) (acc : Truth) :
    (cs : List Cond) →
    (Cond.evalAny t acc cs = .yes → acc = .yes ∨ Cond.holdsAny v cs = true) ∧
    (Cond.evalAny t acc cs = .no → acc = .no ∧ Cond.holdsAny v cs = false)
  | [] => by simp [Cond.evalAny, Cond.holdsAny]
  | c :: cs => by
      have hc := eval_decided h c
      simp only [Cond.evalAny, Cond.holdsAny]
      split
      next e => simp [hc.1 e]
      next e =>
        have ih := evalAny_decided h (acc.or (c.eval t)) cs
        constructor
        · intro x; rcases ih.1 x with y | y
          · rcases or_yes.1 y with z | z
            · exact .inl z
            · exact absurd z e
          · simp [y]
        · intro x; have := ih.2 x; simp [or_no] at this; simp [this, hc.2 this.1.2]
/-- A condition that comes out true or false keeps that answer however the failed inputs turn
out. Only an unknown result rests on a default. -/
theorem eval_decided {t : Leaf → Truth} {v : Leaf → Bool} (h : Settles t v) : (c : Cond) →
    (c.eval t = .yes → c.holds v = true) ∧ (c.eval t = .no → c.holds v = false)
  | .leaf l => by simpa [Cond.eval, Cond.holds] using h l
  | .all cs => by simpa [Cond.eval, Cond.holds] using evalAll_decided h .yes cs
  | .any cs => by simpa [Cond.eval, Cond.holds] using evalAny_decided h .no cs
  | .no c => by simpa [Cond.eval, Cond.holds, not_yes, not_no, and_comm] using eval_decided h c
end

/-- `a` is a subset of `b`. -/
def Sub (a b : Hydrators) : Prop := a &&& b = a
theorem Sub.or {a b c : Hydrators} (h : Sub a c) (k : Sub b c) : Sub (a ||| b) c := by
  unfold Sub at *; rw [BitVec.and_comm, BitVec.and_or_distrib_left, BitVec.and_comm c, h,
    BitVec.and_comm c, k]
theorem Sub.zero {a : Hydrators} (h : Sub a 0) : a = 0 := by unfold Sub at h; simpa using h.symm
theorem sub_zero (a : Hydrators) : Sub 0 a := by simp [Sub]
theorem sub_and (a b : Hydrators) : Sub (a &&& b) a := by
  unfold Sub; rw [BitVec.and_assoc, BitVec.and_comm b, ← BitVec.and_assoc, BitVec.and_self]

theorem or_zero {a b : Hydrators} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff

/-- An unknown value names at least one node, and only nodes of `f`. -/
def Within (f : Hydrators) : Truth → Prop | .unknown _ x => Sub x f ∧ x ≠ 0 | _ => True
theorem within_and {f : Hydrators} {a b : Truth} (h : Within f a) (k : Within f b) :
    Within f (a.and b) := by
  cases a <;> cases b <;> simp_all [Truth.and, Within]
  exact h.1.or k.1
theorem within_or {f : Hydrators} {a b : Truth} (h : Within f a) (k : Within f b) :
    Within f (a.or b) := by
  cases a <;> cases b <;> simp_all [Truth.or, Within]
  exact h.1.or k.1
mutual
theorem evalAll_within {f : Hydrators} {t : Leaf → Truth} (h : ∀ l, Within f (t l)) :
    (acc : Truth) → Within f acc → (cs : List Cond) → Within f (Cond.evalAll t acc cs)
  | _, k, [] => k
  | acc, k, c :: cs => by
      simp only [Cond.evalAll]; split
      · trivial
      · exact evalAll_within h _ (within_and k (eval_within h c)) cs
theorem evalAny_within {f : Hydrators} {t : Leaf → Truth} (h : ∀ l, Within f (t l)) :
    (acc : Truth) → Within f acc → (cs : List Cond) → Within f (Cond.evalAny t acc cs)
  | _, k, [] => k
  | acc, k, c :: cs => by
      simp only [Cond.evalAny]; split
      · trivial
      · exact evalAny_within h _ (within_or k (eval_within h c)) cs
theorem eval_within {f : Hydrators} {t : Leaf → Truth} (h : ∀ l, Within f (t l)) :
    (c : Cond) → Within f (c.eval t)
  | .leaf l => h l
  | .all cs => evalAll_within h .yes trivial cs
  | .any cs => evalAny_within h .no trivial cs
  | .no c => by
      have := eval_within h c
      simp only [Cond.eval]; cases e : c.eval t <;> simp_all [Truth.not, Within]
end

/-! ## Rules -/

/-- Whether a rule applies when every node holds the value it has now. -/
def Rule.fires (r : Rule) (c : Ctx) : Bool :=
  r.audience.cond.holds (·.holds c) && r.cond.holds (·.holds c)

theorem truth_resolves (c : Ctx) (l : Leaf) : (c.truth l).resolves = l.holds c := by
  unfold Ctx.truth Truth.of; split
  · split <;> simp_all [Truth.resolves]
  · rfl
theorem truth_within (c : Ctx) (l : Leaf) : Within c.failed (c.truth l) := by
  unfold Ctx.truth Truth.of; split
  · split <;> trivial
  next h => exact ⟨sub_and _ _, h⟩

/-- `resolves_true` is ordinary evaluation over the present values. -/
theorem rule_resolves (r : Rule) (c : Ctx) : (r.truth c).resolves = r.fires c := by
  have a := eval_resolves c.truth r.audience.cond
  have b := eval_resolves c.truth r.cond
  simp only [truth_resolves] at a b
  simp only [Rule.truth, Rule.fires]
  split
  next h => rw [h, no_resolves] at a; simp [← a, no_resolves]
  next => rw [resolves_and, a, b]
theorem rule_within (r : Rule) (c : Ctx) : Within c.failed (r.truth c) := by
  simp only [Rule.truth]; split
  · trivial
  · exact within_and (eval_within (truth_within c) _) (eval_within (truth_within c) _)

/-- `d` has the same value as `c` for each leaf that reads no node that failed in `c`. -/
def Refetch (c d : Ctx) : Prop :=
  ∀ l : Leaf, c.failed &&& l.requirements = 0 → l.holds d = l.holds c
theorem settles_of_refetch {c d : Ctx} (h : Refetch c d) : Settles c.truth (·.holds d) := by
  intro l; unfold Ctx.truth Truth.of
  split
  next e => have := h l e; split <;> simp_all
  next => simp
theorem rule_decided {c d : Ctx} (h : Refetch c d) (r : Rule) :
    (r.truth c = .yes → r.fires d = true) ∧ (r.truth c = .no → r.fires d = false) := by
  have a := eval_decided (settles_of_refetch h) r.audience.cond
  have b := eval_decided (settles_of_refetch h) r.cond
  simp only [Rule.truth, Rule.fires]
  split
  next e => simp [a.2 e]
  next e =>
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := and_yes.1 x; simp [a.1 this.1, b.1 this.2]
    · rcases and_no.1 x with y | y
      · exact absurd y e
      · simp [b.2 y]

/-! ## The rule order -/

theorem mem_rank {r : Rule} {rs : List Rule} : r ∈ rank rs ↔ r ∈ rs := by
  simp only [rank, bySeverity, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨_, _, h, _⟩; exact h
  · intro h; exact ⟨r.action.kind, by cases r.action.kind <;> simp, h, rfl⟩
theorem rank_kind (rs : List Rule) (k : ActionKind) :
    (rank rs).filter (·.action.kind == k) = rs.filter (·.action.kind == k) := by
  simp only [rank, bySeverity, List.flatMap_cons, List.flatMap_nil, List.filter_append,
    List.filter_filter, List.append_nil]
  have (j : ActionKind) : rs.filter (fun r => r.action.kind == k && r.action.kind == j) =
      if j = k then rs.filter (·.action.kind == k) else [] := by
    split
    next h => subst h; simp
    next h =>
      rw [List.filter_eq_nil_iff]; intro r _ e
      simp only [Bool.and_eq_true, beq_iff_eq] at e; exact h (e.2.symm.trans e.1)
  simp only [this]; cases k <;> simp
theorem pull (r : Rule) (b : List Rule) : (as : List (List Rule)) →
    (as.foldr (· ++ ·) (r :: b)).Perm (r :: as.foldr (· ++ ·) b)
  | [] => .refl _
  | a :: as => ((pull r b as).append_left a).trans List.perm_middle
theorem rank_perm (rs : List Rule) : (rank rs).Perm rs := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    refine .trans ?_ (.cons r ih)
    simp only [rank, bySeverity, List.flatMap_cons, List.flatMap_nil, List.filter_cons]
    cases r.action.kind
    · exact pull r _ []
    · exact pull r _ [_]
    · exact pull r _ [_, _]
    · exact pull r _ [_, _, _]
    · exact pull r _ [_, _, _, _]
    · exact pull r _ [_, _, _, _, _]
    · exact pull r _ [_, _, _, _, _, _]
/-- Severity never rises along the list. -/
def Sorted (rs : List Rule) : Prop :=
  rs.Pairwise fun a b => b.action.kind.severity ≤ a.action.kind.severity
theorem sorted_kind (k : ActionKind) (rs : List Rule) :
    Sorted (rs.filter (·.action.kind == k)) := by
  refine List.pairwise_iff_forall_sublist.2 fun {a b} h => ?_
  have ha := h.subset (List.mem_cons_self ..)
  have hb := h.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [List.mem_filter, beq_iff_eq] at ha hb
  simp [ha.2, hb.2]
theorem rank_sorted (rs : List Rule) : Sorted (rank rs) := by
  simp only [rank, bySeverity, List.flatMap_cons, List.flatMap_nil, List.append_nil, Sorted,
    List.pairwise_append, List.mem_append, List.mem_filter, beq_iff_eq]
  refine ⟨sorted_kind .., ⟨sorted_kind .., ⟨sorted_kind .., ⟨sorted_kind .., ⟨sorted_kind ..,
    ⟨sorted_kind .., sorted_kind .., ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro a ha b hb <;>
    (rw [ha.2]; cases hk : b.action.kind <;> simp [hk] at hb <;> simp [ActionKind.severity])
/-- The order is the stable sort of `sort_by_key`: any sorted list that keeps the rules of each
kind in their written order is this one. -/
theorem rank_unique {l rs : List Rule} (s : Sorted l)
    (h : ∀ k, l.filter (·.action.kind == k) = rs.filter (·.action.kind == k)) : l = rank rs := by
  have : rank rs = rank l := by simp only [rank, h]
  rw [this]; clear this h
  induction l with
  | nil => rfl
  | cons a l ih =>
    have t := List.pairwise_cons.1 s
    have ih := ih t.2
    have low (k : ActionKind) (hk : a.action.kind.severity < k.severity) :
        l.filter (·.action.kind == k) = [] := by
      rw [List.filter_eq_nil_iff]; intro b hb e
      have := t.1 b hb; simp only [beq_iff_eq] at e; rw [e] at this; omega
    conv => lhs; rw [ih]
    simp only [rank, bySeverity, List.flatMap_cons, List.flatMap_nil, List.filter_cons]
    cases e : a.action.kind <;> simp only [e, ActionKind.severity] at low <;>
      simp [low]

/-! ## The fold -/

theorem fold_nil (c : Ctx) (s : Folded) : foldRules c [] s = s := rfl
theorem fold_append (c : Ctx) (a b : List Rule) (s : Folded) :
    foldRules c (a ++ b) s = foldRules c b (foldRules c a s) := List.foldl_append ..
theorem fold_done {c : Ctx} {s : Folded} (h : s.terminal.isSome) (rs : List Rule) :
    foldRules c rs s = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [foldRules, List.foldl_cons, h, ite_true]; exact ih
theorem fold_cons {c : Ctx} {s : Folded} (h : s.terminal = none) (r : Rule) (rs : List Rule) :
    foldRules c (r :: rs) s = foldRules c rs (s.step c r (r.truth c)) := by
  simp [foldRules, List.foldl_cons, h]

/-! ### Author rules see the same facts in both contexts -/

mutual
theorem evalAll_congr {t u : Leaf → Truth} : (cs : List Cond) → (acc : Truth) →
    (∀ l ∈ Cond.leavesOf cs, t l = u l) → Cond.evalAll t acc cs = Cond.evalAll u acc cs
  | [], _, _ => rfl
  | c :: cs, acc, h => by
      simp only [Cond.leavesOf, List.mem_append] at h
      simp only [Cond.evalAll, eval_congr c fun l k => h l (.inl k),
        evalAll_congr cs _ fun l k => h l (.inr k)]
theorem evalAny_congr {t u : Leaf → Truth} : (cs : List Cond) → (acc : Truth) →
    (∀ l ∈ Cond.leavesOf cs, t l = u l) → Cond.evalAny t acc cs = Cond.evalAny u acc cs
  | [], _, _ => rfl
  | c :: cs, acc, h => by
      simp only [Cond.leavesOf, List.mem_append] at h
      simp only [Cond.evalAny, eval_congr c fun l k => h l (.inl k),
        evalAny_congr cs _ fun l k => h l (.inr k)]
theorem eval_congr {t u : Leaf → Truth} : (c : Cond) → (∀ l ∈ c.leaves, t l = u l) →
    c.eval t = c.eval u
  | .leaf l, h => h l (by simp [Cond.leaves])
  | .all cs, h => evalAll_congr cs _ h
  | .any cs, h => evalAny_congr cs _ h
  | .no c, h => by simp only [Cond.eval, eval_congr c h]
end
theorem rule_congr {c d : Ctx} (r : Rule)
    (h : ∀ l ∈ r.audience.cond.leaves ++ r.cond.leaves, c.truth l = d.truth l) :
    r.truth c = r.truth d := by
  simp only [List.mem_append] at h
  simp only [Rule.truth, eval_congr r.audience.cond fun l k => h l (.inl k),
    eval_congr r.cond fun l k => h l (.inr k)]

/-- `Rule::is_user_only`, which `Policy::user` asserts at startup. -/
def Leaf.isUser : Leaf → Bool | .user _ => true | .post _ => false
def Action.userOnly : Action → Bool | .drop _ | .tombstone _ | .media _ | .limit _ => true | _ => false
def Rule.userOnly (r : Rule) : Bool :=
  r.action.userOnly && (r.audience.cond.leaves ++ r.cond.leaves).all Leaf.isUser
def SafetyLevel.all : List SafetyLevel :=
  [.FilterAll, .TimelineHome, .TimelineHomeRecommendations, .TimelineHomeHydration,
   .TimelineHomePromotedHydration, .DesTweetDetail, .ImmersiveExpandedRecommendations,
   .QuotedTweetRules, .NotificationsFollow, .NotificationsWriterV2, .SearchTop, .SearchLatest,
   .SearchPhoto, .SearchVideo]
theorem mem_levels (l : SafetyLevel) : l ∈ SafetyLevel.all := by cases l <;> decide
theorem levels_user_only (l : SafetyLevel) : l.rules.user.all Rule.userOnly = true := by
  cases l <;> decide +kernel

theorem Sub.trans {a b c : Hydrators} (h : Sub a b) (k : Sub b c) : Sub a c := by
  unfold Sub at *; rw [← h, BitVec.and_assoc, k]
theorem sub_left (a b : Hydrators) : Sub a (a ||| b) := by
  unfold Sub; ext i; simp only [BitVec.getElem_and, BitVec.getElem_or]; cases a[i] <;> simp
theorem sub_right (a b : Hydrators) : Sub b (a ||| b) := by rw [BitVec.or_comm]; exact sub_left ..
theorem sub_foldr {x : Hydrators} {xs : List Hydrators} (z : Hydrators) (h : x ∈ xs) :
    Sub x (xs.foldr (· ||| ·) z) := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.1 h with rfl | k
    · exact sub_left ..
    · exact (ih k).trans (sub_right ..)

theorem author_holds (c : Ctx) (l : UserLeaf) (q : c.quote = none) (us : List Rule) :
    l.holds (c.authorView us) = l.holds c := by
  cases l <;> simp [UserLeaf.holds, Ctx.authorView, Ctx.profile, Ctx.edge, Ctx.pairEdge,
    Ctx.viewerIs, q]
theorem author_rule {c : Ctx} (q : c.quote = none) {us : List Rule} {r : Rule} (m : r ∈ us)
    (u : r.userOnly = true) : r.truth (c.authorView us) = r.truth c := by
  refine rule_congr r fun l hl => ?_
  simp only [Rule.userOnly, Bool.and_eq_true, List.all_eq_true] at u
  have hu := u.2 l hl
  have s : Sub l.requirements (reads us) :=
    (sub_foldr _ (List.mem_map_of_mem hl)).trans (sub_foldr _ (List.mem_map_of_mem m))
  cases l with
  | post _ => cases hu
  | user l =>
    have e : (c.authorView us).failed &&& Leaf.requirements (.user l) =
        c.failed &&& Leaf.requirements (.user l) := by
      simp only [Ctx.authorView]; unfold Sub at s
      rw [BitVec.and_assoc, BitVec.and_comm (reads us), s]
    simp only [Ctx.truth, e, Leaf.holds, author_holds c l q us]
theorem complete_user {a : Action} (h : a.userOnly = true) (c d : Ctx) :
    a.complete c = a.complete d := by cases a <;> simp_all [Action.userOnly, Action.complete]

theorem author_fold {c : Ctx} (q : c.quote = none) {us rs : List Rule}
    (m : ∀ r ∈ rs, r ∈ us ∧ r.userOnly = true) (s : Folded) :
    foldRules (c.authorView us) rs s = foldRules c rs s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have hr := m r (List.mem_cons_self ..)
    have ih := ih fun r h => m r (List.mem_cons_of_mem _ h)
    by_cases h : s.terminal.isSome
    · simp only [fold_done h]
    · have h : s.terminal = none := by simpa using h
      have k := hr.2; simp only [Rule.userOnly, Bool.and_eq_true] at k
      rw [fold_cons h, fold_cons h, ih]
      simp only [Folded.step, author_rule q hr.1 hr.2, complete_user k.1 (c.authorView us) c]

/-- The two phases, over different contexts, amount to one pass over author rules then post
rules. -/
theorem evaluate_one_pass {p : PostRules} {c : Ctx} (q : c.quote = none)
    (u : p.user.all Rule.userOnly = true) :
    p.evaluate c = finish (foldRules c (rank p.user ++ rank p.post) {}) c.failed := by
  have m : ∀ r ∈ rank p.user, r ∈ p.user ∧ r.userOnly = true := fun r h =>
    ⟨mem_rank.1 h, (List.all_eq_true.1 u) r (mem_rank.1 h)⟩
  simp only [PostRules.evaluate, author_fold q m, fold_append]
  split
  next h => rw [fold_done h]
  next => rfl

/-! ### Failures and the defaults a verdict rests on -/

theorem relied_zero {s : Folded} {v : Verdict} (h : s.reliedOn v = 0) : s.onWithholding = 0 := by
  unfold Folded.reliedOn at h; split at h <;> simp_all
theorem relied_shown {s : Folded} {l m e} (h : s.reliedOn (.Shown l m e) = 0) :
    s.onWithholding = 0 ∧ s.onMedia = 0 ∧ s.onEngagement = 0 := by
  simpa [Folded.reliedOn, or_zero, and_assoc] using h

theorem apply_defaults (s : Folded) (i : RuleId) (x : Contribution) :
    (s.apply i x).onWithholding = s.onWithholding ∧ (s.apply i x).onMedia = s.onMedia ∧
    (s.apply i x).onEngagement = s.onEngagement := by cases x <;> simp [Folded.apply]
/-- What a step adds to each bucket of defaults. -/
theorem step_defaults (s : Folded) (c : Ctx) (r : Rule) (t : Truth) :
    let s' := s.step c r t
    let u := match t with
      | .unknown _ f => if s.admits r.action.kind then s.admit r.action.kind.bucket f else s
      | _ => s
    s'.onWithholding = u.onWithholding ∧ s'.onMedia = u.onMedia ∧
      s'.onEngagement = u.onEngagement := by
  simp only [Folded.step]
  split <;> (try split) <;> simp [apply_defaults]

/-- Each bucket holds only nodes that failed. -/
def Folded.Bounded (f : Hydrators) (s : Folded) : Prop :=
  Sub s.onWithholding f ∧ Sub s.onMedia f ∧ Sub s.onEngagement f
theorem step_bounded {c : Ctx} {s : Folded} (r : Rule) (h : s.Bounded c.failed) :
    (s.step c r (r.truth c)).Bounded c.failed := by
  have d := step_defaults s c r (r.truth c)
  have w := rule_within r c
  unfold Folded.Bounded at *
  rw [d.1, d.2.1, d.2.2]
  cases e : r.truth c with
  | yes => exact h
  | no => exact h
  | unknown b f =>
    rw [e] at w; simp only
    split
    · cases r.action.kind.bucket <;> simp only [Folded.admit]
      · exact ⟨h.1.or w.1, h.2⟩
      · exact ⟨h.1, h.2.1.or w.1, h.2.2⟩
      · exact ⟨h.1, h.2.1, h.2.2.or w.1⟩
    · exact h
theorem fold_bounded {c : Ctx} (rs : List Rule) {s : Folded} (h : s.Bounded c.failed) :
    (foldRules c rs s).Bounded c.failed := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih =>
    by_cases k : s.terminal.isSome
    · rw [fold_done k]; exact h
    · rw [fold_cons (by simpa using k)]; exact ih (step_bounded r h)

theorem finish_defaults (s : Folded) (f : Hydrators) :
    (finish s f).defaults = s.reliedOn s.verdict := by unfold finish; split <;> rfl
theorem finish_verdict (s : Folded) (f : Hydrators) : (finish s f).verdict = s.verdict := by
  unfold finish; split <;> rfl

/-- The recorded defaults are nodes that did fail. -/
theorem defaults_failed {p : PostRules} {c : Ctx} (q : c.quote = none)
    (u : p.user.all Rule.userOnly = true) : Sub (p.evaluate c).defaults c.failed := by
  rw [evaluate_one_pass q u, finish_defaults]
  have b : (foldRules c (rank p.user ++ rank p.post) {}).Bounded c.failed :=
    fold_bounded _ ⟨sub_zero _, sub_zero _, sub_zero _⟩
  unfold Folded.reliedOn
  split
  · exact b.1
  · exact b.1
  · exact b.1.or b.2.1
  · exact (b.1.or b.2.1).or b.2.2
/-- A failure in the must-have tier, and nothing else, makes an evaluation partial. -/
theorem partial_iff (p : PostRules) (c : Ctx) :
    (∃ v d, p.evaluate c = .Partial v d) ↔ hasMustHave c.failed = true := by
  simp only [PostRules.evaluate, finish]; split <;> simp_all
/-- With every node read, the answer is complete and rests on no default. -/
theorem complete_without_failures {p : PostRules} {c : Ctx} (q : c.quote = none)
    (u : p.user.all Rule.userOnly = true) (f : c.failed = 0) :
    p.evaluate c = .Complete (p.evaluate c).verdict 0 := by
  have d := defaults_failed q u; rw [f] at d
  have z := d.zero
  have e : hasMustHave c.failed = false := by rw [f]; decide +kernel
  simp only [PostRules.evaluate, finish, e, Bool.false_eq_true, ite_false] at z ⊢
  simp only [Evaluation.defaults] at z; rw [z]; rfl

/-! ### What a level decides, without the machinery

Every level that ranking uses has only drops, tombstones and media restrictions. For those the
verdict has a two-line description. -/

def Rule.withholds (r : Rule) : Bool :=
  match r.action with | .drop _ | .tombstone _ => true | _ => false
def Rule.outcome (r : Rule) : Option Withholding :=
  match r.action with | .drop x => some (.drop x) | .tombstone x => some (.tombstone x) | _ => none
def Rule.restriction (r : Rule) : Option (Decided Media) :=
  match r.action with | .media m => some ⟨m, r.id⟩ | _ => none
def Rule.plain (r : Rule) : Bool := r.withholds || r.restriction.isSome

/-- The first applicable drop or tombstone. -/
def firstDrop (c : Ctx) (rs : List Rule) : Option (Decided Withholding) :=
  rs.findSome? fun r => if r.fires c then r.outcome.map (⟨·, r.id⟩) else none
/-- The first applicable media restriction. -/
def firstBlur (c : Ctx) (rs : List Rule) : Option (Decided Media) :=
  rs.findSome? fun r => if r.fires c then r.restriction else none
def decide_ (c : Ctx) (rs : List Rule) : Verdict :=
  match firstDrop c rs with
  | some w => .Withheld w
  | none => .Shown none (firstBlur c rs) none
def PostRules.ranked (p : PostRules) : List Rule := rank p.user ++ rank p.post

theorem step_plain {c : Ctx} {s : Folded} {r : Rule} (p : r.plain = true)
    (h : s.terminal = none) (l : s.label = none) (e : s.engagement = none) :
    let s' := s.step c r (r.truth c)
    s'.label = none ∧ s'.engagement = none ∧
    s'.terminal = (if r.fires c then r.outcome.map (fun w => .Withheld ⟨w, r.id⟩) else none) ∧
    s'.media = s.media.or (if r.fires c then r.restriction else none) := by
  have a : ∀ b f, (s.admit b f).terminal = none ∧ (s.admit b f).label = none ∧
      (s.admit b f).engagement = none ∧ (s.admit b f).media = s.media := by
    intro b f; cases b <;> simp [Folded.admit, h, l, e]
  have m := rule_resolves r c
  obtain ⟨i, au, co, ac⟩ := r
  simp only [Rule.plain, Rule.withholds, Rule.restriction] at p
  simp only [Folded.step, m]
  generalize hu : (match Rule.truth _ c with
    | .unknown _ f => if s.admits _ then s.admit _ f else s
    | _ => s) = u
  have hu : u.terminal = none ∧ u.label = none ∧ u.engagement = none ∧ u.media = s.media := by
    rw [← hu]; split
    · split
      · exact a ..
      · exact ⟨h, l, e, rfl⟩
    · exact ⟨h, l, e, rfl⟩
  cases ac <;> simp_all [Action.kind, Folded.suppresses, Action.complete, Folded.apply,
    Rule.outcome, Rule.restriction] <;> cases hf : Rule.fires _ c <;> simp_all
  cases hs : s.media <;> simp_all

theorem fold_plain {c : Ctx} (rs : List Rule) {s : Folded} (p : rs.all Rule.plain = true)
    (h : s.terminal = none) (l : s.label = none) (e : s.engagement = none) :
    (foldRules c rs s).verdict = (match firstDrop c rs with
      | some w => .Withheld w
      | none => .Shown none (s.media.or (firstBlur c rs)) none) := by
  induction rs generalizing s with
  | nil => simp [fold_nil, Folded.verdict, h, l, e, firstDrop, firstBlur]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at p
    obtain ⟨hl, he, ht, hm⟩ := step_plain (c := c) p.1 h l e
    rw [fold_cons h]
    simp only [firstDrop, firstBlur, List.findSome?_cons] at ih ⊢
    cases f : r.fires c
    · simp only [f, Bool.false_eq_true, ite_false, Option.or_none] at ht hm ⊢
      rw [ih p.2 ht hl he, hm]
    · simp only [f, ite_true] at ht hm ⊢
      cases o : r.outcome with
      | some w =>
        rw [o] at ht; simp only [Option.map_some] at ht ⊢
        rw [fold_done (by rw [ht]; rfl)]; simp [Folded.verdict, ht]
      | none =>
        rw [o] at ht; simp only [Option.map_none] at ht ⊢
        rw [ih p.2 ht hl he, hm]
        cases s.media <;> cases r.restriction <;> simp

/-- The levels whose rules only drop, tombstone or blur. -/
def SafetyLevel.isPlain (l : SafetyLevel) : Bool := (l.rules.user ++ l.rules.post).all Rule.plain
theorem plain_levels (l : SafetyLevel) : l.isPlain =
    !([.TimelineHomeHydration, .TimelineHomePromotedHydration, .DesTweetDetail] : List SafetyLevel).contains l := by
  cases l <;> decide +kernel
theorem ranked_plain {l : SafetyLevel} (h : l.isPlain = true) :
    l.rules.ranked.all Rule.plain = true := by
  simp only [SafetyLevel.isPlain, List.all_eq_true, List.mem_append, PostRules.ranked,
    mem_rank] at *
  exact h

/-- The verdict of a plain level is its first applicable drop or, failing that, a shown post with
its first applicable media restriction. -/
theorem level_verdict {l : SafetyLevel} (h : l.isPlain = true) {c : Ctx} (q : c.quote = none) :
    (l.rules.evaluate c).verdict = decide_ c l.rules.ranked := by
  rw [evaluate_one_pass q (levels_user_only l), finish_verdict]
  have := fold_plain (c := c) (s := {}) _ (ranked_plain h) rfl rfl rfl
  simpa [decide_, PostRules.ranked] using this

theorem firstDrop_isSome {c : Ctx} {rs : List Rule} :
    (firstDrop c rs).isSome ↔ ∃ r ∈ rs, r.withholds = true ∧ r.fires c = true := by
  simp only [firstDrop, List.isSome_findSome?, List.any_eq_true]
  constructor
  · rintro ⟨r, m, h⟩; refine ⟨r, m, ?_⟩
    cases f : r.fires c <;> simp only [f] at h
    · cases h
    · cases a : r.action <;> simp_all [Rule.outcome, Rule.withholds]
  · rintro ⟨r, m, w, f⟩; refine ⟨r, m, ?_⟩
    cases a : r.action <;> simp_all [Rule.outcome, Rule.withholds]
/-- A plain level withholds a post exactly when one of its drops or tombstones applies. The order
of the lists affects the reported reason, never whether the post is withheld. -/
theorem withheld_iff {l : SafetyLevel} (h : l.isPlain = true) {c : Ctx} (q : c.quote = none) :
    (l.rules.evaluate c).verdict.withheld = true ↔
      ∃ r ∈ l.rules.user ++ l.rules.post, r.withholds = true ∧ r.fires c = true := by
  have e : (decide_ c l.rules.ranked).withheld = (firstDrop c l.rules.ranked).isSome := by
    unfold decide_; cases firstDrop c l.rules.ranked <;> rfl
  rw [level_verdict h q, e, firstDrop_isSome]
  simp only [PostRules.ranked, List.mem_append, mem_rank]

theorem step_terminal {c : Ctx} {s : Folded} {r : Rule} (w : r.withholds = true)
    (f : r.fires c = true) : (s.step c r (r.truth c)).terminal.isSome := by
  have m := rule_resolves r c; rw [f] at m
  obtain ⟨i, au, co, ac⟩ := r
  cases ac <;> simp_all [Rule.withholds, Folded.step, Action.kind, Folded.suppresses,
    Action.complete, Folded.apply]
/-- On every level an applicable drop or tombstone keeps the post from being shown as ordinary
content. It is withheld, or its author gets an appeal notice, which outranks a drop. -/
theorem fold_terminal {c : Ctx} {rs : List Rule} {r : Rule} (m : r ∈ rs)
    (w : r.withholds = true) (f : r.fires c = true) (s : Folded) :
    (foldRules c rs s).terminal.isSome := by
  induction rs generalizing s with
  | nil => cases m
  | cons a rs ih =>
    by_cases h : s.terminal.isSome
    · rw [fold_done h]; exact h
    · rw [fold_cons (by simpa using h)]
      rcases List.mem_cons.1 m with rfl | m
      · rw [fold_done (step_terminal w f)]; exact step_terminal w f
      · exact ih m _

/-! ### When a verdict survives a failed lookup -/

theorem or_ne_left {a b : Hydrators} (h : a ≠ 0) : a ||| b ≠ 0 := fun e => h (or_zero.1 e).1
theorem or_ne_right {a b : Hydrators} (h : b ≠ 0) : a ||| b ≠ 0 := fun e => h (or_zero.1 e).2
theorem fold_grows {c : Ctx} (rs : List Rule) (s : Folded) :
    (s.onWithholding ≠ 0 → (foldRules c rs s).onWithholding ≠ 0) ∧
    (s.onMedia ≠ 0 → (foldRules c rs s).onMedia ≠ 0) := by
  induction rs generalizing s with
  | nil => exact ⟨id, id⟩
  | cons r rs ih =>
    by_cases h : s.terminal.isSome
    · rw [fold_done h]; exact ⟨id, id⟩
    · rw [fold_cons (by simpa using h)]
      have d := step_defaults s c r (r.truth c)
      refine ⟨fun k => (ih _).1 ?_, fun k => (ih _).2 ?_⟩
      · rw [d.1]; split
        · split
          · cases r.action.kind.bucket <;> simp only [Folded.admit]
            · exact or_ne_left k
            · exact k
            · exact k
          · exact k
        · exact k
      · rw [d.2.1]; split
        · split
          · cases r.action.kind.bucket <;> simp only [Folded.admit]
            · exact k
            · exact or_ne_left k
            · exact k
          · exact k
        · exact k

theorem unknown_withholding {c : Ctx} {s : Folded} {r : Rule} {b f} (w : r.withholds = true)
    (e : r.truth c = .unknown b f) (rs : List Rule) :
    (foldRules c rs (s.step c r (r.truth c))).onWithholding ≠ 0 := by
  refine (fold_grows rs _).1 ?_
  rw [(step_defaults s c r (r.truth c)).1, e]
  have n := rule_within r c; rw [e] at n
  obtain ⟨i, au, co, ac⟩ := r
  cases ac <;> simp_all [Rule.withholds, Action.kind, Folded.admits, Folded.suppresses,
    ActionKind.bucket, Folded.admit] <;> exact fun _ => n.2
theorem unknown_media {c : Ctx} {s : Folded} {r : Rule} {b f} (w : r.restriction.isSome)
    (z : s.media = none) (e : r.truth c = .unknown b f) (rs : List Rule) :
    (foldRules c rs (s.step c r (r.truth c))).onMedia ≠ 0 := by
  refine (fold_grows rs _).2 ?_
  rw [(step_defaults s c r (r.truth c)).2.1, e]
  have n := rule_within r c; rw [e] at n
  obtain ⟨i, au, co, ac⟩ := r
  cases ac <;> simp_all [Rule.restriction, Action.kind, Folded.admits, Folded.suppresses,
    ActionKind.bucket, Folded.admit] <;> exact fun _ => n.2

theorem decided_fires {c d : Ctx} (h : Refetch c d) {r : Rule}
    (k : ∀ b f, r.truth c ≠ .unknown b f) : r.fires d = r.fires c := by
  have m := rule_resolves r c
  cases e : r.truth c with
  | yes => rw [(rule_decided h r).1 e, ← m, e]; rfl
  | no => rw [(rule_decided h r).2 e, ← m, e]; rfl
  | unknown b f => exact absurd e (k b f)

theorem drop_settled {c d : Ctx} (h : Refetch c d) (rs : List Rule) {s : Folded}
    (p : rs.all Rule.plain = true) (t : s.terminal = none) (l : s.label = none)
    (e : s.engagement = none) (z : (foldRules c rs s).onWithholding = 0) :
    firstDrop d rs = firstDrop c rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at p
    obtain ⟨hl, he, ht, _⟩ := step_plain (c := c) p.1 t l e
    rw [fold_cons t] at z
    simp only [firstDrop, List.findSome?_cons] at ih ⊢
    cases o : r.outcome with
    | none =>
      rw [o] at ht; simp only [Option.map_none, ite_self] at ht ⊢
      exact ih p.2 ht hl he z
    | some w =>
      have hw : r.withholds = true := by
        unfold Rule.outcome at o; unfold Rule.withholds; split at o <;> simp_all
      have k : ∀ b f, r.truth c ≠ .unknown b f := fun b f x => unknown_withholding hw x rs z
      rw [decided_fires h k]
      cases f : r.fires c
      · rw [f] at ht; simp only [Bool.false_eq_true, ite_false] at ht ⊢
        exact ih p.2 ht hl he z
      · simp
theorem blur_settled {c d : Ctx} (h : Refetch c d) (rs : List Rule) {s : Folded}
    (p : rs.all Rule.plain = true) (t : s.terminal = none) (l : s.label = none)
    (e : s.engagement = none) (m : s.media = none) (n : firstDrop c rs = none)
    (z : (foldRules c rs s).onMedia = 0) : firstBlur d rs = firstBlur c rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at p
    obtain ⟨hl, he, ht, hm⟩ := step_plain (c := c) p.1 t l e
    rw [fold_cons t] at z
    simp only [firstBlur, firstDrop, List.findSome?_cons] at ih n ⊢
    have n1 : (if r.fires c then r.outcome.map (⟨·, r.id⟩ : _ → Decided Withholding) else none) =
        none := by split at n <;> simp_all
    have n2 := n; rw [n1] at n2
    have ht : (s.step c r (r.truth c)).terminal = none := by
      rw [ht]; cases f : r.fires c <;> simp_all
    cases o : r.restriction with
    | none =>
      rw [o] at hm; simp only [ite_self, Option.or_none] at hm ⊢
      exact ih p.2 ht hl he (hm.trans m) n2 z
    | some w =>
      have k : ∀ b f, r.truth c ≠ .unknown b f := fun b f x =>
        unknown_media (by rw [o]; rfl) m x rs z
      rw [decided_fires h k]
      cases f : r.fires c
      · rw [f] at hm; simp only [Bool.false_eq_true, ite_false, Option.or_none] at hm ⊢
        exact ih p.2 ht hl he (hm.trans m) n2 z
      · simp

/-- This is what `fail_open_defaults` is for. On a plain level, if a verdict rests on no default
then it is the verdict that successful lookups would have given, whatever they returned. -/
theorem verdict_survives {l : SafetyLevel} (p : l.isPlain = true) {c d : Ctx}
    (qc : c.quote = none) (qd : d.quote = none) (h : Refetch c d)
    (z : (l.rules.evaluate c).defaults = 0) :
    (l.rules.evaluate d).verdict = (l.rules.evaluate c).verdict := by
  have v := level_verdict p qc
  rw [level_verdict p qd, v]
  rw [evaluate_one_pass qc (levels_user_only l), finish_defaults] at z
  rw [evaluate_one_pass qc (levels_user_only l), finish_verdict] at v
  have a := ranked_plain p
  have w := drop_settled h _ a (s := {}) rfl rfl rfl (relied_zero z)
  unfold decide_; rw [w]
  cases n : firstDrop c l.rules.ranked with
  | some _ => rfl
  | none =>
    simp only [decide_, n] at v
    change _ = Verdict.Shown _ _ _ at v
    have z' : (foldRules c l.rules.ranked {}).reliedOn (.Shown none (firstBlur c l.rules.ranked) none) = 0 := by
      rw [← v]; exact z
    rw [blur_settled h _ a (s := {}) rfl rfl rfl rfl n (relied_shown z').2.1]

/-! ## The compiled guard: `rules/rule_spec/compiled.rs`

Production does not evaluate every rule. It compiles each one to a mask over 64 facts and at most
one label per side, and skips a rule whose mask does not match. A set of bits is a list of named
facts here. The generator checks that the 64 names have distinct bits. -/

/-- One arm of `compile_leaf`: the exact fact, the implied facts and the labels it requires. -/
structure LeafGuard where
  exact : Option Fact
  implied : List Fact
  tweet : Option Label
  author : Option AuthorLabel

-- BEGIN GENERATED guards
def UserLeaf.guard : UserLeaf → LeafGuard
  | .ViewerLoggedOut => ⟨(some .VIEWER_LOGGED_OUT), [], none, none⟩
  | .IsQuotedInnerTweet => ⟨(some .IS_QUOTED_INNER), [], none, none⟩
  | .RequestCountryIn .AgeVerification => ⟨(some .COUNTRY_AGE_VERIFICATION), [], none, none⟩
  | .RequestCountryIn .Tombstone => ⟨(some .COUNTRY_TOMBSTONE), [], none, none⟩
  | .RequestCountryIn .LocalRegulations => ⟨(some .COUNTRY_LOCAL_REGS), [], none, none⟩
  | .RequestCountryIn .NsfwGating => ⟨none, [], none, none⟩
  | .ClientVerifyBlurSupportIs .Supported => ⟨(some .VERIFY_BLUR_SUPPORTED), [], none, none⟩
  | .ClientVerifyBlurSupportIs .Unsupported => ⟨(some .VERIFY_BLUR_UNSUPPORTED), [], none, none⟩
  | .ClientVerifyBlurSupportIs .IosNeedsUpdate => ⟨(some .VERIFY_BLUR_IOS), [], none, none⟩
  | .ClientVerifyBlurSupportIs .AndroidNeedsUpdate => ⟨(some .VERIFY_BLUR_ANDROID), [], none, none⟩
  | .ClientHas .ModernBlur => ⟨(some .CLIENT_MODERN_BLUR), [], none, none⟩
  | .ClientHas .FosnrRules => ⟨(some .CLIENT_FOSNR_RULES), [], none, none⟩
  | .ClientHas .FosnrFallbackDrops => ⟨(some .CLIENT_FOSNR_FALLBACK), [], none, none⟩
  | .ClientHas .GoreBlurIgnoresSettings => ⟨(some .CLIENT_GORE_IGNORES_SETTINGS), [], none, none⟩
  | .ClientHas .StaleTweetLimits => ⟨(some .CLIENT_STALE_LIMITS), [], none, none⟩
  | .ClientHas .CommunityViewerRemovedLimits => ⟨(some .CLIENT_COMMUNITY_REMOVED_LIMITS), [], none, none⟩
  | .RuleSwitchEnabled .RegulatedGoodsGambling => ⟨(some .SWITCH_GAMBLING), [], none, none⟩
  | .ViewerUnderage => ⟨(some .VIEWER_UNDERAGE), [], none, none⟩
  | .ViewerNoStatedAge => ⟨(some .VIEWER_NO_STATED_AGE), [], none, none⟩
  | .ViewerAllowsSensitiveMedia => ⟨(some .VIEWER_ALLOWS_SENSITIVE), [], none, none⟩
  | .ViewerAccountOrRequestCountryIn .NsfwGating => ⟨(some .COUNTRY_NSFW_GATING), [], none, none⟩
  | .ViewerAccountOrRequestCountryIn .AgeVerification => ⟨none, [], none, none⟩
  | .ViewerAccountOrRequestCountryIn .Tombstone => ⟨none, [], none, none⟩
  | .ViewerAccountOrRequestCountryIn .LocalRegulations => ⟨none, [], none, none⟩
  | .ViewerHasVerifiedBadge => ⟨(some .VIEWER_HAS_VERIFIED_BADGE), [], none, none⟩
  | .ViewerReadOnly => ⟨(some .VIEWER_READ_ONLY), [], none, none⟩
  | .ViewerIsSuspended => ⟨(some .VIEWER_IS_SUSPENDED), [], none, none⟩
  | .ViewerIsDeactivated => ⟨(some .VIEWER_IS_DEACTIVATED), [], none, none⟩
  | .ViewerHasUqfEnabled => ⟨(some .VIEWER_HAS_UQF), [], none, none⟩
  | .ViewerMentionFilterIsFollowing => ⟨(some .VIEWER_MENTION_FOLLOWING), [], none, none⟩
  | .ViewerFiltersNoConfirmedEmail => ⟨none, [.VIEWER_HAS_NOTIF_FILTERS], none, none⟩
  | .ViewerFiltersNoConfirmedPhone => ⟨none, [.VIEWER_HAS_NOTIF_FILTERS], none, none⟩
  | .ViewerFiltersDefaultProfileImage => ⟨none, [.VIEWER_HAS_NOTIF_FILTERS], none, none⟩
  | .ViewerFiltersNewUsers => ⟨none, [.VIEWER_HAS_NOTIF_FILTERS], none, none⟩
  | .ViewerFiltersNotFollowedBy => ⟨none, [.VIEWER_HAS_NOTIF_FILTERS], none, none⟩
  | .ViewerIsAuthor => ⟨(some .VIEWER_IS_AUTHOR), [], none, none⟩
  | .AuthorIsSuspended => ⟨(some .AUTHOR_SUSPENDED), [], none, none⟩
  | .AuthorIsDeactivated => ⟨(some .AUTHOR_DEACTIVATED), [], none, none⟩
  | .AuthorIsErased => ⟨(some .AUTHOR_ERASED), [], none, none⟩
  | .AuthorIsOffboarded => ⟨(some .AUTHOR_OFFBOARDED), [], none, none⟩
  | .AuthorIsProtected => ⟨(some .AUTHOR_PROTECTED), [], none, none⟩
  | .AuthorIsNsfwUser => ⟨(some .AUTHOR_NSFW_USER), [.ANY_NSFW_FLAG, .AUTHOR_HAS_ANY_LABEL_OR_NSFW], none, none⟩
  | .AuthorIsNsfwAdmin => ⟨(some .AUTHOR_NSFW_ADMIN), [.ANY_NSFW_FLAG, .AUTHOR_HAS_ANY_LABEL_OR_NSFW], none, none⟩
  | .AuthorHasLabel label => ⟨none, [.AUTHOR_HAS_ANY_LABEL, .AUTHOR_HAS_ANY_LABEL_OR_NSFW], none, (some label)⟩
  | .ViewerFollowsAuthor => ⟨(some .VIEWER_FOLLOWS_AUTHOR), [], none, none⟩
  | .ViewerBlocksAuthor => ⟨(some .VIEWER_BLOCKS_AUTHOR), [], none, none⟩
  | .ViewerMutesAuthor => ⟨(some .VIEWER_MUTES_AUTHOR), [], none, none⟩
  | .ViewerIsBlockedByAuthor => ⟨(some .VIEWER_BLOCKED_BY_AUTHOR), [], none, none⟩
  | .AuthorFollowsViewer => ⟨(some .AUTHOR_FOLLOWS_VIEWER), [], none, none⟩
  | .IsSourceTweet => ⟨none, [], none, none⟩
  | .RequestCountryIs _ => ⟨none, [], none, none⟩
  | .ViewerOptInSafeSearch => ⟨none, [], none, none⟩
  | .ViewerOptInHideBlockedAndMuted => ⟨none, [], none, none⟩
  | .SearchQueryScopedToAuthor => ⟨none, [], none, none⟩
  | .ViewerHasBlinkLabel => ⟨none, [], none, none⟩
  | .IsSelfQuote => ⟨none, [], none, none⟩
  | .AuthorHasDefaultProfileImage => ⟨none, [], none, none⟩
  | .AuthorIsNewAccount => ⟨none, [], none, none⟩
  | .AuthorHasConfirmedEmail => ⟨none, [], none, none⟩
  | .AuthorHasVerifiedPhone => ⟨none, [], none, none⟩
  | .AuthorBlocksOuterAuthor => ⟨none, [], none, none⟩
  | .OuterAuthorFollowsAuthor => ⟨none, [], none, none⟩

def PostLeaf.guard : PostLeaf → LeafGuard
  | .TweetIsRetweet => ⟨(some .POST_IS_RETWEET), [], none, none⟩
  | .TweetHasLabel label => ⟨none, [.POST_HAS_ANY_LABEL, .POST_HAS_NSFW_LABEL_OR_FLAG], (some label), none⟩
  | .TweetNsfwUserFlag => ⟨(some .POST_NSFW_USER), [.ANY_NSFW_FLAG, .POST_HAS_NSFW_LABEL_OR_FLAG], none, none⟩
  | .TweetNsfwAdminFlag => ⟨(some .POST_NSFW_ADMIN), [.ANY_NSFW_FLAG, .POST_HAS_NSFW_LABEL_OR_FLAG], none, none⟩
  | .TweetHasDmcaMedia => ⟨(some .POST_HAS_DMCA_MEDIA), [], none, none⟩
  | .TweetLegalTakedownInRequestCountry => ⟨none, [.POST_HAS_TAKEDOWN], none, none⟩
  | .TweetLocalLawsTakedownInRequestCountry => ⟨none, [.POST_HAS_TAKEDOWN], none, none⟩
  | .TweetMediaGeoRestrictedInRequestCountry => ⟨none, [.POST_HAS_GEO_MEDIA], none, none⟩
  | .TweetIsNullcast => ⟨(some .POST_IS_NULLCAST), [], none, none⟩
  | .TweetIsCommunityTweet => ⟨(some .POST_IS_COMMUNITY), [], none, none⟩
  | .TweetHasExclusiveContent => ⟨(some .POST_HAS_EXCLUSIVE), [], none, none⟩
  | .TweetIsTrustedFriendsTweet => ⟨(some .POST_IS_TRUSTED_FRIENDS), [], none, none⟩
  | .TweetHasArticle => ⟨(some .POST_HAS_ARTICLE), [], none, none⟩
  | .TweetHasNarrowcastPlace => ⟨(some .POST_HAS_NARROWCAST), [], none, none⟩
  | .TweetHasConversationControl _ => ⟨none, [.POST_HAS_CONVO_CONTROL], none, none⟩
  | .ViewerIsConversationRootAuthor => ⟨none, [.POST_HAS_CONVO_CONTROL], none, none⟩
  | .ViewerIsInvitedToConversation => ⟨none, [.POST_HAS_CONVO_CONTROL], none, none⟩
  | .ReactedToPostHasLabel _ => ⟨none, [.POST_HAS_REACTED_TO_LABEL], none, none⟩
  | .ReactedToAuthorIsProtected => ⟨(some .POST_REACTED_TO_PROTECTED), [], none, none⟩
  | .TweetHasMedia => ⟨(some .POST_HAS_MEDIA), [], none, none⟩
  | .TweetIsSupersededEdit => ⟨(some .POST_IS_SUPERSEDED_EDIT), [], none, none⟩
  | .ViewerAgeVerified => ⟨(some .VIEWER_AGE_VERIFIED), [], none, none⟩
  | .ViewerIsBlockedByConversationRootAuthor => ⟨(some .POST_ROOT_BLOCKS_VIEWER), [], none, none⟩
  | .TweetCreatedAfter _ => ⟨none, [], none, none⟩
  | .ViewerIsConversationAuthor => ⟨none, [], none, none⟩
  | .TweetCommunityTweetIsHidden => ⟨none, [], none, none⟩
  | .TweetCommunityTweetAuthorIsRemoved => ⟨none, [], none, none⟩
  | .ViewerIsCommunityModerator => ⟨none, [], none, none⟩
  | .ViewerIsRemovedFromCommunity => ⟨none, [], none, none⟩
  | .TweetArticleIsPublished => ⟨none, [], none, none⟩
  | .ViewerSuperFollowsAuthor => ⟨none, [], none, none⟩
  | .ViewerIsInConversationRootAuthorNetwork => ⟨none, [], none, none⟩
  | .ViewerHasMatchingMutedKeyword => ⟨none, [], none, none⟩
  | .ViewerHasMatchingMutedKeywordExcludingFollowed => ⟨none, [], none, none⟩
  | .ViewerIsInAllowedCountry => ⟨none, [], none, none⟩
  | .ViewerMutesRetweetsFromAuthor => ⟨none, [], none, none⟩
  | .ViewerIsFollowedByConversationRootAuthor => ⟨none, [], none, none⟩
  | .ViewerFollowsConversationRootAuthor => ⟨none, [], none, none⟩
  | .ViewerSuperFollowsConversationRootAuthor => ⟨none, [], none, none⟩
  | .ViewerIsTrustedFriendsListMemberOrOwner => ⟨none, [], none, none⟩
  | .ViewerIsOutsideNarrowcastPlace => ⟨none, [], none, none⟩
-- END GENERATED guards

/-- `request_facts` and `candidate_facts`. -/
def Ctx.fact (c : Ctx) : Fact → Bool
  | .VIEWER_LOGGED_OUT => c.facts.viewer.id.isNone
  | .VIEWER_UNDERAGE => c.profile fun p => match p.age with | .Known y => y < 18 | _ => false
  | .VIEWER_NO_STATED_AGE => c.profile (·.age == .NotStated)
  | .VIEWER_ALLOWS_SENSITIVE => c.profile (·.allowsSensitiveMedia)
  | .VIEWER_AGE_VERIFIED => match c.facts.viewer with
      | .LoggedOut => false | .LoggedIn _ p v => v || p.idvPremium
  | .VIEWER_READ_ONLY => c.profile (·.readOnly)
  | .VIEWER_IS_SUSPENDED => c.profile (·.suspended)
  | .VIEWER_IS_DEACTIVATED => c.profile (·.deactivated)
  | .VIEWER_HAS_UQF => c.profile (·.uqf)
  | .VIEWER_MENTION_FOLLOWING => c.profile (·.mentionFollowing)
  | .VIEWER_HAS_VERIFIED_BADGE => c.profile (·.verifiedBadge)
  | .CLIENT_MODERN_BLUR => c.facts.switches.contains .ModernBlur
  | .CLIENT_FOSNR_RULES => c.facts.switches.contains .FosnrRules
  | .CLIENT_FOSNR_FALLBACK => c.facts.switches.contains .FosnrFallbackDrops
  | .CLIENT_GORE_IGNORES_SETTINGS => c.facts.switches.contains .GoreBlurIgnoresSettings
  | .CLIENT_STALE_LIMITS => c.facts.switches.contains .StaleTweetLimits
  | .CLIENT_COMMUNITY_REMOVED_LIMITS => c.facts.switches.contains .CommunityViewerRemovedLimits
  | .VERIFY_BLUR_SUPPORTED => c.facts.blur == some .Supported
  | .VERIFY_BLUR_UNSUPPORTED => c.facts.blur == some .Unsupported
  | .VERIFY_BLUR_IOS => c.facts.blur == some .IosNeedsUpdate
  | .VERIFY_BLUR_ANDROID => c.facts.blur == some .AndroidNeedsUpdate
  | .COUNTRY_AGE_VERIFICATION => c.facts.listed .AgeVerification c.facts.country
  | .COUNTRY_TOMBSTONE => c.facts.listed .Tombstone c.facts.country
  | .COUNTRY_LOCAL_REGS => c.facts.listed .LocalRegulations c.facts.country
  | .COUNTRY_NSFW_GATING => c.facts.accountOrRequest .NsfwGating
  | .SWITCH_GAMBLING => c.facts.ruleSwitches.contains .RegulatedGoodsGambling
  | .VIEWER_HAS_NOTIF_FILTERS => c.profile fun p =>
      p.noEmail || p.noPhone || p.defaultImage || p.newUsers || p.notFollowedBy
  | .VIEWER_IS_AUTHOR => c.viewerIs c.author.id
  | .VIEWER_FOLLOWS_AUTHOR => c.edge .Follows
  | .VIEWER_BLOCKS_AUTHOR => c.edge .Blocks
  | .VIEWER_MUTES_AUTHOR => c.edge .Mutes
  | .VIEWER_BLOCKED_BY_AUTHOR => c.edge .BlockedByAuthor
  | .AUTHOR_FOLLOWS_VIEWER => c.edge .AuthorFollowsViewer
  | .AUTHOR_SUSPENDED => c.author.suspended
  | .AUTHOR_DEACTIVATED => c.author.deactivated
  | .AUTHOR_ERASED => c.author.erased
  | .AUTHOR_OFFBOARDED => c.author.offboarded
  | .AUTHOR_PROTECTED => c.author.protected_
  | .AUTHOR_NSFW_USER => c.author.nsfwUser
  | .AUTHOR_NSFW_ADMIN => c.author.nsfwAdmin
  | .AUTHOR_HAS_ANY_LABEL => !c.author.labels.isEmpty
  | .AUTHOR_HAS_ANY_LABEL_OR_NSFW =>
      !c.author.labels.isEmpty || c.author.nsfwUser || c.author.nsfwAdmin
  | .IS_QUOTED_INNER => match c.placement with | .InnerQuoted _ => true | _ => false
  | .POST_HAS_ANY_LABEL => c.post.any (!·.labels.types.isEmpty)
  | .POST_HAS_MEDIA => c.post.any fun p => p.tweet.media || p.articleMedia
  | .POST_NSFW_USER => c.post.any (·.tweet.nsfwUser)
  | .POST_NSFW_ADMIN => c.post.any (·.tweet.nsfwAdmin)
  | .ANY_NSFW_FLAG => c.author.nsfwUser || c.author.nsfwAdmin ||
      c.post.any fun p => p.tweet.nsfwUser || p.tweet.nsfwAdmin
  | .POST_HAS_NSFW_LABEL_OR_FLAG => c.post.any fun p =>
      !p.labels.types.isEmpty || p.tweet.nsfwUser || p.tweet.nsfwAdmin
  | .POST_IS_RETWEET => c.post.any (·.source.isSome)
  | .POST_IS_COMMUNITY => c.post.any (·.tweet.community.isSome)
  | .POST_HAS_EXCLUSIVE => c.post.any (·.tweet.exclusiveAuthor.isSome)
  | .POST_IS_TRUSTED_FRIENDS => c.post.any (·.tweet.trustedFriends.isSome)
  | .POST_HAS_ARTICLE => c.post.any (·.tweet.article.isSome)
  | .POST_HAS_NARROWCAST => c.post.any (·.tweet.narrowcast.isSome)
  | .POST_HAS_CONVO_CONTROL => c.post.any (·.control.isSome)
  | .POST_IS_SUPERSEDED_EDIT => c.post.any fun p => p.tweet.superseded p.id
  | .POST_HAS_TAKEDOWN => c.post.any (!·.tweet.takedowns.isEmpty)
  | .POST_HAS_DMCA_MEDIA => c.post.any (·.tweet.dmcaMedia)
  | .POST_HAS_GEO_MEDIA => c.post.any fun p => !p.tweet.geoAllow.isEmpty || !p.tweet.geoDeny.isEmpty
  | .POST_IS_NULLCAST => c.post.any (·.tweet.nullcast)
  | .POST_HAS_REACTED_TO_LABEL => c.post.any (!·.reactedLabels.types.isEmpty)
  | .POST_REACTED_TO_PROTECTED => c.post.any (·.reactedAuthorProtected)
  | .POST_ROOT_BLOCKS_VIEWER => c.post.any (·.rootBlocksViewer)

/-- `GuardAcc`. The two constants are `TAUTOLOGY` and `UNSATISFIABLE`. -/
structure Guard where
  must : List Fact := []
  mustNot : List Fact := []
  tweet : Option Label := none
  author : Option AuthorLabel := none
  unsat : Bool := false
  exact : Bool := true
def Guard.unsatisfiable : Guard := { unsat := true, exact := false }
def Guard.and (a b : Guard) : Guard :=
  if a.unsat || b.unsat then .unsatisfiable else
  { must := a.must ++ b.must, mustNot := a.mustNot ++ b.mustNot
    tweet := a.tweet.or b.tweet, author := a.author.or b.author
    exact := a.exact && b.exact && !(a.tweet.isSome && b.tweet.isSome && a.tweet != b.tweet) &&
      !(a.author.isSome && b.author.isSome && a.author != b.author) }
def Guard.or (a b : Guard) : Guard :=
  if a.unsat then b else if b.unsat then a else
  { must := a.must.filter b.must.contains, mustNot := a.mustNot.filter b.mustNot.contains
    tweet := if a.tweet = b.tweet then a.tweet else none
    author := if a.author = b.author then a.author else none
    exact := false }
def Leaf.guard : Leaf → LeafGuard | .user l => l.guard | .post l => l.guard
/-- The end of `compile_leaf`. -/
def LeafGuard.compile (g : LeafGuard) : Bool → Guard
  | true => { must := g.exact.toList ++ g.implied, tweet := g.tweet, author := g.author
              exact := g.exact.isSome || g.tweet.isSome || g.author.isSome }
  | false => { mustNot := g.exact.toList, exact := g.exact.isSome }
mutual
/-- `compile_cond`. The flag is the polarity. -/
def Cond.guard : Cond → Bool → Guard
  | .leaf l, p => l.guard.compile p
  | .no c, p => c.guard !p
  | .all cs, true => Cond.guardAll cs true {}
  | .any cs, false => Cond.guardAll cs false {}
  | .any cs, true => Cond.guardAny cs true .unsatisfiable
  | .all cs, false => Cond.guardAny cs false .unsatisfiable
def Cond.guardAll : List Cond → Bool → Guard → Guard
  | [], _, a => a | c :: cs, p, a => Cond.guardAll cs p (a.and (c.guard p))
def Cond.guardAny : List Cond → Bool → Guard → Guard
  | [], _, a => a | c :: cs, p, a => Cond.guardAny cs p (a.or (c.guard p))
end
/-- `RuleGuard::compile`. A contradictory guard becomes one that checks nothing. -/
def Rule.guard (r : Rule) : Guard :=
  let g := (r.audience.cond.guard true).and (r.cond.guard true)
  if g.unsat || g.must.any g.mustNot.contains then { exact := false } else g

/-- The mask test `((facts ^ expected) & mask) == 0` and `!rejects_labels`. -/
def Guard.passes (g : Guard) (c : Ctx) : Bool :=
  g.must.all c.fact && g.mustNot.all (!c.fact ·) &&
  g.tweet.all (fun l => c.post.any (·.labels.has l)) && g.author.all c.author.labels.contains

/-- `fold_from`, the production loop. -/
def Folded.guarded (s : Folded) (c : Ctx) (r : Rule) : Folded :=
  let g := r.guard
  let ok := c.failed &&& r.requirements = 0
  if ok ∧ g.passes c = false then s
  else if c.failed = 0 ∧ s.suppresses r.action.kind then s
  else
    let t := if g.exact ∧ ok then .yes else r.truth c
    if t = .no then s else s.step c r t
def foldGuarded (c : Ctx) (rs : List Rule) (s : Folded) : Folded :=
  rs.foldl (fun s r => if s.terminal.isSome then s else s.guarded c r) s

/-! ### The guard is sound -/

/-- `g` passes whenever `b` holds, and an exact `g` passes only then. -/
def Guard.Fits (g : Guard) (c : Ctx) (b : Bool) : Prop :=
  (b = true → g.unsat = false ∧ g.passes c = true) ∧
  (g.exact = true → g.unsat = false ∧ (g.passes c = true → b = true))

theorem fits_true (c : Ctx) : ({} : Guard).Fits c true := by simp [Guard.Fits, Guard.passes]
theorem fits_false (c : Ctx) : Guard.unsatisfiable.Fits c false := by
  simp [Guard.Fits, Guard.unsatisfiable]
theorem option_or_all {α} (a b : Option α) (p : α → Bool) (ha : a.all p) (hb : b.all p) :
    (a.or b).all p := by cases a <;> simp_all

theorem isEmpty_of_contains {α} [BEq α] {l : List α} {a : α} (h : l.contains a = true) :
    l.isEmpty = false := by cases l <;> simp_all
/-- What `compile_leaf` claims about one leaf. -/
def LeafGuard.Right (g : LeafGuard) (c : Ctx) (b : Bool) : Prop :=
  (∀ f, g.exact = some f → c.fact f = b) ∧
  (b = true → g.implied.all c.fact ∧ g.tweet.all (fun l => c.post.any (·.labels.has l)) ∧
    g.author.all c.author.labels.contains) ∧
  (g.exact = none → (∀ l, g.tweet = some l → c.post.any (·.labels.has l) = b) ∧
    (∀ l, g.author = some l → c.author.labels.contains l = b)) ∧
  (g.exact.isSome → g.tweet = none ∧ g.author = none) ∧ (g.tweet = none ∨ g.author = none)

theorem fits_and {g h : Guard} {c : Ctx} {a b : Bool} (x : g.Fits c a) (y : h.Fits c b) :
    (g.and h).Fits c (a && b) := by
  unfold Guard.Fits at *
  constructor
  · intro e; simp only [Bool.and_eq_true] at e
    have x := x.1 e.1; have y := y.1 e.2
    refine ⟨by simp [Guard.and, x.1, y.1], ?_⟩
    have x := x.2; have y := y.2
    simp only [Guard.and, *, Guard.passes, Bool.and_eq_true] at *
    simp only [Bool.or_self, Bool.false_eq_true, ite_false, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨x.1.1.1, y.1.1.1⟩, x.1.1.2, y.1.1.2⟩, option_or_all _ _ _ x.1.2 y.1.2⟩,
      option_or_all _ _ _ x.2 y.2⟩
  · unfold Guard.and
    split
    · intro e; cases e
    next u =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at u
      intro e; simp only [Bool.and_eq_true] at e
      refine ⟨rfl, fun k => ?_⟩
      have x := (x.2 e.1.1.1).2; have y := (y.2 e.1.1.2).2
      simp only [Guard.passes, List.all_append, Bool.and_eq_true] at x y k ⊢
      obtain ⟨⟨_, te⟩, ae⟩ := e
      refine ⟨x ⟨⟨⟨k.1.1.1.1, k.1.1.2.1⟩, ?_⟩, ?_⟩, y ⟨⟨⟨k.1.1.1.2, k.1.1.2.2⟩, ?_⟩, ?_⟩⟩
      · have := k.1.2; cases hg : g.tweet <;> simp_all
      · have := k.2; cases hg : g.author <;> simp_all
      · have := k.1.2; cases ht : h.tweet <;> cases hg : g.tweet <;> simp_all
      · have := k.2; cases ht : h.author <;> cases hg : g.author <;> simp_all
theorem fits_or {g h : Guard} {c : Ctx} {a b : Bool} (x : g.Fits c a) (y : h.Fits c b) :
    (g.or h).Fits c (a || b) := by
  unfold Guard.or
  split
  next u =>
    have : a = false := by cases a <;> simp_all [Guard.Fits]
    simpa [this] using y
  next u =>
    split
    next v =>
      have : b = false := by cases b <;> simp_all [Guard.Fits]
      simpa [this] using x
    next v =>
      refine ⟨fun e => ⟨rfl, ?_⟩, fun e => by cases e⟩
      simp only [Bool.or_eq_true] at e
      rcases e with e | e
      · have x := (x.1 e).2
        simp only [Guard.passes, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at x ⊢
        refine ⟨⟨⟨fun f m => x.1.1.1 f m.1, fun f m => x.1.1.2 f m.1⟩, ?_⟩, ?_⟩
        · split; exact x.1.2; rfl
        · split; exact x.2; rfl
      · have y := (y.1 e).2
        simp only [Guard.passes, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
          List.contains_iff_mem] at y ⊢
        refine ⟨⟨⟨fun f m => y.1.1.1 f m.2, fun f m => y.1.1.2 f m.2⟩, ?_⟩, ?_⟩
        · split
          next q => rw [q]; exact y.1.2
          next => rfl
        · split
          next q => rw [q]; exact y.2
          next => rfl

theorem right_exact {c : Ctx} {b : Bool} {f : Fact} {fs : List Fact} (h : c.fact f = b)
    (i : b = true → fs.all c.fact = true) : LeafGuard.Right ⟨some f, fs, none, none⟩ c b :=
  ⟨by simp [h], fun e => ⟨i e, rfl, rfl⟩, by simp, by simp, by simp⟩
theorem right_implied {c : Ctx} {b : Bool} {fs : List Fact}
    (i : b = true → fs.all c.fact = true) : LeafGuard.Right ⟨none, fs, none, none⟩ c b :=
  ⟨by simp, fun e => ⟨i e, rfl, rfl⟩, by simp, by simp, by simp⟩
theorem any_mono {α} {o : Option α} {p q : α → Bool} (h : ∀ a, p a = true → q a = true)
    (e : o.any p = true) : o.any q = true := by cases o <;> simp_all
theorem all_one {c : Ctx} {f : Fact} (h : c.fact f = true) : [f].all c.fact = true := by simp [h]
theorem all_two {c : Ctx} {f g : Fact} (h : c.fact f = true) (k : c.fact g = true) :
    [f, g].all c.fact = true := by simp [h, k]
theorem user_guard (c : Ctx) (l : UserLeaf) : l.guard.Right c (l.holds c) := by
  cases l with
  | RequestCountryIn x => cases x <;> first | exact right_exact rfl (fun _ => rfl) | exact right_implied fun _ => rfl
  | ViewerAccountOrRequestCountryIn x =>
      cases x <;> first | exact right_exact rfl (fun _ => rfl) | exact right_implied fun _ => rfl
  | ClientVerifyBlurSupportIs x => cases x <;> exact right_exact rfl (fun _ => rfl)
  | ClientHas x => cases x <;> exact right_exact rfl (fun _ => rfl)
  | RuleSwitchEnabled x => cases x; exact right_exact rfl (fun _ => rfl)
  | AuthorHasLabel x =>
      refine ⟨by simp [UserLeaf.guard], fun h => ⟨all_two ?_ ?_, rfl, h⟩,
        fun _ => ⟨by simp [UserLeaf.guard], fun l e => ?_⟩, by simp [UserLeaf.guard], .inl rfl⟩
      · simp [Ctx.fact, isEmpty_of_contains h]
      · simp [Ctx.fact, isEmpty_of_contains h]
      · cases e; rfl
  | AuthorIsNsfwUser =>
      refine right_exact rfl fun h => all_two ?_ ?_ <;> simp only [UserLeaf.holds] at h <;>
        simp [Ctx.fact, h]
  | AuthorIsNsfwAdmin =>
      refine right_exact rfl fun h => all_two ?_ ?_ <;> simp only [UserLeaf.holds] at h <;>
        simp [Ctx.fact, h]
  | ViewerFiltersNoConfirmedEmail | ViewerFiltersNoConfirmedPhone
  | ViewerFiltersDefaultProfileImage | ViewerFiltersNewUsers | ViewerFiltersNotFollowedBy =>
      exact right_implied fun h => all_one (any_mono (fun p e => by simp [e]) h)
  | _ => first | exact right_exact rfl (fun _ => rfl) | exact right_implied fun _ => rfl

theorem tweet_any (c : Ctx) (p : Tweet → Bool) : c.tweet.any p = c.post.any (p ·.tweet) := by
  unfold Ctx.tweet; cases c.post <;> rfl
theorem takedown_nonempty {c f rs} (h : takedownIn c f rs = true) : (!rs.isEmpty) = true := by
  cases rs <;> simp_all [takedownIn]
theorem geo_nonempty {t : Tweet} {c} (h : t.geoRestricted c = true) :
    (!t.geoAllow.isEmpty || !t.geoDeny.isEmpty) = true := by
  simp only [Tweet.geoRestricted] at h
  cases ha : t.geoAllow <;> cases hd : t.geoDeny <;> simp_all
theorem isSome_of_any {α} {o : Option α} {p : α → Bool} (h : o.any p = true) : o.isSome = true := by
  cases o <;> simp_all
theorem nsfw_flags {c : Ctx} {p : Post → Bool}
    (i : ∀ q, p q = true → (q.tweet.nsfwUser || q.tweet.nsfwAdmin) = true)
    (h : c.post.any p = true) :
    [Fact.ANY_NSFW_FLAG, .POST_HAS_NSFW_LABEL_OR_FLAG].all c.fact = true := by
  refine all_two ?_ ?_
  · have := any_mono (q := fun q => q.tweet.nsfwUser || q.tweet.nsfwAdmin) i h
    simp only [Ctx.fact, this, Bool.or_true]
  · exact any_mono (fun q e => by have := i q e; simp only [Bool.or_assoc, this, Bool.or_true]) h
theorem post_guard (c : Ctx) (l : PostLeaf) : l.guard.Right c (l.holds c) := by
  cases l with
  | TweetHasLabel x =>
      refine ⟨by simp [PostLeaf.guard], fun h => ⟨all_two ?_ ?_, h, rfl⟩,
        fun _ => ⟨fun l e => ?_, by simp [PostLeaf.guard]⟩, by simp [PostLeaf.guard], .inr rfl⟩
      · exact any_mono (fun p e => by simp [isEmpty_of_contains e]) h
      · exact any_mono (fun p e => by simp [isEmpty_of_contains e]) h
      · cases e; rfl
  | ReactedToPostHasLabel x =>
      exact right_implied fun h =>
        all_one (any_mono (fun p e => by simp [isEmpty_of_contains e]) h)
  | TweetNsfwUserFlag =>
      exact right_exact (tweet_any ..).symm fun h =>
        nsfw_flags (fun q e => by simp [e]) ((tweet_any c _).symm.trans h)
  | TweetNsfwAdminFlag =>
      exact right_exact (tweet_any ..).symm fun h =>
        nsfw_flags (fun q e => by simp [e]) ((tweet_any c _).symm.trans h)
  | TweetLegalTakedownInRequestCountry | TweetLocalLawsTakedownInRequestCountry =>
      exact right_implied fun h =>
        all_one (any_mono (fun p e => takedown_nonempty e) ((tweet_any c _).symm.trans h))
  | TweetMediaGeoRestrictedInRequestCountry =>
      exact right_implied fun h =>
        all_one (any_mono (fun p e => geo_nonempty e) ((tweet_any c _).symm.trans h))
  | TweetHasConversationControl _ | ViewerIsConversationRootAuthor
  | ViewerIsInvitedToConversation =>
      exact right_implied fun h => all_one (any_mono (fun p e => isSome_of_any e) h)
  | TweetHasMedia =>
      refine right_exact ?_ fun _ => rfl
      simp only [PostLeaf.holds, tweet_any, Ctx.fact]; cases c.post <;> rfl
  | ViewerAgeVerified =>
      refine right_exact ?_ fun _ => rfl
      simp only [PostLeaf.holds, Ctx.fact, Ctx.profile]
      cases c.facts.viewer <;> rfl
  | _ =>
    first
      | exact right_implied fun _ => rfl
      | exact right_exact rfl fun _ => rfl
      | exact right_exact (tweet_any ..).symm fun _ => rfl
      | exact right_exact (by simp only [PostLeaf.holds, tweet_any, Ctx.fact]) fun _ => rfl

theorem leaf_guard (c : Ctx) : (l : Leaf) → l.guard.Right c (l.holds c)
  | .user l => user_guard c l | .post l => post_guard c l

theorem fits_leaf {g : LeafGuard} {c : Ctx} {b : Bool} (h : g.Right c b) (p : Bool) :
    (g.compile p).Fits c (if p then b else !b) := by
  obtain ⟨he, hi, hl, hx, ho⟩ := h
  cases p <;> simp only [LeafGuard.compile, Guard.Fits, Guard.passes, Bool.false_eq_true,
    ite_false, ite_true]
  · cases e : g.exact with
    | none => simp
    | some f => simp [he f e]
  · cases e : g.exact with
    | none =>
      have hl := hl e
      refine ⟨fun hb => ?_, fun hs => ⟨trivial, fun hp => ?_⟩⟩
      · have := hi hb; simp_all
      · rcases ht : g.tweet with _ | l <;> rcases ha : g.author with _ | m <;> simp_all
    | some f =>
      have hx := hx (by simp [e])
      refine ⟨fun hb => ?_, fun _ => ⟨trivial, fun hp => ?_⟩⟩
      · have := hi hb; have := he f e; simp_all
      · have := he f e; simp_all

mutual
theorem fits_all (c : Ctx) : (cs : List Cond) → (g : Guard) → (b : Bool) → g.Fits c b →
    (Cond.guardAll cs true g).Fits c (b && Cond.holdsAll (·.holds c) cs)
  | [], _, _, h => by simpa [Cond.guardAll, Cond.holdsAll] using h
  | x :: xs, g, b, h => by
      have := fits_all c xs _ _ (fits_and h (fits_cond c x true))
      simpa [Cond.guardAll, Cond.holdsAll, Bool.and_assoc] using this
theorem fits_none (c : Ctx) : (cs : List Cond) → (g : Guard) → (b : Bool) → g.Fits c b →
    (Cond.guardAll cs false g).Fits c (b && !Cond.holdsAny (·.holds c) cs)
  | [], _, _, h => by simpa [Cond.guardAll, Cond.holdsAny] using h
  | x :: xs, g, b, h => by
      have := fits_none c xs _ _ (fits_and h (fits_cond c x false))
      simpa [Cond.guardAll, Cond.holdsAny, Bool.and_assoc] using this
theorem fits_any (c : Ctx) : (cs : List Cond) → (g : Guard) → (b : Bool) → g.Fits c b →
    (Cond.guardAny cs true g).Fits c (b || Cond.holdsAny (·.holds c) cs)
  | [], _, _, h => by simpa [Cond.guardAny, Cond.holdsAny] using h
  | x :: xs, g, b, h => by
      have := fits_any c xs _ _ (fits_or h (fits_cond c x true))
      simpa [Cond.guardAny, Cond.holdsAny, Bool.or_assoc] using this
theorem fits_some (c : Ctx) : (cs : List Cond) → (g : Guard) → (b : Bool) → g.Fits c b →
    (Cond.guardAny cs false g).Fits c (b || !Cond.holdsAll (·.holds c) cs)
  | [], _, _, h => by simpa [Cond.guardAny, Cond.holdsAll] using h
  | x :: xs, g, b, h => by
      have := fits_some c xs _ _ (fits_or h (fits_cond c x false))
      simpa [Cond.guardAny, Cond.holdsAll, Bool.or_assoc] using this
theorem fits_cond (c : Ctx) : (x : Cond) → (p : Bool) →
    (x.guard p).Fits c (if p then x.holds (·.holds c) else !x.holds (·.holds c))
  | .leaf l, p => by simpa [Cond.guard, Cond.holds] using fits_leaf (leaf_guard c l) p
  | .no x, p => by
      have := fits_cond c x (!p)
      cases p <;> simpa [Cond.guard, Cond.holds] using this
  | .all cs, true => by simpa [Cond.guard, Cond.holds] using fits_all c cs _ _ (fits_true c)
  | .any cs, false => by simpa [Cond.guard, Cond.holds] using fits_none c cs _ _ (fits_true c)
  | .any cs, true => by simpa [Cond.guard, Cond.holds] using fits_any c cs _ _ (fits_false c)
  | .all cs, false => by simpa [Cond.guard, Cond.holds] using fits_some c cs _ _ (fits_false c)
end

/-- A guard never rejects a rule that applies, and an exact guard passes only such rules. -/
theorem guard_sound (r : Rule) (c : Ctx) :
    (r.fires c = true → r.guard.passes c = true) ∧
    (r.guard.exact = true → r.guard.passes c = true → r.fires c = true) := by
  have h : ((r.audience.cond.guard true).and (r.cond.guard true)).Fits c (r.fires c) :=
    fits_and (by simpa using fits_cond c r.audience.cond true) (by simpa using fits_cond c r.cond true)
  simp only [Rule.guard]
  split
  · exact ⟨fun _ => by simp [Guard.passes], by simp⟩
  · exact ⟨fun f => (h.1 f).2, fun e => (h.2 e).2⟩

/-! ### The production loop is the plain loop -/

theorem leaf_sub {r : Rule} {l : Leaf} (h : l ∈ r.audience.cond.leaves ++ r.cond.leaves) :
    Sub l.requirements r.requirements := sub_foldr _ (List.mem_map_of_mem h)
theorem and_sub_zero {f a b : Hydrators} (h : Sub a b) (z : f &&& b = 0) : f &&& a = 0 := by
  unfold Sub at h
  rw [← h, BitVec.and_comm a b, ← BitVec.and_assoc, z]; exact BitVec.zero_and
/-- With all of its nodes read, a rule is decided by ordinary evaluation. -/
theorem truth_settled {r : Rule} {c : Ctx} (z : c.failed &&& r.requirements = 0) :
    r.truth c = if r.fires c then .yes else .no := by
  have e : r.truth c = r.truth { c with failed := 0 } := rule_congr r fun l h => by
    have : l.holds { c with failed := 0 } = l.holds c := by
      cases l with
      | user l => cases l <;> rfl
      | post l => cases l <;> rfl
    simp only [Ctx.truth, and_sub_zero (leaf_sub h) z, this]; simp
  have w := rule_within r { c with failed := 0 }
  rw [← e] at w
  have m := rule_resolves r c
  cases t : r.truth c with
  | yes => rw [t] at m; simp [← m, yes_resolves]
  | no => rw [t] at m; simp [← m, no_resolves]
  | unknown b f => rw [t] at w; exact absurd w.1.zero w.2

theorem step_no (s : Folded) (c : Ctx) (r : Rule) : s.step c r .no = s := by
  simp [Folded.step, no_resolves]
theorem step_suppressed {s : Folded} {c : Ctx} {r : Rule} {t : Truth}
    (d : ∀ b f, t ≠ .unknown b f) (h : s.suppresses r.action.kind = true) : s.step c r t = s := by
  cases t <;> simp_all [Folded.step]
theorem guarded_step (s : Folded) (c : Ctx) (r : Rule) :
    s.guarded c r = s.step c r (r.truth c) := by
  have g := guard_sound r c
  simp only [Folded.guarded]
  split
  next h =>
    have : r.fires c = false := by
      cases f : r.fires c
      · rfl
      · have := g.1 f; simp_all
    rw [truth_settled h.1, this]; exact (step_no ..).symm
  next h =>
    split
    next k =>
      have z : c.failed &&& r.requirements = 0 := by rw [k.1]; simp
      refine (step_suppressed (fun b f => ?_) k.2).symm
      rw [truth_settled z]; split <;> simp
    next =>
      split
      next e =>
        have p : r.guard.passes c = true := by
          cases p : r.guard.passes c
          · exact absurd ⟨e.2, p⟩ h
          · rfl
        have : r.truth c = .yes := by rw [truth_settled e.2, g.2 e.1 p]; rfl
        simp [this]
      next =>
        split
        next t => rw [t, step_no]
        next => rfl
/-- Skipping rules by mask, trusting exact masks and skipping suppressed rules all leave the
result as it was. -/
theorem guarded_fold (c : Ctx) (rs : List Rule) (s : Folded) :
    foldGuarded c rs s = foldRules c rs s := by
  simp only [foldGuarded, foldRules, guarded_step]

/-! ## Takedowns on their way to visibility filtering: `takedowns/` -/

/-- Java's `trim` removes characters up to the space from both ends. -/
def trim (s : String) : List Char :=
  ((s.toList.dropWhile (·.toNat ≤ 32)).reverse.dropWhile (·.toNat ≤ 32)).reverse
/-- `RedactUnenforcedTakedownsFilter.isCode`. -/
def isTrimmedCode (cc code : String) : Bool := (trim cc).map Char.toLower == lower code
/-- `RedactUnenforcedTakedownsFilter.isUnenforcedTakedown`. -/
def TakedownReason.unenforced : TakedownReason → Bool
  | .UnspecifiedReason cc | .LegalRequest cc => isTrimmedCode cc "xy"
  | .BystanderReport cc => isTrimmedCode cc "xx" || isTrimmedCode cc "xy"
  | .Dmca => true
  | _ => false
/-- `User.takedowns` and the optional list inside it. -/
abbrev UserTakedowns := Option (Option (List TakedownReason))
/-- `redactUnenforcedTakedowns`. An untouched user keeps an absent inner list. -/
def redact : UserTakedowns → UserTakedowns
  | none => none
  | some ts =>
    if ((ts.getD []).filter (·.unenforced)).isEmpty then some ts
    else some (some ((ts.getD []).filter (!·.unenforced)))
/-- The filter's `apply` for one user result. -/
def readFilter (gate isGet : Bool) (user : Option UserTakedowns) : Option UserTakedowns :=
  if isGet && gate then user.map redact else user
def UserTakedowns.reasons (t : UserTakedowns) : List TakedownReason := (t.bind id).getD []

theorem redact_reasons (t : UserTakedowns) :
    (redact t).reasons = t.reasons.filter (!·.unenforced) := by
  cases t with
  | none => rfl
  | some ts =>
    simp only [redact]
    split
    next h =>
      have : ∀ r ∈ ts.getD [], r.unenforced = false := by
        simpa [List.isEmpty_iff, List.filter_eq_nil_iff] using h
      simp only [UserTakedowns.reasons, Option.bind_some, id]
      exact (List.filter_eq_self.2 fun r m => by simp [this r m]).symm
    next => rfl
/-- Redacting twice changes nothing more. -/
theorem redact_idempotent (t : UserTakedowns) : redact (redact t) = redact t := by
  cases t with
  | none => rfl
  | some ts =>
    by_cases h : ((ts.getD []).filter (·.unenforced)).isEmpty = true
    · simp only [redact, h, ite_true]
    · simp [redact, h]
/-- A user with nothing to redact is returned as is, including an absent list. -/
theorem redact_untouched {t : UserTakedowns} (h : t.reasons.all (!·.unenforced) = true) :
    redact t = t := by
  cases t with
  | none => rfl
  | some ts =>
    have : ((ts.getD []).filter (·.unenforced)).isEmpty = true := by
      simpa [UserTakedowns.reasons, List.isEmpty_iff, List.filter_eq_nil_iff] using h
    simp only [redact, this, ite_true]

theorem takedown_append (c : Option String) (f : TakedownReason → Option String)
    (a b : List TakedownReason) :
    takedownIn c f (a ++ b) = (takedownIn c f a || takedownIn c f b) := by
  simp [takedownIn, List.filterMap_append]
theorem takedown_filter {c f p} {rs : List TakedownReason}
    (h : takedownIn c f (rs.filter p) = true) : takedownIn c f rs = true := by
  simp only [takedownIn, List.any_eq_true, List.mem_filterMap, List.mem_filter] at *
  obtain ⟨cc, ⟨r, ⟨m, _⟩, e⟩, k⟩ := h
  exact ⟨cc, ⟨r, m, e⟩, k⟩
/-- Redaction never makes a user takedown apply where it did not. -/
theorem redact_creates_nothing {t : UserTakedowns} {c f}
    (h : takedownIn c f (redact t).reasons = true) : takedownIn c f t.reasons = true := by
  rw [redact_reasons] at h; exact takedown_filter h

theorem trim_sublist (s : String) : (trim s).Sublist s.toList := by
  unfold trim
  have h := (List.dropWhile_sublist (l := (s.toList.dropWhile (·.toNat ≤ 32)).reverse)
    (·.toNat ≤ 32)).reverse
  rw [List.reverse_reverse] at h
  exact h.trans (List.dropWhile_sublist _)
/-- Every bystander report that redaction removes is one that visibility filtering ignores, so the
local-laws rule reads the same with or without it. The request country has to be a real code. -/
theorem redact_local_laws {country : Option String} (h : country.all isCode = true)
    (t : UserTakedowns) :
    takedownIn country localLawsCountry (redact t).reasons =
      takedownIn country localLawsCountry t.reasons := by
  rw [redact_reasons]
  cases e : takedownIn country localLawsCountry t.reasons
  · cases k : takedownIn country localLawsCountry (t.reasons.filter (!·.unenforced))
    · rfl
    · rw [takedown_filter k] at e; cases e
  · simp only [takedownIn, List.any_eq_true, List.mem_filterMap, List.mem_filter] at e ⊢
    obtain ⟨cc, ⟨r, m, q⟩, k⟩ := e
    refine ⟨cc, ⟨r, ⟨m, ?_⟩, q⟩, k⟩
    cases r <;> simp only [localLawsCountry] at q <;> try cases q
    rename_i code
    split at q
    · cases q
    next w =>
      cases q
      simp only [Bool.not_eq_true] at w
      rw [w, Bool.false_or] at k
      cases country with
      | none => cases k
      | some c =>
        simp only [Option.any_some, sameCode, lower, beq_iff_eq] at k
        simp only [Option.all_some, isCode, Bool.and_eq_true, beq_iff_eq] at h
        have len : cc.toList.length = 2 := by
          have := congrArg List.length k
          simpa [h.1] using this
        cases u : TakedownReason.unenforced (.BystanderReport cc)
        · rfl
        · exfalso
          simp only [TakedownReason.unenforced, isTrimmedCode, Bool.or_eq_true, beq_iff_eq] at u
          have two : (trim cc).length = 2 := by
            rcases u with u | u <;> simpa [lower] using congrArg List.length u
          have same := (trim_sublist cc).eq_of_length (by rw [two, len])
          rw [same] at u
          simp only [worldwide, sameCode, lower, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at w
          rcases u with u | u
          · exact w.1 u
          · exact w.2 u
/-- The two components read a copyright takedown differently. Visibility filtering would act on a
DMCA or unspecified `xy` reason, so an account-level one only reaches it if the read filter is off. -/
theorem copyright_disagreement :
    takedownIn none legalCountry [.Dmca] = true ∧
    takedownIn none legalCountry [.UnspecifiedReason "xy"] = true ∧
    takedownIn none legalCountry (redact (some (some [.Dmca, .UnspecifiedReason "xy"]))).reasons
      = false := by decide +kernel

/-! ### `TakedownReasonsTransform.scala` -/

structure TweetFields where
  hasTakedown : Option Bool := none
  takedownReasons : List TakedownReason := []
  tweetypieOnly : List TakedownReason := []
  authorId : Option Nat := none
  deriving DecidableEq
/-- `tweetTakedownReasons`. `refetch` is what the Manhattan transform returns. -/
def tweetReasons (refetch : Option TweetFields → Option TweetFields) (t : Option TweetFields) :
    List TakedownReason :=
  let t := if t.any (!·.takedownReasons.isEmpty) then t else refetch t
  (t.map (·.takedownReasons)).getD []
/-- `userTakedownReasons`. `lookup` is the Gizmoduck read. `convert` is the unpublished
`TakedownReasons.userTakedownsToReasons`. -/
def userReasons (lookup : Nat → Option UserTakedowns)
    (convert : Option (List TakedownReason) → List TakedownReason) (t : Option TweetFields) :
    List TakedownReason :=
  match t.bind (·.authorId) with
  | none => []
  | some id => (((lookup id).bind fun u => u).map convert).getD []
/-- `TakedownReasonsTransform.get`. -/
def takedownTransform (refetch : Option TweetFields → Option TweetFields)
    (lookup : Nat → Option UserTakedowns)
    (convert : Option (List TakedownReason) → List TakedownReason) (t : Option TweetFields) :
    Option TweetFields :=
  if (t.bind (·.hasTakedown)).getD false then
    t.map fun f => { f with
      takedownReasons := tweetReasons refetch t ++ userReasons lookup convert t
      tweetypieOnly := tweetReasons refetch t }
  else t

theorem transform_unflagged {t : Option TweetFields} (h : (t.bind (·.hasTakedown)).getD false = false)
    (refetch lookup convert) : takedownTransform refetch lookup convert t = t := by
  simp [takedownTransform, h]
theorem transform_reasons {f : TweetFields} (h : f.hasTakedown = some true) (refetch lookup convert) :
    ∃ g, takedownTransform refetch lookup convert (some f) = some g ∧
      g.takedownReasons = g.tweetypieOnly ++ userReasons lookup convert (some f) ∧
      g.tweetypieOnly = tweetReasons refetch (some f) := by
  simp [takedownTransform, h]
/-- A tweet that already lists its reasons is not fetched again. -/
theorem transform_keeps_listed {f : TweetFields} (h : f.takedownReasons ≠ []) (refetch) :
    tweetReasons refetch (some f) = f.takedownReasons := by
  simp [tweetReasons, h]
/-- With a conversion that returns the user's reasons unchanged, a flagged post is under legal
takedown exactly when the post itself or its author's unredacted reasons say so. -/
theorem transform_legal {f g : TweetFields} (h : f.hasTakedown = some true) {refetch}
    {lookup : Nat → Option UserTakedowns} {id : Nat} {u : UserTakedowns} (a : f.authorId = some id)
    (l : lookup id = some (redact u))
    (e : takedownTransform refetch lookup (·.getD []) (some f) = some g) (c : Option String) :
    takedownIn c legalCountry g.takedownReasons =
      (takedownIn c legalCountry (tweetReasons refetch (some f)) ||
       takedownIn c legalCountry (u.reasons.filter (!·.unenforced))) := by
  obtain ⟨g', e', r, o⟩ := transform_reasons h refetch lookup (·.getD [])
  rw [e] at e'; cases e'
  rw [r, takedown_append, o, ← redact_reasons]
  have : userReasons lookup (·.getD []) (some f) = (redact u).reasons := by
    simp only [userReasons, Option.bind_some, a, l, UserTakedowns.reasons]
    cases redact u <;> rfl
  rw [this]

/-- The two levels that Home Mixer asks for, and the immersive level that the client also offers. -/
def rankingLevels : List SafetyLevel :=
  [.TimelineHome, .TimelineHomeRecommendations, .ImmersiveExpandedRecommendations]

/-! ## The ranking levels

`home-mixer/candidate_hydrators/vf_candidate_hydrator.rs` asks for `TimelineHome` for in-network
candidates and for the posts that candidates retweet, and for `TimelineHomeRecommendations` for
other candidates, ancestors and quoted posts. The published Home Mixer never names the immersive
level. -/

theorem FilterAll_withholds (c : Ctx) (q : c.quote = none) :
    (SafetyLevel.FilterAll.rules.evaluate c).verdict.withheld = true :=
  (withheld_iff (l := .FilterAll) (by decide +kernel) q).2
    ⟨FILTER_ALL_DROP_UNSPECIFIED, by simp [SafetyLevel.rules, FILTER_ALL], rfl, rfl⟩

/-- Recommendations run every home rule first and then rules of their own. -/
theorem home_prefix :
    (∃ us, TIMELINE_HOME_RECOMMENDATIONS.user = TIMELINE_HOME.user ++ us) ∧
    ∃ ps, TIMELINE_HOME_RECOMMENDATIONS.post = TIMELINE_HOME.post ++ ps := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
/-- Whatever `TimelineHome` withholds, `TimelineHomeRecommendations` withholds. -/
theorem home_withheld_recommendations {c : Ctx} (q : c.quote = none)
    (h : (SafetyLevel.TimelineHome.rules.evaluate c).verdict.withheld = true) :
    (SafetyLevel.TimelineHomeRecommendations.rules.evaluate c).verdict.withheld = true := by
  rw [withheld_iff (by decide +kernel) q] at *
  obtain ⟨r, m, w⟩ := h
  obtain ⟨⟨us, u⟩, ps, p⟩ := home_prefix
  refine ⟨r, ?_, w⟩
  simp only [SafetyLevel.rules, u, p, List.mem_append] at m ⊢
  rcases m with m | m
  · exact .inl (.inl m)
  · exact .inr (.inl m)

theorem firstBlur_filter (c : Ctx) (rs : List Rule) :
    firstBlur c rs = firstBlur c (rs.filter (·.restriction.isSome)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold firstBlur at *
    cases h : r.restriction <;> simp [h, List.findSome?_cons, ih]
/-- A post that recommendations show gets the same verdict on `TimelineHome`. The extra rules only
drop, so they never change how a shown post is blurred. -/
theorem recommendations_shown_home {c : Ctx} (q : c.quote = none)
    (h : (SafetyLevel.TimelineHomeRecommendations.rules.evaluate c).verdict.withheld = false) :
    (SafetyLevel.TimelineHome.rules.evaluate c).verdict =
      (SafetyLevel.TimelineHomeRecommendations.rules.evaluate c).verdict := by
  have k : (SafetyLevel.TimelineHome.rules.evaluate c).verdict.withheld = false := by
    cases e : (SafetyLevel.TimelineHome.rules.evaluate c).verdict.withheld
    · rfl
    · rw [home_withheld_recommendations q e] at h; cases h
  rw [level_verdict (by decide +kernel) q] at h k ⊢
  rw [level_verdict (by decide +kernel) q]
  have shown : ∀ rs, (decide_ c rs).withheld = false → decide_ c rs = .Shown none (firstBlur c rs) none := by
    intro rs w; unfold decide_ at *; cases f : firstDrop c rs <;> simp_all [Verdict.withheld]
  rw [shown _ h, shown _ k, firstBlur_filter, firstBlur_filter c (SafetyLevel.rules _).ranked]
  have : (SafetyLevel.TimelineHome.rules.ranked.filter (·.restriction.isSome)) =
      (SafetyLevel.TimelineHomeRecommendations.rules.ranked.filter (·.restriction.isSome)) := rfl
  rw [this]

theorem ranking_plain {l : SafetyLevel} (hl : l ∈ rankingLevels) : l.isPlain = true := by
  revert l; decide +kernel
theorem ranking_takedowns {l : SafetyLevel} (hl : l ∈ rankingLevels) :
    LEGAL_TAKEDOWN_DROP_UNSPECIFIED ∈ l.rules.post ∧
      LOCAL_LAWS_TAKEDOWN_DROP_UNSPECIFIED ∈ l.rules.post := by
  simp only [rankingLevels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
    simp only [SafetyLevel.rules, TIMELINE_HOME, TIMELINE_HOME_RECOMMENDATIONS,
      IMMERSIVE_EXPANDED_RECOMMENDATIONS, TAKEDOWN_DROPS_RULES, List.mem_append, List.mem_cons,
      true_or, or_true, and_self]
theorem nonAuthor_fires (r : Rule) (l : PostLeaf) (ha : r.audience = .NonAuthors)
    (hc : r.cond = .all [pst l]) (c : Ctx) :
    r.fires c = (!c.viewerIs c.author.id && l.holds c) := by
  simp only [Rule.fires, ha, hc, Audience.cond, usr, pst, Cond.holds, Cond.holdsAll, Leaf.holds,
    UserLeaf.holds, Bool.and_true]
/-- The `legal_takedown` and `local_laws_takedown` rules in ordinary terms. -/
theorem takedown_rules_fire {c : Ctx} {p : Post} (hp : c.post = some p)
    (na : c.viewerIs c.author.id = false) :
    (LEGAL_TAKEDOWN_DROP_UNSPECIFIED.fires c = p.tweet.legalTakedown c.facts.country) ∧
    (LOCAL_LAWS_TAKEDOWN_DROP_UNSPECIFIED.fires c = p.tweet.localLaws c.facts.country) := by
  rw [nonAuthor_fires _ _ rfl rfl, nonAuthor_fires _ _ rfl rfl, na]
  simp only [PostLeaf.holds, Ctx.tweet, hp, Option.map_some, Option.any_some, Bool.not_false,
    Bool.true_and, and_self]
/-- On each ranking level a takedown in the request country withholds the post from everyone but
its author, whatever else is known about it. -/
theorem takedown_withholds {l : SafetyLevel} (hl : l ∈ rankingLevels) {c : Ctx}
    (q : c.quote = none) {p : Post} (hp : c.post = some p) (na : c.viewerIs c.author.id = false)
    (t : p.tweet.legalTakedown c.facts.country = true ∨ p.tweet.localLaws c.facts.country = true) :
    (l.rules.evaluate c).verdict.withheld = true := by
  have m := ranking_takedowns hl
  have f := takedown_rules_fire hp na
  rw [withheld_iff (ranking_plain hl) q]
  rcases t with t | t
  · exact ⟨_, List.mem_append_right _ m.1, rfl, f.1.trans t⟩
  · exact ⟨_, List.mem_append_right _ m.2, rfl, f.2.trans t⟩

/-! ### Golden rows for takedowns: `rules/golden_corpus/takedown.rs` -/

/-- A viewer who does not follow the author, in an optional country. -/
def viewerIn (country : Option String) (author : Bool := false) (r : List TakedownReason) : Ctx :=
  { facts := { viewer := .LoggedIn (if author then 2 else 1) { age := .Known 30 } false, country }
    author := { id := 2 }, post := some { id := 9, tweet := { takedowns := r } } }
def droppedBy (id : RuleId) : Verdict := .Withheld ⟨.drop .UnspecifiedReason, id⟩
def takedownRows : List (Ctx × Verdict) :=
  [(viewerIn (some "us") (r := [.LegalRequest "us"]), droppedBy .LegalTakedown),
   (viewerIn none (r := [.LegalRequest "us"]), .plain),
   (viewerIn (some "fr") (r := [.LegalRequest "us"]), .plain),
   (viewerIn (some "us") (r := [.LegalRequest "xx"]), droppedBy .LegalTakedown),
   (viewerIn none (r := [.LegalRequest "xx"]), droppedBy .LegalTakedown),
   (viewerIn none (r := [.LegalRequest "xy"]), .plain),
   (viewerIn none (r := [.UnspecifiedReason "xx"]), droppedBy .LegalTakedown),
   (viewerIn none (r := [.UnspecifiedReason "xy"]), droppedBy .LegalTakedown),
   (viewerIn (some "us") (r := [.BystanderReport "xx"]), .plain),
   (viewerIn none (r := [.Dmca]), droppedBy .LegalTakedown),
   (viewerIn none true [.Dmca], .plain),
   (viewerIn (some "de") (r := [.BystanderReport "de"]), droppedBy .LocalLawsTakedown),
   (viewerIn (some "us") (r := [.BystanderReport "de"]), .plain),
   (viewerIn none (r := [.BystanderReport "de"]), .plain),
   (viewerIn (some "de") true [.BystanderReport "de"], .plain),
   (viewerIn (some "de") (r := [.HatefulImagery, .Unknown]), .plain),
   (viewerIn (some "us") (r := [.LegalRequest "XX"]), droppedBy .LegalTakedown),
   (viewerIn none (r := [.LegalRequest "XX"]), droppedBy .LegalTakedown),
   (viewerIn (some "us") (r := [.LegalRequest "XY"]), .plain),
   (viewerIn none (r := [.LegalRequest "XY"]), .plain),
   (viewerIn (some "us") (r := [.BystanderReport "XY"]), .plain),
   (viewerIn none (r := [.BystanderReport "XY"]), .plain)]
theorem takedown_golden (l : SafetyLevel) (h : l ∈ rankingLevels) :
    takedownRows.all fun r => l.rules.evaluate r.1 == .Complete r.2 0 := by
  simp only [rankingLevels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-! ### Where an empty set of defaults says less

`verdict_survives` needs a plain level. On the hydration levels a failed lookup behind a second
limited-engagement rule is not recorded once a first one has applied. -/

def limitedPost (control : Option Control) (failed : Hydrators) : Ctx :=
  { facts := { viewer := .LoggedIn 1 { age := .Known 30 } false }, author := { id := 2 }, failed
    post := some { id := 9, tweet := { latestEdit := some 10 }, control } }
theorem hidden_limit :
    SafetyLevel.TimelineHomeHydration.rules.evaluate
        (limitedPost none Hydrator.ConversationControl.bit) =
      .Complete (.Shown none none (some ⟨⟨.StaleTweet, []⟩, .StaleTweet⟩)) 0 ∧
    (SafetyLevel.TimelineHomeHydration.rules.evaluate (limitedPost (some ⟨.ByInvitation, 2, [], [], none⟩) 0)).verdict =
      .Shown none none (some ⟨⟨.StaleTweet, [.ConversationControl]⟩, .StaleTweet⟩) := by
  decide +kernel

/-! ## From lookups to an evaluation

`hydration/inventory.rs:classify` turns one answer about one node into an effect, and
`post_evaluator.rs:evaluation` turns a hydrated tweet into an `Evaluation`. -/

inductive Cause | NotFound | Failed
  deriving DecidableEq, Repr
inductive Tier | MustHave | BestEffort
  deriving DecidableEq, Repr
inductive Stake | Exists | MustHave | BestEffort | Absent (t : Tier)
  deriving DecidableEq, Repr
inductive Answer | Found | Partial | NotFound | Failed | Unanswered | Unclaimed
  deriving DecidableEq, Repr
inductive Effect | Value | Absent | Fails | Unresolves (c : Cause)
  deriving DecidableEq, Repr
def Stake.tier : Stake → Tier
  | Exists | MustHave => .MustHave | BestEffort => .BestEffort | Absent t => t
/-- The arms are tried in order. -/
def classify : Stake → Answer → Effect
  | _, .Found | .Absent _, .Partial => .Value
  | .Exists, .NotFound => .Unresolves .NotFound
  | .Exists, .Failed | .Exists, .Unanswered | .Exists, .Unclaimed => .Unresolves .Failed
  | _, .NotFound | .Absent _, .Failed | .Absent _, .Unanswered => .Absent
  | _, _ => .Fails
def Answer.all : List Answer := [.Found, .Partial, .NotFound, .Failed, .Unanswered, .Unclaimed]
/-- The table in `inventory.rs:tests`. -/
theorem classify_table :
    Answer.all.map (classify .Exists) = [.Value, .Fails, .Unresolves .NotFound,
      .Unresolves .Failed, .Unresolves .Failed, .Unresolves .Failed] ∧
    Answer.all.map (classify .MustHave) = [.Value, .Fails, .Absent, .Fails, .Fails, .Fails] ∧
    Answer.all.map (classify .BestEffort) = [.Value, .Fails, .Absent, .Fails, .Fails, .Fails] ∧
    ∀ t, Answer.all.map (classify (.Absent t)) =
      [.Value, .Value, .Absent, .Absent, .Absent, .Fails] := by
  refine ⟨rfl, rfl, rfl, fun t => ?_⟩; cases t <;> rfl
/-- A lookup that failed is never read as an ordinary absent value, unless the node declares that
absence is acceptable. -/
theorem failure_is_visible (s : Stake) (h : classify s .Failed = .Absent) : ∃ t, s = .Absent t := by
  cases s <;> simp_all [classify]

/-- `store/resolve.rs:resolve`. The three later lookups are compared by cause, and the first with
the least cause wins. `NotFound` is less than `Failed`. -/
def resolve (tweet : Option Cause) (author : Option Nat)
    (sharedTweet authorMiss sharedAuthor : Option Cause) : Except (Lookup × Cause) Nat :=
  match tweet, author with
  | some c, _ => .error (.Tweet, c)
  | none, none => .error (.Tweet, .Failed)
  | none, some a =>
    let misses := [(Lookup.SharedTweet, sharedTweet), (.Author, authorMiss),
      (.SharedAuthor, sharedAuthor)].filterMap fun (l, m) => m.map (l, ·)
    match (misses.find? (·.2 == .NotFound)).or (misses.find? (·.2 == .Failed)) with
    | some m => .error m
    | none => .ok a
theorem resolve_ok {t a s m u x} (h : resolve t a s m u = .ok x) :
    t = none ∧ a = some x ∧ s = none ∧ m = none ∧ u = none := by
  cases t <;> cases a <;> try (simp [resolve] at h; done)
  rcases s with _ | _ | _ <;> rcases m with _ | _ | _ <;> rcases u with _ | _ | _ <;>
    simp_all [resolve]

/-- `HydratedTweet`. A resolved candidate carries the context its rules read. -/
inductive Hydrated
  | Resolved (c : Ctx)
  | Unresolved (lookup : Lookup) (cause : Cause) (deletion : Option Deletion)
/-- `Unresolved::evaluation`. -/
def unresolved (l : Lookup) : Cause → Option Deletion → Evaluation
  | .NotFound, some d => .Deleted d | .NotFound, none => .NotFound l | .Failed, _ => .Failed l
/-- `PostEvaluator::evaluation`. `none` is a tweet that hydration has no row for. -/
def Hydrated.evaluate (p : PostRules) : Option Hydrated → Evaluation
  | some (.Unresolved l c d) => unresolved l c d
  | some (.Resolved c) => p.evaluate c
  | none => .Failed .Tweet
/-- Nothing but a resolved candidate can be shown. -/
theorem shown_resolved {p : PostRules} {h : Option Hydrated}
    (s : (Hydrated.evaluate p h).verdict.withheld = false) : ∃ c, h = some (.Resolved c) := by
  rcases h with _ | c | ⟨l, c, d⟩
  · cases s
  · exact ⟨c, rfl⟩
  · cases c <;> cases d <;> cases s

/-! ## Retweets: `post_evaluator/retweet.rs` -/

def Withholding.kind : Withholding → ActionKind | .drop _ => .Drop | .tombstone _ => .Tombstone
/-- `merge_verdicts`. -/
def mergeVerdicts (own source : Verdict) : Verdict :=
  match own, source with
  | .Withheld a, .Withheld b =>
      if a.value.kind.severity > b.value.kind.severity then own else source
  | _, .Withheld _ => source
  | .Withheld _, _ => own
  | .Shown none none none, _ => source
  | _, _ => own
/-- `merge_source`. The source is the ID the post names and what its evaluation gave, if any. -/
def mergeSource (own : Evaluation) (source : Option (Option Evaluation)) : Evaluation :=
  match own, source with
  | .Complete v d, some s =>
      let d := d ||| (s.map (·.defaults)).getD 0
      match s with
      | some (.Complete w _) => .Complete (mergeVerdicts v w) d
      | _ => .Partial v d
  | e, _ => e
/-- `HydratedTweet::source_to_merge` names a source only for a resolved post with no failure in
the must-have tier. -/
def sourceToMerge : Option Hydrated → Option Nat
  | some (.Resolved c) => if hasMustHave c.failed then none else c.post.bind (·.source)
  | _ => none
/-- `merge`. With no source to merge anywhere, the evaluations are returned unchanged. -/
def mergeAll (evals : List (Option Nat × Evaluation)) (sources : List (Nat × Evaluation)) :
    List Evaluation :=
  if sources.isEmpty then evals.map (·.2)
  else evals.map fun (id, e) => mergeSource e (id.map fun i => (sources.find? (·.1 == i)).map (·.2))

/-- A retweet is withheld exactly when it or its source is. -/
theorem merge_withheld (a b : Verdict) : (mergeVerdicts a b).withheld = (a.withheld || b.withheld) := by
  unfold mergeVerdicts
  split
  · split <;> rfl
  · simp [Verdict.withheld]
  · rfl
  · rfl
  · rename_i w s _; cases a <;> cases b <;> simp_all [Verdict.withheld]
theorem merge_from (a b : Verdict) : mergeVerdicts a b = a ∨ mergeVerdicts a b = b := by
  unfold mergeVerdicts; split <;> (try split) <;> simp
theorem merge_plain (a : Verdict) : mergeVerdicts a .plain = a := by
  rcases a with _ | _ | ⟨_ | _, _ | _, _ | _⟩ <;> rfl
theorem plain_merge (a : Verdict) : mergeVerdicts .plain a = a := by
  rcases a with _ | _ | ⟨_ | _, _ | _, _ | _⟩ <;> rfl
theorem merge_self (a : Verdict) : mergeVerdicts a a = a := by
  rcases merge_from a a with h | h <;> exact h
/-- A merged evaluation keeps the defaults of both sides. -/
theorem merge_defaults (v d s) :
    (mergeSource (.Complete v d) (some s)).defaults = d ||| (s.map (·.defaults)).getD 0 := by
  unfold mergeSource; rcases s with _ | _ | _ <;> rfl
/-- Unless the source was read in full, the merged answer is marked partial. -/
theorem merge_incomplete {v d s} (h : ∀ w e, s ≠ some (.Complete w e)) :
    ∃ e, mergeSource (.Complete v d) (some s) = .Partial v e := by
  unfold mergeSource; rcases s with _ | _ | _ <;> simp_all
/-- Merging never makes a withheld evaluation visible. -/
theorem merge_keeps_withheld (e : Evaluation) (s) (h : e.verdict.withheld = true) :
    (mergeSource e s).verdict.withheld = true := by
  unfold mergeSource
  split
  · split
    · simp only [Evaluation.verdict] at *; rw [merge_withheld, h]; rfl
    · exact h
  · exact h
theorem merge_source_withheld {v d w e} (h : w.withheld = true) :
    (mergeSource (.Complete v d) (some (some (.Complete w e)))).verdict.withheld = true := by
  simp only [mergeSource, Evaluation.verdict]; rw [merge_withheld, h, Bool.or_true]
/-- The blur of a source is lost when the retweet has a restriction of its own. Only the verdicts
of one side are used, they are not combined. -/
theorem merge_takes_one_side (m n : Decided Media) :
    mergeVerdicts (.Shown none (some m) none) (.Shown none (some n) none) =
      .Shown none (some m) none := rfl

/-! ## The quote pass: `quote.rs` -/

inductive PassOutcome | OuterWithheld | OuterAbsent | Unquoted | InnerUnresolved | FailedOpen
  | NotRerendered | Dropped (id : RuleId) (r : RerenderReason) | Passed
  deriving DecidableEq, Repr
inductive Rendering | Served | Rerendered (r : RerenderReason) | Omitted
  deriving DecidableEq, Repr
def PassOutcome.rendering : PassOutcome → Rendering
  | OuterWithheld => .Omitted | Dropped _ r => .Rerendered r | _ => .Served
/-- `is_outer_shown`. -/
def outerShown : Evaluation → Bool | .Complete v _ => !v.withheld | _ => false
def rerender (l : SafetyLevel) (id : RuleId) : Option RerenderReason :=
  if SafetyLevel.runsQuotePass.contains l then (quoteRerenders.find? (·.1 == id)).map (·.2) else none
/-- `judge`. -/
def judge (l : SafetyLevel) : Option Evaluation → PassOutcome
  | some (.Complete (.Withheld d) _) => ((rerender l d.id).map (.Dropped d.id)).getD .NotRerendered
  | some (.Complete _ _) => .Passed
  | _ => .FailedOpen
/-- `pass`. -/
def quotePass (l : SafetyLevel) (outer : Option Bool) (unquoted : Bool) (inner : Evaluation)
    (author : Option Evaluation) : PassOutcome :=
  match outer with
  | none => .OuterAbsent
  | some false => .OuterWithheld
  | some true =>
    if unquoted then .Unquoted else
    let j := judge l author
    match inner with
    | .NotFound _ | .Deleted _ =>
      match author, j with
      | some (.Complete _ _), .Dropped .. | some (.Partial _ _), .Dropped ..
      | some (.Failed _), .Dropped .. | some (.Complete _ _), .FailedOpen
      | some (.Partial _ _), .FailedOpen | some (.Failed _), .FailedOpen => j
      | _, _ => .InnerUnresolved
    | .Failed _ => .InnerUnresolved
    | _ => j
/-- `judge_quoted_author`. An author evaluated with any failed node counts as partial. -/
def judgeAuthor (us : List Rule) : Option (Ctx ⊕ (Lookup × Cause)) → Evaluation
  | none => .Failed .Tweet
  | some (.inr (l, c)) => unresolved l c none
  | some (.inl c) => match PostRules.evaluateUser ⟨us, []⟩ c with
    | .Complete v d => if c.failed = 0 then .Complete v d else .Partial v d
    | e => e

/-- The pass replaces a quoted post only when the quoting post is shown and the author rules were
evaluated in full and withheld it for one of the listed reasons. -/
theorem quote_rerendered {l outer unquoted inner author r}
    (h : (quotePass l outer unquoted inner author).rendering = .Rerendered r) :
    outer = some true ∧ unquoted = false ∧ ∃ w d, author = some (.Complete (.Withheld w) d) ∧
      rerender l w.id = some r := by
  have key : ∀ id r', judge l author = .Dropped id r' →
      ∃ w d, author = some (.Complete (.Withheld w) d) ∧ rerender l w.id = some r' := by
    intro id r' e
    unfold judge at e
    split at e
    next w d =>
      refine ⟨w, d, rfl, ?_⟩
      cases k : rerender l w.id <;> simp_all
    · cases e
    · cases e
  unfold quotePass at h
  split at h <;> try (cases h; done)
  split at h <;> try (cases h; done)
  next u =>
    refine ⟨rfl, by simpa using u, ?_⟩
    have : ∃ id, judge l author = .Dropped id r := by
      cases j : judge l author <;> simp only [j] at h <;> split at h <;> (try split at h) <;>
        simp_all [PassOutcome.rendering]
    obtain ⟨id, e⟩ := this
    exact key id r e
/-- A quoted post is left out exactly when the quoting post is in the batch and not shown. -/
theorem quote_omitted {l outer unquoted inner author} :
    (quotePass l outer unquoted inner author).rendering = .Omitted ↔ outer = some false := by
  rcases outer with _ | _ | _
  · simp [quotePass, PassOutcome.rendering]
  · simp [quotePass, PassOutcome.rendering]
  · constructor
    · intro h
      exfalso
      have j : judge l author ≠ .OuterWithheld := by
        unfold judge; split
        · cases rerender l _ <;> simp
        · simp
        · simp
      unfold quotePass at h
      simp only at h
      split at h
      · cases h
      · cases e : judge l author <;> simp only [e] at h j <;> split at h <;>
          (try split at h) <;> simp_all [PassOutcome.rendering]
    · intro h; cases h
/-- An author who could not be read in full never changes how the quoted post is served. -/
theorem quote_fails_open (l : SafetyLevel) (v d l' i) :
    (quotePass l (some true) false i (some (.Partial v d))).rendering = .Served ∧
    (quotePass l (some true) false i (some (.Failed l'))).rendering = .Served ∧
    (quotePass l (some true) false i none).rendering = .Served := by
  cases i <;> exact ⟨rfl, rfl, rfl⟩

/-! ## What the service sends: `treatment/rpc.rs`, `treatment/thrift.rs` -/

/-- `visibility-filtering-client/models.rs:Action`. -/
inductive Act | NotEvaluated | Allow | Drop | Interstitial | Downrank | Tombstone | Avoid
  deriving DecidableEq, Repr
/-- `visibility-filtering-client/models.rs:FilteredReason`. -/
inductive FilteredReason
  | ContainNsfwMedia | AuthorBlockViewer | PossiblyUndesirable | UnspecifiedReason
  | AuthorAccountIsInactive | AuthorIsProtected | AuthorIsUnsafe | ReportedTweet
  | TweetMatchesViewerMutedKeyword (keyword : String) | TweetIsBounced
  | SafetyResult (reason : Option PublicReason) (action : Act)
  | AuthorIsDeactivated | AuthorIsSuspended | ViewerMutesAuthor | TweetIsNullcast
  | ExclusiveTweet | ViewerBlocksAuthor
  deriving DecidableEq, Repr
/-- `DropReason::legacy`. -/
def DropAs.legacy : DropAs → FilteredReason
  | .UnspecifiedReason | .LocalLawsWithheld | .TrustedFriendsTweet => .UnspecifiedReason
  | .ContainNsfwMedia | .NsfwViewerLoggedOut | .NsfwViewerIsUnderage | .NsfwViewerHasNoStatedAge =>
      .ContainNsfwMedia
  | .PossiblyUndesirable => .PossiblyUndesirable
  | .AuthorAccountIsInactive => .AuthorAccountIsInactive
  | .AuthorIsSuspended => .AuthorIsSuspended
  | .AuthorIsDeactivated => .AuthorIsDeactivated
  | .AuthorIsProtected => .AuthorIsProtected
  | .AuthorBlockViewer => .AuthorBlockViewer
  | .ViewerBlocksAuthor => .ViewerBlocksAuthor
  | .ViewerMutesAuthor => .ViewerMutesAuthor
  | .TweetIsBounced => .TweetIsBounced
  | .TweetIsNullcast => .TweetIsNullcast
  | .ExclusiveTweet => .ExclusiveTweet
  | .NsfwHighPrecisionSafetyResult => .SafetyResult (some .NSFW_HIGH_PRECISION) .Drop

/-- `proto_action`. The answer carries no sign that a lookup failed. -/
def protoAction : Verdict → Act × Option FilteredReason
  | .Withheld ⟨.drop r, _⟩ => (.Drop, some r.legacy)
  | .Withheld ⟨.tombstone _, _⟩ => (.Drop, some .UnspecifiedReason)
  | .Shown _ (some _) _ => (.Interstitial, some .ContainNsfwMedia)
  | .Fosnr _ _ | .Shown _ none _ => (.Allow, none)
theorem proto_drop (v : Verdict) : (protoAction v).1 = .Drop ↔ v.withheld = true := by
  rcases v with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ <;> simp [protoAction, Verdict.withheld]
theorem proto_interstitial (v : Verdict) :
    (protoAction v).1 = .Interstitial ↔ ∃ l m e, v = .Shown l (some m) e := by
  rcases v with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ <;> simp [protoAction]
/-- Only an allowed answer has no reason. -/
theorem proto_reason (v : Verdict) : (protoAction v).2 = none ↔ (protoAction v).1 = .Allow := by
  rcases v with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ <;> simp [protoAction]
/-- A tweet that could not be found, was deleted or whose lookup failed is sent as a drop. -/
theorem proto_unresolved (l c d) :
    protoAction (unresolved l c d).verdict = (.Drop, some .UnspecifiedReason) := by
  cases c <;> cases d <;> rfl

inductive Outcome (α : Type) | Allowed | Dropped (r : α) | NotFound | Failed
  deriving DecidableEq, Repr
def dropReason {α} (table : List (RuleId × α)) (other : α) (id : RuleId) : α :=
  ((table.find? (·.1 == id)).map (·.2)).getD other
/-- `notification_result`. An answer that rests on a default is sent as failed. -/
def notificationResult : Option Evaluation → Outcome NotificationDrop
  | some (.Complete v d) | some (.Partial v d) =>
    if d = 0 then match v with
      | .Withheld w => .Dropped (dropReason notificationDropReasons .Unspecified w.id)
      | _ => .Allowed
    else .Failed
  | some (.NotFound .Author) | some (.NotFound .SharedAuthor) => .Dropped .ActorNotFound
  | some (.NotFound _) | some (.Deleted _) => .Dropped .PostNotFound
  | some (.Failed _) | none => .Failed
/-- `search_result`. -/
def searchResult : Evaluation → Outcome SearchDrop
  | .Complete (.Withheld w) _ => .Dropped (dropReason searchDropReasons .Unspecified w.id)
  | .Complete _ _ => .Allowed
  | .NotFound .Author | .NotFound .SharedAuthor => .Dropped .AuthorInactive
  | .NotFound _ | .Deleted _ => .NotFound
  | .Partial _ _ | .Failed _ => .Failed
theorem notification_allowed {e : Option Evaluation} (h : notificationResult e = .Allowed) :
    ∃ v d, (e = some (.Complete v d) ∨ e = some (.Partial v d)) ∧ v.withheld = false ∧ d = 0 := by
  have key : ∀ (v : Verdict) (d : Hydrators), (if d = 0 then match v with
      | .Withheld w => .Dropped (dropReason notificationDropReasons .Unspecified w.id)
      | _ => .Allowed else .Failed : Outcome NotificationDrop) = .Allowed →
      v.withheld = false ∧ d = 0 := by
    intro v d h
    split at h
    next z => cases v <;> simp_all [Verdict.withheld]
    next => cases h
  rcases e with _ | ⟨v, d⟩ | ⟨v, d⟩ | l | _ | _
  · cases h
  · exact ⟨v, d, .inl rfl, key v d h⟩
  · exact ⟨v, d, .inr rfl, key v d h⟩
  · cases l <;> cases h
  · cases h
  · cases h
theorem search_allowed {e : Evaluation} (h : searchResult e = .Allowed) :
    ∃ v d, e = .Complete v d ∧ v.withheld = false := by
  unfold searchResult at h
  split at h <;> try (cases h; done)
  next v d n => exact ⟨v, d, rfl, by cases v <;> simp_all [Verdict.withheld]⟩

/-! ### Policy action aggregation: `params/limited_actions.rs`, `thrift.rs:limited_engagements`

Prompt text comes from translation bundles that are not published. A prompt is any value here. -/

/-- The one spelling that `models/verdict.rs:matches_snake` accepts for a name. -/
def snake (s : String) : String :=
  String.ofList (match s.toList with
    | [] => []
    | c :: cs => c.toLower :: cs.flatMap fun c => if c.isUpper then ['_', c.toLower] else [c])
def fromSnake (s : String) : Option LimitedActionType :=
  (LimitedActionType.named.find? (snake ·.1 == s)).map (·.2)
/-- The switch values that one reason matches: action names, where an entry that is not a string is
`none`, and a prompt source, which gives no prompts for the namespace `NoCopy`. -/
structure SwitchMatch (P : Type) where
  names : List (Option String)
  prompt : LimitedActionType → Option P
inductive PromptKind | Basic | SeeConversation | LearnMore (url : String)
  deriving DecidableEq, Repr
/-- `PromptCopy::from_switches`. -/
def promptCopy (namespace_ promptType url : Option String) : Option (String × PromptKind) :=
  if namespace_ = some "NoCopy" then none
  else some (namespace_.getD "Default",
    if promptType = some "cta" then .SeeConversation
    else match url.filter (· != "") with | some u => .LearnMore u | none => .Basic)
abbrev Policies (P : Type) := List (LimitReason × List (LimitedActionType × Option P))
/-- `LimitedActionsPolicies::resolve`: one entry for each distinct reason. -/
def resolvePolicies {P} (sw : LimitReason → SwitchMatch P) (reasons : List LimitReason) :
    Policies P :=
  reasons.foldl (init := []) fun held r =>
    if held.any (·.1 == r) then held
    else held ++ [(r, ((sw r).names.filterMap fun n => n.bind fromSnake).map
      fun t => (t, (sw r).prompt t))]
def Policies.actions {P} (p : Policies P) (r : LimitReason) : List (LimitedActionType × Option P) :=
  ((p.find? (·.1 == r)).map (·.2)).getD []
/-- Keeps the first action of each type. -/
def firstOfEach {P} (xs : List (LimitedActionType × Option P)) :
    List (LimitedActionType × Option P) :=
  xs.foldl (init := []) fun kept a => if kept.any (·.1 == a.1) then kept else kept ++ [a]
/-- `limited_engagements`: the first reason, and a policy unless no action was found. -/
structure Limited (P : Type) where
  reason : LimitReason
  policy : Option (List (LimitedActionType × Option P))
def limited {P} (p : Policies P) (l : Limits) : Limited P :=
  let as := firstOfEach (l.reasons.flatMap p.actions)
  ⟨l.first, if as.isEmpty then none else some as⟩

/-- What the kept list holds after some input: no type twice, and for each type its first entry. -/
theorem firstOfEach_fold {P} (xs kept : List (LimitedActionType × Option P))
    (n : (kept.map (·.1)).Nodup) :
    let out := xs.foldl (fun kept a => if kept.any (·.1 == a.1) then kept else kept ++ [a]) kept
    (out.map (·.1)).Nodup ∧ ∀ t, out.find? (·.1 == t) = (kept ++ xs).find? (·.1 == t) := by
  induction xs generalizing kept with
  | nil => simp [n]
  | cons a xs ih =>
    simp only [List.foldl_cons]
    by_cases h : kept.any (·.1 == a.1) = true
    · rw [ite_eq_left h]
      refine ⟨(ih kept n).1, fun t => ?_⟩
      rw [(ih kept n).2 t, List.find?_append, List.find?_append]
      by_cases e : a.1 = t
      · subst e
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (List.any_eq_true.1 h))
        rw [hb]; rfl
      · rw [List.find?_cons_of_neg (by simpa using e)]
    · rw [ite_eq_right h]
      have n' : ((kept ++ [a]).map (·.1)).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨n, by simp, ?_⟩
        simp only [List.any_eq_true, not_exists, not_and, beq_iff_eq] at h
        intro x hx y hy e
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        exact h b hb (e.trans hy)
      refine ⟨(ih _ n').1, fun t => ?_⟩
      rw [(ih _ n').2 t, List.append_assoc]; rfl
/-- The served policy lists each action type at most once, and for each type it carries the prompt
of the first reason, in order, whose policy names that action. -/
theorem limited_policy {P} (p : Policies P) (l : Limits) :
    let as := (limited p l).policy.getD []
    (as.map (·.1)).Nodup ∧
      ∀ t, as.find? (·.1 == t) = (l.reasons.flatMap p.actions).find? (·.1 == t) := by
  have h := firstOfEach_fold (l.reasons.flatMap p.actions) [] List.nodup_nil
  simp only [limited]
  have e : ∀ as : List (LimitedActionType × Option P),
      (if as.isEmpty then none else some as).getD [] = as := by
    intro as; cases as <;> rfl
  rw [e]; exact h
/-- Each reason of a limit brings all of its actions. -/
theorem limited_complete {P} (p : Policies P) (l : Limits) {r : LimitReason} (h : r ∈ l.reasons)
    {a} (m : a ∈ p.actions r) :
    a.1 ∈ ((limited p l).policy.getD []).map (·.1) := by
  have k := (limited_policy p l).2 a.1
  have : ((l.reasons.flatMap p.actions).find? (·.1 == a.1)).isSome :=
    List.find?_isSome.2 ⟨a, List.mem_flatMap.2 ⟨r, h, m⟩, by simp⟩
  rw [← k] at this
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 this
  have hm := List.mem_of_find?_eq_some hb
  have he := List.find?_some hb
  exact List.mem_map.2 ⟨b, hm, by simpa using he⟩
/-- Resolution gives a requested reason exactly the known names its switches list, in order. -/
theorem resolve_actions {P} (sw : LimitReason → SwitchMatch P) (rs : List LimitReason)
    (r : LimitReason) :
    (resolvePolicies sw rs).actions r = if rs.contains r then
      ((sw r).names.filterMap fun n => n.bind fromSnake).map fun t => (t, (sw r).prompt t)
    else [] := by
  let f := fun (held : Policies P) r => if held.any (·.1 == r) then held
    else held ++ [(r, ((sw r).names.filterMap fun n => n.bind fromSnake).map
      fun t => (t, (sw r).prompt t))]
  have settled : ∀ (held : Policies P), held.any (·.1 == r) = true →
      ∀ rs : List LimitReason, (rs.foldl f held).find? (·.1 == r) = held.find? (·.1 == r) := by
    intro held h rs
    induction rs generalizing held with
    | nil => rfl
    | cons x rs ih =>
      simp only [List.foldl_cons, f]
      split
      · exact ih held h
      · rw [ih _ (by simp [h]), List.find?_append]
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (List.any_eq_true.1 h))
        rw [hb]; rfl
  have main : ∀ (rs : List LimitReason) (held : Policies P), held.any (·.1 == r) = false →
      (rs.foldl f held).find? (·.1 == r) = if rs.contains r then
        some (r, ((sw r).names.filterMap fun n => n.bind fromSnake).map
          fun t => (t, (sw r).prompt t)) else none := by
    intro rs
    induction rs with
    | nil => intro held h; simpa [List.find?_eq_none] using h
    | cons x rs ih =>
      intro held h
      by_cases e : x = r
      · subst e
        have none_ : held.find? (·.1 == x) = none := by simpa [List.find?_eq_none] using h
        simp only [List.foldl_cons, f, h, Bool.false_eq_true, ite_false]
        rw [settled _ (by simp)]; simp [List.find?_append, none_]
      · simp only [List.foldl_cons, f]
        have c : (x :: rs).contains r = rs.contains r := by simp [Ne.symm e]
        rw [c]
        split
        · exact ih held h
        · exact ih _ (by simp only [List.any_append, h]; simp [e])
  have := main rs [] rfl
  unfold Policies.actions resolvePolicies
  rw [this]; split <;> rfl
/-- The 26 action names are read back from their switch spelling, and nothing else is accepted. -/
theorem snake_names : LimitedActionType.named.all (fun n => fromSnake (snake n.1) == some n.2) ∧
    (LimitedActionType.named.map (snake ·.1)).Nodup := by decide +kernel

/-! ### The Thrift state: `thrift_result_state` -/

inductive LegacyDrop | TweetIsBounced | AuthorBlockViewer | AuthorIsProtected | AuthorIsSuspended
  deriving DecidableEq, Repr
/-- `drop_reason`. -/
inductive DropDetail | NsfwViewerIsUnderage | NsfwViewerHasNoStatedAge | NsfwLoggedOut
  | LocalLawsWithheld | TrustedFriendsTweet | ViewerBlocksAuthor | ViewerMutesAuthor
  | ExclusiveTweet | Unspecified
  deriving DecidableEq, Repr
def legacyDrop : DropAs → Option LegacyDrop
  | .TweetIsBounced => some .TweetIsBounced | .AuthorBlockViewer => some .AuthorBlockViewer
  | .AuthorIsProtected => some .AuthorIsProtected | .AuthorIsSuspended => some .AuthorIsSuspended
  | _ => none
def dropDetail (l : SafetyLevel) : DropAs → Option DropDetail
  | .NsfwViewerIsUnderage => some .NsfwViewerIsUnderage
  | .NsfwViewerHasNoStatedAge => some .NsfwViewerHasNoStatedAge
  | .NsfwViewerLoggedOut => some .NsfwLoggedOut
  | .LocalLawsWithheld => some .LocalLawsWithheld
  | .TrustedFriendsTweet => some .TrustedFriendsTweet
  | .ViewerBlocksAuthor => some .ViewerBlocksAuthor
  | .ViewerMutesAuthor => some .ViewerMutesAuthor
  | .ExclusiveTweet => some .ExclusiveTweet
  | .UnspecifiedReason =>
      if SafetyLevel.unspecifiedDropIsExact.contains l then some .Unspecified else none
  | _ => none
/-- `TweetFieldsResultState` without its fixed copy, links and display constants. -/
inductive State (P : Type)
  | FilteredLegacy (r : LegacyDrop)
  | FilteredDrop (r : Option DropDetail)
  | FilteredTombstone (r : TombstoneReason)
  | Found
  | FoundLegacyNsfw
  | FoundSoftIntervention (n : Fosnr)
  | FoundAppealable (n : Fosnr)
  | FoundLimited (l : Limited P)
  | FoundMedia (reason : BlurReason) (agePrompt : Bool)
  | FoundInterstitial (label : Option LabelInterstitial) (media : Option Media) (l : Limited P)
  | NotFound (deleted bounced : Bool)
/-- The limits served with a label: its own first, then those of the engagement slot. -/
def labelLimits (i : LabelInterstitial) (e : Option (Decided Limits)) : Limits :=
  ((e.map (·.value.reasons)).getD []).foldl Limits.add ⟨i.limit, []⟩
def thriftState {P} (l : SafetyLevel) (p : Policies P) : Verdict → State P
  | .Withheld ⟨.drop r, _⟩ => match legacyDrop r with
      | some x => .FilteredLegacy x | none => .FilteredDrop (dropDetail l r)
  | .Withheld ⟨.tombstone r, _⟩ => .FilteredTombstone r
  | .Fosnr .soft n => .FoundSoftIntervention n.value
  | .Fosnr .appeal n => .FoundAppealable n.value
  | .Shown (some i) m e =>
      .FoundInterstitial (some i.value) (m.map (·.value)) (limited p (labelLimits i.value e))
  | .Shown none none none => .Found
  | .Shown none none (some e) => .FoundLimited (limited p e.value)
  | .Shown none (some ⟨.blur r a, _⟩) none => .FoundMedia r a
  | .Shown none (some ⟨.legacyNsfw, _⟩) none => .FoundLegacyNsfw
  | .Shown none (some m) (some e) => .FoundInterstitial none (some m.value) (limited p e.value)
def State.filtered {P} : State P → Bool
  | .FilteredLegacy _ | .FilteredDrop _ | .FilteredTombstone _ => true | _ => false
/-- `evaluate_tweets_outcome`. `none` is the failed outcome. -/
def tweetState {P} (l : SafetyLevel) (p : Policies P) : Option Evaluation → Option (State P)
  | some (.Complete v _) => some (thriftState l p v)
  | some (.NotFound _) => some (.NotFound false false)
  | some (.Deleted d) => some (.NotFound true (d == .BounceDeleted))
  | some (.Partial _ _) | some (.Failed _) | none => none
theorem thrift_filtered {P} (l : SafetyLevel) (p : Policies P) (v : Verdict) :
    (thriftState l p v).filtered = v.withheld := by
  rcases v with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _ | ⟨_ | _, _⟩, _ | _⟩ <;>
    simp only [thriftState, State.filtered, Verdict.withheld]
  rename_i r; cases legacyDrop r <;> rfl
/-- The two endpoints read one verdict alike: `FilterTweets` sends a drop exactly when
`EvaluateTweets` sends a filtered state. -/
theorem endpoints_agree {P} (l : SafetyLevel) (p : Policies P) (v : Verdict) (d) :
    (protoAction v).1 = .Drop ↔ ∃ s, tweetState l p (some (.Complete v d)) = some s ∧
      s.filtered = true := by
  simp [tweetState, thrift_filtered, proto_drop]
/-- They differ when a must-have lookup failed: `EvaluateTweets` reports a failure, `FilterTweets`
sends whatever the defaults gave. -/
theorem partial_differs {P} (l : SafetyLevel) (p : Policies P) (d) :
    tweetState l p (some (.Partial .plain d)) = none ∧
      protoAction (Evaluation.Partial .plain d).verdict = (.Allow, none) := ⟨rfl, rfl⟩

theorem add_nodup {l : Limits} (h : l.reasons.Nodup) (r : LimitReason) : (l.add r).reasons.Nodup := by
  unfold Limits.add
  split
  · exact h
  next k =>
    have : ({ l with rest := l.rest ++ [r] } : Limits).reasons = l.reasons ++ [r] := rfl
    rw [this, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    simp only [List.contains_iff_mem] at k
    intro x hx y hy e
    rw [List.mem_singleton] at hy; subst hy; subst e; exact k hx
theorem add_mem (l : Limits) (r x : LimitReason) :
    x ∈ (l.add r).reasons ↔ x ∈ l.reasons ∨ x = r := by
  unfold Limits.add
  split
  next k =>
    simp only [List.contains_iff_mem] at k
    exact ⟨.inl, fun h => h.elim id fun e => e ▸ k⟩
  next => simp [Limits.reasons, or_assoc]
theorem add_first (l : Limits) (r) : (l.add r).first = l.first := by unfold Limits.add; split <;> rfl
/-- A label's limits start with its own reason, repeat none and lose none. -/
theorem label_limits (i : LabelInterstitial) (e : Option (Decided Limits)) :
    (labelLimits i e).first = i.limit ∧ (labelLimits i e).reasons.Nodup ∧
      ∀ x, x ∈ (labelLimits i e).reasons ↔ x = i.limit ∨ ∃ d, e = some d ∧ x ∈ d.value.reasons := by
  have h : ∀ (rs : List LimitReason) (l : Limits), l.reasons.Nodup →
      (rs.foldl Limits.add l).first = l.first ∧ (rs.foldl Limits.add l).reasons.Nodup ∧
      ∀ x, x ∈ (rs.foldl Limits.add l).reasons ↔ x ∈ l.reasons ∨ x ∈ rs := by
    intro rs
    induction rs with
    | nil => intro l n; simp [n]
    | cons r rs ih =>
      intro l n
      have := ih (l.add r) (add_nodup n r)
      refine ⟨this.1.trans (add_first ..), this.2.1, fun x => ?_⟩
      rw [List.foldl_cons, this.2.2, add_mem, List.mem_cons, or_assoc]
  have := h ((e.map (·.value.reasons)).getD []) ⟨i.limit, []⟩ (by simp [Limits.reasons])
  refine ⟨this.1, this.2.1, fun x => ?_⟩
  unfold labelLimits
  rw [this.2.2]
  cases e <;> simp [Limits.reasons]

/-! ## The client that ranking calls: `visibility-filtering-client/vf_client.rs` -/

/-- `TweetVisibility`. -/
structure Visibility where
  action : Act
  reason : Option FilteredReason
  deriving DecidableEq, Repr
/-- `vf_pb::TweetVisibilityResult`. The inner option is an unset protobuf `oneof`. -/
structure Wire where
  id : Nat
  action : Option (Option Act)
  reason : Option (Option FilteredReason)
  deriving DecidableEq, Repr
/-- The reason enum inside a safety result is not on the wire. -/
def FilteredReason.received : FilteredReason → FilteredReason
  | .SafetyResult _ a => .SafetyResult none a | r => r
/-- `result_to_visibility`. -/
def Wire.visibility (w : Wire) : Visibility :=
  ⟨(w.action.bind fun a => a).getD .NotEvaluated,
   w.reason.map fun r => (r.map FilteredReason.received).getD .UnspecifiedReason⟩
def unanswered : Visibility := ⟨.NotEvaluated, some .UnspecifiedReason⟩
/-- `chunk_results`. -/
def chunkResults (requested : List Nat) (results : List Wire) : List (Nat × Visibility) :=
  if results.map (·.id) = requested then results.map fun w => (w.id, w.visibility)
  else (results.filter fun w => requested.contains w.id).map (fun w => (w.id, w.visibility)) ++
    (requested.filter fun i => !(results.map (·.id)).contains i).map (·, unanswered)

def batchSize : Nat := 50
/-- `slice::chunks`. -/
def chunks {α} (n : Nat) (xs : List α) : List (List α) :=
  if _h : xs = [] ∨ n = 0 then [] else xs.take n :: chunks n (xs.drop n)
termination_by xs.length
decreasing_by
  simp only [not_or] at _h
  have := List.length_pos_iff.2 _h.1
  simp only [List.length_drop]; omega

/-- A `HashMap<u64, Result<TweetVisibility>>`. The inner `none` is an error. -/
abbrev Answers := Nat → Option (Option Visibility)
def Answers.set (m : Answers) (i : Nat) (v : Option Visibility) : Answers :=
  fun j => if j = i then some v else m j
/-- One chunk's effect. An answer replaces what is there, an error only fills a gap. -/
def Answers.absorb (m : Answers) (chunk : List Nat) : Option (List Wire) → Answers
  | some rs => (chunkResults chunk rs).foldl (fun m a => m.set a.1 (some a.2)) m
  | none => chunk.foldl (fun m i => if (m i).isSome then m else m.set i none) m
/-- `filter_tweets`. `send` is one RPC and `none` is an error status or a timeout. -/
def filterTweets (send : List Nat → Option (List Wire)) (ids : List Nat) : Answers :=
  (chunks batchSize ids).foldl (fun m c => m.absorb c (send c)) fun _ => none

theorem chunks_flatten {α} {n : Nat} (h : n ≠ 0) (xs : List α) : (chunks n xs).flatten = xs := by
  fun_induction chunks n xs with
  | case1 xs k => rcases k with k | k <;> simp_all
  | case2 xs k ih => rw [List.flatten_cons, ih, List.take_append_drop]
theorem chunks_size {α} (n : Nat) (xs : List α) : ∀ c ∈ chunks n xs, c.length ≤ n ∧ c ≠ [] := by
  fun_induction chunks n xs with
  | case1 => simp
  | case2 xs k ih =>
    simp only [not_or] at k
    intro c m
    rcases List.mem_cons.1 m with rfl | m
    · simp [List.length_take, Nat.min_le_left, k.1, k.2]
    · exact ih c m

/-- A chunk's results name each requested ID, and no other. -/
theorem chunk_ids (requested : List Nat) (results : List Wire) (i : Nat) :
    i ∈ (chunkResults requested results).map (·.1) ↔ i ∈ requested := by
  unfold chunkResults
  split
  next h => rw [← h]; simp [List.map_map, Function.comp_def]
  next h =>
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map, List.mem_filter,
      Function.comp_def, List.contains_iff_mem]
    constructor
    · rintro (⟨w, ⟨_, m⟩, rfl⟩ | ⟨j, ⟨m, _⟩, rfl⟩) <;> exact m
    · intro m
      by_cases k : ∃ w ∈ results, w.id = i
      · obtain ⟨w, hw, rfl⟩ := k; exact .inl ⟨w, ⟨hw, m⟩, rfl⟩
      · exact .inr ⟨i, ⟨m, by simpa using k⟩, rfl⟩
/-- A requested ID that the service left out is not evaluated. -/
theorem missing_not_evaluated {requested : List Nat} {results : List Wire} {i : Nat} {v}
    (h : (i, v) ∈ chunkResults requested results) (m : i ∉ results.map (·.id)) :
    v = unanswered := by
  unfold chunkResults at h
  split at h
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    cases e; exact absurd (List.mem_map_of_mem hw) m
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨w, hw, e⟩ := List.mem_map.1 h
      cases e; exact absurd (List.mem_map_of_mem (List.mem_filter.1 hw).1) m
    · obtain ⟨_, _, e⟩ := List.mem_map.1 h; cases e; rfl

theorem set_fold (xs : List (Nat × Visibility)) (m : Answers) (i : Nat) :
    (i ∉ xs.map (·.1) → xs.foldl (fun m a => m.set a.1 (some a.2)) m i = m i) ∧
    (i ∈ xs.map (·.1) → ∃ v, (i, v) ∈ xs ∧
      xs.foldl (fun m a => m.set a.1 (some a.2)) m i = some (some v)) := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.mem_cons, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(ih _).1 h.2]; simp [Answers.set, h.1]
    · by_cases k : i ∈ xs.map (·.1)
      · obtain ⟨v, hv, e⟩ := (ih (m.set a.1 (some a.2))).2 k
        exact ⟨v, .inr hv, e⟩
      · have e : i = a.1 := h.resolve_right k
        refine ⟨a.2, .inl (by rw [e]), ?_⟩
        rw [(ih _).1 k]; simp [Answers.set, e]
theorem gap_fold (xs : List Nat) (m : Answers) (i : Nat) :
    xs.foldl (fun m i => if (m i).isSome then m else m.set i none) m i =
      if (m i).isSome then m i else if i ∈ xs then some none else none := by
  induction xs generalizing m with
  | nil => cases h : m i <;> simp [h]
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : (m a).isSome
    · simp only [h, ite_true]
      by_cases e : i = a
      · subst e; simp [h]
      · simp [e]
    · simp only [h, Bool.false_eq_true, ite_false]
      by_cases e : i = a
      · subst e; simp [Answers.set, h]
      · simp [Answers.set, e]

/-- What one ID reads after all chunks: an answer if any chunk that asked for it was answered, and
otherwise an error if any chunk asked for it. -/
theorem filter_answers (send : List Nat → Option (List Wire)) (cs : List (List Nat)) (m : Answers)
    (i : Nat) :
    let out := cs.foldl (fun m c => m.absorb c (send c)) m
    ((∃ c ∈ cs, i ∈ c ∧ (send c).isSome) →
      ∃ c ∈ cs, i ∈ c ∧ ∃ rs v, send c = some rs ∧ (i, v) ∈ chunkResults c rs ∧
        out i = some (some v)) ∧
    ((∀ c ∈ cs, i ∈ c → send c = none) →
      out i = if (m i).isSome then m i else if ∃ c ∈ cs, i ∈ c then some none else none) := by
  induction cs generalizing m with
  | nil => cases h : m i <;> simp [h]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have ih := ih (m.absorb c (send c))
    constructor
    · rintro ⟨d, md, id_, sd⟩
      by_cases k : ∃ c ∈ cs, i ∈ c ∧ (send c).isSome
      · obtain ⟨e, me, r⟩ := ih.1 k
        exact ⟨e, List.mem_cons_of_mem _ me, r⟩
      · have rest : ∀ c ∈ cs, i ∈ c → send c = none := by
          intro e me ie
          cases h : send e
          · rfl
          · exact absurd ⟨e, me, ie, by simp [h]⟩ k
        rcases List.mem_cons.1 md with rfl | md
        · obtain ⟨rs, hs⟩ := Option.isSome_iff_exists.1 sd
          obtain ⟨v, hv, e⟩ := (set_fold (chunkResults d rs) m i).2 ((chunk_ids d rs i).2 id_)
          refine ⟨d, List.mem_cons_self .., id_, rs, v, hs, hv, ?_⟩
          rw [ih.2 rest]
          simp only [hs, Answers.absorb]; rw [e]; rfl
        · rw [rest d md id_] at sd; cases sd
    · intro h
      have rest : ∀ c ∈ cs, i ∈ c → send c = none := fun e me => h e (List.mem_cons_of_mem _ me)
      rw [ih.2 rest]
      have here : m.absorb c (send c) i =
          if (m i).isSome then m i else if i ∈ c then some none else none := by
        cases hs : send c with
        | none => simp only [Answers.absorb]; exact gap_fold ..
        | some rs =>
          have n : i ∉ c := fun ic => by rw [h c (List.mem_cons_self ..) ic] at hs; cases hs
          simp only [Answers.absorb]
          rw [(set_fold _ m i).1 fun k => n ((chunk_ids c rs i).1 k)]
          cases e : m i <;> simp [n]
      rw [here]
      by_cases k : (m i).isSome
      · simp [k]
      · by_cases ic : i ∈ c <;> simp [k, ic]

theorem mem_chunks {ids : List Nat} {i : Nat} :
    (∃ c ∈ chunks batchSize ids, i ∈ c) ↔ i ∈ ids := by
  rw [← List.mem_flatten, chunks_flatten (by decide)]
/-- Every requested ID gets an entry and no other ID does. -/
theorem filter_domain (send : List Nat → Option (List Wire)) (ids : List Nat) (i : Nat) :
    (filterTweets send ids i).isSome ↔ i ∈ ids := by
  have h := filter_answers send (chunks batchSize ids) (fun _ => none) i
  by_cases k : ∃ c ∈ chunks batchSize ids, i ∈ c ∧ (send c).isSome
  · obtain ⟨c, mc, ic, rs, v, _, _, e⟩ := h.1 k
    unfold filterTweets; rw [e]
    exact ⟨fun _ => mem_chunks.1 ⟨c, mc, ic⟩, fun _ => rfl⟩
  · have := h.2 fun c mc ic => by
      cases s : send c
      · rfl
      · exact absurd ⟨c, mc, ic, by simp [s]⟩ k
    unfold filterTweets; rw [this]; simp only [mem_chunks]
    by_cases m : i ∈ ids <;> simp [m]
/-- An ID reads as an error exactly when it was requested and each chunk with it failed. -/
theorem filter_error (send : List Nat → Option (List Wire)) (ids : List Nat) (i : Nat) :
    filterTweets send ids i = some none ↔
      i ∈ ids ∧ ∀ c ∈ chunks batchSize ids, i ∈ c → send c = none := by
  have h := filter_answers send (chunks batchSize ids) (fun _ => none) i
  constructor
  · intro e
    refine ⟨(filter_domain send ids i).1 (by rw [e]; rfl), fun c mc ic => ?_⟩
    cases s : send c
    · rfl
    · obtain ⟨_, _, _, _, _, _, _, e'⟩ := h.1 ⟨c, mc, ic, by simp [s]⟩
      unfold filterTweets at e; rw [e] at e'; cases e'
  · rintro ⟨m, k⟩
    have := h.2 k
    unfold filterTweets; rw [this]; simp only [mem_chunks, m]; rfl

/-! ### Service and client together -/

/-- `filter_tweets_result`. -/
def sent (i : Nat) (e : Evaluation) : Wire :=
  let (a, r) := protoAction e.verdict
  ⟨i, some (some a), r.map some⟩
/-- `FilterTweetsEndpoint`: one result for each tweet of the request, in order. -/
def serve (eval : Nat → Evaluation) (ids : List Nat) : List Wire := ids.map fun i => sent i (eval i)
/-- What a verdict looks like to the caller. -/
def seen (e : Evaluation) : Visibility :=
  ⟨(protoAction e.verdict).1, (protoAction e.verdict).2.map FilteredReason.received⟩
theorem sent_seen (i e) : (sent i e).visibility = seen e := by
  simp only [sent, Wire.visibility, seen]; cases (protoAction e.verdict).2 <;> rfl
theorem serve_chunk (eval : Nat → Evaluation) (ids : List Nat) :
    chunkResults ids (serve eval ids) = ids.map fun i => (i, seen (eval i)) := by
  have h : (serve eval ids).map (·.id) = ids := by
    simp [serve, sent, List.map_map, Function.comp_def]
  rw [chunkResults, ite_eq_left h]
  simp only [serve, List.map_map, Function.comp_def, sent_seen]; rfl
/-- If the RPC that carried an ID returned, the caller reads that ID's own evaluation. This holds
for any batch, whatever other chunks did, and for repeated IDs. -/
theorem client_reads_service (eval : Nat → Evaluation) (up : List Nat → Bool) (ids : List Nat)
    {i : Nat} (h : ∃ c ∈ chunks batchSize ids, i ∈ c ∧ up c = true) :
    filterTweets (fun c => if up c then some (serve eval c) else none) ids i =
      some (some (seen (eval i))) := by
  obtain ⟨c, mc, ic, u⟩ := h
  obtain ⟨d, _, _, rs, v, s, m, e⟩ :=
    (filter_answers (fun c => if up c then some (serve eval c) else none)
      (chunks batchSize ids) (fun _ => none) i).1 ⟨c, mc, ic, by simp [u]⟩
  unfold filterTweets; rw [e]
  have : rs = serve eval d := by
    cases k : up d <;> simp only [k, ite_true, Bool.false_eq_true, ite_false] at s
    · cases s
    · exact (Option.some.inj s).symm
  subst this
  rw [serve_chunk] at m
  obtain ⟨j, _, q⟩ := List.mem_map.1 m
  cases q; rfl

/-- `home-mixer/filters/vf_filter.rs:should_drop_action`, repeated here only to state what the
answer means to the caller. The filter stage itself is covered elsewhere. -/
def callerDrops : Act → Bool
  | .Drop | .Tombstone | .NotEvaluated => true
  | .Allow | .Interstitial | .Avoid | .Downrank => false
theorem caller_drops (e : Evaluation) : callerDrops (seen e).action = e.verdict.withheld := by
  unfold seen; rcases e.verdict with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ <;> rfl
theorem caller_drops_missing : callerDrops unanswered.action = true := rfl
/-- From rules to caller. On a ranking level, a post whose RPC returned is dropped by the caller
exactly when it did not resolve or one of the level's drop rules applies to it. -/
theorem ranking_end_to_end {l : SafetyLevel} (hl : l ∈ rankingLevels) (posts : Nat → Option Hydrated)
    (q : ∀ i c, posts i = some (.Resolved c) → c.quote = none) (up : List Nat → Bool)
    (ids : List Nat) {i : Nat} (h : ∃ c ∈ chunks batchSize ids, i ∈ c ∧ up c = true) :
    ∃ v, filterTweets (fun c => if up c then
        some (serve (fun i => Hydrated.evaluate l.rules (posts i)) c) else none) ids i =
          some (some v) ∧
      (callerDrops v.action = true ↔ ∀ c, posts i = some (.Resolved c) →
        ∃ r ∈ l.rules.user ++ l.rules.post, r.withholds = true ∧ r.fires c = true) := by
  refine ⟨_, client_reads_service _ up ids h, ?_⟩
  rw [caller_drops]
  cases p : posts i with
  | none => exact ⟨fun _ c e => (by cases e), fun _ => rfl⟩
  | some t =>
    cases t with
    | Unresolved a b d => exact ⟨fun _ c e => (by cases e), fun _ => by cases b <;> cases d <;> rfl⟩
    | Resolved c =>
      have := withheld_iff (ranking_plain hl) (q i c p)
      exact ⟨fun k d e => by cases e; exact this.1 k, fun k => this.2 (k c rfl)⟩

/-! ### Safety levels, reasons and the Strato client -/

/-- `vf_client.rs:SafetyLevel`. -/
inductive ClientLevel | FilterNone | SearchTop | SearchLatest | TimelineHome
  | TimelineHomeRecommendations | SearchPhoto | SearchVideo | SearchTopQig
  | SearchTopSafeSearchEnabled | ExploreNsfwRecommendations | ImmersiveExpandedRecommendations
  deriving DecidableEq, Repr
/-- `to_proto_safety_level`, as the policy the service then selects. -/
def ClientLevel.served : ClientLevel → SafetyLevel
  | TimelineHome => .TimelineHome
  | TimelineHomeRecommendations => .TimelineHomeRecommendations
  | ExploreNsfwRecommendations | ImmersiveExpandedRecommendations =>
      .ImmersiveExpandedRecommendations
  | _ => .FilterAll
/-- Every level the client can ask for has a policy, so the service does not refuse it. -/
theorem client_levels_served (l : ClientLevel) : l.served.proto.isSome = true := by
  cases l <;> rfl
/-- `FilterNone` and the search levels are not passed through. They withhold everything. -/
theorem unsupported_withholds {l : ClientLevel} (h : l.served = .FilterAll) {c : Ctx}
    (q : c.quote = none) : (l.served.rules.evaluate c).verdict.withheld = true := by
  rw [h]; exact FilterAll_withholds c q

/-- `to_visibility_reason`. -/
def Visibility.toReason (v : Visibility) : Option FilteredReason :=
  match v.reason, v.action with
  | some (.SafetyResult r a), _ => some (.SafetyResult r a)
  | _, .Allow => none
  | _, .Interstitial => some (.SafetyResult none .Interstitial)
  | r, _ => some (r.getD .UnspecifiedReason)
theorem reason_none (e : Evaluation) :
    (seen e).toReason = none ↔ (protoAction e.verdict).1 = .Allow := by
  unfold seen
  rcases e.verdict with ⟨r | _, _⟩ | _ | ⟨_, _ | _, _⟩ <;>
    try (simp [protoAction, Visibility.toReason, FilteredReason.received]; done)
  cases r <;> simp [protoAction, Visibility.toReason, DropAs.legacy, FilteredReason.received]

/-- `action_from_strato_reason`. -/
def stratoAction : Option FilteredReason → Act
  | none => .Allow
  | some (.SafetyResult _ a) => if a = .NotEvaluated then .Allow else a
  | some _ => .Drop
/-- `Action::from_thrift` in `models.rs`, on the fields read in order. Each field has an ID and, for
field 13, the IDs nested in it. -/
def thriftAction (fields : List (Nat × List Nat)) : Act :=
  fields.foldl (init := .NotEvaluated) fun a (f, sub) => match f with
    | 1 => .NotEvaluated | 2 => .Allow | 3 => .Drop | 6 => .Tombstone | 15 => .Avoid
    | 13 => if sub.contains 5 then .Avoid else a
    | _ => a
/-- The older Strato client lets a post through when the action is one it does not decode. The
newer client reads a missing action as not evaluated, which the caller drops. -/
theorem unknown_action (f : Nat) (h : f ∉ [1, 2, 3, 6, 13, 15]) (sub r) (i : Nat) (x) :
    callerDrops (stratoAction (some (.SafetyResult r (thriftAction [(f, sub)])))) = false ∧
      callerDrops (Wire.visibility ⟨i, none, x⟩).action = true := by
  have : thriftAction [(f, sub)] = .NotEvaluated := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [thriftAction, List.foldl_cons, List.foldl_nil]
    split <;> simp_all
  rw [this]; exact ⟨rfl, rfl⟩

/-- `decode_exact`, used by the search, notification and evaluate calls. It takes an answer only if
it has one item for each request. -/
def decodeExact {α β} (expected : Nat) (items : List α) (decode : α → Option β) : Option (List β) :=
  if items.length = expected then items.mapM decode else none
theorem decode_exact_length {α β} {n : Nat} {xs : List α} {f : α → Option β} {ys}
    (h : decodeExact n xs f = some ys) : ys.length = n := by
  unfold decodeExact at h
  split at h
  next e =>
    rw [← e]
    clear e
    induction xs generalizing ys with
    | nil => simp at h; simp [← h]
    | cons x xs ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨y, _, zs, hz, e⟩ := h
      cases e; simp [ih hz]
  next => cases h

end Visibility
