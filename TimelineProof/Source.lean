import TimelineProof.Syntax

/-!
The Rust text behind the two ranking levels and the two visibility hydrators, copied from
xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122. `checks/TimelineRules.py` compares each
copy with the pinned file byte for byte.

`rust_item` is the parser of `Bridge/Syntax.lean` and `timeline_item` the one of
`TimelineProof/Syntax.lean`. Both store the text, its syntax tree and a proof, checked by the kernel,
that the parser reads the one as the other.
-/
namespace TimelineProof.Src

/-! ### `visibility-filtering/rules/levels.rs` -/

rust_item authorStateDrops r#"const AUTHOR_STATE_DROPS: &[&UserRule] = &[
    &SUSPENDED_AUTHOR_DROP,
    &DEACTIVATED_AUTHOR_DROP,
    &ERASED_AUTHOR_DROP_INACTIVE,
    &OFFBOARDED_AUTHOR_DROP_INACTIVE,
    &PROTECTED_AUTHOR_DROP,
];"#

rust_item viewerBlocksOrMutesAuthorDrops r#"const VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS: &[&UserRule] =
    &[&VIEWER_BLOCKS_AUTHOR_DROP, &VIEWER_MUTES_AUTHOR_DROP];"#

rust_item oonAuthorLabelDrops r#"const OON_AUTHOR_LABEL_DROPS: &[&UserRule] = &[
    &SPAM_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED,
    &COMPROMISED_USER_LABEL_DROP_UNSPECIFIED,
    &READ_ONLY_USER_LABEL_DROP_UNSPECIFIED,
    &IMPERSONATION_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED,
    &ABUSIVE_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED,
    &DO_NOT_AMPLIFY_USER_LABEL_DROP_UNSPECIFIED,
];"#

rust_item homeCoreDrops r#"const HOME_CORE_DROPS: &[&dyn Listed] = &[
    &VIEWER_MUTES_RETWEETS_DROP_UNSPECIFIED,
    &PDNA_DROP_SAFETY_RESULT,
    &BOUNCE_DROP_BOUNCED,
    &SPAM_DROP_UNDESIRABLE,
    &FOR_EMERGENCY_USE_ONLY_DROP_UNSPECIFIED,
];"#

rust_item fosnrDrops r#"const FOSNR_DROPS: &[&dyn Listed] = &[
    &FOSNR_HATEFUL_CONDUCT_DROP_UNDESIRABLE,
    &FOSNR_VIOLENT_SPEECH_DROP_UNDESIRABLE,
    &FOSNR_ABUSE_DROP_UNDESIRABLE,
    &FOSNR_CIVIC_INTEGRITY_DROP_UNDESIRABLE,
];"#

rust_item takedownDrops r#"const TAKEDOWN_DROPS: &[&dyn Listed] = &[
    &LEGAL_TAKEDOWN_DROP_UNSPECIFIED,
    &LOCAL_LAWS_TAKEDOWN_DROP_UNSPECIFIED,
];"#

rust_item ageGatingDrops r#"const AGE_GATING_DROPS: &[&dyn Listed] = &[
    &SENSITIVE_VIEWER_LOGGED_OUT_DROP_MEDIA_LABEL,
    &SENSITIVE_VIEWER_LOGGED_OUT_DROP_NSFW_FLAG,
    &SENSITIVE_VIEWER_LOGGED_OUT_DROP_TEXT_OR_CARD_LABEL,
    &SENSITIVE_VIEWER_UNDERAGE_DROP_MEDIA_LABEL,
    &SENSITIVE_VIEWER_UNDERAGE_DROP_NSFW_FLAG,
    &SENSITIVE_VIEWER_UNDERAGE_DROP_TEXT_OR_CARD_LABEL,
    &SENSITIVE_VIEWER_NO_STATED_AGE_DROP_MEDIA_LABEL,
    &SENSITIVE_VIEWER_NO_STATED_AGE_DROP_NSFW_FLAG,
    &SENSITIVE_VIEWER_NO_STATED_AGE_DROP_TEXT_OR_CARD_LABEL,
];"#

rust_item exclusiveContentDrops r#"const EXCLUSIVE_CONTENT_DROPS: &[&dyn Listed] = &[
    &EXCLUSIVE_TWEET_DROP_LOGGED_OUT,
    &EXCLUSIVE_TWEET_DROP_RETWEET,
    &EXCLUSIVE_TWEET_DROP_NON_SUPER_FOLLOWER,
    &TRUSTED_FRIENDS_TWEET_DROP_UNSPECIFIED,
];"#

rust_item homeBlurs r#"const HOME_BLURS: &[&dyn Listed] = &[
    &NSFW_HIGH_PRECISION_BLUR_NUDITY,
    &NSFW_HIGH_PRECISION_BLUR_SENSITIVE,
    &GORE_AND_VIOLENCE_HIGH_PRECISION_BLUR,
    &NSFW_CARD_IMAGE_BLUR_SENSITIVE,
    &NSFW_ADMIN_BLUR_SENSITIVE,
    &NSFW_USER_BLUR_SENSITIVE_USER,
];"#

rust_item oonPostDrops r#"const OON_POST_DROPS: &[&dyn Listed] = &[
    &DO_NOT_AMPLIFY_DROP_UNDESIRABLE,
    &MALICIOUS_URL_DROP_UNDESIRABLE,
    &SPAM_HIGH_RECALL_DROP_UNDESIRABLE,
    &BRAZIL_ELECTION_LEGAL_DROP_UNDESIRABLE,
];"#

rust_item timelineHome r#"const TIMELINE_HOME: PostRules = PostRules {
    user: &[AUTHOR_STATE_DROPS, VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS],
    post: &[
        HOME_CORE_DROPS,
        FOSNR_DROPS,
        &[&NULLCASTED_TWEET_DROP, &STALE_TWEET_DROP_UNSPECIFIED],
        TAKEDOWN_DROPS,
        &[&REGULATED_GOODS_GAMBLING_DROP_LOCAL_LAWS_WITHHELD],
        AGE_GATING_DROPS,
        EXCLUSIVE_CONTENT_DROPS,
        &[&GEO_RESTRICTED_MEDIA_DROP_UNSPECIFIED],
        HOME_BLURS,
    ],
};"#

rust_item timelineHomeRecommendations r#"const TIMELINE_HOME_RECOMMENDATIONS: PostRules = PostRules {
    user: &[
        AUTHOR_STATE_DROPS,
        VIEWER_BLOCKS_OR_MUTES_AUTHOR_DROPS,
        &[
            &NSFW_USER_AUTHOR_DROP_NSFW_MEDIA,
            &NSFW_ADMIN_AUTHOR_DROP_NSFW_MEDIA,
            &NSFW_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED,
            &NSFW_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED,
            &NSFW_AVATAR_IMAGE_USER_LABEL_DROP_UNSPECIFIED,
            &NSFW_BANNER_IMAGE_USER_LABEL_DROP_UNSPECIFIED,
            &NSFW_NEAR_PERFECT_USER_LABEL_DROP_UNSPECIFIED,
        ],
        OON_AUTHOR_LABEL_DROPS,
    ],
    post: &[
        HOME_CORE_DROPS,
        FOSNR_DROPS,
        &[&NULLCASTED_TWEET_DROP, &STALE_TWEET_DROP_UNSPECIFIED],
        TAKEDOWN_DROPS,
        &[&REGULATED_GOODS_GAMBLING_DROP_LOCAL_LAWS_WITHHELD],
        AGE_GATING_DROPS,
        EXCLUSIVE_CONTENT_DROPS,
        &[&GEO_RESTRICTED_MEDIA_DROP_UNSPECIFIED],
        HOME_BLURS,
        &[&DMCA_MEDIA_DROP_UNSPECIFIED],
        &[
            &NSFW_USER_TWEET_FLAG_DROP_NSFW_MEDIA,
            &NSFW_ADMIN_TWEET_FLAG_DROP_NSFW_MEDIA,
            &GORE_AND_VIOLENCE_HIGH_PRECISION_DROP_NSFW_MEDIA,
            &NSFW_HIGH_RECALL_DROP_NSFW_MEDIA,
            &NSFW_HIGH_PRECISION_DROP_NSFW_MEDIA,
            &NSFW_CARD_IMAGE_DROP_NSFW_MEDIA,
        ],
        OON_POST_DROPS,
        &[&FOSNR_ABUSE_INSULTS_DROP_UNDESIRABLE],
    ],
};"#

/-! ### `visibility-filtering/rules/author_rules.rs` -/

timeline_item suspendedAuthorDrop r#"const SUSPENDED_AUTHOR_DROP: UserRule = Rule {
    id: RuleId::SuspendedAuthor,
    audience: NonAuthors,
    when: all![AuthorIsSuspended],
    action: drop_post(DropAs::AuthorIsSuspended),
};"#

timeline_item deactivatedAuthorDrop r#"const DEACTIVATED_AUTHOR_DROP: UserRule = Rule {
    id: RuleId::DeactivatedAuthor,
    audience: NonAuthors,
    when: all![AuthorIsDeactivated],
    action: drop_post(DropAs::AuthorIsDeactivated),
};"#

timeline_item erasedAuthorDropInactive r#"const ERASED_AUTHOR_DROP_INACTIVE: UserRule = Rule {
    id: RuleId::ErasedAuthor,
    audience: NonAuthors,
    when: all![AuthorIsErased],
    action: drop_post(DropAs::AuthorAccountIsInactive),
};"#

timeline_item offboardedAuthorDropInactive r#"const OFFBOARDED_AUTHOR_DROP_INACTIVE: UserRule = Rule {
    id: RuleId::OffboardedAuthor,
    audience: NonAuthors,
    when: all![AuthorIsOffboarded],
    action: drop_post(DropAs::AuthorAccountIsInactive),
};"#

timeline_item protectedAuthorDrop r#"const PROTECTED_AUTHOR_DROP: UserRule = Rule {
    id: RuleId::ProtectedAuthor,
    audience: NonFollowers,
    when: all![AuthorIsProtected],
    action: drop_post(DropAs::AuthorIsProtected),
};"#

timeline_item viewerBlocksAuthorDrop r#"const VIEWER_BLOCKS_AUTHOR_DROP: UserRule = Rule {
    id: RuleId::ViewerBlocksAuthor,
    audience: Everyone,
    when: all![!ViewerLoggedOut, ViewerBlocksAuthor],
    action: drop_post(DropAs::ViewerBlocksAuthor),
};"#

timeline_item viewerMutesAuthorDrop r#"const VIEWER_MUTES_AUTHOR_DROP: UserRule = Rule {
    id: RuleId::ViewerMutesAuthor,
    audience: Everyone,
    when: all![!ViewerLoggedOut, ViewerMutesAuthor],
    action: drop_post(DropAs::ViewerMutesAuthor),
};"#

timeline_item viewerMutesRetweetsDropUnspecified r#"const VIEWER_MUTES_RETWEETS_DROP_UNSPECIFIED: Rule = Rule {
    id: RuleId::ViewerMutesRetweets,
    audience: Everyone,
    when: all![
        !ViewerLoggedOut,
        TweetIsRetweet,
        ViewerMutesRetweetsFromAuthor
    ],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item nsfwUserAuthorDropNsfwMedia r#"const NSFW_USER_AUTHOR_DROP_NSFW_MEDIA: UserRule = Rule {
    id: RuleId::NsfwUserAuthor,
    audience: NonAuthors,
    when: all![AuthorIsNsfwUser],
    action: drop_post(DropAs::ContainNsfwMedia),
};"#

timeline_item nsfwAdminAuthorDropNsfwMedia r#"const NSFW_ADMIN_AUTHOR_DROP_NSFW_MEDIA: UserRule = Rule {
    id: RuleId::NsfwAdminAuthor,
    audience: NonAuthors,
    when: all![AuthorIsNsfwAdmin],
    action: drop_post(DropAs::ContainNsfwMedia),
};"#

timeline_item nsfwHighRecallUserLabelDropUnspecified r#"const NSFW_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::NsfwHighRecallUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::NsfwHighRecall)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item nsfwHighPrecisionUserLabelDropUnspecified r#"const NSFW_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::NsfwHighPrecisionUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::NsfwHighPrecision)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item nsfwAvatarImageUserLabelDropUnspecified r#"const NSFW_AVATAR_IMAGE_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::NsfwAvatarImageUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::NsfwAvatarImage)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item nsfwBannerImageUserLabelDropUnspecified r#"const NSFW_BANNER_IMAGE_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::NsfwBannerImageUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::NsfwBannerImage)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item nsfwNearPerfectUserLabelDropUnspecified r#"const NSFW_NEAR_PERFECT_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::NsfwNearPerfectUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::NsfwNearPerfect)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item spamHighRecallUserLabelDropUnspecified r#"const SPAM_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::SpamHighRecallUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::SpamHighRecall)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item compromisedUserLabelDropUnspecified r#"const COMPROMISED_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::CompromisedUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::Compromised)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item readOnlyUserLabelDropUnspecified r#"const READ_ONLY_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::ReadOnlyUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::ReadOnly)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item impersonationHighPrecisionUserLabelDropUnspecified r#"const IMPERSONATION_HIGH_PRECISION_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::ImpersonationHighPrecisionUserLabel,
    audience: NonAuthors,
    when: all![AuthorHasLabel(AuthorLabel::ImpersonationHighPrecision)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item abusiveHighRecallUserLabelDropUnspecified r#"const ABUSIVE_HIGH_RECALL_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::AbusiveHighRecallUserLabel,
    audience: NonFollowers,
    when: all![AuthorHasLabel(AuthorLabel::AbusiveHighRecall)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item doNotAmplifyUserLabelDropUnspecified r#"const DO_NOT_AMPLIFY_USER_LABEL_DROP_UNSPECIFIED: UserRule = Rule {
    id: RuleId::DoNotAmplifyUserLabel,
    audience: NonFollowers,
    when: all![AuthorHasLabel(AuthorLabel::DoNotAmplify)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

/-! ### `visibility-filtering/rules/tweet_rules.rs` -/

timeline_item pdnaDropSafetyResult r#"const PDNA_DROP_SAFETY_RESULT: Rule = Rule {
    id: RuleId::Pdna,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::PDNA)],
    action: drop_post(DropAs::NsfwHighPrecisionSafetyResult),
};"#

timeline_item bounceDropBounced r#"const BOUNCE_DROP_BOUNCED: Rule = Rule {
    id: RuleId::Bounce,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::BOUNCE)],
    action: drop_post(DropAs::TweetIsBounced),
};"#

timeline_item spamDropUndesirable r#"const SPAM_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::Spam,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::SPAM)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item forEmergencyUseOnlyDropUnspecified r#"const FOR_EMERGENCY_USE_ONLY_DROP_UNSPECIFIED: Rule = Rule {
    id: RuleId::ForEmergencyUseOnly,
    audience: Everyone,
    when: all![TweetHasLabel(SafetyLabelType::FOR_EMERGENCY_USE_ONLY)],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item fosnrHatefulConductDropUndesirable r#"const FOSNR_HATEFUL_CONDUCT_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::FosnrHatefulConduct,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::FOSNR_HATEFUL_CONDUCT)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item fosnrViolentSpeechDropUndesirable r#"const FOSNR_VIOLENT_SPEECH_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::FosnrViolentSpeech,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::FOSNR_VIOLENT_SPEECH)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item fosnrAbuseDropUndesirable r#"const FOSNR_ABUSE_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::FosnrAbuse,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::FOSNR_ABUSE)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item fosnrCivicIntegrityDropUndesirable r#"const FOSNR_CIVIC_INTEGRITY_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::FosnrCivicIntegrity,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::FOSNR_CIVIC_INTEGRITY)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item fosnrAbuseInsultsDropUndesirable r#"const FOSNR_ABUSE_INSULTS_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::FosnrAbuseInsults,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::FOSNR_ABUSE_INSULTS)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item nullcastedTweetDrop r#"const NULLCASTED_TWEET_DROP: Rule = Rule {
    id: RuleId::NullcastedTweet,
    audience: Everyone,
    when: all![TweetIsNullcast, !TweetIsRetweet, !TweetIsCommunityTweet],
    action: drop_post(DropAs::TweetIsNullcast),
};"#

timeline_item staleTweetDropUnspecified r#"const STALE_TWEET_DROP_UNSPECIFIED: Rule = Rule {
    id: RuleId::StaleTweet,
    audience: Everyone,
    when: all![
        TweetIsSupersededEdit,
        !IsQuotedInnerTweet,
        !TweetIsRetweet,
        !IsSourceTweet
    ],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item legalTakedownDropUnspecified r#"const LEGAL_TAKEDOWN_DROP_UNSPECIFIED: Rule = Rule {
    id: RuleId::LegalTakedown,
    audience: NonAuthors,
    when: all![TweetLegalTakedownInRequestCountry],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item localLawsTakedownDropUnspecified r#"const LOCAL_LAWS_TAKEDOWN_DROP_UNSPECIFIED: Rule = Rule {
    id: RuleId::LocalLawsTakedown,
    audience: NonAuthors,
    when: all![TweetLocalLawsTakedownInRequestCountry],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item regulatedGoodsGamblingDropLocalLawsWithheld r#"const REGULATED_GOODS_GAMBLING_DROP_LOCAL_LAWS_WITHHELD: Rule = Rule {
    id: RuleId::RegulatedGoodsGambling,
    audience: NonAuthors,
    when: all![
        RuleSwitchEnabled(RuleSwitch::RegulatedGoodsGambling),
        TweetHasLabel(SafetyLabelType::REGULATED_GOODS_GAMBLING)
    ],
    action: drop_post(DropAs::LocalLawsWithheld),
};"#

timeline_item sensitiveViewerLoggedOutDropMediaLabel r#"const SENSITIVE_VIEWER_LOGGED_OUT_DROP_MEDIA_LABEL: Rule = Rule {
    id: RuleId::SensitiveViewerLoggedOut,
    audience: NonAuthors,
    when: all![ViewerLoggedOut, TweetHasMedia, HAS_NSFW_MEDIA_LABEL],
    action: drop_post(DropAs::NsfwViewerLoggedOut),
};"#

timeline_item sensitiveViewerLoggedOutDropNsfwFlag r#"const SENSITIVE_VIEWER_LOGGED_OUT_DROP_NSFW_FLAG: Rule = Rule {
    id: RuleId::SensitiveViewerLoggedOut,
    audience: NonAuthors,
    when: all![
        ViewerLoggedOut,
        TweetHasMedia,
        !TweetIsRetweet,
        IS_NSFW_FLAGGED
    ],
    action: drop_post(DropAs::NsfwViewerLoggedOut),
};"#

timeline_item sensitiveViewerLoggedOutDropTextOrCardLabel r#"const SENSITIVE_VIEWER_LOGGED_OUT_DROP_TEXT_OR_CARD_LABEL: Rule = Rule {
    id: RuleId::SensitiveViewerLoggedOut,
    audience: NonAuthors,
    when: all![ViewerLoggedOut, HAS_NSFW_TEXT_OR_CARD_LABEL],
    action: drop_post(DropAs::NsfwViewerLoggedOut),
};"#

timeline_item sensitiveViewerUnderageDropMediaLabel r#"const SENSITIVE_VIEWER_UNDERAGE_DROP_MEDIA_LABEL: Rule = Rule {
    id: RuleId::SensitiveViewerUnderage,
    audience: NonAuthors,
    when: all![ViewerUnderage, TweetHasMedia, HAS_NSFW_MEDIA_LABEL],
    action: drop_post(DropAs::NsfwViewerIsUnderage),
};"#

timeline_item sensitiveViewerUnderageDropNsfwFlag r#"const SENSITIVE_VIEWER_UNDERAGE_DROP_NSFW_FLAG: Rule = Rule {
    id: RuleId::SensitiveViewerUnderage,
    audience: NonAuthors,
    when: all![
        ViewerUnderage,
        TweetHasMedia,
        !TweetIsRetweet,
        IS_NSFW_FLAGGED
    ],
    action: drop_post(DropAs::NsfwViewerIsUnderage),
};"#

timeline_item sensitiveViewerUnderageDropTextOrCardLabel r#"const SENSITIVE_VIEWER_UNDERAGE_DROP_TEXT_OR_CARD_LABEL: Rule = Rule {
    id: RuleId::SensitiveViewerUnderage,
    audience: NonAuthors,
    when: all![ViewerUnderage, HAS_NSFW_TEXT_OR_CARD_LABEL],
    action: drop_post(DropAs::NsfwViewerIsUnderage),
};"#

timeline_item sensitiveViewerNoStatedAgeDropMediaLabel r#"const SENSITIVE_VIEWER_NO_STATED_AGE_DROP_MEDIA_LABEL: Rule = Rule {
    id: RuleId::SensitiveViewerNoStatedAge,
    audience: NonAuthors,
    when: all![
        ViewerNoStatedAge,
        ViewerAccountOrRequestCountryIn(CountryList::NsfwGating),
        TweetHasMedia,
        HAS_NSFW_MEDIA_LABEL
    ],
    action: drop_post(DropAs::NsfwViewerHasNoStatedAge),
};"#

timeline_item sensitiveViewerNoStatedAgeDropNsfwFlag r#"const SENSITIVE_VIEWER_NO_STATED_AGE_DROP_NSFW_FLAG: Rule = Rule {
    id: RuleId::SensitiveViewerNoStatedAge,
    audience: NonAuthors,
    when: all![
        ViewerNoStatedAge,
        ViewerAccountOrRequestCountryIn(CountryList::NsfwGating),
        TweetHasMedia,
        !TweetIsRetweet,
        IS_NSFW_FLAGGED
    ],
    action: drop_post(DropAs::NsfwViewerHasNoStatedAge),
};"#

timeline_item sensitiveViewerNoStatedAgeDropTextOrCardLabel r#"const SENSITIVE_VIEWER_NO_STATED_AGE_DROP_TEXT_OR_CARD_LABEL: Rule = Rule {
    id: RuleId::SensitiveViewerNoStatedAge,
    audience: NonAuthors,
    when: all![
        ViewerNoStatedAge,
        ViewerAccountOrRequestCountryIn(CountryList::NsfwGating),
        HAS_NSFW_TEXT_OR_CARD_LABEL
    ],
    action: drop_post(DropAs::NsfwViewerHasNoStatedAge),
};"#

timeline_item exclusiveTweetDropLoggedOut r#"const EXCLUSIVE_TWEET_DROP_LOGGED_OUT: Rule = Rule {
    id: RuleId::ExclusiveTweet,
    audience: Everyone,
    when: all![TweetHasExclusiveContent, ViewerLoggedOut],
    action: drop_post(DropAs::ExclusiveTweet),
};"#

timeline_item exclusiveTweetDropRetweet r#"const EXCLUSIVE_TWEET_DROP_RETWEET: Rule = Rule {
    id: RuleId::ExclusiveTweet,
    audience: Everyone,
    when: all![
        TweetHasExclusiveContent,
        !ViewerIsConversationAuthor,
        !ViewerSuperFollowsAuthor,
        TweetIsRetweet
    ],
    action: drop_post(DropAs::ExclusiveTweet),
};"#

timeline_item exclusiveTweetDropNonSuperFollower r#"const EXCLUSIVE_TWEET_DROP_NON_SUPER_FOLLOWER: Rule = Rule {
    id: RuleId::ExclusiveTweet,
    audience: NonAuthors,
    when: all![
        TweetHasExclusiveContent,
        !ViewerIsConversationAuthor,
        !ViewerSuperFollowsAuthor
    ],
    action: drop_post(DropAs::ExclusiveTweet),
};"#

timeline_item trustedFriendsTweetDropUnspecified r#"const TRUSTED_FRIENDS_TWEET_DROP_UNSPECIFIED: Rule = Rule {
    id: RuleId::TrustedFriendsTweet,
    audience: NonAuthors,
    when: all![
        TweetIsTrustedFriendsTweet,
        !ViewerIsTrustedFriendsListMemberOrOwner
    ],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item nsfwHighPrecisionChangedAt r#"const NSFW_HIGH_PRECISION_CHANGED_AT: u64 = 1705536000000;"#

timeline_item nsfwHighPrecisionBlurNudity r#"const NSFW_HIGH_PRECISION_BLUR_NUDITY: Rule = Rule {
    id: RuleId::NsfwHighPrecision,
    audience: NonAuthors,
    when: all![
        TweetHasLabel(SafetyLabelType::NSFW_HIGH_PRECISION),
        TweetCreatedAfter(NSFW_HIGH_PRECISION_CHANGED_AT),
        !ViewerAllowsSensitiveMedia
    ],
    action: blur(InterstitialReason::Nudity(true)),
};"#

timeline_item nsfwHighPrecisionBlurSensitive r#"const NSFW_HIGH_PRECISION_BLUR_SENSITIVE: Rule = Rule {
    id: RuleId::NsfwHighPrecision,
    audience: NonAuthors,
    when: all![
        TweetHasLabel(SafetyLabelType::NSFW_HIGH_PRECISION),
        !TweetCreatedAfter(NSFW_HIGH_PRECISION_CHANGED_AT),
        !ViewerAllowsSensitiveMedia
    ],
    action: blur(InterstitialReason::Sensitive(true)),
};"#

timeline_item nsfwHighPrecisionDropNsfwMedia r#"const NSFW_HIGH_PRECISION_DROP_NSFW_MEDIA: Rule = Rule {
    id: RuleId::NsfwHighPrecision,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::NSFW_HIGH_PRECISION)],
    action: drop_post(DropAs::ContainNsfwMedia),
};"#

timeline_item goreAndViolenceHighPrecisionBlur r#"const GORE_AND_VIOLENCE_HIGH_PRECISION_BLUR: Rule = Rule {
    id: RuleId::GoreAndViolenceHighPrecision,
    audience: NonAuthors,
    when: all![
        TweetHasLabel(SafetyLabelType::GORE_AND_VIOLENCE_HIGH_PRECISION),
        !ViewerAllowsSensitiveMedia
    ],
    action: blur(InterstitialReason::Violence(true)),
};"#

timeline_item goreAndViolenceHighPrecisionDropNsfwMedia r#"const GORE_AND_VIOLENCE_HIGH_PRECISION_DROP_NSFW_MEDIA: Rule = Rule {
    id: RuleId::GoreAndViolenceHighPrecision,
    audience: NonAuthors,
    when: all![TweetHasLabel(
        SafetyLabelType::GORE_AND_VIOLENCE_HIGH_PRECISION
    )],
    action: drop_post(DropAs::ContainNsfwMedia),
};"#

timeline_item nsfwCardImageBlurSensitive r#"const NSFW_CARD_IMAGE_BLUR_SENSITIVE: Rule = Rule {
    id: RuleId::NsfwCardImage,
    audience: NonAuthors,
    when: all![
        TweetHasLabel(SafetyLabelType::NSFW_CARD_IMAGE),
        !ViewerAllowsSensitiveMedia
    ],
    action: blur(InterstitialReason::Sensitive(true)),
};"#

timeline_item nsfwCardImageDropNsfwMedia r#"const NSFW_CARD_IMAGE_DROP_NSFW_MEDIA: Rule = Rule {
    id: RuleId::NsfwCardImage,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::NSFW_CARD_IMAGE)],
    action: drop_post(DropAs::ContainNsfwMedia),
};"#

timeline_item nsfwAdminBlurSensitive r#"const NSFW_ADMIN_BLUR_SENSITIVE: Rule = Rule {
    id: RuleId::NsfwAdmin,
    audience: NonAuthors,
    when: all![IS_NSFW_ADMIN, TweetHasMedia, !ViewerAllowsSensitiveMedia],
    action: blur(InterstitialReason::Sensitive(true)),
};"#

timeline_item nsfwUserBlurSensitiveUser r#"const NSFW_USER_BLUR_SENSITIVE_USER: Rule = Rule {
    id: RuleId::NsfwUser,
    audience: NonAuthors,
    when: all![IS_NSFW_USER, TweetHasMedia, !ViewerAllowsSensitiveMedia],
    action: blur(InterstitialReason::SensitiveUser(true)),
};"#

timeline_item dmcaMediaDropUnspecified r#"const DMCA_MEDIA_DROP_UNSPECIFIED: Rule = Rule {
    id: RuleId::DmcaMedia,
    audience: Everyone,
    when: all![TweetHasDmcaMedia],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item geoRestrictedMediaDropUnspecified r#"const GEO_RESTRICTED_MEDIA_DROP_UNSPECIFIED: Rule = Rule {
    id: RuleId::GeoRestrictedMedia,
    audience: NonAuthors,
    when: all![TweetMediaGeoRestrictedInRequestCountry],
    action: drop_post(DropAs::UnspecifiedReason),
};"#

timeline_item nsfwUserTweetFlagDropNsfwMedia r#"const NSFW_USER_TWEET_FLAG_DROP_NSFW_MEDIA: Rule = Rule {
    id: RuleId::NsfwUserTweetFlag,
    audience: Everyone,
    when: all![TweetNsfwUserFlag],
    action: drop_post(DropAs::ContainNsfwMedia),
};"#

timeline_item nsfwAdminTweetFlagDropNsfwMedia r#"const NSFW_ADMIN_TWEET_FLAG_DROP_NSFW_MEDIA: Rule = Rule {
    id: RuleId::NsfwAdminTweetFlag,
    audience: Everyone,
    when: all![TweetNsfwAdminFlag],
    action: drop_post(DropAs::ContainNsfwMedia),
};"#

timeline_item nsfwHighRecallDropNsfwMedia r#"const NSFW_HIGH_RECALL_DROP_NSFW_MEDIA: Rule = Rule {
    id: RuleId::NsfwHighRecall,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::NSFW_HIGH_RECALL)],
    action: drop_post(DropAs::ContainNsfwMedia),
};"#

timeline_item doNotAmplifyDropUndesirable r#"const DO_NOT_AMPLIFY_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::DoNotAmplify,
    audience: NonFollowers,
    when: all![TweetHasLabel(SafetyLabelType::DO_NOT_AMPLIFY)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item maliciousUrlDropUndesirable r#"const MALICIOUS_URL_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::MaliciousUrl,
    audience: NonFollowers,
    when: all![TweetHasLabel(SafetyLabelType::MALICIOUS_URL)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item spamHighRecallDropUndesirable r#"const SPAM_HIGH_RECALL_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::SpamHighRecall,
    audience: NonAuthors,
    when: all![TweetHasLabel(SafetyLabelType::SPAM_HIGH_RECALL)],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

timeline_item brazilElectionLegalDropUndesirable r#"const BRAZIL_ELECTION_LEGAL_DROP_UNDESIRABLE: Rule = Rule {
    id: RuleId::BrazilElectionLegal,
    audience: NonAuthors,
    when: all![
        TweetHasLabel(SafetyLabelType::BRAZIL_ELECTION_LEGAL),
        RequestCountryIs("br")
    ],
    action: drop_post(DropAs::PossiblyUndesirable),
};"#

/-! ### `visibility-filtering/rules/rule_spec/conditions.rs` -/

timeline_item hasNsfwMediaLabel r#"const HAS_NSFW_MEDIA_LABEL: RuleCond = RuleCond::Named(&NamedCond {
    name: "has_nsfw_media_label",
    condition: any![
        TweetHasLabel(SafetyLabelType::NSFW_HIGH_PRECISION),
        TweetHasLabel(SafetyLabelType::NSFW_HIGH_RECALL),
        TweetHasLabel(SafetyLabelType::GORE_AND_VIOLENCE_HIGH_PRECISION)
    ],
});"#

timeline_item isNsfwFlagged r#"const IS_NSFW_FLAGGED: RuleCond = RuleCond::Named(&NamedCond {
    name: "is_nsfw_flagged",
    condition: any![
        AuthorIsNsfwUser,
        AuthorIsNsfwAdmin,
        TweetNsfwUserFlag,
        TweetNsfwAdminFlag
    ],
});"#

timeline_item hasNsfwTextOrCardLabel r#"const HAS_NSFW_TEXT_OR_CARD_LABEL: RuleCond = RuleCond::Named(&NamedCond {
    name: "has_nsfw_text_or_card_label",
    condition: any![
        TweetHasLabel(SafetyLabelType::NSFW_TEXT),
        TweetHasLabel(SafetyLabelType::NSFW_CARD_IMAGE)
    ],
});"#

timeline_item isNsfwAdmin r#"const IS_NSFW_ADMIN: RuleCond = RuleCond::Named(&NamedCond {
    name: "is_nsfw_admin",
    condition: any![AuthorIsNsfwAdmin, TweetNsfwAdminFlag],
});"#

timeline_item isNsfwUser r#"const IS_NSFW_USER: RuleCond = RuleCond::Named(&NamedCond {
    name: "is_nsfw_user",
    condition: any![AuthorIsNsfwUser, TweetNsfwUserFlag],
});"#

/-! ### `visibility-filtering/rules/rule_spec/predicates.rs` -/

timeline_item userLeaf r#"enum UserLeaf {
    ViewerLoggedOut,
    IsQuotedInnerTweet,
    IsSourceTweet,
    RequestCountryIn(CountryList),
    RequestCountryIs(&'static str),
    ClientVerifyBlurSupportIs(VerifyBlurSupport),
    ClientHas(ClientSwitch),
    RuleSwitchEnabled(RuleSwitch),
    ViewerOptInSafeSearch,
    ViewerOptInHideBlockedAndMuted,
    SearchQueryScopedToAuthor,

    ViewerUnderage,
    ViewerNoStatedAge,
    ViewerAllowsSensitiveMedia,
    ViewerAccountOrRequestCountryIn(CountryList),
    ViewerHasVerifiedBadge,
    ViewerReadOnly,
    ViewerIsSuspended,
    ViewerIsDeactivated,
    ViewerHasUqfEnabled,
    ViewerMentionFilterIsFollowing,
    ViewerHasBlinkLabel,
    ViewerFiltersNoConfirmedEmail,
    ViewerFiltersNoConfirmedPhone,
    ViewerFiltersDefaultProfileImage,
    ViewerFiltersNewUsers,
    ViewerFiltersNotFollowedBy,

    ViewerIsAuthor,
    IsSelfQuote,
    AuthorIsSuspended,
    AuthorIsDeactivated,
    AuthorIsErased,
    AuthorIsOffboarded,
    AuthorIsProtected,
    AuthorIsNsfwUser,
    AuthorIsNsfwAdmin,
    AuthorHasLabel(AuthorLabel),
    AuthorHasDefaultProfileImage,
    AuthorIsNewAccount,
    AuthorHasConfirmedEmail,
    AuthorHasVerifiedPhone,

    ViewerFollowsAuthor,
    ViewerBlocksAuthor,
    ViewerMutesAuthor,
    ViewerIsBlockedByAuthor,
    AuthorFollowsViewer,

    AuthorBlocksOuterAuthor,
    OuterAuthorFollowsAuthor,
}"#

timeline_item postLeaf r#"enum PostLeaf {
    TweetCreatedAfter(u64),
    TweetIsRetweet,
    TweetHasLabel(SafetyLabelType),

    TweetNsfwUserFlag,
    TweetNsfwAdminFlag,
    TweetHasDmcaMedia,
    TweetLegalTakedownInRequestCountry,
    TweetLocalLawsTakedownInRequestCountry,
    TweetMediaGeoRestrictedInRequestCountry,
    TweetIsNullcast,
    TweetIsCommunityTweet,
    TweetHasExclusiveContent,
    TweetIsTrustedFriendsTweet,
    TweetHasArticle,
    TweetHasNarrowcastPlace,
    ViewerIsConversationAuthor,

    TweetHasConversationControl(ConversationControlArm),
    ViewerIsConversationRootAuthor,
    ViewerIsInvitedToConversation,

    TweetCommunityTweetIsHidden,
    TweetCommunityTweetAuthorIsRemoved,
    ViewerIsCommunityModerator,
    ViewerIsRemovedFromCommunity,

    TweetArticleIsPublished,
    ReactedToPostHasLabel(SafetyLabelType),
    ReactedToAuthorIsProtected,

    TweetHasMedia,
    TweetIsSupersededEdit,
    ViewerAgeVerified,
    ViewerSuperFollowsAuthor,
    ViewerIsInConversationRootAuthorNetwork,
    ViewerIsBlockedByConversationRootAuthor,
    ViewerHasMatchingMutedKeyword,
    ViewerHasMatchingMutedKeywordExcludingFollowed,
    ViewerIsInAllowedCountry,
    ViewerMutesRetweetsFromAuthor,
    ViewerIsFollowedByConversationRootAuthor,
    ViewerFollowsConversationRootAuthor,
    ViewerSuperFollowsConversationRootAuthor,
    ViewerIsTrustedFriendsListMemberOrOwner,
    ViewerIsOutsideNarrowcastPlace,
}"#

timeline_item userLeafLeaf r#"const fn leaf(self) -> RuleCond {
        RuleCond::Leaf(Predicate::User(self))
    }"#

timeline_item postLeafLeaf r#"const fn leaf(self) -> RuleCond {
        RuleCond::Leaf(Predicate::Post(self))
    }"#

/-! ### `visibility-filtering/rules/rule_spec/rule.rs` -/

timeline_item audience r#"enum Audience {
    Everyone,
    NonAuthors,
    NonFollowers,
    OnlyAuthor,
}"#

timeline_item condition r#"const fn condition(self) -> RuleCond {
        match self {
            Self::Everyone => all![],
            Self::NonAuthors => NON_AUTHORS,
            Self::NonFollowers => NON_FOLLOWERS,
            Self::OnlyAuthor => ViewerIsAuthor.leaf(),
        }
    }"#

timeline_item condLeaf r#"const fn leaf(self) -> Self {
        self
    }"#

timeline_item nonAuthors r#"const NON_AUTHORS: RuleCond = RuleCond::Not(&ViewerIsAuthor.leaf());"#

timeline_item nonFollowers r#"const NON_FOLLOWERS: RuleCond = all![!ViewerIsAuthor, !ViewerFollowsAuthor];"#

/-! ### `visibility-filtering/rules/rule_spec.rs` -/

timeline_item dropPost r#"const fn drop_post(reason: DropAs) -> ActionSpec {
    ActionSpec::Drop(reason)
}"#

timeline_item blur r#"const fn blur(reason: InterstitialReason) -> ActionSpec {
    media_interstitial(reason, None)
}"#

timeline_item mediaInterstitial r#"const fn media_interstitial(
    reason: InterstitialReason,
    prompt: Option<InterstitialAction>,
) -> ActionSpec {
    ActionSpec::MediaRestriction(MediaRestriction::MediaInterstitial(MediaInterstitial {
        reason,
        prompt,
    }))
}"#

/-! ### `visibility-filtering/rules/levels.rs` -/

timeline_item row r#"fn row(&'static self) -> PostRow {
        PostRow {
            rule: self,
            experiment: None,
        }
    }"#

timeline_item lists r#"fn lists(self) -> LevelLists {
        LevelLists {
            user: self.user.concat(),
            post: self
                .post
                .iter()
                .flat_map(|family| family.iter())
                .map(|row| row.row())
                .collect(),
        }
    }"#

/-! ### `visibility-filtering/rules/safety_level.rs` -/

timeline_item spec r#"const fn spec(self) -> LevelSpec {
        match self {
            SafetyLevel::FilterAll => LevelSpec::Posts(PostLevel {
                proto: Some(vf_pb::SafetyLevel::FilterAll),
                evaluate_tweets: Some(ThriftLevel::FILTER_ALL),
                filter_search: None,
                rules: levels::FILTER_ALL,
                unspecified_drop_is_exact: true,
                quote_entries: QuoteEntries::NotJudged,
            }),
            SafetyLevel::TimelineHome => LevelSpec::Posts(PostLevel {
                proto: Some(vf_pb::SafetyLevel::TimelineHome),
                evaluate_tweets: Some(ThriftLevel::TIMELINE_HOME),
                filter_search: None,
                rules: levels::TIMELINE_HOME,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::NotJudged,
            }),
            SafetyLevel::TimelineHomeRecommendations => LevelSpec::Posts(PostLevel {
                proto: Some(vf_pb::SafetyLevel::TimelineHomeRecommendations),
                evaluate_tweets: Some(ThriftLevel::TIMELINE_HOME_RECOMMENDATIONS),
                filter_search: None,
                rules: levels::TIMELINE_HOME_RECOMMENDATIONS,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::NotJudged,
            }),
            SafetyLevel::TimelineHomeHydration => LevelSpec::Posts(PostLevel {
                proto: None,
                evaluate_tweets: Some(ThriftLevel::TIMELINE_HOME_HYDRATION),
                filter_search: None,
                rules: levels::TIMELINE_HOME_HYDRATION,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::JudgedWithQuotePass {
                    rerenders: &TIMELINE_HOME_HYDRATION_QUOTE_RERENDERS,
                },
            }),
            SafetyLevel::TimelineHomePromotedHydration => LevelSpec::Posts(PostLevel {
                proto: None,
                evaluate_tweets: Some(ThriftLevel::TIMELINE_HOME_PROMOTED_HYDRATION),
                filter_search: None,
                rules: levels::TIMELINE_HOME_PROMOTED_HYDRATION,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::Judged,
            }),
            SafetyLevel::DesTweetDetail => LevelSpec::Posts(PostLevel {
                proto: None,
                evaluate_tweets: Some(ThriftLevel::DES_TWEET_DETAIL),
                filter_search: None,
                rules: levels::DES_TWEET_DETAIL,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::JudgedWithQuotePass {
                    rerenders: &TIMELINE_HOME_HYDRATION_QUOTE_RERENDERS,
                },
            }),
            SafetyLevel::ImmersiveExpandedRecommendations => LevelSpec::Posts(PostLevel {
                proto: Some(vf_pb::SafetyLevel::ImmersiveExpandedRecommendations),
                evaluate_tweets: None,
                filter_search: None,
                rules: levels::IMMERSIVE_EXPANDED_RECOMMENDATIONS,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::NotJudged,
            }),
            SafetyLevel::QuotedTweetRules => LevelSpec::QuotePass {
                rules: levels::QUOTED_TWEET_RULES,
            },
            SafetyLevel::NotificationsFollow => LevelSpec::Notifications {
                thrift: ThriftLevel::NOTIFICATIONS_FOLLOW,
                rules: levels::NOTIFICATIONS_FOLLOW,
            },
            SafetyLevel::NotificationsWriterV2 => LevelSpec::Notifications {
                thrift: ThriftLevel::NOTIFICATIONS_WRITER_V2,
                rules: levels::NOTIFICATIONS_WRITER_V2,
            },
            SafetyLevel::SearchTop => LevelSpec::Posts(PostLevel {
                proto: None,
                evaluate_tweets: None,
                filter_search: Some(ThriftLevel::SEARCH_TOP),
                rules: levels::SEARCH_TOP,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::NotJudged,
            }),
            SafetyLevel::SearchLatest => LevelSpec::Posts(PostLevel {
                proto: None,
                evaluate_tweets: None,
                filter_search: Some(ThriftLevel::SEARCH_LATEST),
                rules: levels::SEARCH_LATEST,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::NotJudged,
            }),
            SafetyLevel::SearchPhoto => LevelSpec::Posts(PostLevel {
                proto: None,
                evaluate_tweets: None,
                filter_search: Some(ThriftLevel::SEARCH_PHOTO),
                rules: levels::SEARCH_PHOTO,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::NotJudged,
            }),
            SafetyLevel::SearchVideo => LevelSpec::Posts(PostLevel {
                proto: None,
                evaluate_tweets: None,
                filter_search: Some(ThriftLevel::SEARCH_VIDEO),
                rules: levels::SEARCH_VIDEO,
                unspecified_drop_is_exact: false,
                quote_entries: QuoteEntries::NotJudged,
            }),
        }
    }"#

/-! ### `home-mixer/candidate_hydrators/vf_candidate_hydrator.rs` -/

timeline_item fetchVfResults r#"async fn fetch_vf_results(
        client: &Arc<dyn VfClient + Send + Sync>,
        tweet_ids: Vec<u64>,
        safety_level: SafetyLevel,
        for_user_id: u64,
        context: Option<TwitterContextViewer>,
    ) -> HashMap<u64, Result<TweetVisibility>> {
        if tweet_ids.is_empty() {
            return HashMap::new();
        }

        client
            .get_result(tweet_ids, safety_level, for_user_id, context)
            .await
    }"#

timeline_item hydrate r#"async fn hydrate(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let context = query.get_viewer();
        let user_id = query.user_id;
        // Fully migrated to Rust VF. Old VF available in the event of production issues.
        let client = if query.params.get(EnableXaiVfClient) {
            &self.xai_vf_client
        } else {
            &self.strato_vf_client
        };

        let mut in_network_ids: Vec<u64> = Vec::new();
        let mut oon_ids: Vec<u64> = Vec::new();

        for candidate in candidates.iter() {
            if candidate.in_network.unwrap_or(false) {
                in_network_ids.push(candidate.tweet_id);
            } else {
                oon_ids.push(candidate.tweet_id);
            }
            for &ancestor_id in &candidate.ancestors {
                oon_ids.push(ancestor_id);
            }
            if let Some(quoted_id) = candidate.quoted_tweet_id {
                oon_ids.push(quoted_id);
            }
            if let Some(retweeted_id) = candidate.retweeted_tweet_id {
                in_network_ids.push(retweeted_id);
            }
        }

        in_network_ids.sort_unstable();
        in_network_ids.dedup();
        oon_ids.sort_unstable();
        oon_ids.dedup();

        let in_network_future = Self::fetch_vf_results(
            client,
            in_network_ids,
            TimelineHome,
            user_id,
            context.clone(),
        );

        let oon_future = Self::fetch_vf_results(
            client,
            oon_ids,
            TimelineHomeRecommendations,
            user_id,
            context,
        );

        let (in_network_result, oon_result) = join(in_network_future, oon_future).await;
        let mut all_results = oon_result;
        all_results.extend(in_network_result);

        let mut hydrated_candidates = Vec::with_capacity(candidates.len());
        for candidate in candidates {
            let primary_result = all_results.get(&candidate.tweet_id);
            let (visibility_action, visibility_reason) = visibility_fields(primary_result);

            let drop_ancillary = should_drop_ancillary(candidate, &all_results);

            let hydrated = match primary_result {
                Some(Err(err)) => Err(err.to_string()),
                _ => Ok(PostCandidate {
                    visibility_action,
                    visibility_reason,
                    drop_ancillary_posts: Some(drop_ancillary),
                    ..Default::default()
                }),
            };
            hydrated_candidates.push(hydrated);
        }
        hydrated_candidates
    }"#

timeline_item update r#"fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.visibility_action = hydrated.visibility_action;
        candidate.visibility_reason = hydrated.visibility_reason;
        candidate.drop_ancillary_posts = hydrated.drop_ancillary_posts;
    }"#

timeline_item shouldDropAncillary r#"fn should_drop_ancillary(
    candidate: &PostCandidate,
    vf_results: &HashMap<u64, Result<TweetVisibility>>,
) -> bool {
    for &ancestor_id in &candidate.ancestors {
        if candidate.tombstone_ancestor_ids.contains(&ancestor_id) {
            continue;
        }
        if let Some(Ok(visibility)) = vf_results.get(&ancestor_id)
            && should_drop_action(&visibility.action)
        {
            return true;
        }
    }

    if let Some(quoted_id) = candidate.quoted_tweet_id
        && let Some(Ok(visibility)) = vf_results.get(&quoted_id)
        && should_drop_action(&visibility.action)
    {
        return true;
    }

    if let Some(retweeted_id) = candidate.retweeted_tweet_id
        && let Some(Ok(visibility)) = vf_results.get(&retweeted_id)
        && should_drop_action(&visibility.action)
    {
        return true;
    }

    false
}"#

timeline_item visibilityFields r#"fn visibility_fields(
    result: Option<&Result<TweetVisibility>>,
) -> (Option<Action>, Option<FilteredReason>) {
    match result {
        Some(Ok(visibility)) => (
            Some(visibility.action.clone()),
            visibility.to_visibility_reason(),
        ),
        _ => (None, None),
    }
}"#

/-! ### `home-mixer/candidate_hydrators/vf_following_candidate_hydrator.rs` -/

timeline_item followingFetch r#"async fn fetch(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Result<Vec<Option<Visibility>>, String> {
        let context = query.get_viewer();
        let client = if query.params.get(EnableXaiVfClient) {
            &self.xai_vf_client
        } else {
            &self.strato_vf_client
        };

        let mut post_ids: Vec<u64> = Vec::new();
        for candidate in candidates {
            post_ids.push(candidate.tweet_id);
            post_ids.extend(candidate.ancestors.iter().copied());
            if let Some(quoted_post_id) = candidate.quoted_tweet_id {
                post_ids.push(quoted_post_id);
            }
            if let Some(reposted_post_id) = candidate.retweeted_tweet_id {
                post_ids.push(reposted_post_id);
            }
        }
        post_ids.sort_unstable();
        post_ids.dedup();

        let all_results: HashMap<u64, Result<TweetVisibility>> = if post_ids.is_empty() {
            HashMap::new()
        } else {
            client
                .get_result(post_ids, TimelineHome, query.user_id, context)
                .await
        };

        Ok(candidates
            .iter()
            .map(|candidate| {
                let primary_result = all_results.get(&candidate.tweet_id);
                if let Some(Err(_)) = primary_result {
                    return None;
                }
                let (action, reason) = visibility_fields(primary_result);
                Some(Visibility {
                    action,
                    reason,
                    drop_ancillary_posts: should_drop_ancillary(candidate, &all_results),
                })
            })
            .collect())
    }"#

timeline_item followingApply r#"fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        visibility: Vec<Option<Visibility>>,
    ) {
        for (candidate, visibility) in candidates.iter_mut().zip(visibility) {
            if let Some(visibility) = visibility {
                candidate.visibility_action = visibility.action;
                candidate.visibility_reason = visibility.reason;
                candidate.drop_ancillary_posts = Some(visibility.drop_ancillary_posts);
            }
        }
    }"#

/-! ### `home-mixer/filters/vf_filter.rs` -/

timeline_item shouldDropAction r#"fn should_drop_action(action: &Action) -> bool {
    match action {
        Action::Allow | Action::Interstitial | Action::Avoid | Action::Downrank => false,
        Action::Drop(_) | Action::Tombstone | Action::NotEvaluated => true,
    }
}"#

/-! ### The constants of each file, in order of definition -/

def conditions : List Bridge.Rs := [hasNsfwMediaLabel, isNsfwFlagged, hasNsfwTextOrCardLabel,
  isNsfwAdmin, isNsfwUser]

def authorRules : List Bridge.Rs := [suspendedAuthorDrop, deactivatedAuthorDrop,
  erasedAuthorDropInactive, offboardedAuthorDropInactive, protectedAuthorDrop,
  viewerBlocksAuthorDrop, viewerMutesAuthorDrop, viewerMutesRetweetsDropUnspecified,
  nsfwUserAuthorDropNsfwMedia, nsfwAdminAuthorDropNsfwMedia,
  nsfwHighRecallUserLabelDropUnspecified, nsfwHighPrecisionUserLabelDropUnspecified,
  nsfwAvatarImageUserLabelDropUnspecified, nsfwBannerImageUserLabelDropUnspecified,
  nsfwNearPerfectUserLabelDropUnspecified, spamHighRecallUserLabelDropUnspecified,
  compromisedUserLabelDropUnspecified, readOnlyUserLabelDropUnspecified,
  impersonationHighPrecisionUserLabelDropUnspecified, abusiveHighRecallUserLabelDropUnspecified,
  doNotAmplifyUserLabelDropUnspecified]

def tweetRules : List Bridge.Rs := [nsfwHighPrecisionChangedAt, pdnaDropSafetyResult,
  bounceDropBounced, spamDropUndesirable, forEmergencyUseOnlyDropUnspecified,
  fosnrHatefulConductDropUndesirable, fosnrViolentSpeechDropUndesirable,
  fosnrAbuseDropUndesirable, fosnrCivicIntegrityDropUndesirable, fosnrAbuseInsultsDropUndesirable,
  nullcastedTweetDrop, staleTweetDropUnspecified, legalTakedownDropUnspecified,
  localLawsTakedownDropUnspecified, regulatedGoodsGamblingDropLocalLawsWithheld,
  sensitiveViewerLoggedOutDropMediaLabel, sensitiveViewerLoggedOutDropNsfwFlag,
  sensitiveViewerLoggedOutDropTextOrCardLabel, sensitiveViewerUnderageDropMediaLabel,
  sensitiveViewerUnderageDropNsfwFlag, sensitiveViewerUnderageDropTextOrCardLabel,
  sensitiveViewerNoStatedAgeDropMediaLabel, sensitiveViewerNoStatedAgeDropNsfwFlag,
  sensitiveViewerNoStatedAgeDropTextOrCardLabel, exclusiveTweetDropLoggedOut,
  exclusiveTweetDropRetweet, exclusiveTweetDropNonSuperFollower,
  trustedFriendsTweetDropUnspecified, nsfwHighPrecisionBlurNudity, nsfwHighPrecisionBlurSensitive,
  nsfwHighPrecisionDropNsfwMedia, goreAndViolenceHighPrecisionBlur,
  goreAndViolenceHighPrecisionDropNsfwMedia, nsfwCardImageBlurSensitive,
  nsfwCardImageDropNsfwMedia, nsfwAdminBlurSensitive, nsfwUserBlurSensitiveUser,
  dmcaMediaDropUnspecified, geoRestrictedMediaDropUnspecified, nsfwUserTweetFlagDropNsfwMedia,
  nsfwAdminTweetFlagDropNsfwMedia, nsfwHighRecallDropNsfwMedia, doNotAmplifyDropUndesirable,
  maliciousUrlDropUndesirable, spamHighRecallDropUndesirable, brazilElectionLegalDropUndesirable]

def levelRules : List Bridge.Rs := [authorStateDrops, viewerBlocksOrMutesAuthorDrops,
  oonAuthorLabelDrops, homeCoreDrops, fosnrDrops, takedownDrops, ageGatingDrops,
  exclusiveContentDrops, homeBlurs, oonPostDrops, timelineHome, timelineHomeRecommendations]

end TimelineProof.Src
