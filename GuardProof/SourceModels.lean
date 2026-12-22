import GuardProof.Syntax

/-!
The upstream text behind the guards of the visibility rules, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122. Each item is a byte-for-byte copy without its attributes
and its visibility. The string in front of a text is the type of the `impl` that holds it.
`checks/VisibilityGuards.py` compares every text and every `impl` with upstream.
-/
namespace GuardProof.Src

/-! ### `visibility-filtering/hydration/hydrator.rs` -/

guard_item enumHydrator "" r#"enum Hydrator {
    PureCore,
    Tweet,
    ConversationControl,
    TweetSafetyLabels,
    ViewerAccount,
    ViewerExtendedProfile,
    ViewerSafety,
    ViewerLabels,
    AuthorSafety,
    AuthorLabels,
    Blocks,
    Mutes,
    Follows,
    MuteRetweets,
    BlockedByAuthor,
    BlockedByReplyRoot,
    SuperFollowsExclusive,
    RootFollowsViewer,
    RootFollowsViewerSecondDegree,
    SuperFollowsRoot,
    ViewerFollowsRoot,
    BlockedByConversationRoot,
    ConversationRootPost,
    BlockedByConversationRootPost,
    ViewerCountry,
    CommunityModeration,
    CommunityModerator,
    CommunityViewerRemoved,
    ArticleLifecycle,
    ArticleMedia,
    TrustedFriends,
    OutsideNarrowcastPlace,
    QuotedTweet,
    AuthorBlocksOuterAuthor,
    OuterAuthorFollowsAuthor,
    ReactedToPostSafetyLabels,
    ReactedToAuthorSafety,
    ViewerNotificationFilters,
    ViewerMutedKeywords,
    AuthorProfile,
    AuthorFollowsViewer,
    AuthorConfirmedEmail,
    AuthorVerifiedPhone,
    TweetState,
}"#

guard_item hydratorsEmpty "Hydrators" r#"const fn empty() -> Self {
        Self(0)
    }"#

guard_item hydratorsOf "Hydrators" r#"const fn of(hydrator: Hydrator) -> Self {
        Self(1 << hydrator as u8)
    }"#

guard_item hydratorsWith "Hydrators" r#"const fn with(self, hydrator: Hydrator) -> Self {
        self.union(Self::of(hydrator))
    }"#

guard_item hydratorsUnion "Hydrators" r#"const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }"#

guard_item hydratorsContains "Hydrators" r#"const fn contains(self, hydrator: Hydrator) -> bool {
        self.0 & Self::of(hydrator).0 != 0
    }"#

guard_item hydratorsIntersection "Hydrators" r#"const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }"#

guard_item hydratorsIsEmpty "Hydrators" r#"const fn is_empty(self) -> bool {
        self.0 == 0
    }"#

guard_item hydratorsBlockedByConversationRootAuthor "Hydrators" r#"const BLOCKED_BY_CONVERSATION_ROOT_AUTHOR: Self =
        Self::of(Hydrator::BlockedByReplyRoot)
            .with(Hydrator::BlockedByConversationRoot)
            .with(Hydrator::BlockedByConversationRootPost);"#

/-! ### `visibility-filtering/models/mod.rs` -/

guard_item edgeSetContains "EdgeSet" r#"fn contains(self, node: Hydrator) -> bool {
        self.0.contains(node)
    }"#

guard_item tweetTimestampMs "" r#"fn tweet_timestamp_ms(tweet_id: u64) -> u64 {
    const SNOWFLAKE_EPOCH_MS: u64 = 1288834974657;
    const SNOWFLAKE_TIMESTAMP_SHIFT: u32 = 22;
    (tweet_id >> SNOWFLAKE_TIMESTAMP_SHIFT) + SNOWFLAKE_EPOCH_MS
}"#

/-! ### `visibility-filtering/models/author.rs` -/

guard_item enumAuthorLabel "" r#"enum AuthorLabel {
    NsfwHighRecall,
    NsfwHighPrecision,
    NsfwNearPerfect,
    NsfwAvatarImage,
    NsfwBannerImage,
    SpamHighRecall,
    AbusiveHighRecall,
    Compromised,
    ReadOnly,
    ImpersonationHighPrecision,
    DoNotAmplify,
    NotGraduated,
    AgathaSpamTopUser,
    EngagementSpammer,
    BlinkWorst,
    DownrankSpamReply,
    SearchBlacklist,
    NsfwText,
    EgregiousNsfw,
    SpammyUserModelHighPrecision,
    DelayedRemediation,
}"#

guard_item authorLabelSetHasLabel "AuthorLabelSet" r#"fn has_label(self, label: AuthorLabel) -> bool {
        self.0 & (1 << label as u8) != 0
    }"#

guard_item authorLabelSetIsEmpty "AuthorLabelSet" r#"fn is_empty(self) -> bool {
        self.0 == 0
    }"#

/-! ### `visibility-filtering/models/safety_labels.rs` -/

guard_item labelSetSlot "LabelSet" r#"fn slot(label: SafetyLabelType) -> Option<(usize, u64)> {
        let raw = u32::try_from(label.0).ok()?;
        let word = usize::try_from(raw / 64).ok()?;
        (word < 4).then(|| (word, 1u64 << (raw % 64)))
    }"#

guard_item labelSetContains "LabelSet" r#"fn contains(&self, label: SafetyLabelType) -> bool {
        if let Some((word, bit)) = Self::slot(label) {
            self.words.get(word).is_some_and(|w| w & bit != 0)
        } else {
            self.overflow.contains(&label)
        }
    }"#

guard_item labelSetIsEmpty "LabelSet" r#"fn is_empty(&self) -> bool {
        (self.words[0] | self.words[1] | self.words[2] | self.words[3]) == 0
            && self.overflow.is_empty()
    }"#

guard_item safetyLabelMapIsEmpty "SafetyLabelMap" r#"fn is_empty(&self) -> bool {
        self.types.is_empty()
    }"#

guard_item safetyLabelMapHasLabel "SafetyLabelMap" r#"fn has_label(&self, label_type: SafetyLabelType) -> bool {
        self.types.contains(label_type)
    }"#

/-! ### `visibility-filtering/models/region.rs` -/

guard_item regions "" r#"const REGIONS: &[(&str, &[&str])] = &[
    (
        "AFR",
        &[
            "AO", "BF", "BI", "BJ", "BW", "CD", "CF", "CG", "CI", "CM", "CV", "DJ", "DZ", "EG",
            "EH", "ER", "ET", "GA", "GH", "GM", "GN", "GQ", "GW", "IO", "KE", "KM", "LR", "LS",
            "LY", "MA", "MG", "ML", "MR", "MU", "MW", "MZ", "NA", "NE", "NG", "RE", "RW", "SC",
            "SD", "SH", "SL", "SN", "SO", "SS", "ST", "SZ", "TD", "TG", "TN", "TZ", "UG", "YT",
            "ZA", "ZM", "ZW",
        ],
    ),
    (
        "AUS",
        &[
            "AQ", "AS", "AU", "BV", "CC", "CK", "CX", "FJ", "FM", "GS", "GU", "HM", "KI", "MH",
            "MP", "NC", "NF", "NR", "NU", "NZ", "PF", "PG", "PN", "PW", "SB", "TF", "TK", "TO",
            "TV", "UM", "VU", "WF", "WS",
        ],
    ),
    ("CAS", &["AF", "KG", "KZ", "TJ", "TM", "UZ"]),
    ("EAS", &["CN", "HK", "JP", "KP", "KR", "MN", "MO", "TW"]),
    (
        "EUR",
        &[
            "AD", "AL", "AT", "AX", "BA", "BE", "BG", "BY", "CH", "CZ", "DE", "DK", "EE", "ES",
            "FI", "FO", "FR", "GB", "GG", "GI", "GL", "GR", "HR", "HU", "IE", "IM", "IS", "IT",
            "JE", "KV", "LI", "LT", "LU", "LV", "MC", "MD", "ME", "MK", "MT", "NL", "NO", "PL",
            "PT", "RO", "RS", "RU", "SE", "SI", "SJ", "SK", "SM", "UA", "VA", "XK",
        ],
    ),
    (
        "NAM",
        &[
            "AG", "AI", "AW", "BB", "BL", "BM", "BQ", "BS", "BZ", "CA", "CR", "CU", "CW", "DM",
            "DO", "GD", "GP", "GT", "HN", "HT", "JM", "KN", "KY", "LC", "MF", "MQ", "MS", "MX",
            "NI", "PA", "PM", "PR", "SV", "SX", "TC", "TT", "US", "VC", "VG", "VI",
        ],
    ),
    (
        "SAM",
        &[
            "AR", "BO", "BR", "CL", "CO", "EC", "FK", "GF", "GY", "PE", "PY", "SR", "UY", "VE",
        ],
    ),
    ("SAS", &["BD", "BT", "IN", "LK", "MV", "NP", "PK"]),
    (
        "SEA",
        &[
            "BN", "ID", "KH", "LA", "MM", "MY", "PH", "SG", "TH", "TL", "VN",
        ],
    ),
    (
        "WES",
        &[
            "AE", "AM", "AZ", "BH", "CY", "GE", "IL", "IQ", "IR", "JO", "KW", "LB", "OM", "PS",
            "QA", "SA", "SY", "TR", "YE",
        ],
    ),
];"#

guard_item allowsCountry "" r#"fn allows_country(allowed_codes: &[String], country: &str) -> bool {
    allowed_codes.iter().any(|code| {
        match REGIONS
            .iter()
            .find(|(region, _)| region.eq_ignore_ascii_case(code))
        {
            Some((_, countries)) => countries.iter().any(|c| c.eq_ignore_ascii_case(country)),
            None => code.eq_ignore_ascii_case(country),
        }
    })
}"#

/-! ### `visibility-filtering/models/tweet.rs` -/

guard_item worldwideCountryCode "" r#"const WORLDWIDE_COUNTRY_CODE: &str = "xx";"#

guard_item worldwideCopyrightCountryCode "" r#"const WORLDWIDE_COPYRIGHT_COUNTRY_CODE: &str = "xy";"#

guard_item isWorldwideCode "" r#"fn is_worldwide_code(country_code: &str) -> bool {
    country_code.eq_ignore_ascii_case(WORLDWIDE_COUNTRY_CODE)
        || country_code.eq_ignore_ascii_case(WORLDWIDE_COPYRIGHT_COUNTRY_CODE)
}"#

guard_item legalTakedownCountry "" r#"fn legal_takedown_country(reason: &TakedownReason) -> Option<&str> {
    match reason {
        TakedownReason::LegalRequest { country_code }
            if country_code.eq_ignore_ascii_case(WORLDWIDE_COPYRIGHT_COUNTRY_CODE) =>
        {
            None
        }
        TakedownReason::LegalRequest { country_code }
        | TakedownReason::UnspecifiedReason { country_code } => Some(country_code),
        TakedownReason::Dmca => Some(WORLDWIDE_COPYRIGHT_COUNTRY_CODE),
        TakedownReason::BystanderReport { .. }
        | TakedownReason::HatefulImagery
        | TakedownReason::SensitiveImagery
        | TakedownReason::Unknown => None,
    }
}"#

guard_item localLawsTakedownCountry "" r#"fn local_laws_takedown_country(reason: &TakedownReason) -> Option<&str> {
    match reason {
        TakedownReason::BystanderReport { country_code } if !is_worldwide_code(country_code) => {
            Some(country_code)
        }
        TakedownReason::BystanderReport { .. }
        | TakedownReason::LegalRequest { .. }
        | TakedownReason::UnspecifiedReason { .. }
        | TakedownReason::Dmca
        | TakedownReason::HatefulImagery
        | TakedownReason::SensitiveImagery
        | TakedownReason::Unknown => None,
    }
}"#

guard_item tweetFeaturesHasMedia "TweetFeatures" r#"fn has_media(&self) -> bool {
        self.media.has_media
    }"#

guard_item tweetFeaturesHasDmcaMedia "TweetFeatures" r#"fn has_dmca_media(&self) -> bool {
        self.media.has_dmca_media
    }"#

guard_item tweetFeaturesIsSupersededEdit "TweetFeatures" r#"fn is_superseded_edit(&self, tweet_id: u64) -> bool {
        self.latest_edit_tweet_id
            .is_some_and(|latest| latest > tweet_id)
    }"#

guard_item tweetFeaturesLegalTakedownIn "TweetFeatures" r#"fn legal_takedown_in(&self, request_country: Option<&str>) -> bool {
        self.takedown_in(request_country, legal_takedown_country)
    }"#

guard_item tweetFeaturesLocalLawsTakedownIn "TweetFeatures" r#"fn local_laws_takedown_in(&self, request_country: Option<&str>) -> bool {
        self.takedown_in(request_country, local_laws_takedown_country)
    }"#

guard_item tweetFeaturesTakedownIn "TweetFeatures" r#"fn takedown_in(
        &self,
        request_country: Option<&str>,
        extractor: fn(&TakedownReason) -> Option<&str>,
    ) -> bool {
        self.takedown_reasons.iter().filter_map(extractor).any(|c| {
            is_worldwide_code(c) || request_country.is_some_and(|v| c.eq_ignore_ascii_case(v))
        })
    }"#

guard_item tweetFeaturesMediaRestrictedIn "TweetFeatures" r#"fn media_restricted_in(&self, request_country: Option<&str>) -> bool {
        let country = request_country.unwrap_or(WORLDWIDE_COUNTRY_CODE);
        let allow = &self.media.geo_allow_list;
        let deny = &self.media.geo_deny_list;
        (!allow.is_empty() && !allow.iter().any(|c| c.eq_ignore_ascii_case(country)))
            || deny.iter().any(|c| c.eq_ignore_ascii_case(country))
    }"#

/-! ### `visibility-filtering/models/viewer.rs` -/

guard_item adultAgeYears "" r#"const ADULT_AGE_YEARS: i32 = 18;"#

guard_item enumViewerAge "" r#"enum ViewerAge {
    Known(i32),
    NotStated,
    #[default]
    Unknown,
}"#

guard_item enumVerifyBlurSupport "" r#"enum VerifyBlurSupport {
    #[default]
    Unsupported,
    IosNeedsUpdate,
    AndroidNeedsUpdate,
    Supported,
}"#

guard_item enumClientSwitch "" r#"enum ClientSwitch {
    ModernBlur,
    StaleTweetLimits,
    CommunityViewerRemovedLimits,
    GoreBlurIgnoresSettings,
    FosnrRules,
    FosnrFallbackDrops,
}"#

guard_item enumRuleSwitch "" r#"enum RuleSwitch {
    #[cfg(test)]
    TestOn,
    RegulatedGoodsGambling,
}"#

guard_item viewerUserId "Viewer" r#"fn user_id(&self) -> Option<u64> {
        match self {
            Viewer::LoggedIn { id, .. } => Some(*id),
            Viewer::LoggedOut => None,
        }
    }"#

guard_item requestFactsRequestCountry "RequestFacts" r#"fn request_country(&self) -> Option<&str> {
        self.request_country.as_deref()
    }"#

guard_item requestFactsClientCapability "RequestFacts" r#"fn client_capability(&self) -> ClientCapability {
        self.client_capability
    }"#

guard_item requestFactsRuleSwitches "RequestFacts" r#"fn rule_switches(&self) -> RuleSwitchSet {
        self.rule_switches
    }"#

guard_item requestFactsSearch "RequestFacts" r#"fn search(&self) -> SearchContext {
        self.search.unwrap_or_default()
    }"#

guard_item viewerProfileIsUnderage "ViewerProfile" r#"fn is_underage(&self) -> bool {
        matches!(self.viewer_age, ViewerAge::Known(age) if age < ADULT_AGE_YEARS)
    }"#

guard_item viewerProfileHasNoStatedAge "ViewerProfile" r#"fn has_no_stated_age(&self) -> bool {
        self.viewer_age == ViewerAge::NotStated
    }"#

guard_item clientSwitchBit "ClientSwitch" r#"const fn bit(self) -> u32 {
        1 << self as u8
    }"#

guard_item clientSwitchSetContains "ClientSwitchSet" r#"const fn contains(self, switch: ClientSwitch) -> bool {
        self.0 & switch.bit() != 0
    }"#

guard_item clientCapabilityHas "ClientCapability" r#"const fn has(self, switch: ClientSwitch) -> bool {
        self.switches_on.contains(switch)
    }"#

guard_item ruleSwitchBit "RuleSwitch" r#"const fn bit(self) -> u32 {
        1 << self as u8
    }"#

guard_item ruleSwitchSetContains "RuleSwitchSet" r#"const fn contains(self, switch: RuleSwitch) -> bool {
        self.0 & switch.bit() != 0
    }"#

/-! ### `visibility-filtering/params.rs` -/

guard_item enumCountryList "" r#"enum CountryList {
    NsfwGating,
    AgeVerification,
    Tombstone,
    LocalRegulations,
}"#

guard_item countryListSetContains "CountryListSet" r#"const fn contains(self, list: CountryList) -> bool {
        self.0 & (1 << list as u8) != 0
    }"#

/-! ### `visibility-filtering-client/search.rs` -/

guard_item searchPreferencesDefault "SearchPreferences" r#"fn default() -> Self {
        Self {
            safe_search: true,
            hide_blocked_and_muted: true,
        }
    }"#

end GuardProof.Src
