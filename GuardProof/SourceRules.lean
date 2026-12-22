import GuardProof.Syntax

/-!
The upstream text behind the guards of the visibility rules, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122. Each item is a byte-for-byte copy without its attributes
and its visibility. The string in front of a text is the type of the `impl` that holds it.
`checks/VisibilityGuards.py` compares every text and every `impl` with upstream.
-/
namespace GuardProof.Src

/-! ### `visibility-filtering/rules/action_kind.rs` -/

guard_item enumActionKind "" r#"enum ActionKind {
    Appealable,
    Drop,
    Tombstone,
    LabelInterstitial,
    MediaRestriction,
    SoftIntervention,
    LimitedEngagement,
}"#

/-! ### `visibility-filtering/rules/context.rs` -/

guard_item ruleContextForPost "RuleContext" r#"fn for_post(
        viewer: &'a ViewerFeatures,
        candidate: &'a PostCandidate,
        placement: Placement,
        countries: ViewerCountryMatch,
    ) -> Self {
        Self {
            viewer,
            author: &candidate.author,
            edges: candidate.edges,
            quote: None,
            post: Some(&candidate.post),
            failed: candidate.failed,
            placement,
            countries,
            #[cfg(test)]
            hydrated: Hydrators::all(),
            #[cfg(test)]
            allowed: Hydrators::all(),
        }
    }"#

guard_item ruleContextForPostAuthor "RuleContext" r#"fn for_post_author(
        viewer: &'a ViewerFeatures,
        candidate: &'a PostCandidate,
        user_reads: Hydrators,
        placement: Placement,
        countries: ViewerCountryMatch,
    ) -> Self {
        Self {
            viewer,
            author: &candidate.author,
            edges: candidate.edges,
            quote: None,
            post: None,
            failed: candidate.failed.intersection(user_reads),
            placement,
            countries,
            #[cfg(test)]
            hydrated: Hydrators::all(),
            #[cfg(test)]
            allowed: Hydrators::all(),
        }
    }"#

guard_item ruleContextNarrow "RuleContext" r#"fn narrow(&self, required: Hydrators) -> Self {
        #[cfg(test)]
        {
            let missing = required.difference(self.hydrated);
            if let Some(hydrator) = missing.iter().next() {
                panic!("a rule reads {hydrator:?}, which its policy does not derive");
            }
        }
        #[cfg(not(test))]
        let _ = required;
        Self {
            #[cfg(test)]
            allowed: required,
            ..*self
        }
    }"#

guard_item ruleContextCheck "RuleContext" r#"fn check(&self, required: Hydrators) -> &Self {
        #[cfg(test)]
        {
            let missing = required.difference(self.allowed);
            if let Some(hydrator) = missing.iter().next() {
                panic!("a leaf read {hydrator:?} without declaring it in requirements()");
            }
        }
        #[cfg(not(test))]
        let _ = required;
        self
    }"#

guard_item ruleContextFailed "RuleContext" r#"fn failed(&self) -> Hydrators {
        self.failed
    }"#

guard_item ruleContextRequestFacts "RuleContext" r#"fn request_facts(&self) -> &'a RequestFacts {
        &self.viewer.facts
    }"#

guard_item ruleContextViewerId "RuleContext" r#"fn viewer_id(&self) -> Option<u64> {
        self.viewer.viewer.user_id()
    }"#

guard_item ruleContextRequestCountry "RuleContext" r#"fn request_country(&self) -> Option<&'a str> {
        self.request_facts().request_country()
    }"#

guard_item ruleContextClientCapability "RuleContext" r#"fn client_capability(&self) -> ClientCapability {
        self.request_facts().client_capability()
    }"#

guard_item ruleContextRuleSwitches "RuleContext" r#"fn rule_switches(&self) -> RuleSwitchSet {
        self.request_facts().rule_switches()
    }"#

guard_item ruleContextSearch "RuleContext" r#"fn search(&self) -> SearchContext {
        self.request_facts().search()
    }"#

guard_item ruleContextPlacement "RuleContext" r#"fn placement(&self) -> Placement {
        self.placement
    }"#

guard_item ruleContextRequestCountryIn "RuleContext" r#"fn request_country_in(&self, list: CountryList) -> bool {
        self.countries.request.contains(list)
    }"#

guard_item ruleContextAccountOrRequestCountryIn "RuleContext" r#"fn account_or_request_country_in(&self, list: CountryList) -> bool {
        self.check(Hydrators::of(Hydrator::ViewerAccount))
            .countries
            .account_or_request
            .contains(list)
    }"#

guard_item ruleContextAuthorId "RuleContext" r#"fn author_id(&self) -> u64 {
        self.author.id
    }"#

guard_item ruleContextQuote "RuleContext" r#"fn quote(&self) -> Option<Quote> {
        self.quote
    }"#

guard_item ruleContextTweetId "RuleContext" r#"fn tweet_id(&self) -> Option<u64> {
        self.post.map(|post| post.tweet_id)
    }"#

guard_item ruleContextAuthor "RuleContext" r#"fn author(&self, node: Hydrator) -> &'a UserEntity {
        self.check(Hydrators::of(node)).author
    }"#

guard_item ruleContextViewer "RuleContext" r#"fn viewer(&self, node: Hydrator) -> &'a Viewer {
        &self.check(Hydrators::of(node)).viewer.viewer
    }"#

guard_item ruleContextViewerProfile "RuleContext" r#"fn viewer_profile(&self, node: Hydrator) -> Option<&'a ViewerProfile> {
        match self.viewer(node) {
            Viewer::LoggedIn { profile, .. } => Some(profile),
            Viewer::LoggedOut => None,
        }
    }"#

guard_item ruleContextPost "RuleContext" r#"fn post(&self, node: Hydrator) -> Option<&'a PostEntity> {
        self.post_for(Hydrators::of(node))
    }"#

guard_item ruleContextPostFor "RuleContext" r#"fn post_for(&self, nodes: Hydrators) -> Option<&'a PostEntity> {
        self.check(nodes).post
    }"#

guard_item ruleContextAuthorRaw "RuleContext" r#"fn author_raw(&self) -> &'a UserEntity {
        self.author
    }"#

guard_item ruleContextPostRaw "RuleContext" r#"fn post_raw(&self) -> Option<&'a PostEntity> {
        self.post
    }"#

guard_item ruleContextEdgesRaw "RuleContext" r#"fn edges_raw(&self) -> EdgeSet {
        self.edges
    }"#

guard_item ruleContextEdge "RuleContext" r#"fn edge(&self, node: Hydrator) -> bool {
        debug_assert!(node.is_viewer_edge(), "{node:?} is not a viewer edge node");
        self.check(Hydrators::of(node)).edges.contains(node)
    }"#

guard_item ruleContextPairEdge "RuleContext" r#"fn pair_edge(&self, node: Hydrator) -> bool {
        self.check(Hydrators::of(node))
            .quote
            .is_some_and(|quote| quote.pair_edges.contains(node))
    }"#

/-! ### `visibility-filtering/rules/rule_spec.rs` -/

guard_item enumActionSpec "" r#"enum ActionSpec {
    Drop(DropAs),
    Tombstone(TombstoneReason),
    MediaRestriction(MediaRestriction),
    SoftIntervention(FosnrNotice),
    LimitedEngagement(LimitedEngagementReason),
        Appealable(&'static [FosnrNotice]),
    LabelInterstitial(LabelInterstitialSpec),
}"#

guard_item actionSpecRequirements "ActionSpec" r#"const fn requirements(&self) -> Hydrators {
        match self {
            Self::SoftIntervention(_) | Self::Appealable(_) | Self::LabelInterstitial(_) => {
                Hydrators::of(Hydrator::TweetSafetyLabels)
            }
            Self::Drop(_)
            | Self::Tombstone(_)
            | Self::MediaRestriction(_)
            | Self::LimitedEngagement(_) => Hydrators::empty(),
        }
    }"#

guard_item actionSpecKind "ActionSpec" r#"const fn kind(&self) -> ActionKind {
        match self {
            Self::Appealable(_) => ActionKind::Appealable,
            Self::Drop(_) => ActionKind::Drop,
            Self::Tombstone(_) => ActionKind::Tombstone,
            Self::LabelInterstitial(_) => ActionKind::LabelInterstitial,
            Self::MediaRestriction(_) => ActionKind::MediaRestriction,
            Self::SoftIntervention(_) => ActionKind::SoftIntervention,
            Self::LimitedEngagement(_) => ActionKind::LimitedEngagement,
        }
    }"#

guard_item enumTruth "" r#"enum Truth {
    True,
    False,
    Unknown { default: bool, failed: Hydrators },
}"#

guard_item truthResolvesTrue "Truth" r#"fn resolves_true(self) -> bool {
        matches!(self, Truth::True | Truth::Unknown { default: true, .. })
    }"#

guard_item truthAnd "Truth" r#"fn and(self, other: Self) -> Self {
        match (self, other) {
            (Truth::False, _) | (_, Truth::False) => Truth::False,
            (Truth::True, other) | (other, Truth::True) => other,
            (
                Truth::Unknown {
                    default: a,
                    failed: x,
                },
                Truth::Unknown {
                    default: b,
                    failed: y,
                },
            ) => Truth::Unknown {
                default: a && b,
                failed: x.union(y),
            },
        }
    }"#

guard_item truthOr "Truth" r#"fn or(self, other: Self) -> Self {
        match (self, other) {
            (Truth::True, _) | (_, Truth::True) => Truth::True,
            (Truth::False, other) | (other, Truth::False) => other,
            (
                Truth::Unknown {
                    default: a,
                    failed: x,
                },
                Truth::Unknown {
                    default: b,
                    failed: y,
                },
            ) => Truth::Unknown {
                default: a || b,
                failed: x.union(y),
            },
        }
    }"#

guard_item truthNot "Truth" r#"fn not(self) -> Self {
        match self {
            Truth::True => Truth::False,
            Truth::False => Truth::True,
            Truth::Unknown { default, failed } => Truth::Unknown {
                default: !default,
                failed,
            },
        }
    }"#

/-! ### `visibility-filtering/rules/rule_spec/rule.rs` -/

guard_item enumRuleCond "" r#"enum RuleCond {
    Leaf(Predicate),
    All(&'static [RuleCond]),
    Any(&'static [RuleCond]),
    Not(&'static RuleCond),
    Named(&'static NamedCond),
}"#

guard_item enumAudience "" r#"enum Audience {
    Everyone,
    NonAuthors,
    NonFollowers,
    OnlyAuthor,
}"#

guard_item nonAuthors "" r#"const NON_AUTHORS: RuleCond = RuleCond::Not(&ViewerIsAuthor.leaf());"#

guard_item nonFollowers "" r#"const NON_FOLLOWERS: RuleCond = all![!ViewerIsAuthor, !ViewerFollowsAuthor];"#

guard_item audienceCondition "Audience" r#"const fn condition(self) -> RuleCond {
        match self {
            Self::Everyone => all![],
            Self::NonAuthors => NON_AUTHORS,
            Self::NonFollowers => NON_FOLLOWERS,
            Self::OnlyAuthor => ViewerIsAuthor.leaf(),
        }
    }"#

guard_item ruleRequirements "Rule" r#"fn requirements(&self) -> Hydrators {
        let mut leaves = Vec::new();
        self.leaves(&mut leaves);
        leaves
            .into_iter()
            .fold(self.action.requirements(), |hydrators, leaf| {
                hydrators.union(leaf.requirements())
            })
    }"#

guard_item ruleLeaves "Rule" r#"fn leaves(&self, leaves: &mut Vec<Predicate>) {
        self.audience.condition().leaves(leaves);
        self.when.leaves(leaves);
    }"#

guard_item ruleCondLeaf "RuleCond" r#"const fn leaf(self) -> Self {
        self
    }"#

guard_item ruleCondLeaves "RuleCond" r#"fn leaves(self, leaves: &mut Vec<Predicate>) {
        match self {
            Self::Leaf(leaf) => leaves.push(leaf),
            Self::All(children) | Self::Any(children) => {
                for child in children {
                    child.leaves(leaves);
                }
            }
            Self::Not(child) => child.leaves(leaves),
            Self::Named(named) => named.condition.leaves(leaves),
        }
    }"#

/-! ### `visibility-filtering/rules/rule_spec/predicates.rs` -/

guard_item enumPredicate "" r#"enum Predicate {
    User(UserLeaf),
    Post(PostLeaf),
}"#

guard_item enumUserLeaf "" r#"enum UserLeaf {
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

guard_item enumPostLeaf "" r#"enum PostLeaf {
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

guard_item userLeafLeaf "UserLeaf" r#"const fn leaf(self) -> RuleCond {
        RuleCond::Leaf(Predicate::User(self))
    }"#

guard_item userLeafRequirements "UserLeaf" r#"const fn requirements(self) -> Hydrators {
        use Hydrator as H;
        match self {
            Self::ViewerLoggedOut
            | Self::IsQuotedInnerTweet
            | Self::IsSourceTweet
            | Self::RequestCountryIn(_)
            | Self::RequestCountryIs(_)
            | Self::ClientVerifyBlurSupportIs(_)
            | Self::ClientHas(_)
            | Self::RuleSwitchEnabled(_)
            | Self::ViewerOptInSafeSearch
            | Self::ViewerOptInHideBlockedAndMuted
            | Self::SearchQueryScopedToAuthor
            | Self::ViewerIsAuthor
            | Self::IsSelfQuote => Hydrators::empty(),
            Self::ViewerUnderage | Self::ViewerNoStatedAge => {
                Hydrators::of(H::ViewerExtendedProfile)
            }
            Self::ViewerAllowsSensitiveMedia
            | Self::ViewerAccountOrRequestCountryIn(_)
            | Self::ViewerMentionFilterIsFollowing => Hydrators::of(H::ViewerAccount),
            Self::ViewerHasVerifiedBadge
            | Self::ViewerReadOnly
            | Self::ViewerIsSuspended
            | Self::ViewerIsDeactivated
            | Self::ViewerHasUqfEnabled => Hydrators::of(H::ViewerSafety),
            Self::ViewerHasBlinkLabel => Hydrators::of(H::ViewerLabels),
            Self::ViewerFiltersNoConfirmedEmail
            | Self::ViewerFiltersNoConfirmedPhone
            | Self::ViewerFiltersDefaultProfileImage
            | Self::ViewerFiltersNewUsers
            | Self::ViewerFiltersNotFollowedBy => Hydrators::of(H::ViewerNotificationFilters),
            Self::AuthorIsSuspended
            | Self::AuthorIsDeactivated
            | Self::AuthorIsErased
            | Self::AuthorIsOffboarded
            | Self::AuthorIsProtected
            | Self::AuthorIsNsfwUser
            | Self::AuthorIsNsfwAdmin => Hydrators::of(H::AuthorSafety),
            Self::AuthorHasLabel(_) => Hydrators::of(H::AuthorLabels),
            Self::AuthorHasDefaultProfileImage | Self::AuthorIsNewAccount => {
                Hydrators::of(H::AuthorProfile)
            }
            Self::AuthorHasConfirmedEmail => Hydrators::of(H::AuthorConfirmedEmail),
            Self::AuthorHasVerifiedPhone => Hydrators::of(H::AuthorVerifiedPhone),
            Self::ViewerFollowsAuthor => Hydrators::of(H::Follows),
            Self::ViewerBlocksAuthor => Hydrators::of(H::Blocks),
            Self::ViewerMutesAuthor => Hydrators::of(H::Mutes),
            Self::ViewerIsBlockedByAuthor => Hydrators::of(H::BlockedByAuthor),
            Self::AuthorFollowsViewer => Hydrators::of(H::AuthorFollowsViewer),
            Self::AuthorBlocksOuterAuthor => Hydrators::of(H::AuthorBlocksOuterAuthor),
            Self::OuterAuthorFollowsAuthor => Hydrators::of(H::OuterAuthorFollowsAuthor),
        }
    }"#

guard_item userLeafHolds "UserLeaf" r#"fn holds(self, ctx: &RuleContext<'_>) -> bool {
        use Hydrator as H;
        let account = || ctx.viewer_profile(H::ViewerAccount);
        let extended = || ctx.viewer_profile(H::ViewerExtendedProfile);
        let safety = || ctx.viewer_profile(H::ViewerSafety);
        let filters = || ctx.viewer_profile(H::ViewerNotificationFilters);
        match self {
            Self::ViewerLoggedOut => ctx.viewer_id().is_none(),
            Self::IsQuotedInnerTweet => {
                matches!(ctx.placement(), Placement::InnerQuoted { .. })
            }
            Self::IsSourceTweet => ctx.placement() == Placement::RetweetSource,
            Self::RequestCountryIn(list) => ctx.request_country_in(list),
            Self::RequestCountryIs(country) => ctx.request_country() == Some(country),
            Self::ClientVerifyBlurSupportIs(support) => {
                ctx.client_capability().verify_blur_support == Some(support)
            }
            Self::ClientHas(switch) => ctx.client_capability().has(switch),
            Self::RuleSwitchEnabled(switch) => ctx.rule_switches().contains(switch),
            Self::ViewerOptInSafeSearch => ctx.search().preferences.safe_search,
            Self::ViewerOptInHideBlockedAndMuted => ctx.search().preferences.hide_blocked_and_muted,
            Self::SearchQueryScopedToAuthor => {
                ctx.search().query_scope == SearchQueryScope::FromAuthor
            }

            Self::ViewerUnderage => extended().is_some_and(ViewerProfile::is_underage),
            Self::ViewerNoStatedAge => extended().is_some_and(ViewerProfile::has_no_stated_age),
            Self::ViewerAllowsSensitiveMedia => {
                account().is_some_and(|profile| profile.allows_sensitive_media)
            }
            Self::ViewerAccountOrRequestCountryIn(list) => ctx.account_or_request_country_in(list),
            Self::ViewerHasVerifiedBadge => {
                safety().is_some_and(|profile| profile.has_verified_badge)
            }
            Self::ViewerReadOnly => safety().is_some_and(|profile| profile.is_read_only),
            Self::ViewerIsSuspended => safety().is_some_and(|profile| profile.is_suspended),
            Self::ViewerIsDeactivated => safety().is_some_and(|profile| profile.is_deactivated),
            Self::ViewerHasUqfEnabled => safety().is_some_and(|profile| profile.has_uqf_enabled),
            Self::ViewerMentionFilterIsFollowing => {
                account().is_some_and(|profile| profile.mention_filter_is_following)
            }
            Self::ViewerHasBlinkLabel => ctx
                .viewer_profile(H::ViewerLabels)
                .is_some_and(|profile| profile.has_blink_label),
            Self::ViewerFiltersNoConfirmedEmail => {
                filters().is_some_and(|p| p.notification_filters.no_confirmed_email)
            }
            Self::ViewerFiltersNoConfirmedPhone => {
                filters().is_some_and(|p| p.notification_filters.no_confirmed_phone)
            }
            Self::ViewerFiltersDefaultProfileImage => {
                filters().is_some_and(|p| p.notification_filters.default_profile_image)
            }
            Self::ViewerFiltersNewUsers => {
                filters().is_some_and(|p| p.notification_filters.new_users)
            }
            Self::ViewerFiltersNotFollowedBy => {
                filters().is_some_and(|p| p.notification_filters.not_followed_by)
            }

            Self::ViewerIsAuthor => ctx.viewer_id() == Some(ctx.author_id()),
            Self::IsSelfQuote => ctx
                .quote()
                .is_some_and(|quote| quote.link.quoting_author == ctx.author_id()),
            Self::AuthorIsSuspended => ctx.author(H::AuthorSafety).features.is_suspended,
            Self::AuthorIsDeactivated => ctx.author(H::AuthorSafety).features.is_deactivated,
            Self::AuthorIsErased => ctx.author(H::AuthorSafety).features.is_erased,
            Self::AuthorIsOffboarded => ctx.author(H::AuthorSafety).features.is_offboarded,
            Self::AuthorIsProtected => ctx.author(H::AuthorSafety).features.is_protected,
            Self::AuthorIsNsfwUser => ctx.author(H::AuthorSafety).features.is_nsfw_user,
            Self::AuthorIsNsfwAdmin => ctx.author(H::AuthorSafety).features.is_nsfw_admin,
            Self::AuthorHasLabel(label) => ctx.author(H::AuthorLabels).labels.has_label(label),
            Self::AuthorHasDefaultProfileImage => {
                ctx.author(H::AuthorProfile)
                    .profile
                    .has_default_profile_image
            }
            Self::AuthorIsNewAccount => ctx.author(H::AuthorProfile).profile.is_new_account,
            Self::AuthorHasConfirmedEmail => {
                !ctx.author(H::AuthorConfirmedEmail).lacks_confirmed_email
            }
            Self::AuthorHasVerifiedPhone => {
                !ctx.author(H::AuthorVerifiedPhone).lacks_verified_phone
            }

            Self::ViewerFollowsAuthor => ctx.edge(H::Follows),
            Self::ViewerBlocksAuthor => ctx.edge(H::Blocks),
            Self::ViewerMutesAuthor => ctx.edge(H::Mutes),
            Self::ViewerIsBlockedByAuthor => ctx.edge(H::BlockedByAuthor),
            Self::AuthorFollowsViewer => ctx.edge(H::AuthorFollowsViewer),

            Self::AuthorBlocksOuterAuthor => ctx.pair_edge(H::AuthorBlocksOuterAuthor),
            Self::OuterAuthorFollowsAuthor => ctx.pair_edge(H::OuterAuthorFollowsAuthor),
        }
    }"#

guard_item postLeafLeaf "PostLeaf" r#"const fn leaf(self) -> RuleCond {
        RuleCond::Leaf(Predicate::Post(self))
    }"#

guard_item postLeafRequirements "PostLeaf" r#"const fn requirements(self) -> Hydrators {
        use Hydrator as H;
        match self {
            Self::TweetCreatedAfter(_) => Hydrators::empty(),
            Self::TweetIsRetweet => Hydrators::of(H::PureCore),
            Self::TweetHasLabel(_) => Hydrators::of(H::TweetSafetyLabels),
            Self::TweetNsfwUserFlag
            | Self::TweetNsfwAdminFlag
            | Self::TweetHasDmcaMedia
            | Self::TweetLegalTakedownInRequestCountry
            | Self::TweetLocalLawsTakedownInRequestCountry
            | Self::TweetMediaGeoRestrictedInRequestCountry
            | Self::TweetIsNullcast
            | Self::TweetIsCommunityTweet
            | Self::TweetHasExclusiveContent
            | Self::TweetIsTrustedFriendsTweet
            | Self::TweetHasArticle
            | Self::TweetHasNarrowcastPlace
            | Self::ViewerIsConversationAuthor
            | Self::TweetIsSupersededEdit => Hydrators::of(H::Tweet),
            Self::TweetHasConversationControl(_)
            | Self::ViewerIsConversationRootAuthor
            | Self::ViewerIsInvitedToConversation => Hydrators::of(H::ConversationControl),
            Self::TweetCommunityTweetIsHidden | Self::TweetCommunityTweetAuthorIsRemoved => {
                Hydrators::of(H::CommunityModeration)
            }
            Self::ViewerIsCommunityModerator => Hydrators::of(H::CommunityModerator),
            Self::ViewerIsRemovedFromCommunity => Hydrators::of(H::CommunityViewerRemoved),
            Self::TweetArticleIsPublished => Hydrators::of(H::ArticleLifecycle),
            Self::ReactedToPostHasLabel(_) => Hydrators::of(H::ReactedToPostSafetyLabels),
            Self::ReactedToAuthorIsProtected => Hydrators::of(H::ReactedToAuthorSafety),
            Self::TweetHasMedia => Hydrators::of(H::Tweet).with(H::ArticleMedia),
            Self::ViewerAgeVerified => Hydrators::of(H::ViewerSafety).with(H::ViewerLabels),
            Self::ViewerSuperFollowsAuthor => {
                Hydrators::of(H::Tweet).with(H::SuperFollowsExclusive)
            }
            Self::ViewerIsInConversationRootAuthorNetwork => {
                Hydrators::of(H::RootFollowsViewer).with(H::RootFollowsViewerSecondDegree)
            }
            Self::ViewerIsBlockedByConversationRootAuthor => {
                Hydrators::BLOCKED_BY_CONVERSATION_ROOT_AUTHOR
            }
            Self::ViewerHasMatchingMutedKeyword
            | Self::ViewerHasMatchingMutedKeywordExcludingFollowed => {
                Hydrators::of(H::Tweet).with(H::ViewerMutedKeywords)
            }
            Self::ViewerIsInAllowedCountry => {
                Hydrators::of(H::ConversationControl).with(H::ViewerCountry)
            }
            Self::ViewerMutesRetweetsFromAuthor => Hydrators::of(H::MuteRetweets),
            Self::ViewerIsFollowedByConversationRootAuthor => Hydrators::of(H::RootFollowsViewer),
            Self::ViewerFollowsConversationRootAuthor => Hydrators::of(H::ViewerFollowsRoot),
            Self::ViewerSuperFollowsConversationRootAuthor => Hydrators::of(H::SuperFollowsRoot),
            Self::ViewerIsTrustedFriendsListMemberOrOwner => Hydrators::of(H::TrustedFriends),
            Self::ViewerIsOutsideNarrowcastPlace => Hydrators::of(H::OutsideNarrowcastPlace),
        }
    }"#

guard_item postLeafHolds "PostLeaf" r#"fn holds(self, ctx: &RuleContext<'_>) -> bool {
        use Hydrator as H;
        let tweet = || ctx.post(H::Tweet).map(|post| &post.tweet_features);
        let control = || {
            ctx.post(H::ConversationControl)?
                .conversation_control
                .as_ref()
                .map(|features| &features.control)
        };
        match self {
            Self::TweetCreatedAfter(unix_ms) => ctx
                .tweet_id()
                .is_some_and(|id| tweet_timestamp_ms(id) > unix_ms),
            Self::TweetIsRetweet => ctx
                .post(H::PureCore)
                .and_then(|p| p.source_tweet_id)
                .is_some(),
            Self::TweetHasLabel(label) => ctx
                .post(H::TweetSafetyLabels)
                .is_some_and(|post| post.safety_labels.has_label(label)),

            Self::TweetNsfwUserFlag => tweet().is_some_and(|tweet| tweet.nsfw.user),
            Self::TweetNsfwAdminFlag => tweet().is_some_and(|tweet| tweet.nsfw.admin),
            Self::TweetHasDmcaMedia => tweet().is_some_and(|tweet| tweet.has_dmca_media()),
            Self::TweetLegalTakedownInRequestCountry => {
                tweet().is_some_and(|tweet| tweet.legal_takedown_in(ctx.request_country()))
            }
            Self::TweetLocalLawsTakedownInRequestCountry => {
                tweet().is_some_and(|tweet| tweet.local_laws_takedown_in(ctx.request_country()))
            }
            Self::TweetMediaGeoRestrictedInRequestCountry => {
                tweet().is_some_and(|tweet| tweet.media_restricted_in(ctx.request_country()))
            }
            Self::TweetIsNullcast => tweet().is_some_and(|tweet| tweet.is_nullcast),
            Self::TweetIsCommunityTweet => {
                tweet().is_some_and(|tweet| tweet.community_id.is_some())
            }
            Self::TweetHasExclusiveContent => {
                tweet().is_some_and(|tweet| tweet.exclusive_conversation_author_id.is_some())
            }
            Self::TweetIsTrustedFriendsTweet => {
                tweet().is_some_and(|tweet| tweet.trusted_friends_list_id.is_some())
            }
            Self::TweetHasArticle => tweet().is_some_and(|tweet| tweet.article_id.is_some()),
            Self::TweetHasNarrowcastPlace => {
                tweet().is_some_and(|tweet| tweet.narrowcast_place_id.is_some())
            }
            Self::ViewerIsConversationAuthor => tweet().is_some_and(|tweet| {
                tweet
                    .exclusive_conversation_author_id
                    .is_some_and(|author| ctx.viewer_id() == Some(author))
            }),

            Self::TweetHasConversationControl(arm) => {
                control().is_some_and(|control| control.arm == arm)
            }
            Self::ViewerIsConversationRootAuthor => {
                control()
                    .zip(ctx.viewer_id())
                    .is_some_and(|(control, viewer_id)| {
                        viewer_id == control.conversation_tweet_author_id
                    })
            }
            Self::ViewerIsInvitedToConversation => control()
                .zip(ctx.viewer_id())
                .is_some_and(|(control, viewer_id)| control.invited_user_ids.contains(&viewer_id)),

            Self::TweetCommunityTweetIsHidden => ctx
                .post(H::CommunityModeration)
                .is_some_and(|post| post.community_moderation.is_hidden),
            Self::TweetCommunityTweetAuthorIsRemoved => ctx
                .post(H::CommunityModeration)
                .is_some_and(|post| post.community_moderation.is_author_removed),
            Self::ViewerIsCommunityModerator => {
                ctx.viewer_id().is_some()
                    && ctx
                        .post(H::CommunityModerator)
                        .and_then(|post| post.viewer_is_community_moderator)
                        .unwrap_or(true)
            }
            Self::ViewerIsRemovedFromCommunity => ctx
                .post(H::CommunityViewerRemoved)
                .is_some_and(|post| post.viewer_is_removed_from_community),

            Self::TweetArticleIsPublished => {
                ctx.post(H::ArticleLifecycle)
                    .and_then(|post| post.article_lifecycle)
                    == Some(ArticleLifecycle::Published)
            }
            Self::ReactedToPostHasLabel(label) => ctx
                .post(H::ReactedToPostSafetyLabels)
                .is_some_and(|post| post.reacted_to_post_safety_labels.has_label(label)),
            Self::ReactedToAuthorIsProtected => ctx
                .post(H::ReactedToAuthorSafety)
                .is_some_and(|post| post.reacted_to_author_is_protected),

            Self::TweetHasMedia => {
                tweet().is_some_and(|tweet| tweet.has_media())
                    || ctx
                        .post(H::ArticleMedia)
                        .is_some_and(|post| post.article_has_media)
            }
            Self::TweetIsSupersededEdit => tweet()
                .zip(ctx.tweet_id())
                .is_some_and(|(tweet, tweet_id)| tweet.is_superseded_edit(tweet_id)),
            Self::ViewerAgeVerified => {
                matches!(
                    ctx.viewer(H::ViewerLabels),
                    Viewer::LoggedIn {
                        has_age_verified_18_label: true,
                        ..
                    }
                ) || ctx
                    .viewer_profile(H::ViewerSafety)
                    .is_some_and(|profile| profile.has_idv_premium)
            }
            Self::ViewerSuperFollowsAuthor => {
                tweet().is_some_and(|tweet| tweet.exclusive_conversation_author_id.is_some())
                    && ctx.edge(H::SuperFollowsExclusive)
            }
            Self::ViewerIsInConversationRootAuthorNetwork => {
                ctx.edge(H::RootFollowsViewer) || ctx.edge(H::RootFollowsViewerSecondDegree)
            }
            Self::ViewerIsBlockedByConversationRootAuthor => ctx
                .post_for(Hydrators::BLOCKED_BY_CONVERSATION_ROOT_AUTHOR)
                .is_some_and(|post| post.conversation_root_author_blocks_viewer),
            Self::ViewerHasMatchingMutedKeyword => tweet()
                .zip(ctx.viewer_profile(H::ViewerMutedKeywords))
                .is_some_and(|(tweet, profile)| {
                    profile
                        .notification_muted_keywords
                        .mutes_from_anyone(&tweet.text)
                }),
            Self::ViewerHasMatchingMutedKeywordExcludingFollowed => tweet()
                .zip(ctx.viewer_profile(H::ViewerMutedKeywords))
                .is_some_and(|(tweet, profile)| {
                    profile
                        .notification_muted_keywords
                        .mutes_excluding_followed(&tweet.text)
                }),
            Self::ViewerIsInAllowedCountry => control()
                .zip(
                    ctx.post(H::ViewerCountry)
                        .and_then(|post| post.conversation_control.as_ref())
                        .and_then(|features| features.viewer_country.as_deref()),
                )
                .is_some_and(|(control, country)| {
                    allows_country(&control.allowed_country_codes, country)
                }),
            Self::ViewerMutesRetweetsFromAuthor => ctx.edge(H::MuteRetweets),
            Self::ViewerIsFollowedByConversationRootAuthor => ctx.edge(H::RootFollowsViewer),
            Self::ViewerFollowsConversationRootAuthor => ctx.edge(H::ViewerFollowsRoot),
            Self::ViewerSuperFollowsConversationRootAuthor => ctx.edge(H::SuperFollowsRoot),
            Self::ViewerIsTrustedFriendsListMemberOrOwner => ctx.edge(H::TrustedFriends),
            Self::ViewerIsOutsideNarrowcastPlace => ctx.edge(H::OutsideNarrowcastPlace),
        }
    }"#

guard_item predicateRequirements "Predicate" r#"const fn requirements(self) -> Hydrators {
        match self {
            Self::User(leaf) => leaf.requirements(),
            Self::Post(leaf) => leaf.requirements(),
        }
    }"#

guard_item truthOf "" r#"fn truth_of(predicate: Predicate, context: &RuleContext<'_>) -> Truth {
    let required = predicate.requirements();
    let narrowed = context.narrow(required);
    let value = match predicate {
        Predicate::User(leaf) => leaf.holds(&narrowed),
        Predicate::Post(leaf) => leaf.holds(&narrowed),
    };
    let failed = context.failed().intersection(required);
    match (failed.is_empty(), value) {
        (false, default) => Truth::Unknown { default, failed },
        (true, true) => Truth::True,
        (true, false) => Truth::False,
    }
}"#

/-! ### `visibility-filtering/rules/rule_spec/observed.rs` -/

guard_item evaluate "" r#"fn evaluate(condition: RuleCond, context: &RuleContext<'_>) -> Truth {
    match condition {
        RuleCond::Leaf(leaf) => truth_of(leaf, context),
        RuleCond::All(children) => group(children, context, Truth::True, Truth::False, Truth::and),
        RuleCond::Any(children) => group(children, context, Truth::False, Truth::True, Truth::or),
        RuleCond::Not(child) => !evaluate(*child, context),
        RuleCond::Named(named) => evaluate(named.condition, context),
    }
}"#

guard_item group "" r#"fn group(
    children: &[RuleCond],
    context: &RuleContext<'_>,
    identity: Truth,
    absorbing: Truth,
    combine: fn(Truth, Truth) -> Truth,
) -> Truth {
    let mut truth = identity;
    for &child in children {
        let answer = match child {
            RuleCond::Leaf(leaf) => truth_of(leaf, context),
            RuleCond::Not(RuleCond::Leaf(leaf)) => !truth_of(*leaf, context),
            RuleCond::All(_) | RuleCond::Any(_) | RuleCond::Not(_) | RuleCond::Named(_) => {
                evaluate(child, context)
            }
        };
        if answer == absorbing {
            return answer;
        }
        truth = combine(truth, answer);
    }
    truth
}"#

guard_item evaluateRule "" r#"fn evaluate_rule(rule: &Rule, context: &RuleContext<'_>) -> Truth {
    let audience = match rule.audience.condition() {
        RuleCond::All([]) => Truth::True,
        RuleCond::Leaf(leaf) => truth_of(leaf, context),
        RuleCond::Not(RuleCond::Leaf(leaf)) => !truth_of(*leaf, context),
        condition @ (RuleCond::All(_)
        | RuleCond::Any(_)
        | RuleCond::Not(_)
        | RuleCond::Named(_)) => evaluate(condition, context),
    };
    if audience == Truth::False {
        audience
    } else {
        audience.and(evaluate(rule.when, context))
    }
}"#

end GuardProof.Src
