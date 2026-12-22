import DecisionProof.Syntax

/-!
The Rust text of the rule engine and of what it calls, copied from xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122. `checks/DecisionEngine.py` compares each copy with the pinned
file byte for byte. `engine_item` is the parser of `DecisionProof/Syntax.lean`. It stores the text, its
syntax tree and a proof, checked by the kernel, that the parser reads the one as the other.

A copy starts at `fn`, `const` or `struct`, without the visibility and the attributes in front.
-/
namespace DecisionProof.Src

/-! ### `visibility-filtering/rules/engine.rs` -/

engine_item policyNew r#"fn new(rules: Vec<(&'static str, Rule)>) -> Self {
        Self::gated(
            rules
                .into_iter()
                .map(|(name, rule)| (name, rule, None))
                .collect(),
        )
    }"#

engine_item policyUser r#"fn user(rules: Vec<(&'static str, Rule)>) -> Self {
        let policy = Self::new(rules);
        for ((name, rule, _), _) in &policy.rules {
            assert!(
                rule.is_user_only(),
                "{name} is wired in a user list but reads a post leaf or post-only action"
            );
        }
        policy
    }"#

engine_item policyGated r#"fn gated(mut rules: Vec<Wired>) -> Self {
        if let Err(error) = rule::validate(rules.iter().map(|(_, rule, _)| rule)) {
            panic!("invalid rules: {error:?}");
        }
        rules.sort_by_key(|(_, rule, _)| Reverse(rule.action.kind().severity()));
        let mut runs: Vec<&'static str> = Vec::new();
        let mut run: Vec<&Rule> = Vec::new();
        for (name, rule, _) in &rules {
            if runs.last() != Some(name) {
                assert!(!runs.contains(name), "{name} is wired twice");
                runs.push(name);
                run.clear();
            }
            assert!(!run.contains(&rule), "{name} is wired twice");
            run.push(rule);
        }
        let mut hot_masks = Vec::with_capacity(rules.len());
        let mut used_facts = 0u64;
        let mut has_experiments = false;
        let mut hydrators = Hydrators::empty();
        let rules: Vec<(Wired, RuleGuard)> = rules
            .into_iter()
            .map(|wired| {
                let (hot_mask, guard) = RuleGuard::compile(&wired.1);
                used_facts |= hot_mask.0;
                has_experiments |= wired.2.is_some();
                hydrators = hydrators.union(guard.requirements);
                hot_masks.push(hot_mask);
                (wired, guard)
            })
            .collect();
        Self {
            rules,
            hot_masks,
            used_facts,
            has_experiments,
            hydrators,
        }
    }"#

engine_item evaluateWithRequestFacts r#"fn evaluate_with_request_facts(
        &self,
        context: &RuleContext<'_>,
        request_facts: u64,
    ) -> Evaluation {
        let facts = request_facts
            | compiled::candidate_facts(
                context.viewer_id(),
                context.author_raw(),
                context.edges_raw(),
                context.post_raw(),
                context.placement(),
                self.used_facts,
            );
        let folded = fold_from(self, context, facts, Folded::default());
        finish(folded, context.failed())
    }"#

engine_item foldFrom r#"fn fold_from(policy: &Policy, context: &RuleContext<'_>, facts: u64, mut folded: Folded) -> Folded {
    let failed = context.failed();
    let no_failures = failed.is_empty();
    let no_experiments = !policy.has_experiments;
    let author = context.author_raw();
    let post = context.post_raw();
    for (index, &(mask, expected)) in policy.hot_masks.iter().enumerate() {
        if folded.terminal.is_some() {
            break;
        }
        if no_failures && ((facts ^ expected) & mask) != 0 {
            continue;
        }
        let Some((wired, guard)) = policy.rules.get(index) else {
            break;
        };
        let (by, rule, _) = wired;
        let inputs_ok = no_failures || failed.intersection(guard.requirements).is_empty();
        if no_failures {
            if guard.kind.suppressed_by(folded.decision.filled())
                || guard.rejects_labels(author, post)
            {
                continue;
            }
        } else if inputs_ok
            && (((facts ^ expected) & mask) != 0 || guard.rejects_labels(author, post))
        {
            continue;
        }
        let truth = if guard.exact && inputs_ok {
            Truth::True
        } else {
            observed::evaluate_rule(rule, context)
        };
        if truth == Truth::False {
            continue;
        }
        let contribution = (truth.resolves_true()
            && !guard.kind.suppressed_by(folded.decision.filled()))
        .then(|| rule.action.complete(context))
        .flatten();
        if no_experiments {
            if let Some(verdict) = folded
                .decision
                .step(rule.id, by, guard.kind, truth, contribution)
                .terminal
            {
                folded.terminal = Some(verdict);
            }
        } else {
            folded.step_gated(context, wired, guard.kind, truth, contribution);
        }
    }
    folded
}"#

engine_item finish r#"fn finish(Folded { decision, terminal }: Folded, failed: Hydrators) -> Evaluation {
    let admitted = decision.defaults;
    let verdict = match terminal {
        Some(verdict) => verdict,
        None => decision.finish(),
    };
    let fail_open_defaults = admitted.relied_on_by(&verdict);
    debug_assert!(
        !failed.is_empty() || fail_open_defaults.is_empty(),
        "a verdict over no failed node relies on no default"
    );
    if failed.has_must_have() {
        Evaluation::Partial {
            verdict,
            fail_open_defaults,
        }
    } else {
        debug_assert!(
            !fail_open_defaults.has_must_have(),
            "a complete verdict relies only on best-effort defaults"
        );
        Evaluation::Complete {
            verdict,
            fail_open_defaults,
        }
    }
}"#

engine_item filled r#"fn filled(&self) -> Filled {
        Filled {
            label_interstitial: self.label_interstitial.is_some(),
            media: self.media.is_some(),
            engagement: self.engagement.is_some(),
        }
    }"#

engine_item decisionStep r#"fn step(
        &mut self,
        id: RuleId,
        by: &'static str,
        kind: ActionKind,
        truth: Truth,
        contribution: Option<Contribution>,
    ) -> StepOutcome {
        let filled = self.filled();
        let mut changed = false;
        if let Truth::Unknown { failed, .. } = truth
            && kind.admits_defaults(filled)
        {
            self.defaults.admit(kind.bucket(), failed);
            changed = !failed.is_empty();
        }
        if !truth.resolves_true() || kind.suppressed_by(filled) {
            return StepOutcome {
                terminal: None,
                changed,
            };
        }
        let terminal = match contribution {
            None => None,
            Some(Contribution::Withholding(value)) => {
                changed = true;
                Some(Verdict::Withheld(Decided { value, id, by }))
            }
            Some(Contribution::Notice(value)) => {
                changed = true;
                Some(Verdict::Fosnr(Decided { value, id, by }))
            }
            Some(Contribution::LabelInterstitial(value)) => {
                self.label_interstitial = Some(Decided { value, id, by });
                changed = true;
                None
            }
            Some(Contribution::Media(value)) => {
                self.media = Some(Decided { value, id, by });
                changed = true;
                None
            }
            Some(Contribution::Engagement(reason)) => {
                match &mut self.engagement {
                    None => {
                        self.engagement = Some(Decided {
                            value: LimitedEngagement::new(reason),
                            id,
                            by,
                        });
                        changed = true;
                    }
                    Some(limit) => {
                        changed |= limit.value.add(reason);
                    }
                }
                None
            }
        };
        StepOutcome { terminal, changed }
    }"#

engine_item decisionFinish r#"fn finish(self) -> Verdict {
        Verdict::Shown {
            label_interstitial: self.label_interstitial,
            media: self.media,
            engagement: self.engagement,
        }
    }"#

engine_item postGated r#"fn gated(user: Vec<(&'static str, Rule)>, post: Vec<Wired>) -> Self {
        if let Some((name, _)) = user
            .iter()
            .find(|(name, _)| post.iter().any(|(other, ..)| other == name))
        {
            panic!("{name} is wired in both the user and the post list");
        }
        if let Err(error) = rule::validate(
            user.iter()
                .map(|(_, rule)| rule)
                .chain(post.iter().map(|(_, rule, _)| rule)),
        ) {
            panic!("invalid rules: {error:?}");
        }
        let (user, post) = (Policy::user(user), Policy::gated(post));
        let used_facts = user.used_facts | post.used_facts;
        let hydrators = user.hydrators.union(post.hydrators);
        Self {
            user,
            post,
            used_facts,
            hydrators,
        }
    }"#

engine_item foldPost r#"fn fold_post(
        &self,
        viewer: &ViewerFeatures,
        candidate: &PostCandidate,
        placement: Placement,
        countries: ViewerCountryMatch,
        request_facts: u64,
    ) -> Evaluation {
        let user = if self.user.rules.is_empty() {
            Folded::default()
        } else {
            let user_facts = request_facts
                | compiled::candidate_facts(
                    viewer.viewer.user_id(),
                    &candidate.author,
                    candidate.edges,
                    None,
                    placement,
                    self.user.used_facts,
                );
            let user_ctx = RuleContext::for_post_author(
                viewer,
                candidate,
                self.user.hydrators,
                placement,
                countries,
            );
            #[cfg(test)]
            let user_ctx = user_ctx.hydrated_by(self.user.hydrators);
            fold_from(&self.user, &user_ctx, user_facts, Folded::default())
        };
        let post_ctx = RuleContext::for_post(viewer, candidate, placement, countries);
        #[cfg(test)]
        let post_ctx = post_ctx.hydrated_by(self.post.hydrators);
        let folded = if user.terminal.is_some() {
            user
        } else {
            let post_facts = request_facts
                | compiled::candidate_facts(
                    viewer.viewer.user_id(),
                    &candidate.author,
                    candidate.edges,
                    Some(&candidate.post),
                    placement,
                    self.post.used_facts,
                );
            fold_from(&self.post, &post_ctx, post_facts, user)
        };
        finish(folded, post_ctx.failed())
    }"#

engine_item namedPolicy r#"fn named_policy(
    names: &mut Vec<(RuleId, RuleAction, &'static str)>,
    rules: &LevelLists,
) -> PostPolicy {
    PostPolicy::gated(named(names, &rules.user), named_rows(names, &rules.post))
}"#

engine_item named r#"fn named(
    names: &mut Vec<(RuleId, RuleAction, &'static str)>,
    rules: &[&Rule],
) -> Vec<(&'static str, Rule)> {
    rules
        .iter()
        .map(|&rule| (interned_name(names, rule.id, &rule.action), rule.clone()))
        .collect()
}"#

engine_item namedRows r#"fn named_rows(names: &mut Vec<(RuleId, RuleAction, &'static str)>, rows: &[PostRow]) -> Vec<Wired> {
    rows.iter()
        .map(|row| {
            let name = interned_name(names, row.rule.id, &row.rule.action);
            (name, row.rule.clone(), row.experiment)
        })
        .collect()
}"#

engine_item foldedDecl r#"struct Folded {
    decision: Decision,
    terminal: Option<Verdict>,
}"#

engine_item decisionDecl r#"struct Decision {
    label_interstitial: Option<Decided<LabelInterstitial>>,
    media: Option<Decided<MediaRestriction>>,
    engagement: Option<Decided<LimitedEngagement>>,
    defaults: Defaults,
}"#

/-! ### `visibility-filtering/rules/action_kind.rs` -/

engine_item severity r#"const fn severity(self) -> u8 {
        match self {
            Self::Appealable => 18,
            Self::Drop => 17,
            Self::Tombstone => 16,
            Self::LabelInterstitial => 11,
            Self::MediaRestriction => 10,
            Self::SoftIntervention => 8,
            Self::LimitedEngagement => 6,
        }
    }"#

engine_item suppressedBy r#"const fn suppressed_by(self, filled: Filled) -> bool {
        match self {
            Self::LabelInterstitial => filled.label_interstitial,
            Self::MediaRestriction => filled.media,
            Self::SoftIntervention => filled.label_interstitial || filled.media,
            Self::Appealable | Self::Drop | Self::Tombstone | Self::LimitedEngagement => false,
        }
    }"#

engine_item admitsDefaults r#"const fn admits_defaults(self, filled: Filled) -> bool {
        let own_slot_filled = match self {
            Self::LabelInterstitial => filled.label_interstitial,
            Self::MediaRestriction => filled.media,
            Self::LimitedEngagement => filled.engagement,
            Self::Appealable | Self::Drop | Self::Tombstone | Self::SoftIntervention => false,
        };
        !own_slot_filled && !self.suppressed_by(filled)
    }"#

engine_item bucket r#"const fn bucket(self) -> Bucket {
        match self {
            Self::Appealable | Self::Drop | Self::Tombstone => Bucket::Withholding,
            Self::LabelInterstitial | Self::MediaRestriction | Self::SoftIntervention => {
                Bucket::Media
            }
            Self::LimitedEngagement => Bucket::Engagement,
        }
    }"#

engine_item admit r#"fn admit(&mut self, bucket: Bucket, reads: Hydrators) {
        let slot = match bucket {
            Bucket::Withholding => &mut self.withholding,
            Bucket::Media => &mut self.media,
            Bucket::Engagement => &mut self.engagement,
        };
        *slot = slot.union(reads);
    }"#

engine_item reliedOnBy r#"fn relied_on_by(self, verdict: &Verdict) -> Hydrators {
        let keep = match verdict {
            Verdict::Withheld(decided) => decided.value.kind().bucket(),
            Verdict::Fosnr(decided) => decided.value.kind().bucket(),
            Verdict::Shown { .. } => Bucket::Engagement,
        };
        match keep {
            Bucket::Withholding => self.withholding,
            Bucket::Media => self.withholding.union(self.media),
            Bucket::Engagement => self.withholding.union(self.media).union(self.engagement),
        }
    }"#

engine_item defaultsDecl r#"struct Defaults {
    withholding: Hydrators,
    media: Hydrators,
    engagement: Hydrators,
}"#

/-! ### `visibility-filtering/rules/rule_spec/observed.rs` -/

engine_item evaluate r#"fn evaluate(condition: RuleCond, context: &RuleContext<'_>) -> Truth {
    match condition {
        RuleCond::Leaf(leaf) => truth_of(leaf, context),
        RuleCond::All(children) => group(children, context, Truth::True, Truth::False, Truth::and),
        RuleCond::Any(children) => group(children, context, Truth::False, Truth::True, Truth::or),
        RuleCond::Not(child) => !evaluate(*child, context),
        RuleCond::Named(named) => evaluate(named.condition, context),
    }
}"#

engine_item group r#"fn group(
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

engine_item evaluateRule r#"fn evaluate_rule(rule: &Rule, context: &RuleContext<'_>) -> Truth {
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

/-! ### `visibility-filtering/rules/rule_spec/predicates.rs` -/

engine_item truthOf r#"fn truth_of(predicate: Predicate, context: &RuleContext<'_>) -> Truth {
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

engine_item predicateRequirements r#"const fn requirements(self) -> Hydrators {
        match self {
            Self::User(leaf) => leaf.requirements(),
            Self::Post(leaf) => leaf.requirements(),
        }
    }"#

engine_item userLeafLeaf r#"const fn leaf(self) -> RuleCond {
        RuleCond::Leaf(Predicate::User(self))
    }"#

/-! ### `visibility-filtering/rules/rule_spec/rule.rs` -/

engine_item condition r#"const fn condition(self) -> RuleCond {
        match self {
            Self::Everyone => all![],
            Self::NonAuthors => NON_AUTHORS,
            Self::NonFollowers => NON_FOLLOWERS,
            Self::OnlyAuthor => ViewerIsAuthor.leaf(),
        }
    }"#

engine_item condLeaf r#"const fn leaf(self) -> Self {
        self
    }"#

engine_item nonAuthors r#"const NON_AUTHORS: RuleCond = RuleCond::Not(&ViewerIsAuthor.leaf());"#

engine_item nonFollowers r#"const NON_FOLLOWERS: RuleCond = all![!ViewerIsAuthor, !ViewerFollowsAuthor];"#

/-! ### `visibility-filtering/rules/rule_spec.rs` -/

engine_item reason r#"const fn reason(self) -> DropReason {
        let legacy = match self {
            DropAs::UnspecifiedReason => FilteredReason::UnspecifiedReason,
            DropAs::PossiblyUndesirable => FilteredReason::PossiblyUndesirable,
            DropAs::ContainNsfwMedia => FilteredReason::ContainNsfwMedia,
            DropAs::AuthorAccountIsInactive => FilteredReason::AuthorAccountIsInactive,
            DropAs::AuthorIsSuspended => FilteredReason::AuthorIsSuspended,
            DropAs::AuthorIsDeactivated => FilteredReason::AuthorIsDeactivated,
            DropAs::AuthorIsProtected => FilteredReason::AuthorIsProtected,
            DropAs::AuthorBlockViewer => FilteredReason::AuthorBlockViewer,
            DropAs::ViewerBlocksAuthor => FilteredReason::ViewerBlocksAuthor,
            DropAs::ViewerMutesAuthor => FilteredReason::ViewerMutesAuthor,
            DropAs::TweetIsBounced => FilteredReason::TweetIsBounced,
            DropAs::TweetIsNullcast => FilteredReason::TweetIsNullcast,
            DropAs::ExclusiveTweet => FilteredReason::ExclusiveTweet,
            DropAs::NsfwHighPrecisionSafetyResult => FilteredReason::SafetyResult(SafetyResult {
                reason: Some(SafetyResultReason::NsfwHighPrecision),
                action: xai_visibility_filtering::models::Action::Drop(
                    xai_visibility_filtering::models::DropReason {},
                ),
            }),
            DropAs::NsfwViewerLoggedOut => {
                return DropReason::NsfwViewer(NsfwViewerDropReason::LoggedOut);
            }
            DropAs::NsfwViewerIsUnderage => {
                return DropReason::NsfwViewer(NsfwViewerDropReason::IsUnderage);
            }
            DropAs::NsfwViewerHasNoStatedAge => {
                return DropReason::NsfwViewer(NsfwViewerDropReason::HasNoStatedAge);
            }
            DropAs::LocalLawsWithheld => return DropReason::LocalLawsWithheld,
            DropAs::TrustedFriendsTweet => return DropReason::TrustedFriendsTweet,
        };
        DropReason::Legacy(legacy)
    }"#

engine_item actionRequirements r#"const fn requirements(&self) -> Hydrators {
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

engine_item complete r#"fn complete(&self, context: &RuleContext<'_>) -> Option<Contribution> {
        let required = self.requirements();
        let ctx = context.narrow(required);
        match self {
            Self::Drop(reason) => Some(Contribution::Withholding(Withholding::Drop(
                reason.reason(),
            ))),
            Self::Tombstone(reason) => {
                Some(Contribution::Withholding(Withholding::Tombstone(*reason)))
            }
            Self::MediaRestriction(restriction) => Some(Contribution::Media(restriction.clone())),
            Self::LimitedEngagement(reason) => Some(Contribution::Engagement(*reason)),
            Self::SoftIntervention(notice) => ctx.post(Hydrator::TweetSafetyLabels).map(|post| {
                Contribution::Notice(Notice::SoftIntervention(fosnr_reason(
                    *notice,
                    &post.safety_labels,
                )))
            }),
            Self::Appealable(violations) => ctx
                .post(Hydrator::TweetSafetyLabels)
                .and_then(|post| appeal(violations, &post.safety_labels))
                .map(Contribution::Notice),
            Self::LabelInterstitial(kind) => ctx
                .post(Hydrator::TweetSafetyLabels)
                .and_then(|post| match kind {
                    LabelInterstitialSpec::PublicInterest => public_interest(&post.safety_labels),
                    LabelInterstitialSpec::EmergencyDynamic => {
                        emergency_dynamic(&post.safety_labels)
                    }
                })
                .map(Contribution::LabelInterstitial),
        }
    }"#

engine_item actionKind r#"const fn kind(&self) -> ActionKind {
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

engine_item resolvesTrue r#"fn resolves_true(self) -> bool {
        matches!(self, Truth::True | Truth::Unknown { default: true, .. })
    }"#

engine_item truthAnd r#"fn and(self, other: Self) -> Self {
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

engine_item truthOr r#"fn or(self, other: Self) -> Self {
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

engine_item truthNot r#"fn not(self) -> Self {
        match self {
            Truth::True => Truth::False,
            Truth::False => Truth::True,
            Truth::Unknown { default, failed } => Truth::Unknown {
                default: !default,
                failed,
            },
        }
    }"#

/-! ### `visibility-filtering/rules/context.rs` -/

engine_item forPost r#"fn for_post(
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

engine_item forPostAuthor r#"fn for_post_author(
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

engine_item narrow r#"fn narrow(&self, required: Hydrators) -> Self {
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

engine_item ctxFailed r#"fn failed(&self) -> Hydrators {
        self.failed
    }"#

engine_item viewerId r#"fn viewer_id(&self) -> Option<u64> {
        self.viewer.viewer.user_id()
    }"#

engine_item placement r#"fn placement(&self) -> Placement {
        self.placement
    }"#

engine_item authorRaw r#"fn author_raw(&self) -> &'a UserEntity {
        self.author
    }"#

engine_item postRaw r#"fn post_raw(&self) -> Option<&'a PostEntity> {
        self.post
    }"#

engine_item edgesRaw r#"fn edges_raw(&self) -> EdgeSet {
        self.edges
    }"#

/-! ### `visibility-filtering/hydration/hydrator.rs` -/

engine_item hydratorsEmpty r#"const fn empty() -> Self {
        Self(0)
    }"#

engine_item hydratorsUnion r#"const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }"#

engine_item hydratorsIntersection r#"const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }"#

engine_item hydratorsIsEmpty r#"const fn is_empty(self) -> bool {
        self.0 == 0
    }"#

engine_item mustHave r#"const fn must_have(self) -> Self {
        self.intersection(MUST_HAVE)
    }"#

engine_item hasMustHave r#"const fn has_must_have(self) -> bool {
        !self.must_have().is_empty()
    }"#

/-! ### `visibility-filtering/models/verdict.rs` -/

engine_item withholdingKind r#"const fn kind(&self) -> ActionKind {
        match self {
            Self::Drop(_) => ActionKind::Drop,
            Self::Tombstone(_) => ActionKind::Tombstone,
        }
    }"#

engine_item noticeKind r#"const fn kind(&self) -> ActionKind {
        match self {
            Self::SoftIntervention(_) => ActionKind::SoftIntervention,
            Self::Appealable(_) => ActionKind::Appealable,
        }
    }"#

engine_item limitedNew r#"fn new(reason: LimitedEngagementReason) -> Self {
        Self {
            first: reason,
            rest: Vec::new(),
        }
    }"#

end DecisionProof.Src
