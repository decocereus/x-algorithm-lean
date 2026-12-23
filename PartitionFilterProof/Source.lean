import PartitionFilterProof.Reader

/-!
The `impl Filter` blocks of 19 filters of xai-org/x-algorithm at commit 706805eb64838b32149655d53aad106794f71122, copied without changes. They are upstream's text, under its
Apache License 2.0. `checks/PartitionFilters.py` compares them with upstream byte for byte. The line above each text names its file.

These are the filters before the scorers in `PhoenixCandidatePipeline`, in the order of its constructor, without the three that `EarlySelectionProof` treats.
-/
namespace PartitionFilterProof.Src

-- home-mixer/filters/zero_fav_codivert_filter.rs
def zeroFavCodivertFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for ZeroFavCodivertFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(ViewerZeroFavCodivertIsTreatment)
    }

    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let mut bucket_by_author = HashMap::<u64, AuthorBucket>::new();
        let mut counts = [0u64; AuthorBucket::ALL.len()];
        let (kept, removed): (Vec<_>, Vec<_>) = candidates.into_iter().partition(|c| {
            let bucket = *bucket_by_author
                .entry(c.author_id)
                .or_insert_with(|| self.author_bucket(c.author_id));
            if !is_zero_fav_only(c) {
                return true;
            }
            counts[bucket as usize] += 1;
            bucket == AuthorBucket::Treatment
        });

        if let Some(receiver) = global_stats_receiver() {
            let mut unique_authors = [0u64; AuthorBucket::ALL.len()];
            for bucket in bucket_by_author.values() {
                unique_authors[*bucket as usize] += 1;
            }
            for bucket in AuthorBucket::ALL {
                let labels = [("author_bucket", bucket.label())];
                let value = counts[bucket as usize];
                if value > 0 {
                    receiver.incr(METRIC, &labels, value);
                }
                receiver.observe_vm(
                    &format!("{METRIC}.UniqueAuthors"),
                    &labels,
                    unique_authors[bucket as usize] as f64,
                );
            }
        }

        FilterResult { kept, removed }
    }
}"##

-- home-mixer/filters/core_data_hydration_filter.rs
def coreDataHydrationFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for CoreDataHydrationFilter {
    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        FilterResult::partition(candidates, |c| c.author_id != 0)
    }
}"##

-- home-mixer/filters/new_user_soft_nsfw_filter.rs
def newUserSoftNsfwFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for NewUserSoftNsfwFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        new_user_soft_nsfw_filter_enabled(query)
    }

    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        FilterResult::partition(candidates, |c| !is_labeled_soft_nsfw_out_of_network(c))
    }
}"##

-- home-mixer/filters/non_nsfw_consumer_soft_nsfw_filter.rs
def nonNsfwConsumerSoftNsfwFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for NonNsfwConsumerSoftNsfwFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        non_nsfw_consumer_soft_nsfw_filter_enabled(query)
    }

    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        FilterResult::partition(candidates, |c| {
            !(c.in_network == Some(false) && c.soft_nsfw == Some(true))
        })
    }
}"##

-- home-mixer/filters/age_filter.rs
def ageFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for AgeFilter {
    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let now = SystemTime::now();
        let max_age = self.max_age;
        FilterResult::partition(candidates, |c| {
            time_from_id_opt(c.tweet_id)
                .and_then(|created| now.duration_since(created).ok())
                .is_some_and(|age| age <= max_age)
        })
    }
}"##

-- home-mixer/filters/self_tweet_filter.rs
def selfTweetFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for SelfTweetFilter {
    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let viewer_id = query.user_id;
        FilterResult::partition(candidates, |c| c.author_id != viewer_id)
    }
}"##

-- home-mixer/filters/oon_nsfw_simclusters_filter.rs
def oonNsfwSimclustersFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for OONNsfwSimclustersFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableSimclustersSource)
    }

    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        FilterResult::partition(candidates, |c| {
            !(c.served_type == Some(ServedType::ForYouSimclusters)
                && c.in_network == Some(false)
                && c.nsfw_author == Some(true))
        })
    }
}"##

-- home-mixer/filters/ineligible_subscription_filter.rs
def ineligibleSubscriptionFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for IneligibleSubscriptionFilter {
    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let subscribed_user_ids: HashSet<u64> = query
            .user_features
            .subscribed_user_ids
            .iter()
            .map(|id| *id as u64)
            .collect();

        FilterResult::partition(candidates, |candidate| {
            match candidate.subscription_author_id {
                Some(author_id) => subscribed_user_ids.contains(&author_id),
                None => true,
            }
        })
    }
}"##

-- home-mixer/filters/previously_seen_posts_filter.rs
def previouslySeenPostsFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for PreviouslySeenPostsFilter {
    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let own_filters = bloom_filters(&query.bloom_filter_entries);
        let cross_account_filters = bloom_filters(&query.cross_account_bloom_filter_entries);
        let exemption = query.params.get(CrossAccountSeenInNetworkExemption);

        let seen_ids: HashSet<u64> = query.seen_ids.iter().copied().collect();

        FilterResult::partition(candidates, |c| {
            let check_cross_account = !exempt_from_cross_account(c, &exemption);
            !related_post_ids_iter(c).any(|post_id| {
                seen_ids.contains(&post_id)
                    || own_filters.iter().any(|filter| filter.may_contain(post_id))
                    || (check_cross_account
                        && cross_account_filters
                            .iter()
                            .any(|filter| filter.may_contain(post_id)))
            })
        })
    }
}"##

-- home-mixer/filters/previously_seen_posts_backup_filter.rs
def previouslySeenPostsBackupFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for PreviouslySeenPostsBackupFilter {
    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        if query.impressed_post_ids.is_empty() {
            return FilterResult {
                kept: candidates,
                removed: Vec::new(),
            };
        }

        let impressed_ids: HashSet<u64> = query.impressed_post_ids.iter().copied().collect();

        FilterResult::partition(candidates, |c| {
            !related_post_ids_iter(c).any(|id| impressed_ids.contains(&id))
        })
    }
}"##

-- home-mixer/filters/previously_served_posts_filter.rs
def previouslyServedPostsFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for PreviouslyServedPostsFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        let req_context = RequestContext::parse(&query.request_context);
        let enable_all = query.params.get(EnableServedFilterAllRequests);

        enable_all || (query.is_bottom_request && req_context != ForegroundTruncate)
    }

    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let served_ids: HashSet<u64> = query.served_ids.iter().copied().collect();

        FilterResult::partition(candidates, |c| {
            !related_post_ids_iter(c).any(|id| served_ids.contains(&id))
        })
    }
}"##

-- home-mixer/filters/viewer_muted_keyword_filter.rs
def viewerMutedKeywordFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for ViewerMutedKeywordFilter {
    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let muted_keywords = &query.user_features.muted_keywords;

        if muted_keywords.is_empty() {
            return FilterResult {
                kept: candidates,
                removed: vec![],
            };
        }

        let tokenizer = Arc::clone(&self.tokenizer);
        tokio::task::block_in_place(|| {
            let token_sequences: Vec<TokenSequence> = muted_keywords
                .iter()
                .map(|k| tokenizer.tokenize(k))
                .collect();
            let user_mutes = UserMutes::new(token_sequences);
            let matcher = MatchTweetGroup::new(user_mutes);
            let use_ascii_prefilter = matcher.ascii_prefilter_can_reject();

            FilterResult::partition(candidates, |candidate| {
                let text = candidate.tweet_text.as_str();
                if use_ascii_prefilter && !matcher.may_match_ascii_text(text) {
                    return true;
                }
                !matcher.matches(&tokenizer.tokenize(text))
            })
        })
    }
}"##

-- home-mixer/filters/author_socialgraph_filter.rs
def authorSocialgraphFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for AuthorSocialgraphFilter {
    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let viewer_blocked_user_ids: FxHashSet<i64> = query
            .user_features
            .blocked_user_ids
            .iter()
            .copied()
            .collect();
        let viewer_muted_user_ids: FxHashSet<i64> =
            query.user_features.muted_user_ids.iter().copied().collect();

        FilterResult::partition(candidates, |candidate| {
            let author_id = candidate.author_id as i64;
            let muted = viewer_muted_user_ids.contains(&author_id);
            let blocked = viewer_blocked_user_ids.contains(&author_id);
            let author_blocks_viewer = candidate.author_blocks_viewer.unwrap_or(false);

            let quoted_author_blocks_viewer =
                candidate.quoted_author_blocks_viewer.unwrap_or(false);
            let viewer_blocks_quoted_author = candidate
                .quoted_user_id
                .map(|uid| viewer_blocked_user_ids.contains(&(uid as i64)))
                .unwrap_or(false);

            let viewer_blocks_retweeted_user = candidate
                .retweeted_user_id
                .map(|uid| viewer_blocked_user_ids.contains(&(uid as i64)))
                .unwrap_or(false);

            !(muted
                || blocked
                || author_blocks_viewer
                || quoted_author_blocks_viewer
                || viewer_blocks_quoted_author
                || viewer_blocks_retweeted_user)
        })
    }
}"##

-- home-mixer/filters/video_filter.rs
def videoFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for VideoFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.exclude_videos
    }

    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        FilterResult::partition(candidates, |c| !has_video(c))
    }
}"##

-- home-mixer/filters/topic_ids_filter.rs
def topicIdsFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for TopicIdsFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.is_topic_request() || query.has_excluded_topics()
    }

    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let (mut kept, mut removed) = if query.is_topic_request() {
            let query_topic_ids: HashSet<i64> = query.topic_ids.iter().copied().collect();
            let expanded = TopicIdExpansion::expand(&query_topic_ids);

            if query.is_bulk_topic_request() {
                let all_topic_ids = TopicIdExpansion::all_production_topic_ids();
                let excluded: HashSet<i64> = all_topic_ids.difference(&expanded).copied().collect();

                let (kept, removed): (Vec<_>, Vec<_>) =
                    candidates
                        .into_iter()
                        .partition(|c| match &c.filtered_topic_ids {
                            Some(candidate_topics) if !candidate_topics.is_empty() => {
                                !candidate_topics.iter().all(|tid| excluded.contains(tid))
                            }
                            _ => true,
                        });
                (kept, removed)
            } else {
                let supertopic_expanded: HashMap<i64, HashSet<i64>> = query
                    .topic_ids
                    .iter()
                    .map(|&tid| (tid, TopicIdExpansion::expand_supertopic(tid)))
                    .collect();

                let (kept, removed): (Vec<_>, Vec<_>) = candidates.into_iter().partition(|c| {
                    let exp_topics = c.filtered_topic_ids.as_deref().unwrap_or(&[]);
                    let unf_topics = c.unfiltered_topic_ids.as_deref().unwrap_or(&[]);

                    query.topic_ids.iter().any(|&tid| {
                        let tid_expanded = match TopicIdExpansion::category_ids(tid) {
                            Some(ids) => ids,
                            None => std::slice::from_ref(&tid),
                        };

                        let path1 = exp_topics.iter().any(|et| tid_expanded.contains(et));

                        if path1 {
                            return true;
                        }

                        if let Some(st_ids) = supertopic_expanded.get(&tid) {
                            let unf_has_topic =
                                unf_topics.iter().any(|ut| tid_expanded.contains(ut));
                            let exp_has_supertopic =
                                exp_topics.iter().any(|et| st_ids.contains(et));
                            unf_has_topic && exp_has_supertopic
                        } else {
                            false
                        }
                    })
                });
                (kept, removed)
            }
        } else {
            (candidates, vec![])
        };

        if query.has_excluded_topics() {
            if let Some(receiver) = global_stats_receiver() {
                for &tid in &query.excluded_topic_ids {
                    let tid_str = tid.to_string();
                    receiver.incr(EXCLUDED_TOPIC_METRIC, &[("topic_id", &tid_str)], 1);
                }
            }
            let excluded_ids: HashSet<i64> = query.excluded_topic_ids.iter().copied().collect();
            let mut excluded_expanded = TopicIdExpansion::expand(&excluded_ids);
            excluded_expanded.extend(&excluded_ids);

            let (new_kept, new_removed): (Vec<_>, Vec<_>) =
                kept.into_iter().partition(|c| match &c.filtered_topic_ids {
                    Some(candidate_topics) if !candidate_topics.is_empty() => !candidate_topics
                        .iter()
                        .any(|tid| excluded_expanded.contains(tid)),
                    _ => false,
                });
            kept = new_kept;
            removed.extend(new_removed);
        }

        FilterResult { kept, removed }
    }
}"##

-- home-mixer/filters/new_user_min_engagement_filter.rs
def newUserMinEngagementFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for NewUserMinEngagementFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableNewUserMinEngagementFilter)
            && (within_account_age(query) || within_resurrection_window(query))
    }

    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let conditions = resolve_conditions(query);
        if conditions.is_empty() {
            return FilterResult {
                kept: candidates,
                removed: Vec::new(),
            };
        }

        let mut drops = vec![0u64; conditions.len()];
        let result = FilterResult::partition(candidates, |c| {
            if c.in_network != Some(false) {
                return true;
            }
            let mut keep = true;
            for (cond, drop_count) in conditions.iter().zip(drops.iter_mut()) {
                if !satisfies_condition(c, *cond) {
                    *drop_count += 1;
                    keep = false;
                }
            }
            keep
        });
        emit_condition_drops(&conditions, &drops);
        result
    }
}"##

-- home-mixer/filters/inventory_holdout_filter.rs
def inventoryHoldoutFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for InventoryHoldoutFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableInventoryHoldout)
            && (query.params.get(InventoryHoldoutOriginalsPercent) > 0
                || query.params.get(InventoryHoldoutRepliesPercent) > 0
                || query.params.get(InventoryHoldoutRetweetsPercent) > 0)
    }

    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let viewer_id = query.user_id;
        let originals_pct = query.params.get(InventoryHoldoutOriginalsPercent).min(100);
        let replies_pct = query.params.get(InventoryHoldoutRepliesPercent).min(100);
        let retweets_pct = query.params.get(InventoryHoldoutRetweetsPercent).min(100);

        FilterResult::partition(candidates, |c| {
            let percent = match PostKind::of(c) {
                PostKind::Original => originals_pct,
                PostKind::Reply => replies_pct,
                PostKind::Retweet => retweets_pct,
            };
            !Self::is_held_out(c.get_original_tweet_id(), viewer_id, percent)
        })
    }
}"##

-- home-mixer/filters/fav_holdout_filter.rs
def favHoldoutFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for FavHoldoutFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableFavHoldout)
    }

    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let viewer_id = query.user_id;
        FilterResult::partition(candidates, |c| {
            let percent = Self::holdout_percent(c.fav_count);
            !InventoryHoldoutFilter::is_held_out(c.get_original_tweet_id(), viewer_id, percent)
        })
    }
}"##

-- home-mixer/filters/fair_share_ranking_filter.rs
def fairShareRankingFilter : String := r##"impl Filter<ScoredPostsQuery, PostCandidate> for FairShareRankingFilter {
    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        if !query.params.get(EnableFairShareRanking)
            || query.has_cached_posts
            || query.scoring_sequence.is_none()
        {
            return false;
        }
        !query
            .decider
            .as_ref()
            .is_some_and(|decider| decider.enabled(PHOENIX_RANKER_KILL_SWITCH_DECIDER))
    }

    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let budget = query.params.get(PhoenixScoresResultSize) as usize;
        let mut selected = selection_mask(&candidates, budget).into_iter();
        FilterResult::partition(candidates, |_| selected.next().unwrap_or(false))
    }
}"##

/-- The texts, in the order of the constructor. -/
def published : List String :=
  [zeroFavCodivertFilter, coreDataHydrationFilter, newUserSoftNsfwFilter, nonNsfwConsumerSoftNsfwFilter, ageFilter, selfTweetFilter,
   oonNsfwSimclustersFilter, ineligibleSubscriptionFilter, previouslySeenPostsFilter, previouslySeenPostsBackupFilter,
   previouslyServedPostsFilter, viewerMutedKeywordFilter, authorSocialgraphFilter, videoFilter, topicIdsFilter, newUserMinEngagementFilter,
   inventoryHoldoutFilter, favHoldoutFilter, fairShareRankingFilter]
end PartitionFilterProof.Src
