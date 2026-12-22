import PathProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/ReplyContext.py`
compares it with upstream byte for byte. The two `enable` methods are already in `Activation.Src`, and `update` of the
hydrator is `HydrationProof.Published.followingRepliedUsersUpdate`.
-/
namespace ReplyProof.Src

-- home-mixer/sources/thunder_source.rs
rust_item capiDecider r##"pub const THUNDER_CAPI_DECIDER: &str = "enable_thunder_capi_home_mixer";"##

path_item source r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<PostCandidate>, String> {
        let following_list = &query.user_features.followed_user_ids;
        let excluded_ids = query.seen_ids.to_vec();
        let following_user_ids: Vec<u64> = following_list.iter().map(|&id| id as u64).collect();

        let request = GetInNetworkPostsRequest {
            user_id: query.user_id,
            following_user_ids,
            max_results: quality_factor::apply(query.params.get(ThunderMaxResults)),
            exclude_tweet_ids: excluded_ids,
            algorithm: query.params.get(ThunderAlgorithm),
            debug: false,
            is_video_request: false,
            per_author_limits: None,
        };

        let capi = self.thunder_capi_client.as_ref().filter(|_| {
            query
                .decider
                .as_ref()
                .is_some_and(|d| d.enabled(THUNDER_CAPI_DECIDER))
        });
        let posts = if let Some(capi) = capi {
            capi.get_in_network_posts(request)
                .await
                .map_err(|e| format!("ThunderSource(capi): {e}"))?
                .posts
        } else {
            let channel = self
                .thunder_client
                .get_random_channel()
                .ok_or_else(|| "ThunderSource: no available channel".to_string())?;

            let mut client = InNetworkPostsServiceClient::new(channel.clone());
            client
                .get_in_network_posts(request)
                .await
                .map_err(|e| format!("ThunderSource: {}", e))?
                .into_inner()
                .posts
        };

        let replies: Vec<InNetworkReply> = posts
            .iter()
            .filter_map(|post| {
                post.in_reply_to_post_id.map(|reply_to_id| InNetworkReply {
                    author_id: post.author_id as u64,
                    in_reply_to_tweet_id: reply_to_id as u64,
                })
            })
            .collect();

        let _ = query.in_network_replies.set(replies);

        let candidates: Vec<PostCandidate> = posts
            .into_iter()
            .map(|post| {
                let in_reply_to_tweet_id = post
                    .in_reply_to_post_id
                    .and_then(|id| u64::try_from(id).ok());
                let conversation_id = post.conversation_id.and_then(|id| u64::try_from(id).ok());

                let mut ancestors = Vec::new();
                if let Some(reply_to) = in_reply_to_tweet_id {
                    ancestors.push(reply_to);
                    if let Some(root) = conversation_id.filter(|&root| root != reply_to) {
                        ancestors.push(root);
                    }
                }

                let served_type = if !query.in_network_only {
                    pb::ServedType::ForYouInNetwork
                } else {
                    pb::ServedType::RankedFollowing
                };

                let retweeted_tweet_id = post.source_post_id.and_then(|id| u64::try_from(id).ok());
                let retweeted_user_id = post.source_user_id.and_then(|id| u64::try_from(id).ok());

                PostCandidate {
                    tweet_id: post.post_id as u64,
                    author_id: post.author_id as u64,
                    in_reply_to_tweet_id,
                    retweeted_tweet_id,
                    retweeted_user_id,
                    ancestors,
                    served_type: Some(served_type),
                    retrieval_sources: vec![RetrievalSource::from_served_type(served_type)],
                    ..Default::default()
                }
            })
            .collect();

        Ok(candidates)
    }"##

-- home-mixer/candidate_hydrators/following_replied_users_hydrator.rs
rust_item viewerThreshold r##"const VIEWER_FOLLOWERS_THRESHOLD: i64 = 1000;"##

rust_item facepileMaxUsers r##"const FACEPILE_MAX_USERS: usize = 3;"##

path_item buildReplyAuthorMap r##"    fn build_reply_author_map(
        replies: &[InNetworkReply],
        excluded_author_ids: &FxHashSet<u64>,
    ) -> HashMap<u64, Vec<u64>> {
        let mut map: HashMap<u64, Vec<u64>> = HashMap::new();
        for reply in replies {
            if excluded_author_ids.contains(&reply.author_id) {
                continue;
            }
            map.entry(reply.in_reply_to_tweet_id)
                .or_default()
                .push(reply.author_id);
        }
        for authors in map.values_mut() {
            authors.sort_unstable();
            authors.dedup();
        }
        map
    }"##

path_item hydrate r##"    async fn hydrate(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let min_users = query
            .params
            .get(FollowingRepliedUsersFacepileMinUsers)
            .max(0) as usize;
        let max_posts = query
            .params
            .get(FollowingRepliedUsersFacepileMaxPosts)
            .max(0) as usize;

        let empty = Vec::new();
        let replies = query.in_network_replies.get().unwrap_or(&empty);

        let excluded_author_ids: FxHashSet<u64> = query
            .user_features
            .blocked_user_ids
            .iter()
            .chain(query.user_features.muted_user_ids.iter())
            .map(|&id| id as u64)
            .collect();

        let reply_author_map = Self::build_reply_author_map(replies, &excluded_author_ids);

        let mut results = Vec::with_capacity(candidates.len());
        let mut selected_count: usize = 0;

        for candidate in candidates {
            let is_root_tweet = candidate.in_reply_to_tweet_id.is_none();

            let authors: Vec<u64> = reply_author_map
                .get(&candidate.tweet_id)
                .map(|ids| {
                    ids.iter()
                        .copied()
                        .filter(|&aid| aid != candidate.author_id)
                        .collect()
                })
                .unwrap_or_default();

            let eligible = is_root_tweet && authors.len() >= min_users;
            let user_ids = if eligible && selected_count < max_posts {
                selected_count += 1;
                authors.into_iter().take(FACEPILE_MAX_USERS).collect()
            } else {
                vec![]
            };

            results.push(Ok(PostCandidate {
                following_replied_user_ids: user_ids,
                ..Default::default()
            }));
        }

        results
    }"##

end ReplyProof.Src
