import CacheProof.Syntax

/-! Texts that upstream does not have: one change in each. `CacheProof.Changed` shows that they do something else. They are made of the
texts of `CacheProof/Source.lean`, so the same notice applies. -/
namespace CacheProof.Edited

-- Any score counts.
cache_item anyScore r##"    pub(crate) fn get_candidates_to_cache<'a>(
        query: &ScoredPostsQuery,
        selected: &'a [PostCandidate],
        non_selected: &'a [PostCandidate],
    ) -> Vec<&'a PostCandidate> {
        let (mut carousel_only, mut all_candidates): (Vec<&PostCandidate>, Vec<&PostCandidate>) =
            selected
                .iter()
                .chain(non_selected.iter())
                .filter(|c| c.weighted_score.is_some_and(|s| true))
                .partition(|c| c.carousel_only);
        all_candidates.sort_by(|a, b| {
            b.weighted_score
                .unwrap()
                .partial_cmp(&a.weighted_score.unwrap())
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        all_candidates.truncate(query.params.get(MaxPostsToCache));
        let scoring = CarouselScoring::from_query(query);
        carousel_only.sort_by(|a, b| scoring.rank(a, b));
        carousel_only.truncate(query.params.get(VideoCarouselExtraCandidates));
        all_candidates.extend(carousel_only);
        all_candidates
    }"##

-- Only what the selector picked.
cache_item pickedOnly r##"    pub(crate) fn get_candidates_to_cache<'a>(
        query: &ScoredPostsQuery,
        selected: &'a [PostCandidate],
        non_selected: &'a [PostCandidate],
    ) -> Vec<&'a PostCandidate> {
        let (mut carousel_only, mut all_candidates): (Vec<&PostCandidate>, Vec<&PostCandidate>) =
            selected
                .iter()
                .filter(|c| c.weighted_score.is_some_and(|s| s > 0.0))
                .partition(|c| c.carousel_only);
        all_candidates.sort_by(|a, b| {
            b.weighted_score
                .unwrap()
                .partial_cmp(&a.weighted_score.unwrap())
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        all_candidates.truncate(query.params.get(MaxPostsToCache));
        let scoring = CarouselScoring::from_query(query);
        carousel_only.sort_by(|a, b| scoring.rank(a, b));
        carousel_only.truncate(query.params.get(VideoCarouselExtraCandidates));
        all_candidates.extend(carousel_only);
        all_candidates
    }"##

-- The lowest scores come first.
cache_item lowest r##"    pub(crate) fn get_candidates_to_cache<'a>(
        query: &ScoredPostsQuery,
        selected: &'a [PostCandidate],
        non_selected: &'a [PostCandidate],
    ) -> Vec<&'a PostCandidate> {
        let (mut carousel_only, mut all_candidates): (Vec<&PostCandidate>, Vec<&PostCandidate>) =
            selected
                .iter()
                .chain(non_selected.iter())
                .filter(|c| c.weighted_score.is_some_and(|s| s > 0.0))
                .partition(|c| c.carousel_only);
        all_candidates.sort_by(|a, b| {
            a.weighted_score
                .unwrap()
                .partial_cmp(&b.weighted_score.unwrap())
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        all_candidates.truncate(query.params.get(MaxPostsToCache));
        let scoring = CarouselScoring::from_query(query);
        carousel_only.sort_by(|a, b| scoring.rank(a, b));
        carousel_only.truncate(query.params.get(VideoCarouselExtraCandidates));
        all_candidates.extend(carousel_only);
        all_candidates
    }"##

-- The posts for the carousel count for the limit of the others.
cache_item oneLimit r##"    pub(crate) fn get_candidates_to_cache<'a>(
        query: &ScoredPostsQuery,
        selected: &'a [PostCandidate],
        non_selected: &'a [PostCandidate],
    ) -> Vec<&'a PostCandidate> {
        let (mut carousel_only, mut all_candidates): (Vec<&PostCandidate>, Vec<&PostCandidate>) =
            selected
                .iter()
                .chain(non_selected.iter())
                .filter(|c| c.weighted_score.is_some_and(|s| s > 0.0))
                .partition(|c| c.carousel_only);
        all_candidates.sort_by(|a, b| {
            b.weighted_score
                .unwrap()
                .partial_cmp(&a.weighted_score.unwrap())
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let scoring = CarouselScoring::from_query(query);
        carousel_only.sort_by(|a, b| scoring.rank(a, b));
        carousel_only.truncate(query.params.get(VideoCarouselExtraCandidates));
        all_candidates.extend(carousel_only);
        all_candidates.truncate(query.params.get(MaxPostsToCache));
        all_candidates
    }"##

-- Only posts of the viewer count as in network.
cache_item ownOnly r##"    async fn fetch(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Result<Vec<bool>, String> {
        let followed_ids: FxHashSet<u64> = query
            .user_features
            .followed_user_ids
            .iter()
            .map(|&id| id as u64)
            .collect();
        Ok(candidates
            .iter()
            .map(|candidate| {
                candidate.author_id == query.user_id
            })
            .collect())
    }"##

-- The opposite is written.
cache_item othersMarked r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        in_network: Vec<bool>,
    ) {
        for (candidate, in_network) in candidates.iter_mut().zip(in_network) {
            candidate.in_network = Some(!in_network);
        }
    }"##

-- Posts for the carousel count for the 500, and the threshold is met by them.
cache_item carouselToo r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let cache_key = redis_client::cached_posts_key(
            query.user_id,
            &query.topic_ids,
            query.in_network_only,
            query.exclude_videos,
        );

        let start = Instant::now();
        let rescore = query.params.get(RescoreCachedPostsAlways);
        let fetch_critic = query.params.get(EnableCachedCritic) && !rescore;
        let posts_fut =
            tokio::time::timeout(REDIS_GET_TIMEOUT, self.redis_client.get(cache_key.clone()));
        let critic_fut = async {
            if !fetch_critic {
                return None;
            }
            match tokio::time::timeout(
                REDIS_GET_TIMEOUT,
                self.redis_client.get(cached_critic_key(&cache_key)),
            )
            .await
            {
                Ok(Ok(bytes)) if !bytes.is_empty() => Some(bytes),
                _ => None,
            }
        };
        let (posts_res, cached_critic_raw) = tokio::join!(posts_fut, critic_fut);
        let payload = match posts_res {
            Ok(Ok(bytes)) => bytes,
            Ok(Err(err)) => {
                warn!(
                    cache_key = %cache_key,
                    latency_ms = %start.elapsed().as_millis(),
                    error = %err,
                    "CachedPostsQueryHydrator redis GET error"
                );
                return Err(err.to_string());
            }
            Err(_) => {
                warn!(
                    cache_key = %cache_key,
                    latency_ms = %start.elapsed().as_millis(),
                    timeout_ms = %REDIS_GET_TIMEOUT.as_millis(),
                    "CachedPostsQueryHydrator redis GET timed out"
                );
                return Err(format!(
                    "Redis GET timed out after {}ms",
                    REDIS_GET_TIMEOUT.as_millis()
                ));
            }
        };

        if payload.is_empty() {
            return Ok(ScoredPostsQuery::default());
        }

        let decompressed = zstd::decode_all(payload.as_slice()).map_err(|err| err.to_string())?;
        let mut cached_posts: Vec<PostCandidate> =
            serde_json::from_slice(&decompressed).map_err(|err| err.to_string())?;
        if rescore {
            for post in &mut cached_posts {
                post.weighted_score = None;
            }
        }

        let has_cached_posts = cached_posts
            .iter()
            .count()
            >= MIN_CACHED_POSTS_THRESHOLD;

        let posts_pid = cached_posts
            .iter()
            .filter(|post| !post.carousel_only)
            .find_map(|post| post.prediction_request_id);
        let cached_critic_blob = if has_cached_posts {
            match (cached_critic_raw, posts_pid) {
                (Some(raw), Some(expected_pid)) => match unpack_cached_critic_entry(&raw) {
                    Some((blob_pid, blob)) if blob_pid == expected_pid => Some(blob),
                    _ => {
                        record_ranker_vm_rank("cached_stale_pid");
                        None
                    }
                },
                (Some(_), None) => {
                    record_ranker_vm_rank("cached_stale_pid");
                    None
                }
                _ => None,
            }
        } else {
            None
        };

        Ok(ScoredPostsQuery {
            cached_posts,
            has_cached_posts,
            rescore_cached_posts: has_cached_posts && rescore,
            cached_critic_blob,
            ..Default::default()
        })
    }"##

-- The score is cleared when it should stay, and stays when it should be cleared.
cache_item clearsOthers r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let cache_key = redis_client::cached_posts_key(
            query.user_id,
            &query.topic_ids,
            query.in_network_only,
            query.exclude_videos,
        );

        let start = Instant::now();
        let rescore = query.params.get(RescoreCachedPostsAlways);
        let fetch_critic = query.params.get(EnableCachedCritic) && !rescore;
        let posts_fut =
            tokio::time::timeout(REDIS_GET_TIMEOUT, self.redis_client.get(cache_key.clone()));
        let critic_fut = async {
            if !fetch_critic {
                return None;
            }
            match tokio::time::timeout(
                REDIS_GET_TIMEOUT,
                self.redis_client.get(cached_critic_key(&cache_key)),
            )
            .await
            {
                Ok(Ok(bytes)) if !bytes.is_empty() => Some(bytes),
                _ => None,
            }
        };
        let (posts_res, cached_critic_raw) = tokio::join!(posts_fut, critic_fut);
        let payload = match posts_res {
            Ok(Ok(bytes)) => bytes,
            Ok(Err(err)) => {
                warn!(
                    cache_key = %cache_key,
                    latency_ms = %start.elapsed().as_millis(),
                    error = %err,
                    "CachedPostsQueryHydrator redis GET error"
                );
                return Err(err.to_string());
            }
            Err(_) => {
                warn!(
                    cache_key = %cache_key,
                    latency_ms = %start.elapsed().as_millis(),
                    timeout_ms = %REDIS_GET_TIMEOUT.as_millis(),
                    "CachedPostsQueryHydrator redis GET timed out"
                );
                return Err(format!(
                    "Redis GET timed out after {}ms",
                    REDIS_GET_TIMEOUT.as_millis()
                ));
            }
        };

        if payload.is_empty() {
            return Ok(ScoredPostsQuery::default());
        }

        let decompressed = zstd::decode_all(payload.as_slice()).map_err(|err| err.to_string())?;
        let mut cached_posts: Vec<PostCandidate> =
            serde_json::from_slice(&decompressed).map_err(|err| err.to_string())?;
        if !rescore {
            for post in &mut cached_posts {
                post.weighted_score = None;
            }
        }

        let has_cached_posts = cached_posts
            .iter()
            .filter(|post| !post.carousel_only)
            .count()
            >= MIN_CACHED_POSTS_THRESHOLD;

        let posts_pid = cached_posts
            .iter()
            .filter(|post| !post.carousel_only)
            .find_map(|post| post.prediction_request_id);
        let cached_critic_blob = if has_cached_posts {
            match (cached_critic_raw, posts_pid) {
                (Some(raw), Some(expected_pid)) => match unpack_cached_critic_entry(&raw) {
                    Some((blob_pid, blob)) if blob_pid == expected_pid => Some(blob),
                    _ => {
                        record_ranker_vm_rank("cached_stale_pid");
                        None
                    }
                },
                (Some(_), None) => {
                    record_ranker_vm_rank("cached_stale_pid");
                    None
                }
                _ => None,
            }
        } else {
            None
        };

        Ok(ScoredPostsQuery {
            cached_posts,
            has_cached_posts,
            rescore_cached_posts: has_cached_posts && rescore,
            cached_critic_blob,
            ..Default::default()
        })
    }"##

-- The posts are written for an hour.
cache_item lateWrite r##"    async fn side_effect(
        &self,
        input: Arc<SideEffectInput<ScoredPostsQuery, PostCandidate>>,
    ) -> Result<(), String> {
        let user_id = input.query.user_id;

        let candidates_to_cache = Self::get_candidates_to_cache(
            &input.query,
            &input.selected_candidates,
            &input.non_selected_candidates,
        );

        let cache_key = redis_client::cached_posts_key(
            user_id,
            &input.query.topic_ids,
            input.query.in_network_only,
            input.query.exclude_videos,
        );
        let json_payload =
            serde_json::to_vec(&candidates_to_cache).map_err(|err| err.to_string())?;
        let uncompressed_size = json_payload.len();
        let compressed_payload = tokio::task::spawn_blocking(move || {
            zstd::encode_all(json_payload.as_slice(), ZSTD_COMPRESSION_LEVEL)
        })
        .await
        .map_err(|err| err.to_string())?
        .map_err(|err| err.to_string())?;

        tracing::debug!(
            user_id = user_id,
            count = candidates_to_cache.len(),
            cache_key = cache_key.clone(),
            uncompressed_size = uncompressed_size,
            compressed_size = compressed_payload.len(),
            "RedisPostCandidateCacheSideEffect caching candidates"
        );

        let cached_critic_enabled = input.query.params.get(EnableCachedCritic);
        let critic_blob = if cached_critic_enabled {
            input
                .selected_candidates
                .iter()
                .chain(&input.non_selected_candidates)
                .find_map(|c| {
                    c.ranker_vm_rank
                        .as_ref()
                        .filter(|r| !r.critic_cache_blob.is_empty())
                        .map(|r| r.critic_cache_blob.clone())
                })
        } else {
            None
        };

        let posts_write =
            self.redis_client
                .set_ex(cache_key.clone(), compressed_payload, 3600);
        let critic_write = async {
            if !cached_critic_enabled {
                return;
            }
            let key = cached_critic_key(&cache_key);
            match critic_blob {
                Some(blob) => {
                    let payload = pack_cached_critic_entry(input.query.prediction_id, &blob);
                    if let Err(err) = self
                        .redis_client
                        .set_ex(key.clone(), payload, REDIS_TTL_SECONDS)
                        .await
                    {
                        tracing::warn!(
                            cache_key = %key,
                            error = %err,
                            "RedisPostCandidateCacheSideEffect critic blob SET failed"
                        );
                    }
                }
                None => {
                    if let Err(err) = self.redis_client.del(key.clone()).await {
                        tracing::warn!(
                            cache_key = %key,
                            error = %err,
                            "RedisPostCandidateCacheSideEffect critic blob DEL failed"
                        );
                    }
                }
            }
        };
        let (posts_res, ()) = tokio::join!(posts_write, critic_write);
        posts_res.map_err(|err| err.to_string())
    }"##

end CacheProof.Edited
