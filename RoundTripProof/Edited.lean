import LocalValueProof.Source
import ReplyPathProof.Syntax

/-!
Texts that upstream does not have: one change in each. `RoundTripProof/Edits.lean` shows what they do to a whole run, and `checks/RankRoundTrip.py` makes the same
changes in the Rust files. They are made of texts from xai-org/x-algorithm at `706805eb64838b32149655d53aad106794f71122` (Apache-2.0).
-/
namespace RoundTripProof.Edited
set_option maxRecDepth 100000

-- The home mixer asks for a repost under the id of the original.
read_item askOriginal r##"    fn candidate(
        &self,
        c: &PostCandidate,
        local: &PostCandidate,
        topics: Option<&PostTopics>,
        labels: PostLabels,
    ) -> pb::RankCandidate {
        let mut out = pb::RankCandidate {
            tweet_id: c.retweeted_tweet_id.unwrap_or(c.tweet_id),
            author_id: c.author_id,
            retweeted_tweet_id: c.retweeted_tweet_id.unwrap_or(0),
            score: local.score,
            in_network: c.in_network.unwrap_or(false),
            is_retweet: c.retweeted_tweet_id.is_some(),
            is_reply: c.in_reply_to_tweet_id.is_some(),
            is_mutual_follow_author: c.is_mutual_follow_author == Some(true),
            cold_start_lift_to_rank: local.cold_start_lift_to_rank,
            min_video_duration_ms: c.min_video_duration_ms,
            phoenix_scores: Some(phoenix_scores_proto(&c.phoenix_scores)),
            weighted_score: if self.omit_cached_weighted_score {
                None
            } else {
                c.weighted_score
            },
            semantic_ids: c.semantic_ids.clone().unwrap_or_default(),
            ..Default::default()
        };
        if self.engagement_counts {
            out.fav_count = c.fav_count;
            out.repost_count = c.repost_count;
        }
        let content_dedup =
            self.content_dedup_inputs && (c.quoted_tweet_id.is_some() || c.content_media.is_some());
        if self.debias || self.pacing || topics.is_some() || labels.any() || content_dedup {
            out.experiment_payload = candidate_payload(
                c,
                self.debias,
                self.pacing,
                self.content_dedup_inputs,
                topics,
                labels,
            )
            .into();
        }
        out
    }"##

-- The home mixer sends the score that the post had before this scorer.
read_item askStale r##"    fn candidate(
        &self,
        c: &PostCandidate,
        local: &PostCandidate,
        topics: Option<&PostTopics>,
        labels: PostLabels,
    ) -> pb::RankCandidate {
        let mut out = pb::RankCandidate {
            tweet_id: c.tweet_id,
            author_id: c.author_id,
            retweeted_tweet_id: c.retweeted_tweet_id.unwrap_or(0),
            score: c.score,
            in_network: c.in_network.unwrap_or(false),
            is_retweet: c.retweeted_tweet_id.is_some(),
            is_reply: c.in_reply_to_tweet_id.is_some(),
            is_mutual_follow_author: c.is_mutual_follow_author == Some(true),
            cold_start_lift_to_rank: local.cold_start_lift_to_rank,
            min_video_duration_ms: c.min_video_duration_ms,
            phoenix_scores: Some(phoenix_scores_proto(&c.phoenix_scores)),
            weighted_score: if self.omit_cached_weighted_score {
                None
            } else {
                c.weighted_score
            },
            semantic_ids: c.semantic_ids.clone().unwrap_or_default(),
            ..Default::default()
        };
        if self.engagement_counts {
            out.fav_count = c.fav_count;
            out.repost_count = c.repost_count;
        }
        let content_dedup =
            self.content_dedup_inputs && (c.quoted_tweet_id.is_some() || c.content_media.is_some());
        if self.debias || self.pacing || topics.is_some() || labels.any() || content_dedup {
            out.experiment_payload = candidate_payload(
                c,
                self.debias,
                self.pacing,
                self.content_dedup_inputs,
                topics,
                labels,
            )
            .into();
        }
        out
    }"##

-- The ranker answers for a repost under the id of the original.
reply_item answerOriginal r##"fn ranked_candidates(
    req: &RankRequest,
    final_scores: Vec<f64>,
    value_model: Option<&ValueModelOutput>,
) -> Vec<RankedCandidate> {
    let weighted = value_model;
    req.candidates
        .iter()
        .zip(final_scores)
        .enumerate()
        .map(|(i, (c, score))| RankedCandidate {
            tweet_id: if c.is_retweet { c.retweeted_tweet_id } else { c.tweet_id },
            score,
            weighted_score: weighted.map(|vm| vm.weighted[i]),
            top_heads: weighted
                .and_then(|vm| vm.top_heads.as_ref())
                .map(|heads| heads[i].clone())
                .unwrap_or_default(),
        })
        .collect()
}"##

-- The ranker leaves out the row of the last post.
reply_item dropLast r##"fn ranked_candidates(
    req: &RankRequest,
    final_scores: Vec<f64>,
    value_model: Option<&ValueModelOutput>,
) -> Vec<RankedCandidate> {
    let weighted = value_model;
    req.candidates
        .iter()
        .zip(final_scores)
        .take(req.candidates.len() - 1)
        .enumerate()
        .map(|(i, (c, score))| RankedCandidate {
            tweet_id: c.tweet_id,
            score,
            weighted_score: weighted.map(|vm| vm.weighted[i]),
            top_heads: weighted
                .and_then(|vm| vm.top_heads.as_ref())
                .map(|heads| heads[i].clone())
                .unwrap_or_default(),
        })
        .collect()
}"##

end RoundTripProof.Edited
