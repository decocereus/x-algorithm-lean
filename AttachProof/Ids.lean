import AttachProof.Model

/-!
# Which ids are sent, and which come back

`PhoenixScorer` looks things up under the **original** id of a post and `VMRanker` under its **own** id. This file is about the ids on the other side:
what Home Mixer sends to Phoenix and to the ranker, and what the published ranker answers.

The three texts are parsed whole. `ranked_candidates` is also run whole. The other two build large structs from many fields, and most of those
need unpublished types. So only the expression of one field is run: `built` finds it in the parsed tree. It gives nothing if the function does
anything with the struct afterwards that could change that field. Nothing is said about the other fields.

`AttachProof/Sent.lean` has the theorems. The path from a request to an answer is not in them. Phoenix's published server puts the `tweet_id`
that it was sent into each prediction (`xai-recsys-engine/src/python.rs`, read and not proved). The code in Phoenix that asks the ranker is
**not published**, so nothing is known about the ids in a ranking that Phoenix attaches.

The texts are excerpts of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), under the
Apache License 2.0. They are unchanged.
-/
namespace AttachProof.Src

-- home-mixer/models/candidate.rs

outcome_item tweetInfo r##"    fn as_tweet_info(
        &self,
        is_followed_by_viewer: bool,
        author_counts: bool,
    ) -> xai_recsys_proto::TweetInfo {
        let counts = self.post_engagement_counts.as_deref();
        xai_recsys_proto::TweetInfo {
            tweet_id: self.get_original_tweet_id(),
            author_id: self.get_original_author_id(),
            retweeting_tweet_id: if self.retweeted_tweet_id.is_some() {
                self.tweet_id
            } else {
                0
            },
            retweeting_author_id: if self.retweeted_user_id.is_some() {
                self.author_id
            } else {
                0
            },
            quoted_tweet_id: self.quoted_tweet_id.unwrap_or(0),
            quoted_author_id: self.quoted_user_id.unwrap_or(0),
            in_reply_to_tweet_id: self.in_reply_to_tweet_id.unwrap_or(0),
            is_author_followed_by_user: is_followed_by_viewer,
            safety_label_mask: if self.retweeted_user_id.is_none()
                && self.nsfw_author_phoenix.unwrap_or(false)
            {
                SAFETY_BIT_AUTHOR_NSFW
            } else {
                0
            },
            min_video_duration_ms: self.min_video_duration_ms.map(|ms| ms as u64).unwrap_or(0),
            fav_count: self.fav_count.unwrap_or(0) as u64,
            retweet_count: self.repost_count.unwrap_or(0) as u64,
            quote_count: self.quote_count.unwrap_or(0) as u64,
            reply_count: self.reply_count.unwrap_or(0) as u64,
            view_count: self.view_count.unwrap_or(0),
            bookmark_count: self.bookmark_count.unwrap_or(0) as u64,
            author_engagement_counts: self
                .author_engagement_counts
                .as_deref()
                .filter(|_| author_counts)
                .cloned(),
            not_interested_count: counts.map_or(0, |c| c.not_interested_count),
            linger_lt10s_count: counts.map_or(0, |c| c.linger_lt10s_count),
            linger_10_30s_count: counts.map_or(0, |c| c.linger_10_30s_count),
            linger_30_60s_count: counts.map_or(0, |c| c.linger_30_60s_count),
            linger_60_120s_count: counts.map_or(0, |c| c.linger_60_120s_count),
            linger_2_5min_count: counts.map_or(0, |c| c.linger_2_5min_count),
            linger_5min_plus_count: counts.map_or(0, |c| c.linger_5min_plus_count),
            video_quality_view_count: counts.map_or(0, |c| c.video_quality_view_count),
            share_count: counts.map_or(0, |c| c.share_count),
            report_count: counts.map_or(0, |c| c.report_count),
            click_count: counts.map_or(0, |c| c.click_count),
            view_count_on_home: counts.map_or(0, |c| c.view_count_on_home),
            language_code: xai_recsys_proto::language_code_string_to_enum(
                self.language_code.as_deref().unwrap_or(""),
            ) as i32,
            tweet_bool_features: Some(xai_recsys_proto::TweetBoolFeatures {
                has_media: self.has_media.unwrap_or(false),
                is_retweet: self.retweeted_tweet_id.is_some(),
                is_quote: self.quoted_tweet_id.is_some(),
                is_reply: self.in_reply_to_tweet_id.is_some(),
                ..Default::default()
            }),
            author_info: Some(xai_recsys_proto::AuthorInfo {
                author_id: self.get_original_author_id(),
                is_followed_by_user: is_followed_by_viewer,
                is_following_user: if self.retweeted_user_id.is_none() {
                    self.author_follows_viewer
                } else {
                    None
                },
                followers: if self.retweeted_user_id.is_none() {
                    self.author_followers_count.map(|c| c.max(0) as u64)
                } else {
                    None
                },
                account_age_secs: None,
            }),
            semantic_ids: self.semantic_ids.clone().unwrap_or_default(),
            content_features: Some(content_features::build(self)),
            quoted_content_features: content_features::build_quoted(self),
            ..Default::default()
        }
    }"##

-- home-mixer/scorers/vm_ranker_request.rs

outcome_item rankCandidate r##"    fn candidate(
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

-- vm-ranker/scoring/mod.rs

outcome_item rankedCandidates r##"fn ranked_candidates(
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
end AttachProof.Src

namespace AttachProof
open Bridge (Rs Val assoc)
open OutcomeProof (M Fn Env u64 usz optV fieldOf stuck)
variable {F : Type} (A : Services F)

/-! ## The expression of a field -/

/-- Whether an expression may use the variable `v`. A form that is not listed counts as a use. -/
def uses (v : String) : Rs → Bool
  | .var x => x == v
  | .nil | .int _ _ | .flt _ _ | .str _ | .bool _ | .path _ | .ty _ _ => false
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b => uses v a || uses v b
  | .mcall a _ _ b => uses v a || uses v b
  | .not a | .addr a | .deref a | .field a _ | .blk a | .semi a | .tup a | .cast a _ => uses v a
  | .ite a b c => uses v a || uses v b || uses v c
  | _ => true

/-- Whether statements leave the field `x` of `v` alone: they use `v` only to assign other fields. -/
def leaves (v x : String) : Rs → Bool
  | .assign (.field (.var w) y) e => (w != v || y != x) && !uses v e
  | .cons a b => leaves v x a && leaves v x b
  | .blk a | .semi a => leaves v x a
  | .ite c a b => !uses v c && leaves v x a && leaves v x b
  | .letS (.var w) _ e _ => w != v && !uses v e
  | e => !uses v e

/-- The expression of the field `x` in a struct literal. -/
def initOf (x : String) : Rs → Option Rs
  | .cons (.init f e) r => if f = x then some e else initOf x r
  | _ => none

/-- The rest of a body in which the variable `v` holds a struct with the fields `fs`, and which returns `v`. -/
def keeps (v x : String) (fs : Rs) : Rs → Option Rs
  | .cons (.var w) .nil => if w = v then initOf x fs else none
  | .cons s r => if leaves v x s then keeps v x fs r else none
  | _ => none

/-- **The expression that gives the field `x` of the returned struct.** -/
def built (x : String) : Rs → Option Rs
  | .fn _ _ _ (.blk ss) => go ss
  | _ => none
where
  go : Rs → Option Rs
    | .cons (.struct _ fs _) .nil => initOf x fs
    | .cons (.letS (.bindMut v) _ (.struct _ fs _) _) r => keeps v x fs r
    | .cons (.letS (.var _) _ _ _) r => go r
    | _ => none

/-- Its value. -/
def sentAs (text : Rs) (x : String) (s : Env F) : M F (Val F) := match built x text with
  | some e => closed (eval e (base A [("get_original_tweet_id", originalFn A)]) s)
  | none => stuck x

/-- `0` stands for no post. -/
def orZero : Option Nat → Val F
  | some n => u64 n
  | none => .int .lit 0

/-! ## What the published ranker answers -/

/-- `Iterator::zip` stops with the shorter list. -/
def zipFn : Fn F
  | [.list xs, .list ys] => pure (.list ((xs.zip ys).map fun x => .tup [x.1, x.2]))
  | _ => stuck "zip"
/-- `Option::unwrap_or_default` for a list. -/
def orEmptyFn : Fn F
  | [.some v] => pure v
  | [.none] => pure (.list [])
  | _ => stuck "unwrap_or_default"

/-- **The parsed `ranked_candidates`.** `zip` and `unwrap_or_default` are linked by hand. -/
def answeredFn : Fn F := callFn (base A [("zip", zipFn), ("unwrap_or_default", orEmptyFn)]) Src.rankedCandidates

/-- A candidate of a request: its id, and anything else. -/
structure Wanted (F : Type) where
  id : Nat
  rest : List (String × Val F) := []
def Wanted.enc (w : Wanted F) : Val F := .struct "RankCandidate" (("tweet_id", u64 w.id) :: w.rest)
def rankRequest (ws : List (Wanted F)) : Val F := .struct "RankRequest" [("candidates", .list (ws.map Wanted.enc))]

/-- What the ranker's value model gives: a weighted score and perhaps the top heads for each candidate. -/
structure Valued (F : Type) where
  weighted : List F
  heads : Option (List (Val F)) := none
def Valued.enc (v : Valued F) : Val F := .struct "ValueModelOutput" [("weighted", .list (v.weighted.map .flt)), ("top_heads", optV .list v.heads)]

/-- Row `i` of the answer. -/
def rowOf (v : Option (Valued F)) (i : Nat) (id : Nat) (x : F) : Val F := .struct "RankedCandidate" [("tweet_id", u64 id), ("score", .flt x),
  ("weighted_score", optV .flt (v.bind (·.weighted[i]?))), ("top_heads", ((v.bind (·.heads)).bind (·[i]?)).getD (.list []))]
end AttachProof
