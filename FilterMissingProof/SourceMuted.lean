import FilterMissingProof.Reader

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0). Each item keeps the text, parses it in Lean, and proves
that the parser maps that text to the syntax tree used by the theorems. `rust_item` is the reader of `Bridge`, `missing_item` that of `Reader.lean`.
-/
namespace FilterMissing.Src
set_option maxRecDepth 100000

-- home-mixer/filters/viewer_muted_keyword_filter.rs
missing_item viewerMutedFilter r##"    fn filter(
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
    }"##

-- home-mixer/filters/following_viewer_muted_keyword_filter.rs
missing_item followingMutedFilter r##"    fn filter(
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
            let matcher = MatchTweetGroup::new(UserMutes::new(token_sequences));
            let use_ascii_prefilter = matcher.ascii_prefilter_can_reject();
            FilterResult::partition(candidates, |candidate| {
                !candidate_matches(candidate, &tokenizer, &matcher, use_ascii_prefilter)
            })
        })
    }"##

-- home-mixer/filters/following_viewer_muted_keyword_filter.rs
rust_item candidateMatches r##"fn candidate_matches(
    candidate: &PostCandidate,
    tokenizer: &TweetTokenizer,
    matcher: &MatchTweetGroup,
    use_ascii_prefilter: bool,
) -> bool {
    std::iter::once(candidate.tweet_text.as_str())
        .chain(candidate.quoted_tweet_text.as_deref())
        .chain(candidate.ancestor_texts.values().map(String::as_str))
        .filter(|text| !text.is_empty())
        .any(|text| {
            if use_ascii_prefilter && !matcher.may_match_ascii_text(text) {
                return false;
            }
            matcher.matches(&tokenizer.tokenize(text))
        })
}"##

end FilterMissing.Src
