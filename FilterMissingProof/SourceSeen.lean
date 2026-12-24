import FilterMissingProof.Reader

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0). Each item keeps the text, parses it in Lean, and proves
that the parser maps that text to the syntax tree used by the theorems. `rust_item` is the reader of `Bridge`, `missing_item` that of `Reader.lean`.
-/
namespace FilterMissing.Src
set_option maxRecDepth 100000

-- home-mixer/filters/previously_seen_posts_filter.rs
rust_item previouslySeenFilter r##"    fn filter(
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
    }"##

-- home-mixer/filters/previously_seen_posts_filter.rs
rust_item exemptFromCrossAccount r##"fn exempt_from_cross_account(candidate: &PostCandidate, exemption: &str) -> bool {
    candidate.in_network == Some(true)
        && match exemption {
            "all" => true,
            "original_posts" => candidate.retweeted_tweet_id.is_none(),
            _ => false,
        }
}"##

-- home-mixer/filters/previously_seen_posts_filter.rs
rust_item bloomFilters r##"fn bloom_filters(entries: &[ImpressionBloomFilterEntry]) -> Vec<BloomFilter<'_>> {
    entries
        .iter()
        .map(|e| BloomFilter::from_parts(e.size_cap, e.false_positive_rate, &e.bloom_filter))
        .collect()
}"##

end FilterMissing.Src
