import FilterMissingProof.Reader

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0). Each item keeps the text, parses it in Lean, and proves
that the parser maps that text to the syntax tree used by the theorems. `rust_item` is the reader of `Bridge`, `missing_item` that of `Reader.lean`.
-/
namespace FilterMissing.Src
set_option maxRecDepth 100000

-- home-mixer/filters/zero_fav_codivert_filter.rs
rust_item isZeroFavOnly r##"fn is_zero_fav_only(c: &PostCandidate) -> bool {
    c.served_type == Some(ServedType::ForYouPhoenixRetrievalZeroFav)
        && c.retrieval_sources
            .iter()
            .all(|s| s.served_type == ServedType::ForYouPhoenixRetrievalZeroFav)
}"##

-- home-mixer/filters/new_user_min_engagement_filter.rs
missing_item satisfiesCondition r##"fn satisfies_condition(candidate: &PostCandidate, cond: Condition) -> bool {
    let Some(numerator) = raw_metric_value(candidate, cond.metric) else {
        return true;
    };
    let value = match cond.mode {
        Mode::Count => numerator,
        Mode::PerView => {
            if cond.metric == Metric::View {
                numerator
            } else {
                let Some(views) = candidate.view_count else {
                    return true;
                };
                if views == 0 {
                    return false;
                }
                numerator / views as f64
            }
        }
        Mode::PerFav => {
            if cond.metric == Metric::Fav {
                numerator
            } else {
                let Some(favs) = candidate.fav_count else {
                    return true;
                };
                if favs <= 0 {
                    return false;
                }
                numerator / favs as f64
            }
        }
    };
    cond.op.matches(value, cond.threshold)
}"##

-- home-mixer/filters/new_user_min_engagement_filter.rs
missing_item rawMetricValue r##"fn raw_metric_value(candidate: &PostCandidate, metric: Metric) -> Option<f64> {
    match metric {
        Metric::Fav => Some(candidate.fav_count? as f64),
        Metric::Reply => Some(candidate.reply_count? as f64),
        Metric::Repost => Some(candidate.repost_count? as f64),
        Metric::Quote => Some(candidate.quote_count? as f64),
        Metric::Engagement => Some(engagement_sum(candidate)? as f64),
        Metric::View => Some(candidate.view_count? as f64),
        Metric::Report => Some(candidate.post_engagement_counts.as_deref()?.report_count as f64),
        Metric::NotInterested => Some(
            candidate
                .post_engagement_counts
                .as_deref()?
                .not_interested_count as f64,
        ),
    }
}"##

-- home-mixer/filters/new_user_min_engagement_filter.rs
rust_item engagementSum r##"fn engagement_sum(candidate: &PostCandidate) -> Option<i64> {
    let fav = candidate.fav_count?;
    Some(
        fav + candidate.reply_count.unwrap_or(0)
            + candidate.repost_count.unwrap_or(0)
            + candidate.quote_count.unwrap_or(0),
    )
}"##

end FilterMissing.Src
