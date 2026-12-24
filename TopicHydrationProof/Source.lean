import TopicHydrationProof.Reader

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0): `enable`, `experiment` and `apply` of `FilteredTopicsHydrator`, and the functions
of `TopicFilteringExperiment`, `FilteredTopicsByExperiment` and `TopicFilteringOverrideMap` that they call. The three methods of `ScoredPostsQuery` are in
`TopicFilterProof/Source.lean`. `checks/TopicHydration.py` compares every text with upstream. Each command keeps the text, reads it in Lean, and proves that the reader maps
that text to the tree that the theorems use. `Reader.lean` says what the reader rewrites.
-/
namespace TopicHydration.Src
set_option maxRecDepth 100000

-- home-mixer/candidate_hydrators/filtered_topics_hydrator.rs
hydration_item enable r##"fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.is_topic_request() || query.has_excluded_topics()
    }"##

hydration_item experiment r##"fn experiment(query: &ScoredPostsQuery) -> TopicFilteringExperiment {
    if query.is_bulk_topic_request() || query.has_excluded_topics() {
        return TopicFilteringExperiment::Unfiltered;
    }
    let default_experiment = TopicFilteringExperiment::parse(&query.params.get(TopicFilteringId));
    let override_map = TopicFilteringOverrideMap::parse(&query.params.get(TopicFilteringOverrides));
    override_map.resolve(&query.topic_ids, default_experiment)
}"##

hydration_item apply r##"fn apply(
        &self,
        query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<Topics>>,
    ) {
        let experiment = experiment(query);
        let need_unfiltered = experiment != TopicFilteringExperiment::Unfiltered;
        for (candidate, topics) in candidates.iter_mut().zip(values) {
            let Some(topics) = topics else {
                continue;
            };
            let topic_ids = |experiment| {
                topics
                    .as_ref()
                    .and_then(|topics| topics.topic_ids_for_experiment(experiment).cloned())
            };
            candidate.filtered_topic_ids = topic_ids(experiment);
            candidate.unfiltered_topic_ids = if need_unfiltered {
                topic_ids(TopicFilteringExperiment::Unfiltered)
            } else {
                None
            };
        }
    }"##

-- home-mixer/models/candidate_features.rs
hydration_item parse r##"pub fn parse(s: &str) -> Self {
        match s {
            "Unfiltered" => Self::Unfiltered,
            "CuratedV0" => Self::CuratedV0,
            "CuratedV0V1" => Self::CuratedV0V1,
            "PostBased90Pct" => Self::PostBased90Pct,
            "PostBased75Pct" => Self::PostBased75Pct,
            "PostBased50Pct" => Self::PostBased50Pct,
            _ => Self::Unfiltered,
        }
    }"##

hydration_item labelsFor r##"pub fn topic_ids_for_experiment(
        &self,
        experiment: TopicFilteringExperiment,
    ) -> Option<&Vec<i64>> {
        match experiment {
            TopicFilteringExperiment::Unfiltered => self.unfiltered_topic_ids.as_ref(),
            TopicFilteringExperiment::CuratedV0 => self.curated_v0_topic_ids.as_ref(),
            TopicFilteringExperiment::CuratedV0V1 => self.curated_v0_v1_topic_ids.as_ref(),
            TopicFilteringExperiment::PostBased90Pct => self.post_based_90pct_topic_ids.as_ref(),
            TopicFilteringExperiment::PostBased75Pct => self.post_based_75pct_topic_ids.as_ref(),
            TopicFilteringExperiment::PostBased50Pct => self.post_based_50pct_topic_ids.as_ref(),
        }
    }"##

-- home-mixer/filters/topic_ids_filter.rs
hydration_item resolve r##"pub fn resolve(
        &self,
        query_topic_ids: &[i64],
        default: TopicFilteringExperiment,
    ) -> TopicFilteringExperiment {
        if self.overrides.is_empty() {
            return default;
        }
        for &tid in query_topic_ids {
            if let Some(&exp) = self.overrides.get(&tid) {
                return exp;
            }
        }
        default
    }"##

end TopicHydration.Src
