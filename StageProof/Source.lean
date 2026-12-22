import StageProof.Syntax

/-! Functions of `candidate-pipeline/candidate_pipeline.rs` at xai-org/x-algorithm `706805e`, byte for byte.
`checks/StageRunner.py` compares them with upstream. Attributes are not included. They only add tracing. -/
namespace StageProof.Src

stage_item resultSizeFor r##"    fn result_size_for(&self, _query: &Q) -> usize {
        self.result_size()
    }"##

stage_item finalize r##"    fn finalize(&self, _query: &Q, _candidates: &mut Vec<C>) {}"##

stage_item retainRetrieved r##"    fn retain_retrieved_candidates(&self, _query: &Q) -> bool {
        true
    }"##

stage_item executeStages r##"    async fn execute_stages(&self, query: Q) -> PipelineResult<Q, C> {
        let start = Instant::now();

        let hydrated_query = self.hydrate_query(query).await;
        let hydrated_query = self.hydrate_dependent_query(hydrated_query).await;

        let candidates = self.fetch_candidates(&hydrated_query).await;

        let hydrated_candidates = self.hydrate(&hydrated_query, candidates).await;
        let retrieved_candidates = if self.retain_retrieved_candidates(&hydrated_query) {
            hydrated_candidates.clone()
        } else {
            Vec::new()
        };

        let (kept_candidates, mut filtered_candidates) =
            self.filter(&hydrated_query, hydrated_candidates);

        let scored_candidates = self.score(&hydrated_query, kept_candidates).await;

        let SelectResult {
            selected: selected_candidates,
            non_selected: mut non_selected_candidates,
        } = self.select(&hydrated_query, scored_candidates);

        let post_selection_hydrated_candidates = self
            .hydrate_post_selection(&hydrated_query, selected_candidates)
            .await;

        let (mut final_candidates, post_selection_filtered_candidates) =
            self.filter_post_selection(&hydrated_query, post_selection_hydrated_candidates);
        filtered_candidates.extend(post_selection_filtered_candidates);

        let truncated_candidates = final_candidates.split_off(
            self.result_size_for(&hydrated_query)
                .min(final_candidates.len()),
        );
        non_selected_candidates.extend(truncated_candidates);

        self.finalize(&hydrated_query, &mut final_candidates);

        self.stat_result_size(&final_candidates);
        pipeline_summary::emit(self.name(), start, final_candidates.len());

        let arc_hydrated_query = Arc::new(hydrated_query);
        let input = Arc::new(SideEffectInput {
            query: arc_hydrated_query.clone(),
            selected_candidates: final_candidates.clone(),
            non_selected_candidates,
        });
        self.run_side_effects(input);

        PipelineResult {
            retrieved_candidates,
            filtered_candidates,
            selected_candidates: final_candidates,
            query: arc_hydrated_query,
        }
    }"##

stage_item fetchCandidates r##"    async fn fetch_candidates(&self, query: &Q) -> Vec<C> {
        let stats = StageStats::begin(PipelineStage::Source);
        let all = self.sources();
        let sources: Vec<_> = all.iter().filter(|s| s.enable(query)).collect();
        stats.record_components(all.len(), sources.len());
        let source_futures = sources.iter().map(|s| s.run(query, PipelineStage::Source));
        let results = join_all(source_futures).await;

        let total = results.iter().flatten().map(Vec::len).sum::<usize>();
        let mut sources = results
            .into_iter()
            .flatten()
            .filter(|candidates| !candidates.is_empty());
        let mut collected = sources.next().unwrap_or_default();
        collected.reserve(total - collected.len());
        for candidates in sources {
            collected.extend(candidates);
        }
        Span::current().record("candidate_count", collected.len());
        stats.finish_with_size(collected.len());
        collected
    }"##

stage_item filter r##"    fn filter(&self, query: &Q, candidates: Vec<C>) -> (Vec<C>, Vec<C>) {
        self.run_filters(query, candidates, self.filters(), PipelineStage::Filter)
    }"##

stage_item filterPostSelection r##"    fn filter_post_selection(&self, query: &Q, candidates: Vec<C>) -> (Vec<C>, Vec<C>) {
        self.run_filters(
            query,
            candidates,
            self.post_selection_filters(),
            PipelineStage::PostSelectionFilter,
        )
    }"##

stage_item runFilters r##"    fn run_filters(
        &self,
        query: &Q,
        mut candidates: Vec<C>,
        filters: &[Box<dyn Filter<Q, C>>],
        stage: PipelineStage,
    ) -> (Vec<C>, Vec<C>) {
        let stats = StageStats::begin(stage);
        let enabled: Vec<_> = filters.iter().filter(|f| f.enable(query)).collect();
        stats.record_components(filters.len(), enabled.len());
        let mut all_removed = Vec::new();
        for filter in enabled {
            let result = filter.run(query, candidates, stage);
            candidates = result.kept;
            all_removed.extend(result.removed);
        }
        stats.finish_filters(candidates.len(), all_removed.len());
        (candidates, all_removed)
    }"##

stage_item score r##"    async fn score(&self, query: &Q, mut candidates: Vec<C>) -> Vec<C> {
        let stats = StageStats::begin(PipelineStage::Scorer);
        let all = self.scorers();
        let scorers: Vec<_> = all.iter().filter(|s| s.enable(query)).collect();
        stats.record_components(all.len(), scorers.len());
        for scorer in scorers {
            let scored = scorer.run(query, &candidates, PipelineStage::Scorer).await;
            scorer.update_all(&mut candidates, scored);
        }
        stats.finish_with_size(candidates.len());
        candidates
    }"##

stage_item select r##"    fn select(&self, query: &Q, candidates: Vec<C>) -> SelectResult<C> {
        let stats = StageStats::begin(PipelineStage::Selector);
        let enabled = self.selector().enable(query);
        stats.record_components(1, enabled as usize);
        let result = if enabled {
            self.selector()
                .run(query, candidates, PipelineStage::Selector)
        } else {
            SelectResult {
                selected: candidates,
                non_selected: vec![],
            }
        };
        stats.finish_with_size(result.selected.len());
        result
    }"##

stage_item runSideEffects r##"    fn run_side_effects(&self, input: Arc<SideEffectInput<Q, C>>) {
        let side_effects = self.side_effects();
        tokio::spawn(xai_stats_receiver::with_scoped_metric_labels(
            vec![("pipeline".to_string(), self.name().to_string())],
            async move {
                let futures = side_effects
                    .iter()
                    .filter(|se| se.enable(input.query.clone()))
                    .map(|se| se.run(input.clone(), PipelineStage::SideEffect));
                let _ = join_all(futures).await;
            },
        ));
    }"##

end StageProof.Src
