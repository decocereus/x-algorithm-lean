import HydrationProof.Syntax

/-!
The exact text of the functions of `candidate-pipeline` that this proof runs, at xai-org/x-algorithm
`706805eb64838b32149655d53aad106794f71122`. `checks/Hydration.py` compares each with upstream. The attributes above a
function are left out. They add tracing and statistics.

`rust_item` uses the audited `Bridge.parseItem`. The rest needs `HydrationProof.readItem`.
-/
namespace HydrationProof.Src
open Bridge HydrationProof

-- `checked_len` in candidate-pipeline/hydrator.rs
read_item checkedLen r##"fn checked_len<C: Clone>(
    hydrated: Vec<Result<C, String>>,
    expected: usize,
) -> Vec<Result<C, String>> {
    if hydrated.len() == expected {
        return hydrated;
    }
    let message = format!(
        "Hydrator length_mismatch expected={} got={}",
        expected,
        hydrated.len()
    );
    warn!(
        "Skipped: length_mismatch expected={} got={}",
        expected,
        hydrated.len()
    );
    vec![Err(message); expected]
}
"##

-- `hydrate_for_stage` in candidate-pipeline/hydrator.rs, trait Hydrator
read_item hydrateForStage r##"    async fn hydrate_for_stage(
        &self,
        query: &Q,
        candidates: &[C],
        _stage: PipelineStage,
    ) -> Vec<Result<C, String>> {
        self.hydrate(query, candidates).await
    }
"##

-- `run` in candidate-pipeline/hydrator.rs, trait Hydrator
read_item run r##"    async fn run(
        &self,
        query: &Q,
        candidates: &[C],
        stage: PipelineStage,
    ) -> Vec<Result<C, String>> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        let results = checked_len(
            self.hydrate_for_stage(query, candidates, stage).await,
            candidates.len(),
        );
        stats.finish_with_results(&results);
        results
    }
"##

-- `update_all` in candidate-pipeline/hydrator.rs, trait Hydrator
rust_item updateAll r##"            fn update_all(&self, candidates: &mut [C], hydrated: Vec<Result<C, String>>) {
        for (candidate, hydrated) in candidates.iter_mut().zip(hydrated) {
            if let Ok(hydrated) = hydrated {
                self.update(candidate, hydrated);
            }
        }
    }
"##

-- `fetch_output` in candidate-pipeline/hydrator.rs, trait Hydrator
read_item fetchOutput r##"    async fn fetch_output(
        &self,
        query: &Q,
        candidates: &[C],
        stage: PipelineStage,
    ) -> HydratorOutput {
        HydratorOutput(Box::new(self.run(query, candidates, stage).await))
    }
"##

-- `apply_output` in candidate-pipeline/hydrator.rs, trait Hydrator
read_item applyOutput r##"    fn apply_output(&self, _query: &Q, candidates: &mut [C], output: HydratorOutput) {
        if let Ok(hydrated) = output.0.downcast::<Vec<Result<C, String>>>() {
            self.update_all(candidates, *hydrated);
        }
    }
"##

-- `run_fetch` in candidate-pipeline/hydrator.rs, trait TwoPhaseHydrator
read_item runFetch r##"    async fn run_fetch(
        &self,
        query: &Q,
        candidates: &[C],
        stage: PipelineStage,
    ) -> Result<Self::Fetched, String> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        let fetched = self.fetch_for_stage(query, candidates, stage).await;
        let errors = if fetched.is_ok() { 0 } else { candidates.len() };
        stats.finish_with_errors(candidates.len(), errors);
        fetched
    }
"##

-- `fetch_output` in candidate-pipeline/hydrator.rs
read_item implFetchOutput r##"    async fn fetch_output(
        &self,
        query: &Q,
        candidates: &[C],
        stage: PipelineStage,
    ) -> HydratorOutput {
        HydratorOutput(Box::new(self.run_fetch(query, candidates, stage).await))
    }
"##

-- `apply_output` in candidate-pipeline/hydrator.rs
read_item implApplyOutput r##"    fn apply_output(&self, query: &Q, candidates: &mut [C], output: HydratorOutput) {
        if let Ok(fetched) = output.0.downcast::<Result<T::Fetched, String>>()
            && let Ok(fetched) = *fetched
        {
            TwoPhaseHydrator::apply(self, query, candidates, fetched);
        }
    }
"##

-- `fetch_cached` in candidate-pipeline/hydrator.rs, trait CachedFetch
read_item fetchCached r##"    async fn fetch_cached(
        &self,
        query: &Q,
        candidates: &[C],
        stage: PipelineStage,
    ) -> Result<Vec<Option<Self::Value>>, String> {
        let mut values = Vec::with_capacity(candidates.len());
        let mut miss_indices = Vec::new();
        let mut miss_keys = Vec::new();
        let mut cache_hits = 0usize;
        for (index, candidate) in candidates.iter().enumerate() {
            if let Some(value) = self.existing_value(candidate) {
                values.push(Some(value));
                continue;
            }
            let key = self.cache_key(query, candidate);
            match self.cache_store().get(&key).await {
                Some(value) => {
                    cache_hits += 1;
                    values.push(Some(value));
                }
                None => {
                    miss_indices.push(index);
                    miss_keys.push(key);
                    values.push(None);
                }
            }
        }
        stat_cache(
            TwoPhaseHydrator::name(self),
            cache_hits,
            miss_indices.len(),
            stage,
        );
        if miss_indices.is_empty() {
            return Ok(values);
        }

        let misses: Vec<&C> = miss_indices.iter().map(|&i| &candidates[i]).collect();
        let fetched = self.fetch_values(query, &misses).await;
        if fetched.len() != miss_indices.len() {
            return Err(format!(
                "CachedHydrator length_mismatch expected={} got={}",
                miss_indices.len(),
                fetched.len()
            ));
        }
        for ((index, key), value) in miss_indices.into_iter().zip(miss_keys).zip(fetched) {
            if let Some(value) = &value {
                self.cache_store().insert(key, value.clone()).await;
            }
            values[index] = value;
        }
        Ok(values)
    }
"##

-- `run_cached` in candidate-pipeline/hydrator.rs, trait CachedHydrator
read_item runCached r##"    async fn run_cached(
        &self,
        query: &Q,
        candidates: &[C],
        stage: PipelineStage,
    ) -> Vec<Result<C, String>> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        let results = checked_len(
            self.hydrate_cached(query, candidates, stage).await,
            candidates.len(),
        );
        stats.finish_with_results(&results);
        results
    }
"##

-- `apply` in candidate-pipeline/hydrator.rs
rust_item cachedApply r##"    fn apply(&self, _query: &Q, candidates: &mut [C], fetched: Self::Fetched) {
        for (candidate, hydrated) in candidates.iter_mut().zip(fetched) {
            if let Ok(hydrated) = hydrated {
                CachedHydrator::update(self, candidate, hydrated);
            }
        }
    }
"##

-- `run_fetch` in candidate-pipeline/hydrator.rs
read_item cachedRunFetch r##"    async fn run_fetch(
        &self,
        query: &Q,
        candidates: &[C],
        stage: PipelineStage,
    ) -> Result<Self::Fetched, String> {
        Ok(self.run_cached(query, candidates, stage).await)
    }
"##

-- `hydrate_query` in candidate-pipeline/candidate_pipeline.rs, trait CandidatePipeline
read_item hydrateQuery r##"    async fn hydrate_query(&self, query: Q) -> Q {
        let stats = StageStats::begin(PipelineStage::QueryHydrator);
        let all = self.query_hydrators();
        let hydrators: Vec<_> = all.iter().filter(|h| h.enable(&query)).collect();
        stats.record_components(all.len(), hydrators.len());
        let hydrate_futures = hydrators
            .iter()
            .map(|h| h.run(&query, PipelineStage::QueryHydrator));
        let results = join_all(hydrate_futures).await;

        let mut hydrated_query = query;
        for (hydrator, result) in hydrators.iter().zip(results) {
            if let Ok(hydrated) = result {
                hydrator.update(&mut hydrated_query, hydrated);
            }
        }
        stats.finish();
        hydrated_query
    }
"##

-- `hydrate_dependent_query` in candidate-pipeline/candidate_pipeline.rs, trait CandidatePipeline
read_item hydrateDependentQuery r##"    async fn hydrate_dependent_query(&self, query: Q) -> Q {
        let all = self.dependent_query_hydrators();
        if all.is_empty() {
            return query;
        }
        let stats = StageStats::begin(PipelineStage::DependentQueryHydrator);
        let hydrators: Vec<_> = all.iter().filter(|h| h.enable(&query)).collect();
        stats.record_components(all.len(), hydrators.len());
        let hydrate_futures = hydrators
            .iter()
            .map(|h| h.run(&query, PipelineStage::DependentQueryHydrator));
        let results = join_all(hydrate_futures).await;

        let mut hydrated_query = query;
        for (hydrator, result) in hydrators.iter().zip(results) {
            if let Ok(hydrated) = result {
                hydrator.update(&mut hydrated_query, hydrated);
            }
        }
        stats.finish();
        hydrated_query
    }
"##

-- `fetch_candidates` in candidate-pipeline/candidate_pipeline.rs, trait CandidatePipeline
read_item fetchCandidates r##"    async fn fetch_candidates(&self, query: &Q) -> Vec<C> {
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
    }
"##

-- `hydrate` in candidate-pipeline/candidate_pipeline.rs, trait CandidatePipeline
read_item hydrate r##"    async fn hydrate(&self, query: &Q, candidates: Vec<C>) -> Vec<C> {
        match self.spawned_hydrators(query) {
            Some(hydrators) => {
                self.run_spawned_hydrators(query, candidates, hydrators, PipelineStage::Hydrator)
                    .await
            }
            None => {
                self.run_hydrators(query, candidates, self.hydrators(), PipelineStage::Hydrator)
                    .await
            }
        }
    }
"##

-- `hydrate_post_selection` in candidate-pipeline/candidate_pipeline.rs, trait CandidatePipeline
read_item hydratePostSelection r##"    async fn hydrate_post_selection(&self, query: &Q, candidates: Vec<C>) -> Vec<C> {
        self.run_hydrators(
            query,
            candidates,
            self.post_selection_hydrators(),
            PipelineStage::PostSelectionHydrator,
        )
        .await
    }
"##

-- `run_hydrators` in candidate-pipeline/candidate_pipeline.rs, trait CandidatePipeline
read_item runHydrators r##"    async fn run_hydrators(
        &self,
        query: &Q,
        mut candidates: Vec<C>,
        hydrators: &[Box<dyn Hydrator<Q, C>>],
        stage: PipelineStage,
    ) -> Vec<C> {
        let stats = StageStats::begin(stage);
        let enabled: Vec<_> = hydrators.iter().filter(|h| h.enable(query)).collect();
        stats.record_components(hydrators.len(), enabled.len());
        let fetch_futures = enabled
            .iter()
            .map(|h| h.fetch_output(query, &candidates, stage));
        let outputs = join_all(fetch_futures).await;
        for (hydrator, output) in enabled.iter().zip(outputs) {
            hydrator.apply_output(query, &mut candidates, output);
        }
        stats.finish_with_size(candidates.len());
        candidates
    }
"##

-- `run_spawned_hydrators` in candidate-pipeline/candidate_pipeline.rs, trait CandidatePipeline
read_item runSpawnedHydrators r##"    async fn run_spawned_hydrators(
        &self,
        query: &Q,
        candidates: Vec<C>,
        hydrators: SharedHydrators<Q, C>,
        stage: PipelineStage,
    ) -> Vec<C> {
        let stats = StageStats::begin(stage);
        let enabled: Vec<usize> = hydrators
            .iter()
            .enumerate()
            .filter(|(_, h)| h.enable(query))
            .map(|(i, _)| i)
            .collect();
        stats.record_components(hydrators.len(), enabled.len());

        let query = Arc::new(query.clone());
        let shared = Arc::new(candidates);
        let summary = pipeline_summary::fork(stage);
        let labels = vec![("pipeline".to_string(), self.name().to_string())];
        let call_context = CallContext {
            deadline: current_deadline(),
        };
        let mut tasks = JoinSet::new();
        for &i in &enabled {
            let hydrators = Arc::clone(&hydrators);
            let query = Arc::clone(&query);
            let shared = Arc::clone(&shared);
            let task = async move {
                let (output, trace) = summary
                    .capture(hydrators[i].fetch_output(&query, &shared, stage))
                    .await;
                (i, output, trace)
            };
            tasks.spawn(
                call_context
                    .scope(xai_stats_receiver::with_scoped_metric_labels(
                        labels.clone(),
                        task,
                    ))
                    .instrument(Span::current()),
            );
        }

        let mut results = Vec::with_capacity(enabled.len());
        while let Some(joined) = tasks.join_next().await {
            match joined {
                Ok(result) => results.push(result),
                Err(error) if error.is_panic() => std::panic::resume_unwind(error.into_panic()),
                Err(error) => warn!(%error, "hydrator task cancelled"),
            }
        }
        results.sort_unstable_by_key(|(i, _, _)| *i);

        let mut candidates = Arc::unwrap_or_clone(shared);
        for (i, output, trace) in results {
            summary.merge(trace);
            hydrators[i].apply_output(&query, &mut candidates, output);
        }
        stats.finish_with_size(candidates.len());
        candidates
    }
"##

-- `run` in candidate-pipeline/query_hydrator.rs, trait QueryHydrator
read_item queryRun r##"    async fn run(&self, query: &Q, stage: PipelineStage) -> Result<Q, String> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        let result = self.hydrate(query).await;
        match result {
            Ok(hydrated) => {
                stats.finish();
                Ok(hydrated)
            }
            Err(err) => {
                stats.finish_failed();
                error!("{} Failed: {}", self.name(), err);
                Err(err)
            }
        }
    }
"##

-- `run` in candidate-pipeline/source.rs, trait Source
read_item sourceRun r##"    async fn run(&self, query: &Q, stage: PipelineStage) -> Result<Vec<C>, String> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        match self.source(query).await {
            Ok(candidates) => {
                stats.finish_source(candidates.len());
                Ok(candidates)
            }
            Err(err) => {
                stats.finish_failed();
                error!("{} Failed: {}", self.name(), err);
                Err(err)
            }
        }
    }
"##

end HydrationProof.Src
