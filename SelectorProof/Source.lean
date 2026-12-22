import SelectorProof.Syntax

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0).
`checks/SelectorOrder.py` compares every byte with upstream. `Bridge.Src.selectorSelect` holds `select`.
-/
namespace SelectorProof.Src
set_option maxRecDepth 100000

-- candidate-pipeline/selector.rs
selector_item sort r##"    fn sort(&self, candidates: Vec<C>) -> Vec<C> {
        let mut sorted = candidates;
        if std::mem::size_of::<C>() >= 256 && sorted.len() >= 64 {
            let mut order: Vec<_> = sorted
                .iter()
                .enumerate()
                .map(|(index, candidate)| (self.score(candidate), index))
                .collect();
            if !order.iter().any(|(score, _)| score.is_nan()) {
                order.sort_unstable_by(|a, b| {
                    b.0.partial_cmp(&a.0)
                        .unwrap_or(std::cmp::Ordering::Equal)
                        .then_with(|| a.1.cmp(&b.1))
                });
                let mut destinations = vec![0; sorted.len()];
                for (target, (_, source)) in order.into_iter().enumerate() {
                    destinations[source] = target;
                }
                for index in 0..sorted.len() {
                    while destinations[index] != index {
                        let next = destinations[index];
                        sorted.swap(index, next);
                        destinations.swap(index, next);
                    }
                }
                return sorted;
            }
        }
        sorted.sort_by(|a, b| {
            self.score(b)
                .partial_cmp(&self.score(a))
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        sorted
    }"##

-- home-mixer/selectors/top_k_score_selector.rs, home-mixer/selectors/passthrough_selector.rs
rust_item score r##"    fn score(&self, candidate: &PostCandidate) -> f64 {
        candidate.score.unwrap_or(f64::NEG_INFINITY)
    }"##

end SelectorProof.Src
