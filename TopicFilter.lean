import TopicFilterProof.Run
import TopicFilterProof.Facts
import TopicFilterProof.Tables

/-!
# `TopicIdsFilter`, from its published text

The theorems run the parsed text of `enable` and `filter` of home-mixer/filters/topic_ids_filter.rs with `Bridge.eval`, on every request and every list of posts. They say
which posts are kept, which are removed, and in which order.

`filtered_topic_ids` of a post is absent (`None`), empty, or available. **Absent and empty are the same to this filter.** What it does with such a post depends on the
request:

* without topics and without excluded topics it is kept, and the filter is off,
* with one to six topics it is removed, even if its unfiltered labels match,
* with more than six topics it is kept,
* with excluded topics it is removed, whatever else was asked.

`Topics` is `TopicIdExpansion`. Its four functions are **arbitrary** in every theorem but `published_model`. `stats` says whether there is a receiver for the metric. Both,
and the values that the evaluator needs from the standard library, are in `TopicFilterProof/Context.lean`.
-/
namespace TopicFilter
open Bridge
variable {F : Type} (fm : FloatModel F) (T : Topics) (stats : Bool) (q : Ask F) (cs : List (Post F))

/-! ## The whole result -/

/-- **`enable`**: the filter is on if the request has topics or excluded topics. It does not look at `stats` or the tables. -/
theorem enable_result : runEnable fm T stats Src.enable q = some (.bool (!q.topics.isEmpty || !q.excluded.isEmpty)) := enable_run fm T stats q

/-- **`filter`** returns, without a panic, with these lists in this order. Kept: what passes both tests, in the order given. Removed: first what the topics of the request
remove, then what the excluded topics remove from the rest, each in the order given. No post is lost or doubled. -/
theorem filter_result : runFilter fm T stats Src.filter q cs = some (resultV (outcome T q cs)) ∧
    (outcome T q cs).1 = (cs.filter fun c => exclusionOk T q c && topicOk T q c) ∧
    (outcome T q cs).2 = (cs.filter fun c => !topicOk T q c) ++ (cs.filter fun c => !exclusionOk T q c && topicOk T q c) ∧
    ((outcome T q cs).1 ++ (outcome T q cs).2).Perm cs :=
  ⟨filter_run fm T stats q cs, outcome_kept T q cs, outcome_removed T q cs, outcome_perm T q cs⟩

/-! ## The four kinds of request -/

/-- **Standard**: the filter is off, and if it runs all the same it keeps every post. -/
theorem standard_request (h1 : q.topics = []) (h2 : q.excluded = []) :
    runEnable fm T stats Src.enable q = some (.bool false) ∧ runFilter fm T stats Src.filter q cs = some (resultV (cs, [])) := by
  rw [enable_run, filter_run]
  unfold outcome byExclusion byTopics
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- **One to six topics.** A post stays if a filtered label counts as a topic that was asked for, or if an unfiltered one does and a filtered one is in the
supertopic. A label counts as a topic if it is in its category, or is the topic itself if it has none. Without filtered labels it is removed, whatever its unfiltered ones are. -/
theorem ordinary_request (h1 : q.topics ≠ []) (h2 : q.topics.length ≤ 6) (h3 : q.excluded = []) :
    runFilter fm T stats Src.filter q cs = some (resultV
      (cs.filter (fun c => ordinaryKeeps T q.topics c.filtered c.unfiltered), cs.filter fun c => !ordinaryKeeps T q.topics c.filtered c.unfiltered)) ∧
    (∀ f u : Option (List Int), f.getD [] = [] → ordinaryKeeps T q.topics f u = false) ∧
    (∀ f u, ordinaryKeeps T q.topics (some f) u = true ↔
      ∃ t, t ∈ q.topics ∧ ((∃ x, x ∈ f ∧ x ∈ T.labels t) ∨ ((∃ x, x ∈ u.getD [] ∧ x ∈ T.labels t) ∧ ∃ x, x ∈ f ∧ x ∈ T.supertopic t))) := by
  refine ⟨?_, fun f u => ordinary_missing T q.topics f u, fun f u => ordinary_iff T q.topics f u⟩
  have way : (firstKeeps T q.topics : Post F → Bool) = fun c => ordinaryKeeps T q.topics c.filtered c.unfiltered := funext (ordinary_way T q.topics h2)
  rw [filter_run]
  unfold outcome byExclusion byTopics
  rw [h3, has_topics h1, way] <;> rfl

/-- **More than six topics.** A post without filtered labels stays. One with labels stays if one of them is in `expand` of the topics asked for, or is not in
`all_production_topic_ids`. Unfiltered labels are not read. -/
theorem bulk_request (h1 : 6 < q.topics.length) (h2 : q.excluded = []) :
    runFilter fm T stats Src.filter q cs = some (resultV (cs.filter (fun c => bulkKeeps T q.topics c.filtered), cs.filter fun c => !bulkKeeps T q.topics c.filtered)) ∧
    (∀ f : Option (List Int), f.getD [] = [] → bulkKeeps T q.topics f = true) ∧
    (∀ f, f ≠ [] → (bulkKeeps T q.topics (some f) = true ↔ ∃ x, x ∈ f ∧ (x ∈ T.expand q.topics ∨ x ∉ T.production))) := by
  refine ⟨?_, fun f => bulk_missing T q.topics f, fun f => bulk_iff T q.topics f⟩
  have some' : q.topics ≠ [] := fun e => Nat.not_lt_zero 6 (by rw [e] at h1; exact h1)
  have way : (firstKeeps T q.topics : Post F → Bool) = fun c => bulkKeeps T q.topics c.filtered := funext (bulk_way T q.topics h1)
  rw [filter_run]
  unfold outcome byExclusion byTopics
  rw [h2, has_topics some', way] <;> rfl

/-- **Excluded topics only.** A post stays if it has filtered labels and none of them is excluded, itself or by the expansion. Without filtered labels it is removed. -/
theorem excluded_request (h1 : q.topics = []) (h2 : q.excluded ≠ []) :
    runFilter fm T stats Src.filter q cs = some (resultV
      (cs.filter (fun c => exclusionKeeps T q.excluded c.filtered), cs.filter fun c => !exclusionKeeps T q.excluded c.filtered)) ∧
    (∀ f : Option (List Int), f.getD [] = [] → exclusionKeeps T q.excluded f = false) ∧
    (∀ f, exclusionKeeps T q.excluded (some f) = true ↔ f ≠ [] ∧ ∀ x, x ∈ f → x ∉ T.expand q.excluded ∧ x ∉ q.excluded) := by
  refine ⟨?_, fun f => exclusion_missing T q.excluded f, fun f => exclusion_iff T q.excluded f⟩
  rw [filter_run]
  unfold outcome byExclusion byTopics
  rw [h1, has_topics h2] <;> rfl

/-! ## Posts without filtered labels -/

/-- **A post whose `filtered_topic_ids` is absent or empty**, in any request: it is kept exactly if nothing is excluded and the request has no topics or more than six. -/
theorem missing_labels (c : Post F) (hc : c ∈ cs) (h : c.filtered.getD [] = []) : runFilter fm T stats Src.filter q cs = some (resultV (outcome T q cs)) ∧
    (c ∈ (outcome T q cs).1 ↔ q.excluded = [] ∧ (q.topics = [] ∨ 6 < q.topics.length)) := by
  refine ⟨filter_run fm T stats q cs, ?_⟩
  rw [outcome_kept]
  refine List.mem_filter.trans ?_
  show (c ∈ cs ∧ (exclusionOk T q c && topicOk T q c) = true) ↔ _
  rw [exclusionOk_missing T q c h, topicOk_missing T q c h, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.isEmpty_iff]
  exact ⟨fun g => g.2, fun g => ⟨hc, g⟩⟩

/-- **Absent and empty are the same.** The answers for a post do not change if `None` becomes `Some(vec![])`. -/
theorem absent_is_empty (u : Option (List Int)) (r : List (String × Val F)) :
    topicOk T q { filtered := none, unfiltered := u, rest := r } = topicOk T q { filtered := some [], unfiltered := u, rest := r } ∧
    exclusionOk T q { filtered := none, unfiltered := u, rest := r } = exclusionOk T q { filtered := some [], unfiltered := u, rest := r } := ⟨rfl, rfl⟩

/-- **A seventh topic lets posts without labels in.** With six topics such a post is removed, and with one more it is kept. -/
theorem seventh_topic (t : Int) (ts : List Int) (more : List (String × Val F)) (h : ts.length = 6) (c : Post F) (hc : c.filtered.getD [] = []) :
    runFilter fm T stats Src.filter { topics := ts, excluded := [], rest := more } [c] = some (resultV ([], [c])) ∧
    runFilter fm T stats Src.filter { topics := t :: ts, excluded := [], rest := more } [c] = some (resultV ([c], [])) := by
  have six : ts ≠ [] := fun e => by rw [e] at h; exact absurd h (by decide)
  have seven : 6 < (t :: ts).length := by rw [List.length_cons, h]; exact Nat.lt_succ_self 6
  have no := ordinary_missing T ts c.filtered c.unfiltered hc
  have yes := bulk_missing T (t :: ts) c.filtered hc
  constructor
  · rw [(ordinary_request fm T stats { topics := ts, excluded := [], rest := more } [c] six (Nat.le_of_eq h) rfl).1]
    show some (resultV ([c].filter (fun c => ordinaryKeeps T ts c.filtered c.unfiltered), [c].filter fun c => !ordinaryKeeps T ts c.filtered c.unfiltered)) = _
    simp only [List.filter_cons, List.filter_nil, no, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  · rw [(bulk_request fm T stats { topics := t :: ts, excluded := [], rest := more } [c] seven rfl).1]
    show some (resultV ([c].filter (fun c => bulkKeeps T (t :: ts) c.filtered), [c].filter fun c => !bulkKeeps T (t :: ts) c.filtered)) = _
    simp only [List.filter_cons, List.filter_nil, yes, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]

/-! ## The order of the removed posts -/

/-- A table without categories: every topic stands for itself. -/
def plainTopics : Topics where
  expand l := l
  production := []
  category _ := none
  supertopic t := [t]
/-- A post with these filtered labels, no unfiltered ones, and a number to tell it by. -/
def numbered (n : Int) (labels : List Int) : Post F := { filtered := some labels, unfiltered := none, rest := [("tweet_id", .int .i64 n)] }

/-- **`removed` need not have the order of the posts.** Topic 42 is asked for and 43 is excluded. The first post has both, so it is removed second, after the second post,
which has neither. -/
theorem removed_out_of_order : runFilter fm plainTopics stats Src.filter { topics := [42], excluded := [43] } [numbered 1 [42, 43], numbered 2 [44], numbered 3 [42]] =
    some (resultV ([numbered 3 [42]], [numbered 2 [44], numbered 1 [42, 43]])) :=
  (filter_run fm plainTopics stats _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))

/-! ## The published tables -/

/-- **With the tables of `Filters.lean` the text does what the model there does**, in the same order. The tables are the ones that `checks/Filters.py` compares with compiled
Rust. They are not read from their text here. -/
theorem published_model (q : XFilters.Query) (xs : List XFilters.Cand) :
    runEnable fm published stats Src.enable (askOf q) = some (.bool (XFilters.topicIdsFilter.enable q)) ∧
    runFilter fm published stats Src.filter (askOf q) (xs.map postOf) = some (resultV (posts (XFilters.topicIdsFilter.run q xs))) :=
  ⟨enable_run fm published stats (askOf q), (filter_run fm published stats (askOf q) (xs.map postOf)).trans (congrArg (fun r => some (resultV r)) (outcome_model q xs))⟩

/-- The texts in the theorems are what the parser of `Bridge` gives for the published ones. `TopicFilterProof/Reader.lean` says how a `HashMap` is read. -/
theorem parsed_texts : parseItem Src.enable.src = some Src.enable ∧ parseItem Src.filter.src = some Src.filter ∧
    parseItem Src.isTopicRequest.src = some Src.isTopicRequest ∧ parseItem Src.isBulkTopicRequest.src = some Src.isBulkTopicRequest ∧
    parseItem Src.hasExcludedTopics.src = some Src.hasExcludedTopics :=
  ⟨Src.enable.parses, Src.filter.parses, Src.isTopicRequest.parses, Src.isBulkTopicRequest.parses, Src.hasExcludedTopics.parses⟩

end TopicFilter
