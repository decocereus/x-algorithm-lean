import TopicFilter
import TopicHydrationProof.Run
import TopicHydrationProof.Facts

/-!
# From `FilteredTopicsHydrator` to `TopicIdsFilter`, by their published texts

`TopicFilter.lean` says what the filter does with a post whose topic labels are absent, empty or available. This file says which of these a post has after
`FilteredTopicsHydrator::apply` of home-mixer/candidate_hydrators/filtered_topics_hydrator.rs, and joins the two. The theorems run the parsed text of `apply`, `experiment` and
`enable`, and of the functions that they call, with `Bridge.eval`. What `apply` leaves is then given to the parsed text of `filter`.

`apply` gets one lookup for each post:

* **failed** (`None`): the post keeps the labels it had, so old labels decide,
* **empty** (`Some(None)`): both label fields become absent, whatever they were,
* **found** (`Some(Some(a))`): `filtered_topic_ids` becomes the list of the chosen experiment, and `unfiltered_topic_ids` the list `Unfiltered`, or absent if that is the chosen one.

The lookups are an **arbitrary** list. The theorems do not say which ones the cache, the client or `decode_topics` give, and they do not run the pipeline that calls the
hydrator and the filter. `Table` is `TopicFilteringOverrideMap::parse` and is arbitrary too. So are the topic functions `T`. All assumptions are in
`TopicHydrationProof/Context.lean`, `TopicHydrationProof/Reader.lean` and `TopicFilterProof/Context.lean`.
-/
namespace TopicHydration
open Bridge
open TopicFilter (Post Topics idsV postsV resultV outcome topicOk exclusionOk plainTopics numbered)
variable {F : Type} (fm : FloatModel F) (table : Table) (T : Topics) (stats : Bool) (q : Request F) (cs : List (Post F)) (vals : List Look)

/-! ## The three functions -/

/-- **`enable`** of the hydrator and of the filter give the same answer to every request: whether it has topics or excluded topics. -/
theorem enable_result : runEnable fm Src.enable q = some (.bool (!q.topics.isEmpty || !q.excluded.isEmpty)) ∧
    TopicFilter.runEnable fm T stats TopicFilter.Src.enable q.ask = runEnable fm Src.enable q :=
  ⟨enable_run fm q, (TopicFilter.enable_run fm T stats q.ask).trans (enable_run fm q).symm⟩

/-- **`experiment`**: `Unfiltered` with more than six topics or any excluded one. Else it is the override of the first requested topic that has one, and without one the
experiment that the parameter names. -/
theorem experiment_result : runExperiment fm table Src.experiment q = some (chosen table q).val ∧
    (6 < q.topics.length ∨ q.excluded ≠ [] → chosen table q = .unfiltered) ∧
    (q.topics.length ≤ 6 → q.excluded = [] → chosen table q = (firstOverride (table q.overrides) q.topics).getD (Kind.parse q.id)) :=
  ⟨experiment_run fm table q, fun h => chosen_wide table q (h.elim (wide_many q) (wide_excluded q)), chosen_few table q⟩

/-- **`apply`** returns, without a panic. There are as many posts as before, in the same order. Post `i` is changed by lookup `i` alone, and stays as it is if there is none. -/
theorem apply_result : runApply fm table Src.apply q cs vals = some (postsV (hydrated (chosen table q) cs vals)) ∧
    (hydrated (chosen table q) cs vals).length = cs.length ∧
    ∀ i : Nat, (hydrated (chosen table q) cs vals)[i]? = cs[i]?.map fun c => after (chosen table q) c vals[i]? :=
  ⟨apply_run fm table q cs vals, hydrated_length _ cs vals, hydrated_at _ cs vals⟩

/-- **What each lookup writes.** A failed one writes nothing. The two others replace both label fields. No lookup touches another field. -/
theorem written_fields (k : Kind) (c : Post F) : write k c .failed = c ∧
    ((write k c .empty).filtered = none ∧ (write k c .empty).unfiltered = none) ∧
    (∀ a, (write k c (.found a)).filtered = a.labels k ∧ (k = .unfiltered → (write k c (.found a)).unfiltered = none) ∧
      (k ≠ .unfiltered → (write k c (.found a)).unfiltered = a.unfiltered)) ∧
    ∀ v, (write k c v).rest = c.rest := by
  refine ⟨rfl, ⟨rfl, rfl⟩, fun a => ⟨rfl, fun e => by rw [e] <;> rfl, fun ne => ?_⟩, fun v => by cases v <;> rfl⟩
  cases k <;> first | rfl | exact absurd rfl ne

/-- **Lists of different lengths.** Lookups after the last post are not used. Posts after the last lookup stay as they are. -/
theorem short_and_long (more : List Look) (others : List (Post F)) :
    (cs.length ≤ vals.length → runApply fm table Src.apply q cs (vals ++ more) = runApply fm table Src.apply q cs vals) ∧
    (vals.length ≤ cs.length → runApply fm table Src.apply q (cs ++ others) vals = some (postsV (hydrated (chosen table q) cs vals ++ others))) := by
  constructor
  · intro h
    rw [apply_run, apply_run, hydrated_more _ cs vals more h]
  · intro h
    rw [apply_run, hydrated_rest _ cs others vals h]

/-! ## Hydrator and filter -/

/-- **`apply` and then `filter`**, for every request, every list of posts and every list of lookups. The kept posts are the hydrated ones that pass both tests, in the order
given. The removed ones are first those that the topics of the request remove, then those that the excluded topics remove. No post is lost or doubled. -/
theorem chain_result : runBoth fm table T stats Src.apply TopicFilter.Src.filter q cs vals = some (resultV (outcome T q.ask (hydrated (chosen table q) cs vals))) ∧
    (outcome T q.ask (hydrated (chosen table q) cs vals)).1 = (hydrated (chosen table q) cs vals).filter (keeps T q.ask) ∧
    (outcome T q.ask (hydrated (chosen table q) cs vals)).2 = ((hydrated (chosen table q) cs vals).filter fun c => !topicOk T q.ask c) ++
      ((hydrated (chosen table q) cs vals).filter fun c => !exclusionOk T q.ask c && topicOk T q.ask c) ∧
    ((outcome T q.ask (hydrated (chosen table q) cs vals)).1 ++ (outcome T q.ask (hydrated (chosen table q) cs vals)).2).Perm (hydrated (chosen table q) cs vals) :=
  ⟨both_run fm table q cs vals T stats, TopicFilter.outcome_kept T q.ask _, TopicFilter.outcome_removed T q.ask _, TopicFilter.outcome_perm T q.ask _⟩

/-! ## A failed lookup -/

/-- **If every lookup failed, the filter decides by the old labels.** `apply` leaves all posts as they were, and the result is that of the filter without the hydrator. -/
theorem failed_lookups (h : ∀ v, v ∈ vals → v = Look.failed) : runApply fm table Src.apply q cs vals = some (postsV cs) ∧
    runBoth fm table T stats Src.apply TopicFilter.Src.filter q cs vals = TopicFilter.runFilter fm T stats TopicFilter.Src.filter q.ask cs := by
  have same : hydrated (chosen table q) cs vals = cs := hydrated_failed _ cs vals h
  constructor
  · rw [apply_run, same]
  · rw [both_run, same]
    exact (TopicFilter.filter_run fm T stats q.ask cs).symm

/-! ## A lookup without data -/

/-- **After an empty lookup** the old labels do not matter: the post is kept exactly if nothing is excluded and the request has no topics or more than six. -/
theorem empty_lookup (k : Kind) (c : Post F) : keeps T q.ask (write k c .empty) = true ↔ q.excluded = [] ∧ (q.topics = [] ∨ 6 < q.topics.length) :=
  keeps_missing T q.ask (write k c .empty) rfl

/-- **An answer whose list for the chosen experiment is absent or empty counts as no data**, even if its unfiltered list matches. -/
theorem chosen_list_missing (c : Post F) (a : Answer) (h : (a.labels (chosen table q)).getD [] = []) :
    keeps T q.ask (write (chosen table q) c (.found a)) = true ↔ q.excluded = [] ∧ (q.topics = [] ∨ 6 < q.topics.length) :=
  keeps_missing T q.ask (write (chosen table q) c (.found a)) h

/-! ## An answer with labels -/

/-- **One to six topics, nothing excluded.** `f` is the list of the chosen experiment. The post is kept if one of `f` counts as a topic that was asked for. The way over the
supertopic also needs a match in the unfiltered list, and is closed if the chosen experiment is `Unfiltered`. -/
theorem few_topics (c : Post F) (a : Answer) (f : List Int) (h1 : q.topics ≠ []) (h2 : q.topics.length ≤ 6) (h3 : q.excluded = [])
    (ha : a.labels (chosen table q) = some f) : keeps T q.ask (write (chosen table q) c (.found a)) = true ↔
      ∃ t, t ∈ q.topics ∧ ((∃ x, x ∈ f ∧ x ∈ T.labels t) ∨
        (chosen table q ≠ .unfiltered ∧ (∃ x, x ∈ a.unfiltered.getD [] ∧ x ∈ T.labels t) ∧ ∃ x, x ∈ f ∧ x ∈ T.supertopic t)) := by
  have main := keeps_few T q.ask (write (chosen table q) c (.found a)) h1 h2 h3 f ha
  have fields := (written_fields (chosen table q) c).2.2.1 a
  refine main.trans (exists_congr fun t => and_congr Iff.rfl (or_congr Iff.rfl ?_))
  by_cases e : chosen table q = .unfiltered
  · rw [fields.2.1 e]
    exact ⟨fun g => g.1.elim fun x m => absurd (show x ∈ ([] : List Int) from m.1) List.not_mem_nil, fun g => absurd e g.1⟩
  · rw [fields.2.2 e]
    exact ⟨fun g => ⟨e, g⟩, fun g => g.2⟩

/-- **More than six topics, nothing excluded.** The unfiltered list `f` decides, whatever the parameters say: one of its labels has to be asked for or be outside the published
topics. -/
theorem many_topics (c : Post F) (a : Answer) (f : List Int) (h1 : 6 < q.topics.length) (h2 : q.excluded = []) (h3 : f ≠ []) (ha : a.unfiltered = some f) :
    write (chosen table q) c (.found a) = { c with filtered := some f, unfiltered := none } ∧
    (keeps T q.ask (write (chosen table q) c (.found a)) = true ↔ ∃ x, x ∈ f ∧ (x ∈ T.expand q.topics ∨ x ∉ T.production)) := by
  rw [chosen_wide table q (wide_many q h1)]
  refine ⟨?_, keeps_many T q.ask (write .unfiltered c (.found a)) h1 h2 f h3 ha⟩
  show ({ c with filtered := a.unfiltered, unfiltered := none } : Post F) = _
  rw [ha]

/-- **Excluded topics.** The unfiltered list `f` decides here too, also with one to six topics, so the experiment of the parameters is not used and the way over the supertopic
is closed. No label may be excluded, itself or by the expansion. If there are topics, one label has to pass them as well. -/
theorem excluded_topics (c : Post F) (a : Answer) (f : List Int) (h1 : q.excluded ≠ []) (h2 : f ≠ []) (ha : a.unfiltered = some f) :
    write (chosen table q) c (.found a) = { c with filtered := some f, unfiltered := none } ∧
    (q.topics = [] → (keeps T q.ask (write (chosen table q) c (.found a)) = true ↔ ∀ x, x ∈ f → x ∉ T.expand q.excluded ∧ x ∉ q.excluded)) ∧
    (q.topics ≠ [] → q.topics.length ≤ 6 → (keeps T q.ask (write (chosen table q) c (.found a)) = true ↔
      (∃ t, t ∈ q.topics ∧ ∃ x, x ∈ f ∧ x ∈ T.labels t) ∧ ∀ x, x ∈ f → x ∉ T.expand q.excluded ∧ x ∉ q.excluded)) ∧
    (6 < q.topics.length → (keeps T q.ask (write (chosen table q) c (.found a)) = true ↔
      (∃ x, x ∈ f ∧ (x ∈ T.expand q.topics ∨ x ∉ T.production)) ∧ ∀ x, x ∈ f → x ∉ T.expand q.excluded ∧ x ∉ q.excluded)) := by
  rw [chosen_wide table q (wide_excluded q h1)]
  refine ⟨?_, fun g => ?_, fun g l => ?_, fun g => ?_⟩
  · show ({ c with filtered := a.unfiltered, unfiltered := none } : Post F) = _
    rw [ha]
  · exact (keeps_excluded T q.ask (write .unfiltered c (.found a)) g h1 f ha).trans ⟨fun n => n.2, fun n => ⟨h2, n⟩⟩
  · exact keeps_few_excluded T q.ask (write .unfiltered c (.found a)) g l h1 f ha rfl
  · exact keeps_many_excluded T q.ask (write .unfiltered c (.found a)) g h1 f h2 ha

/-! ## A topic or an excluded topic named twice -/

/-- **A repeated topic counts.** One topic seven times is a request for more than six. A post without data is then kept, and with the topic once it is removed. -/
theorem seven_copies (t : Int) (c : Post F) :
    runBoth fm table T stats Src.apply TopicFilter.Src.filter { q with topics := List.replicate 7 t, excluded := [] } [c] [.empty] =
      some (resultV ([{ c with filtered := none, unfiltered := none }], [])) ∧
    runBoth fm table T stats Src.apply TopicFilter.Src.filter { q with topics := [t], excluded := [] } [c] [.empty] =
      some (resultV ([], [{ c with filtered := none, unfiltered := none }])) :=
  ⟨(both_run fm table _ [c] [.empty] T stats).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
    (both_run fm table _ [c] [.empty] T stats).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))⟩

/-- **As long as there are at most six**, a topic that is named again at the end changes nothing, in the experiment and in the result. -/
theorem repeated_topic (t : Int) (h : t ∈ q.topics) (h6 : q.topics.length + 1 ≤ 6) : chosen table (q.again t) = chosen table q ∧
    runBoth fm table T stats Src.apply TopicFilter.Src.filter (q.again t) cs vals = runBoth fm table T stats Src.apply TopicFilter.Src.filter q cs vals := by
  have same := again_same T table q t h h6
  refine ⟨same.1, ?_⟩
  rw [both_run, both_run, same.1, outcome_same T (q.again t).ask q.ask _ same.2.1 same.2.2]

/-- **An excluded topic that is named again changes nothing**, if `expand` depends only on which topics are in its set. In Rust it gets a `HashSet`. -/
theorem repeated_exclusion (e : Int) (h : e ∈ q.excluded) (hT : ∀ l m : List Int, (∀ x, x ∈ l ↔ x ∈ m) → ∀ x, x ∈ T.expand l ↔ x ∈ T.expand m) :
    chosen table (q.excludedAgain e) = chosen table q ∧
    runBoth fm table T stats Src.apply TopicFilter.Src.filter (q.excludedAgain e) cs vals = runBoth fm table T stats Src.apply TopicFilter.Src.filter q cs vals := by
  have same := excluded_again_same T table q e h hT
  refine ⟨same.1, ?_⟩
  rw [both_run, both_run, same.1, outcome_same T (q.excludedAgain e).ask q.ask _ same.2.1 same.2.2]

/-! ## Examples

Without overrides, with the experiment `PostBased50Pct`, and with tables in which every topic stands for itself. -/

/-- A request with these topics and excluded topics. -/
def asking (topics excluded : List Int) : Request F := { topics, excluded, id := "PostBased50Pct", overrides := "" }

/-- **Old labels.** Three posts come in with the label 42, and 42 is asked for. The lookup of the first failed, so it is kept by its old label. The second has no data and is
removed. The third is found with the label 44 and is removed. -/
theorem old_labels : runBoth fm (fun _ => []) plainTopics stats Src.apply TopicFilter.Src.filter (asking [42] [])
      [numbered 1 [42], numbered 2 [42], numbered 3 [42]] [.failed, .empty, .found { post50 := some [44] }] =
    some (resultV ([numbered 1 [42]], [{ numbered 2 [42] with filtered := none }, numbered 3 [44]])) :=
  (both_run fm _ _ _ _ plainTopics stats).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))

/-- **An excluded topic changes which list is read.** The post has 42 in the list of the experiment and 44 in the unfiltered one. A request for 42 keeps it. If 99 is excluded
as well, the same post is removed, though it has 99 in no list. -/
theorem exclusion_changes_list (c : Post F) :
    runBoth fm (fun _ => []) plainTopics stats Src.apply TopicFilter.Src.filter (asking [42] []) [c] [.found { post50 := some [42], unfiltered := some [44] }] =
      some (resultV ([{ c with filtered := some [42], unfiltered := some [44] }], [])) ∧
    runBoth fm (fun _ => []) plainTopics stats Src.apply TopicFilter.Src.filter (asking [42] [99]) [c] [.found { post50 := some [42], unfiltered := some [44] }] =
      some (resultV ([], [{ c with filtered := some [44], unfiltered := none }])) :=
  ⟨(both_run fm _ _ _ _ plainTopics stats).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
    (both_run fm _ _ _ _ plainTopics stats).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))⟩

/-- **The removed posts need not keep their order.** Topic 42 is asked for and 43 is excluded. No post has labels before the hydrator. The first is found with both topics and
is removed second, after the second post, which has neither. -/
theorem removed_out_of_order : runBoth fm (fun _ => []) plainTopics stats Src.apply TopicFilter.Src.filter (asking [42] [43]) [numbered 1 [], numbered 2 [], numbered 3 []]
      [.found { unfiltered := some [42, 43] }, .found { unfiltered := some [44] }, .found { unfiltered := some [42] }] =
    some (resultV ([numbered 3 [42]], [numbered 2 [44], numbered 1 [42, 43]])) :=
  (both_run fm _ _ _ _ plainTopics stats).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))

/-- The texts in the theorems are what the reader gives for the published ones. `TopicHydrationProof/Reader.lean` says what it rewrites. -/
theorem parsed_texts : parseItem Src.enable.src = some Src.enable ∧ parseItem Src.experiment.src = some Src.experiment ∧ parseItem Src.apply.src = some Src.apply ∧
    parseItem Src.parse.src = some Src.parse ∧ parseItem Src.labelsFor.src = some Src.labelsFor ∧ parseItem Src.resolve.src = some Src.resolve :=
  ⟨Src.enable.parses, Src.experiment.parses, Src.apply.parses, Src.parse.parses, Src.labelsFor.parses, Src.resolve.parses⟩

end TopicHydration
