import TopicHydration
import TopicHierarchyProof.Run
import TopicHierarchyProof.Facts

/-!
# X's topic tables, by their published text, in the hydrator and the filter

`TopicFilter.lean` and `TopicHydration.lean` hold for arbitrary topic functions `T`, and their published instance came from tables that were written by hand in
`Filters.lean`. This file closes that gap. It starts from the text of `impl TopicIdExpansion` in home-mixer/filters/topic_ids_filter.rs: all constants and all six functions.

1. The parsed texts are run with `Bridge.eval`, for **every** number and every set. The results are those of `Filters.lean`.
2. So the filter, and the hydrator with the filter, do the same with the functions of the texts (`fromText order`) as with `TopicFilter.published`.
3. Then follow facts and examples with X's own topic numbers.

Rust's `HashSet` has no fixed order. `order` stands for the order in which a loop visits a set and is **arbitrary**: `Visits order` only says that no member is left out and
none is added. What is trusted is listed in `TopicHierarchyProof/Reader.lean` and `TopicHierarchyProof/Context.lean`.

Nothing here says how a post gets its topic labels, what the names of the topics mean to anyone, or which requests X's apps send. The filter compares numbers.
-/
namespace TopicHierarchy
open Bridge
open TopicFilter (Post Topics idV idsV setV resultV outcome published run_of)
open TopicHydration (Request Look Answer Table runBoth chosen write hydrated keeps asking)
open XFilters.Topic
variable {F : Type}

/-! ## The six functions -/

section
variable (fm : FloatModel F) {order : List Int → List Int}

/-- **`category_ids`, `supertopic`, `expand_supertopic` and `resolve_first`**, for every number, also one that is no topic. None of them panics. -/
theorem lookups_result (t : Int) :
    run (tableCtx fm) Src.category [idV t] = some (optV idsV (XFilters.categoryIds t)) ∧
    run (tableCtx fm) Src.supertopic [idV t] = some (idV (XFilters.supertopic t)) ∧
    run (expandSupertopicCtx fm) Src.expandSupertopic [idV t] = some (setV (XFilters.expandSupertopic t)) ∧
    run (tableCtx fm) Src.resolveFirst [idV t] = some (idV t) := by
  have one := run_of (G := tableCtx fm) (f := Src.category) (as := [idV t]) (category_run fm [] t)
  have two := run_of (G := tableCtx fm) (f := Src.supertopic) (as := [idV t]) (supertopic_run fm [] t)
  have three := run_of (G := expandSupertopicCtx fm) (f := Src.expandSupertopic) (as := [idV t]) (expandSupertopic_run fm [] t)
  have four := run_of (G := tableCtx fm) (f := Src.resolveFirst) (as := [idV t]) (resolveFirst_run fm [] t)
  rw [category_model] at one
  rw [parent_model] at two
  rw [members_model, parent_model] at three
  exact ⟨one, two, three, four⟩

/-- **`expand`**, for every set and every order of its loop: a set with exactly the members that `Filters.lean` gives. `l` may name a topic twice. The result does not. -/
theorem expand_result (h : Visits order) (l : List Int) :
    ∃ r, run (expandCtx fm order) Src.expand [setV l] = some (setV r) ∧ r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ XFilters.expand l :=
  ⟨gathered (order l), run_of (G := expandCtx fm order) (f := Src.expand) (as := [setV l]) (expand_run fm order [] l), nodup_addAll (order l) [] List.nodup_nil, expand_model h l⟩

/-- **`all_production_topic_ids`**, in the same way. -/
theorem production_result (h : Visits order) :
    ∃ r, run (productionCtx fm order) Src.production [] = some (setV r) ∧ r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ XFilters.allProduction :=
  ⟨gathered (order asked), run_of (G := productionCtx fm order) (f := Src.production) (as := []) (production_run fm order []), nodup_addAll (order asked) [] List.nodup_nil,
    production_model h⟩

/-- **What the filter is linked against.** On a set and on a number, the functions that `TopicFilter.ctx` gets from `fromText order` do what the texts do. Rust's types allow no
other arguments. -/
theorem linked_functions (order : List Int → List Int) (s : Env F) :
    (∀ l, expandText fm order [.val (setV l)] s = TopicFilter.expandFn (fromText order) [.val (setV l)] s) ∧
    productionText fm order [] s = TopicFilter.productionFn (fromText order) [] s ∧
    (∀ t, expandSupertopicText fm [.val (idV t)] s = TopicFilter.supertopicFn (fromText order) [.val (idV t)] s) ∧
    ∀ t, categoryText fm [.val (idV t)] s = TopicFilter.categoryFn (fromText order) [.val (idV t)] s :=
  ⟨fun l => (expand_run fm order s l).trans (TopicFilter.expand_ok (fromText order) l s).symm, production_run fm order s, expandSupertopic_run fm s, category_run fm s⟩
end

/-! ## In the filter and after the hydrator -/

section
variable (fm : FloatModel F) (stats : Bool) (table : Table) {order : List Int → List Int} (h : Visits order)
include h

/-- **The filter** does the same with the functions of the texts and with `published`, for every request and all posts, in the same order. -/
theorem filter_same (q : TopicFilter.Ask F) (cs : List (Post F)) :
    TopicFilter.runFilter fm (fromText order) stats TopicFilter.Src.filter q cs = TopicFilter.runFilter fm published stats TopicFilter.Src.filter q cs :=
  (TopicFilter.filter_run fm (fromText order) stats q cs).trans
    ((congrArg (fun r => some (resultV r)) (outcome_alike (alike h) q cs)).trans (TopicFilter.filter_run fm published stats q cs).symm)

/-- **The model in `Filters.lean`** is what the texts of the filter and of the tables do together. -/
theorem model_same (q : XFilters.Query) (xs : List XFilters.Cand) :
    TopicFilter.runFilter fm (fromText order) stats TopicFilter.Src.filter (TopicFilter.askOf q) (xs.map TopicFilter.postOf) =
      some (resultV (TopicFilter.posts (XFilters.topicIdsFilter.run q xs))) :=
  (filter_same fm stats h (TopicFilter.askOf q) (xs.map TopicFilter.postOf)).trans (TopicFilter.published_model fm stats q xs).2

/-- **The hydrator and then the filter**, for every request, all posts, all lookups and all overrides. -/
theorem chain_same (q : Request F) (cs : List (Post F)) (vals : List Look) :
    runBoth fm table (fromText order) stats TopicHydration.Src.apply TopicFilter.Src.filter q cs vals =
      some (resultV (outcome published q.ask (hydrated (chosen table q) cs vals))) :=
  (TopicHydration.both_run fm table q cs vals (fromText order) stats).trans (congrArg (fun r => some (resultV r)) (outcome_alike (alike h) q.ask _))

/-- **One post and its lookup.** `keeps published` decides. -/
theorem one_post (q : Request F) (c : Post F) (v : Look) :
    runBoth fm table (fromText order) stats TopicHydration.Src.apply TopicFilter.Src.filter q [c] [v] =
      some (resultV (if keeps published q.ask (write (chosen table q) c v) = true then ([write (chosen table q) c v], []) else ([], [write (chosen table q) c v]))) :=
  (chain_same fm stats table h q [c] [v]).trans (congrArg (fun r => some (resultV r)) (outcome_one published q.ask (write (chosen table q) c v)))

/-- **An excluded topic that is named again changes nothing.** `TopicHydration.repeated_exclusion` has a condition on `expand`. The published one meets it. -/
theorem repeated_exclusion (q : Request F) (cs : List (Post F)) (vals : List Look) (e : Int) (he : e ∈ q.excluded) :
    runBoth fm table (fromText order) stats TopicHydration.Src.apply TopicFilter.Src.filter (q.excludedAgain e) cs vals =
      runBoth fm table (fromText order) stats TopicHydration.Src.apply TopicFilter.Src.filter q cs vals :=
  (TopicHydration.repeated_exclusion fm table (fromText order) stats q cs vals e he fun l m same x =>
    (expand_model h l x).trans ((expand_members same x).trans (expand_model h m x).symm)).2
end

/-! ## What is in the tables -/

/-- **The sizes.** 119 constants with 119 different numbers. 90 topics have a category and 83 have a supertopic, and none is in two arms, so the order of the arms does not
matter. `all_production_topic_ids` starts from 84 topics. -/
theorem table_sizes : (named.length = 119 ∧ knownIds.Nodup) ∧ (categories.length = 90 ∧ (categories.flatMap fun r => r.1).Nodup) ∧
    ((parentRows.flatMap fun r => r.1).length = 83 ∧ (parentRows.flatMap fun r => r.1).Nodup) ∧ asked.length = 84 ∧ asked.Nodup :=
  ⟨⟨by kernel_rfl, distinct_nodup _ (by kernel_rfl)⟩, ⟨by kernel_rfl, distinct_nodup _ (by kernel_rfl)⟩, ⟨by kernel_rfl, distinct_nodup _ (by kernel_rfl)⟩, by kernel_rfl,
    distinct_nodup _ (by kernel_rfl)⟩

/-- **The published topics are the constants without the four groups** `SCIENCE_TECHNOLOGY`, `ENTERTAINMENT`, `BUSINESS_FINANCE` and `SPORTS`. A group has a category, and is not
in it. -/
theorem published_topics : (∀ t, t ∈ XFilters.allProduction ↔ t ∈ knownIds ∧ t ∉ groups) ∧ ∀ g, g ∈ groups → ∃ l, XFilters.categoryIds g = some l ∧ g ∉ l :=
  ⟨published_iff, group_category⟩

/-- **A number that is no constant** has no category, is its own supertopic, expands to itself, is not published, and is in the expansion of no other topic. -/
theorem unknown_number (t : Int) (h : t ∉ knownIds) : XFilters.categoryIds t = none ∧ XFilters.supertopic t = t ∧ XFilters.expandOne t = [t] ∧
    t ∉ XFilters.allProduction ∧ ∀ k, k ≠ t → t ∉ XFilters.expandOne k := by
  have one := unknown_text t h
  have two := unknown_nowhere t h
  rw [category_model, parent_model, members_model] at one
  rw [members_model] at two
  exact ⟨one.1, one.2.1, one.2.2, two⟩

/-- **Topics around AI, basketball and soccer.** The supertopic goes one step up: NBA counts as basketball there, and not as sports. -/
theorem topic_facts :
    (XFilters.expandOne XAI_AI = [XAI_AI] ∧ XFilters.expandSupertopic XAI_AI = [XAI_TECHNOLOGY]) ∧
    (XFilters.expandOne XAI_SOFTWARE_DEVELOPMENT = [XAI_SOFTWARE_DEVELOPMENT] ∧ XFilters.expandSupertopic XAI_SOFTWARE_DEVELOPMENT = [XAI_TECHNOLOGY]) ∧
    (XFilters.supertopic XAI_NBA = XAI_BASKETBALL ∧ XFilters.supertopic XAI_BASKETBALL = XAI_SPORTS_REAL ∧
      (XFilters.expandSupertopic XAI_NBA).contains XAI_WNBA = true ∧ (XFilters.expandSupertopic XAI_NBA).contains XAI_SPORTS_REAL = false) ∧
    (XFilters.supertopic XAI_PREMIER_LEAGUE = XAI_SOCCER ∧ (XFilters.expandOne XAI_SOCCER).contains XAI_PREMIER_LEAGUE = false ∧
      (XFilters.expandOne XAI_SOCCER).contains XAI_UEFA_CL = true) :=
  ⟨⟨by kernel_rfl, by kernel_rfl⟩, ⟨by kernel_rfl, by kernel_rfl⟩, ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩, ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩⟩

/-! ## What follows for a post

The next theorems start from the texts of the hydrator, of the filter and of the tables. Each has one post and its lookup. By `chain_same` and
`TopicHydration.chain_result` a post is judged by its own labels only. -/

section
variable (fm : FloatModel F) (stats : Bool) (table : Table) {order : List Int → List Int} (h : Visits order)
include h

/-- **An unknown topic is asked for**, alone. The post is kept exactly if the list of the chosen experiment has that number. The way over the supertopic adds nothing. -/
theorem unknown_request (q : Request F) (c : Post F) (a : Answer) (t : Int) (f : List Int) (ht : t ∉ knownIds) (h1 : q.topics = [t]) (h2 : q.excluded = [])
    (ha : a.labels (chosen table q) = some f) :
    runBoth fm table (fromText order) stats TopicHydration.Src.apply TopicFilter.Src.filter q [c] [.found a] =
      some (resultV (if t ∈ f then ([write (chosen table q) c (.found a)], []) else ([], [write (chosen table q) c (.found a)]))) := by
  rw [one_post fm stats table h q c (.found a)]
  by_cases m : t ∈ f
  · rw [ite_eq_left ((keeps_unknown table q c a t f ht h1 h2 ha).mpr m), ite_eq_left m]
  · rw [ite_eq_right fun g => m ((keeps_unknown table q c a t f ht h1 h2 ha).mp g), ite_eq_right m]

/-- **More than six topics are asked for**, and nothing is excluded. A post is kept if its unfiltered list has a number that is not published: one that is no constant, or
one of the four groups. This holds whatever was asked for and whatever other labels the post has. -/
theorem unpublished_label (q : Request F) (c : Post F) (a : Answer) (f : List Int) (x : Int) (h1 : 6 < q.topics.length) (h2 : q.excluded = [])
    (ha : a.unfiltered = some f) (m : x ∈ f) (hx : x ∉ knownIds ∨ x ∈ groups) :
    runBoth fm table (fromText order) stats TopicHydration.Src.apply TopicFilter.Src.filter q [c] [.found a] =
      some (resultV ([{ c with filtered := some f, unfiltered := none }], [])) := by
  have many := TopicHydration.many_topics table published q c a f h1 h2 (TopicHydration.ne_of_mem m) ha
  have out : x ∉ XFilters.allProduction := fun g => hx.elim (fun n => n ((published_iff x).mp g).1) (((published_iff x).mp g).2 ·)
  rw [one_post fm stats table h q c (.found a), ite_eq_left (many.2.mpr ⟨x, m, .inr out⟩), many.1]
end

/-! ## Examples with X's topic numbers

The experiment is `PostBased50Pct`, without overrides. The names are those of X's constants. The labels are made up: nothing here says that X gives such labels to a post. -/

/-- The published hydrator and filter with the published tables, all by their texts, for one post. `chosen'` is its list for the experiment, and `all` its unfiltered list. -/
abbrev onePost (fm : FloatModel F) (stats : Bool) (order : List Int → List Int) (topics excluded : List Int) (c : Post F) (chosen' all : List Int) : Option (Val F) :=
  runBoth fm (fun _ => []) (fromText order) stats TopicHydration.Src.apply TopicFilter.Src.filter (asking topics excluded) [c]
    [.found { post50 := some chosen', unfiltered := some all }]

/-- The post with these labels is kept. The hydrator writes both lists if nothing is excluded and at most six topics are asked for. -/
abbrev keptWith (c : Post F) (f : List Int) (u : Option (List Int)) : Option (Val F) := some (resultV ([{ c with filtered := some f, unfiltered := u }], []))
/-- It is removed. -/
abbrev removedWith (c : Post F) (f : List Int) (u : Option (List Int)) : Option (Val F) := some (resultV ([], [{ c with filtered := some f, unfiltered := u }]))

section
variable (fm : FloatModel F) (stats : Bool) {order : List Int → List Int} (h : Visits order) (c : Post F)
include h

/-- **AI is asked for, and only the unfiltered list has it.** Then the other list has to have the supertopic, `XAI_TECHNOLOGY`. `XAI_SOFTWARE_DEVELOPMENT` is not enough, though it
has the same supertopic. And `XAI_TECHNOLOGY` alone is not enough either. -/
theorem ai_over_technology :
    onePost fm stats order [XAI_AI] [] c [XAI_TECHNOLOGY] [XAI_AI] = keptWith c [XAI_TECHNOLOGY] (some [XAI_AI]) ∧
    onePost fm stats order [XAI_AI] [] c [XAI_SOFTWARE_DEVELOPMENT] [XAI_AI] = removedWith c [XAI_SOFTWARE_DEVELOPMENT] (some [XAI_AI]) ∧
    onePost fm stats order [XAI_AI] [] c [XAI_TECHNOLOGY] [XAI_SOFTWARE_DEVELOPMENT] = removedWith c [XAI_TECHNOLOGY] (some [XAI_SOFTWARE_DEVELOPMENT]) :=
  ⟨(chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
    (chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
    (chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))⟩

/-- **For NBA the same way lets a sibling in.** The category of `XAI_BASKETBALL` has `XAI_WNBA`, so a post with `XAI_WNBA` in the one list and `XAI_NBA` in the other is kept.
Two steps up is too far: `XAI_SPORTS_REAL` does not do. -/
theorem nba_over_basketball :
    onePost fm stats order [XAI_NBA] [] c [XAI_WNBA] [XAI_NBA] = keptWith c [XAI_WNBA] (some [XAI_NBA]) ∧
    onePost fm stats order [XAI_NBA] [] c [XAI_SPORTS_REAL] [XAI_NBA] = removedWith c [XAI_SPORTS_REAL] (some [XAI_NBA]) :=
  ⟨(chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
    (chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))⟩

/-- **To exclude a topic that the post does not have can remove the post, or bring it back.** AI is asked for. With `SPORTS` excluded the unfiltered list decides alone. A post
with AI only in the list of the experiment is then removed, and a post with AI only in the unfiltered list is then kept. Neither has a label of `SPORTS`. -/
theorem excluded_sports_both_ways :
    (onePost fm stats order [XAI_AI] [] c [XAI_AI] [XAI_SOFTWARE_DEVELOPMENT] = keptWith c [XAI_AI] (some [XAI_SOFTWARE_DEVELOPMENT]) ∧
      onePost fm stats order [XAI_AI] [SPORTS] c [XAI_AI] [XAI_SOFTWARE_DEVELOPMENT] = removedWith c [XAI_SOFTWARE_DEVELOPMENT] none) ∧
    (onePost fm stats order [XAI_AI] [] c [XAI_SOFTWARE_DEVELOPMENT] [XAI_AI] = removedWith c [XAI_SOFTWARE_DEVELOPMENT] (some [XAI_AI]) ∧
      onePost fm stats order [XAI_AI] [SPORTS] c [XAI_SOFTWARE_DEVELOPMENT] [XAI_AI] = keptWith c [XAI_AI] none) :=
  ⟨⟨(chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
      (chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))⟩,
    ⟨(chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
      (chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))⟩⟩

/-- **To exclude soccer does not exclude every league.** `XAI_UEFA_CL` is in the category of `XAI_SOCCER`. `XAI_PREMIER_LEAGUE` is not, so a post with that label alone stays. The
group `SPORTS` has both. -/
theorem excluded_soccer :
    onePost fm stats order [] [XAI_SOCCER] c [] [XAI_UEFA_CL] = removedWith c [XAI_UEFA_CL] none ∧
    onePost fm stats order [] [XAI_SOCCER] c [] [XAI_PREMIER_LEAGUE] = keptWith c [XAI_PREMIER_LEAGUE] none ∧
    onePost fm stats order [] [SPORTS] c [] [XAI_PREMIER_LEAGUE] = removedWith c [XAI_PREMIER_LEAGUE] none :=
  ⟨(chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
    (chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
    (chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))⟩

/-- **A group as a label.** A post whose only label, in both lists, is the group itself does not answer a request for that group. To exclude the group does remove it. -/
theorem group_as_label (g : Int) (hg : g ∈ groups) :
    onePost fm stats order [g] [] c [g] [g] = removedWith c [g] (some [g]) ∧ onePost fm stats order [] [g] c [g] [g] = removedWith c [g] none := by
  rcases group_cases hg with rfl | rfl | rfl | rfl <;>
    exact ⟨(chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl)),
      (chain_same fm stats _ h _ _ _).trans (congrArg (fun r => some (resultV r)) (by kernel_rfl))⟩
end

/-- The texts in the theorems are what the reader gives for the published ones. `TopicHierarchyProof/Reader.lean` says what it rewrites. -/
theorem parsed_texts : parseItems Src.constants.src = some Src.constants ∧ parseItem Src.category.src = some Src.category ∧ parseItem Src.expand.src = some Src.expand ∧
    parseItem Src.production.src = some Src.production ∧ parseItem Src.resolveFirst.src = some Src.resolveFirst ∧ parseItem Src.supertopic.src = some Src.supertopic ∧
    parseItem Src.expandSupertopic.src = some Src.expandSupertopic :=
  ⟨Src.constants.parses, Src.category.parses, Src.expand.parses, Src.production.parses, Src.resolveFirst.parses, Src.supertopic.parses, Src.expandSupertopic.parses⟩

end TopicHierarchy
