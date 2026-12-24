import TopicHierarchyProof.Tables

/-!
# Facts about the published tables and about one post

The kernel evaluates the statements about the tables. The rest follows from the theorems of `TopicFilterProof/Facts.lean` and `TopicHydrationProof/Facts.lean`.
-/
namespace TopicHierarchy
open Bridge
open TopicFilter (Ask Post Topics outcome published)
open TopicHydration (Request Look Answer Table chosen write keeps)
variable {F : Type}

/-! ## Lists without repetition -/

def distinct : List Int → Bool
  | [] => true
  | a :: l => !l.contains a && distinct l
theorem distinct_nodup : ∀ l : List Int, distinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have both := Bool.and_eq_true_iff.mp (show (!l.contains a && distinct l) = true from h)
    exact List.nodup_cons.mpr ⟨(TopicFilter.not_in l a).mp both.1, distinct_nodup l both.2⟩

/-! ## The four groups -/

/-- The four constants without `XAI_` that are sets of topics. -/
def groups : List Int := [XFilters.Topic.SCIENCE_TECHNOLOGY, XFilters.Topic.ENTERTAINMENT, XFilters.Topic.BUSINESS_FINANCE, XFilters.Topic.SPORTS]

theorem group_cases {g : Int} (h : g ∈ groups) :
    g = XFilters.Topic.SCIENCE_TECHNOLOGY ∨ g = XFilters.Topic.ENTERTAINMENT ∨ g = XFilters.Topic.BUSINESS_FINANCE ∨ g = XFilters.Topic.SPORTS := by
  rcases List.mem_cons.mp h with e | h
  · exact .inl e
  rcases List.mem_cons.mp h with e | h
  · exact .inr (.inl e)
  rcases List.mem_cons.mp h with e | h
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (List.mem_singleton.mp h)))

/-- Whether there is a list, and `g` is not in it. -/
def lacks (g : Int) : Option (List Int) → Bool
  | some l => !l.contains g
  | none => false
def groupsLack : Bool := groups.all fun g => lacks g (XFilters.categoryIds g)
/-- Whether every constant is a published topic or a group, and not both. -/
def onlyGroups : Bool := knownIds.all fun t => XFilters.allProduction.contains t == !groups.contains t
theorem groups_lack : groupsLack = true := by kernel_rfl
theorem only_groups : onlyGroups = true := by kernel_rfl

theorem group_category (g : Int) (h : g ∈ groups) : ∃ l, XFilters.categoryIds g = some l ∧ g ∉ l := by
  have one : lacks g (XFilters.categoryIds g) = true := List.all_eq_true.mp groups_lack g h
  cases e : XFilters.categoryIds g with
  | none =>
    rw [e] at one
    exact absurd (show false = true from one) Bool.false_ne_true
  | some l =>
    rw [e] at one
    exact ⟨l, rfl, (TopicFilter.not_in l g).mp one⟩

theorem published_iff (t : Int) : t ∈ XFilters.allProduction ↔ t ∈ knownIds ∧ t ∉ groups := by
  have rule : t ∈ knownIds → XFilters.allProduction.contains t = !groups.contains t := fun k => beq_iff_eq.mp (List.all_eq_true.mp only_groups t k)
  constructor
  · intro m
    by_cases k : t ∈ knownIds
    · exact ⟨k, (TopicFilter.not_in groups t).mp ((rule k).symm.trans (List.contains_iff_mem.mpr m))⟩
    · exact absurd m (unknown_nowhere t k).1
  · intro g
    exact List.contains_iff_mem.mp ((rule g.1).trans ((TopicFilter.not_in groups t).mpr g.2))

/-! ## `expand` depends on the set alone -/

theorem expand_members {l m : List Int} (h : ∀ x, x ∈ l ↔ x ∈ m) (x : Int) : x ∈ XFilters.expand l ↔ x ∈ XFilters.expand m := by
  unfold XFilters.expand
  exact List.mem_flatMap.trans ((exists_congr fun t => and_congr (h t) Iff.rfl).trans List.mem_flatMap.symm)

/-! ## One post -/

/-- The filter on one post. -/
theorem outcome_one (T : Topics) (q : Ask F) (c : Post F) : outcome T q [c] = if keeps T q c = true then ([c], []) else ([], [c]) := by
  refine Prod.ext ((TopicFilter.outcome_kept T q [c]).trans ?_) ((TopicFilter.outcome_removed T q [c]).trans ?_)
  · unfold keeps
    simp only [List.filter_cons, List.filter_nil]
    cases TopicFilter.exclusionOk T q c <;> cases TopicFilter.topicOk T q c <;> rfl
  · unfold keeps
    simp only [List.filter_cons, List.filter_nil]
    cases TopicFilter.exclusionOk T q c <;> cases TopicFilter.topicOk T q c <;> rfl

/-- A request for one number that is no constant. -/
theorem keeps_unknown (table : Table) (q : Request F) (c : Post F) (a : Answer) (t : Int) (f : List Int) (ht : t ∉ knownIds) (h1 : q.topics = [t]) (h2 : q.excluded = [])
    (ha : a.labels (chosen table q) = some f) : keeps published q.ask (write (chosen table q) c (.found a)) = true ↔ t ∈ f := by
  have self := unknown_text t ht
  have own : published.labels t = [t] := by
    show XFilters.expandOne t = [t]
    rw [← members_model]
    exact self.2.2
  have up : published.supertopic t = [t] := by
    show XFilters.expandOne (XFilters.supertopic t) = [t]
    rw [← members_model, ← parent_model, self.2.1]
    exact self.2.2
  have some' : q.topics ≠ [] := by
    rw [h1]
    exact List.cons_ne_nil t []
  have few : q.topics.length ≤ 6 := by
    rw [h1]
    exact Nat.succ_le_succ (Nat.zero_le 5)
  refine (TopicHydration.few_topics table published q c a f some' few h2 ha).trans ⟨?_, fun m => ?_⟩
  · intro ⟨u, m, hit⟩
    rw [h1] at m
    rw [List.mem_singleton.mp m, own, up] at hit
    have one : ∀ x, x ∈ f ∧ x ∈ [t] → t ∈ f := fun x g => by
      rw [← List.mem_singleton.mp g.2]
      exact g.1
    exact hit.elim (fun g => g.elim one) fun g => g.2.2.elim one
  · refine ⟨t, ?_, .inl ⟨t, m, ?_⟩⟩
    · rw [h1]
      exact List.mem_singleton.mpr rfl
    · rw [own]
      exact List.mem_singleton.mpr rfl

end TopicHierarchy
