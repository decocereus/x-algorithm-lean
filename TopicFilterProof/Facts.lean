import TopicFilterProof.Context

/-!
# What the specification says

`outcome` in `Context.lean` follows the two statements of `filter`. Here it is one list of kept posts and one list of removed posts, and the questions about a post are
statements about its labels. The topic functions stay arbitrary.
-/
namespace TopicFilter
open Bridge
variable {F : Type}

/-! ## Two filters after each other -/

/-- What the topics of the request ask of a post. Without topics it is nothing. -/
def topicOk (T : Topics) (q : Ask F) (c : Post F) : Bool := q.topics.isEmpty || firstKeeps T q.topics c
/-- What the excluded topics ask of a post. Without them it is nothing. -/
def exclusionOk (T : Topics) (q : Ask F) (c : Post F) : Bool := q.excluded.isEmpty || exclusionKeeps T q.excluded c.filtered

theorem filter_all {α : Type} (l : List α) : l = l.filter fun _ => true := (List.filter_eq_self.mpr fun _ _ => rfl).symm
theorem filter_none {α : Type} (l : List α) : [] = l.filter fun _ => false := (List.filter_eq_nil_iff.mpr fun _ _ h => Bool.false_ne_true h).symm

theorem byTopics_cut (T : Topics) (q : Ask F) (cs : List (Post F)) : byTopics T q cs = cut (topicOk T q) cs := by
  show (if q.topics.isEmpty then (cs, []) else cut (firstKeeps T q.topics) cs) = cut (fun c => q.topics.isEmpty || firstKeeps T q.topics c) cs
  cases q.topics.isEmpty with
  | true => exact Prod.ext (filter_all cs) (filter_none cs)
  | false => rfl
theorem byExclusion_cut (T : Topics) (q : Ask F) (r : List (Post F) × List (Post F)) :
    byExclusion T q r = ((cut (exclusionOk T q) r.1).1, r.2 ++ (cut (exclusionOk T q) r.1).2) := by
  show (if q.excluded.isEmpty then r else ((cut (fun c => exclusionKeeps T q.excluded c.filtered) r.1).1, r.2 ++ (cut (fun c => exclusionKeeps T q.excluded c.filtered) r.1).2)) =
    ((cut (fun c => q.excluded.isEmpty || exclusionKeeps T q.excluded c.filtered) r.1).1,
      r.2 ++ (cut (fun c => q.excluded.isEmpty || exclusionKeeps T q.excluded c.filtered) r.1).2)
  cases q.excluded.isEmpty with
  | true => exact Prod.ext (filter_all r.1) ((List.append_nil r.2).symm.trans (congrArg (r.2 ++ ·) (filter_none r.1)))
  | false => rfl

/-- Kept: the posts that pass both, in the order given. -/
theorem outcome_kept (T : Topics) (q : Ask F) (cs : List (Post F)) : (outcome T q cs).1 = cs.filter fun c => exclusionOk T q c && topicOk T q c := by
  unfold outcome
  rw [byTopics_cut, byExclusion_cut]
  exact List.filter_filter (p := exclusionOk T q) (q := topicOk T q)
/-- Removed: first what the topics of the request remove, then what the excluded topics remove from the rest, both in the order given. -/
theorem outcome_removed (T : Topics) (q : Ask F) (cs : List (Post F)) :
    (outcome T q cs).2 = (cs.filter fun c => !topicOk T q c) ++ cs.filter fun c => !exclusionOk T q c && topicOk T q c := by
  unfold outcome
  rw [byTopics_cut, byExclusion_cut]
  exact congrArg ((cs.filter fun c => !topicOk T q c) ++ ·) (List.filter_filter (p := fun c => !exclusionOk T q c) (q := topicOk T q))
/-- No post is lost, made up or doubled. -/
theorem outcome_perm (T : Topics) (q : Ask F) (cs : List (Post F)) : ((outcome T q cs).1 ++ (outcome T q cs).2).Perm cs := by
  unfold outcome
  rw [byTopics_cut, byExclusion_cut]
  have a := List.filter_append_perm (topicOk T q) cs
  have b := List.filter_append_perm (exclusionOk T q) (cs.filter (topicOk T q))
  show (((cs.filter (topicOk T q)).filter (exclusionOk T q)) ++
    ((cs.filter fun c => !topicOk T q c) ++ (cs.filter (topicOk T q)).filter fun c => !exclusionOk T q c)).Perm cs
  refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
  rw [← List.append_assoc]
  exact (b.append_right _).trans a

/-! ## The labels of a post -/

theorem any_mem (l r : List Int) : l.any r.contains = true ↔ ∃ x, x ∈ l ∧ x ∈ r :=
  List.any_eq_true.trans (exists_congr fun _ => and_congr Iff.rfl List.contains_iff_mem)
theorem not_in (l : List Int) (t : Int) : (!l.contains t) = true ↔ t ∉ l := by
  have h : l.contains t = true ↔ t ∈ l := List.contains_iff_mem
  cases e : l.contains t with
  | true => rw [e] at h; exact ⟨fun g => absurd g (by decide), fun g => absurd (h.mp rfl) g⟩
  | false => rw [e] at h; exact ⟨fun _ m => absurd (h.mpr m) Bool.false_ne_true, fun _ => rfl⟩

/-- An ordinary request needs a filtered label. An unfiltered one alone is not enough. -/
theorem ordinary_missing (T : Topics) (asked : List Int) (f u : Option (List Int)) (h : f.getD [] = []) : ordinaryKeeps T asked f u = false := by
  unfold ordinaryKeeps
  rw [h]
  refine List.any_eq_false.mpr fun t _ g => ?_
  have e : T.hit [] (u.getD []) t = false := by
    show (false || ((u.getD []).any (T.labels t).contains && false)) = false
    cases (u.getD []).any (T.labels t).contains <;> rfl
  rw [e] at g
  exact Bool.false_ne_true g
theorem hit_iff (T : Topics) (f u : List Int) (t : Int) :
    T.hit f u t = true ↔ (∃ x, x ∈ f ∧ x ∈ T.labels t) ∨ ((∃ x, x ∈ u ∧ x ∈ T.labels t) ∧ ∃ x, x ∈ f ∧ x ∈ T.supertopic t) := by
  simp only [Topics.hit, Bool.or_eq_true, Bool.and_eq_true, any_mem]
theorem ordinary_iff (T : Topics) (asked f : List Int) (u : Option (List Int)) :
    ordinaryKeeps T asked (some f) u = true ↔
      ∃ t, t ∈ asked ∧ ((∃ x, x ∈ f ∧ x ∈ T.labels t) ∨ ((∃ x, x ∈ u.getD [] ∧ x ∈ T.labels t) ∧ ∃ x, x ∈ f ∧ x ∈ T.supertopic t)) :=
  List.any_eq_true.trans (exists_congr fun t => and_congr Iff.rfl (hit_iff T f (u.getD []) t))

/-- A bulk request keeps a post without labels. -/
theorem bulk_missing (T : Topics) (asked : List Int) (f : Option (List Int)) (h : f.getD [] = []) : bulkKeeps T asked f = true := by
  cases f with
  | none => rfl
  | some l => cases (show l = [] from h); rfl
theorem gone_iff (T : Topics) (asked : List Int) (x : Int) : T.gone asked x = true ↔ x ∈ T.production ∧ x ∉ T.expand asked :=
  Bool.and_eq_true_iff.trans (and_congr List.contains_iff_mem (not_in _ _))
/-- With labels, one of them has to be asked for or be outside the published topics. -/
theorem bulk_iff (T : Topics) (asked f : List Int) (h : f ≠ []) :
    bulkKeeps T asked (some f) = true ↔ ∃ x, x ∈ f ∧ (x ∈ T.expand asked ∨ x ∉ T.production) := by
  cases f with
  | nil => exact absurd rfl h
  | cons a l =>
    show (!(a :: l).all (T.gone asked)) = true ↔ _
    rw [Bool.not_eq_true', List.all_eq_false]
    refine exists_congr fun x => and_congr Iff.rfl ((not_congr (gone_iff T asked x)).trans ?_)
    constructor
    · intro no
      by_cases e : x ∈ T.expand asked
      · exact .inl e
      · exact .inr fun p => no ⟨p, e⟩
    · intro yes both
      exact yes.elim both.2 fun p => p both.1

/-- Excluded topics remove a post without labels. -/
theorem exclusion_missing (T : Topics) (ex : List Int) (f : Option (List Int)) (h : f.getD [] = []) : exclusionKeeps T ex f = false := by
  cases f with
  | none => rfl
  | some l => cases (show l = [] from h); rfl
theorem exclusion_iff (T : Topics) (ex f : List Int) :
    exclusionKeeps T ex (some f) = true ↔ f ≠ [] ∧ ∀ x, x ∈ f → x ∉ T.expand ex ∧ x ∉ ex := by
  cases f with
  | nil => exact ⟨fun h => absurd (show false = true from h) Bool.false_ne_true, fun h => absurd rfl h.1⟩
  | cons a l =>
    show (!(a :: l).any (T.expand ex ++ ex).contains) = true ↔ _
    rw [Bool.not_eq_true', List.any_eq_false]
    constructor
    · intro h
      refine ⟨List.cons_ne_nil a l, fun x m => ?_⟩
      have no : x ∉ T.expand ex ++ ex := fun g => h x m (List.contains_iff_mem.mpr g)
      exact ⟨fun g => no (List.mem_append_left _ g), fun g => no (List.mem_append_right _ g)⟩
    · intro h x m g
      exact (List.mem_append.mp (List.contains_iff_mem.mp g)).elim (h.2 x m).1 (h.2 x m).2

/-! ## Which way a request is read -/

theorem ordinary_way (T : Topics) (asked : List Int) (h : asked.length ≤ 6) (c : Post F) : firstKeeps T asked c = ordinaryKeeps T asked c.filtered c.unfiltered :=
  ite_eq_right (Nat.not_lt.mpr h)
theorem bulk_way (T : Topics) (asked : List Int) (h : 6 < asked.length) (c : Post F) : firstKeeps T asked c = bulkKeeps T asked c.filtered := ite_eq_left h
theorem has_topics {l : List Int} (h : l ≠ []) : l.isEmpty = false := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-- **A post without filtered labels**, whether they are absent or empty: the topics keep it only without topics or with more than six. -/
theorem topicOk_missing (T : Topics) (q : Ask F) (c : Post F) (h : c.filtered.getD [] = []) :
    topicOk T q c = (q.topics.isEmpty || decide (6 < q.topics.length)) := by
  show (q.topics.isEmpty || firstKeeps T q.topics c) = (q.topics.isEmpty || decide (6 < q.topics.length))
  refine congrArg (q.topics.isEmpty || ·) ?_
  by_cases n : 6 < q.topics.length
  · exact (bulk_way T _ n c).trans ((bulk_missing T _ _ h).trans (decide_eq_true n).symm)
  · exact (ordinary_way T _ (Nat.not_lt.mp n) c).trans ((ordinary_missing T _ _ _ h).trans (decide_eq_false n).symm)
theorem exclusionOk_missing (T : Topics) (q : Ask F) (c : Post F) (h : c.filtered.getD [] = []) : exclusionOk T q c = q.excluded.isEmpty :=
  (congrArg (q.excluded.isEmpty || ·) (exclusion_missing T q.excluded _ h)).trans (Bool.or_false _)

end TopicFilter
