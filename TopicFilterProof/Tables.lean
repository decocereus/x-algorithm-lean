import Filters
import TopicFilterProof.Context

/-!
# The published tables, and the model in `Filters.lean`

`XFilters` in `Filters.lean` is a hand-written model of every filter, with the topic tables of `TopicIdExpansion`. It is compared with compiled Rust by `checks/Filters.py`,
and not proved from the text of the tables. `outcome_model` says that with those tables `outcome` is what that model does.
-/
namespace TopicFilter
variable {F : Type}

/-- The tables of `Filters.lean`. -/
def published : Topics where
  expand := XFilters.expand
  production := XFilters.allProduction
  category := XFilters.categoryIds
  supertopic := XFilters.expandSupertopic

/-- The two label lists of a post of that model. -/
def postOf (c : XFilters.Cand) : Post F := { filtered := c.topics, unfiltered := c.rawTopics }
def askOf (q : XFilters.Query) : Ask F := { topics := q.topics, excluded := q.excludedTopics }
def posts (r : List XFilters.Cand × List XFilters.Cand) : List (Post F) × List (Post F) := (r.1.map postOf, r.2.map postOf)

theorem match_eq (q : XFilters.Query) (c : XFilters.Cand) : firstKeeps published q.topics (postOf c : Post F) = XFilters.topicMatch q c := by
  unfold firstKeeps XFilters.topicMatch
  by_cases h : 6 < q.topics.length
  · have b : q.isBulkTopic = true := decide_eq_true h
    rw [ite_eq_left h, ite_eq_left b]
    show bulkKeeps published q.topics c.topics = _
    cases c.topics with
    | none => rfl
    | some l => cases l <;> rfl
  · have b : ¬q.isBulkTopic = true := fun g => h (of_decide_eq_true (p := q.topics.length > 6) g)
    rw [ite_eq_right h, ite_eq_right b] <;> rfl
theorem allowed_eq (q : XFilters.Query) (c : XFilters.Cand) : exclusionKeeps published q.excludedTopics (postOf c : Post F).filtered = XFilters.topicAllowed q c := by
  unfold XFilters.topicAllowed
  show exclusionKeeps published q.excludedTopics c.topics = _
  cases c.topics with
  | none => rfl
  | some l => cases l <;> rfl

theorem filter_post {α β : Type} (f : α → β) (p : β → Bool) (r : α → Bool) (h : ∀ x, p (f x) = r x) (xs : List α) : (xs.map f).filter p = (xs.filter r).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, h, ih]
    cases r x <;> rfl
theorem cut_post (p : Post F → Bool) (r : XFilters.Cand → Bool) (h : ∀ c, p (postOf c) = r c) (xs : List XFilters.Cand) :
    cut p (xs.map postOf) = posts (XFilters.partition r xs) :=
  Prod.ext (filter_post postOf p r h xs) (filter_post postOf (fun c => !p c) (fun c => !r c) (fun c => congrArg (fun b => !b) (h c)) xs)

/-- The first stage of the model. -/
def stage (q : XFilters.Query) (xs : List XFilters.Cand) : List XFilters.Cand × List XFilters.Cand :=
  if q.isTopic then XFilters.partition (XFilters.topicMatch q) xs else (xs, [])
theorem stage_eq (q : XFilters.Query) (xs : List XFilters.Cand) : byTopics published (askOf q : Ask F) (xs.map postOf) = posts (stage q xs) := by
  show (if q.topics.isEmpty then (xs.map postOf, []) else cut (firstKeeps published q.topics) (xs.map postOf)) =
    posts (if !q.topics.isEmpty then XFilters.partition (XFilters.topicMatch q) xs else (xs, []))
  cases q.topics.isEmpty with
  | true => rfl
  | false => exact cut_post (firstKeeps published q.topics) (XFilters.topicMatch q) (match_eq q) xs
theorem excluded_eq (q : XFilters.Query) (r : List XFilters.Cand × List XFilters.Cand) : byExclusion published (askOf q : Ask F) (posts r) =
    posts (if q.hasExcluded then ((XFilters.partition (XFilters.topicAllowed q) r.1).1, r.2 ++ (XFilters.partition (XFilters.topicAllowed q) r.1).2) else r) := by
  have e := cut_post (F := F) (fun c => exclusionKeeps published q.excludedTopics c.filtered) (XFilters.topicAllowed q) (allowed_eq q) r.1
  show (if q.excludedTopics.isEmpty then posts r else ((cut (fun c => exclusionKeeps published q.excludedTopics c.filtered) (r.1.map postOf)).1,
      r.2.map postOf ++ (cut (fun c => exclusionKeeps published q.excludedTopics c.filtered) (r.1.map postOf)).2)) =
    posts (if !q.excludedTopics.isEmpty then ((XFilters.partition (XFilters.topicAllowed q) r.1).1, r.2 ++ (XFilters.partition (XFilters.topicAllowed q) r.1).2) else r)
  rw [e]
  cases q.excludedTopics.isEmpty with
  | true => rfl
  | false => exact congrArg (Prod.mk _) List.map_append.symm

/-- **`outcome` with the published tables is what the model in `Filters.lean` does**, with the same order. -/
theorem outcome_model (q : XFilters.Query) (xs : List XFilters.Cand) :
    outcome published (askOf q : Ask F) (xs.map postOf) = posts (XFilters.topicIdsFilter.run q xs) :=
  (congrArg (byExclusion published (askOf q)) (stage_eq q xs)).trans (excluded_eq q (stage q xs))

end TopicFilter
