import TopicFilterProof.Tables
import TopicHydrationProof.Facts
import TopicHierarchyProof.Shape

/-!
# The tables of the texts and the tables of `Filters.lean`

`XFilters.Topic.table`, `parents` and `production` in `Filters.lean` were written by hand. Here the kernel compares each of them with the table that is read from the text:
the same rows, with the same numbers, in the same order. So the functions of `Filters.lean` are those of the texts for **every** number, and as sets for every list of
members and every order of the loops.
-/
namespace TopicHierarchy
open Bridge
open TopicFilter (Ask Post Topics outcome published firstKeeps bulkKeeps ordinaryKeeps exclusionKeeps)
variable {F : Type}

/-! ## The rows -/

theorem categories_model : categories = XFilters.Topic.table.map fun e => ([e.1], e.2) := by kernel_rfl
theorem parents_model : parentRows = XFilters.Topic.parents.map fun e => (e.2, e.1) := by kernel_rfl
theorem asked_model : asked = XFilters.Topic.production := by kernel_rfl

theorem one_contains (t k : Int) : [k].contains t = (t == k) := Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (List.mem_singleton.trans beq_iff_eq.symm))

theorem pick_lookup {α : Type} (t : Int) (l : List (Int × α)) : pick t (l.map fun e => ([e.1], e.2)) = l.lookup t := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, a⟩ := e
    rw [List.lookup_cons]
    show (if [k].contains t then some a else pick t (l.map fun e => ([e.1], e.2))) = _
    rw [one_contains, ih]
    cases t == k <;> rfl
theorem pick_find {α : Type} (t : Int) (l : List (α × List Int)) : pick t (l.map fun e => (e.2, e.1)) = (l.find? fun e => e.2.contains t).map fun e => e.1 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.find?_cons]
    show (if e.2.contains t then some e.1 else pick t (l.map fun e => (e.2, e.1))) = _
    rw [ih]
    cases e.2.contains t <;> rfl

/-! ## The functions, for every number -/

theorem category_model : category = XFilters.categoryIds := by
  funext t
  unfold category XFilters.categoryIds
  rw [categories_model, pick_lookup]
theorem parent_model : parent = XFilters.supertopic := by
  funext t
  unfold parent XFilters.supertopic
  rw [parents_model, pick_find]
theorem members_model : members = XFilters.expandOne := by
  funext t
  unfold members XFilters.expandOne
  rw [category_model]

/-! ## Sets -/

theorem mem_add (l : List Int) (t x : Int) : x ∈ add l t ↔ x ∈ l ∨ x = t := by
  unfold add
  cases h : l.contains t with
  | true =>
    rw [ite_eq_left rfl]
    exact ⟨.inl, fun g => g.elim id fun e => by rw [e]; exact List.contains_iff_mem.mp h⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact List.mem_append.trans (or_congr Iff.rfl List.mem_singleton)
theorem mem_adds (ms : List Int) (x : Int) : ∀ l : List Int, x ∈ ms.foldl add l ↔ x ∈ l ∨ x ∈ ms := by
  induction ms with
  | nil => exact fun _ => ⟨.inl, fun g => g.elim id fun m => absurd m List.not_mem_nil⟩
  | cons m ms ih => exact fun l => (ih (add l m)).trans ((or_congr (mem_add l m x) Iff.rfl).trans (or_assoc.trans (or_congr Iff.rfl List.mem_cons.symm)))
theorem mem_addAll (ts : List Int) (x : Int) : ∀ l : List Int, x ∈ addAll l ts ↔ x ∈ l ∨ x ∈ ts.flatMap members := by
  induction ts with
  | nil => exact fun _ => ⟨.inl, fun g => g.elim id fun m => absurd (show x ∈ ([] : List Int) from m) List.not_mem_nil⟩
  | cons t ts ih =>
    intro l
    have more : x ∈ (t :: ts).flatMap members ↔ x ∈ members t ∨ x ∈ ts.flatMap members := by
      rw [List.flatMap_cons]
      exact List.mem_append
    exact (ih ((members t).foldl add l)).trans ((or_congr (mem_adds (members t) x l) Iff.rfl).trans (or_assoc.trans (or_congr Iff.rfl more.symm)))
/-- What is in the set that `expand` gives. -/
theorem mem_gathered (ts : List Int) (x : Int) : x ∈ gathered ts ↔ ∃ t, t ∈ ts ∧ x ∈ members t :=
  (mem_addAll ts x []).trans ((or_iff_right List.not_mem_nil).trans List.mem_flatMap)

theorem nodup_add (l : List Int) (t : Int) (h : l.Nodup) : (add l t).Nodup := by
  unfold add
  cases c : l.contains t with
  | true =>
    rw [ite_eq_left rfl]
    exact h
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    refine List.nodup_append.mpr ⟨h, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb e => ?_⟩
    rw [e, List.mem_singleton.mp hb] at ha
    exact Bool.false_ne_true (c.symm.trans (List.contains_iff_mem.mpr ha))
theorem nodup_adds (ms : List Int) : ∀ l : List Int, l.Nodup → (ms.foldl add l).Nodup := by
  induction ms with
  | nil => exact fun _ h => h
  | cons m ms ih => exact fun l h => ih (add l m) (nodup_add l m h)
theorem nodup_addAll (ts : List Int) : ∀ l : List Int, l.Nodup → (addAll l ts).Nodup := by
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih => exact fun l h => ih ((members t).foldl add l) (nodup_adds (members t) l h)

/-! ## The filter -/

/-- The loops visit exactly the members of a set, in some order. A member may come more than once. -/
def Visits (order : List Int → List Int) : Prop := ∀ l x, x ∈ order l ↔ x ∈ l

section
variable {order : List Int → List Int} (h : Visits order)
include h

theorem expand_model (l : List Int) (x : Int) : x ∈ gathered (order l) ↔ x ∈ XFilters.expand l := by
  have e : XFilters.expand l = l.flatMap members := by
    unfold XFilters.expand
    rw [members_model]
  rw [e]
  exact (mem_gathered (order l) x).trans ((exists_congr fun t => and_congr (h l t) Iff.rfl).trans List.mem_flatMap.symm)
theorem production_model (x : Int) : x ∈ gathered (order asked) ↔ x ∈ XFilters.allProduction := by
  unfold XFilters.allProduction
  rw [← asked_model]
  exact expand_model h asked x
end

/-- Two groups of topic functions with the same answers. The two that give sets need only the same members. -/
structure Alike (T U : Topics) : Prop where
  expand : ∀ l x, x ∈ T.expand l ↔ x ∈ U.expand l
  production : ∀ x, x ∈ T.production ↔ x ∈ U.production
  category : T.category = U.category
  supertopic : ∀ t x, x ∈ T.supertopic t ↔ x ∈ U.supertopic t

theorem alike {order : List Int → List Int} (h : Visits order) : Alike (fromText order) published where
  expand := expand_model h
  production := production_model h
  category := category_model
  supertopic t x := by
    show x ∈ members (parent t) ↔ x ∈ XFilters.expandOne (XFilters.supertopic t)
    rw [members_model, parent_model]

/-- The filter asks these functions only for members, so it cannot tell them apart. -/
theorem outcome_alike {T U : Topics} (h : Alike T U) (q : Ask F) (cs : List (Post F)) : outcome T q cs = outcome U q cs := by
  have gone : ∀ l, T.gone l = U.gone l := fun l => funext fun t => by
    show (T.production.contains t && !(T.expand l).contains t) = (U.production.contains t && !(U.expand l).contains t)
    rw [TopicHydration.contains_same h.production, TopicHydration.contains_same (h.expand l)]
  have hit : ∀ f u, T.hit f u = U.hit f u := fun f u => funext fun t => by
    show (f.any ((T.category t).getD [t]).contains || (u.any ((T.category t).getD [t]).contains && f.any (T.supertopic t).contains)) =
      (f.any ((U.category t).getD [t]).contains || (u.any ((U.category t).getD [t]).contains && f.any (U.supertopic t).contains))
    rw [h.category, TopicHydration.contains_same (h.supertopic t)]
  have bulk : ∀ l f, bulkKeeps T l f = bulkKeeps U l f := by
    intro l f
    cases f with
    | none => rfl
    | some f => cases f with
      | nil => rfl
      | cons a f => exact congrArg (fun p => !(a :: f).all p) (gone l)
  have few : ∀ l f u, ordinaryKeeps T l f u = ordinaryKeeps U l f u := fun l f u => congrArg l.any (hit (f.getD []) (u.getD []))
  have one : (firstKeeps T q.topics : Post F → Bool) = firstKeeps U q.topics := funext fun c => by
    show (if 6 < q.topics.length then bulkKeeps T q.topics c.filtered else ordinaryKeeps T q.topics c.filtered c.unfiltered) =
      if 6 < q.topics.length then bulkKeeps U q.topics c.filtered else ordinaryKeeps U q.topics c.filtered c.unfiltered
    rw [bulk, few]
  have two : exclusionKeeps T q.excluded = exclusionKeeps U q.excluded := funext fun f => by
    have both : (T.expand q.excluded ++ q.excluded).contains = (U.expand q.excluded ++ q.excluded).contains :=
      TopicHydration.contains_same fun x => List.mem_append.trans ((or_congr (h.expand q.excluded x) Iff.rfl).trans List.mem_append.symm)
    cases f with
    | none => rfl
    | some f => cases f with
      | nil => rfl
      | cons a f => exact congrArg (fun p => !(a :: f).any p) both
  unfold outcome TopicFilter.byExclusion TopicFilter.byTopics
  rw [one, two]

/-! ## Numbers that no list has -/

/-- The numbers of all constants. -/
def knownIds : List Int := named.map fun e => e.2
/-- Whether a list of rows only has numbers of constants. -/
def closedRows : Bool := categories.all fun r => r.1.all knownIds.contains
def closedParents : Bool := parentRows.all fun r => r.1.all knownIds.contains
def closedLists : Bool := categories.all fun r => r.2.all knownIds.contains
theorem closed : closedRows = true ∧ closedParents = true ∧ closedLists = true ∧ asked.all knownIds.contains = true :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem pick_none {α : Type} (t : Int) (rows : List (List Int × α)) (h : ∀ r, r ∈ rows → t ∉ r.1) : pick t rows = none := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    show (if r.1.contains t then some r.2 else pick t rows) = none
    have no : ¬r.1.contains t = true := fun g => h r List.mem_cons_self (List.contains_iff_mem.mp g)
    rw [ite_eq_right no]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem all_known {l : List Int} (h : l.all knownIds.contains = true) {t : Int} (m : t ∈ l) : t ∈ knownIds := List.contains_iff_mem.mp (List.all_eq_true.mp h t m)

/-- **A number that is no constant of the block** has no category and is its own supertopic. -/
theorem unknown_text (t : Int) (h : t ∉ knownIds) : category t = none ∧ parent t = t ∧ members t = [t] := by
  have one : category t = none := pick_none t categories fun r m g => h (all_known (List.all_eq_true.mp closed.1 r m) g)
  have two : pick t parentRows = none := pick_none t parentRows fun r m g => h (all_known (List.all_eq_true.mp closed.2.1 r m) g)
  refine ⟨one, ?_, ?_⟩
  · unfold parent
    rw [two] <;> rfl
  · unfold members
    rw [one] <;> rfl

theorem pick_mem {α : Type} {t : Int} {rows : List (List Int × α)} {a : α} (h : pick t rows = some a) : ∃ r, r ∈ rows ∧ r.2 = a := by
  induction rows with
  | nil => exact nomatch (show (none : Option α) = some a from h)
  | cons r rows ih =>
    have step : (if r.1.contains t then some r.2 else pick t rows) = some a := h
    cases c : r.1.contains t with
    | true =>
      rw [c, ite_eq_left rfl] at step
      exact ⟨r, List.mem_cons_self, Option.some.inj step⟩
    | false =>
      rw [c, ite_eq_right Bool.false_ne_true] at step
      exact (ih step).elim fun q g => ⟨q, List.mem_cons_of_mem _ g.1, g.2⟩
/-- It is in no published set, and in no set of a topic that is a constant. -/
theorem unknown_nowhere (t : Int) (h : t ∉ knownIds) : t ∉ XFilters.allProduction ∧ ∀ k, k ≠ t → t ∉ members k := by
  have none' : ∀ k, k ≠ t → t ∉ members k := by
    intro k ne m
    unfold members at m
    cases c : category k with
    | none =>
      rw [c] at m
      exact ne (List.mem_singleton.mp (show t ∈ [k] from m)).symm
    | some l =>
      rw [c] at m
      obtain ⟨r, mr, e⟩ := pick_mem (rows := categories) c
      have all' : r.2.all knownIds.contains = true := List.all_eq_true.mp closed.2.2.1 r mr
      rw [e] at all'
      exact h (all_known all' (show t ∈ l from m))
  refine ⟨fun m => ?_, none'⟩
  obtain ⟨k, mk, mt⟩ := (mem_gathered asked t).mp ((production_model (order := id) (fun _ _ => Iff.rfl) t).mpr m)
  exact none' k (fun e => h (all_known closed.2.2.2 (by rw [← e]; exact mk))) mt

end TopicHierarchy
