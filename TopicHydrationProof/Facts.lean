import TopicFilterProof.Facts
import TopicHydrationProof.Context

/-!
# What the specification of the hydrator means for the filter

`hydrated` and `chosen` are in `Context.lean`, `outcome` is in `TopicFilterProof/Context.lean`. No text is run here. The topic functions and the table of overrides stay
arbitrary.
-/
namespace TopicHydration
open Bridge
open TopicFilter (Ask Post Topics topicOk exclusionOk firstKeeps ordinaryKeeps bulkKeeps exclusionKeeps outcome byTopics_cut byExclusion_cut has_topics)
variable {F : Type}

/-! ## The list of posts -/

/-- One post after the hydrator. The outer `none`: there is no lookup at its place. -/
def after (k : Kind) (c : Post F) : Option Look → Post F
  | none => c
  | some v => write k c v

theorem hydrated_nil (k : Kind) (cs : List (Post F)) : hydrated k cs [] = cs := by cases cs <;> rfl
theorem hydrated_length (k : Kind) (cs : List (Post F)) (vals : List Look) : (hydrated k cs vals).length = cs.length := by
  induction cs generalizing vals with
  | nil => rfl
  | cons c cs ih => cases vals with
    | nil => rfl
    | cons v vs => exact congrArg (· + 1) (ih vs)
theorem hydrated_at (k : Kind) (cs : List (Post F)) (vals : List Look) (i : Nat) : (hydrated k cs vals)[i]? = cs[i]?.map fun c => after k c vals[i]? := by
  induction cs generalizing vals i with
  | nil =>
    show ([] : List (Post F))[i]? = ([] : List (Post F))[i]?.map fun c => after k c vals[i]?
    simp only [List.getElem?_nil, Option.map_none]
  | cons c cs ih => cases vals with
    | nil =>
      show (c :: cs)[i]? = (c :: cs)[i]?.map fun c => after k c ([] : List Look)[i]?
      simp only [List.getElem?_nil]
      cases (c :: cs)[i]? <;> rfl
    | cons v vs => cases i with
      | zero => rfl
      | succ i => first | exact ih vs i | (simp only [hydrated, List.getElem?_cons_succ]; exact ih vs i)

/-- Lookups after the last post are not used. -/
theorem hydrated_more (k : Kind) (cs : List (Post F)) (vals more : List Look) (h : cs.length ≤ vals.length) : hydrated k cs (vals ++ more) = hydrated k cs vals := by
  induction cs generalizing vals with
  | nil => rfl
  | cons c cs ih => cases vals with
    | nil => exact absurd h (Nat.not_succ_le_zero _)
    | cons v vs => exact congrArg (write k c v :: ·) (ih vs (Nat.le_of_succ_le_succ h))
/-- Posts after the last lookup stay as they are. -/
theorem hydrated_rest (k : Kind) (cs more : List (Post F)) (vals : List Look) (h : vals.length ≤ cs.length) :
    hydrated k (cs ++ more) vals = hydrated k cs vals ++ more := by
  induction cs generalizing vals with
  | nil => cases vals with
    | nil => exact hydrated_nil k more
    | cons v vs => exact absurd h (Nat.not_succ_le_zero _)
  | cons c cs ih => cases vals with
    | nil => rfl
    | cons v vs => exact congrArg (write k c v :: ·) (ih vs (Nat.le_of_succ_le_succ h))
theorem hydrated_failed (k : Kind) (cs : List (Post F)) (vals : List Look) (h : ∀ v, v ∈ vals → v = Look.failed) : hydrated k cs vals = cs := by
  induction cs generalizing vals with
  | nil => rfl
  | cons c cs ih => cases vals with
    | nil => rfl
    | cons v vs =>
      have e : v = Look.failed := h v (List.mem_cons.mpr (.inl rfl))
      have t : hydrated k cs vs = cs := ih vs fun w m => h w (List.mem_cons.mpr (.inr m))
      show write k c v :: hydrated k cs vs = c :: cs
      rw [e, t] <;> rfl

/-! ## The experiment -/

theorem ne_of_mem {l : List Int} {e : Int} (h : e ∈ l) : l ≠ [] := fun g => by rw [g] at h; exact absurd h List.not_mem_nil

theorem wide_many (q : Request F) (h : 6 < q.topics.length) : q.wide = true := by
  show (decide (6 < q.topics.length) || !q.excluded.isEmpty) = true
  rw [decide_eq_true h] <;> rfl
theorem wide_excluded (q : Request F) (h : q.excluded ≠ []) : q.wide = true := by
  show (decide (6 < q.topics.length) || !q.excluded.isEmpty) = true
  rw [has_topics h] <;> exact Bool.or_true _
theorem wide_few (q : Request F) (h : q.topics.length ≤ 6) : q.wide = !q.excluded.isEmpty := by
  show (decide (6 < q.topics.length) || !q.excluded.isEmpty) = !q.excluded.isEmpty
  rw [decide_eq_false (Nat.not_lt.mpr h)] <;> rfl
theorem chosen_wide (table : Table) (q : Request F) (h : q.wide = true) : chosen table q = .unfiltered := ite_eq_left h
theorem chosen_few (table : Table) (q : Request F) (h1 : q.topics.length ≤ 6) (h2 : q.excluded = []) :
    chosen table q = (firstOverride (table q.overrides) q.topics).getD (Kind.parse q.id) := by
  have w : q.wide = false := (wide_few q h1).trans (by rw [h2] <;> rfl)
  exact ite_eq_right fun g => Bool.false_ne_true (w.symm.trans g)

/-! ## The two tests of the filter -/

/-- **Whether the filter keeps a post**: it passes the topics and the excluded topics. -/
def keeps (T : Topics) (q : Ask F) (c : Post F) : Bool := exclusionOk T q c && topicOk T q c

variable (T : Topics) (q : Ask F) (c : Post F)

theorem exclusionOk_off (h : q.excluded = []) : exclusionOk T q c = true := by
  show (q.excluded.isEmpty || exclusionKeeps T q.excluded c.filtered) = true
  rw [h] <;> rfl
theorem exclusionOk_on (h : q.excluded ≠ []) : exclusionOk T q c = exclusionKeeps T q.excluded c.filtered := by
  show (q.excluded.isEmpty || exclusionKeeps T q.excluded c.filtered) = exclusionKeeps T q.excluded c.filtered
  rw [has_topics h] <;> rfl
theorem topicOk_off (h : q.topics = []) : topicOk T q c = true := by
  show (q.topics.isEmpty || firstKeeps T q.topics c) = true
  rw [h] <;> rfl
theorem topicOk_few (h1 : q.topics ≠ []) (h2 : q.topics.length ≤ 6) : topicOk T q c = ordinaryKeeps T q.topics c.filtered c.unfiltered := by
  have e : topicOk T q c = firstKeeps T q.topics c := by
    show (q.topics.isEmpty || firstKeeps T q.topics c) = firstKeeps T q.topics c
    rw [has_topics h1] <;> rfl
  exact e.trans (TopicFilter.ordinary_way T q.topics h2 c)
theorem topicOk_many (h : 6 < q.topics.length) : topicOk T q c = bulkKeeps T q.topics c.filtered := by
  have some' : q.topics ≠ [] := fun g => by rw [g] at h; exact absurd h (Nat.not_lt_zero 6)
  have e : topicOk T q c = firstKeeps T q.topics c := by
    show (q.topics.isEmpty || firstKeeps T q.topics c) = firstKeeps T q.topics c
    rw [has_topics some'] <;> rfl
  exact e.trans (TopicFilter.bulk_way T q.topics h c)

theorem keeps_and : keeps T q c = true ↔ exclusionOk T q c = true ∧ topicOk T q c = true := Bool.and_eq_true_iff

/-- Without filtered labels, absent or empty. -/
theorem keeps_missing (h : c.filtered.getD [] = []) : keeps T q c = true ↔ q.excluded = [] ∧ (q.topics = [] ∨ 6 < q.topics.length) := by
  refine (keeps_and T q c).trans (and_congr ?_ ?_)
  · rw [TopicFilter.exclusionOk_missing T q c h]
    exact List.isEmpty_iff
  · rw [TopicFilter.topicOk_missing T q c h]
    exact Bool.or_eq_true_iff.trans (or_congr List.isEmpty_iff decide_eq_true_iff)

/-- One to six topics. -/
theorem keeps_few (h1 : q.topics ≠ []) (h2 : q.topics.length ≤ 6) (h3 : q.excluded = []) (f : List Int) (hf : c.filtered = some f) : keeps T q c = true ↔
    ∃ t, t ∈ q.topics ∧ ((∃ x, x ∈ f ∧ x ∈ T.labels t) ∨ ((∃ x, x ∈ c.unfiltered.getD [] ∧ x ∈ T.labels t) ∧ ∃ x, x ∈ f ∧ x ∈ T.supertopic t)) := by
  have e : keeps T q c = ordinaryKeeps T q.topics (some f) c.unfiltered := by
    show (exclusionOk T q c && topicOk T q c) = _
    rw [exclusionOk_off T q c h3, topicOk_few T q c h1 h2, hf] <;> rfl
  rw [e]
  exact TopicFilter.ordinary_iff T q.topics f c.unfiltered

/-- One to six topics and excluded ones, for a post without unfiltered labels. -/
theorem keeps_few_excluded (h1 : q.topics ≠ []) (h2 : q.topics.length ≤ 6) (h3 : q.excluded ≠ []) (f : List Int) (hf : c.filtered = some f) (hu : c.unfiltered = none) :
    keeps T q c = true ↔ (∃ t, t ∈ q.topics ∧ ∃ x, x ∈ f ∧ x ∈ T.labels t) ∧ ∀ x, x ∈ f → x ∉ T.expand q.excluded ∧ x ∉ q.excluded := by
  refine (keeps_and T q c).trans ?_
  rw [exclusionOk_on T q c h3, topicOk_few T q c h1 h2, hf, hu]
  refine (and_congr (TopicFilter.exclusion_iff T q.excluded f) (TopicFilter.ordinary_iff T q.topics f none)).trans ?_
  constructor
  · intro ⟨⟨_, no⟩, t, m, hit⟩
    refine ⟨⟨t, m, ?_⟩, no⟩
    exact hit.elim id fun g => g.1.elim fun x n => absurd (show x ∈ ([] : List Int) from n.1) List.not_mem_nil
  · intro ⟨⟨t, m, x, n, l⟩, no⟩
    exact ⟨⟨ne_of_mem n, no⟩, t, m, .inl ⟨x, n, l⟩⟩

/-- More than six topics. -/
theorem keeps_many (h1 : 6 < q.topics.length) (h2 : q.excluded = []) (f : List Int) (h3 : f ≠ []) (hf : c.filtered = some f) :
    keeps T q c = true ↔ ∃ x, x ∈ f ∧ (x ∈ T.expand q.topics ∨ x ∉ T.production) := by
  have e : keeps T q c = bulkKeeps T q.topics (some f) := by
    show (exclusionOk T q c && topicOk T q c) = _
    rw [exclusionOk_off T q c h2, topicOk_many T q c h1, hf] <;> rfl
  rw [e]
  exact TopicFilter.bulk_iff T q.topics f h3

/-- More than six topics and excluded ones. -/
theorem keeps_many_excluded (h1 : 6 < q.topics.length) (h2 : q.excluded ≠ []) (f : List Int) (h3 : f ≠ []) (hf : c.filtered = some f) : keeps T q c = true ↔
    (∃ x, x ∈ f ∧ (x ∈ T.expand q.topics ∨ x ∉ T.production)) ∧ ∀ x, x ∈ f → x ∉ T.expand q.excluded ∧ x ∉ q.excluded := by
  refine (keeps_and T q c).trans ?_
  rw [exclusionOk_on T q c h2, topicOk_many T q c h1, hf]
  refine (and_congr (TopicFilter.exclusion_iff T q.excluded f) (TopicFilter.bulk_iff T q.topics f h3)).trans ?_
  exact ⟨fun g => ⟨g.2, g.1.2⟩, fun g => ⟨⟨h3, g.2⟩, g.1⟩⟩

/-- Only excluded topics. -/
theorem keeps_excluded (h1 : q.topics = []) (h2 : q.excluded ≠ []) (f : List Int) (hf : c.filtered = some f) :
    keeps T q c = true ↔ f ≠ [] ∧ ∀ x, x ∈ f → x ∉ T.expand q.excluded ∧ x ∉ q.excluded := by
  have e : keeps T q c = exclusionKeeps T q.excluded (some f) := by
    show (exclusionOk T q c && topicOk T q c) = _
    rw [exclusionOk_on T q c h2, topicOk_off T q c h1, hf] <;> exact Bool.and_true _
  rw [e]
  exact TopicFilter.exclusion_iff T q.excluded f

/-! ## A topic named twice -/

/-- The request with `t` once more, after its topics. -/
def Request.again (q : Request F) (t : Int) : Request F := { q with topics := q.topics ++ [t] }
/-- The request with `e` once more, after its excluded topics. -/
def Request.excludedAgain (q : Request F) (e : Int) : Request F := { q with excluded := q.excluded ++ [e] }

theorem mem_again {l : List Int} {t : Int} (h : t ∈ l) (x : Int) : x ∈ l ++ [t] ↔ x ∈ l :=
  ⟨fun m => (List.mem_append.mp m).elim id fun n => by rw [List.mem_singleton.mp n]; exact h, fun m => List.mem_append_left _ m⟩
theorem any_same {l m : List Int} (h : ∀ x, x ∈ l ↔ x ∈ m) (p : Int → Bool) : l.any p = m.any p :=
  Bool.eq_iff_iff.mpr (List.any_eq_true.trans ((exists_congr fun x => and_congr (h x) Iff.rfl).trans List.any_eq_true.symm))
theorem contains_same {l m : List Int} (h : ∀ x, x ∈ l ↔ x ∈ m) : l.contains = m.contains :=
  funext fun x => Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans ((h x).trans List.contains_iff_mem.symm))

theorem firstOverride_again (m : List (Int × Kind)) (ts : List Int) (t : Int) (h : t ∈ ts ∨ override m t = none) : firstOverride m (ts ++ [t]) = firstOverride m ts := by
  induction ts with
  | nil =>
    have no : override m t = none := h.elim (fun g => absurd g List.not_mem_nil) id
    show firstOverride m [t] = none
    simp only [firstOverride, no]
  | cons a r ih =>
    cases o : override m a with
    | some k =>
      show firstOverride m (a :: (r ++ [t])) = firstOverride m (a :: r)
      simp only [firstOverride, o]
    | none =>
      have rest : t ∈ r ∨ override m t = none := h.elim (fun g => (List.mem_cons.mp g).elim (fun e => .inr (by rw [e]; exact o)) .inl) .inr
      show firstOverride m (a :: (r ++ [t])) = firstOverride m (a :: r)
      simp only [firstOverride, o]
      exact ih rest

theorem outcome_same (q q' : Ask F) (cs : List (Post F)) (h1 : topicOk T q = topicOk T q') (h2 : exclusionOk T q = exclusionOk T q') : outcome T q cs = outcome T q' cs := by
  have e : ∀ q : Ask F, outcome T q cs =
      ((TopicFilter.cut (exclusionOk T q) (TopicFilter.cut (topicOk T q) cs).1).1,
        (TopicFilter.cut (topicOk T q) cs).2 ++ (TopicFilter.cut (exclusionOk T q) (TopicFilter.cut (topicOk T q) cs).1).2) := by
    intro q
    unfold outcome
    rw [byTopics_cut, byExclusion_cut]
  rw [e q, e q', h1, h2]

section
variable (table : Table) (r : Request F)

/-- Up to six topics, the last of them for the second time: the same experiment and the same answers of the filter. -/
theorem again_same (t : Int) (h : t ∈ r.topics) (h6 : r.topics.length + 1 ≤ 6) : chosen table (r.again t) = chosen table r ∧
    topicOk T (r.again t).ask = topicOk T r.ask ∧ exclusionOk T (r.again t).ask = exclusionOk T r.ask := by
  have len : (r.topics ++ [t]).length ≤ 6 := by rw [List.length_append]; exact h6
  have few : r.topics.length ≤ 6 := Nat.le_of_succ_le h6
  have w : (r.again t).wide = r.wide := (wide_few (r.again t) len).trans (wide_few r few).symm
  refine ⟨?_, funext fun c => ?_, rfl⟩
  · show (if (r.again t).wide = true then Kind.unfiltered else (firstOverride (table r.overrides) (r.topics ++ [t])).getD (Kind.parse r.id)) =
      if r.wide = true then Kind.unfiltered else (firstOverride (table r.overrides) r.topics).getD (Kind.parse r.id)
    rw [w, firstOverride_again _ _ _ (.inl h)]
  · have one := topicOk_few T (r.again t).ask c (ne_of_mem ((mem_again h t).mpr h)) len
    have two := topicOk_few T r.ask c (ne_of_mem h) few
    have mid : ordinaryKeeps T (r.topics ++ [t]) c.filtered c.unfiltered = ordinaryKeeps T r.topics c.filtered c.unfiltered := any_same (mem_again h) _
    exact one.trans (mid.trans two.symm)

/-- An excluded topic named twice, if `expand` depends only on the members of its set. -/
theorem excluded_again_same (e : Int) (h : e ∈ r.excluded) (hT : ∀ l m : List Int, (∀ x, x ∈ l ↔ x ∈ m) → ∀ x, x ∈ T.expand l ↔ x ∈ T.expand m) :
    chosen table (r.excludedAgain e) = chosen table r ∧ topicOk T (r.excludedAgain e).ask = topicOk T r.ask ∧
    exclusionOk T (r.excludedAgain e).ask = exclusionOk T r.ask := by
  have more : r.excluded ++ [e] ≠ [] := ne_of_mem ((mem_again h e).mpr h)
  refine ⟨(chosen_wide table _ (wide_excluded (r.excludedAgain e) more)).trans (chosen_wide table r (wide_excluded r (ne_of_mem h))).symm, rfl, funext fun c => ?_⟩
  have one := exclusionOk_on T (r.excludedAgain e).ask c more
  have two := exclusionOk_on T r.ask c (ne_of_mem h)
  have same : ∀ x, x ∈ T.expand (r.excluded ++ [e]) ++ (r.excluded ++ [e]) ↔ x ∈ T.expand r.excluded ++ r.excluded := fun x =>
    List.mem_append.trans ((or_congr (hT _ _ (mem_again h) x) (mem_again h x)).trans List.mem_append.symm)
  have three : ∀ f : Option (List Int), exclusionKeeps T (r.excluded ++ [e]) f = exclusionKeeps T r.excluded f := by
    intro f
    cases f with
    | none => rfl
    | some l => cases l with
      | nil => rfl
      | cons a l =>
        show (!(a :: l).any (T.expand (r.excluded ++ [e]) ++ (r.excluded ++ [e])).contains) = !(a :: l).any (T.expand r.excluded ++ r.excluded).contains
        rw [contains_same same]
  exact one.trans ((three c.filtered).trans two.symm)
end

end TopicHydration
