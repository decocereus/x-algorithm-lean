import Std

/-! Candidate delivery in the X algorithm: the pipeline engine, selection, blending,
modules, feed filters and pagination. `notes/Delivery.md` lists what is and is not
covered; `checks/Delivery.py` ties the definitions to the Rust. -/

set_option maxHeartbeats 1000000

namespace Delivery

/-! ## 1. candidate-pipeline -/

structure QueryHydrator (Q : Type) where
  enable : Q → Bool := fun _ => true
  run : Q → Option Q
  update : Q → Q → Q

/-- `hydrate_query`: every hydrator sees the query as it was on entry, and the
successful results are merged in declaration order. -/
def hydrateQuery {Q} (hs : List (QueryHydrator Q)) (q : Q) : Q :=
  (hs.filter (·.enable q)).foldl (fun acc h => match h.run q with
    | some r => h.update acc r
    | none => acc) q

structure Source (Q C : Type) where
  enable : Q → Bool := fun _ => true
  run : Q → Option (List C)

def fetchAll {Q C} (ss : List (Source Q C)) (q : Q) : List C :=
  (ss.filter (·.enable q)).flatMap fun s => (s.run q).getD []

/-- `apply_output` receives `&mut [C]`, so Rust's type fixes the length. -/
structure Hydrator (Q C : Type) where
  enable : Q → Bool := fun _ => true
  Out : Type
  fetch : Q → List C → Out
  apply : Q → List C → Out → List C
  len : ∀ q cs o, (apply q cs o).length = cs.length

def runHydrators {Q C} (hs : List (Hydrator Q C)) (q : Q) (cs : List C) : List C :=
  (hs.filter (·.enable q)).foldl (fun acc h => h.apply q acc (h.fetch q cs)) cs

def enabledIdx {Q C} (hs : List (Hydrator Q C)) (q : Q) : List Nat :=
  (List.range hs.length).filter fun i => (hs[i]?).any (·.enable q)

/-- `run_spawned_hydrators`: `done` lists the task indices that joined, in
completion order. The code sorts them before applying anything. -/
def runSpawned {Q C} (hs : List (Hydrator Q C)) (q : Q) (cs : List C) (done : List Nat) : List C :=
  (done.mergeSort (· ≤ ·)).foldl (fun acc i => match hs[i]? with
    | some h => h.apply q acc (h.fetch q cs)
    | none => acc) cs

def checkedLen {C} (rs : List (Option C)) (n : Nat) : List (Option C) :=
  if rs.length = n then rs else List.replicate n none

def updateAll {C} (upd : C → C → C) : List C → List (Option C) → List C
  | c :: cs, r :: rs => (match r with | some h => upd c h | none => c) :: updateAll upd cs rs
  | cs, _ => cs

structure Scorer (Q C : Type) where
  enable : Q → Bool := fun _ => true
  score : Q → List C → List (Option C)
  update : C → C → C

def Scorer.step {Q C} (s : Scorer Q C) (q : Q) (cs : List C) : List C :=
  updateAll s.update cs (checkedLen (s.score q cs) cs.length)

def runScorers {Q C} (ss : List (Scorer Q C)) (q : Q) (cs : List C) : List C :=
  (ss.filter (·.enable q)).foldl (fun acc s => s.step q acc) cs

structure Filter (Q C : Type) where
  enable : Q → Bool := fun _ => true
  run : Q → List C → List C × List C

def filterStep {Q C} (q : Q) (acc : List C × List C) (f : Filter Q C) : List C × List C :=
  ((f.run q acc.1).1, acc.2 ++ (f.run q acc.1).2)

def runFilters {Q C} (fs : List (Filter Q C)) (q : Q) (cs : List C) : List C × List C :=
  (fs.filter (·.enable q)).foldl (filterStep q) (cs, [])

structure Selector (Q C : Type) where
  enable : Q → Bool := fun _ => true
  run : Q → List C → List C × List C

def select {Q C} (s : Selector Q C) (q : Q) (cs : List C) : List C × List C :=
  if s.enable q then s.run q cs else (cs, [])

structure Pipeline (Q C : Type) where
  queryHydrators : List (QueryHydrator Q) := []
  dependentQueryHydrators : List (QueryHydrator Q) := []
  sources : List (Source Q C)
  hydrators : List (Hydrator Q C) := []
  filters : List (Filter Q C) := []
  scorers : List (Scorer Q C) := []
  selector : Selector Q C
  postHydrators : List (Hydrator Q C) := []
  postFilters : List (Filter Q C) := []
  resultSize : Q → Nat
  finalize : Q → List C → List C := fun _ cs => cs
  retain : Q → Bool := fun _ => true

/-- The response plus the `non_selected_candidates` handed to side effects. -/
structure Result (Q C : Type) where
  query : Q
  retrieved : List C
  filtered : List C
  selected : List C
  nonSelected : List C

/-- `execute_stages`, line by line. -/
def Pipeline.execute {Q C} (p : Pipeline Q C) (q₀ : Q) : Result Q C :=
  let q := hydrateQuery p.dependentQueryHydrators (hydrateQuery p.queryHydrators q₀)
  let hydrated := runHydrators p.hydrators q (fetchAll p.sources q)
  let f := runFilters p.filters q hydrated
  let s := select p.selector q (runScorers p.scorers q f.1)
  let g := runFilters p.postFilters q (runHydrators p.postHydrators q s.1)
  { query := q
    retrieved := if p.retain q then hydrated else []
    filtered := f.2 ++ g.2
    selected := p.finalize q (g.1.take (p.resultSize q))
    nonSelected := s.2 ++ g.1.drop (p.resultSize q) }

def Pipeline.query {Q C} (p : Pipeline Q C) (q₀ : Q) : Q :=
  hydrateQuery p.dependentQueryHydrators (hydrateQuery p.queryHydrators q₀)

theorem updateAll_map {C K} (key : C → K) (upd : C → C → C)
    (h : ∀ c s, key (upd c s) = key c) (cs : List C) (rs : List (Option C)) :
    (updateAll upd cs rs).map key = cs.map key := by
  induction cs generalizing rs with
  | nil => cases rs <;> rfl
  | cons c cs ih =>
    cases rs with
    | nil => rfl
    | cons r rs => cases r <;> simp [updateAll, ih, h]

theorem updateAll_length {C} (upd : C → C → C) (cs : List C) (rs : List (Option C)) :
    (updateAll upd cs rs).length = cs.length := by
  simpa using congrArg List.length (updateAll_map (fun _ => ()) upd (fun _ _ => rfl) cs rs)

/-- A malformed response from a scorer changes nothing. -/
theorem scorer_length_mismatch {Q C} (s : Scorer Q C) (q : Q) (cs : List C)
    (h : (s.score q cs).length ≠ cs.length) : s.step q cs = cs := by
  have aux : ∀ ds : List C, updateAll s.update ds (List.replicate ds.length none) = ds := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih => simp [updateAll, List.replicate_succ, ih]
  simp [Scorer.step, checkedLen, h, aux]

/-- The default one-result-per-candidate hydrator of hydrator.rs. -/
def Hydrator.standard {Q C : Type} (enable : Q → Bool) (hydrate : Q → List C → List (Option C))
    (upd : C → C → C) : Hydrator Q C where
  enable := enable
  Out := List (Option C)
  fetch := fun q cs => checkedLen (hydrate q cs) cs.length
  apply := fun _ cs o => updateAll upd cs o
  len := fun _ cs o => updateAll_length upd cs o

theorem runHydrators_length {Q C} (hs : List (Hydrator Q C)) (q : Q) (cs : List C) :
    (runHydrators hs q cs).length = cs.length := by
  have : ∀ (l : List (Hydrator Q C)) (acc : List C),
      (l.foldl (fun acc h => h.apply q acc (h.fetch q cs)) acc).length = acc.length := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons h l ih => intro acc; simp [ih, h.len]
  exact this _ _

theorem enabledIdx_filterMap {Q C} (hs : List (Hydrator Q C)) (q : Q) :
    (enabledIdx hs q).filterMap (hs[·]?) = hs.filter (·.enable q) := by
  unfold enabledIdx
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have e : ((List.range hs.length).map Nat.succ).filter
        (fun i => ((h :: hs)[i]?).any (·.enable q)) =
        ((List.range hs.length).filter (fun i => (hs[i]?).any (·.enable q))).map Nat.succ := by
      rw [List.filter_map]; rfl
    rw [e]
    by_cases hh : h.enable q = true
    · simp [hh, List.filterMap_map, Function.comp_def]
      simpa using ih
    · simp [hh, List.filterMap_map, Function.comp_def]
      simpa using ih

/-- Completion order of the spawned hydrator tasks cannot change the result. -/
theorem spawned_schedule_independent {Q C} (hs : List (Hydrator Q C)) (q : Q) (cs : List C)
    (done : List Nat) (h : done.Perm (enabledIdx hs q)) :
    runSpawned hs q cs done = runHydrators hs q cs := by
  have sorted : (enabledIdx hs q).Pairwise (· ≤ ·) := by
    unfold enabledIdx
    exact ((List.pairwise_lt_range (n := hs.length)).imp Nat.le_of_lt).filter _
  have e : done.mergeSort (· ≤ ·) = enabledIdx hs q := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · intro a b _ _ h1 h2; omega
    · have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (by intro a b c; simp; omega) (by intro a b; simp; omega) done
      simpa using this
    · exact sorted
    · exact (List.mergeSort_perm _ _).trans h
  unfold runSpawned runHydrators
  rw [e, ← enabledIdx_filterMap]
  generalize enabledIdx hs q = l
  suffices ∀ acc : List C, l.foldl (fun acc i => match hs[i]? with
      | some h => h.apply q acc (h.fetch q cs)
      | none => acc) acc =
      (l.filterMap (hs[·]?)).foldl (fun acc h => h.apply q acc (h.fetch q cs)) acc from this cs
  induction l with
  | nil => intro acc; rfl
  | cons i l ih => intro acc; cases hi : hs[i]? <;> simp [hi, ih]

/-- Stage contracts for a stable identity such as `tweet_id`. Other modules
discharge these for the concrete stages they model. -/
structure Pipeline.Keeps {Q C K} (p : Pipeline Q C) (key : C → K) : Prop where
  hydrators : ∀ h ∈ p.hydrators ++ p.postHydrators, ∀ q cs o,
    (h.apply q cs o).map key = cs.map key
  scorers : ∀ s ∈ p.scorers, ∀ c r, key (s.update c r) = key c
  filters : ∀ f ∈ p.filters ++ p.postFilters, ∀ q cs,
    (((f.run q cs).1 ++ (f.run q cs).2).map key).Perm (cs.map key)
  selector : ∀ q cs, (((p.selector.run q cs).1 ++ (p.selector.run q cs).2).map key).Perm (cs.map key)
  finalize : ∀ q cs, p.finalize q cs = cs

theorem runHydrators_keys {Q C K} (key : C → K) (hs : List (Hydrator Q C)) (q : Q) (cs : List C)
    (h : ∀ h ∈ hs, ∀ q cs o, (h.apply q cs o).map key = cs.map key) :
    (runHydrators hs q cs).map key = cs.map key := by
  have : ∀ (l : List (Hydrator Q C)), (∀ h ∈ l, h ∈ hs) → ∀ acc : List C,
      (l.foldl (fun acc h => h.apply q acc (h.fetch q cs)) acc).map key = acc.map key := by
    intro l
    induction l with
    | nil => intro _ acc; rfl
    | cons a l ih =>
      intro m acc
      simp only [List.foldl_cons]
      rw [ih (fun x hx => m x (List.mem_cons_of_mem _ hx)), h a (m a List.mem_cons_self)]
  exact this _ (fun x hx => (List.mem_filter.mp hx).1) _

theorem runScorers_keys {Q C K} (key : C → K) (ss : List (Scorer Q C)) (q : Q) (cs : List C)
    (h : ∀ s ∈ ss, ∀ c r, key (s.update c r) = key c) :
    (runScorers ss q cs).map key = cs.map key := by
  have : ∀ (l : List (Scorer Q C)), (∀ s ∈ l, s ∈ ss) → ∀ acc : List C,
      (l.foldl (fun acc s => s.step q acc) acc).map key = acc.map key := by
    intro l
    induction l with
    | nil => intro _ acc; rfl
    | cons a l ih =>
      intro m acc
      simp only [List.foldl_cons]
      rw [ih (fun x hx => m x (List.mem_cons_of_mem _ hx))]
      exact updateAll_map key _ (h a (m a List.mem_cons_self)) _ _
  exact this _ (fun x hx => (List.mem_filter.mp hx).1) _

theorem runFilters_keys {Q C K} (key : C → K) (fs : List (Filter Q C)) (q : Q) (cs : List C)
    (h : ∀ f ∈ fs, ∀ q cs, (((f.run q cs).1 ++ (f.run q cs).2).map key).Perm (cs.map key)) :
    (((runFilters fs q cs).1 ++ (runFilters fs q cs).2).map key).Perm (cs.map key) := by
  have : ∀ (l : List (Filter Q C)), (∀ f ∈ l, f ∈ fs) → ∀ acc : List C × List C,
      (((l.foldl (filterStep q) acc).1 ++ (l.foldl (filterStep q) acc).2).map key).Perm
        ((acc.1 ++ acc.2).map key) := by
    intro l
    induction l with
    | nil => intro _ acc; exact List.Perm.refl _
    | cons a l ih =>
      intro m acc
      simp only [List.foldl_cons]
      refine (ih (fun x hx => m x (List.mem_cons_of_mem _ hx)) _).trans ?_
      have := h a (m a List.mem_cons_self) q acc.1
      simp only [filterStep, List.map_append] at this ⊢
      have t := this.append_right (acc.2.map key)
      refine List.Perm.trans ?_ t
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left _
  simpa [runFilters] using this _ (fun x hx => (List.mem_filter.mp hx).1) (cs, [])

/-- Exact accounting: every fetched candidate leaves through exactly one of the
three exits, with the multiplicity it arrived with. -/
theorem conservation {Q C K} (p : Pipeline Q C) (key : C → K) (k : p.Keeps key) (q₀ : Q) :
    let r := p.execute q₀
    ((r.selected ++ r.nonSelected ++ r.filtered).map key).Perm
      ((fetchAll p.sources (p.query q₀)).map key) := by
  intro r
  let q := p.query q₀
  let f := runFilters p.filters q (runHydrators p.hydrators q (fetchAll p.sources q))
  let s := select p.selector q (runScorers p.scorers q f.1)
  let g := runFilters p.postFilters q (runHydrators p.postHydrators q s.1)
  have h1 := runFilters_keys key p.filters q (runHydrators p.hydrators q (fetchAll p.sources q))
    (fun x hx => k.filters x (List.mem_append_left _ hx))
  rw [runHydrators_keys key _ _ _ (fun x hx => k.hydrators x (List.mem_append_left _ hx))] at h1
  have h2 : ((s.1 ++ s.2).map key).Perm (f.1.map key) := by
    rw [← runScorers_keys key p.scorers q f.1 k.scorers]
    show ((select _ _ _).1 ++ (select _ _ _).2).map key |>.Perm _
    unfold select
    split
    · exact k.selector _ _
    · simp
  have h3 := runFilters_keys key p.postFilters q (runHydrators p.postHydrators q s.1)
    (fun x hx => k.filters x (List.mem_append_right _ hx))
  rw [runHydrators_keys key _ _ _ (fun x hx => k.hydrators x (List.mem_append_right _ hx))] at h3
  have e : r.selected ++ r.nonSelected ++ r.filtered =
      g.1.take (p.resultSize q) ++ (s.2 ++ g.1.drop (p.resultSize q)) ++ (f.2 ++ g.2) := by
    show p.finalize _ _ ++ _ ++ _ = _
    rw [k.finalize]; rfl
  rw [e]
  show List.Perm _ ((fetchAll p.sources q).map key)
  have h3' : ((g.1 ++ g.2).map key).Perm (s.1.map key) := h3
  have h1' : ((f.1 ++ f.2).map key).Perm ((fetchAll p.sources q).map key) := h1
  have tk : g.1.map key = (g.1.take (p.resultSize q)).map key ++ (g.1.drop (p.resultSize q)).map key := by
    rw [← List.map_append, List.take_append_drop]
  simp only [List.map_append] at h1' h2 h3' ⊢
  rw [tk] at h3'
  classical
  rw [List.perm_iff_count] at h1' h2 h3' ⊢
  intro a
  have x1 := h1' a
  have x2 := h2 a
  have x3 := h3' a
  simp only [List.count_append] at x1 x2 x3 ⊢
  omega

/-- Nothing is returned that a source did not produce. -/
theorem provenance {Q C K} (p : Pipeline Q C) (key : C → K) (k : p.Keeps key) (q₀ : Q) :
    ∀ c ∈ (p.execute q₀).selected, ∃ s ∈ p.sources, s.enable (p.query q₀) = true ∧
      ∃ cs, s.run (p.query q₀) = some cs ∧ ∃ d ∈ cs, key d = key c := by
  intro c hc
  have h := (conservation p key k q₀).mem_iff (a := key c)
  have m := h.mp (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hc)))
  obtain ⟨d, hd, e⟩ := List.mem_map.mp m
  obtain ⟨s, hs, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨hs, he⟩ := List.mem_filter.mp hs
  cases hr : s.run (p.query q₀) with
  | none => simp [hr] at hd
  | some cs => exact ⟨s, hs, he, cs, hr, d, by simpa [hr] using hd, e⟩

theorem selected_le {Q C} (p : Pipeline Q C) (q₀ : Q) (h : ∀ q cs, p.finalize q cs = cs) :
    (p.execute q₀).selected.length ≤ p.resultSize (p.query q₀) := by
  show (p.finalize _ (List.take _ _)).length ≤ _
  rw [h]
  exact List.length_take_le _ _

/-- Filters that judge candidates one at a time. -/
def Filter.pred {Q C} (enable : Q → Bool) (keep : Q → C → Bool) : Filter Q C where
  enable := enable
  run := fun q cs => (cs.filter (keep q), cs.filter fun c => !keep q c)

theorem filter_split_perm {C} (p : C → Bool) (cs : List C) :
    (cs.filter p ++ cs.filter fun c => !p c).Perm cs := List.filter_append_perm p cs

/-- What a chain of filters guarantees when each filter guarantees `P`. -/
theorem runFilters_subset {Q C} (fs : List (Filter Q C)) (q : Q) (cs : List C)
    (h : ∀ f ∈ fs, ∀ q cs, ∀ c ∈ (f.run q cs).1, c ∈ cs) :
    ∀ c ∈ (runFilters fs q cs).1, c ∈ cs := by
  have : ∀ (l : List (Filter Q C)), (∀ f ∈ l, f ∈ fs) → ∀ acc : List C × List C,
      ∀ c ∈ (l.foldl (filterStep q) acc).1, c ∈ acc.1 := by
    intro l
    induction l with
    | nil => intro _ acc c hc; exact hc
    | cons a l ih =>
      intro m acc c hc
      exact h a (m a List.mem_cons_self) q acc.1 c
        (ih (fun x hx => m x (List.mem_cons_of_mem _ hx)) (filterStep q acc a) c hc)
  exact this _ (fun x hx => (List.mem_filter.mp hx).1) (cs, [])

/-- Every survivor satisfied every enabled per-candidate filter in the chain,
wherever that filter sits, provided later filters only remove. -/
theorem runFilters_sound {Q C} (fs : List (Filter Q C)) (q : Q) (cs : List C)
    (sub : ∀ f ∈ fs, ∀ q cs, ∀ c ∈ (f.run q cs).1, c ∈ cs)
    (f : Filter Q C) (hf : f ∈ fs) (he : f.enable q = true) (P : C → Prop)
    (hP : ∀ cs, ∀ c ∈ (f.run q cs).1, P c) :
    ∀ c ∈ (runFilters fs q cs).1, P c := by
  have : ∀ (l : List (Filter Q C)), (∀ g ∈ l, g ∈ fs) → f ∈ l → ∀ acc : List C × List C,
      ∀ c ∈ (l.foldl (filterStep q) acc).1, P c := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a l ih =>
      intro m hm acc c hc
      have ml : ∀ g ∈ l, g ∈ fs := fun x hx => m x (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.mp hm with rfl | hm
      · have back : ∀ (l : List (Filter Q C)), (∀ g ∈ l, g ∈ fs) → ∀ acc : List C × List C,
            ∀ c ∈ (l.foldl (filterStep q) acc).1, c ∈ acc.1 := by
          intro l
          induction l with
          | nil => intro _ acc c hc; exact hc
          | cons b l ih =>
            intro m acc c hc
            exact sub b (m b List.mem_cons_self) q acc.1 c
              (ih (fun x hx => m x (List.mem_cons_of_mem _ hx)) (filterStep q acc b) c hc)
        exact hP acc.1 c (back l ml (filterStep q acc f) c hc)
      · exact ih ml hm _ c hc
  exact this _ (fun x hx => (List.mem_filter.mp hx).1) (List.mem_filter.mpr ⟨hf, he⟩) (cs, [])

/-- A chain made only of per-candidate filters is one conjunction, so its
internal order cannot matter. List-dependent filters are the exceptions. -/
theorem pred_chain {Q C} (ks : List ((Q → Bool) × (Q → C → Bool))) (q : Q) (cs : List C) :
    (runFilters (ks.map fun k => Filter.pred k.1 k.2) q cs).1 =
      cs.filter fun c => ks.all fun k => !k.1 q || k.2 q c := by
  have : ∀ acc : List C × List C,
      (((ks.map fun k => Filter.pred k.1 k.2).filter (·.enable q)).foldl (filterStep q) acc).1 =
      acc.1.filter fun c => ks.all fun k => !k.1 q || k.2 q c := by
    induction ks with
    | nil => intro acc; exact (List.filter_eq_self.mpr (by simp)).symm
    | cons k ks ih =>
      intro acc
      rw [List.map_cons, List.filter_cons]
      by_cases hk : k.1 q = true
      · rw [ite_eq_left (by simpa [Filter.pred] using hk), List.foldl_cons, ih]
        simp [filterStep, Filter.pred, List.filter_filter, hk, Bool.and_comm]
      · rw [ite_eq_right (by simpa [Filter.pred] using hk), ih]
        simp [hk]
  exact this (cs, [])

/-! ## 2. Selection -/

/-- An `f64` that is not NaN. Both zeros are the same value, as in `partial_cmp`. -/
inductive Sc where
  | ninf
  | fin (r : Rat)
  | pinf

def Sc.le : Sc → Sc → Bool
  | .ninf, _ => true
  | _, .pinf => true
  | .fin a, .fin b => a ≤ b
  | _, _ => false

theorem Sc.le_total (a b : Sc) : (a.le b || b.le a) = true := by
  cases a <;> cases b <;> simp [Sc.le]
  exact Rat.le_total

theorem Sc.le_trans (a b c : Sc) (h : a.le b = true) (k : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [Sc.le]
  exact Rat.le_trans h k

/-- `Selector::sort`, stable branch: descending score, ties in input order. -/
def sortDesc {C} (score : C → Sc) (cs : List C) : List C :=
  cs.mergeSort fun a b => (score b).le (score a)

theorem sortDesc_perm {C} (score : C → Sc) (cs : List C) : (sortDesc score cs).Perm cs :=
  List.mergeSort_perm _ _

theorem sortDesc_sorted {C} (score : C → Sc) (cs : List C) :
    (sortDesc score cs).Pairwise fun a b => (score b).le (score a) = true :=
  List.pairwise_mergeSort (le := fun a b => (score b).le (score a))
    (fun a b c h k => Sc.le_trans (score c) (score b) (score a) k h)
    (fun a b => Sc.le_total (score b) (score a)) cs

/-- Comparator of the index branch: score descending, then index ascending. -/
def before {C} (score : C → Sc) (a b : C × Nat) : Bool :=
  (score b.1).le (score a.1) && (!(score a.1).le (score b.1) || a.2 ≤ b.2)

/-- `sort_unstable_by` promises only a permutation in comparator order. The index
tiebreak makes that enough to determine the result, which is the stable sort. -/
theorem index_sort_is_stable {C} (score : C → Sc) (cs : List C) (ord : List (C × Nat))
    (hp : ord.Perm cs.zipIdx) (hs : ord.Pairwise fun a b => before score a b = true) :
    ord.map Prod.fst = sortDesc score cs := by
  unfold sortDesc
  rw [← List.mergeSort_zipIdx]
  congr 1
  have nd : (cs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  apply List.Perm.eq_of_pairwise (le := fun a b => before score a b = true)
  · intro a b ha hb h1 h2
    have ha' := hp.mem_iff.mp ha
    have hb' := (List.mergeSort_perm _ _).mem_iff.mp hb
    obtain ⟨a, i⟩ := a
    obtain ⟨b, j⟩ := b
    have e : i = j := by
      simp only [before, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1 h2
      grind
    subst e
    have x := List.mem_zipIdx_iff_getElem?.mp ha'
    have y := List.mem_zipIdx_iff_getElem?.mp hb'
    simp_all
  · exact hs
  · refine (List.pairwise_mergeSort ?_ ?_ _).imp ?_
    · intro a b c
      have t1 := Sc.le_trans (score c.1) (score b.1) (score a.1)
      have t2 := Sc.le_trans (score a.1) (score c.1) (score b.1)
      have t3 := Sc.le_trans (score b.1) (score a.1) (score c.1)
      simp only [List.zipIdxLE]
      grind
    · intro a b
      have := Sc.le_total (score a.1) (score b.1)
      simp only [List.zipIdxLE]
      grind
    · intro a b h
      simp only [List.zipIdxLE, before] at h ⊢
      grind
  · exact hp.trans (List.mergeSort_perm _ _).symm

/-- `Selector::select` with a size. -/
def takeTop {C} (score : C → Sc) (limit : Nat) (cs : List C) : List C × List C :=
  ((sortDesc score cs).take limit, (sortDesc score cs).drop limit)

/-- Nothing left out scores above anything taken. -/
theorem takeTop_optimal {C} (score : C → Sc) (k : Nat) (cs : List C) :
    ∀ a ∈ (takeTop score k cs).1, ∀ b ∈ (takeTop score k cs).2,
      (score b).le (score a) = true := by
  intro a ha b hb
  have h := sortDesc_sorted score cs
  rw [← List.take_append_drop k (sortDesc score cs), List.pairwise_append] at h
  exact h.2.2 a ha b hb

/-! ### In-place cycle permutation (`destinations` loop) -/

def swap {α} (xs : List α) (i j : Nat) : List α :=
  match xs[i]?, xs[j]? with
  | some a, some b => (xs.set i b).set j a
  | _, _ => xs

/-- The two parallel vectors as one vector of `(destination, value)`. -/
def settle {α} : Nat → Nat → List (Nat × α) → List (Nat × α)
  | 0, _, st => st
  | n+1, i, st => match st[i]? with
    | some (d, _) => if d = i then st else settle n i (swap st i d)
    | none => st

def permute {α} (st : List (Nat × α)) : List (Nat × α) :=
  (List.range st.length).foldl (fun s i => settle st.length i s) st

theorem swap_length {α} (xs : List α) (i j : Nat) : (swap xs i j).length = xs.length := by
  unfold swap; split <;> simp

theorem swap_get {α} (xs : List α) (i j k : Nat) (hi : i < xs.length) (hj : j < xs.length) :
    (swap xs i j)[k]? = if k = j then xs[i]? else if k = i then xs[j]? else xs[k]? := by
  simp only [swap, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  grind

theorem swap_perm {α} (xs : List α) (i j : Nat) : (swap xs i j).Perm xs := by
  unfold swap
  split
  · rename_i a b ha hb
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact List.set_set_perm hi hj
  · exact List.Perm.refl _

def Fixed {α} (st : List (Nat × α)) (j : Nat) : Prop := st[j]?.map Prod.fst = some j

instance {α} (st : List (Nat × α)) (j : Nat) : Decidable (Fixed st j) :=
  inferInstanceAs (Decidable (_ = _))

def fixedCount {α} (st : List (Nat × α)) : Nat :=
  (List.range st.length).countP fun j => decide (Fixed st j)

theorem countP_lt {β} (p q : β → Bool) (l : List β) (h : ∀ x ∈ l, p x = true → q x = true)
    (w : ∃ x ∈ l, q x = true ∧ p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at w
  | cons a l ih =>
    have mono : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    simp only [List.countP_cons]
    obtain ⟨x, hx, hq, hp⟩ := w
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hq, hp]; omega
    · have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hq, hp⟩
      cases h1 : p a <;> cases h2 : q a <;> simp_all <;> omega

structure Dests {α} (st : List (Nat × α)) : Prop where
  perm : (st.map Prod.fst).Perm (List.range st.length)

theorem Dests.inj {α} {st : List (Nat × α)} (h : Dests st) {i j d : Nat}
    (hi : st[i]?.map Prod.fst = some d) (hj : st[j]?.map Prod.fst = some d) : i = j := by
  have nd : (st.map Prod.fst).Nodup := h.perm.nodup_iff.mpr List.nodup_range
  rw [← List.getElem?_map] at hi hj
  obtain ⟨li, _⟩ := List.getElem?_eq_some_iff.mp hi
  exact (List.Nodup.getElem?_inj li nd).mp (hi.trans hj.symm)

theorem swap_step {α} {st : List (Nat × α)} (h : Dests st) {i d : Nat} {x : α}
    (hi : st[i]? = some (d, x)) (ne : d ≠ i) :
    Dests (swap st i d) ∧ (∀ j, Fixed st j → Fixed (swap st i d) j) ∧
      fixedCount st < fixedCount (swap st i d) := by
  obtain ⟨li, _⟩ := List.getElem?_eq_some_iff.mp hi
  have ld : d < st.length := by
    have : d ∈ st.map Prod.fst := List.mem_map.mpr ⟨(d, x), List.mem_of_getElem? hi, rfl⟩
    simpa using h.perm.mem_iff.mp this
  have fd : Fixed (swap st i d) d := by
    unfold Fixed; rw [swap_get _ _ _ _ li ld]; simp [hi]
  have nd : ¬ Fixed st d := fun f => ne (h.inj f (by simp [hi]))
  have keep : ∀ j, Fixed st j → Fixed (swap st i d) j := by
    intro j f
    by_cases jd : j = d
    · exact jd ▸ fd
    · have ji : j ≠ i := by
        rintro rfl
        unfold Fixed at f; simp [hi] at f; exact ne f
      unfold Fixed at f ⊢; rw [swap_get _ _ _ _ li ld, ite_eq_right jd, ite_eq_right ji]; exact f
  refine ⟨⟨?_⟩, keep, ?_⟩
  · rw [swap_length]; exact ((swap_perm st i d).map _).trans h.perm
  · unfold fixedCount
    rw [swap_length]
    apply countP_lt
    · intro j _ f; simpa using keep j (by simpa using f)
    · exact ⟨d, by simpa using ld, by simpa using fd, by simpa using nd⟩

theorem settle_spec {α} (n i : Nat) (st : List (Nat × α)) (h : Dests st) (li : i < st.length)
    (fuel : st.length ≤ fixedCount st + n) :
    let r := settle n i st
    Dests r ∧ r.length = st.length ∧ r.Perm st ∧ Fixed r i ∧ ∀ j, Fixed st j → Fixed r j := by
  induction n generalizing st with
  | zero =>
    refine ⟨h, rfl, List.Perm.refl _, ?_, fun _ f => f⟩
    have : fixedCount st = (List.range st.length).length := by
      have := List.countP_le_length (p := fun j => decide (Fixed st j)) (l := List.range st.length)
      simp only [fixedCount, List.length_range] at *; omega
    exact of_decide_eq_true (List.countP_eq_length.mp this i (by simpa using li))
  | succ n ih =>
    intro r
    have hi : st[i]? = some (st[i].1, st[i].2) := List.getElem?_eq_getElem li
    by_cases e : st[i].1 = i
    · have : r = st := by simp [r, settle, hi, e]
      rw [this]
      exact ⟨h, rfl, List.Perm.refl _, by simp [Fixed, hi, e], fun _ f => f⟩
    · have : r = settle n i (swap st i st[i].1) := by simp [r, settle, hi, e]
      rw [this]
      obtain ⟨a, b, c⟩ := swap_step h (x := st[i].2) hi e
      have := ih (swap st i st[i].1) a (by simpa [swap_length] using li)
        (by simp only [swap_length]; omega)
      obtain ⟨p1, p2, p3, p4, p5⟩ := this
      exact ⟨p1, by rw [p2, swap_length], p3.trans (swap_perm _ _ _), p4, fun j f => p5 j (b j f)⟩

/-- The cycle loop halts within its fuel and moves each value to its destination. -/
theorem permute_spec {α} (st : List (Nat × α)) (h : Dests st) :
    (permute st).Perm st ∧ (permute st).map Prod.fst = List.range st.length := by
  have go : ∀ (l : List Nat), (∀ i ∈ l, i < st.length) → ∀ s : List (Nat × α), Dests s →
      s.length = st.length → s.Perm st →
      let r := l.foldl (fun s i => settle st.length i s) s
      r.length = st.length ∧ r.Perm st ∧ (∀ j, Fixed s j → Fixed r j) ∧ ∀ i ∈ l, Fixed r i := by
    intro l
    induction l with
    | nil => intro _ s _ e p; exact ⟨e, p, fun _ f => f, by simp⟩
    | cons i l ih =>
      intro m s d e p
      obtain ⟨a, b, c, f, k⟩ := settle_spec st.length i s d (by rw [e]; exact m i List.mem_cons_self)
        (by omega)
      obtain ⟨x1, x2, x3, x4⟩ := ih (fun j hj => m j (List.mem_cons_of_mem _ hj)) _ a (b.trans e) (c.trans p)
      refine ⟨x1, x2, fun j fj => x3 j (k j fj), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact x3 _ f
      · exact x4 j hj
  obtain ⟨a, b, _, d⟩ := go (List.range st.length) (by simp) st h rfl (List.Perm.refl _)
  refine ⟨b, ?_⟩
  apply List.ext_getElem?
  intro j
  by_cases lj : j < st.length
  · have := d j (by simpa using lj)
    rw [List.getElem?_map]
    unfold Fixed at this
    rw [show permute st = (List.range st.length).foldl (fun s i => settle st.length i s) st from rfl, this]
    simp [lj]
  · have l1 : (permute st).length = st.length := a
    rw [List.getElem?_eq_none (by simp [l1]; omega), List.getElem?_eq_none (by simp; omega)]

/-- `Selector::sort`, index branch, for any order the unstable sort may return. -/
def indexSort {C} (cs : List C) (ord : List (C × Nat)) : List C :=
  let dest := cs.zipIdx.map fun x => (ord.findIdx (fun y => y.2 == x.2), x.1)
  (permute dest).map Prod.snd

/-- Both branches of `Selector::sort` return the same list for non-NaN scores. -/
theorem index_branch_correct {C} (score : C → Sc) (cs : List C) (ord : List (C × Nat))
    (hp : ord.Perm cs.zipIdx) (hs : ord.Pairwise fun a b => before score a b = true) :
    indexSort cs ord = sortDesc score cs := by
  rw [← index_sort_is_stable score cs ord hp hs]
  let dest := cs.zipIdx.map fun x => (ord.findIdx (fun y => y.2 == x.2), x.1)
  have nd : (ord.map Prod.snd).Nodup := by
    rw [(hp.map Prod.snd).nodup_iff, List.zipIdx_map_snd]; exact List.nodup_range'
  have key : ∀ t (ht : t < ord.length), ord.findIdx (fun y => y.2 == ord[t].2) = t := by
    intro t ht
    rw [List.findIdx_eq ht]
    refine ⟨by simp, ?_⟩
    intro j hj
    have := (List.pairwise_iff_getElem.mp nd) j t (by simp; omega) (by simpa using ht) hj
    simpa using this
  have dp : dest.Perm (ord.zipIdx.map fun x => (x.2, x.1.1)) := by
    have : (ord.zipIdx.map fun x => (x.2, x.1.1)) =
        ord.map fun x => (ord.findIdx (fun y => y.2 == x.2), x.1) := by
      apply List.ext_getElem (by simp)
      intro t h1 h2
      simp at h1
      simp [key t h1]
    rw [this]
    exact (hp.map _).symm
  have len : dest.length = ord.length := by simp [dest, hp.length_eq]
  have D : Dests dest := by
    constructor
    refine (dp.map Prod.fst).trans ?_
    rw [len]
    have : (ord.zipIdx.map fun x => (x.2, x.1.1)).map Prod.fst = List.range ord.length := by
      apply List.ext_getElem <;> simp
    rw [this]
  obtain ⟨p, q⟩ := permute_spec dest D
  have : permute dest = ord.zipIdx.map fun x => (x.2, x.1.1) := by
    apply List.Perm.eq_of_pairwise (le := fun a b => a.1 < b.1)
    · intro a b _ _ h1 h2; omega
    · have := List.pairwise_lt_range (n := dest.length)
      rw [← q, List.pairwise_map] at this
      exact this
    · rw [List.pairwise_map]
      have : (ord.zipIdx.map Prod.snd).Pairwise (· < ·) := by
        rw [List.zipIdx_map_snd]; exact List.pairwise_lt_range'
      rw [List.pairwise_map] at this
      exact this
    · exact p.trans dp
  show (permute dest).map Prod.snd = _
  rw [this]
  apply List.ext_getElem <;> simp

/-! ## 3. The Phoenix candidate pipeline: top 50, dedup, carousel, 35 -/

inductive Origin where
  | popularVideo | moe | other
  deriving DecidableEq, Repr

inductive Verdict where
  | unspecified | safe | low | medium | high
  deriving DecidableEq, Repr

/-- The `PostCandidate` fields that delivery code reads. -/
structure Cand where
  id : Nat
  author : Nat := 0
  score : Option Rat := none
  sources : List Origin := []
  carouselOnly : Bool := false
  carouselExtra : Bool := false
  hasVideo : Option Bool := none
  mediaCount : Option Nat := none
  inReplyTo : Option Nat := none
  videoOpen : Option Rat := none
  retweetOf : Option Nat := none
  retweetUser : Option Nat := none
  ancestors : List Nat := []
  aspect : Option Rat := none
  mediaId : Option Nat := none
  hashes : List Nat := []
  sids : Option (List Int) := none
  embedding : Option (List Rat) := none
  quoted : Option Nat := none
  verdict : Option Verdict := none
  labels : List Nat := []
  dropAction : Bool := false
  dropAncillary : Bool := false
  ancestorVideo : Bool := false

/-- Request switches, at their published defaults. `carouselScore` and `similar`
are the ranking formula and the embedding cosine test. -/
structure PQuery where
  carousel : Bool := false
  extras : Nat := 30
  moeCarousel : Bool := false
  moeHome : Bool := false
  sid : Bool := false
  moeOnly : Bool := false
  popularOnly : Bool := false
  seenVideos : List Nat := []
  takeFromFeed : Bool := false
  carouselPosition : Nat := 6
  dropHigh : Bool := true
  dropMedium : Bool := true
  excludedLabels : List Nat := []
  authorDedupe : Bool := true
  sidLevels : Nat := 3
  similar : Option (List Rat → List Rat → Bool) := none
  excludeVideos : Bool := false
  carouselScore : Cand → Rat := fun c => c.videoOpen.getD 0

def topK : Nat := 50
def resultSize : Nat := 35
def carouselMax : Nat := 5
def carouselMin : Nat := 3

def Cand.origId (c : Cand) : Nat := c.retweetOf.getD c.id
def Cand.origAuthor (c : Cand) : Nat := c.retweetUser.getD c.author
def Cand.key (c : Cand) : Sc := match c.score with | some r => .fin r | none => .ninf

def isCarouselOnly (q : PQuery) (c : Cand) : Bool :=
  c.carouselOnly || (!c.sources.isEmpty && c.sources.all fun s => match s with
    | .popularVideo => true
    | .moe => q.moeCarousel && !q.moeHome && !q.sid
    | .other => false)

def allowedSource (q : PQuery) (c : Cand) : Bool :=
  let moe := q.moeOnly && !q.sid
  !(moe || q.popularOnly) || c.sources.any fun s => match s with
    | .moe => moe
    | .popularVideo => q.popularOnly
    | .other => false

def isCarouselVideo (c : Cand) : Bool :=
  c.hasVideo == some true && c.mediaCount.all (· ≤ 1) && c.inReplyTo.isNone && c.videoOpen.isSome

def wasSeen (q : PQuery) (c : Cand) : Bool :=
  q.seenVideos.contains c.id || q.seenVideos.contains c.origId

/-- `CarouselScoring::rank`: score, then video-open probability, both descending. -/
def ranksBefore (q : PQuery) (a b : Cand) : Bool :=
  let x := q.carouselScore a; let y := q.carouselScore b
  y < x || (x == y && b.videoOpen.getD 0 ≤ a.videoOpen.getD 0)

/-- `TopKScoreSelector::select`. -/
def selectTopK (q : PQuery) (cs : List Cand) : List Cand × List Cand :=
  let co := cs.filter (isCarouselOnly q)
  let t := takeTop Cand.key topK (cs.filter fun c => !isCarouselOnly q c)
  let non := t.2 ++ co.map fun c => { c with score := none, carouselOnly := true }
  let extras := if q.carousel then
      ((((non.filter (allowedSource q)).filter fun c => isCarouselVideo c && !wasSeen q c).mergeSort
        (ranksBefore q)).take q.extras).map fun c => { c with carouselExtra := true }
    else []
  (t.1 ++ extras, non)

def listMin : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl min x)

def Cand.convo (c : Cand) : Nat := (listMin c.ancestors).getD c.origId
def Cand.score0 (c : Cand) : Rat := c.score.getD 0

/-- One step of `DedupConversationFilter`: a strictly higher score takes over the
slot of the conversation's current holder. -/
def dedupPut (c : Cand) : List Cand → Option (List Cand × Cand)
  | [] => none
  | k :: ks => if k.convo = c.convo then
      if k.score0 < c.score0 then some (c :: ks, k) else some (k :: ks, c)
    else (dedupPut c ks).map fun r => (k :: r.1, r.2)

def dedupLoop : List Cand → List Cand → List Cand → List Cand × List Cand
  | [], kept, removed => (kept, removed)
  | c :: cs, kept, removed => match dedupPut c kept with
    | some (kept', r) => dedupLoop cs kept' (removed ++ [r])
    | none => dedupLoop cs (kept ++ [c]) removed

def dedupConversation (cs : List Cand) : List Cand × List Cand := dedupLoop cs [] []

def sidPrefix (n : Nat) (c : Cand) : Option (List Int) :=
  match c.sids with
  | some codes => if n ≤ codes.length ∧ 0 < n then some (codes.take n) else none
  | none => none

def sharesMedia (a b : Cand) : Bool :=
  (a.mediaId.any fun i => b.mediaId == some i) || a.hashes.any b.hashes.contains

/-- The reasons `take_distinct` skips `v` after having kept `k`. -/
def clash (q : PQuery) (k v : Cand) : Bool :=
  sharesMedia k v || (q.authorDedupe && k.origAuthor == v.origAuthor) ||
  ((sidPrefix q.sidLevels k).any fun p => sidPrefix q.sidLevels v == some p) ||
  (match q.similar with
    | some sim => k.quoted.isNone && v.quoted.isNone &&
        (match k.embedding, v.embedding with | some a, some b => sim a b | _, _ => false)
    | none => false)

def takeDistinct (q : PQuery) (feed : List Cand) : List Cand → List Cand → List Cand
  | [], kept => kept
  | v :: vs, kept =>
    if kept.length = carouselMax then kept
    else if feed.any (sharesMedia · v) || kept.any (clash q · v) then takeDistinct q feed vs kept
    else takeDistinct q feed vs (kept ++ [v])

def selectVideos (q : PQuery) (cs feed : List Cand) : List Cand :=
  let ranked := (cs.filter fun c => isCarouselVideo c && c.aspect.any (· < 1)).mergeSort (ranksBefore q)
  let vs := takeDistinct q feed ranked []
  if vs.length < carouselMin then [] else vs

def carouselSafe (q : PQuery) (c : Cand) : Bool :=
  (match c.verdict with
    | some .high => !q.dropHigh
    | some .medium => !q.dropMedium
    | some _ => true
    | none => !q.dropHigh && !q.dropMedium) &&
  !c.labels.any q.excludedLabels.contains

def poolStart (q : PQuery) : Nat := if q.takeFromFeed then q.carouselPosition - 1 else resultSize

/-- The carousel `VideoCarouselFilter` stores on the query. -/
def carouselOf (q : PQuery) (cs : List Cand) : List Cand :=
  let main := cs.filter fun c => !c.carouselExtra
  let pool := (main.drop (poolStart q) ++ cs.filter (·.carouselExtra)).filter fun c =>
    allowedSource q c && !wasSeen q c && carouselSafe q c
  selectVideos q pool (main.take (poolStart q))

def showsCarouselVideo (vs : List Cand) (p : Cand) : Bool :=
  vs.any fun v => v.id == p.id || sharesMedia v p

def videoCarouselFilter (q : PQuery) (cs : List Cand) : List Cand × List Cand :=
  let extra := cs.filter (·.carouselExtra)
  let main := cs.filter fun c => !c.carouselExtra
  if q.takeFromFeed then
    let vs := carouselOf q cs
    (main.filter fun p => !showsCarouselVideo vs p, extra ++ main.filter (showsCarouselVideo vs))
  else (main, extra)

/-- `post_selection_filters` of the Phoenix pipeline, in declaration order. -/
def phoenixPostFilters : List (Filter PQuery Cand) := [
  .pred (fun _ => true) (fun _ c => !c.dropAction),
  .pred (fun _ => true) (fun _ c => !c.dropAncillary),
  .pred (·.excludeVideos) (fun _ c => !c.ancestorVideo),
  { run := fun _ => dedupConversation },
  { enable := (·.carousel), run := videoCarouselFilter }]

def phoenixSelector : Selector PQuery Cand := { run := selectTopK }

/-- The Phoenix pipeline over any retrieval, hydration, filtering and scoring. -/
def phoenix (qh : List (QueryHydrator PQuery)) (ss : List (Source PQuery Cand))
    (hs : List (Hydrator PQuery Cand)) (fs : List (Filter PQuery Cand))
    (sc : List (Scorer PQuery Cand)) (ph : List (Hydrator PQuery Cand)) : Pipeline PQuery Cand where
  queryHydrators := qh
  sources := ss
  hydrators := hs
  filters := fs
  scorers := sc
  selector := phoenixSelector
  postHydrators := ph
  postFilters := phoenixPostFilters
  resultSize := fun _ => resultSize

/-! ### A sort the kernel can run

`List.mergeSort` is defined by well-founded recursion, so closed examples are
evaluated through this equal insertion sort. -/

def insertBy {C} (le : C → C → Bool) (x : C) : List C → List C
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

theorem insertBy_split {C} (le : C → C → Bool) (x : C) (l r : List C)
    (hl : ∀ b ∈ l, le x b = false) (hr : ∀ b ∈ r, le x b = true) :
    insertBy le x (l ++ r) = l ++ x :: r := by
  induction l with
  | nil => cases r with
    | nil => rfl
    | cons y r => simp [insertBy, hr y]
  | cons y l ih =>
    simp only [List.cons_append, insertBy, hl y List.mem_cons_self]
    simp [ih fun b h => hl b (List.mem_cons_of_mem _ h)]

theorem mergeSort_eq_insert {C} (le : C → C → Bool)
    (tr : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (to : ∀ a b, (le a b || le b a) = true) (cs : List C) :
    cs.mergeSort le = cs.foldr (insertBy le) [] := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons tr to a l
    have s := List.pairwise_mergeSort tr to (a :: l)
    rw [h1, List.pairwise_append] at s
    rw [h1, List.foldr_cons, ← ih, h2, insertBy_split le a l₁ l₂
      (fun b h => by simpa using h3 b h) (List.pairwise_cons.mp s.2.1).1]

theorem sortDesc_eq_insert {C} (score : C → Sc) (cs : List C) :
    sortDesc score cs = cs.foldr (insertBy fun a b => (score b).le (score a)) [] :=
  mergeSort_eq_insert _ (fun a b c h k => Sc.le_trans (score c) (score b) (score a) k h)
    (fun a b => Sc.le_total (score b) (score a)) cs

theorem ranksBefore_eq_insert (q : PQuery) (cs : List Cand) :
    cs.mergeSort (ranksBefore q) = cs.foldr (insertBy (ranksBefore q)) [] := by
  apply mergeSort_eq_insert
  · intro a b c h k
    simp only [ranksBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h k ⊢
    grind
  · intro a b
    simp only [ranksBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    grind

/-! ### Conversation dedup -/

theorem dedupPut_none {c : Cand} {ks : List Cand} :
    dedupPut c ks = none ↔ ∀ k ∈ ks, k.convo ≠ c.convo := by
  induction ks with
  | nil => simp [dedupPut]
  | cons k ks ih =>
    simp only [dedupPut]
    split
    · split <;> simp_all
    · simp_all

theorem dedupPut_perm {c : Cand} {ks ks' : List Cand} {r : Cand}
    (h : dedupPut c ks = some (ks', r)) : (ks' ++ [r]).Perm (ks ++ [c]) := by
  induction ks generalizing ks' with
  | nil => simp [dedupPut] at h
  | cons k ks ih =>
    simp only [dedupPut] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        classical
        rw [List.perm_iff_count]; intro a
        simp only [List.count_append, List.count_cons, List.count_nil]; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact List.Perm.refl _
    · obtain ⟨⟨a, b⟩, hx, e⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact (ih hx).cons k

theorem dedupPut_convos {c : Cand} {ks ks' : List Cand} {r : Cand}
    (h : dedupPut c ks = some (ks', r)) : ks'.map Cand.convo = ks.map Cand.convo := by
  induction ks generalizing ks' with
  | nil => simp [dedupPut] at h
  | cons k ks ih =>
    simp only [dedupPut] at h
    split at h
    · split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp_all)
    · obtain ⟨⟨a, b⟩, hx, e⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [ih hx]

theorem dedupPut_best {c : Cand} {ks ks' : List Cand} {r : Cand}
    (h : dedupPut c ks = some (ks', r)) :
    ∀ x, (x = c ∨ x ∈ ks) → ∃ k ∈ ks', k.convo = x.convo ∧ x.score0 ≤ k.score0 := by
  induction ks generalizing ks' with
  | nil => simp [dedupPut] at h
  | cons k ks ih =>
    simp only [dedupPut] at h
    split at h
    · rename_i e
      split at h
      · rename_i lt
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rintro x (rfl | hx)
        · exact ⟨x, by simp, rfl, Rat.le_refl⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨c, by simp, e.symm, Rat.le_of_lt lt⟩
          · exact ⟨x, by simp [hx], rfl, Rat.le_refl⟩
      · rename_i ge
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rintro x (rfl | hx)
        · exact ⟨k, by simp, e, Rat.not_lt.mp ge⟩
        · exact ⟨x, hx, rfl, Rat.le_refl⟩
    · obtain ⟨⟨a, b⟩, hx, e⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rintro x (rfl | h')
      · obtain ⟨y, hy, p⟩ := ih hx x (Or.inl rfl)
        exact ⟨y, List.mem_cons_of_mem _ hy, p⟩
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact ⟨x, by simp, rfl, Rat.le_refl⟩
        · obtain ⟨y, hy, p⟩ := ih hx x (Or.inr h')
          exact ⟨y, List.mem_cons_of_mem _ hy, p⟩

theorem dedupLoop_perm (cs kept removed : List Cand) :
    let r := dedupLoop cs kept removed
    (r.1 ++ r.2).Perm (kept ++ removed ++ cs) := by
  induction cs generalizing kept removed with
  | nil => simp [dedupLoop]
  | cons c cs ih =>
    simp only [dedupLoop]
    split
    · rename_i k r h
      refine (ih _ _).trans ?_
      have := dedupPut_perm h
      classical
      rw [List.perm_iff_count] at this ⊢
      intro a
      have := this a
      simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
    · refine (ih _ _).trans ?_
      classical
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- Dedup loses nothing: each candidate is either kept or reported as removed. -/
theorem dedupConversation_perm (cs : List Cand) :
    ((dedupConversation cs).1 ++ (dedupConversation cs).2).Perm cs := by
  simpa [dedupConversation] using dedupLoop_perm cs [] []

theorem dedupLoop_nodup (cs kept removed : List Cand) (h : (kept.map Cand.convo).Nodup) :
    ((dedupLoop cs kept removed).1.map Cand.convo).Nodup := by
  induction cs generalizing kept removed with
  | nil => exact h
  | cons c cs ih =>
    simp only [dedupLoop]
    split
    · rename_i hk
      exact ih _ _ (by rw [dedupPut_convos hk]; exact h)
    · rename_i hk
      apply ih
      rw [List.map_append, List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      exact hb ▸ dedupPut_none.mp hk k hk'

theorem one_per_convo (cs : List Cand) :
    ((dedupConversation cs).1.map Cand.convo).Nodup := dedupLoop_nodup cs [] [] (by simp)

theorem dedupLoop_best (cs kept removed : List Cand) :
    ∀ x, (x ∈ kept ∨ x ∈ cs) → ∃ k ∈ (dedupLoop cs kept removed).1,
      k.convo = x.convo ∧ x.score0 ≤ k.score0 := by
  induction cs generalizing kept removed with
  | nil => intro x h; exact ⟨x, by simpa [dedupLoop] using h, rfl, Rat.le_refl⟩
  | cons c cs ih =>
    intro x h
    simp only [dedupLoop]
    split
    · rename_i kept' r hk
      by_cases hc : x ∈ cs
      · exact ih _ _ x (Or.inr hc)
      · obtain ⟨y, hy, e, l⟩ := dedupPut_best hk x (by grind)
        obtain ⟨z, hz, e', l'⟩ := ih kept' (removed ++ [r]) y (Or.inl hy)
        exact ⟨z, hz, e'.trans e, Rat.le_trans l l'⟩
    · apply ih
      simp only [List.mem_append, List.mem_cons] at h ⊢
      grind

/-- The survivor of a conversation has its best score. -/
theorem convo_keeps_best (cs : List Cand) (c : Cand) (h : c ∈ cs) :
    ∃ k ∈ (dedupConversation cs).1, k.convo = c.convo ∧ c.score0 ≤ k.score0 :=
  dedupLoop_best cs [] [] c (Or.inr h)

/-- First occurrence per conversation, the rule used by `ForYou.uniqueConvos`. -/
def firstPerConvo : List Nat → List Cand → List Cand
  | _, [] => []
  | seen, c :: cs => if c.convo ∈ seen then firstPerConvo seen cs
    else c :: firstPerConvo (c.convo :: seen) cs

/-- On a list sorted by score the slot-stealing branch never fires. -/
theorem dedup_sorted (cs : List Cand) (h : cs.Pairwise fun a b => b.score0 ≤ a.score0) :
    (dedupConversation cs).1 = firstPerConvo [] cs := by
  have go : ∀ (cs kept removed : List Cand) (seen : List Nat),
      (∀ x, x ∈ seen ↔ x ∈ kept.map Cand.convo) →
      (∀ k ∈ kept, ∀ c ∈ cs, c.score0 ≤ k.score0) →
      cs.Pairwise (fun a b => b.score0 ≤ a.score0) →
      (dedupLoop cs kept removed).1 = kept ++ firstPerConvo seen cs := by
    intro cs
    induction cs with
    | nil => intros; simp [dedupLoop, firstPerConvo]
    | cons c cs ih =>
      intro kept removed seen hs hk hp
      have same : ∀ ks : List Cand, (∀ k ∈ ks, c.score0 ≤ k.score0) → ∀ ks' r,
          dedupPut c ks = some (ks', r) → ks' = ks := by
        intro ks
        induction ks with
        | nil => intro _ _ _ h; simp [dedupPut] at h
        | cons k ks ihk =>
          intro hb ks' r h
          simp only [dedupPut] at h
          have := hb k List.mem_cons_self
          split at h
          · rw [ite_eq_right (Rat.not_lt.mpr this)] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact h.1.symm
          · obtain ⟨⟨a, b⟩, hx, e⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at e
            rw [← e.1, ihk (fun k hk => hb k (List.mem_cons_of_mem _ hk)) a b hx]
      obtain ⟨p1, p2⟩ := List.pairwise_cons.mp hp
      simp only [dedupLoop, firstPerConvo]
      cases hd : dedupPut c kept with
      | some v =>
        obtain ⟨ks', r⟩ := v
        have e := same kept (fun k hk' => hk k hk' c List.mem_cons_self) ks' r hd
        have mem : c.convo ∈ seen := by
          rw [hs]
          apply Classical.byContradiction
          intro n
          have := dedupPut_none (c := c) (ks := kept) |>.mpr (by
            intro k hk' e; exact n (e ▸ List.mem_map_of_mem hk'))
          simp [this] at hd
        simp only [mem, ite_true]
        subst e
        exact ih _ _ seen hs (fun k hk' d hd => hk k hk' d (List.mem_cons_of_mem _ hd)) p2
      | none =>
        have mem : c.convo ∉ seen := by
          rw [hs]; intro m
          obtain ⟨k, hk', e⟩ := List.mem_map.mp m
          exact dedupPut_none.mp hd k hk' e
        simp only [mem, ite_false]
        rw [ih (kept ++ [c]) removed (c.convo :: seen) (by intro x; simp only [List.mem_cons, hs, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.not_mem_nil, or_false]; exact Or.comm) ?_ p2]
        · simp
        · intro k hk' d hd
          rcases List.mem_append.mp hk' with h' | h'
          · exact hk k h' d (List.mem_cons_of_mem _ hd)
          · simp only [List.mem_singleton] at h'; exact h' ▸ p1 d hd
  simpa [dedupConversation] using go cs [] [] [] (by simp) (by simp) h

/-- A missing score sorts last but counts as zero in dedup, so it displaces a
negatively scored post that was ranked above it. -/
theorem missing_score_takes_slot :
    let a : Cand := { id := 1, score := some (-1), ancestors := [9] }
    let b : Cand := { id := 2, ancestors := [9] }
    (sortDesc Cand.key [b, a]).map (·.id) = [1, 2] ∧
    (dedupConversation [a, b]).1.map (·.id) = [2] := by
  intro a b
  rw [sortDesc_eq_insert]
  decide +kernel

/-! ### Top 50 and carousel extras -/

theorem selectTopK_shape (q : PQuery) (cs : List Cand) :
    ∃ main extras, (selectTopK q cs).1 = main ++ extras ∧ main.length ≤ topK ∧
      main.Sublist (sortDesc Cand.key (cs.filter fun c => !isCarouselOnly q c)) ∧
      extras.length ≤ q.extras ∧ (q.carousel = false → extras = []) ∧
      (∀ e ∈ extras, e.carouselExtra = true ∧ ∃ d ∈ (selectTopK q cs).2,
        e = { d with carouselExtra := true }) := by
  refine ⟨_, _, rfl, List.length_take_le _ _, List.take_sublist _ _, ?_, ?_, ?_⟩
  · split
    · rw [List.length_map]; exact List.length_take_le _ _
    · simp
  · intro h; simp [h]
  · intro e he
    split at he
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      refine ⟨rfl, d, ?_, rfl⟩
      have := (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take hd)
      exact (List.mem_filter.mp (List.mem_filter.mp this).1).1
    · simp at he

/-- Selector accounting. Carousel extras are second copies: the originals stay in
`non_selected`, so the two outputs overlap by exactly the number of extras. -/
theorem selectTopK_accounting (q : PQuery) (cs : List Cand) :
    (((sortDesc Cand.key (cs.filter fun c => !isCarouselOnly q c)).take topK ++
      (selectTopK q cs).2).map (·.id)).Perm (cs.map (·.id)) := by
  simp only [selectTopK, takeTop]
  rw [← List.append_assoc, List.take_append_drop, List.map_append, List.map_map]
  have h1 := (sortDesc_perm Cand.key (cs.filter fun c => !isCarouselOnly q c)).map (·.id)
  have h2 := (filter_split_perm (isCarouselOnly q) cs).map (·.id)
  rw [List.map_append] at h2
  exact (h1.append_right _).trans (List.perm_append_comm.trans h2)

/-- With nonnegative scores no extra outscores a main-feed candidate. -/
theorem extras_score_lower (q : PQuery) (cs : List Cand)
    (h : ∀ c ∈ cs, isCarouselOnly q c = false → ∃ r, c.score = some r ∧ 0 ≤ r) :
    ∀ m ∈ (takeTop Cand.key topK (cs.filter fun c => !isCarouselOnly q c)).1,
    ∀ d ∈ (selectTopK q cs).2, d.score0 ≤ m.score0 := by
  intro m hm d hd
  have inq : ∀ x ∈ sortDesc Cand.key (cs.filter fun c => !isCarouselOnly q c),
      ∃ r, x.score = some r ∧ 0 ≤ r := by
    intro x hx
    have := List.mem_filter.mp ((sortDesc_perm _ _).mem_iff.mp hx)
    exact h x this.1 (by simpa using this.2)
  obtain ⟨r, hr, hr0⟩ := inq m (List.mem_of_mem_take hm)
  rcases List.mem_append.mp hd with hd | hd
  · have o := takeTop_optimal Cand.key topK _ m hm d hd
    obtain ⟨s, hs, _⟩ := inq d (List.mem_of_mem_drop hd)
    simpa [Cand.key, hr, hs, Sc.le, Cand.score0] using o
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    simpa [Cand.score0, hr] using hr0

theorem dedupLoop_append (a b kept removed : List Cand) :
    dedupLoop (a ++ b) kept removed =
      dedupLoop b (dedupLoop a kept removed).1 (dedupLoop a kept removed).2 := by
  induction a generalizing kept removed with
  | nil => rfl
  | cons c a ih => simp only [List.cons_append, dedupLoop]; split <;> exact ih _ _

theorem dedupLoop_subset (cs kept removed : List Cand) :
    ∀ x ∈ (dedupLoop cs kept removed).1, x ∈ kept ∨ x ∈ removed ∨ x ∈ cs := by
  intro x hx
  have := (dedupLoop_perm cs kept removed).mem_iff.mp (List.mem_append_left _ hx)
  simpa [or_assoc] using this

/-- Extras join before conversation dedup and leave after it. When none of them
outscores a main-feed post, the main feed comes out exactly as if they had never
been added. -/
theorem extras_never_displace (q : PQuery) (ht : q.takeFromFeed = false) (main extras : List Cand)
    (hm : ∀ m ∈ main, m.carouselExtra = false) (he : ∀ e ∈ extras, e.carouselExtra = true)
    (low : ∀ e ∈ extras, ∀ m ∈ main, e.score0 ≤ m.score0) :
    (videoCarouselFilter q (dedupConversation (main ++ extras)).1).1 = (dedupConversation main).1 := by
  have put : ∀ (e : Cand), e.carouselExtra = true → ∀ ks : List Cand,
      (∀ k ∈ ks, k.carouselExtra = false → e.score0 ≤ k.score0) → ∀ ks' r,
      dedupPut e ks = some (ks', r) →
      ks'.filter (fun c => !c.carouselExtra) = ks.filter fun c => !c.carouselExtra := by
    intro e hx ks
    induction ks with
    | nil => intro _ _ _ h; simp [dedupPut] at h
    | cons k ks ih =>
      intro hb ks' r h
      simp only [dedupPut] at h
      split at h
      · split at h
        · rename_i lt
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          have : k.carouselExtra = true := by
            cases hk : k.carouselExtra with
            | true => rfl
            | false => exact absurd lt (Rat.not_lt.mpr (hb k List.mem_cons_self hk))
          rw [← h.1]; simp [hx, this]
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
      · obtain ⟨⟨a, b⟩, hy, e'⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at e'
        rw [← e'.1, List.filter_cons, List.filter_cons,
          ih (fun k hk => hb k (List.mem_cons_of_mem _ hk)) a b hy]
  have loop : ∀ (es kept removed : List Cand), (∀ e ∈ es, e.carouselExtra = true) →
      (∀ k ∈ kept, k.carouselExtra = false → ∀ e ∈ es, e.score0 ≤ k.score0) →
      (dedupLoop es kept removed).1.filter (fun c => !c.carouselExtra) =
        kept.filter fun c => !c.carouselExtra := by
    intro es
    induction es with
    | nil => intros; rfl
    | cons e es ih =>
      intro kept removed hx hb
      have hxe := hx e List.mem_cons_self
      simp only [dedupLoop]
      split
      · rename_i ks' r h
        have p := put e hxe kept (fun k hk f => hb k hk f e List.mem_cons_self) ks' r h
        rw [ih _ _ (fun x hx' => hx x (List.mem_cons_of_mem _ hx')) ?_, p]
        intro k hk f x hx'
        have : k ∈ kept.filter fun c => !c.carouselExtra := by
          rw [← p]; exact List.mem_filter.mpr ⟨hk, by simp [f]⟩
        exact hb k (List.mem_filter.mp this).1 f x (List.mem_cons_of_mem _ hx')
      · rw [ih _ _ (fun x hx' => hx x (List.mem_cons_of_mem _ hx')) ?_]
        · simp [hxe]
        · intro k hk f x hx'
          rcases List.mem_append.mp hk with hk | hk
          · exact hb k hk f x (List.mem_cons_of_mem _ hx')
          · simp only [List.mem_singleton] at hk; simp [hk, hxe] at f
  have km : ∀ k ∈ (dedupConversation main).1, k ∈ main := by
    intro k hk; simpa using dedupLoop_subset main [] [] k hk
  simp only [videoCarouselFilter, ht, Bool.false_eq_true, ite_false]
  show ((dedupLoop (main ++ extras) [] []).1.filter _) = _
  rw [dedupLoop_append, loop extras (dedupLoop main [] []).1 _ he
    (fun k hk _ e he' => low e he' k (km k hk))]
  exact List.filter_eq_self.mpr fun k hk => by simp [hm k (km k hk)]

/-- Without the nonnegativity condition it can fail: a carousel-only video enters
with no score, counts as zero, evicts a post scored below zero from its
conversation, and is then removed itself. -/
theorem extra_can_erase_post :
    let q : PQuery := { carousel := true }
    let post : Cand := { id := 1, score := some (-1) }
    let video : Cand := {
      id := 2, sources := [.popularVideo], retweetOf := some 1
      hasVideo := some true, videoOpen := some 1 }
    let ids := fun cs => (videoCarouselFilter q (dedupConversation (selectTopK q cs).1).1).1.map (·.id)
    ids [post] = [1] ∧ ids [post, video] = [] := by
  simp only [selectTopK, takeTop, sortDesc_eq_insert, ranksBefore_eq_insert]
  decide +kernel

/-! ### The carousel -/

theorem takeDistinct_spec (q : PQuery) (feed vs kept : List Cand)
    (hl : kept.length ≤ carouselMax)
    (hp : kept.Pairwise fun a b => clash q a b = false)
    (hf : ∀ k ∈ kept, ∀ p ∈ feed, sharesMedia p k = false) :
    let r := takeDistinct q feed vs kept
    r.length ≤ carouselMax ∧ (r.Pairwise fun a b => clash q a b = false) ∧
    (∀ k ∈ r, ∀ p ∈ feed, sharesMedia p k = false) ∧ (∀ k ∈ r, k ∈ kept ∨ k ∈ vs) := by
  induction vs generalizing kept with
  | nil => exact ⟨hl, hp, hf, fun k h => Or.inl h⟩
  | cons v vs ih =>
    simp only [takeDistinct]
    split
    · exact ⟨hl, hp, hf, fun k h => Or.inl h⟩
    · split
      · obtain ⟨a, b, c, d⟩ := ih kept hl hp hf
        exact ⟨a, b, c, fun k h => (d k h).imp_right (List.mem_cons_of_mem _)⟩
      · rename_i ne nc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false] at nc
        obtain ⟨a, b, c, d⟩ := ih (kept ++ [v]) (by simp; omega)
          (by rw [List.pairwise_append]; exact ⟨hp, by simp, by simpa using nc.2⟩)
          (by
            intro k hk p hp'
            rcases List.mem_append.mp hk with hk | hk
            · exact hf k hk p hp'
            · simp only [List.mem_singleton] at hk; simpa [hk] using nc.1 p hp')
        refine ⟨a, b, c, fun k h => ?_⟩
        have := d k h
        simp only [List.mem_append, List.mem_cons] at this ⊢
        grind

/-- A carousel is absent or holds three to five videos, no two of which clash,
none of which repeats media from the posts above its pool. -/
theorem carousel_contract (q : PQuery) (cs : List Cand) :
    let vs := carouselOf q cs
    (vs = [] ∨ (3 ≤ vs.length ∧ vs.length ≤ 5)) ∧
    (vs.Pairwise fun a b => clash q a b = false) ∧
    ∀ v ∈ vs, v ∈ cs ∧ isCarouselVideo v = true ∧ v.aspect.any (· < 1) = true ∧
      allowedSource q v = true ∧ wasSeen q v = false ∧ carouselSafe q v = true ∧
      ∀ p ∈ (cs.filter fun c => !c.carouselExtra).take (poolStart q), sharesMedia p v = false := by
  intro vs
  simp only [vs, carouselOf, selectVideos]
  split
  · simp
  · rename_i h
    obtain ⟨a, b, c, d⟩ := takeDistinct_spec q
      ((cs.filter fun c => !c.carouselExtra).take (poolStart q)) (((((cs.filter fun c => !c.carouselExtra).drop
        (poolStart q) ++ cs.filter (·.carouselExtra)).filter fun c =>
        allowedSource q c && !wasSeen q c && carouselSafe q c).filter fun c =>
        isCarouselVideo c && c.aspect.any (· < 1)).mergeSort (ranksBefore q)) [] (by simp) (by simp) (by simp)
    refine ⟨Or.inr ⟨Nat.not_lt.mp h, a⟩, b, ?_⟩
    intro v hv
    have m := (d v hv).resolve_left (by simp)
    have m := (List.mergeSort_perm _ _).mem_iff.mp m
    obtain ⟨m, x⟩ := List.mem_filter.mp m
    obtain ⟨m, y⟩ := List.mem_filter.mp m
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at x y
    refine ⟨?_, x.1, x.2, y.1.1, y.1.2, y.2, c v hv⟩
    rcases List.mem_append.mp m with m | m
    · exact (List.mem_filter.mp (List.mem_of_mem_drop m)).1
    · exact (List.mem_filter.mp m).1

theorem sharesMedia_comm (a b : Cand) : sharesMedia a b = sharesMedia b a := by
  rw [Bool.eq_iff_iff]
  simp only [sharesMedia, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, Option.any_eq_true,
    beq_iff_eq]
  constructor <;> rintro (⟨i, h1, h2⟩ | ⟨x, h1, h2⟩)
  · exact Or.inl ⟨i, h2, h1⟩
  · exact Or.inr ⟨x, h2, h1⟩
  · exact Or.inl ⟨i, h2, h1⟩
  · exact Or.inr ⟨x, h2, h1⟩

/-- No video is shown both in the carousel and in the 35 posts under it, in
either pool mode. -/
theorem carousel_disjoint_from_feed (q : PQuery) (cs : List Cand) :
    ∀ v ∈ carouselOf q cs, ∀ p ∈ (videoCarouselFilter q cs).1.take resultSize,
      sharesMedia v p = false := by
  intro v hv p hp
  cases ht : q.takeFromFeed with
  | false =>
    rw [sharesMedia_comm]
    refine ((carousel_contract q cs).2.2 v hv).2.2.2.2.2.2 p ?_
    simpa [videoCarouselFilter, ht, poolStart] using hp
  | true =>
    have := List.mem_of_mem_take hp
    simp only [videoCarouselFilter, ht, ite_true] at this
    have := (List.mem_filter.mp this).2
    simp only [showsCarouselVideo, Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, not_or,
      Bool.not_eq_true] at this
    exact (this v hv).2

theorem videoCarouselFilter_perm (q : PQuery) (cs : List Cand) :
    ((videoCarouselFilter q cs).1 ++ (videoCarouselFilter q cs).2).Perm cs := by
  have h := filter_split_perm (·.carouselExtra) cs
  unfold videoCarouselFilter
  split
  · have g := filter_split_perm (fun p => !showsCarouselVideo (carouselOf q cs) p)
      (cs.filter fun c => !c.carouselExtra)
    simp only [Bool.not_not] at g
    simp only [show (fun c => showsCarouselVideo (carouselOf q cs) c) = showsCarouselVideo (carouselOf q cs) from rfl] at g
    classical
    rw [List.perm_iff_count] at h g ⊢
    intro a
    have x := h a; have y := g a
    simp only [List.count_append] at x y ⊢
    omega
  · exact List.perm_append_comm.trans h

/-! ### End to end -/

theorem phoenixPost_sublist : ∀ f ∈ phoenixPostFilters, ∀ q cs, ∀ c ∈ (f.run q cs).1, c ∈ cs := by
  intro f hf q cs c hc
  simp only [phoenixPostFilters, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact (List.mem_filter.mp hc).1
  · exact (List.mem_filter.mp hc).1
  · exact (List.mem_filter.mp hc).1
  · exact (dedupConversation_perm cs).mem_iff.mp (List.mem_append_left _ hc)
  · exact (videoCarouselFilter_perm q cs).mem_iff.mp (List.mem_append_left _ hc)

theorem phoenixPost_perm : ∀ f ∈ phoenixPostFilters, ∀ q cs, ((f.run q cs).1 ++ (f.run q cs).2).Perm cs := by
  intro f hf q cs
  simp only [phoenixPostFilters, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact filter_split_perm _ _
  · exact filter_split_perm _ _
  · exact filter_split_perm _ _
  · exact dedupConversation_perm cs
  · exact videoCarouselFilter_perm q cs

section
variable (qh : List (QueryHydrator PQuery)) (ss : List (Source PQuery Cand))
  (hs : List (Hydrator PQuery Cand)) (fs : List (Filter PQuery Cand))
  (sc : List (Scorer PQuery Cand)) (ph : List (Hydrator PQuery Cand))

/-- Unconditional facts about the response, for any retrieval results, model
outputs, hydration results and earlier filters. -/
theorem phoenix_output (q₀ : PQuery) :
    let p := phoenix qh ss hs fs sc ph
    let out := (p.execute q₀).selected
    out.length ≤ 35 ∧ (out.map Cand.convo).Nodup ∧
    (∀ c ∈ out, c.dropAction = false ∧ c.dropAncillary = false) ∧
    ((p.query q₀).excludeVideos = true → ∀ c ∈ out, c.ancestorVideo = false) ∧
    ((p.query q₀).carousel = true → ∀ c ∈ out, c.carouselExtra = false) := by
  intro p out
  let q := p.query q₀
  let inp := runHydrators ph q (select phoenixSelector q (runScorers sc q
    (runFilters fs q (runHydrators hs q (fetchAll ss q))).1)).1
  have e : out = (runFilters phoenixPostFilters q inp).1.take resultSize := rfl
  have sub : ∀ c ∈ out, c ∈ (runFilters phoenixPostFilters q inp).1 := by
    intro c hc; rw [e] at hc; exact List.mem_of_mem_take hc
  have use := fun f hf he P hP => runFilters_sound phoenixPostFilters q inp phoenixPost_sublist f hf he P hP
  refine ⟨by rw [e]; exact List.length_take_le _ _, ?_, ?_, ?_, ?_⟩
  · rw [e, List.map_take]
    refine (List.take_sublist _ _).nodup ?_
    -- the carousel filter only removes, so uniqueness survives it
    have : ∀ cs : List Cand, (cs.map Cand.convo).Nodup →
        ((videoCarouselFilter q cs).1.map Cand.convo).Nodup := by
      intro cs h
      unfold videoCarouselFilter
      split
      · exact ((List.filter_sublist.trans List.filter_sublist).map _).nodup h
      · exact (List.filter_sublist.map _).nodup h
    unfold runFilters phoenixPostFilters
    cases h1 : q.excludeVideos <;> cases h2 : q.carousel <;>
      simp only [Filter.pred, h1, h2, List.filter_cons, List.filter_nil, ite_true, Bool.false_eq_true,
        ite_false, List.foldl_cons, List.foldl_nil, filterStep] <;>
      first | exact this _ (one_per_convo _) | exact one_per_convo _
  · intro c hc
    exact ⟨use _ (by simp [phoenixPostFilters]; exact Or.inl rfl) rfl (·.dropAction = false)
        (by intro cs c h; simpa using (List.mem_filter.mp h).2) c (sub c hc),
      use (.pred (fun _ => true) (fun _ c => !c.dropAncillary)) (by simp [phoenixPostFilters]) rfl
        (·.dropAncillary = false)
        (by intro cs c h; simpa using (List.mem_filter.mp h).2) c (sub c hc)⟩
  · intro hx c hc
    exact use (.pred (·.excludeVideos) (fun _ c => !c.ancestorVideo)) (by simp [phoenixPostFilters]) hx
      (·.ancestorVideo = false) (by intro cs c h; simpa using (List.mem_filter.mp h).2) c (sub c hc)
  · intro hx c hc
    refine use { enable := (·.carousel), run := videoCarouselFilter } (by simp [phoenixPostFilters]) hx
      (·.carouselExtra = false) ?_ c (sub c hc)
    intro cs c h
    simp only [videoCarouselFilter] at h
    split at h
    · simpa using (List.mem_filter.mp (List.mem_filter.mp h).1).2
    · simpa using (List.mem_filter.mp h).2

end

/-! ## 4. Ads blending -/

/-- The `ScoredPost` fields that delivery code reads. `words` holds the ad keywords
the external tokenizer finds in the text. -/
structure Post where
  id : Nat
  author : Nat := 0
  rtId : Nat := 0
  rtUser : Nat := 0
  quotedUser : Nat := 0
  inReplyTo : Nat := 0
  ancestors : List Nat := []
  ancestorUsers : List Nat := []
  score : Rat := 0
  verdict : Verdict := .unspecified
  sfa : Option Rat := none
  dwell : Option Rat := none
  words : List Nat := []
  deriving DecidableEq

inductive Risk where
  | unknown | low | ias | medium | high
  deriving DecidableEq

structure Ad where
  id : Nat
  postId : Nat := 0
  author : Int := 0
  risk : Risk := .unknown
  handles : List Nat := []
  keywords : List Nat := []
  pos : Int := 0
  deriving DecidableEq

inductive Item where
  | post (p : Post)
  | ad (a : Ad)
  | wtf (id : Nat)
  | prompt (id : Nat)
  | push (p : Post)
  | frame (route : String) (occurrence : Nat)
  | survey (id : Nat)
  | carousel (videos : List Nat)
  deriving DecidableEq

inductive Why where
  | tooFewPosts | spacingCap | noEligible | truncated | served
  | lowRisk (post : Nat)
  | handle (post user : Nat)
  | keyword (post word : Nat)
  deriving DecidableEq, Repr

abbrev Drop := Ad × Why

def Item.post? : Item → Option Post | .post p => some p | _ => none
def Item.ad? : Item → Option Ad | .ad a => some a | _ => none
def postsOf (xs : List Item) : List Post := xs.filterMap Item.post?
def adsOf (xs : List Item) : List Ad := xs.filterMap Item.ad?

/-! ### `ads/util.rs` -/

def minPosts : Nat := 5

def Post.avoid (p : Post) : Bool := p.verdict == .medium || p.verdict == .high
def Ad.sensitive (a : Ad) : Bool := a.risk == .low || a.risk == .ias
def Ad.bsrHigh (a : Ad) : Bool := a.risk == .high

def lowRiskBlock (a : Ad) (ps : List Post) : Option Why :=
  if !a.sensitive then none
  else (ps.find? fun p => p.verdict == .low || (a.risk == .ias && !p.sfa.all (1 ≤ ·))).map
    fun p => .lowRisk p.id

def handleBlock (a : Ad) (ps : List Post) : Option Why :=
  ps.findSome? fun p =>
    (([p.author, p.rtUser, p.quotedUser] ++ p.ancestorUsers).find? fun i =>
      i != 0 && a.handles.contains i).map fun i => .handle p.id i

def keywordBlock (a : Ad) (ps : List Post) : Option Why :=
  ps.findSome? fun p => (a.keywords.find? p.words.contains).map fun k => .keyword p.id k

/-- All three adjacency rules, in the order the pairing blenders ask them. -/
def pairBlock (a : Ad) (ps : List Post) : Option Why :=
  (lowRiskBlock a ps).or ((handleBlock a ps).or (keywordBlock a ps))

def minGap : List Int → Option Nat
  | a :: b :: xs => match minGap (b :: xs) with
    | some m => some (if a < b then min (b - a).toNat m else m)
    | none => if a < b then some (b - a).toNat else none
  | _ => none

/-- `compute_spacing().requested`: the smallest positive gap between the first four
requested positions when it is at least three, else three. -/
def requested (ads : List Ad) : Nat :=
  match minGap (((ads.take 4).map (·.pos)).mergeSort fun a b => decide (a ≤ b)) with
  | some d => if 3 ≤ d then d else 3
  | none => 3

/-- `AdSpacing::min`. The default pair is `(3, 2)`, which `div_ceil` also gives. -/
def minSpacing (ads : List Ad) : Nat := (requested ads + 1) / 2

def isAd : Item → Bool | .ad _ => true | _ => false

/-- `truncate_recording_drops`, and the unrecorded copy the older blenders inline. -/
def finish (size : Nat) (xs : List Item) : List Item × List Drop :=
  let kept := xs.take size
  let cut := xs.drop size
  match kept.getLast? with
  | some (.ad a) => (kept.dropLast, (adsOf (cut ++ [.ad a])).map (·, .truncated))
  | _ => (kept, (adsOf cut).map (·, .truncated))

def plain (ps : List Post) : List Item := ps.map .post

def byScore (ps : List Post) : List Post := sortDesc (fun p => .fin p.score) ps

/-! ### `partition_organic`, `time_gap` and `multi_risk`

Safe posts are grouped; each group offers its first two posts to one ad. `Option`
cells are the Rust `Vec<Option<ScoredPost>>`, and an outer `none` is a failed
index or `unwrap`. -/

structure Triple where
  ad : Ad
  above : Post
  below : Post

abbrev Cells := List (Option Post)
def Cells.left (c : Cells) : List Post := c.filterMap id

def takePair (c : Cells) (i : Nat) : Option (Post × Post) :=
  match c[i]?, c[i+1]? with
  | some (some x), some (some y) => some (x, y)
  | _, _ => none

def Cells.clear (c : Cells) (i : Nat) : Cells := (c.set i none).set (i+1) none

def pairUp (g cap : Nat) : List Ad → Nat → Cells → Option (List Triple × Cells)
  | [], _, c => some ([], c)
  | a :: as, k, c =>
    if cap ≤ k then some ([], c)
    else match takePair c (k * g) with
      | none => none
      | some (x, y) =>
        if (pairBlock a [x, y]).isSome then pairUp g cap as k c
        else (pairUp g cap as (k+1) (c.clear (k * g))).map fun r => (⟨a, x, y⟩ :: r.1, r.2)

/-- The shared layout loop: `above, ad, below`, then this group's share of filler. -/
def weave (q start : Nat) : List Triple → Nat → List Post → List Item
  | [], _, _ => []
  | t :: ts, i, f =>
    let c := q + if start ≤ i then 1 else 0
    .post t.above :: .ad t.ad :: .post t.below :: (plain (f.take c) ++ weave q start ts (i+1) (f.drop c))

def layOut (ts : List Triple) (filler : List Post) : List Item :=
  weave (filler.length / ts.length) (ts.length - filler.length % ts.length) ts 0 filler

def safeBudget (ps : List Post) (ads : List Ad) : Nat :=
  min (min ads.length ((ps.length - 1) / requested ads)) ((ps.filter (!·.avoid)).length / 2)

def pairing (ps : List Post) (ads : List Ad) (assemble : List Triple → List Post → List Item) :
    Option (List Item) :=
  if ads = [] ∨ ps.length < minPosts then some (plain ps)
  else
    let cap := safeBudget ps ads
    if cap = 0 then some (plain ps)
    else
      let safe := ps.filter (!·.avoid)
      match pairUp (safe.length / cap) cap ads 0 (safe.map some) with
      | none => none
      | some (ts, cells) =>
        let rest := byScore (cells.left ++ ps.filter (·.avoid))
        some (if ts.isEmpty then plain rest else (finish resultSize (assemble ts rest)).1)

def partitionOrganic (ps : List Post) (ads : List Ad) : Option (List Item) := pairing ps ads layOut

structure TimeGap where
  t : Rat := 4
  lo : Rat := 1/2
  hi : Rat := 2
  minOrganic : Nat := 3

def TimeGap.dwell (c : TimeGap) (p : Post) : Rat :=
  let raw := match p.dwell with | some d => if 0 < d then d else c.t | none => c.t
  if raw < c.lo * c.t then c.lo * c.t else if c.hi * c.t < raw then c.hi * c.t else raw

/-- The inner `while`: posts taken, and what remains, or `none` once filler runs out. -/
def fillGap (c : TimeGap) : Rat → Nat → List Post → List Post × Option (List Post)
  | need, o, f =>
    if 0 < need ∨ (0 < c.minOrganic ∧ o + 1 < c.minOrganic) then
      match f with
      | [] => ([], none)
      | p :: f => let r := fillGap c (need - c.dwell p) (o + 1) f; (p :: r.1, r.2)
    else ([], some f)

def Triple.posts (t : Triple) : List Post := [t.above, t.below]

def timeLoop (c : TimeGap) (need : Rat) : List Triple → Post → List Post → List Item
  | [], _, f => plain f
  | t :: ts, prev, f =>
    match fillGap c (need - c.dwell prev - c.dwell t.above) 1 f with
    | (took, none) => plain (took ++ (t :: ts).flatMap Triple.posts)
    | (took, some f) =>
      plain took ++ .post t.above :: .ad t.ad :: .post t.below :: timeLoop c need ts t.below f

def timeAssemble (c : TimeGap) (need : Rat) : List Triple → List Post → List Item
  | [], f => plain f
  | t :: ts, f => .post t.above :: .ad t.ad :: .post t.below :: timeLoop c need ts t.below f

def timeGap (c : TimeGap) (ps : List Post) (ads : List Ad) : Option (List Item) :=
  pairing ps ads (timeAssemble c (c.t * requested ads))

/-- State of `multi_risk`: safe cells, medium cells, next safe group, next medium pair. -/
structure Multi where
  safe : Cells
  medium : Cells
  s : Nat := 0
  m : Nat := 0
  placed : List Triple := []
  drops : List Drop := []

def Multi.drop (st : Multi) (a : Ad) (w : Why) : Multi := { st with drops := st.drops ++ [(a, w)] }

/-- One ad against the next safe group. -/
def Multi.trySafe (g budget : Nat) (st : Multi) (a : Ad) : Option Multi :=
  if budget ≤ st.s ∨ g = 0 then some (st.drop a .noEligible)
  else match takePair st.safe (st.s * g) with
    | none => none
    | some (x, y) => match pairBlock a [x, y] with
      | some w => some (st.drop a w)
      | none => some { st with
          safe := st.safe.clear (st.s * g), s := st.s + 1, placed := st.placed ++ [⟨a, x, y⟩] }

def Multi.step (cap g budget pairs : Nat) (st : Multi) (a : Ad) : Option Multi :=
  if cap ≤ st.placed.length then some (st.drop a .spacingCap)
  else if a.bsrHigh ∧ st.m < pairs then
    match takePair st.medium (st.m * 2) with
    | none => none
    | some (x, y) => match (handleBlock a [x, y]).or (keywordBlock a [x, y]) with
      | none => some { st with
          medium := st.medium.clear (st.m * 2), m := st.m + 1, placed := st.placed ++ [⟨a, x, y⟩] }
      | some w => if budget ≤ st.s ∨ g = 0 then some (st.drop a w) else st.trySafe g budget a
  else st.trySafe g budget a

def multiRisk (ps : List Post) (ads : List Ad) : Option (List Item × List Drop) :=
  if ads = [] ∨ ps.length < minPosts then some (plain ps, ads.map (·, .tooFewPosts))
  else
    let cap := (ps.length - 1) / requested ads
    let safe := ps.filter (!·.avoid)
    let medium := ps.filter (·.verdict == .medium)
    let budget := safeBudget ps ads
    if budget = 0 ∧ ¬ (ads.any Ad.bsrHigh ∧ 0 < medium.length / 2 ∧ 0 < cap) then
      some (plain ps, ads.map (·, if cap = 0 then .spacingCap else .noEligible))
    else
      let start : Multi := { safe := safe.map some, medium := medium.map some }
      match ads.foldlM (Multi.step cap (safe.length / budget) budget (medium.length / 2)) start with
      | none => none
      | some st =>
        let rest := byScore (st.safe.left ++ st.medium.left ++ ps.filter (·.verdict == .high))
        if st.placed.isEmpty then some (plain rest, st.drops)
        else let r := finish resultSize (layOut st.placed rest); some (r.1, st.drops ++ r.2)

/-! ### `safe_gap` -/

/-- Indices `g` with an acceptable post on both sides. -/
def safeGaps (ps : List Post) : List Nat :=
  (List.range' 1 (ps.length - 1)).filter fun g =>
    ps[g-1]?.all (!·.avoid) && ps[g]?.all (!·.avoid)

def bestGap (gaps : List Nat) (ideal least : Nat) : Option (Nat × Nat) :=
  let skip := (gaps.takeWhile (· < least)).length
  let cs := gaps.drop skip
  let k := (cs.takeWhile (· < ideal)).length
  let pick := if cs.length ≤ k then cs.length - 1
    else if k = 0 then 0
    else if ideal - cs.getD (k-1) 0 ≤ cs.getD k 0 - ideal then k - 1 else k
  cs[pick]?.map fun g => (skip + pick, g)

def assignGaps (requested least : Nat) : Nat → List Nat → Nat → Option Nat → List Nat
  | 0, _, _, _ => []
  | n+1, gaps, prev, last =>
    let ideal := match last with | none => prev | some _ => prev + requested
    let low := match last with | none => 1 | some l => max (prev + least) (l + 2)
    match bestGap gaps ideal low with
    | none => []
    | some (off, g) => g :: assignGaps requested least n (gaps.drop (off + 1)) ideal (some g)

def interleave : List Post → Nat → List Nat → List Ad → List Item
  | [], _, _, _ => []
  | p :: ps, i, g :: gs, a :: as =>
    if g = i then .ad a :: .post p :: interleave ps (i+1) gs as
    else .post p :: interleave ps (i+1) (g :: gs) (a :: as)
  | p :: ps, i, gs, as => .post p :: interleave ps (i+1) gs as

def safeGap (ps : List Post) (ads : List Ad) : List Item :=
  if ads = [] ∨ ps.length < minPosts then plain ps
  else
    let first := ((ads.head?.map Ad.pos).getD 0).toNat
    let at' := assignGaps (requested ads) (minSpacing ads) ads.length (safeGaps ps) first none
    (finish resultSize (interleave ps 0 at' ads)).1

/-! ### The Following blender -/

def sameUnit (a b : Post) : Bool :=
  a.ancestors.contains b.id || b.ancestors.contains a.id || a.ancestors.any b.ancestors.contains

def units : List Post → List (List Post)
  | [] => []
  | p :: ps => match ps, units ps with
    | q :: _, u :: us => if sameUnit p q then (p :: u) :: us else [p] :: u :: us
    | _, _ => [[p]]

/-- Unlike the For You blenders, an unset verdict counts as risky here. -/
def Post.risky (p : Post) : Bool := !(p.verdict == .safe || p.verdict == .low)

def groupBlock (a : Ad) (ps : List Post) : Option Why :=
  (ps.findSome? fun p => handleBlock a [p]).or
    ((ps.findSome? fun p => keywordBlock a [p]).or (ps.findSome? fun p => lowRiskBlock a [p]))

abbrev Pool := List (Ad × Option Why)

def placeFirst (ps : List Post) : Pool → Option Ad × Pool
  | [] => (none, [])
  | (a, _) :: pool => match groupBlock a ps with
    | none => (some a, pool)
    | some b => let r := placeFirst ps pool; (r.1, (a, some b) :: r.2)

structure Follow where
  rows : List (List Post × Option Ad)
  pool : Pool
  medium : Nat

def followLoop (spacing : Nat) : List (List Post) → Nat → Pool → Nat → Follow
  | [], _, pool, m => ⟨[], pool, m⟩
  | [u], _, pool, m => ⟨[(u, none)], pool, m⟩
  | u :: v :: us, gap, pool, m =>
    let keep := fun (r : Follow) (a : Option Ad) => { r with rows := (u, a) :: r.rows }
    if spacing ≤ gap + 1 ∧ pool ≠ [] then
      if u.any Post.risky || v.any Post.risky then
        keep (followLoop spacing (v :: us) (gap + 1) pool (m + 1)) none
      else match placeFirst (u ++ v) pool with
        | (some a, pool) => keep (followLoop spacing (v :: us) 0 pool m) (some a)
        | (none, pool) => keep (followLoop spacing (v :: us) (gap + 1) pool m) none
    else keep (followLoop spacing (v :: us) (gap + 1) pool m) none

def rowItems (r : List Post × Option Ad) : List Item := plain r.1 ++ (r.2.map Item.ad).toList

def following (least size : Nat) (ps : List Post) (ads : List Ad) : List Item × List Drop :=
  if ads = [] ∨ (units ps).length < least then (plain ps, ads.map (·, .tooFewPosts))
  else
    let s := requested ads
    let first := min (max (((ads.head?.map Ad.pos).getD 1).toNat) 1) s
    let r := followLoop s (units ps) (s - first) (ads.map (·, none)) 0
    let f := finish size (r.rows.flatMap rowItems)
    (f.1, (r.pool.map fun x => (x.1, x.2.getD (if 0 < r.medium then .noEligible else .spacingCap))) ++ f.2)

/-! ### `neighbours.rs` and the default `slot_spread` blender -/

/-- `NeighbourChecker::fit`. `none` is `Compatible`; the risk case names no block. -/
inductive Fit where
  | ok | risk | blocked (w : Why)

def fit (a : Ad) (p : Post) : Fit :=
  if p.verdict == .high || (p.verdict == .medium && !a.bsrHigh) then .risk
  else match pairBlock a [p] with | some w => .blocked w | none => .ok

def compatible (a : Ad) (p : Post) : Bool := match fit a p with | .ok => true | _ => false

/-- `UserAdLoad` after `for_page`. `kept` and `keep` stand for the hashed rounding of
the keep rate; the default load keeps everything and starts at slot 0. -/
structure Load where
  spacing : Option Nat := none
  even : Bool := false
  first : Nat := 0
  kept : Nat → Nat := id
  keep : Nat → Bool := fun _ => true

def pageCapacity (spacing posts size : Nat) : Nat :=
  if posts < 2 ∨ size < 3 ∨ spacing = 0 then 0
  else min ((posts - 2) / spacing + 1) ((size - 2 + spacing) / (spacing + 1))

def Post.isSafe (p : Post) : Bool := p.verdict == .safe || p.verdict == .unspecified

def safeSlots (ps : List Post) (ads : List Ad) : Nat :=
  let s := ps.countP Post.isSafe
  let l := ps.countP (·.verdict == .low)
  min ((s + l) / 2) (s / 2 + ads.countP (!·.sensitive)) +
    min (ads.countP Ad.bsrHigh) (ps.countP (·.verdict == .medium) / 2)

def slotsFrom (step late : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, k, i => i :: slotsFrom step late n (k+1) (i + step + if late ≤ k then 1 else 0)

/-- `spread_slots`: the index of the post above each ad. -/
def spreadSlots (slots spacing shown start : Nat) : List Nat :=
  if shown < start + 2 then []
  else
    let room := shown - start - 2
    let slots := min slots (room / 3 + 1)
    let spacing := if slots ≤ 1 then spacing else max (min spacing (room / (slots - 1))) 3
    let surplus := room - (slots - 1) * spacing
    slotsFrom (spacing + surplus / slots) (slots - surplus % slots) slots 0 start

/-- Distance order of `nearest`: the index itself, then one lower, one higher, ... -/
def nearby (i len : Nat) : List Nat :=
  i :: (List.range' 1 (len - 1)).flatMap fun d =>
    (if d ≤ i then [i - d] else []) ++ (if i + d < len then [i + d] else [])

structure Assign where
  organic : List Nat
  used : List Nat := []
  safeFree : Nat
  lowFree : Nat
  placed : List Nat := []
  drops : List Drop := []

def fits (ps : List Post) (organic : List Nat) (a : Ad) (i : Nat) : Bool :=
  (organic[i]?.bind (ps[·]?)).any (compatible a)

def isLowAt (ps : List Post) (organic : List Nat) (i : Nat) : Bool :=
  (organic[i]?.bind (ps[·]?)).any (·.verdict == .low)

def pick (ps : List Post) (st : Assign) (a : Ad) (index : Nat) (exclude : List Nat)
    (preferLow : Bool) : Option Nat :=
  let usable := fun low i => !st.used.contains i && !exclude.contains i &&
    (!low || isLowAt ps st.organic i) && fits ps st.organic a i
  let near := nearby index st.organic.length
  if preferLow then (near.find? (usable true)).or (near.find? (usable false))
  else near.find? (usable false)

def Assign.free (ps : List Post) (st : Assign) : List Post :=
  (st.organic.zipIdx.filter fun x => !st.used.contains x.2).filterMap fun x => ps[x.1]?

/-- `unplaceable_drop`: the first low-risk block, else handle, else keyword. -/
def unplaceable (a : Ad) (ps : List Post) : Why :=
  let fs := ps.map (fit a)
  let ok := fs.countP fun f => match f with | .risk => false | _ => true
  let ws := fs.filterMap fun f => match f with | .blocked w => some w | _ => none
  let first := (ws.find? fun w => match w with | .lowRisk _ => true | _ => false).or
    ((ws.find? fun w => match w with | .handle _ _ => true | _ => false).or
      (ws.find? fun w => match w with | .keyword _ _ => true | _ => false))
  if 2 ≤ ok then first.getD .noEligible else .noEligible

def shortage (ps : List Post) (st : Assign) : Why :=
  match (st.free ps).find? (·.verdict == .low) with
  | some p => .lowRisk p.id
  | none => .noEligible

def Assign.drop (st : Assign) (a : Ad) (w : Why) : Assign := { st with drops := st.drops ++ [(a, w)] }

/-- The body of the `assign` loop for ad number `j`; `later` is how many sensitive
ads follow it. -/
def assignStep (ps : List Post) (slots : List Nat) (overflow : Why) (st : Assign) (j : Nat) (a : Ad)
    (later : Nat) : Assign :=
  match slots[st.placed.length]? with
  | none => st.drop a overflow
  | some above =>
    if !a.bsrHigh ∧ st.safeFree + st.lowFree < 2 then st.drop a .noEligible
    else if a.sensitive ∧ st.safeFree < 2 then st.drop a (shortage ps st)
    else
      let below := above + 1
      let left := slots.length - st.placed.length - 1
      let preferLow := !a.sensitive && decide (0 < st.lowFree) &&
        decide (st.safeFree / 2 < min left later)
      match pick ps st a above [below] preferLow with
      | none => st.drop a (unplaceable a (st.free ps))
      | some first => match pick ps st a below [above, first] preferLow with
        | none => st.drop a (unplaceable a (st.free ps))
        | some second =>
          let organic := swap (swap st.organic above first) below second
          let two := [above, below].filterMap fun i => organic[i]?.bind (ps[·]?)
          { st with
            organic, used := st.used ++ [above, below]
            safeFree := st.safeFree - two.countP Post.isSafe
            lowFree := st.lowFree - two.countP (·.verdict == .low)
            placed := st.placed ++ [j] }

def assignLoop (ps : List Post) (slots : List Nat) (overflow : Why) : List Ad → Nat → Assign → Assign
  | [], _, st => st
  | a :: as, j, st => assignLoop ps slots overflow as (j+1)
      (assignStep ps slots overflow st j a (as.countP Ad.sensitive))

/-- `assemble`: lay posts out in `order`, each ad before its index. Cells are taken,
so no plan can repeat a post or an ad. -/
def adAt (plan : List (Nat × Nat)) (i : Nat) : Option Nat :=
  (plan.reverse.find? (·.1 == i)).map Prod.snd

def takeCell {α} (c : List (Option α)) (i : Nat) : Option α × List (Option α) :=
  ((c[i]?).join, c.set i none)

def cutLate (len : Nat) : List (Nat × Nat) → List (Option Ad) → List Drop × List (Option Ad)
  | [], c => ([], c)
  | (i, a) :: plan, c => if i < len then cutLate len plan c else
      let t := takeCell c a
      let r := cutLate len plan t.2
      ((t.1.map (·, Why.truncated)).toList ++ r.1, r.2)

def layPlan (plan : List (Nat × Nat)) : List Nat → Nat → List (Option Post) → List (Option Ad) → List Item
  | [], _, _, _ => []
  | p :: order, i, ps, as =>
    let t := match adAt plan i with | some a => takeCell as a | none => (none, as)
    let u := takeCell ps p
    (t.1.map Item.ad).toList ++ (u.1.map Item.post).toList ++ layPlan plan order (i+1) u.2 t.2

def assemble (ps : List Post) (ads : List Ad) (order : List Nat) (plan : List (Nat × Nat)) (size : Nat) :
    List Item × List Drop :=
  let c := cutLate order.length plan (ads.map some)
  let f := finish size (layPlan plan order 0 (ps.map some) c.2)
  (f.1, c.1 ++ f.2)

def Load.slots (l : Load) (count spacing shown : Nat) : List Nat :=
  if l.even then
    let kept := min (l.kept count) count
    if kept = 0 then [] else spreadSlots kept spacing shown l.first
  else ((spreadSlots count spacing shown l.first).zipIdx.filter fun x => l.keep x.2).map Prod.fst

def slotSpread (load : Load) (ps : List Post) (ads : List Ad) : List Item × List Drop :=
  if ads = [] ∨ ps.length < minPosts then (plain ps, ads.map (·, .tooFewPosts))
  else
    let spacing := load.spacing.getD (requested ads)
    let cap := min (pageCapacity spacing ps.length resultSize) ads.length
    let count := min cap (safeSlots ps ads)
    if count = 0 then (plain ps, ads.map (·, if cap = 0 then .spacingCap else .noEligible))
    else
      let slots := load.slots count spacing (min ps.length (resultSize - count))
      let overflow := if cap ≤ count ∨ slots.length < count then Why.spacingCap else .noEligible
      let st := assignLoop ps slots overflow ads 0
        { organic := List.range ps.length, safeFree := ps.countP Post.isSafe
          lowFree := ps.countP (·.verdict == .low) }
      if st.placed.isEmpty then (plain ps, st.drops)
      else
        let r := assemble ps ads st.organic (st.placed.zipIdx.map fun x => (slots.getD x.2 0 + 1, x.1)) resultSize
        (r.1, st.drops ++ r.2)

/-! ## 5. Feed selectors, module insertion and feed filters -/

inductive Blender where
  | slotSpread (load : Load)
  | partitionOrganic
  | multiRisk
  | safeGap
  | timeGap (c : TimeGap)
  /-- Any other source of an assembly plan, such as the `least_movement` search:
  either no plan (posts returned as they came) or an order and ad positions. -/
  | planned (plan : List Post → List Ad → Option (List Nat × List (Nat × Nat)) × List Drop)

/-- `none` is a panic. -/
def Blender.run (b : Blender) (ps : List Post) (ads : List Ad) : Option (List Item × List Drop) :=
  match b with
  | .slotSpread l => some (Delivery.slotSpread l ps ads)
  | .partitionOrganic => (Delivery.partitionOrganic ps ads).map (·, [])
  | .multiRisk => Delivery.multiRisk ps ads
  | .safeGap => some (Delivery.safeGap ps ads, [])
  | .timeGap c => (Delivery.timeGap c ps ads).map (·, [])
  | .planned f => match f ps ads with
    | (none, ds) => some (plain ps, ds)
    | (some (order, plan), ds) =>
      let r := assemble ps ads order plan resultSize; some (r.1, ds ++ r.2)

/-! ### Frames -/

inductive Place where
  | pinned (rank : Nat) | at (slot : Nat) | every (first step : Nat)

/-- `frames/catalog.rs`: the published route table. -/
def placement (route : String) : Option Place :=
  if route = "/grokbot/black_friday" ∨ route = "/grokbot/suggested_tasks" then some (.at 3)
  else if route = "/cards/soccer/timelineCarousel" ∨ route = "/cards/nfl/timeline/pinned" ∨
    route = "/cards/mlb/timelineCarousel" then some (.pinned 0)
  else if route = "/cards/nfl/timeline/card" then some (.every 7 7)
  else none

def Place.slots (len : Nat) : Place → List Nat
  | .pinned _ => []
  | .at s => if s ≤ len then [s] else []
  | .every first step =>
    if step = 0 ∨ len < first then [] else (List.range ((len - first) / step + 1)).map (first + · * step)

/-- The catalog's non-pinned routes in `BTreeMap` (byte) order. -/
def slottedRoutes : List String :=
  ["/cards/nfl/timeline/card", "/grokbot/black_friday", "/grokbot/suggested_tasks"]

def maxFrames : Nat := 8

abbrev Frame := String × Nat

def planFrames (fs : List Frame) (len : Nat) : List (Nat × Frame) :=
  let fs := fs.eraseDups
  let pinned := (fs.filterMap fun f => match placement f.1 with
    | some (.pinned r) => some (r, f) | _ => none).mergeSort fun a b => decide (a.1 ≤ b.1)
  let slotted := slottedRoutes.flatMap fun route => match placement route with
    | some p => (p.slots len).zip
        ((fs.filter (·.1 == route)).mergeSort fun a b => decide (a.2 ≤ b.2))
    | none => []
  ((pinned.map fun (x : Nat × Frame) => (0, x.2)) ++ slotted).mergeSort (fun a b =>
    decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.2 ≤ b.2.2))) |>.take maxFrames

def insertPlanned : List (Nat × Frame) → Nat → Nat → List Item → List Item
  | [], _, _, xs => xs
  | (slot, f) :: ps, done, next, xs =>
    let i := min (max (slot + done) next) xs.length
    insertPlanned ps (done + 1) (i + 1) (xs.insertIdx i (.frame f.1 f.2))

/-! ### `BlenderSelector` -/

def insertPrompts : List Nat → Nat → List Item → List Item
  | [], _, xs => xs
  | p :: ps, i, xs => insertPrompts ps (i+1) (xs.insertIdx i (.prompt p))

/-- Insert before index `position - 1`, or at the end of a shorter feed. -/
def insertAt (position : Nat) (m : Option Item) (xs : List Item) : List Item :=
  match m with
  | none => xs
  | some m => xs.insertIdx (min (position - 1) xs.length) m

structure Modules where
  prompts : List Nat := []
  wtf : List Nat := []
  carousel : Option (List Nat) := none
  push : Option Post := none
  frames : List Frame := []
  survey : Option Nat := none

/-- `partition_feed_items`: first Who To Follow wins later; other single modules are
overwritten, so the last one wins. -/
def modulesOf (xs : List Item) : Modules where
  prompts := xs.filterMap fun | .prompt i => some i | _ => none
  wtf := xs.filterMap fun | .wtf i => some i | _ => none
  carousel := (xs.filterMap fun | .carousel v => some v | _ => none).getLast?
  push := (xs.filterMap fun | .push p => some p | _ => none).getLast?
  frames := xs.filterMap fun | .frame r o => some (r, o) | _ => none
  survey := (xs.filterMap fun | .survey i => some i | _ => none).getLast?

/-- `insert_frames`, which skips planning when no frame arrived. -/
def insertFrames (fs : List Frame) (xs : List Item) : List Item :=
  insertPlanned (planFrames fs xs.length) 0 0 xs

def addModules (carouselPosition : Nat) (m : Modules) (xs : List Item) : List Item :=
  let xs := insertPrompts m.prompts 0 xs
  let xs := insertAt 6 (m.wtf.head?.map .wtf) xs
  let xs := insertAt carouselPosition (if m.wtf.isEmpty then m.carousel.map .carousel else none) xs
  let xs := insertAt 1 (m.push.map .push) xs
  let xs := insertFrames m.frames xs
  insertAt 12 (m.survey.map .survey) xs

/-- `build_non_selected`: how many posts vanished, and the ads not matched by
impression id. -/
def unmatchedAds : List Item → List Ad → List Ad
  | [], ads => ads
  | .ad a :: xs, ads => unmatchedAds xs (ads.eraseP (·.id == a.id))
  | _ :: xs, ads => unmatchedAds xs ads

structure FeedQuery where
  blender : Blender := .slotSpread {}
  adsOnly : Bool := false
  carouselPosition : Nat := 6
  followingMinPosts : Nat := 2
  dropSameAuthorAds : Bool := true
  pushId : Option Nat := none
  served : List Nat := []
  avoidServed : Bool := false

structure Selected where
  items : List Item
  lostPosts : Nat
  lostAds : List Ad
  drops : List Drop := []

def selectAdsOnly (xs : List Item) : Selected :=
  { items := (adsOf xs).map .ad, lostPosts := (postsOf xs).length, lostAds := [] }

def forYouSelect (q : FeedQuery) (xs : List Item) : Option Selected :=
  if q.adsOnly then some (selectAdsOnly xs)
  else (q.blender.run (postsOf xs) (adsOf xs)).map fun r =>
    let out := addModules q.carouselPosition (modulesOf xs) r.1
    { items := out, lostPosts := (postsOf xs).length - (postsOf out).length
      lostAds := unmatchedAds out (adsOf xs), drops := r.2 }

def followingAdLimit : Nat := 110

def followingSelect (q : FeedQuery) (xs : List Item) : Selected :=
  if q.adsOnly then selectAdsOnly xs
  else
    let r := following q.followingMinPosts followingAdLimit (postsOf xs) (adsOf xs)
    let m := modulesOf xs
    let out := insertPrompts m.prompts 0 r.1
    let out := if 10 < (postsOf xs).length then insertAt 6 (m.wtf.head?.map .wtf) out else out
    { items := out, lostPosts := (postsOf xs).length - (postsOf out).length
      lostAds := unmatchedAds out (adsOf xs), drops := r.2 }

/-! ### Feed filters -/

def organicAuthors (xs : List Item) : List Nat :=
  ((postsOf xs).flatMap fun p => p.author :: p.rtUser :: p.ancestorUsers).filter (0 < ·)

def sameAuthorKeep (authors : List Nat) : Item → Bool
  | .ad a => !(decide (0 ≤ a.author) && authors.contains a.author.toNat)
  | _ => true

def split {C} (keep : C → Bool) (xs : List C) : List C × List C := (xs.filter keep, xs.filter (!keep ·))

def sameAuthorFilter (xs : List Item) : List Item × List Item :=
  split (sameAuthorKeep (organicAuthors xs)) xs

def pushKeep (id : Nat) : Item → Bool
  | .post p => p.id != id && p.rtId != id
  | _ => true

def Post.isReply (p : Post) : Bool := p.inReplyTo != 0 && !p.ancestors.isEmpty
def Post.root (p : Post) : Nat := (listMin p.ancestors).getD 0

/-- `select_conversation_modules`: keep the newest reply of each conversation and
drop what its module will already show. -/
def focals (ps : List Post) : List Nat :=
  let rs := ps.filter Post.isReply
  rs.map fun p => ((rs.filter (·.root == p.root)).map (·.id)).foldl max p.id

def absorbed (ps : List Post) : List Nat :=
  let rs := ps.filter Post.isReply
  let fs := focals ps
  ((rs.map (·.id)).filter fun i => !fs.contains i) ++
    fs.flatMap fun f => (((rs.filter (·.id == f)).getLast?.map (·.ancestors)).getD []).filter
      fun i => !fs.contains i

def moduleKeep (ps : List Post) (p : Post) : Bool :=
  (focals ps).contains p.id || !((absorbed ps).contains p.id ||
    ps.any fun r => r.id == p.id && r.rtId != 0 &&
      ((absorbed ps).contains r.rtId || (focals ps).contains r.rtId))

def conversationFilter (xs : List Item) : List Item × List Item :=
  split (fun | .post p => moduleKeep (postsOf xs) p | _ => true) xs

/-! ### `AdAdjacentServedFilter` -/

def servedPost (served : List Nat) : Option Item → Bool
  | some (.post p) => served.contains p.id
  | _ => false

def adAtIdx (xs : List Item) (i : Nat) : Option Ad := xs[i]?.bind Item.ad?

/-- First ad with a served neighbour; `true` means the one above. -/
def firstServed (served : List Nat) (xs : List Item) : Option (Nat × Bool) :=
  (List.range xs.length).findSome? fun i =>
    if (adAtIdx xs i).isNone then none
    else if 0 < i && servedPost served xs[i-1]? then some (i, true)
    else if servedPost served xs[i+1]? then some (i, false)
    else none

def nextToAd (xs : List Item) (i : Nat) : Bool :=
  (0 < i && (adAtIdx xs (i-1)).isSome) || (adAtIdx xs (i+1)).isSome

def eligible (served : List Nat) (a : Ad) (p : Post) : Bool :=
  !served.contains p.id && !p.avoid && (lowRiskBlock a [p]).isNone && (handleBlock a [p]).isNone &&
    (keywordBlock a [p]).isNone

def swapIn (served : List Nat) (xs : List Item) (i : Nat) (above : Bool) : Option Nat :=
  (adAtIdx xs i).bind fun a =>
    let left := (List.range (i - 1)).reverse
    let right := List.range' (i + 2) (xs.length - (i + 2))
    (if above then left ++ right else right ++ left).find? fun c =>
      !nextToAd xs c && match xs[c]? with | some (.post p) => eligible served a p | _ => false

def moveBeside (xs : List Item) (i : Nat) (above : Bool) (c : Nat) : List Item :=
  match xs[c]? with
  | none => xs
  | some x =>
    let j := match decide (c < i), above with
      | true, true => i - 1 | true, false => i | false, true => i | false, false => i + 1
    (xs.eraseIdx c).insertIdx j x

/-- One pass of the `while let`: move a clean post in, or drop the ad. -/
def servedStep (served : List Nat) (xs : List Item) : Option (List Item × Option Item) :=
  (firstServed served xs).map fun (i, above) => match swapIn served xs i above with
    | some c => (moveBeside xs i above c, none)
    | none => (xs.eraseIdx i, xs[i]?)

def servedLoop (served : List Nat) : Nat → List Item → List Item → List Item × List Item
  | 0, xs, out => (xs, out)
  | n+1, xs, out => match servedStep served xs with
    | none => (xs, out)
    | some (ys, d) => servedLoop served n ys (out ++ d.toList)

def servedFuel (xs : List Item) : Nat := 4 * xs.length

def adjacentServed (served : List Nat) (xs : List Item) : List Item × List Item :=
  if served = [] then (xs, [])
  else
    let r := servedLoop served (servedFuel xs) xs []
    if r.2 = [] then r
    else
      let tail := (r.1.reverse.takeWhile isAd)
      let body := (r.1.reverse.dropWhile isAd).reverse
      (body.dropWhile isAd, r.2 ++ tail ++ body.takeWhile isAd)

/-! ## 6. Response cursors and Following pagination -/

inductive CursorKind where
  | top | bottom | gap
  deriving DecidableEq

structure Cursor where
  sort : Int
  id : Option Int := none
  kind : Option CursorKind := none
  boundary : Option Int := none
  deriving DecidableEq

/-- `initial_sort_index`; `now` is the clock, as a snowflake id. -/
def firstSort (now : Int) : Option Cursor → Int
  | none => now
  | some c => if c.kind = some .top then now else c.sort

def entrySorts (n : Nat) (first : Int) : List Int := (List.range n).map fun (i : Nat) => first - (i : Int)

/-- Sort indices of the top and bottom cursor entries around `n` entries. -/
def cursorSorts (n : Nat) (first : Int) : Int × Int :=
  (first + 1, if n = 0 then first else first - n)

def positive (i : Option Int) : Option Int := i.filter (0 < ·)

/-- `build_cursors` for the ranked feeds. -/
def rankedCursors (n : Nat) (first : Int) (top bottom : Option Int) : Cursor × Cursor :=
  let s := cursorSorts n first
  ({ sort := s.1 + 10000, id := top.or (some 0), kind := some .top },
   { sort := s.2 - 2, id := bottom.or (some 0), kind := some .bottom })

structure PageMeta where
  truncated : Bool := false
  bottomId : Option Int := none

def wantsGap (req : Option Cursor) (hasPost : Bool) (m : PageMeta) : Bool :=
  match req.bind (·.kind) with
  | some .top | some .gap => m.truncated && hasPost
  | _ => false

/-- `build_cursors` for Following. -/
def followingCursors (n : Nat) (first : Int) (top bottom : Option Int) (req : Option Cursor)
    (hasPost : Bool) (m : PageMeta) : Cursor × Cursor :=
  let s := cursorSorts n first
  let inbound := req.bind fun c => positive c.id
  let bottomId := m.bottomId.or bottom
  let edge := (req.bind fun c => positive c.boundary).or inbound
  ({ sort := s.1 + 10000, id := top.or inbound, kind := some .top },
   if wantsGap req hasPost m then
     { sort := s.2 - 2, id := bottomId.or edge, kind := some .gap, boundary := edge }
   else { sort := s.2 - 2, id := bottomId.or inbound, kind := some .bottom })

/-- The page Night Owl is asked for. -/
inductive Ask where
  | newest
  | since (id : Int) (below : Option Int)
  | before (id : Int)
  deriving DecidableEq

/-- `pagination_for_cursor`; `none` is an error, which empties the source. -/
def askFor : Option Cursor → Option Ask
  | none => some .newest
  | some c => match c.kind, positive c.id with
    | some .top, some i => some (.since i none)
    | some .bottom, some i => some (.before i)
    | some .gap, some i => (positive c.boundary).map fun b => .since b (some i)
    | some .gap, none => none
    | _, _ => some .newest

def pageSize : Nat := 101

/-- `FollowingNightOwlSource::source`: hits, newest first. -/
def newestFirst (ids : List Nat) : List Nat := ids.mergeSort fun a b => decide (b ≤ a)

/-! ## 7. What every blender guarantees -/

def SubBag {α} (xs ys : List α) : Prop := ∃ r, (xs ++ r).Perm ys

theorem SubBag.refl {α} (xs : List α) : SubBag xs xs := ⟨[], by simp⟩

theorem SubBag.trans {α} {xs ys zs : List α} (h : SubBag xs ys) (k : SubBag ys zs) : SubBag xs zs := by
  obtain ⟨r, hr⟩ := h; obtain ⟨s, hs⟩ := k
  exact ⟨r ++ s, by rw [← List.append_assoc]; exact (hr.append_right s).trans hs⟩

theorem SubBag.of_perm {α} {xs ys : List α} (h : xs.Perm ys) : SubBag xs ys := ⟨[], by simpa using h⟩

theorem SubBag.of_sublist {α} {xs ys : List α} (h : xs.Sublist ys) : SubBag xs ys := by
  induction h with
  | slnil => exact .refl _
  | cons a _ ih => obtain ⟨r, hr⟩ := ih; exact ⟨a :: r, List.perm_middle.trans (hr.cons a)⟩
  | cons_cons a _ ih => obtain ⟨r, hr⟩ := ih; exact ⟨r, hr.cons a⟩

theorem SubBag.length_le {α} {xs ys : List α} (h : SubBag xs ys) : xs.length ≤ ys.length := by
  obtain ⟨r, hr⟩ := h; have := hr.length_eq; simp at this; omega

theorem SubBag.mem {α} {xs ys : List α} (h : SubBag xs ys) {x : α} (m : x ∈ xs) : x ∈ ys := by
  obtain ⟨r, hr⟩ := h; exact hr.mem_iff.mp (List.mem_append_left _ m)

theorem SubBag.map {α β} (f : α → β) {xs ys : List α} (h : SubBag xs ys) : SubBag (xs.map f) (ys.map f) := by
  obtain ⟨r, hr⟩ := h; exact ⟨r.map f, by simpa using hr.map f⟩

theorem SubBag.nodup {α} {xs ys : List α} (h : SubBag xs ys) (n : ys.Nodup) : xs.Nodup := by
  obtain ⟨r, hr⟩ := h; exact (List.nodup_append.mp (hr.nodup_iff.mpr n)).1

/-! ### Ads and their neighbours -/

/-- Every ad stands directly between two posts that `R` accepts; `prev` is the post
just before the list, if any. -/
def Guard (R : Ad → Post → Post → Prop) : Option Post → List Item → Prop
  | _, [] => True
  | _, .post p :: xs => Guard R (some p) xs
  | some p, .ad a :: .post q :: xs => R a p q ∧ Guard R (some q) xs
  | _, .ad _ :: _ => False
  | _, _ :: xs => Guard R none xs

theorem Guard.weaken {R} {xs : List Item} (h : Guard R none xs) (prev : Option Post) : Guard R prev xs := by
  cases prev with
  | none => exact h
  | some p => cases xs with
    | nil => trivial
    | cons x xs => cases x <;> simp_all [Guard]

theorem Guard.plain_append {R} (ps : List Post) {xs : List Item} (h : Guard R none xs) (prev : Option Post) :
    Guard R prev (plain ps ++ xs) := by
  induction ps generalizing prev with
  | nil => exact h.weaken prev
  | cons p ps ih => exact ih (some p)

theorem Guard.plain {R} (ps : List Post) (prev : Option Post) : Guard R prev (Delivery.plain ps) := by
  simpa using Guard.plain_append (R := R) ps (xs := []) trivial prev

theorem Guard.split {R} : ∀ (xs : List Item) (prev : Option Post), Guard R prev xs →
    ∀ l a r, xs = l ++ .ad a :: r →
      ∃ p q r', r = .post q :: r' ∧ R a p q ∧
        ((l = [] ∧ prev = some p) ∨ ∃ l', l = l' ++ [.post p]) := by
  intro xs
  induction xs with
  | nil => intro _ _ l a r e; simp at e
  | cons x xs ih =>
    intro prev h l a r e
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      cases prev with
      | none => cases xs with
        | nil => simp [Guard] at h
        | cons y ys => cases y <;> simp [Guard] at h
      | some p => cases xs with
        | nil => simp [Guard] at h
        | cons y ys => cases y <;> simp [Guard] at h; exact ⟨p, _, ys, rfl, h.1, Or.inl ⟨rfl, rfl⟩⟩
    | cons y l =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have next : ∃ prev', Guard R prev' (l ++ .ad a :: r) ∧ ∀ p, prev' = some p → x = .post p := by
        cases x with
        | post p => exact ⟨some p, h, by simp⟩
        | ad b =>
          cases prev with
          | none => cases l <;> simp [Guard] at h
          | some p => cases l with
            | nil => simp [Guard] at h
            | cons z l =>
              cases z <;> simp [Guard] at h
              rename_i q
              exact ⟨none, h.2, by simp⟩
        | _ => exact ⟨none, by simpa [Guard] using h, by simp⟩
      obtain ⟨prev', g, hp⟩ := next
      obtain ⟨p, q, r', e1, e2, e3⟩ := ih prev' g l a r rfl
      refine ⟨p, q, r', e1, e2, Or.inr ?_⟩
      rcases e3 with ⟨rfl, e3⟩ | ⟨l', rfl⟩
      · exact ⟨[], by simp [hp p e3]⟩
      · exact ⟨x :: l', by simp⟩

theorem Guard.of_split {R} : ∀ (xs : List Item) (prev : Option Post),
    (∀ l a r, xs = l ++ .ad a :: r → ∃ p q r', r = .post q :: r' ∧ R a p q ∧
        ((l = [] ∧ prev = some p) ∨ ∃ l', l = l' ++ [.post p])) → Guard R prev xs := by
  intro xs
  induction xs with
  | nil => intros; trivial
  | cons x xs ih =>
    intro prev h
    have tail : ∀ prev', (∀ p, x = .post p → prev' = some p) → Guard R prev' xs := by
      intro prev' hp
      apply ih
      intro l a r e
      obtain ⟨p, q, r', e1, e2, e3⟩ := h (x :: l) a r (by simp [e])
      refine ⟨p, q, r', e1, e2, ?_⟩
      rcases e3 with ⟨e3, _⟩ | ⟨l', e3⟩
      · simp at e3
      · cases l' with
        | nil => simp at e3; exact Or.inl ⟨e3.2, hp p e3.1⟩
        | cons z l' => simp at e3; exact Or.inr ⟨l', e3.2⟩
    cases x with
    | post p => exact tail (some p) (by simp)
    | ad a =>
      obtain ⟨p, q, r', e1, e2, e3⟩ := h [] a xs rfl
      rcases e3 with ⟨_, rfl⟩ | ⟨l', e3⟩
      · subst e1
        exact ⟨e2, tail none (by simp)⟩
      · simp at e3
    | _ => exact tail none (by simp)

theorem Guard.imp {R S : Ad → Post → Post → Prop} (h : ∀ a p q, R a p q → S a p q) {xs prev}
    (g : Guard R prev xs) : Guard S prev xs := by
  apply Guard.of_split
  intro l a r e
  obtain ⟨p, q, r', e1, e2, e3⟩ := Guard.split xs prev g l a r e
  exact ⟨p, q, r', e1, h _ _ _ e2, e3⟩

theorem Guard.last {R} {xs : List Item} {prev} (g : Guard R prev xs) (a : Ad) :
    xs.getLast? ≠ some (.ad a) := by
  intro e
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp e
  obtain ⟨_, _, _, e, _⟩ := Guard.split _ prev g l a [] rfl
  simp at e

/-! ### Truncation -/

@[simp] theorem postsOf_append (xs ys : List Item) : postsOf (xs ++ ys) = postsOf xs ++ postsOf ys := by
  simp [postsOf]
@[simp] theorem adsOf_append (xs ys : List Item) : adsOf (xs ++ ys) = adsOf xs ++ adsOf ys := by simp [adsOf]
@[simp] theorem postsOf_plain (ps : List Post) : postsOf (plain ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp_all [postsOf, plain, Item.post?]
@[simp] theorem adsOf_plain (ps : List Post) : adsOf (plain ps) = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp_all [adsOf, plain, Item.ad?]
@[simp] theorem postsOf_post (p : Post) (xs) : postsOf (.post p :: xs) = p :: postsOf xs := rfl
@[simp] theorem postsOf_ad (a : Ad) (xs) : postsOf (.ad a :: xs) = postsOf xs := rfl
@[simp] theorem adsOf_post (p : Post) (xs) : adsOf (.post p :: xs) = adsOf xs := rfl
@[simp] theorem adsOf_ad (a : Ad) (xs) : adsOf (.ad a :: xs) = a :: adsOf xs := rfl
@[simp] theorem postsOf_nil : postsOf [] = [] := rfl
@[simp] theorem adsOf_nil : adsOf [] = [] := rfl

/-- Only posts and ads. -/
def Organic (xs : List Item) : Prop := ∀ x ∈ xs, (∃ p, x = .post p) ∨ ∃ a, x = .ad a

theorem Organic.plain (ps : List Post) : Organic (plain ps) := by
  intro x hx; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact Or.inl ⟨p, rfl⟩

theorem Organic.length {xs : List Item} (h : Organic xs) : xs.length = (postsOf xs).length + (adsOf xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases h x List.mem_cons_self with ⟨p, rfl⟩ | ⟨a, rfl⟩ <;> simp <;> omega

/-- Truncation keeps a prefix and reports each ad it cuts. -/
theorem finish_prefix (size : Nat) (xs : List Item) :
    ∃ rest, xs = (finish size xs).1 ++ rest ∧ (finish size xs).1.length ≤ size ∧
      ((adsOf rest).Perm ((finish size xs).2.map Prod.fst)) := by
  unfold finish
  simp only
  split
  · rename_i a h
    obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.mp h
    refine ⟨.ad a :: xs.drop size, ?_, ?_, ?_⟩
    · rw [e]; simp; rw [show l ++ .ad a :: xs.drop size = (l ++ [.ad a]) ++ xs.drop size by simp, ← e,
        List.take_append_drop]
    · simp; omega
    · simp only [List.map_map]
      rw [show (Prod.fst ∘ fun x : Ad => (x, Why.truncated)) = id from rfl, List.map_id]
      simpa using (List.perm_append_comm (l₁ := [a]) (l₂ := adsOf (xs.drop size)))
  · refine ⟨xs.drop size, by simp, by simp; omega, ?_⟩
    simp only [List.map_map]
    rw [show (Prod.fst ∘ fun x : Ad => (x, Why.truncated)) = id from rfl, List.map_id]

theorem finish_ads (size : Nat) (xs : List Item) :
    (adsOf (finish size xs).1 ++ (finish size xs).2.map Prod.fst).Perm (adsOf xs) := by
  obtain ⟨rest, e, _, p⟩ := finish_prefix size xs
  conv => rhs; rw [e, adsOf_append]
  exact p.symm.append_left _

theorem finish_guard {R} {size : Nat} {xs : List Item} {prev} (g : Guard R prev xs) :
    Guard R prev (finish size xs).1 := by
  obtain ⟨rest, e, _, _⟩ := finish_prefix size xs
  have split := Guard.split xs prev g
  -- the kept prefix cannot end with an ad: one is popped and two never touch
  have last : ∀ l a, (finish size xs).1 ≠ l ++ [.ad a] := by
    intro l a h
    unfold finish at h
    simp only at h
    split at h
    · rename_i b hb
      obtain ⟨m, em⟩ := List.getLast?_eq_some_iff.mp hb
      rw [em, List.dropLast_concat] at h
      obtain ⟨p, q, r', _, _, e3⟩ := split m b (xs.drop size) (by
        rw [show m ++ .ad b :: xs.drop size = (m ++ [.ad b]) ++ xs.drop size by simp, ← em, List.take_append_drop])
      rcases e3 with ⟨rfl, _⟩ | ⟨l', rfl⟩
      · simp at h
      · have := congrArg List.getLast? h; simp at this
    · rename_i hn
      exact hn a (by simp only at h; rw [h]; simp)
  apply Guard.of_split
  intro l a r e'
  obtain ⟨p, q, r', e1, e2, e3⟩ := split l a (r ++ rest) (by rw [e, e']; simp)
  cases r with
  | nil => exact absurd e' (last l a)
  | cons y r => simp only [List.cons_append, List.cons.injEq] at e1; exact ⟨p, q, r, by simp [e1.1], e2, e3⟩

theorem finish_organic {size : Nat} {xs : List Item} (h : Organic xs) : Organic (finish size xs).1 := by
  obtain ⟨rest, e, _⟩ := finish_prefix size xs
  intro x hx; exact h x (by rw [e]; exact List.mem_append_left _ hx)

theorem finish_posts (size : Nat) (xs : List Item) : (postsOf (finish size xs).1) <+: postsOf xs := by
  obtain ⟨rest, e, _⟩ := finish_prefix size xs
  exact ⟨postsOf rest, by conv => rhs; rw [e, postsOf_append]⟩

/-- The common contract. `R` is what the blender promises about an ad's neighbours. -/
structure Blended (R : Ad → Post → Post → Prop) (size : Nat) (ps : List Post) (ads : List Ad)
    (out : List Item) : Prop where
  organic : Organic out
  posts : SubBag (postsOf out) ps
  ads : SubBag (adsOf out) ads
  guard : Guard R none out
  size : out.length ≤ size ∨ out = plain (postsOf out)

theorem Blended.plain {R size} {ps qs : List Post} (ads : List Ad) (h : qs.Perm ps) :
    Blended R size ps ads (plain qs) where
  organic := .plain _
  posts := by simpa using SubBag.of_perm h
  ads := by simpa using ⟨ads, by simp⟩
  guard := .plain _ _
  size := Or.inr (by simp)

theorem Blended.finish {R size} {ps : List Post} {ads : List Ad} {xs : List Item} (o : Organic xs)
    (hp : SubBag (postsOf xs) ps) (ha : SubBag (adsOf xs) ads) (g : Guard R none xs) :
    Blended R size ps ads (finish size xs).1 where
  organic := finish_organic o
  posts := (SubBag.of_sublist (finish_posts size xs).sublist).trans hp
  ads := SubBag.trans ⟨_, finish_ads size xs⟩ ha
  guard := finish_guard g
  size := Or.inl (finish_prefix size xs).choose_spec.2.1

theorem Blended.length {R size ps ads out} (h : Blended R size ps ads out) :
    out.length ≤ max size ps.length := by
  rcases h.size with h' | h'
  · omega
  · have := h.posts.length_le
    rw [h']; simp only [Delivery.plain, List.length_map]; omega

theorem Blended.imp {R S : Ad → Post → Post → Prop} {size ps ads out} (h : ∀ a p q, R a p q → S a p q)
    (b : Blended R size ps ads out) : Blended S size ps ads out :=
  { b with guard := b.guard.imp h }

/-! ### Pairing blenders -/

theorem left_set {c : Cells} {i : Nat} {x : Post} (h : c[i]? = some (some x)) :
    (x :: Cells.left (c.set i none)).Perm c.left := by
  induction c generalizing i with
  | nil => simp at h
  | cons a c ih =>
    cases i with
    | zero => simp at h; subst h; simp [Cells.left]
    | succ i =>
      simp at h
      have := ih h
      cases a with
      | none => simpa [Cells.left] using this
      | some a =>
        simp only [Cells.left, List.set_cons_succ, List.filterMap_cons, id] at this ⊢
        exact (List.Perm.swap a x _).trans (this.cons a)

theorem takePair_spec {c : Cells} {i : Nat} {x y : Post} (h : takePair c i = some (x, y)) :
    c[i]? = some (some x) ∧ c[i+1]? = some (some y) := by
  unfold takePair at h; split at h <;> simp_all

theorem clear_perm {c : Cells} {i : Nat} {x y : Post} (h : takePair c i = some (x, y)) :
    ([x, y] ++ (c.clear i).left).Perm c.left := by
  obtain ⟨h1, h2⟩ := takePair_spec h
  have h2' : (c.set i none)[i+1]? = some (some y) := by rw [List.getElem?_set_ne (by omega)]; exact h2
  exact ((left_set h2').cons x).trans (left_set h1)

theorem clear_get {c : Cells} {i j : Nat} (h : i + 2 ≤ j) : (c.clear i)[j]? = c[j]? := by
  unfold Cells.clear; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

@[simp] theorem clear_length (c : Cells) (i : Nat) : (c.clear i).length = c.length := by simp [Cells.clear]

/-- Cells from `n` on still hold posts. -/
def Full (c : Cells) (n : Nat) : Prop := ∀ i, n ≤ i → i < c.length → ∃ p, c[i]? = some (some p)

theorem Full.pair {c : Cells} {n : Nat} (f : Full c n) (h : n + 1 < c.length) : ∃ x y, takePair c n = some (x, y) := by
  obtain ⟨x, hx⟩ := f n (Nat.le_refl _) (by omega)
  obtain ⟨y, hy⟩ := f (n+1) (by omega) h
  exact ⟨x, y, by simp [takePair, hx, hy]⟩

theorem Full.clear {c : Cells} {n m : Nat} (f : Full c n) (h : n + 2 ≤ m) : Full (c.clear n) m := by
  intro i hi hl
  rw [clear_length] at hl
  rw [clear_get (by omega)]; exact f i (by omega) hl

theorem Full.start (ps : List Post) : Full (ps.map some) 0 := by
  intro i _ h; exact ⟨ps[i]'(by simpa using h), by simp at h; simp [h]⟩

theorem left_start (ps : List Post) : Cells.left (ps.map some) = ps := by
  simp [Cells.left, List.filterMap_map]

/-- The indexing and both `unwrap`s in the pairing loop always succeed. -/
theorem pairUp_total (g cap : Nat) (hg : 2 ≤ g) (ads : List Ad) (k : Nat) (c : Cells)
    (hc : cap * g ≤ c.length) (f : Full c (k * g)) : ∃ r, pairUp g cap ads k c = some r := by
  induction ads generalizing k c with
  | nil => exact ⟨_, rfl⟩
  | cons a as ih =>
    simp only [pairUp]
    split
    · exact ⟨_, rfl⟩
    · rename_i hk
      have : (k + 1) * g ≤ cap * g := Nat.mul_le_mul_right g (by omega)
      have e : (k + 1) * g = k * g + g := Nat.succ_mul k g
      obtain ⟨x, y, h⟩ := f.pair (by omega)
      simp only [h]
      split
      · exact ih k c hc f
      · obtain ⟨r, hr⟩ := ih (k+1) (c.clear (k * g)) (by simpa using hc) (f.clear (by omega))
        exact ⟨_, by rw [hr]; rfl⟩

theorem pairUp_spec (g cap : Nat) (ads : List Ad) (k : Nat) (c : Cells) (ts : List Triple) (c' : Cells)
    (h : pairUp g cap ads k c = some (ts, c')) :
    (ts.flatMap Triple.posts ++ c'.left).Perm c.left ∧ (ts.map Triple.ad).Sublist ads ∧
      ∀ t ∈ ts, pairBlock t.ad [t.above, t.below] = none := by
  induction ads generalizing k c ts with
  | nil => simp [pairUp] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons a as ih =>
    simp only [pairUp] at h
    split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simp
    · split at h
      · simp at h
      · rename_i x y hp
        split at h
        · obtain ⟨p1, p2, p3⟩ := ih k c ts h
          exact ⟨p1, p2.cons a, p3⟩
        · rename_i nb
          obtain ⟨⟨ts', c2⟩, hr, e⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨p1, p2, p3⟩ := ih (k+1) _ ts' hr
          refine ⟨?_, by simpa using p2.cons_cons a, ?_⟩
          · simp only [List.flatMap_cons, List.append_assoc]
            exact (p1.append_left _).trans (clear_perm hp)
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · simpa using nb
            · exact p3 t ht

theorem weave_ads (q s : Nat) (ts : List Triple) (i : Nat) (f : List Post) :
    adsOf (weave q s ts i f) = ts.map Triple.ad := by
  induction ts generalizing i f with
  | nil => rfl
  | cons t ts ih => simp [weave, ih]

theorem weave_organic (q s : Nat) (ts : List Triple) (i : Nat) (f : List Post) : Organic (weave q s ts i f) := by
  induction ts generalizing i f with
  | nil => intro x hx; simp [weave] at hx
  | cons t ts ih =>
    intro x hx
    simp only [weave, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | rfl | hx | hx
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Organic.plain _ x hx
    · exact ih _ _ x hx

theorem weave_guard {R : Ad → Post → Post → Prop} (q s : Nat) (ts : List Triple) (i : Nat) (f : List Post)
    (h : ∀ t ∈ ts, R t.ad t.above t.below) : Guard R none (weave q s ts i f) := by
  induction ts generalizing i f with
  | nil => trivial
  | cons t ts ih =>
    exact ⟨h t List.mem_cons_self,
      Guard.plain_append _ (ih _ _ fun u hu => h u (List.mem_cons_of_mem _ hu)) _⟩

/-- The filler shares add up: no post is left over and none is missing. -/
theorem weave_posts (q r : Nat) (ts : List Triple) (i m : Nat) (f : List Post) (hm : i + ts.length = m)
    (hr : r ≤ m) (hf : f.length = ts.length * q + min ts.length r) :
    (postsOf (weave q (m - r) ts i f)).Perm (ts.flatMap Triple.posts ++ f) := by
  induction ts generalizing i f with
  | nil => simp at hf; simp [weave, hf]
  | cons t ts ih =>
    simp only [List.length_cons] at hm hf
    rw [Nat.succ_mul] at hf
    simp only [weave, postsOf_post, postsOf_ad, postsOf_append, postsOf_plain, List.flatMap_cons, Triple.posts,
      List.cons_append, List.nil_append]
    refine List.Perm.cons _ (List.Perm.cons _ ?_)
    have : (f.drop (q + if m - r ≤ i then 1 else 0)).length = ts.length * q + min ts.length r := by
      rw [List.length_drop]; split <;> omega
    have := ih (i+1) _ (by omega) this
    refine (this.append_left _).trans ?_
    conv => rhs; rw [← List.take_append_drop (q + if m - r ≤ i then 1 else 0) f]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem layOut_posts (ts : List Triple) (f : List Post) (h : ts ≠ []) :
    (postsOf (layOut ts f)).Perm (ts.flatMap Triple.posts ++ f) := by
  have pos : 0 < ts.length := List.length_pos_iff.mpr h
  have lt := Nat.mod_lt f.length pos
  apply weave_posts _ _ ts 0 ts.length f (by omega) (by omega)
  have := Nat.div_add_mod f.length ts.length
  rw [Nat.min_eq_right (by omega)]; omega

theorem byScore_perm (ps : List Post) : (byScore ps).Perm ps := sortDesc_perm _ _

/-- What the pairing blenders check about an ad's two neighbours. -/
def PairOk (a : Ad) (p q : Post) : Prop :=
  pairBlock a [p, q] = none ∧ p.avoid = false ∧ q.avoid = false

structure Lays (assemble : List Triple → List Post → List Item) : Prop where
  posts : ∀ ts f, ts ≠ [] → (postsOf (assemble ts f)).Perm (ts.flatMap Triple.posts ++ f)
  ads : ∀ ts f, (adsOf (assemble ts f)).Sublist (ts.map Triple.ad)
  organic : ∀ ts f, Organic (assemble ts f)
  guard : ∀ (R : Ad → Post → Post → Prop) ts f, (∀ t ∈ ts, R t.ad t.above t.below) → Guard R none (assemble ts f)

theorem layOut_lays : Lays layOut where
  posts := layOut_posts
  ads ts f := by rw [layOut, weave_ads]; exact List.Sublist.refl _
  organic _ _ := weave_organic _ _ _ _ _
  guard _ ts f h := weave_guard _ _ _ _ _ h

theorem budget_group (ps : List Post) (ads : List Ad) (h : safeBudget ps ads ≠ 0) :
    let n := (ps.filter (!·.avoid)).length
    2 ≤ n / safeBudget ps ads ∧ safeBudget ps ads * (n / safeBudget ps ads) ≤ n := by
  intro n
  have : safeBudget ps ads ≤ n / 2 := Nat.min_le_right _ _
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega), Nat.mul_div_le _ _⟩

/-- `partition_organic` and `time_gap` never panic, never duplicate or invent an
item, and seat each ad between two posts that pass every one of its rules. -/
theorem pairing_spec {assemble} (la : Lays assemble) (ps : List Post) (ads : List Ad) :
    ∃ out, pairing ps ads assemble = some out ∧ Blended PairOk resultSize ps ads out := by
  unfold pairing
  split
  · exact ⟨_, rfl, .plain _ (.refl _)⟩
  · simp only
    split
    · exact ⟨_, rfl, .plain _ (.refl _)⟩
    · rename_i h0
      obtain ⟨g2, gl⟩ := budget_group ps ads h0
      obtain ⟨⟨ts, c'⟩, hr⟩ := pairUp_total _ (safeBudget ps ads) g2 ads 0
        ((ps.filter (!·.avoid)).map some) (by simpa using gl) (by simpa using Full.start (ps.filter (!·.avoid)))
      obtain ⟨p1, p2, p3⟩ := pairUp_spec _ _ _ _ _ _ _ hr
      rw [left_start] at p1
      simp only [hr]
      refine ⟨_, rfl, ?_⟩
      have whole : (ts.flatMap Triple.posts ++ byScore (c'.left ++ ps.filter (·.avoid))).Perm ps := by
        refine ((byScore_perm _).append_left _).trans ?_
        rw [← List.append_assoc]
        refine (p1.append_right _).trans ?_
        have := filter_split_perm (fun p : Post => !p.avoid) ps
        simpa using this
      split
      · rename_i e
        have : ts = [] := by simpa using e
        subst this
        exact .plain _ (by simpa using whole)
      · rename_i e
        have ne : ts ≠ [] := by simpa using e
        apply Blended.finish (la.organic _ _)
        · exact .of_perm ((la.posts ts _ ne).trans whole)
        · exact (SubBag.of_sublist (la.ads ts _)).trans (.of_sublist p2)
        · apply la.guard
          intro t ht
          have mem : ∀ x ∈ t.posts, x.avoid = false := by
            intro x hx
            have : x ∈ ps.filter (!·.avoid) :=
              p1.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hx⟩))
            simpa using (List.mem_filter.mp this).2
          exact ⟨p3 t ht, mem _ (by simp [Triple.posts]), mem _ (by simp [Triple.posts])⟩

theorem partitionOrganic_spec (ps : List Post) (ads : List Ad) :
    ∃ out, partitionOrganic ps ads = some out ∧ Blended PairOk resultSize ps ads out :=
  pairing_spec layOut_lays ps ads

/-! ### `time_gap` -/

theorem fillGap_append (c : TimeGap) (need : Rat) (o : Nat) (f : List Post) :
    (fillGap c need o f).1 ++ ((fillGap c need o f).2.getD []) = f := by
  induction f generalizing need o with
  | nil => unfold fillGap; split <;> simp
  | cons p f ih => unfold fillGap; split <;> simp [ih]

theorem timeLoop_spec (c : TimeGap) (need : Rat) (ts : List Triple) (prev : Post) (f : List Post) :
    let xs := timeLoop c need ts prev f
    (postsOf xs).Perm (ts.flatMap Triple.posts ++ f) ∧ (adsOf xs).Sublist (ts.map Triple.ad) ∧ Organic xs ∧
      ∀ R : Ad → Post → Post → Prop, (∀ t ∈ ts, R t.ad t.above t.below) → Guard R none xs := by
  induction ts generalizing prev f with
  | nil => simp only [timeLoop]; exact ⟨by simp, by simp, .plain _, fun _ _ => .plain _ _⟩
  | cons t ts ih =>
    have e := fillGap_append c (need - c.dwell prev - c.dwell t.above) 1 f
    simp only [timeLoop]
    split
    · rename_i took h
      rw [h] at e
      simp only [Option.getD_none, List.append_nil] at e
      subst e
      refine ⟨by simpa only [postsOf_plain, List.flatMap_cons] using List.perm_append_comm, by simp, .plain _,
        fun _ _ => .plain _ _⟩
    · rename_i took f' h
      rw [h] at e
      simp only [Option.getD_some] at e
      obtain ⟨a1, a2, a3, a4⟩ := ih t.below f'
      refine ⟨?_, by simpa using a2, ?_, ?_⟩
      · rw [← e]
        simp only [postsOf_append, postsOf_plain, postsOf_post, postsOf_ad, List.flatMap_cons, Triple.posts]
        classical
        rw [List.perm_iff_count] at a1 ⊢
        intro x
        have := a1 x
        simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | rfl | rfl | hx
        · exact Organic.plain _ x hx
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact a3 x hx
      · intro R hR
        apply Guard.plain_append
        exact ⟨hR t List.mem_cons_self, (a4 R fun u hu => hR u (List.mem_cons_of_mem _ hu)).weaken _⟩

theorem timeAssemble_lays (c : TimeGap) (need : Rat) : Lays (timeAssemble c need) where
  posts ts f h := by
    cases ts with
    | nil => exact absurd rfl h
    | cons t ts => simpa [timeAssemble, Triple.posts] using (timeLoop_spec c need ts t.below f).1
  ads ts f := by
    cases ts with
    | nil => simp [timeAssemble]
    | cons t ts => simpa [timeAssemble] using (timeLoop_spec c need ts t.below f).2.1
  organic ts f := by
    cases ts with
    | nil => exact .plain _
    | cons t ts =>
      intro x hx
      simp only [timeAssemble, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact (timeLoop_spec c need ts t.below f).2.2.1 x hx
  guard R ts f h := by
    cases ts with
    | nil => exact .plain _ _
    | cons t ts => exact ⟨h t List.mem_cons_self,
        ((timeLoop_spec c need ts t.below f).2.2.2 R fun u hu => h u (List.mem_cons_of_mem _ hu)).weaken _⟩

theorem timeGap_spec (c : TimeGap) (ps : List Post) (ads : List Ad) :
    ∃ out, timeGap c ps ads = some out ∧ Blended PairOk resultSize ps ads out :=
  pairing_spec (timeAssemble_lays c _) ps ads

/-! ### One adjacency promise for all blenders -/

/-- Both neighbours pass brand risk, sensitivity, handle and keyword rules. -/
def Fits (a : Ad) (p q : Post) : Prop := compatible a p = true ∧ compatible a q = true

theorem findSome_none {α β} {f : α → Option β} {xs : List α} :
    xs.findSome? f = none ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.findSome?_cons]; split <;> simp_all

theorem pairBlock_none {a : Ad} {ps : List Post} : pairBlock a ps = none ↔ ∀ p ∈ ps, pairBlock a [p] = none := by
  simp only [pairBlock, Option.or_eq_none_iff]
  have h1 : lowRiskBlock a ps = none ↔ ∀ p ∈ ps, lowRiskBlock a [p] = none := by
    unfold lowRiskBlock; split <;> simp [List.find?_eq_none]
  have h2 : handleBlock a ps = none ↔ ∀ p ∈ ps, handleBlock a [p] = none := by
    unfold handleBlock; rw [findSome_none]; simp only [findSome_none, List.mem_singleton, forall_eq]
  have h3 : keywordBlock a ps = none ↔ ∀ p ∈ ps, keywordBlock a [p] = none := by
    unfold keywordBlock; rw [findSome_none]; simp only [findSome_none, List.mem_singleton, forall_eq]
  rw [h1, h2, h3]
  constructor
  · intro ⟨x, y, z⟩ p hp; exact ⟨x p hp, y p hp, z p hp⟩
  · intro h; exact ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2.1, fun p hp => (h p hp).2.2⟩

theorem compatible_iff {a : Ad} {p : Post} :
    compatible a p = true ↔ p.verdict ≠ .high ∧ (p.verdict = .medium → a.bsrHigh = true) ∧ pairBlock a [p] = none := by
  unfold compatible fit
  cases hv : p.verdict <;> cases hb : a.bsrHigh <;> cases hp : pairBlock a [p] <;> simp

theorem PairOk.fits {a : Ad} {p q : Post} (h : PairOk a p q) : Fits a p q := by
  obtain ⟨b, hp, hq⟩ := h
  have b := pairBlock_none.mp b
  simp only [Post.avoid, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp hq
  exact ⟨compatible_iff.mpr ⟨hp.2, fun e => absurd e hp.1, b p (by simp)⟩,
    compatible_iff.mpr ⟨hq.2, fun e => absurd e hq.1, b q (by simp)⟩⟩

/-- Every ad is either shown or reported as dropped, exactly once. -/
def Accounted (ads : List Ad) (out : List Item) (drops : List Drop) : Prop :=
  (adsOf out ++ drops.map Prod.fst).Perm ads

theorem Accounted.none_shown (ps : List Post) (ads : List Ad) (f : Ad → Why) :
    Accounted ads (plain ps) (ads.map fun a => (a, f a)) := by
  simp [Accounted, List.map_map, Function.comp_def]

/-! ### `multi_risk` -/

theorem count_filter' {α} [BEq α] [LawfulBEq α] (p : α → Bool) (a : α) (l : List α) :
    (l.filter p).count a = if p a then l.count a else 0 := by
  split
  · rename_i h; exact List.count_filter h
  · rename_i h; exact List.count_eq_zero.mpr fun m => h (List.mem_filter.mp m).2

theorem risk_split (ps : List Post) :
    (ps.filter (!·.avoid) ++ ps.filter (·.verdict == .medium) ++ ps.filter (·.verdict == .high)).Perm ps := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, count_filter', Post.avoid]
  cases a.verdict <;> simp

structure MultiInv (g budget pairs L M : Nat) (S : List Post) (st : Multi) (done : List Ad) : Prop where
  posts : (st.safe.left ++ st.medium.left ++ st.placed.flatMap Triple.posts).Perm S
  ads : (st.placed.map Triple.ad ++ st.drops.map Prod.fst).Perm done
  ok : ∀ t ∈ st.placed, Fits t.ad t.above t.below
  fullS : Full st.safe (st.s * g)
  fullM : Full st.medium (st.m * 2)
  lenS : st.safe.length = L
  lenM : st.medium.length = M
  safe : ∀ p ∈ st.safe.left, p.avoid = false
  medium : ∀ p ∈ st.medium.left, p.verdict = .medium

theorem MultiInv.drop {g budget pairs L M S st done} (h : MultiInv g budget pairs L M S st done) (a : Ad) (w : Why) :
    MultiInv g budget pairs L M S (st.drop a w) (done ++ [a]) :=
  { h with
    ads := by
      simp only [Multi.drop, List.map_append, List.map_cons, List.map_nil]
      rw [← List.append_assoc]; exact h.ads.append_right _ }

theorem high_not_sensitive {a : Ad} (h : a.bsrHigh = true) (ps : List Post) : lowRiskBlock a ps = none := by
  simp only [Ad.bsrHigh, beq_iff_eq] at h
  simp [lowRiskBlock, Ad.sensitive, h]

theorem trySafe_inv {g budget pairs L M S st done} (h : MultiInv g budget pairs L M S st done)
    (hB : g = 0 ∨ (2 ≤ g ∧ budget * g ≤ L)) (a : Ad) :
    ∃ st', st.trySafe g budget a = some st' ∧ MultiInv g budget pairs L M S st' (done ++ [a]) := by
  unfold Multi.trySafe
  split
  · exact ⟨_, rfl, h.drop a _⟩
  · rename_i n
    simp only [not_or, Nat.not_le] at n
    have hB := hB.resolve_left n.2
    have e : (st.s + 1) * g ≤ budget * g := Nat.mul_le_mul_right g n.1
    rw [Nat.succ_mul] at e
    obtain ⟨x, y, hp⟩ := h.fullS.pair (by have := h.lenS; omega)
    simp only [hp]
    have cp := clear_perm hp
    split
    · exact ⟨_, rfl, h.drop a _⟩
    · rename_i nb
      refine ⟨_, rfl, ?_⟩
      have nb' := pairBlock_none.mp nb
      have ax := h.safe x (cp.mem_iff.mp (by simp))
      have ay := h.safe y (cp.mem_iff.mp (by simp))
      constructor
      · refine List.Perm.trans ?_ h.posts
        rw [List.perm_iff_count] at cp ⊢
        intro z
        have := cp z
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Triple.posts, List.count_append,
          List.count_cons, List.count_nil] at this ⊢
        omega
      · refine List.Perm.trans ?_ (h.ads.append_right [a])
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        exact List.perm_append_comm.append_left _
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact h.ok t ht
        · simp only [List.mem_singleton] at ht
          subst ht
          exact PairOk.fits ⟨nb, ax, ay⟩
      · exact h.fullS.clear (by simp only; rw [Nat.succ_mul]; omega)
      · exact h.fullM
      · simpa using h.lenS
      · exact h.lenM
      · exact fun p hp' => h.safe p (cp.mem_iff.mp (List.mem_append_right _ hp'))
      · exact h.medium

theorem multiStep_inv {cap g budget pairs L M S st done} (h : MultiInv g budget pairs L M S st done)
    (hB : g = 0 ∨ (2 ≤ g ∧ budget * g ≤ L)) (hP : pairs * 2 ≤ M) (a : Ad) :
    ∃ st', Multi.step cap g budget pairs st a = some st' ∧ MultiInv g budget pairs L M S st' (done ++ [a]) := by
  unfold Multi.step
  split
  · exact ⟨_, rfl, h.drop a _⟩
  · split
    · rename_i _ hm
      obtain ⟨x, y, hp⟩ := h.fullM.pair (by have := h.lenM; omega)
      simp only [hp]
      have cp := clear_perm hp
      split
      · rename_i nb
        refine ⟨_, rfl, ?_⟩
        have ax := h.medium x (cp.mem_iff.mp (by simp))
        have ay := h.medium y (cp.mem_iff.mp (by simp))
        have nb' : pairBlock a [x, y] = none := by simp [pairBlock, high_not_sensitive hm.1, nb]
        constructor
        · refine List.Perm.trans ?_ h.posts
          rw [List.perm_iff_count] at cp ⊢
          intro z
          have := cp z
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Triple.posts, List.count_append,
            List.count_cons, List.count_nil] at this ⊢
          omega
        · refine List.Perm.trans ?_ (h.ads.append_right [a])
          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
          exact List.perm_append_comm.append_left _
        · intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact h.ok t ht
          · simp only [List.mem_singleton] at ht
            subst ht
            have nb' := pairBlock_none.mp nb'
            exact ⟨compatible_iff.mpr ⟨by simp [ax], fun _ => hm.1, nb' x (by simp)⟩,
              compatible_iff.mpr ⟨by simp [ay], fun _ => hm.1, nb' y (by simp)⟩⟩
        · exact h.fullS
        · exact h.fullM.clear (by simp only; omega)
        · exact h.lenS
        · simpa using h.lenM
        · exact h.safe
        · exact fun p hp' => h.medium p (cp.mem_iff.mp (List.mem_append_right _ hp'))
      · split
        · exact ⟨_, rfl, h.drop a _⟩
        · exact trySafe_inv h hB a
    · exact trySafe_inv h hB a

theorem multiFold_inv {cap g budget pairs L M S} (hB : g = 0 ∨ (2 ≤ g ∧ budget * g ≤ L)) (hP : pairs * 2 ≤ M)
    (ads : List Ad) (st : Multi) (done : List Ad) (h : MultiInv g budget pairs L M S st done) :
    ∃ st', ads.foldlM (Multi.step cap g budget pairs) st = some st' ∧
      MultiInv g budget pairs L M S st' (done ++ ads) := by
  induction ads generalizing st done with
  | nil => exact ⟨st, rfl, by simpa using h⟩
  | cons a as ih =>
    obtain ⟨st1, e1, h1⟩ := multiStep_inv (cap := cap) h hB hP a
    obtain ⟨st2, e2, h2⟩ := ih st1 _ h1
    exact ⟨st2, by simp [List.foldlM_cons, e1, e2], by simpa using h2⟩

/-- `multi_risk` never panics, accounts for every ad, and lets only high-tolerance
ads sit next to medium-risk posts. -/
theorem multiRisk_spec (ps : List Post) (ads : List Ad) :
    ∃ out drops, multiRisk ps ads = some (out, drops) ∧ Blended Fits resultSize ps ads out ∧
      Accounted ads out drops := by
  unfold multiRisk
  split
  · exact ⟨_, _, rfl, .plain _ (.refl _), .none_shown _ _ _⟩
  · simp only
    split
    · exact ⟨_, _, rfl, .plain _ (.refl _), .none_shown _ _ _⟩
    · let safe := ps.filter (!·.avoid)
      let medium := ps.filter (·.verdict == .medium)
      have hB : safe.length / safeBudget ps ads = 0 ∨ (2 ≤ safe.length / safeBudget ps ads ∧
          safeBudget ps ads * (safe.length / safeBudget ps ads) ≤ safe.length) := by
        by_cases z : safeBudget ps ads = 0
        · left; rw [z]; simp
        · right; exact budget_group ps ads z
      obtain ⟨st, e, h⟩ := multiFold_inv (cap := (ps.length - 1) / requested ads) (S := safe ++ medium) hB
        (Nat.div_mul_le_self medium.length 2) ads { safe := safe.map some, medium := medium.map some } [] {
          posts := by simp [left_start]
          ads := by simp
          ok := by simp
          fullS := by simpa using Full.start safe
          fullM := by simpa using Full.start medium
          lenS := by simp
          lenM := by simp
          safe := by rw [left_start]; intro p hp; simpa using (List.mem_filter.mp hp).2
          medium := by rw [left_start]; intro p hp; simpa using (List.mem_filter.mp hp).2 }
      simp only [safe, medium] at e
      simp only [e]
      have whole : (st.placed.flatMap Triple.posts ++
          byScore (st.safe.left ++ st.medium.left ++ ps.filter (·.verdict == .high))).Perm ps := by
        refine ((byScore_perm _).append_left _).trans (List.Perm.trans ?_ (risk_split ps))
        rw [← List.append_assoc]
        exact (List.perm_append_comm.trans h.posts).append_right _
      have acc := h.ads
      simp only [List.nil_append] at acc
      split
      · rename_i e0
        have e0 : st.placed = [] := by simpa using e0
        rw [e0] at whole acc
        exact ⟨_, _, rfl, .plain _ (by simpa using whole), by simpa [Accounted] using acc⟩
      · rename_i e0
        have ne : st.placed ≠ [] := by simpa using e0
        refine ⟨_, _, rfl, ?_, ?_⟩
        · apply Blended.finish (layOut_lays.organic _ _)
          · exact .of_perm ((layOut_posts _ _ ne).trans whole)
          · rw [layOut, weave_ads]
            exact ⟨_, acc⟩
          · exact layOut_lays.guard _ _ _ h.ok
        · have f := finish_ads resultSize (layOut st.placed
            (byScore (st.safe.left ++ st.medium.left ++ ps.filter (·.verdict == .high))))
          rw [show adsOf (layOut st.placed _) = st.placed.map Triple.ad from weave_ads _ _ _ _ _] at f
          refine List.Perm.trans ?_ acc
          simp only [List.map_append]
          rw [List.perm_iff_count] at f ⊢
          intro z
          have := f z
          simp only [List.count_append] at this ⊢; omega

/-! ### Laying ads at chosen indices -/

/-- Put each ad directly before the post with its index. -/
def weaveAt : List Post → Nat → List (Nat × Ad) → List Item
  | [], _, _ => []
  | p :: ps, i, [] => .post p :: weaveAt ps (i+1) []
  | p :: ps, i, (g, a) :: gs =>
    if g = i then .ad a :: .post p :: weaveAt ps (i+1) gs else .post p :: weaveAt ps (i+1) ((g, a) :: gs)

theorem weaveAt_posts (ps : List Post) (i : Nat) (gs : List (Nat × Ad)) : postsOf (weaveAt ps i gs) = ps := by
  induction ps generalizing i gs with
  | nil => rfl
  | cons p ps ih => cases gs with
    | nil => simp [weaveAt, ih]
    | cons g gs => simp only [weaveAt]; split <;> simp [ih]

theorem weaveAt_organic (ps : List Post) (i : Nat) (gs : List (Nat × Ad)) : Organic (weaveAt ps i gs) := by
  induction ps generalizing i gs with
  | nil => intro x hx; simp [weaveAt] at hx
  | cons p ps ih =>
    intro x hx
    cases gs with
    | nil =>
      simp only [weaveAt, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl ⟨_, rfl⟩
      · exact ih _ _ x hx
    | cons g gs =>
      simp only [weaveAt] at hx
      split at hx <;> simp only [List.mem_cons] at hx
      · rcases hx with rfl | rfl | hx
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact ih _ _ x hx
      · rcases hx with rfl | hx
        · exact Or.inl ⟨_, rfl⟩
        · exact ih _ _ x hx

/-- Indices increase and lie inside the feed, so every ad is shown, in order. -/
theorem weaveAt_ads (ps : List Post) (i : Nat) (gs : List (Nat × Ad)) (inc : (gs.map Prod.fst).Pairwise (· < ·))
    (lo : ∀ g ∈ gs, i ≤ g.1) (hi : ∀ g ∈ gs, g.1 < i + ps.length) :
    adsOf (weaveAt ps i gs) = gs.map Prod.snd := by
  induction ps generalizing i gs with
  | nil =>
    cases gs with
    | nil => rfl
    | cons g gs => have := lo g (by simp); have := hi g (by simp); simp at this; omega
  | cons p ps ih =>
    cases gs with
    | nil => simpa [weaveAt] using ih (i+1) [] (by simp) (by simp) (by simp)
    | cons g gs =>
      obtain ⟨g, a⟩ := g
      simp only [List.map_cons, List.pairwise_cons] at inc
      simp only [weaveAt]
      split
      · rename_i e
        simp only [adsOf_ad, adsOf_post, List.map_cons]
        rw [ih (i+1) gs inc.2]
        · intro x hx; have := inc.1 x.1 (List.mem_map_of_mem hx); omega
        · intro x hx; have := hi x (List.mem_cons_of_mem _ hx); simp at this; omega
      · rename_i e
        simp only [adsOf_post]
        apply ih (i+1) ((g, a) :: gs) (by simpa using inc)
        · intro x hx
          have := lo (g, a) (by simp)
          rcases List.mem_cons.mp hx with rfl | hx
          · simp only at *; omega
          · have := inc.1 x.1 (List.mem_map_of_mem hx); simp only at *; omega
        · intro x hx; have := hi x hx; simp at this; omega

theorem weaveAt_guard {R : Ad → Post → Post → Prop} (all pre ps : List Post) (e : all = pre ++ ps)
    (gs : List (Nat × Ad)) (inc : (gs.map Prod.fst).Pairwise (· < ·)) (lo : ∀ g ∈ gs, pre.length ≤ g.1)
    (h : ∀ g ∈ gs, ∀ q, all[g.1]? = some q → ∃ p, 0 < g.1 ∧ all[g.1 - 1]? = some p ∧ R g.2 p q) :
    Guard R pre.getLast? (weaveAt ps pre.length gs) := by
  induction ps generalizing pre gs with
  | nil => trivial
  | cons p ps ih =>
    have next := ih (pre ++ [p]) (by simp [e])
    simp only [List.getLast?_concat, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at next
    cases gs with
    | nil => exact next [] (by simp) (by simp) (by simp)
    | cons g gs =>
      obtain ⟨g, a⟩ := g
      simp only [List.map_cons, List.pairwise_cons] at inc
      simp only [weaveAt]
      split
      · rename_i eg
        subst eg
        obtain ⟨q, hq, hp, r⟩ := h (pre.length, a) (by simp) p (by simp [e])
        have : pre.getLast? = some q := by
          rw [List.getLast?_eq_getElem?, ← hp, e]
          simp only at hq ⊢
          rw [List.getElem?_append_left (by omega)]
        rw [this]
        refine ⟨r, next gs inc.2 ?_ fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
        intro x hx; have := inc.1 x.1 (List.mem_map_of_mem hx); omega
      · rename_i ne
        refine next ((g, a) :: gs) (by simpa using inc) ?_ h
        intro x hx
        have := lo (g, a) (by simp)
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only at *; omega
        · have := inc.1 x.1 (List.mem_map_of_mem hx); simp only at *; omega

/-! ### `safe_gap` -/

theorem bestGap_spec {gaps : List Nat} {ideal low off g : Nat} (h : bestGap gaps ideal low = some (off, g)) :
    gaps[off]? = some g := by
  unfold bestGap at h
  simp only at h
  obtain ⟨g', hg, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [List.getElem?_drop] at hg; exact hg

theorem assignGaps_sublist (r l n : Nat) (gaps : List Nat) (prev : Nat) (last : Option Nat) :
    (assignGaps r l n gaps prev last).Sublist gaps ∧ (assignGaps r l n gaps prev last).length ≤ n := by
  induction n generalizing gaps prev last with
  | zero => simp [assignGaps]
  | succ n ih =>
    simp only [assignGaps]
    split
    · simp
    · rename_i off g h
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp (bestGap_spec h)
      have ih := fun p => ih (gaps.drop (off + 1)) p (some g)
      refine ⟨?_, by simpa using (ih _).2⟩
      have : gaps = gaps.take off ++ g :: gaps.drop (off + 1) := by
        rw [← e, List.getElem_cons_drop, List.take_append_drop]
      conv => rhs; rw [this]
      exact ((ih _).1.cons_cons g).trans (List.sublist_append_right _ _)

theorem interleave_eq (ps : List Post) (i : Nat) (gs : List Nat) (as : List Ad) (h : gs.length ≤ as.length) :
    interleave ps i gs as = weaveAt ps i (gs.zip as) := by
  induction ps generalizing i gs as with
  | nil => simp [interleave, weaveAt]
  | cons p ps ih =>
    cases gs with
    | nil => simp only [interleave, List.zip_nil_left, weaveAt]; rw [ih _ _ _ (by simp)]; simp
    | cons g gs => cases as with
      | nil => simp at h
      | cons a as =>
        simp only [interleave, List.zip_cons_cons, weaveAt]
        rw [ih (i+1) gs as (by simpa using h), ih (i+1) (g :: gs) (a :: as) h]; rfl

theorem zip_snd {α β} (xs : List α) (ys : List β) (h : xs.length ≤ ys.length) :
    (xs.zip ys).map Prod.snd = ys.take xs.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys => simp at h; simp [ih ys h]

/-- `safe_gap` looks only at the brand verdict of the two neighbours. -/
def Mild (_ : Ad) (p q : Post) : Prop := p.avoid = false ∧ q.avoid = false

theorem safeGap_spec (ps : List Post) (ads : List Ad) :
    Blended Mild resultSize ps ads (safeGap ps ads) ∧ postsOf (safeGap ps ads) <+: ps := by
  unfold safeGap
  split
  · exact ⟨.plain _ (.refl _), by simp⟩
  · simp only
    generalize hg : assignGaps _ _ _ _ _ _ = gs
    have sub : gs.Sublist (safeGaps ps) ∧ gs.length ≤ ads.length := by rw [← hg]; exact assignGaps_sublist ..
    rw [interleave_eq _ _ _ _ sub.2]
    have fst : (gs.zip ads).map Prod.fst = gs := by rw [List.map_fst_zip]; exact sub.2
    have inc : ((gs.zip ads).map Prod.fst).Pairwise (· < ·) := by
      rw [fst]; exact (List.Pairwise.filter _ List.pairwise_lt_range').sublist sub.1
    have mem : ∀ x ∈ gs.zip ads, x.1 ∈ safeGaps ps := by
      intro x hx; exact sub.1.mem (by rw [← fst]; exact List.mem_map_of_mem hx)
    have bounds : ∀ x ∈ gs.zip ads, 0 < x.1 ∧ x.1 < ps.length ∧
        ps[x.1-1]?.all (!·.avoid) = true ∧ ps[x.1]?.all (!·.avoid) = true := by
      intro x hx
      have := List.mem_filter.mp (mem x hx)
      simp only [List.mem_range'_1, Bool.and_eq_true] at this
      exact ⟨by omega, by omega, this.2⟩
    refine ⟨Blended.finish (weaveAt_organic _ _ _) (by rw [weaveAt_posts]; exact .refl _) ?_ ?_, ?_⟩
    · rw [weaveAt_ads _ _ _ inc (by simp) (fun x hx => by have := bounds x hx; omega)]
      refine ⟨ads.drop gs.length, ?_⟩
      rw [zip_snd gs ads sub.2, List.take_append_drop]
    · refine weaveAt_guard ps [] ps rfl _ inc (by simp) ?_
      intro x hx q hq
      obtain ⟨b1, b2, b3, b4⟩ := bounds x hx
      have : ps[x.1 - 1]? = some ps[x.1 - 1] := List.getElem?_eq_getElem (by omega)
      rw [this] at b3; rw [hq] at b4
      exact ⟨_, b1, this, by simpa using b3, by simpa using b4⟩
    · have := finish_posts resultSize (weaveAt ps 0 (gs.zip ads))
      rwa [weaveAt_posts] at this

/-- So an ad can land beside an account it excluded, which the default blender refuses. -/
theorem safeGap_ignores_exclusions :
    let ps := (List.range 6).map fun i => ({ id := i, author := 7 } : Post)
    let ad : Ad := { id := 1, handles := [7], pos := 2 }
    adsOf (safeGap ps [ad]) = [ad] ∧ (slotSpread {} ps [ad]).2 = [(ad, .handle 0 7)] := by
  constructor
  · decide +kernel
  · decide +kernel

/-! ### Following -/

theorem units_flatten (ps : List Post) : (units ps).flatten = ps ∧ ∀ u ∈ units ps, u ≠ [] := by
  induction ps with
  | nil => simp [units]
  | cons p ps ih =>
    cases ps with
    | nil => simp [units]
    | cons q qs =>
      cases hu : units (q :: qs) with
      | nil => rw [hu] at ih; simp at ih
      | cons u us =>
        rw [hu] at ih
        rw [show units (p :: q :: qs) = (match q :: qs, units (q :: qs) with
          | q :: _, u :: us => if sameUnit p q then (p :: u) :: us else [p] :: u :: us
          | _, _ => [[p]]) from rfl, hu]
        simp only [List.flatten_cons, List.mem_cons, forall_eq_or_imp] at ih
        simp only
        split
        · simp [← ih.1]; exact ih.2.2
        · simp [ih.1]; exact ih.2

theorem groupBlock_none {a : Ad} {ps : List Post} (h : groupBlock a ps = none) : ∀ p ∈ ps, pairBlock a [p] = none := by
  simp only [groupBlock, Option.or_eq_none_iff, findSome_none] at h
  intro p hp
  simp [pairBlock, h.1 p hp, h.2.1 p hp, h.2.2 p hp]

theorem placeFirst_spec (ps : List Post) (pool : Pool) :
    let r := placeFirst ps pool
    (r.1.toList ++ r.2.map Prod.fst).Perm (pool.map Prod.fst) ∧ ∀ a, r.1 = some a → groupBlock a ps = none := by
  induction pool with
  | nil => simp [placeFirst]
  | cons x pool ih =>
    obtain ⟨a, w⟩ := x
    simp only [placeFirst]
    split
    · rename_i h; simp [h]
    · refine ⟨?_, ih.2⟩
      simp only [List.map_cons]
      exact List.perm_middle.trans (ih.1.cons a)

theorem risky_fits {a : Ad} {p : Post} (h : p.risky = false) (b : pairBlock a [p] = none) : compatible a p = true := by
  apply compatible_iff.mpr
  simp only [Post.risky, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> simp [h, b]

theorem followLoop_spec (s : Nat) (us : List (List Post)) (gap : Nat) (pool : Pool) (m : Nat)
    (ne : ∀ u ∈ us, u ≠ []) :
    let r := followLoop s us gap pool m
    r.rows.map Prod.fst = us ∧
    (r.rows.filterMap Prod.snd ++ r.pool.map Prod.fst).Perm (pool.map Prod.fst) ∧
    Guard Fits none (r.rows.flatMap rowItems) := by
  induction us generalizing gap pool m with
  | nil => simp [followLoop, Guard]
  | cons u us ih =>
    cases us with
    | nil => simp only [followLoop]; exact ⟨rfl, by simp, by simpa [rowItems] using Guard.plain _ _⟩
    | cons v us =>
      have ne' : ∀ w ∈ v :: us, w ≠ [] := fun w hw => ne w (List.mem_cons_of_mem _ hw)
      have quiet : ∀ gap pool m, let r := followLoop s (v :: us) gap pool m
          ((u, (none : Option Ad)) :: r.rows).map Prod.fst = u :: v :: us ∧
          (((u, (none : Option Ad)) :: r.rows).filterMap Prod.snd ++ r.pool.map Prod.fst).Perm (pool.map Prod.fst) ∧
          Guard Fits none (((u, (none : Option Ad)) :: r.rows).flatMap rowItems) := by
        intro gap pool m
        obtain ⟨a, b, c⟩ := ih gap pool m ne'
        exact ⟨by simp [a], by simpa using b, by
          simp only [List.flatMap_cons, rowItems, Option.map_none, Option.toList_none, List.append_nil]
          exact Guard.plain_append _ c _⟩
      simp only [followLoop]
      split
      · split
        · exact quiet _ _ _
        · rename_i calm
          have pf := placeFirst_spec (u ++ v) pool
          split
          · rename_i a pool' h
            rw [h] at pf
            obtain ⟨i1, i2, i3⟩ := ih 0 pool' m ne'
            refine ⟨by simp [i1], ?_, ?_⟩
            · refine List.Perm.trans ?_ pf.1
              simpa using i2
            · have block := groupBlock_none (pf.2 a rfl)
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false] at calm
              obtain ⟨p, hp⟩ : ∃ p, u.getLast? = some p := by
                cases h : u.getLast? with
                | none => exact absurd (List.getLast?_eq_none_iff.mp h) (ne u (by simp))
                | some p => exact ⟨p, rfl⟩
              obtain ⟨u', eu⟩ := List.getLast?_eq_some_iff.mp hp
              cases hv : v with
              | nil => exact absurd hv (ne v (by simp))
              | cons q v' =>
                -- the next row starts with `q`
                cases hr : (followLoop s (v :: us) 0 pool' m).rows with
                | nil => rw [hr] at i1; simp at i1
                | cons row rows =>
                  rw [hr] at i1 i3
                  simp only [List.map_cons, List.cons.injEq] at i1
                  have start : ∃ rest, (row :: rows).flatMap rowItems = .post q :: rest := by
                    refine ⟨plain v' ++ (row.2.map Item.ad).toList ++ rows.flatMap rowItems, ?_⟩
                    simp [List.flatMap_cons, rowItems, i1.1, hv, plain]
                  obtain ⟨rest, er⟩ := start
                  rw [er] at i3
                  rw [← hv, hr]
                  simp only [List.flatMap_cons] at er ⊢
                  rw [er]
                  simp only [rowItems, Option.map_some, Option.toList_some, eu, plain, List.map_append, List.map_cons,
                    List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
                  apply Guard.plain_append
                  have hpu : p ∈ u := by simp [eu]
                  have hqv : q ∈ v := by simp [hv]
                  exact ⟨⟨risky_fits (calm.1 p hpu) (block p (by simp [hpu])),
                    risky_fits (calm.2 q hqv) (block q (by simp [hqv]))⟩, i3⟩
          · rename_i pool' h
            rw [h] at pf
            obtain ⟨a, b, c⟩ := quiet (gap+1) pool' m
            exact ⟨a, b.trans (by simpa using pf.1), c⟩
      · exact quiet _ _ _

theorem rows_items (rows : List (List Post × Option Ad)) :
    postsOf (rows.flatMap rowItems) = (rows.map Prod.fst).flatten ∧
    adsOf (rows.flatMap rowItems) = rows.filterMap Prod.snd ∧ Organic (rows.flatMap rowItems) := by
  induction rows with
  | nil => simp [Organic]
  | cons r rows ih =>
    obtain ⟨u, a⟩ := r
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · cases a <;> simp [rowItems, i1]
    · cases a <;> simp [rowItems, i2]
    · intro x hx
      simp only [List.flatMap_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [rowItems, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Organic.plain _ x hx
        · cases a <;> simp at hx; exact Or.inr ⟨_, hx⟩
      · exact i3 x hx

/-- The Following blender keeps posts in order, whole conversations included, and
never splits a unit. It reports every ad it does not show. -/
theorem following_spec (least size : Nat) (ps : List Post) (ads : List Ad) :
    let r := following least size ps ads
    Blended Fits size ps ads r.1 ∧ Accounted ads r.1 r.2 ∧ postsOf r.1 <+: ps := by
  unfold following
  split
  · exact ⟨.plain _ (.refl _), .none_shown _ _ _, by simp⟩
  · simp only
    obtain ⟨uf, un⟩ := units_flatten ps
    generalize hr : followLoop _ _ _ _ _ = r
    obtain ⟨a, b, c⟩ : _ := hr ▸ followLoop_spec (requested ads) (units ps)
      (requested ads - min (max ((ads.head?.map Ad.pos).getD 1).toNat 1) (requested ads)) (ads.map (·, none)) 0 un
    obtain ⟨i1, i2, i3⟩ := rows_items r.rows
    rw [a, uf] at i1
    have b' : (r.rows.filterMap Prod.snd ++ r.pool.map Prod.fst).Perm ads := by
      simpa [List.map_map, Function.comp_def] using b
    refine ⟨Blended.finish i3 (by rw [i1]; exact .refl _) (by rw [i2]; exact ⟨_, b'⟩) c, ?_, ?_⟩
    · have f := finish_ads size (r.rows.flatMap rowItems)
      rw [i2] at f
      refine List.Perm.trans ?_ b'
      simp only [List.map_append, List.map_map]
      rw [show (Prod.fst ∘ fun x : Ad × Option Why => (x.1, x.2.getD (if 0 < r.medium then Why.noEligible else .spacingCap)))
        = Prod.fst from rfl]
      rw [List.perm_iff_count] at f ⊢
      intro z
      have := f z
      simp only [List.count_append] at this ⊢; omega
    · have := finish_posts size (r.rows.flatMap rowItems)
      rwa [i1] at this

/-! ### Plans: `assemble` cannot duplicate or lose an item, whatever the plan -/

theorem cell_set {α} {c : List (Option α)} {i : Nat} {x : α} (h : c[i]? = some (some x)) :
    (x :: (c.set i none).filterMap id).Perm (c.filterMap id) := by
  induction c generalizing i with
  | nil => simp at h
  | cons a c ih =>
    cases i with
    | zero => simp at h; subst h; simp
    | succ i =>
      simp at h
      have := ih h
      cases a with
      | none => simpa using this
      | some a =>
        simp only [List.set_cons_succ, List.filterMap_cons, id] at this ⊢
        exact (List.Perm.swap a x _).trans (this.cons a)

theorem takeCell_perm {α} (c : List (Option α)) (i : Nat) :
    ((takeCell c i).1.toList ++ (takeCell c i).2.filterMap id).Perm (c.filterMap id) := by
  unfold takeCell
  cases h : c[i]? with
  | none => rw [List.set_eq_of_length_le (List.getElem?_eq_none_iff.mp h)]; simp
  | some v => cases v with
    | none =>
      have : c.set i none = c := by
        apply List.ext_getElem?
        intro j
        by_cases e : i = j
        · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1, h]
        · rw [List.getElem?_set_ne e]
      simp [this]
    | some x => simpa using cell_set h

theorem layPlan_bag (plan : List (Nat × Nat)) (order : List Nat) (i : Nat) (pc : List (Option Post))
    (ac : List (Option Ad)) :
    let xs := layPlan plan order i pc ac
    SubBag (postsOf xs) (pc.filterMap id) ∧ SubBag (adsOf xs) (ac.filterMap id) ∧ Organic xs := by
  induction order generalizing i pc ac with
  | nil => exact ⟨⟨pc.filterMap id, by simp [layPlan]⟩, ⟨ac.filterMap id, by simp [layPlan]⟩, by simp [layPlan, Organic]⟩
  | cons p order ih =>
    obtain ⟨t, tp, body⟩ : ∃ t : Option Ad × List (Option Ad),
        (t.1.toList ++ t.2.filterMap id).Perm (ac.filterMap id) ∧
        layPlan plan (p :: order) i pc ac = (t.1.map Item.ad).toList ++ ((takeCell pc p).1.map Item.post).toList ++
          layPlan plan order (i+1) (takeCell pc p).2 t.2 := by
      refine ⟨_, ?_, by rw [layPlan]⟩
      split
      · exact takeCell_perm ac _
      · simp
    simp only [body]
    have up := takeCell_perm pc p
    obtain ⟨⟨r1, h1⟩, ⟨r2, h2⟩, h3⟩ := ih (i+1) (takeCell pc p).2 t.2
    refine ⟨⟨r1, ?_⟩, ⟨r2, ?_⟩, ?_⟩
    · have : postsOf ((t.1.map Item.ad).toList ++ ((takeCell pc p).1.map Item.post).toList ++
          layPlan plan order (i+1) (takeCell pc p).2 t.2) =
          (takeCell pc p).1.toList ++ postsOf (layPlan plan order (i+1) (takeCell pc p).2 t.2) := by
        cases t.1 <;> cases (takeCell pc p).1 <;> simp
      rw [this, List.append_assoc]
      exact (h1.append_left _).trans up
    · have : adsOf ((t.1.map Item.ad).toList ++ ((takeCell pc p).1.map Item.post).toList ++
          layPlan plan order (i+1) (takeCell pc p).2 t.2) =
          t.1.toList ++ adsOf (layPlan plan order (i+1) (takeCell pc p).2 t.2) := by
        cases t.1 <;> cases (takeCell pc p).1 <;> simp
      rw [this, List.append_assoc]
      exact (h2.append_left _).trans tp
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨b, _, rfl⟩ : ∃ b, t.1 = some b ∧ Item.ad b = x := by simpa using hx
        exact Or.inr ⟨b, rfl⟩
      · obtain ⟨b, _, rfl⟩ : ∃ b, (takeCell pc p).1 = some b ∧ Item.post b = x := by simpa using hx
        exact Or.inl ⟨b, rfl⟩
      · exact h3 x hx

theorem cutLate_perm (len : Nat) (plan : List (Nat × Nat)) (c : List (Option Ad)) :
    ((cutLate len plan c).1.map Prod.fst ++ (cutLate len plan c).2.filterMap id).Perm (c.filterMap id) := by
  induction plan generalizing c with
  | nil => simp [cutLate]
  | cons x plan ih =>
    obtain ⟨i, a⟩ := x
    simp only [cutLate]
    split
    · exact ih c
    · refine List.Perm.trans ?_ (takeCell_perm c a)
      have := (ih (takeCell c a).2).append_left (takeCell c a).1.toList
      refine List.Perm.trans (.of_eq ?_) this
      cases (takeCell c a).1 <;> simp

/-- This covers every plan, including whatever the `least_movement` search returns. -/
theorem assemble_bag (ps : List Post) (ads : List Ad) (order : List Nat) (plan : List (Nat × Nat)) (size : Nat) :
    let r := assemble ps ads order plan size
    Organic r.1 ∧ SubBag (postsOf r.1) ps ∧ SubBag (adsOf r.1 ++ r.2.map Prod.fst) ads ∧ r.1.length ≤ size := by
  simp only [assemble]
  generalize hc : cutLate order.length plan (ads.map some) = c
  have cp : (c.1.map Prod.fst ++ c.2.filterMap id).Perm ads := by
    rw [← hc]; simpa [List.filterMap_map] using cutLate_perm order.length plan (ads.map some)
  obtain ⟨h1, ⟨r, h2⟩, h3⟩ := layPlan_bag plan order 0 (ps.map some) c.2
  refine ⟨finish_organic h3, ?_, ?_, (finish_prefix _ _).choose_spec.2.1⟩
  · refine (SubBag.of_sublist (finish_posts _ _).sublist).trans ?_
    simpa [List.filterMap_map] using h1
  · refine ⟨r, List.Perm.trans ?_ cp⟩
    have f := finish_ads size (layPlan plan order 0 (ps.map some) c.2)
    simp only [List.map_append]
    rw [List.perm_iff_count] at f h2 ⊢
    intro z
    have := f z; have := h2 z
    simp only [List.count_append] at *; omega

/-! ### `slot_spread`: where the slots fall -/

theorem slotsFrom_spec (step late n k i : Nat) :
    let xs := slotsFrom step late n k i
    xs.length = n ∧ xs.Pairwise (fun a b => a + step ≤ b) ∧
      ∀ x ∈ xs, i ≤ x ∧ x + (k - late) ≤ i + (n - 1) * step + ((k + n - 1) - late) := by
  induction n generalizing k i with
  | zero => simp [slotsFrom]
  | succ n ih =>
    simp only [slotsFrom]
    obtain ⟨h1, h2, h3⟩ := ih (k+1) (i + step + if late ≤ k then 1 else 0)
    refine ⟨by simp [h1], List.pairwise_cons.mpr ⟨fun x hx => by have := (h3 x hx).1; omega, h2⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Nat.le_refl _, ?_⟩; simp only [Nat.add_sub_cancel]
      have : 0 ≤ n * step := Nat.zero_le _
      omega
    · have n0 : 0 < n := by rw [← h1]; exact List.length_pos_of_mem hx
      have := h3 x hx
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.succ_mul] at this ⊢
      split at this <;> omega

theorem spread_fit {m sp room s x d r : Nat} (hm : 1 < m) (fit : (m - 1) * sp ≤ room)
    (dm : m * d + r = room - (m - 1) * sp) (lt : r < m)
    (b : x + (0 - (m - r)) ≤ s + (m - 1) * (sp + d) + ((0 + m - 1) - (m - r))) : x ≤ s + room := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.succ_mul] at *
  generalize t * d = e at *
  generalize t * sp = f at *
  omega

/-- Usable slots: at least three posts apart, with a post on each side in view. -/
def GoodSlots (shown : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (fun a b => a + 3 ≤ b) ∧ ∀ x ∈ xs, x + 2 ≤ shown

theorem spreadSlots_good (slots spacing shown start : Nat) :
    GoodSlots shown (spreadSlots slots spacing shown start) ∧ (spreadSlots slots spacing shown start).length ≤ slots := by
  unfold spreadSlots
  split
  · exact ⟨⟨by simp, by simp⟩, by simp⟩
  · rename_i hs
    simp only
    generalize hr : shown - start - 2 = room
    generalize hm : min slots (room / 3 + 1) = m
    generalize hsp : (if m ≤ 1 then spacing else max (min spacing (room / (m - 1))) 3) = sp
    obtain ⟨h1, h2, h3⟩ := slotsFrom_spec (sp + (room - (m - 1) * sp) / m) (m - (room - (m - 1) * sp) % m) m 0 start
    have le : m ≤ slots := by omega
    refine ⟨?_, by rw [h1]; exact le⟩
    by_cases one : m ≤ 1
    · constructor
      · match hx : slotsFrom (sp + (room - (m - 1) * sp) / m) (m - (room - (m - 1) * sp) % m) m 0 start with
        | [] => simp
        | [_] => simp
        | _ :: _ :: _ => rw [hx] at h1; simp at h1; omega
      · intro x hx
        have := (h3 x hx).2
        have z : m - 1 = 0 := by omega
        rw [z] at this
        simp only [Nat.zero_mul] at this
        omega
    · have sp3 : 3 ≤ sp := by rw [← hsp, ite_eq_right one]; omega
      have fit : (m - 1) * sp ≤ room := by
        rw [← hsp, ite_eq_right one]
        rcases Nat.le_total (min spacing (room / (m - 1))) 3 with h | h
        · rw [Nat.max_eq_right h]; omega
        · rw [Nat.max_eq_left h]
          exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) (Nat.mul_div_le _ _)
      constructor
      · exact h2.imp fun h => Nat.le_trans (Nat.add_le_add_left (Nat.le_trans sp3 (Nat.le_add_right _ _)) _) h
      · intro x hx
        have b := (h3 x hx).2
        have := spread_fit (by omega) fit (Nat.div_add_mod (room - (m - 1) * sp) m)
          (Nat.mod_lt (room - (m - 1) * sp) (show 0 < m by omega)) b
        omega

theorem Load.slots_good (l : Load) (count spacing shown : Nat) :
    GoodSlots shown (l.slots count spacing shown) ∧ (l.slots count spacing shown).length ≤ count := by
  unfold Load.slots
  split
  · simp only
    split
    · exact ⟨⟨by simp, by simp⟩, by simp⟩
    · have := spreadSlots_good (min (l.kept count) count) spacing shown l.first
      exact ⟨this.1, by omega⟩
  · obtain ⟨⟨g1, g2⟩, g3⟩ := spreadSlots_good count spacing shown l.first
    have sub : (((spreadSlots count spacing shown l.first).zipIdx.filter fun x => l.keep x.2).map Prod.fst).Sublist
        (spreadSlots count spacing shown l.first) := by
      conv => rhs; rw [← List.zipIdx_map_fst 0 (spreadSlots count spacing shown l.first)]
      exact List.filter_sublist.map _
    exact ⟨⟨g1.sublist sub, fun x hx => g2 x (sub.mem hx)⟩, Nat.le_trans sub.length_le g3⟩

/-! ### `slot_spread`: who sits where -/

def at? (ps : List Post) (organic : List Nat) (i : Nat) : Option Post := organic[i]?.bind (ps[·]?)

theorem pick_spec {ps st a i ex low r} (h : pick ps st a i ex low = some r) :
    r ∉ st.used ∧ r ∉ ex ∧ ∃ p, at? ps st.organic r = some p ∧ compatible a p = true := by
  have key : ∀ low, (nearby i st.organic.length).find? (fun i => !st.used.contains i && !ex.contains i &&
      (!low || isLowAt ps st.organic i) && fits ps st.organic a i) = some r →
      r ∉ st.used ∧ r ∉ ex ∧ ∃ p, at? ps st.organic r = some p ∧ compatible a p = true := by
    intro low h
    have := List.find?_some h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, fits,
      Option.any_eq_true] at this
    exact ⟨this.1.1.1, this.1.1.2, this.2⟩
  unfold pick at h
  simp only at h
  split at h
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · exact key _ h
    · exact key _ h
  · exact key _ h

theorem at?_lt {ps organic i p} (h : at? ps organic i = some p) : i < organic.length := by
  unfold at? at h
  cases e : organic[i]? with
  | none => simp [e] at h
  | some v => exact (List.getElem?_eq_some_iff.mp e).1

structure AssignInv (ps : List Post) (ads : List Ad) (slots : List Nat) (st : Assign) (done : List Ad) : Prop where
  perm : st.organic.Perm (List.range ps.length)
  len : st.placed.length ≤ slots.length
  inc : st.placed.Pairwise (· < ·)
  bound : ∀ j ∈ st.placed, j < done.length
  used : ∀ k i : Nat, k < st.placed.length → slots[k]? = some i → i ∈ st.used ∧ i + 1 ∈ st.used
  ok : ∀ k j i : Nat, st.placed[k]? = some j → slots[k]? = some i →
    ∃ a p q, ads[j]? = some a ∧ at? ps st.organic i = some p ∧ at? ps st.organic (i+1) = some q ∧ Fits a p q
  acc : (st.placed.filterMap (ads[·]?) ++ st.drops.map Prod.fst).Perm done

theorem AssignInv.drop {ps ads slots st done} (h : AssignInv ps ads slots st done) (a : Ad) (w : Why) :
    AssignInv ps ads slots (st.drop a w) (done ++ [a]) :=
  { h with
    bound := fun j hj => by have := h.bound j hj; simp; omega
    acc := by
      simp only [Assign.drop, List.map_append, List.map_cons, List.map_nil]
      rw [← List.append_assoc]; exact h.acc.append_right _ }

theorem assignStep_inv {ps ads slots st done rest a} (e : ads = done ++ a :: rest)
    (good : GoodSlots ps.length slots) (h : AssignInv ps ads slots st done) (w : Why) (later : Nat) :
    AssignInv ps ads slots (assignStep ps slots w st done.length a later) (done ++ [a]) := by
  unfold assignStep
  split
  · exact h.drop a _
  · rename_i above hs
    split
    · exact h.drop a _
    · split
      · exact h.drop a _
      · simp only
        split
        · exact h.drop a _
        · rename_i first h1
          split
          · exact h.drop a _
          · rename_i second h2
            obtain ⟨u1, x1, p, hp, cp⟩ := pick_spec h1
            obtain ⟨u2, x2, q, hq, cq⟩ := pick_spec h2
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at x1 x2
            obtain ⟨sl, se⟩ := List.getElem?_eq_some_iff.mp hs
            have len : st.organic.length = ps.length := by simpa using h.perm.length_eq
            have fitIn := good.2 above (by rw [← se]; exact List.getElem_mem _)
            have l1 := at?_lt hp
            have l2 := at?_lt hq
            have get : ∀ k, (swap (swap st.organic above first) (above+1) second)[k]? =
                if k = second then (swap st.organic above first)[above+1]?
                else if k = above+1 then (swap st.organic above first)[second]? else (swap st.organic above first)[k]? :=
              fun k => swap_get _ _ _ k (by rw [swap_length]; omega) (by rw [swap_length]; omega)
            have get1 : ∀ k, (swap st.organic above first)[k]? =
                if k = first then st.organic[above]? else if k = above then st.organic[first]? else st.organic[k]? :=
              fun k => swap_get _ _ _ k (by omega) l1
            have gA : (swap (swap st.organic above first) (above+1) second)[above]? = st.organic[first]? := by
              rw [get, ite_eq_right (Ne.symm x2.1), ite_eq_right (by omega), get1]
              split
              · rename_i ef; rw [ef]
              · simp
            have gB : (swap (swap st.organic above first) (above+1) second)[above+1]? = st.organic[second]? := by
              rw [get]
              have : (swap st.organic above first)[second]? = st.organic[second]? := by
                rw [get1, ite_eq_right x2.2, ite_eq_right x2.1]
              split
              · rename_i es; rw [es]; exact this
              · simpa using this
            have gO : ∀ k, k ≠ above → k ≠ above + 1 → k ≠ first → k ≠ second →
                (swap (swap st.organic above first) (above+1) second)[k]? = st.organic[k]? := by
              intro k n1 n2 n3 n4
              rw [get, ite_eq_right n4, ite_eq_right n2, get1, ite_eq_right n3, ite_eq_right n1]
            constructor
            · exact ((swap_perm _ _ _).trans (swap_perm _ _ _)).trans h.perm
            · simp; omega
            · rw [List.pairwise_append]
              refine ⟨h.inc, by simp, ?_⟩
              intro x hx y hy
              simp only [List.mem_singleton] at hy
              rw [hy]; exact h.bound x hx
            · intro j hj
              rcases List.mem_append.mp hj with hj | hj
              · have := h.bound j hj; simp; omega
              · simp only [List.mem_singleton] at hj; simp [hj]
            · intro k i hk hi
              simp only [List.length_append, List.length_cons, List.length_nil] at hk
              by_cases ek : k = st.placed.length
              · rw [ek, hs] at hi; simp at hi; simp [hi]
              · have := h.used k i (by omega) hi
                exact ⟨List.mem_append_left _ this.1, List.mem_append_left _ this.2⟩
            · intro k j i hk hi
              by_cases ek : k = st.placed.length
              · subst ek
                simp only [List.getElem?_concat_length, Option.some.injEq] at hk
                rw [hs] at hi; simp only [Option.some.injEq] at hi
                subst hk; subst hi
                refine ⟨a, p, q, by simp [e], ?_, ?_, cp, cq⟩
                · unfold at?; rw [gA]; exact hp
                · unfold at?; rw [gB]; exact hq
              · have kl : k < st.placed.length := by
                  have := (List.getElem?_eq_some_iff.mp hk).1
                  simp at this; omega
                rw [List.getElem?_append_left kl] at hk
                obtain ⟨b, p', q', e1, e2, e3, e4⟩ := h.ok k j i hk hi
                obtain ⟨ui, uj⟩ := h.used k i kl hi
                obtain ⟨il, ie⟩ := List.getElem?_eq_some_iff.mp hi
                have gap := List.pairwise_iff_getElem.mp good.1 k st.placed.length il sl kl
                rw [ie, se] at gap
                refine ⟨b, p', q', e1, ?_, ?_, e4⟩
                · unfold at?
                  rw [gO i (by omega) (by omega) (fun x => u1 (x ▸ ui)) (fun x => u2 (x ▸ ui))]; exact e2
                · unfold at?
                  rw [gO (i+1) (by omega) (by omega) (fun x => u1 (x ▸ uj)) (fun x => u2 (x ▸ uj))]; exact e3
            · simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
              have : ads[done.length]? = some a := by simp [e]
              rw [this]
              refine List.Perm.trans ?_ (h.acc.append_right [a])
              simp only [List.append_assoc]
              exact List.perm_append_comm.append_left _

theorem assignLoop_inv {ps ads slots} (good : GoodSlots ps.length slots) (w : Why) (as : List Ad) (st : Assign)
    (done : List Ad) (e : ads = done ++ as) (h : AssignInv ps ads slots st done) :
    AssignInv ps ads slots (assignLoop ps slots w as done.length st) ads := by
  induction as generalizing st done with
  | nil => simp at e; rw [e] at h ⊢; exact h
  | cons a as ih =>
    have := ih (assignStep ps slots w st done.length a (as.countP Ad.sensitive)) (done ++ [a]) (by simp [e])
      (assignStep_inv e good h w _)
    simpa [assignLoop] using this

/-! ### A valid plan is laid out exactly -/

theorem adAt_sorted (pre pl : List (Nat × Nat)) (i : Nat) (hp : ∀ x ∈ pre, x.1 < i)
    (inc : (pl.map Prod.fst).Pairwise (· < ·)) (lo : ∀ x ∈ pl, i ≤ x.1) :
    adAt (pre ++ pl) i = match pl with | (g, a) :: _ => if g = i then some a else none | [] => none := by
  have hn : pre.reverse.find? (·.1 == i) = none := by
    rw [List.find?_eq_none]; intro x hx; have := hp x (by simpa using hx); simp; omega
  unfold adAt
  rw [List.reverse_append, List.find?_append, hn]
  cases pl with
  | nil => simp
  | cons g gs =>
    obtain ⟨g, a⟩ := g
    simp only [List.map_cons, List.pairwise_cons] at inc
    have : gs.reverse.find? (·.1 == i) = none := by
      rw [List.find?_eq_none]; intro x hx
      have := inc.1 x.1 (List.mem_map_of_mem (by simpa using hx))
      have := lo (g, a) (by simp)
      simp only at *; simp; omega
    rw [List.reverse_cons, List.find?_append, this]
    by_cases eg : g = i <;> simp [eg]

theorem layPlan_eq (P : Nat → Post) (A : Nat → Ad) (order : List Nat) (i : Nat) (pc : List (Option Post))
    (ac : List (Option Ad)) (pre pl : List (Nat × Nat)) (hp : ∀ x ∈ pre, x.1 < i)
    (inc : (pl.map Prod.fst).Pairwise (· < ·)) (lo : ∀ x ∈ pl, i ≤ x.1) (nd : (pl.map Prod.snd).Nodup)
    (hA : ∀ x ∈ pl, ac[x.2]? = some (some (A x.2))) (no : order.Nodup)
    (hP : ∀ p ∈ order, pc[p]? = some (some (P p))) :
    layPlan (pre ++ pl) order i pc ac = weaveAt (order.map P) i (pl.map fun x => (x.1, A x.2)) := by
  induction order generalizing i pc ac pre pl with
  | nil => rfl
  | cons p order ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp no
    have hp0 := hP p List.mem_cons_self
    have tp : takeCell pc p = (some (P p), pc.set p none) := by simp [takeCell, hp0]
    have hP' : ∀ q ∈ order, (pc.set p none)[q]? = some (some (P q)) := by
      intro q hq
      rw [List.getElem?_set_ne (by rintro rfl; exact n1 hq)]; exact hP q (List.mem_cons_of_mem _ hq)
    simp only [layPlan]
    rw [adAt_sorted pre pl i hp inc lo, tp]
    cases pl with
    | nil =>
      simp only [List.map_cons, List.map_nil, weaveAt, Option.map_none, Option.toList_none, Option.map_some,
        Option.toList_some, List.nil_append, List.cons_append, List.cons.injEq, true_and]
      exact ih (i+1) _ _ pre [] (fun x hx => by have := hp x hx; omega) (by simp) (by simp) (by simp) (by simp) n2 hP'
    | cons g gs =>
      obtain ⟨g, a⟩ := g
      have inc' := inc
      have nd' := nd
      simp only [List.map_cons, List.pairwise_cons, List.nodup_cons] at inc' nd'
      simp only [List.map_cons, weaveAt]
      by_cases eg : g = i
      · subst eg
        have ta : takeCell ac a = (some (A a), ac.set a none) := by
          have := hA (g, a) (by simp); simp only at this; simp [takeCell, this]
        simp only [ite_true, ta, Option.map_some, Option.toList_some, List.cons_append, List.nil_append,
          List.cons.injEq, true_and]
        rw [show pre ++ (g, a) :: gs = (pre ++ [(g, a)]) ++ gs by simp]
        refine ih (g+1) _ _ (pre ++ [(g, a)]) gs ?_ inc'.2 ?_ nd'.2 ?_ n2 hP'
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · have := hp x hx; omega
          · simp only [List.mem_singleton] at hx; simp [hx]
        · intro x hx; have := inc'.1 x.1 (List.mem_map_of_mem hx); omega
        · intro x hx
          rw [List.getElem?_set_ne (by intro y; exact nd'.1 (by rw [y]; exact List.mem_map_of_mem hx))]
          exact hA x (List.mem_cons_of_mem _ hx)
      · simp only [ite_eq_right eg, Option.map_none, Option.toList_none, Option.map_some, Option.toList_some, List.nil_append,
          List.cons_append, List.cons.injEq, true_and]
        have := ih (i+1) (pc.set p none) ac pre ((g, a) :: gs) (fun x hx => by have := hp x hx; omega) inc ?_ nd hA n2 hP'
        · simpa using this
        · intro x hx
          have l0 := lo (g, a) (by simp)
          rcases List.mem_cons.mp hx with rfl | hx
          · simp only at *; omega
          · have := inc'.1 x.1 (List.mem_map_of_mem hx); simp only at *; omega

theorem cutLate_none (len : Nat) (plan : List (Nat × Nat)) (c : List (Option Ad)) (h : ∀ x ∈ plan, x.1 < len) :
    cutLate len plan c = ([], c) := by
  induction plan with
  | nil => rfl
  | cons x plan ih =>
    obtain ⟨i, a⟩ := x
    have := h (i, a) (by simp)
    simp only at this
    simp only [cutLate, ite_eq_left this]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- At least `n` other items between two ads. -/
def Spaced (n : Nat) : Nat → List Item → Prop
  | _, [] => True
  | k, x :: xs => if isAd x then k = 0 ∧ Spaced n n xs else Spaced n (k - 1) xs

theorem Spaced.prefix {n k : Nat} {xs ys : List Item} (h : Spaced n k (xs ++ ys)) : Spaced n k xs := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.cons_append, Spaced] at h ⊢
    split at h <;> rename_i hx <;> simp only [hx, ite_true, Bool.false_eq_true, ite_false]
    · exact ⟨h.1, ih h.2⟩
    · exact ih h

theorem weaveAt_spaced (n : Nat) (ps : List Post) (i k : Nat) (gs : List (Nat × Ad)) (hn : 0 < n)
    (inc : (gs.map Prod.fst).Pairwise (fun a b => a + n ≤ b)) (lo : ∀ g ∈ gs, i + k ≤ g.1) :
    Spaced n k (weaveAt ps i gs) := by
  induction ps generalizing i k gs with
  | nil => trivial
  | cons p ps ih =>
    cases gs with
    | nil => simpa [weaveAt, Spaced, isAd] using ih (i+1) (k-1) [] (by simp) (by simp)
    | cons g gs =>
      obtain ⟨g, a⟩ := g
      have l0 := lo (g, a) (by simp)
      simp only at l0
      have inc' := inc
      simp only [List.map_cons, List.pairwise_cons] at inc'
      simp only [weaveAt]
      split
      · simp only [Spaced, isAd, ite_true, Bool.false_eq_true, ite_false]
        refine ⟨by omega, ih (i+1) (n-1) gs inc'.2 ?_⟩
        intro x hx; have := inc'.1 x.1 (List.mem_map_of_mem hx); omega
      · simp only [Spaced, isAd, Bool.false_eq_true, ite_false]
        refine ih (i+1) (k-1) ((g, a) :: gs) inc ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only; omega
        · have := inc'.1 x.1 (List.mem_map_of_mem hx); omega

theorem Spaced.plain (n k : Nat) (ps : List Post) : Spaced n k (Delivery.plain ps) := by
  induction ps generalizing k with
  | nil => trivial
  | cons p ps ih => simpa [Delivery.plain, Spaced, isAd] using ih (k-1)

theorem map_eq_lookup {ads : List Ad} {A : Nat → Ad} {js : List Nat} (h : ∀ j ∈ js, ads[j]? = some (A j)) :
    js.map A = js.filterMap (ads[·]?) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.map_cons, List.filterMap_cons, h j (by simp), ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem eq_lookup_range (ads : List Ad) : ads = (List.range ads.length).filterMap (ads[·]?) := by
  induction ads with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map, List.cons.injEq, true_and]
    conv => lhs; rw [ih]
    apply congrArg (fun f => List.filterMap f _); funext i; simp

theorem increasing_sublist {n : Nat} {js : List Nat} (hj : js.Pairwise (· < ·)) (hb : ∀ j ∈ js, j < n) :
    js.Sublist (List.range n) := by
  have : js = (List.range n).filter (js.contains ·) := by
    apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega) hj
      (List.Pairwise.filter _ List.pairwise_lt_range)
    rw [List.perm_ext_iff_of_nodup (hj.imp fun h => by omega) (List.nodup_range.filter _)]
    intro a; simp; exact hb a
  rw [this]; exact List.filter_sublist

/-- The default For You blender. Every ad shown has a compatible post directly above
and below, consecutive ads have at least three posts between them, ads keep their
ranking order, and each requested ad is shown or reported once. This holds for every
user-load setting. -/
theorem slotSpread_spec (l : Load) (ps : List Post) (ads : List Ad) :
    let r := slotSpread l ps ads
    Blended Fits resultSize ps ads r.1 ∧ Accounted ads r.1 r.2 ∧ Spaced 3 0 r.1 ∧ (adsOf r.1).Sublist ads := by
  unfold slotSpread
  split
  · exact ⟨.plain _ (.refl _), .none_shown _ _ _, .plain _ _ _, by simp⟩
  · simp only
    split
    · exact ⟨.plain _ (.refl _), .none_shown _ _ _, .plain _ _ _, by simp⟩
    · rename_i hc
      generalize min (pageCapacity _ _ _) ads.length = cap at hc ⊢
      generalize min cap (safeSlots ps ads) = count at hc ⊢
      generalize hs : l.slots count _ _ = slots
      have good : GoodSlots ps.length slots := by
        have := (l.slots_good count (l.spacing.getD (requested ads)) (min ps.length (resultSize - count))).1
        rw [hs] at this
        exact ⟨this.1, fun x hx => by have := this.2 x hx; omega⟩
      generalize (if cap ≤ count ∨ slots.length < count then Why.spacingCap else .noEligible) = w
      generalize hst : assignLoop ps slots w ads 0 _ = st
      have inv : AssignInv ps ads slots st ads := by
        rw [← hst]
        exact assignLoop_inv good w ads _ [] rfl
          ⟨.refl _, by simp, by simp, by simp, by simp, by simp, by simp⟩
      split
      · rename_i e
        have e : st.placed = [] := by simpa using e
        have := inv.acc
        rw [e] at this
        exact ⟨.plain _ (.refl _), by simpa [Accounted] using this, .plain _ _ _, by simp⟩
      · let P : Nat → Post := fun i => ps[i]?.getD { id := 0 }
        let A : Nat → Ad := fun i => ads[i]?.getD { id := 0 }
        let plan := st.placed.zipIdx.map fun x => (slots.getD x.2 0 + 1, x.1)
        have len : st.organic.length = ps.length := by simpa using inv.perm.length_eq
        -- each planned ad: slot `k`, with the assignment's promise about it
        have planned : ∀ x ∈ plan, ∃ k i : Nat, st.placed[k]? = some x.2 ∧ slots[k]? = some i ∧ x.1 = i + 1 := by
          intro x hx
          obtain ⟨⟨j, k⟩, hjk, rfl⟩ := List.mem_map.mp hx
          have hk := List.mem_zipIdx_iff_getElem?.mp hjk
          have kl : k < slots.length := by
            have := (List.getElem?_eq_some_iff.mp hk).1; have := inv.len; simp only at *; omega
          exact ⟨k, slots[k], hk, List.getElem?_eq_getElem kl, by simp [kl]⟩
        have fst : plan.map Prod.fst = (slots.take st.placed.length).map (· + 1) := by
          apply List.ext_getElem
          · simp [plan, Nat.min_eq_left inv.len]
          · intro k h1 h2
            simp [plan] at h1 h2 ⊢
            simp [show k < slots.length by omega]
        have incG : (plan.map Prod.fst).Pairwise (fun a b => a + 3 ≤ b) := by
          rw [fst, List.pairwise_map]
          exact (good.1.sublist (List.take_sublist _ _)).imp fun h => by omega
        have inc : (plan.map Prod.fst).Pairwise (· < ·) := incG.imp fun h => by omega
        have snd : plan.map Prod.snd = st.placed := by simp [plan, List.map_map, Function.comp_def]
        have within : ∀ x ∈ plan, x.1 < ps.length := by
          intro x hx
          obtain ⟨k, i, _, hi, e⟩ := planned x hx
          have := good.2 i (List.mem_of_getElem? hi); omega
        have hA : ∀ j ∈ st.placed, ads[j]? = some (A j) := by
          intro j hj
          have := inv.bound j hj
          simp [A, this]
        have hP : ∀ p ∈ st.organic, ps[p]? = some (P p) := by
          intro p hp
          have := inv.perm.mem_iff.mp hp
          simp at this; simp [P, this]
        have nodup : st.organic.Nodup := inv.perm.nodup_iff.mpr List.nodup_range
        have shape : layPlan plan st.organic 0 (ps.map some) (ads.map some) =
            weaveAt (st.organic.map P) 0 (plan.map fun x => (x.1, A x.2)) := by
          have := layPlan_eq P A st.organic 0 (ps.map some) (ads.map some) [] plan (by simp) inc (by simp)
            (by rw [snd]; exact inv.inc.imp fun h => by omega) (by
              intro x hx
              have : x.2 ∈ st.placed := by rw [← snd]; exact List.mem_map_of_mem hx
              simp [hA _ this]) nodup (by intro p hp; simp [hP p hp])
          simpa using this
        have orderPerm : (st.organic.map P).Perm ps := by
          refine (inv.perm.map P).trans (.of_eq ?_)
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp [P, h2]
        have fst' : (plan.map fun x => (x.1, A x.2)).map Prod.fst = plan.map Prod.fst := by
          simp [List.map_map, Function.comp_def]
        have shown : adsOf (weaveAt (st.organic.map P) 0 (plan.map fun x => (x.1, A x.2))) =
            st.placed.filterMap (ads[·]?) := by
          rw [weaveAt_ads _ _ _ (by rw [fst']; exact inc) (by simp) (by
            intro g hg
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
            have := within x hx; simp [len]; exact this)]
          rw [show (plan.map fun x => (x.1, A x.2)).map Prod.snd = (plan.map Prod.snd).map A by
            simp [List.map_map, Function.comp_def], snd]
          exact map_eq_lookup hA
        have order : (st.placed.filterMap (ads[·]?)).Sublist ads := by
          conv => rhs; rw [eq_lookup_range ads]
          apply List.Sublist.filterMap
          exact increasing_sublist inv.inc inv.bound
        have cut : cutLate st.organic.length plan (ads.map some) = ([], ads.map some) :=
          cutLate_none _ _ _ (by rw [len]; exact within)
        have body : assemble ps ads st.organic plan resultSize =
            finish resultSize (weaveAt (st.organic.map P) 0 (plan.map fun x => (x.1, A x.2))) := by
          simp only [assemble, cut, shape, List.nil_append]
        show Blended _ _ _ _ (assemble ps ads st.organic plan resultSize).1 ∧
          Accounted ads (assemble ps ads st.organic plan resultSize).1
            (st.drops ++ (assemble ps ads st.organic plan resultSize).2) ∧
          Spaced 3 0 (assemble ps ads st.organic plan resultSize).1 ∧
          (adsOf (assemble ps ads st.organic plan resultSize).1).Sublist ads
        rw [body]
        refine ⟨Blended.finish (weaveAt_organic _ _ _) ?_ ?_ ?_, ?_, ?_, ?_⟩
        · rw [weaveAt_posts]; exact .of_perm orderPerm
        · rw [shown]; exact .of_sublist order
        · refine weaveAt_guard (st.organic.map P) [] _ rfl _ (by rw [fst']; exact inc) (by simp) ?_
          intro g hg q hq
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
          obtain ⟨k, i, hk, hi, e⟩ := planned x hx
          obtain ⟨a, p, q', e1, e2, e3, e4⟩ := inv.ok k x.2 i hk hi
          have get : ∀ i p, at? ps st.organic i = some p → (st.organic.map P)[i]? = some p := by
            intro i p h
            unfold at? at h
            cases ho : st.organic[i]? with
            | none => simp [ho] at h
            | some v => simp [ho] at h; simp [ho, P, h]
          have ea : A x.2 = a := by simp [A, e1]
          have eq : q = q' := by
            have := get _ _ e3; simp only [e] at hq; rw [hq] at this; simpa using this
          simp only [e, Nat.add_sub_cancel]
          exact ⟨p, by omega, get _ _ e2, by rw [ea, eq]; exact e4⟩
        · have f := finish_ads resultSize (weaveAt (st.organic.map P) 0 (plan.map fun x => (x.1, A x.2)))
          rw [shown] at f
          refine List.Perm.trans ?_ inv.acc
          simp only [List.map_append]
          rw [List.perm_iff_count] at f ⊢
          intro z
          have := f z
          simp only [List.count_append] at this ⊢; omega
        · obtain ⟨rest, e, _⟩ := finish_prefix resultSize (weaveAt (st.organic.map P) 0 (plan.map fun x => (x.1, A x.2)))
          have := weaveAt_spaced 3 (st.organic.map P) 0 0 (plan.map fun x => (x.1, A x.2)) (by omega)
            (by rw [fst']; exact incG) (by simp)
          rw [e] at this
          exact this.prefix
        · obtain ⟨rest, e, _⟩ := finish_prefix resultSize (weaveAt (st.organic.map P) 0 (plan.map fun x => (x.1, A x.2)))
          rw [e, adsOf_append] at shown
          exact (shown ▸ List.sublist_append_left _ _ : List.Sublist _ (st.placed.filterMap (ads[·]?))).trans order

/-! ## 8. From blended list to finished feed -/

/-- Counting over neighbouring items. A rule holds when its violations count to 0. -/
def tally (w : Item → Item → Nat) : List Item → Nat
  | a :: b :: xs => w a b + tally w (b :: xs)
  | _ => 0

theorem tally_split (w : Item → Item → Nat) (xs : List Item) (x : Item) (ys : List Item) :
    tally w (xs ++ x :: ys) = tally w (xs ++ [x]) + tally w (x :: ys) := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih => cases xs with
    | nil => simp [tally]
    | cons b xs => simp only [List.cons_append, tally] at ih ⊢; rw [ih]; omega

theorem tally_mid (w : Item → Item → Nat) (xs : List Item) (x y : Item) (ys : List Item) :
    tally w (xs ++ x :: y :: ys) = tally w (xs ++ [x]) + w x y + tally w (y :: ys) := by
  rw [tally_split]; simp only [tally]; omega

/-- 1 when an ad touches a post `ok` rejects, or another ad. -/
def bad (ok : Ad → Post → Bool) : Item → Item → Nat
  | .ad a, .post p | .post p, .ad a => if ok a p then 0 else 1
  | .ad _, .ad _ => 1
  | _, _ => 0

/-- No ad touches another ad, nor a post it must not touch. -/
def Clean (ok : Ad → Post → Bool) (xs : List Item) : Prop := tally (bad ok) xs = 0

theorem Clean.append_left {ok} {xs ys : List Item} (h : Clean ok (xs ++ ys)) : Clean ok xs := by
  unfold Clean at *
  induction xs with
  | nil => rfl
  | cons a xs ih => cases xs with
    | nil => rfl
    | cons b xs => simp only [List.cons_append, tally] at h ih ⊢; omega

theorem Clean.append_right {ok} {xs ys : List Item} (h : Clean ok (xs ++ ys)) : Clean ok ys := by
  unfold Clean at *
  induction xs with
  | nil => exact h
  | cons a xs ih => cases xs with
    | nil => cases ys with
      | nil => rfl
      | cons y ys => simp only [List.cons_append, List.nil_append, tally] at h; omega
    | cons b xs => simp only [List.cons_append, tally] at h ih; omega

/-- What `Clean` says position by position. -/
theorem Clean.beside {ok} {xs : List Item} (h : Clean ok xs) {i : Nat} {a : Ad} {p : Post}
    (n : (xs[i]? = some (.ad a) ∧ xs[i+1]? = some (.post p)) ∨ (xs[i]? = some (.post p) ∧ xs[i+1]? = some (.ad a))) :
    ok a p = true := by
  induction xs generalizing i with
  | nil => simp at n
  | cons x xs ih =>
    cases i with
    | succ i => exact ih (h.append_right (xs := [x])) (by simpa using n)
    | zero =>
      cases xs with
      | nil => simp at n
      | cons y ys =>
        unfold Clean at h
        simp only [tally] at h
        rcases n with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2 <;> subst h1 <;> subst h2 <;>
          simp [bad] at h <;> exact h.1

def fitsBeside (a : Ad) (p : Post) : Bool := compatible a p
def mildBeside (_ : Ad) (p : Post) : Bool := !p.avoid

theorem Guard.clean {R : Ad → Post → Post → Prop} {ok : Ad → Post → Bool}
    (hR : ∀ a p q, R a p q → ok a p = true ∧ ok a q = true) (xs : List Item) (o : Organic xs) :
    (Guard R none xs → Clean ok xs) ∧ ∀ p, Guard R (some p) xs → Clean ok (.post p :: xs) := by
  induction xs with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    have o' : Organic xs := fun y hy => o y (List.mem_cons_of_mem _ hy)
    obtain ⟨i1, i2⟩ := ih o'
    rcases o x List.mem_cons_self with ⟨q, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨fun g => i2 q g, fun p g => ?_⟩
      have := i2 q g
      unfold Clean at *; simp only [tally, bad]; omega
    · refine ⟨fun g => by simp [Guard] at g, fun p g => ?_⟩
      cases xs with
      | nil => simp [Guard] at g
      | cons y ys => cases y with
        | post q =>
          simp only [Guard] at g
          obtain ⟨r1, r2⟩ := hR _ _ _ g.1
          have := i1 g.2
          unfold Clean at *
          simp only [tally, bad, r1, r2, ite_true]; omega
        | _ => simp [Guard] at g

/-! ### Inserting modules -/

def Item.isModule : Item → Bool | .post _ | .ad _ => false | _ => true

theorem tally_insert_module {ok} (xs : List Item) (i : Nat) (m : Item) (hm : m.isModule = true) (h : Clean ok xs) :
    Clean ok (xs.insertIdx i m) := by
  have l : ∀ x, bad ok m x = 0 := by intro x; cases m <;> simp [Item.isModule] at hm <;> cases x <;> rfl
  have r : ∀ x, bad ok x m = 0 := by intro x; cases m <;> simp [Item.isModule] at hm <;> cases x <;> rfl
  induction xs generalizing i with
  | nil => cases i <;> simp [Clean, tally]
  | cons a xs ih =>
    cases i with
    | zero => unfold Clean at *; simp only [List.insertIdx_zero, tally, l]; omega
    | succ i =>
      have tail := ih i (h.append_right (xs := [a]))
      rw [List.insertIdx_succ_cons]
      cases xs with
      | nil => cases i <;> simp [Clean, tally, r]
      | cons b xs =>
        cases i with
        | zero =>
          unfold Clean at *
          simp only [List.insertIdx_zero, tally, l, r] at tail h ⊢; omega
        | succ i =>
          unfold Clean at *
          simp only [List.insertIdx_succ_cons, tally] at tail h ⊢; omega

theorem insertIdx_module (xs : List Item) (i : Nat) (m : Item) (hm : m.isModule = true) :
    postsOf (xs.insertIdx i m) = postsOf xs ∧ adsOf (xs.insertIdx i m) = adsOf xs := by
  have hp : Item.post? m = none := by cases m <;> simp [Item.isModule] at hm <;> rfl
  have ha : Item.ad? m = none := by cases m <;> simp [Item.isModule] at hm <;> rfl
  induction xs generalizing i with
  | nil => cases i <;> simp [postsOf, adsOf, hp, ha]
  | cons x xs ih =>
    cases i with
    | zero => simp [postsOf, adsOf, hp, ha]
    | succ i =>
      have := ih i
      simp only [postsOf, adsOf, List.insertIdx_succ_cons, List.filterMap_cons] at this ⊢
      rw [this.1, this.2]; exact ⟨rfl, rfl⟩

/-- `ys` is `xs` with `n` modules added and nothing else changed. -/
structure Adorned (n : Nat) (xs ys : List Item) : Prop where
  posts : postsOf ys = postsOf xs
  ads : adsOf ys = adsOf xs
  clean : ∀ ok, Clean ok xs → Clean ok ys
  length : ys.length = xs.length + n

theorem Adorned.refl (xs) : Adorned 0 xs xs := ⟨rfl, rfl, fun _ h => h, rfl⟩

theorem Adorned.trans {n m xs ys zs} (h : Adorned n xs ys) (k : Adorned m ys zs) : Adorned (n + m) xs zs :=
  ⟨k.posts.trans h.posts, k.ads.trans h.ads, fun ok c => k.clean ok (h.clean ok c),
    by rw [k.length, h.length]; omega⟩

theorem Adorned.one {xs : List Item} {i : Nat} {m : Item} (hm : m.isModule = true) (hi : i ≤ xs.length) :
    Adorned 1 xs (xs.insertIdx i m) :=
  ⟨(insertIdx_module xs i m hm).1, (insertIdx_module xs i m hm).2,
    fun _ c => tally_insert_module xs i m hm c, List.length_insertIdx_of_le_length hi _⟩

theorem insertPrompts_adorned (ps : List Nat) (i : Nat) (xs : List Item) (h : i ≤ xs.length) :
    Adorned ps.length xs (insertPrompts ps i xs) := by
  induction ps generalizing i xs with
  | nil => exact .refl _
  | cons p ps ih =>
    have one : Adorned 1 xs (xs.insertIdx i (.prompt p)) := .one rfl h
    have := one.trans (ih (i+1) _ (by rw [one.length]; omega))
    rw [List.length_cons, Nat.add_comm]; exact this

theorem insertAt_adorned (pos : Nat) (m : Option Item) (xs : List Item) (h : ∀ x ∈ m, x.isModule = true) :
    Adorned m.toList.length xs (insertAt pos m xs) := by
  cases m with
  | none => exact .refl _
  | some m => exact .one (h m rfl) (Nat.min_le_right _ _)

theorem insertPlanned_adorned (ps : List (Nat × Frame)) (done next : Nat) (xs : List Item) :
    Adorned ps.length xs (insertPlanned ps done next xs) := by
  induction ps generalizing done next xs with
  | nil => exact .refl _
  | cons p ps ih =>
    obtain ⟨slot, f⟩ := p
    rw [List.length_cons, Nat.add_comm]
    exact (Adorned.one rfl (Nat.min_le_right _ _)).trans (ih _ _ _)

/-- How many modules `BlenderSelector` adds to a blended list of `n` items. -/
def moduleCount (m : Modules) (n : Nat) : Nat :=
  let k := m.prompts.length + m.wtf.head?.toList.length + (if m.wtf.isEmpty then m.carousel else none).toList.length +
    m.push.toList.length
  k + (planFrames m.frames (n + k)).length + m.survey.toList.length

theorem map_toList_length {α β} (f : α → β) (o : Option α) : (o.map f).toList.length = o.toList.length := by
  cases o <;> rfl

theorem addModules_adorned (pos : Nat) (m : Modules) (xs : List Item) :
    Adorned (moduleCount m xs.length) xs (addModules pos m xs) := by
  unfold addModules insertFrames
  simp only
  have a1 := insertPrompts_adorned m.prompts 0 xs (Nat.zero_le _)
  generalize insertPrompts m.prompts 0 xs = x1 at a1 ⊢
  have a2 := a1.trans (insertAt_adorned 6 (m.wtf.head?.map .wtf) x1 (by intro x; cases m.wtf.head? <;> simp; rintro rfl; rfl))
  generalize insertAt 6 _ x1 = x2 at a2 ⊢
  have a3 := a2.trans (insertAt_adorned pos (if m.wtf.isEmpty then m.carousel.map .carousel else none) x2
    (by intro x; split <;> cases m.carousel <;> simp; rintro rfl; rfl))
  generalize insertAt pos _ x2 = x3 at a3 ⊢
  have a4 := a3.trans (insertAt_adorned 1 (m.push.map .push) x3 (by intro x; cases m.push <;> simp; rintro rfl; rfl))
  generalize insertAt 1 _ x3 = x4 at a4 ⊢
  have a5 := a4.trans (insertPlanned_adorned (planFrames m.frames x4.length) 0 0 x4)
  have e4 := a4.length
  have a6 := a5.trans (insertAt_adorned 12 (m.survey.map .survey) (insertPlanned (planFrames m.frames x4.length) 0 0 x4)
    (by intro x; cases m.survey <;> simp; rintro rfl; rfl))
  have car : (if m.wtf.isEmpty then m.carousel.map Item.carousel else none).toList.length =
      (if m.wtf.isEmpty then m.carousel else none).toList.length := by split <;> simp [map_toList_length]
  rw [map_toList_length, map_toList_length, map_toList_length, car] at a6
  rw [map_toList_length, map_toList_length, car] at e4
  unfold moduleCount
  simp only
  rw [← e4]
  exact a6

theorem toList_le {α} (o : Option α) : o.toList.length ≤ 1 := by cases o <;> simp

/-- Prompts are the only unbounded module. -/
theorem moduleCount_le (m : Modules) (n : Nat) : moduleCount m n ≤ m.prompts.length + 11 := by
  have hf : ∀ fs k, (planFrames fs k).length ≤ 8 := fun fs k => List.length_take_le _ _
  unfold moduleCount
  simp only
  have f := hf m.frames (n + (m.prompts.length + m.wtf.head?.toList.length +
    (if m.wtf.isEmpty then m.carousel else none).toList.length + m.push.toList.length))
  have p := toList_le m.push
  have s := toList_le m.survey
  cases hw : m.wtf with
  | nil => rw [hw] at f; have := toList_le m.carousel; simp at f ⊢; omega
  | cons w ws => rw [hw] at f; simp at f ⊢; omega

/-! ### All For You blenders together -/

/-- The blenders whose code checks each neighbour. -/
def Blender.checks : Blender → Bool
  | .slotSpread _ | .partitionOrganic | .multiRisk | .timeGap _ => true
  | .safeGap | .planned _ => false

theorem blender_total (b : Blender) (ps : List Post) (ads : List Ad) :
    ∃ out drops, b.run ps ads = some (out, drops) ∧ Organic out ∧ SubBag (postsOf out) ps ∧
      SubBag (adsOf out) ads ∧ out.length ≤ max resultSize ps.length ∧
      (b.checks = true → Clean fitsBeside out) ∧ (b = .safeGap → Clean mildBeside out) := by
  have fit : ∀ {out}, Blended Fits resultSize ps ads out → Clean fitsBeside out := fun h =>
    (Guard.clean (fun _ _ _ r => r) _ h.organic).1 h.guard
  have pack : ∀ {out drops}, b.run ps ads = some (out, drops) → Blended Fits resultSize ps ads out → b ≠ .safeGap →
      ∃ out drops, b.run ps ads = some (out, drops) ∧ Organic out ∧ SubBag (postsOf out) ps ∧
      SubBag (adsOf out) ads ∧ out.length ≤ max resultSize ps.length ∧
      (b.checks = true → Clean fitsBeside out) ∧ (b = .safeGap → Clean mildBeside out) :=
    fun e h n => ⟨_, _, e, h.organic, h.posts, h.ads, h.length, fun _ => fit h, fun e => absurd e n⟩
  cases b with
  | slotSpread l => exact pack rfl (slotSpread_spec l ps ads).1 (by simp)
  | partitionOrganic =>
    obtain ⟨out, e, h⟩ := partitionOrganic_spec ps ads
    exact pack (drops := []) (by simp [Blender.run, e]) (h.imp fun _ _ _ => PairOk.fits) (by simp)
  | timeGap c =>
    obtain ⟨out, e, h⟩ := timeGap_spec c ps ads
    exact pack (drops := []) (by simp [Blender.run, e]) (h.imp fun _ _ _ => PairOk.fits) (by simp)
  | multiRisk =>
    obtain ⟨out, d, e, h, _⟩ := multiRisk_spec ps ads
    exact pack (drops := d) e h (by simp)
  | safeGap =>
    have h := (safeGap_spec ps ads).1
    exact ⟨_, _, rfl, h.organic, h.posts, h.ads, h.length, by simp [Blender.checks], fun _ =>
      (Guard.clean (fun _ p q r => by simp [mildBeside, r.1, r.2]) _ h.organic).1 h.guard⟩
  | planned f =>
    simp only [Blender.run]
    split
    · exact ⟨_, _, rfl, .plain _, by simpa using SubBag.refl ps, by simpa using ⟨ads, by simp⟩, by simp [plain]; omega,
        by simp [Blender.checks], by simp⟩
    · rename_i order plan ds _
      obtain ⟨h1, h2, h3, h4⟩ := assemble_bag ps ads order plan resultSize
      refine ⟨_, _, rfl, h1, h2, ?_, by omega, by simp [Blender.checks], by simp⟩
      obtain ⟨r, hr⟩ := h3
      exact ⟨_ ++ r, by rw [← List.append_assoc]; exact hr⟩

/-! ### `AdAdjacentServedFilter` finishes, and never spoils a clean feed -/

def touch (served : List Nat) : Item → Item → Nat
  | .ad _, .post p | .post p, .ad _ => if served.contains p.id then 1 else 0
  | _, _ => 0

theorem tally_quiet {w : Item → Item → Nat} (A : List Item) (z : Item) (E : List Item)
    (l : ∀ x ∈ A.getLast?, w x z = 0) (r : ∀ y ∈ E.head?, w z y = 0)
    (j : ∀ x ∈ A.getLast?, ∀ y ∈ E.head?, w x y = 0) : tally w (A ++ z :: E) = tally w (A ++ E) := by
  have e1 : tally w (z :: E) = tally w E := by
    cases E with
    | nil => rfl
    | cons y E => simp only [tally]; rw [r y (by simp)]; omega
  rcases List.eq_nil_or_concat A with rfl | ⟨A', x, rfl⟩
  · simpa using e1
  · have lx := l x (by simp)
    simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append]
    rw [tally_split w A' x (z :: E), tally_split w A' x E]
    simp only [tally, lx]
    cases E with
    | nil => simp [tally]
    | cons y E => simp only [tally]; rw [r y (by simp), j x (by simp) y (by simp)]; omega

theorem isAd_iff (xs : List Item) (i : Nat) : (adAtIdx xs i).isSome = true ↔ ∃ a, xs[i]? = some (.ad a) := by
  unfold adAtIdx
  cases h : xs[i]? with
  | none => simp
  | some x => cases x <;> simp [Item.ad?]

theorem split_at {xs : List Item} {i : Nat} {x : Item} (h : xs[i]? = some x) :
    xs = xs.take i ++ x :: xs.drop (i+1) := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [← e, List.getElem_cons_drop, List.take_append_drop]

theorem split_two {xs : List Item} {i : Nat} {x y : Item} (h : xs[i]? = some x) (k : xs[i+1]? = some y) :
    xs = xs.take i ++ x :: y :: xs.drop (i+2) := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨l', e'⟩ := List.getElem?_eq_some_iff.mp k
  rw [← e, ← e', List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]

theorem insert_split (A E : List Item) (z : Item) : (A ++ E).insertIdx A.length z = A ++ z :: E := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, List.length_cons, List.insertIdx_succ_cons, ih]

theorem cons_erase_perm {xs : List Item} {i : Nat} {x : Item} (h : xs[i]? = some x) :
    (x :: xs.eraseIdx i).Perm xs := by
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [split_at h]
  exact List.perm_middle.symm

/-- Taking a post away from a place no ad touches changes no rule that is about ads. -/
theorem erase_quiet {w : Item → Item → Nat} (hw : ∀ x y, isAd x = false → isAd y = false → w x y = 0)
    {xs : List Item} {c : Nat} {p : Post} (hc : xs[c]? = some (.post p)) (n : nextToAd xs c = false) :
    tally w (xs.eraseIdx c) = tally w xs := by
  have e := split_at hc
  have l : ∀ x ∈ (xs.take c).getLast?, isAd x = false := by
    intro x hx
    cases c with
    | zero => simp at hx
    | succ c =>
      have : xs[c]? = some x := by
        rw [Option.mem_def, List.getLast?_eq_getElem?] at hx
        have lt := (List.getElem?_eq_some_iff.mp hc).1
        exact List.getElem?_eq_some_iff.mpr ⟨by omega, by
          simpa [List.length_take, Nat.min_eq_left (Nat.le_of_lt lt), List.getElem?_take] using hx⟩
      cases x <;> simp [nextToAd, adAtIdx, this, Item.ad?, isAd] at n ⊢
  have r : ∀ y ∈ (xs.drop (c+1)).head?, isAd y = false := by
    intro y hy
    have : xs[c+1]? = some y := by simpa [List.head?_drop] using hy
    cases y <;> simp [nextToAd, adAtIdx, this, Item.ad?, isAd] at n ⊢
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [e]
  exact (tally_quiet _ _ _ (fun x hx => hw _ _ (l x hx) rfl) (fun y hy => hw _ _ rfl (r y hy))
    (fun x hx y hy => hw _ _ (l x hx) (r y hy))).symm

theorem insert_between {w : Item → Item → Nat} {xs : List Item} {i : Nat} {u v : Item} (z : Item)
    (h : xs[i]? = some u) (k : xs[i+1]? = some v) :
    tally w (xs.insertIdx (i+1) z) + w u v = tally w xs + w u z + w z v := by
  have e := split_two h k
  have li : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have : xs.insertIdx (i+1) z = xs.take i ++ u :: z :: v :: xs.drop (i+2) := by
    have ln : (xs.take i ++ [u]).length = i + 1 := by simp; omega
    have := insert_split (xs.take i ++ [u]) (v :: xs.drop (i+2)) z
    rw [ln, List.append_assoc, List.singleton_append, ← e] at this
    rw [this]; simp
  rw [this]
  conv => rhs; rw [e]
  rw [tally_mid, tally_mid]
  simp only [tally]; omega

/-- What the search in `swapIn` guarantees about the post it picks. -/
theorem swapIn_spec {served xs i above c} (h : swapIn served xs i above = some c) :
    (c + 2 ≤ i ∨ i + 2 ≤ c) ∧ nextToAd xs c = false ∧
      ∃ a p, xs[i]? = some (.ad a) ∧ xs[c]? = some (.post p) ∧ eligible served a p = true := by
  unfold swapIn at h
  cases ha : adAtIdx xs i with
  | none => simp [ha] at h
  | some a =>
    have hi : xs[i]? = some (.ad a) := by
      unfold adAtIdx at ha
      cases hx : xs[i]? with
      | none => simp [hx] at ha
      | some x => cases x <;> simp [hx, Item.ad?] at ha; simp [ha]
    simp only [ha, Option.bind_some] at h
    have m := List.mem_of_find?_eq_some h
    have s := List.find?_some h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at s
    refine ⟨?_, s.1, ?_⟩
    · split at m <;> simp [List.mem_range'] at m <;> omega
    · cases hc : xs[c]? with
      | none => simp [hc] at s
      | some x => cases x <;> simp [hc] at s; exact ⟨a, _, hi, rfl, s.2⟩

theorem eligible_fits {served a p} (h : eligible served a p = true) :
    fitsBeside a p = true ∧ served.contains p.id = false := by
  unfold eligible at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [Post.avoid, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
  exact ⟨compatible_iff.mpr ⟨h2.2, fun e => absurd e h2.1, by simp [pairBlock, h3, h4, h5]⟩, h1⟩

theorem get_erase (xs : List Item) (c k : Nat) : (xs.eraseIdx c)[k]? = if k < c then xs[k]? else xs[k+1]? :=
  List.getElem?_eraseIdx

/-- Moving the replacement in: only the edge between the ad and its served
neighbour changes. -/
theorem move_tally {w : Item → Item → Nat} (hw : ∀ x y, isAd x = false → isAd y = false → w x y = 0)
    {xs : List Item} {i c : Nat} {above : Bool} {a : Ad} {s z : Post}
    (hi : xs[i]? = some (.ad a)) (hc : xs[c]? = some (.post z)) (far : c + 2 ≤ i ∨ i + 2 ≤ c)
    (n : nextToAd xs c = false)
    (hs : if above then 0 < i ∧ xs[i-1]? = some (.post s) else xs[i+1]? = some (.post s)) :
    (moveBeside xs i above c).Perm xs ∧
    ((above = true ∧ tally w (moveBeside xs i above c) + w (.post s) (.ad a) = tally w xs + w (.post z) (.ad a)) ∨
     (above = false ∧ tally w (moveBeside xs i above c) + w (.ad a) (.post s) = tally w xs + w (.ad a) (.post z))) := by
  have cl := (List.getElem?_eq_some_iff.mp hc).1
  have il := (List.getElem?_eq_some_iff.mp hi).1
  have len := List.length_eraseIdx_of_lt cl
  have q := erase_quiet hw hc n
  unfold moveBeside
  simp only [hc]
  have perm : ∀ j, j ≤ (xs.eraseIdx c).length → ((xs.eraseIdx c).insertIdx j (.post z)).Perm xs := by
    intro j hj
    exact (List.perm_insertIdx _ _ hj).trans (cons_erase_perm hc)
  have zz : w (.post s) (.post z) = 0 := hw _ _ rfl rfl
  have zz' : w (.post z) (.post s) = 0 := hw _ _ rfl rfl
  cases above with
  | true =>
    simp only [ite_true] at hs
    by_cases lt : c < i
    · have e : decide (c < i) = true := by simp [lt]
      simp only [e]
      refine ⟨perm _ (by show i - 1 ≤ _; omega), Or.inl ⟨by trivial, ?_⟩⟩
      obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
      have := insert_between (w := w) (xs := xs.eraseIdx c) (i := t) (u := .post s) (v := .ad a) (.post z)
        (by rw [get_erase, ite_eq_right (by omega)]; exact hs.2)
        (by rw [get_erase, ite_eq_right (by omega)]; exact hi)
      rw [show t + 2 - 1 = t + 1 by omega]; omega
    · have e : decide (c < i) = false := by simp [lt]
      simp only [e]
      refine ⟨perm _ (by omega), Or.inl ⟨by trivial, ?_⟩⟩
      obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
      have := insert_between (w := w) (xs := xs.eraseIdx c) (i := t) (u := .post s) (v := .ad a) (.post z)
        (by rw [get_erase, ite_eq_left (by omega)]; exact hs.2)
        (by rw [get_erase, ite_eq_left (by omega)]; exact hi)
      omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hs
    have sl := (List.getElem?_eq_some_iff.mp hs).1
    by_cases lt : c < i
    · have e : decide (c < i) = true := by simp [lt]
      simp only [e]
      refine ⟨perm _ (by omega), Or.inr ⟨by trivial, ?_⟩⟩
      obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
      have := insert_between (w := w) (xs := xs.eraseIdx c) (i := t) (u := .ad a) (v := .post s) (.post z)
        (by rw [get_erase, ite_eq_right (by omega)]; exact hi)
        (by rw [get_erase, ite_eq_right (by omega)]; exact hs)
      omega
    · have e : decide (c < i) = false := by simp [lt]
      simp only [e]
      refine ⟨perm _ (by show i + 1 ≤ _; omega), Or.inr ⟨by trivial, ?_⟩⟩
      have := insert_between (w := w) (xs := xs.eraseIdx c) (i := i) (u := .ad a) (v := .post s) (.post z)
        (by rw [get_erase, ite_eq_left (by omega)]; exact hi)
        (by rw [get_erase, ite_eq_left (by omega)]; exact hs)
      omega

theorem touch_quiet (served) (x y : Item) (hx : isAd x = false) (hy : isAd y = false) : touch served x y = 0 := by
  cases x <;> cases y <;> simp_all [touch, isAd]

theorem bad_quiet (ok) (x y : Item) (hx : isAd x = false) (hy : isAd y = false) : bad ok x y = 0 := by
  cases x <;> cases y <;> simp_all [bad, isAd]

/-- An ad together with a served neighbour, as `firstServed` reports it. -/
theorem firstServed_spec {served xs i above} (h : firstServed served xs = some (i, above)) :
    ∃ a s, xs[i]? = some (.ad a) ∧ served.contains s.id = true ∧
      (if above then 0 < i ∧ xs[i-1]? = some (.post s) else xs[i+1]? = some (.post s)) := by
  obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some h
  have sp : ∀ o, servedPost served o = true → ∃ s, o = some (.post s) ∧ served.contains s.id = true := by
    intro o ho
    cases o with
    | none => simp [servedPost] at ho
    | some x => cases x <;> simp [servedPost] at ho; exact ⟨_, rfl, by simpa using ho⟩
  split at hk
  · simp at hk
  · rename_i ha
    obtain ⟨a, ha⟩ := (isAd_iff xs k).mp (by simpa [Option.isSome_iff_ne_none] using ha)
    split at hk
    · rename_i h1
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨s, e, hs⟩ := sp _ h1.2
      exact ⟨a, s, ha, hs, by simp [h1.1, e]⟩
    · split at hk
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        obtain ⟨s, e, hs⟩ := sp _ h1
        exact ⟨a, s, ha, hs, by simp [e]⟩
      · simp at hk

theorem firstServed_none {served xs} (h : firstServed served xs = none) : tally (touch served) xs = 0 := by
  have all : ∀ i, i < xs.length → ∀ a, xs[i]? = some (.ad a) →
      (0 < i → servedPost served xs[i-1]? = false) ∧ servedPost served xs[i+1]? = false := by
    intro i hi a ha
    have := (List.findSome?_eq_none_iff.mp h) i (by simpa using hi)
    have na : (adAtIdx xs i).isNone = false := by simp [adAtIdx, ha, Item.ad?]
    rw [na] at this
    simp only [Bool.false_eq_true, ite_false] at this
    split at this
    · simp at this
    · split at this
      · simp at this
      · simp_all
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have t : tally (touch served) (y :: ys) = 0 := by
        apply ih
        intro i hi a ha
        have := all (i+1) (by simp at hi ⊢; omega) a (by simpa using ha)
        refine ⟨fun p => ?_, by simpa using this.2⟩
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        simpa using this.1 (by omega)
      have e : touch served x y = 0 := by
        cases x <;> cases y <;> simp only [touch]
        · rename_i p a
          have := (all 1 (by simp) a (by simp)).1 (by omega)
          simp [servedPost] at this; simp [this]
        · rename_i a p
          have := (all 0 (by simp) a (by simp)).2
          simp [servedPost] at this; simp [this]
      simp only [tally, e, t]

theorem adsOf_length_perm {xs ys : List Item} (h : xs.Perm ys) : (adsOf xs).length = (adsOf ys).length :=
  (h.filterMap _).length_eq

/-- Dropping an ad cannot raise ads plus served contacts, and lowers it by one or more. -/
theorem drop_measure (served : List Nat) {xs : List Item} {i : Nat} {a : Ad} {s : Post} {above : Bool}
    (hi : xs[i]? = some (.ad a)) (srv : served.contains s.id = true)
    (hs : if above then 0 < i ∧ xs[i-1]? = some (.post s) else xs[i+1]? = some (.post s)) :
    (adsOf (xs.eraseIdx i)).length + tally (touch served) (xs.eraseIdx i) <
      (adsOf xs).length + tally (touch served) xs := by
  have e := split_at hi
  have na : (adsOf (xs.eraseIdx i)).length + 1 = (adsOf xs).length := by
    rw [List.eraseIdx_eq_take_drop_succ]; conv => rhs; rw [e]
    simp; omega
  suffices tally (touch served) (xs.eraseIdx i) ≤ tally (touch served) xs by omega
  have one : ∀ x y, touch served x y ≤ 1 := by
    intro x y; cases x <;> cases y <;> simp [touch] <;> split <;> omega
  cases above with
  | true =>
    simp only [ite_true] at hs
    obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    have e2 := split_two (x := .post s) (by simpa using hs.2) hi
    have er : xs.eraseIdx (t+1) = xs.take t ++ .post s :: xs.drop (t+2) := by
      rw [List.eraseIdx_eq_take_drop_succ]
      have : xs.take (t+1) = xs.take t ++ [.post s] := by
        rw [List.take_add_one]; simp at hs; simp [hs]
      rw [this]; simp
    rw [er]; conv => rhs; rw [e2]
    rw [tally_mid, tally_split]
    have : touch served (.post s) (.ad a) = 1 := by simp only [touch, srv, ite_true]
    cases xs.drop (t+2) with
    | nil => simp [tally]
    | cons y ys => simp only [tally]; have := one (.post s) y; omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hs
    have e2 := split_two hi hs
    have er : xs.eraseIdx i = xs.take i ++ .post s :: xs.drop (i+2) := by
      rw [List.eraseIdx_eq_take_drop_succ]
      obtain ⟨l', e'⟩ := List.getElem?_eq_some_iff.mp hs
      rw [← e', List.getElem_cons_drop]
    rw [er]; conv => rhs; rw [e2]
    have : touch served (.ad a) (.post s) = 1 := by simp only [touch, srv, ite_true]
    rcases List.eq_nil_or_concat (xs.take i) with h0 | ⟨A, x, h0⟩
    · rw [h0]; simp only [List.nil_append, tally]; omega
    · rw [h0]; simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append]
      rw [tally_split _ A x, tally_split _ A x (.ad a :: _)]
      simp only [tally]; have := one x (.post s); omega

/-- Dropping one ad from a clean list leaves it clean: its neighbours are not ads. -/
theorem drop_clean {ok} {xs : List Item} {i : Nat} {a : Ad} (hi : xs[i]? = some (.ad a)) (h : Clean ok xs) :
    Clean ok (xs.eraseIdx i) := by
  have e := split_at hi
  rw [List.eraseIdx_eq_take_drop_succ]
  rw [e] at h
  generalize xs.take i = A at h
  generalize xs.drop (i+1) = E at h
  have r := Clean.append_right (ok := ok) (xs := A ++ [.ad a]) (ys := E) (by simpa using h)
  unfold Clean at *
  rcases List.eq_nil_or_concat A with rfl | ⟨A, x, rfl⟩
  · exact r
  · simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    rw [tally_split] at h ⊢
    cases E with
    | nil => simp only [tally] at h ⊢; omega
    | cons y E =>
      simp only [tally] at h r ⊢
      have xa : isAd x = false := by cases x <;> simp [bad] at h <;> rfl
      have ya : isAd y = false := by cases y <;> simp [bad] at h <;> rfl
      rw [bad_quiet ok x y xa ya]; omega

/-- One pass: strictly less left to do, nothing lost, still clean. -/
theorem servedStep_spec {served xs ys d} (h : servedStep served xs = some (ys, d)) :
    (adsOf ys).length + tally (touch served) ys < (adsOf xs).length + tally (touch served) xs ∧
    (ys ++ d.toList).Perm xs ∧ (∀ x ∈ d, isAd x = true) ∧ (Clean fitsBeside xs → Clean fitsBeside ys) := by
  unfold servedStep at h
  cases hf : firstServed served xs with
  | none => simp [hf] at h
  | some r =>
    obtain ⟨i, above⟩ := r
    obtain ⟨a, s, hi, srv, hs⟩ := firstServed_spec hf
    simp only [hf, Option.map_some, Option.some.injEq] at h
    split at h
    · rename_i c hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨far, n, a', z, hi', hz, el⟩ := swapIn_spec hc
      rw [hi] at hi'; simp only [Option.some.injEq, Item.ad.injEq] at hi'; subst hi'
      obtain ⟨fz, sz⟩ := eligible_fits el
      obtain ⟨p, t⟩ := move_tally (touch_quiet served) hi hz far n hs
      obtain ⟨_, b⟩ := move_tally (bad_quiet fitsBeside) hi hz far n hs
      refine ⟨?_, by simpa using p, by simp, ?_⟩
      · rw [adsOf_length_perm p]
        simp only [touch, srv, sz, Bool.false_eq_true, ite_true, ite_false] at t
        rcases t with ⟨_, t⟩ | ⟨_, t⟩ <;> omega
      · intro cl
        unfold Clean at *
        simp only [bad, fz, ite_true] at b
        rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;> omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨drop_measure served hi srv hs, ?_, by rw [hi]; simp [isAd], drop_clean hi⟩
      rw [hi]
      exact List.perm_append_comm.trans (cons_erase_perm hi)

theorem servedLoop_spec (served : List Nat) (n : Nat) (xs out : List Item)
    (hn : (adsOf xs).length + tally (touch served) xs ≤ n) (ho : ∀ x ∈ out, isAd x = true) :
    let r := servedLoop served n xs out
    tally (touch served) r.1 = 0 ∧ (r.1 ++ r.2).Perm (xs ++ out) ∧ (∀ x ∈ r.2, isAd x = true) ∧
      (Clean fitsBeside xs → Clean fitsBeside r.1) := by
  induction n generalizing xs out with
  | zero => exact ⟨by simp only [servedLoop]; omega, .refl _, ho, id⟩
  | succ n ih =>
    simp only [servedLoop]
    cases h : servedStep served xs with
    | none =>
      refine ⟨firstServed_none ?_, .refl _, ho, id⟩
      simpa [servedStep] using h
    | some r =>
      obtain ⟨ys, d⟩ := r
      obtain ⟨m, p, da, c⟩ := servedStep_spec h
      obtain ⟨i1, i2, i3, i4⟩ := ih ys (out ++ d.toList) (by omega) (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ho x hx
        · exact da x (by simpa using hx))
      refine ⟨i1, i2.trans ?_, i3, fun k => i4 (c k)⟩
      rw [List.perm_iff_count] at p ⊢
      intro z; have := p z; simp only [List.count_append] at this ⊢; omega

theorem touch_bound (served : List Nat) (xs : List Item) : (adsOf xs).length + tally (touch served) xs ≤ 3 * xs.length := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have a : (adsOf (x :: xs)).length ≤ 1 + (adsOf xs).length := by
      have : adsOf (x :: xs) = (Item.ad? x).toList ++ adsOf xs := by
        simp only [adsOf, List.filterMap_cons]; cases Item.ad? x <;> rfl
      rw [this, List.length_append]; have := toList_le (Item.ad? x); omega
    have t : tally (touch served) (x :: xs) ≤ 1 + tally (touch served) xs := by
      cases xs with
      | nil => simp [tally]
      | cons y ys =>
        have : touch served x y ≤ 1 := by cases x <;> cases y <;> simp [touch] <;> split <;> omega
        simp only [tally]; omega
    simp only [List.length_cons]; omega

theorem mem_takeWhile_ad {xs : List Item} {x : Item} (h : x ∈ xs.takeWhile isAd) : isAd x = true := by
  induction xs with
  | nil => simp at h
  | cons y xs ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact ih h
    · simp at h

/-- The `while let` always ends, and when it does no ad touches a post the viewer
was served before. Every item is kept or removed exactly once, only ads are
removed, and a clean feed stays clean. -/
theorem adjacentServed_spec (served : List Nat) (xs : List Item) :
    let r := adjacentServed served xs
    (served ≠ [] → tally (touch served) r.1 = 0) ∧ (r.1 ++ r.2).Perm xs ∧ (∀ x ∈ r.2, isAd x = true) ∧
      (Clean fitsBeside xs → Clean fitsBeside r.1) := by
  unfold adjacentServed
  split
  · rename_i e; exact ⟨fun h => absurd e h, by simp, by simp, id⟩
  · simp only
    obtain ⟨h1, h2, h3, h4⟩ := servedLoop_spec served (servedFuel xs) xs []
      (by have := touch_bound served xs; unfold servedFuel; omega) (by simp)
    generalize servedLoop served (servedFuel xs) xs [] = r at *
    split
    · exact ⟨fun _ => h1, by simpa using h2, h3, h4⟩
    · -- trimming ads from both ends
      let body := (r.1.reverse.dropWhile isAd).reverse
      let tail := r.1.reverse.takeWhile isAd
      have e1 : r.1 = body ++ tail.reverse := by
        simp only [body, tail]
        rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
      have e2 : body = body.takeWhile isAd ++ body.dropWhile isAd := List.takeWhile_append_dropWhile.symm
      have inner : ∀ w, tally w r.1 = 0 → tally w (body.dropWhile isAd) = 0 := by
        intro w h
        have sp : ∀ (as bs : List Item), tally w (as ++ bs) = 0 → tally w as = 0 ∧ tally w bs = 0 := by
          intro as bs h
          induction as with
          | nil => exact ⟨rfl, h⟩
          | cons a as ih => cases as with
            | nil => cases bs with
              | nil => exact ⟨rfl, rfl⟩
              | cons b bs => simp only [List.cons_append, List.nil_append, tally] at h; exact ⟨rfl, by omega⟩
            | cons b as => simp only [List.cons_append, tally] at h ih ⊢; have := ih (by omega); omega
        rw [e1] at h
        have := (sp _ _ h).1
        rw [e2] at this
        exact (sp _ _ this).2
      refine ⟨fun _ => inner _ h1, ?_, ?_, fun k => inner _ (h4 k)⟩
      · refine List.Perm.trans ?_ (h2.trans (.of_eq (by simp)))
        show (body.dropWhile isAd ++ (r.2 ++ tail ++ body.takeWhile isAd)).Perm (r.1 ++ r.2)
        conv => rhs; rw [e1, e2]
        rw [List.perm_iff_count]; intro z
        simp only [List.count_append, List.count_reverse]; omega
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact h3 x hx
        · exact mem_takeWhile_ad hx
        · exact mem_takeWhile_ad hx

/-! ## 9. The published feed pipelines, end to end -/

/-- What each feed source returned. A disabled or failed source returned nothing. -/
structure Fetched where
  posts : List Post := []
  carousel : Option (List Nat) := none
  ads : List Ad := []
  wtf : List Nat := []
  prompts : List Nat := []
  push : Option Post := none
  frames : List Frame := []
  directFrames : List Frame := []
  survey : Option Nat := none

def Fetched.lists (i : Fetched) : List (List Item) := [
  i.posts.map .post ++ (i.carousel.map .carousel).toList, i.ads.map .ad, i.wtf.map .wtf, i.prompts.map .prompt,
  (i.push.map .push).toList, i.frames.map fun f => .frame f.1 f.2, i.directFrames.map fun f => .frame f.1 f.2,
  (i.survey.map .survey).toList]

def Fetched.sources (i : Fetched) : List (Source FeedQuery Item) := i.lists.map fun xs => { run := fun _ => some xs }

def sameAuthorStage : Filter FeedQuery Item := { enable := (·.dropSameAuthorAds), run := fun _ => sameAuthorFilter }
def pushStage : Filter FeedQuery Item :=
  { enable := (·.pushId.isSome), run := fun q => split (pushKeep (q.pushId.getD (2^64 - 1))) }
def conversationStage : Filter FeedQuery Item := { run := fun _ => conversationFilter }
def servedStage : Filter FeedQuery Item := { enable := (·.avoidServed), run := fun q => adjacentServed q.served }

/-- `build_non_selected` stands in blank posts for the posts it lost. -/
def Selected.pair (s : Selected) : List Item × List Item :=
  (s.items, List.replicate s.lostPosts (.post { id := 0 }) ++ s.lostAds.map .ad)

def forYouSelector : Selector FeedQuery Item :=
  { run := fun q xs => ((forYouSelect q xs).map Selected.pair).getD ([], []) }
def followingSelector : Selector FeedQuery Item := { run := fun q xs => (followingSelect q xs).pair }

def forYouSize : Nat := 48
def rankedFollowingSize : Nat := 38
def followingSize : Nat := 112

def forYou (i : Fetched) : Pipeline FeedQuery Item where
  sources := i.sources
  filters := [sameAuthorStage, pushStage]
  selector := forYouSelector
  postFilters := [servedStage]
  resultSize := fun _ => forYouSize

/-- Only its posts, carousel and ads can be non-empty. -/
def rankedFollowing (i : Fetched) : Pipeline FeedQuery Item where
  sources := i.sources
  filters := [sameAuthorStage]
  selector := forYouSelector
  resultSize := fun _ => rankedFollowingSize

def followingFeed (i : Fetched) : Pipeline FeedQuery Item where
  sources := i.sources
  filters := [sameAuthorStage, conversationStage]
  selector := followingSelector
  resultSize := fun _ => followingSize

theorem Fetched.all (i : Fetched) (q : FeedQuery) : fetchAll i.sources q = i.lists.flatten := by
  simp [fetchAll, Fetched.sources, Fetched.lists]

theorem filterMap_const_none {α β γ} (f : α → β) (g : β → Option γ) (h : ∀ a, g (f a) = none) (xs : List α) :
    (xs.map f).filterMap g = [] := by
  rw [List.filterMap_eq_nil_iff]; simp [h]

theorem map_self {α β} (f : α → β) (g : β → Option α) (h : ∀ a, g (f a) = some a) (xs : List α) :
    (xs.map f).filterMap g = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h, ih]

theorem toList_map {α β} (f : α → β) (o : Option α) : (o.map f).toList = o.toList.map f := by cases o <;> rfl

theorem none_filterMap {α β} (xs : List α) : xs.filterMap (fun _ => (none : Option β)) = [] := by simp

theorem some_filterMap {α} (xs : List α) : xs.filterMap (fun x => some x) = xs := by simp

theorem last_toList {α} (o : Option α) : o.toList.getLast? = o := by cases o <;> rfl

theorem Fetched.posts_ads (i : Fetched) :
    postsOf i.lists.flatten = i.posts ∧ adsOf i.lists.flatten = i.ads := by
  constructor
  · simp only [Fetched.lists, postsOf, List.flatten_cons, List.flatten_nil, List.filterMap_append, toList_map]
    rw [map_self Item.post Item.post? (fun _ => rfl)]
    simp only [List.filterMap_map, Function.comp_def, Item.post?, none_filterMap, List.filterMap_nil, List.append_nil]
  · simp only [Fetched.lists, adsOf, List.flatten_cons, List.flatten_nil, List.filterMap_append, toList_map]
    rw [map_self Item.ad Item.ad? (fun _ => rfl)]
    simp only [List.filterMap_map, Function.comp_def, Item.ad?, none_filterMap, List.filterMap_nil, List.append_nil, List.nil_append]

theorem Fetched.modules (i : Fetched) :
    (modulesOf i.lists.flatten).prompts = i.prompts ∧ (modulesOf i.lists.flatten).wtf = i.wtf ∧
    (modulesOf i.lists.flatten).push = i.push ∧ (modulesOf i.lists.flatten).survey = i.survey ∧
    (modulesOf i.lists.flatten).carousel = i.carousel ∧
    (modulesOf i.lists.flatten).frames = i.frames ++ i.directFrames := by
  simp only [Fetched.lists, modulesOf, List.flatten_cons, List.flatten_nil, List.filterMap_append, toList_map,
    List.filterMap_map, Function.comp_def, none_filterMap, some_filterMap, List.append_nil, List.nil_append, last_toList]
  exact ⟨trivial, trivial, trivial, trivial, trivial,
    congr (congrArg _ (some_filterMap i.frames)) (some_filterMap i.directFrames)⟩

theorem filterMap_filter_keep {α β} (f : α → Option β) (keep : α → Bool) (xs : List α)
    (h : ∀ x, (f x).isSome = true → keep x = true) : (xs.filter keep).filterMap f = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · simp [List.filterMap_cons, ih]
    · rename_i hk
      have : f x = none := by cases hf : f x with
        | none => rfl
        | some _ => exact absurd (h x (by simp [hf])) hk
      simp [this, ih]

theorem filterMap_filter_sublist {α β} (f : α → Option β) (keep : α → Bool) (xs : List α) :
    ((xs.filter keep).filterMap f).Sublist (xs.filterMap f) := List.filter_sublist.filterMap f

theorem sameAuthor_posts (xs : List Item) : postsOf (sameAuthorFilter xs).1 = postsOf xs :=
  filterMap_filter_keep _ _ _ fun x h => by cases x <;> simp [Item.post?] at h; rfl

theorem push_ads (id : Nat) (xs : List Item) : adsOf (split (pushKeep id) xs).1 = adsOf xs :=
  filterMap_filter_keep _ _ _ fun x h => by cases x <;> simp [Item.ad?] at h; rfl

/-- Modules are untouched by both feed filters. -/
theorem modulesOf_filter (keep : Item → Bool) (h : ∀ x, x.isModule = true → keep x = true) (xs : List Item) :
    modulesOf (xs.filter keep) = modulesOf xs := by
  have e : ∀ {β} (f : Item → Option β), (∀ x, (f x).isSome = true → x.isModule = true) →
      (xs.filter keep).filterMap f = xs.filterMap f :=
    fun f hf => filterMap_filter_keep f keep xs fun x hx => h x (hf x hx)
  unfold modulesOf
  rw [e, e, e, e, e, e] <;> intro x hx <;> cases x <;> simp at hx <;> rfl

/-- The candidates `BlenderSelector` sees. -/
def forYouCandidates (q : FeedQuery) (i : Fetched) : List Item :=
  (runFilters [sameAuthorStage, pushStage] q i.lists.flatten).1

theorem forYou_filters (q : FeedQuery) (i : Fetched) :
    let xs := forYouCandidates q i
    (postsOf xs).Sublist i.posts ∧ (adsOf xs).Sublist i.ads ∧ modulesOf xs = modulesOf i.lists.flatten ∧
    (∀ id, q.pushId = some id → ∀ p ∈ postsOf xs, p.id ≠ id ∧ p.rtId ≠ id) ∧
    (q.dropSameAuthorAds = true → ∀ a ∈ adsOf xs, 0 ≤ a.author →
      ∀ p ∈ postsOf xs, a.author.toNat = 0 ∨ (a.author.toNat ≠ p.author ∧ a.author.toNat ≠ p.rtUser ∧
        a.author.toNat ∉ p.ancestorUsers)) := by
  obtain ⟨hp, ha⟩ := i.posts_ads
  let all := i.lists.flatten
  have hp : postsOf all = i.posts := hp
  have ha : adsOf all = i.ads := ha
  -- the first filter, on or off
  let ys := if q.dropSameAuthorAds then (sameAuthorFilter all).1 else all
  let zs := if q.pushId.isSome then (split (pushKeep (q.pushId.getD (2^64 - 1))) ys).1 else ys
  have e : (runFilters [sameAuthorStage, pushStage] q all).1 = zs := by
    simp only [runFilters, sameAuthorStage, pushStage, List.filter_cons, List.filter_nil, zs, ys]
    by_cases h1 : q.dropSameAuthorAds = true <;> by_cases h2 : q.pushId.isSome = true <;> simp [h1, h2, filterStep]
  have y1 : postsOf ys = i.posts := by
    show postsOf (if _ then _ else _) = _; split
    · rw [sameAuthor_posts, hp]
    · exact hp
  have y2 : (adsOf ys).Sublist i.ads := by
    show (adsOf (if _ then _ else _)).Sublist _; split
    · rw [← ha]; exact filterMap_filter_sublist _ _ _
    · rw [ha]; exact .refl _
  have y3 : modulesOf ys = modulesOf all := by
    show modulesOf (if _ then _ else _) = _; split
    · exact modulesOf_filter _ (fun x hx => by cases x <;> simp [Item.isModule] at hx <;> rfl) _
    · rfl
  have z1 : (postsOf zs).Sublist (postsOf ys) := by
    show (postsOf (if _ then _ else _)).Sublist _; split
    · exact filterMap_filter_sublist _ _ _
    · exact .refl _
  have z2 : adsOf zs = adsOf ys := by
    show adsOf (if _ then _ else _) = _; split
    · exact push_ads _ _
    · rfl
  intro xs
  rw [show xs = zs from e]
  refine ⟨y1 ▸ z1, by rw [z2]; exact y2, ?_, ?_, ?_⟩
  · rw [← y3]
    show modulesOf (if _ then _ else _) = _; split
    · exact modulesOf_filter _ (fun x hx => by cases x <;> simp [Item.isModule] at hx <;> rfl) _
    · rfl
  · intro id hid p hpz
    have : zs = (split (pushKeep id) ys).1 := by simp [zs, hid]
    rw [this] at hpz
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.mp hpz
    have := (List.mem_filter.mp hx).2
    cases x <;> simp [Item.post?] at hxp
    subst hxp; simpa [pushKeep] using this
  · intro hd a haz ha0 p hpz
    rw [z2] at haz
    have hpy := z1.mem hpz
    have : ys = (sameAuthorFilter all).1 := by simp [ys, hd]
    rw [this] at haz hpy
    rw [sameAuthor_posts] at hpy
    obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.mp haz
    have k := (List.mem_filter.mp hx).2
    cases x <;> simp [Item.ad?] at hxa
    rw [hxa] at k
    simp only [sameAuthorKeep, ha0, decide_true, Bool.true_and, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, organicAuthors, List.mem_filter, List.mem_flatMap, decide_eq_true_eq, not_and] at k
    by_cases z : a.author.toNat = 0
    · exact Or.inl z
    · right
      have no : ∀ u ∈ p.author :: p.rtUser :: p.ancestorUsers, a.author.toNat ≠ u := by
        intro u hu e'
        exact k ⟨p, hpy, e' ▸ hu⟩ (by omega)
      exact ⟨no _ (by simp), no _ (by simp), fun h => no _ (by simp [h]) rfl⟩

/-- `BlenderSelector` never panics; this is all it promises about any candidates. -/
theorem forYouSelect_spec (q : FeedQuery) (xs : List Item) (h : q.adsOnly = false) :
    ∃ s blended, forYouSelect q xs = some s ∧ s.items = addModules q.carouselPosition (modulesOf xs) blended ∧
      SubBag (postsOf s.items) (postsOf xs) ∧ SubBag (adsOf s.items) (adsOf xs) ∧
      blended.length ≤ max resultSize (postsOf xs).length ∧
      s.items.length = blended.length + moduleCount (modulesOf xs) blended.length ∧
      (q.blender.checks = true → Clean fitsBeside s.items) ∧ (q.blender = .safeGap → Clean mildBeside s.items) := by
  obtain ⟨out, drops, e, _, h2, h3, h4, h5, h6⟩ := blender_total q.blender (postsOf xs) (adsOf xs)
  have a := addModules_adorned q.carouselPosition (modulesOf xs) out
  refine ⟨_, out, by simp only [forYouSelect, h, Bool.false_eq_true, ite_false, e, Option.map_some]; rfl, rfl,
    by rw [a.posts]; exact h2, by rw [a.ads]; exact h3, h4, a.length, fun c => a.clean _ (h5 c), fun c => a.clean _ (h6 c)⟩

theorem forYou_selected (i : Fetched) (q : FeedQuery) :
    ((forYou i).execute q).selected =
      (runFilters [servedStage] q (((forYouSelect q (forYouCandidates q i)).map Selected.pair).getD ([], [])).1).1.take
        forYouSize := by
  show List.take _ (runFilters _ _ (runHydrators [] _ (select _ _ (runScorers [] _ (runFilters _ _
    (runHydrators [] _ (fetchAll _ _))).1)).1)).1 = _
  simp only [runHydrators, runScorers, List.filter_nil, List.foldl_nil, hydrateQuery]
  rfl

theorem runFilters_one (f : Filter FeedQuery Item) (q : FeedQuery) (xs : List Item) :
    (runFilters [f] q xs).1 = if f.enable q then (f.run q xs).1 else xs := by
  simp only [runFilters, List.filter_cons, List.filter_nil]
  split <;> simp [filterStep, *]

/-- **For You, whole pipeline.** Whatever the sources return, for every blender the
code can pick:

* at most 48 items;
* every post and ad came from the post or ads source, no more often than it arrived;
* with a checking blender (the default is one), every post beside an ad is one the
  ad may sit beside, and no two ads touch;
* no post repeats the pushed post; no ad shares an author with an organic post;
* with the served filter on, no ad touches a post the viewer already saw. -/
theorem forYou_end_to_end (i : Fetched) (q : FeedQuery) (h : q.adsOnly = false) :
    let out := ((forYou i).execute q).selected
    out.length ≤ 48 ∧ SubBag (postsOf out) i.posts ∧ SubBag (adsOf out) i.ads ∧
    (q.blender.checks = true → Clean fitsBeside out) ∧
    (∀ id, q.pushId = some id → ∀ p ∈ postsOf out, p.id ≠ id ∧ p.rtId ≠ id) ∧
    (q.dropSameAuthorAds = true → ∀ a ∈ adsOf out, 0 ≤ a.author → ∀ p ∈ postsOf out, a.author.toNat = 0 ∨
      (a.author.toNat ≠ p.author ∧ a.author.toNat ≠ p.rtUser ∧ a.author.toNat ∉ p.ancestorUsers)) ∧
    (q.avoidServed = true → q.served ≠ [] → tally (touch q.served) out = 0) := by
  intro out
  obtain ⟨f1, f2, _, f4, f5⟩ := forYou_filters q i
  obtain ⟨s, blended, e, _, s2, s3, _, _, s6, _⟩ := forYouSelect_spec q (forYouCandidates q i) h
  let ys := (runFilters [servedStage] q s.items).1
  have eo : out = ys.take forYouSize := by
    show ((forYou i).execute q).selected = _
    rw [forYou_selected, e]; rfl
  have ey : ys = if q.avoidServed then (adjacentServed q.served s.items).1 else s.items := runFilters_one _ _ _
  obtain ⟨a1, a2, _, a4⟩ := adjacentServed_spec q.served s.items
  have bag : SubBag ys s.items := by
    rw [ey]; split
    · exact ⟨_, a2⟩
    · exact .refl _
  have pre : out ++ ys.drop forYouSize = ys := by rw [eo]; exact List.take_append_drop _ _
  have bag' : SubBag out s.items := (SubBag.of_sublist (eo ▸ List.take_sublist _ _)).trans bag
  have fm : ∀ {β} (f : Item → Option β), SubBag (out.filterMap f) (s.items.filterMap f) := by
    intro β f; obtain ⟨r, hr⟩ := bag'
    exact ⟨r.filterMap f, by simpa using hr.filterMap f⟩
  have hp : SubBag (postsOf out) (postsOf (forYouCandidates q i)) := (fm Item.post?).trans s2
  have ha : SubBag (adsOf out) (adsOf (forYouCandidates q i)) := (fm Item.ad?).trans s3
  refine ⟨by rw [eo]; exact List.length_take_le _ _, hp.trans (.of_sublist f1), ha.trans (.of_sublist f2), ?_, ?_, ?_, ?_⟩
  · intro c
    have : Clean fitsBeside ys := by
      rw [ey]; split
      · exact a4 (s6 c)
      · exact s6 c
    rw [← pre] at this; exact this.append_left
  · intro id hid p hpo; exact f4 id hid p (hp.mem hpo)
  · intro hd a hao h0 p hpo; exact f5 hd a (ha.mem hao) h0 p (hp.mem hpo)
  · intro on ne
    have t : tally (touch q.served) ys = 0 := by rw [ey, ite_eq_left on]; exact a1 ne
    rw [← pre] at t
    -- a prefix has no more contacts than the whole
    have : ∀ (as bs : List Item) w, tally w (as ++ bs) = 0 → tally w as = 0 := by
      intro as bs w h
      induction as with
      | nil => rfl
      | cons a as ih => cases as with
        | nil => rfl
        | cons b as => simp only [List.cons_append, tally] at h ih ⊢; have := ih (by omega); omega
    exact this _ _ _ t

/-- With at most 35 posts and 2 prompts the 48 cap never cuts anything. -/
theorem forYou_fits (i : Fetched) (q : FeedQuery) (h : q.adsOnly = false) (hp : i.posts.length ≤ 35)
    (hm : i.prompts.length ≤ 2) (off : q.avoidServed = false) :
    ∃ s, forYouSelect q (forYouCandidates q i) = some s ∧ ((forYou i).execute q).selected = s.items := by
  obtain ⟨f1, _, f3, _⟩ := forYou_filters q i
  obtain ⟨s, blended, e, _, _, _, s4, s5, _⟩ := forYouSelect_spec q (forYouCandidates q i) h
  refine ⟨s, e, ?_⟩
  rw [forYou_selected, e]
  have : (runFilters [servedStage] q s.items).1 = s.items := by rw [runFilters_one]; simp [servedStage, off]
  show List.take forYouSize (runFilters [servedStage] q s.items).1 = _
  rw [this]
  apply List.take_of_length_le
  have := moduleCount_le (modulesOf (forYouCandidates q i)) blended.length
  rw [f3] at this s5
  rw [i.modules.1] at this
  have := f1.length_le
  simp only [resultSize] at s4
  simp only [forYouSize]; omega

/-- Ranked Following: the same selector without the other modules, so 38 is enough. -/
theorem rankedFollowing_end_to_end (i : Fetched) (q : FeedQuery) (h : q.adsOnly = false) (hp : i.posts.length ≤ 35)
    (only : i.wtf = [] ∧ i.prompts = [] ∧ i.push = none ∧ i.frames = [] ∧ i.directFrames = [] ∧ i.survey = none)
    (np : q.pushId = none) :
    let out := ((rankedFollowing i).execute q).selected
    (∃ s, forYouSelect q (forYouCandidates q i) = some s ∧ out = s.items) ∧ out.length ≤ 38 ∧
    SubBag (postsOf out) i.posts ∧ SubBag (adsOf out) i.ads ∧ (q.blender.checks = true → Clean fitsBeside out) := by
  intro out
  obtain ⟨f1, f2, f3, _⟩ := forYou_filters q i
  obtain ⟨s, blended, e, _, s2, s3, s4, s5, s6, _⟩ := forYouSelect_spec q (forYouCandidates q i) h
  obtain ⟨m1, m2, m3, m4, _, m6⟩ := i.modules
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := only
  have count : moduleCount (modulesOf (forYouCandidates q i)) blended.length ≤ 1 := by
    rw [f3]
    unfold moduleCount
    simp only [m1, m2, m3, m4, m6, o1, o2, o3, o4, o5, o6]
    have : ∀ n, planFrames [] n = [] := by
      intro n; simp only [planFrames, slottedRoutes, List.eraseDups_nil, List.filterMap_nil, List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.mergeSort_nil, List.map_nil, List.zip_nil_right]
      repeat' split
      all_goals simp
    simp [this]
  have len : s.items.length ≤ 36 := by
    have := f1.length_le
    simp only [resultSize] at s4; omega
  have same : (runFilters [sameAuthorStage] q i.lists.flatten).1 = forYouCandidates q i := by
    simp only [forYouCandidates, runFilters, sameAuthorStage, pushStage, List.filter_cons, List.filter_nil, np]
    by_cases h1 : q.dropSameAuthorAds = true <;> simp [h1]
  have eo : out = s.items := by
    have : out = (((forYouSelect q (runFilters [sameAuthorStage] q i.lists.flatten).1).map Selected.pair).getD ([], [])).1.take
        rankedFollowingSize := by
      show List.take _ (runFilters [] _ (runHydrators [] _ (select _ _ (runScorers [] _ (runFilters _ _
        (runHydrators [] _ (fetchAll _ _))).1)).1)).1 = _
      simp only [runHydrators, runScorers, List.filter_nil, List.foldl_nil, hydrateQuery]
      rfl
    rw [this, same, e]
    exact List.take_of_length_le (by show s.items.length ≤ 38; omega)
  rw [eo]
  exact ⟨⟨s, e, rfl⟩, by omega, s2.trans (.of_sublist f1), s3.trans (.of_sublist f2), s6⟩

/-! ### Scored posts to feed -/

theorem perm_map_lift {α β} (f : α → β) {xs : List α} {ys : List β} (h : (xs.map f).Perm ys) :
    ∃ l : List α, l.Perm xs ∧ l.map f = ys := by
  generalize hm : xs.map f = m at h
  induction h generalizing xs with
  | nil => exact ⟨xs, .refl _, hm⟩
  | cons b _ ih =>
    cases xs with
    | nil => simp at hm
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨l, p, e⟩ := ih hm.2
      exact ⟨x :: l, p.cons x, by simp [hm.1, e]⟩
  | swap a b l =>
    match xs, hm with
    | x :: y :: xs, hm =>
      simp only [List.map_cons, List.cons.injEq] at hm
      exact ⟨y :: x :: xs, .swap _ _ _, by simp [hm.1, hm.2.1, hm.2.2]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨l, p, e⟩ := ih1 hm
    obtain ⟨l', p', e'⟩ := ih2 e
    exact ⟨l', p'.trans p, e'⟩

/-- Weaker than `Keeps`: stages may copy a candidate but not invent an identity. -/
structure Pipeline.Draws {Q C K} (p : Pipeline Q C) (key : C → K) : Prop where
  hydrators : ∀ h ∈ p.hydrators ++ p.postHydrators, ∀ q cs o, (h.apply q cs o).map key = cs.map key
  scorers : ∀ s ∈ p.scorers, ∀ c r, key (s.update c r) = key c
  filters : ∀ f ∈ p.filters ++ p.postFilters, ∀ q cs, ∀ c ∈ (f.run q cs).1, c ∈ cs
  selector : ∀ q cs, ∀ c ∈ (p.selector.run q cs).1, key c ∈ cs.map key
  finalize : ∀ q cs, p.finalize q cs = cs

theorem Pipeline.Draws.origin {Q C K} {p : Pipeline Q C} {key : C → K} (k : p.Draws key) (q₀ : Q) :
    ∀ c ∈ (p.execute q₀).selected, ∃ s ∈ p.sources, s.enable (p.query q₀) = true ∧
      ∃ cs, s.run (p.query q₀) = some cs ∧ ∃ d ∈ cs, key d = key c := by
  intro c hc
  let q := p.query q₀
  let f := runFilters p.filters q (runHydrators p.hydrators q (fetchAll p.sources q))
  let s := select p.selector q (runScorers p.scorers q f.1)
  let g := runFilters p.postFilters q (runHydrators p.postHydrators q s.1)
  have h1 : c ∈ g.1 := by
    have : c ∈ p.finalize q (g.1.take (p.resultSize q)) := hc
    rw [k.finalize] at this; exact List.mem_of_mem_take this
  have h2 := runFilters_subset p.postFilters q _ (fun x hx => k.filters x (List.mem_append_right _ hx)) c h1
  have h3 : key c ∈ s.1.map key := by
    rw [← runHydrators_keys key p.postHydrators q s.1 (fun x hx => k.hydrators x (List.mem_append_right _ hx))]
    exact List.mem_map_of_mem h2
  have h4 : key c ∈ f.1.map key := by
    rw [← runScorers_keys key p.scorers q f.1 k.scorers]
    obtain ⟨d, hd, e⟩ := List.mem_map.mp h3
    rw [← e]
    have : d ∈ (select p.selector q (runScorers p.scorers q f.1)).1 := hd
    unfold select at this
    split at this
    · exact k.selector _ _ _ this
    · exact List.mem_map_of_mem this
  obtain ⟨d, hd, e⟩ := List.mem_map.mp h4
  have h5 := runFilters_subset p.filters q _ (fun x hx => k.filters x (List.mem_append_left _ hx)) d hd
  have h6 : key c ∈ (fetchAll p.sources q).map key := by
    rw [← runHydrators_keys key p.hydrators q _ (fun x hx => k.hydrators x (List.mem_append_left _ hx)), ← e]
    exact List.mem_map_of_mem h5
  obtain ⟨d, hd, e⟩ := List.mem_map.mp h6
  obtain ⟨s, hs, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨hs, he⟩ := List.mem_filter.mp hs
  cases hr : s.run (p.query q₀) with
  | none => simp [q, hr] at hd
  | some cs => exact ⟨s, hs, he, cs, hr, d, by simpa [q, hr] using hd, e⟩

section
variable (qh : List (QueryHydrator PQuery)) (ss : List (Source PQuery Cand))
  (hs : List (Hydrator PQuery Cand)) (fs : List (Filter PQuery Cand))
  (sc : List (Scorer PQuery Cand)) (ph : List (Hydrator PQuery Cand))

theorem phoenix_draws (h1 : ∀ h ∈ hs ++ ph, ∀ q cs o, (h.apply q cs o).map Cand.id = cs.map Cand.id)
    (h2 : ∀ s ∈ sc, ∀ c r, (s.update c r).id = c.id) (h3 : ∀ f ∈ fs, ∀ q cs, ∀ c ∈ (f.run q cs).1, c ∈ cs) :
    (phoenix qh ss hs fs sc ph).Draws Cand.id where
  hydrators := h1
  scorers := h2
  filters := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact h3 f hf
    · exact phoenixPost_sublist f hf
  selector := by
    intro q cs c hc
    obtain ⟨main, extras, e, _, sub, _, _, ex⟩ := selectTopK_shape q cs
    have acc := selectTopK_accounting q cs
    have hc : c ∈ main ++ extras := e ▸ hc
    rcases List.mem_append.mp hc with hc | hc
    · have := (sortDesc_perm Cand.key _).mem_iff.mp (sub.mem hc)
      exact List.mem_map_of_mem (List.mem_filter.mp this).1
    · obtain ⟨_, d, hd, rfl⟩ := ex c hc
      exact acc.mem_iff.mp (List.mem_map_of_mem (f := (·.id)) (List.mem_append_right _ hd))
  finalize := fun _ _ => rfl

/-- **Retrieval to screen.** `wire` is the `PostCandidate` to `ScoredPost` conversion;
only its id is assumed. Each organic post on the For You page is a distinct Phoenix
result, no two from one conversation, none marked for dropping, each retrieved by an
enabled source. The other hypotheses are the contracts of the hydrators, filters and
scorers that other modules model. -/
theorem home_end_to_end (h1 : ∀ h ∈ hs ++ ph, ∀ q cs o, (h.apply q cs o).map Cand.id = cs.map Cand.id)
    (h2 : ∀ s ∈ sc, ∀ c r, (s.update c r).id = c.id) (h3 : ∀ f ∈ fs, ∀ q cs, ∀ c ∈ (f.run q cs).1, c ∈ cs)
    (wire : Cand → Post) (hw : ∀ c, (wire c).id = c.id) (pq : PQuery) (rest : Fetched) (q : FeedQuery)
    (h : q.adsOnly = false) :
    let scored := ((phoenix qh ss hs fs sc ph).execute pq).selected
    let out := ((forYou { rest with posts := scored.map wire }).execute q).selected
    out.length ≤ 48 ∧ (q.blender.checks = true → Clean fitsBeside out) ∧
    ∃ picks : List Cand, postsOf out = picks.map wire ∧ picks.length ≤ 35 ∧ (picks.map Cand.convo).Nodup ∧
      ∀ c ∈ picks, c.dropAction = false ∧ c.dropAncillary = false ∧
        ∃ p ∈ postsOf out, p.id = c.id ∧ ∃ s ∈ ss, s.enable (hydrateQuery qh pq) = true ∧
          ∃ cs, s.run (hydrateQuery qh pq) = some cs ∧ ∃ d ∈ cs, d.id = c.id := by
  intro scored out
  obtain ⟨e1, e2, _, e4, _⟩ := forYou_end_to_end { rest with posts := scored.map wire } q h
  obtain ⟨p1, p2, p3, _⟩ := phoenix_output qh ss hs fs sc ph pq
  refine ⟨e1, e4, ?_⟩
  obtain ⟨r, hr⟩ := e2
  obtain ⟨l, lp, le⟩ := perm_map_lift wire hr.symm
  obtain ⟨picks, more, el, em, _⟩ := List.map_eq_append_iff.mp le
  have sub : SubBag picks scored := ⟨more, el ▸ lp⟩
  refine ⟨picks, em.symm, Nat.le_trans sub.length_le p1, (sub.map Cand.convo).nodup p2, ?_⟩
  intro c hc
  obtain ⟨d1, d2⟩ := p3 c (sub.mem hc)
  exact ⟨d1, d2, wire c, by show _ ∈ postsOf out; rw [← em]; exact List.mem_map_of_mem hc, hw c,
    (phoenix_draws qh ss hs fs sc ph h1 h2 h3).origin pq c (sub.mem hc)⟩
end

/-! ## 10. Following: newest first, page after page -/

/-- `ReverseChronPostsPipeline` over the hits Night Owl returned. -/
def reverseChron (hits : Option (List Cand)) (hs : List (Hydrator Unit Cand)) (fs : List (Filter Unit Cand))
    (ph : List (Hydrator Unit Cand)) (pf : List (Filter Unit Cand)) : Pipeline Unit Cand where
  sources := [{ run := fun _ => hits.map fun cs => cs.mergeSort fun a b => decide (b.id ≤ a.id) }]
  hydrators := hs
  filters := fs
  selector := { run := fun _ cs => (sortDesc Cand.key cs, []) }
  postHydrators := ph
  postFilters := pf
  resultSize := fun _ => pageSize

def tag (c : Cand) : Nat × Option Rat := (c.id, c.score)

/-- The source gives every hit score 0, so the passthrough selector's stable sort
changes nothing and ids stay in descending order to the end. -/
theorem reverseChron_order (hits : Option (List Cand)) (hs fs ph pf)
    (zero : ∀ cs ∈ hits, ∀ c ∈ cs, c.score = some 0)
    (h1 : ∀ h ∈ hs ++ ph, ∀ q cs o, (h.apply q cs o).map tag = cs.map tag)
    (h2 : ∀ f ∈ fs ++ pf, ∀ q cs, ((f.run q cs).1).Sublist cs) :
    let out := ((reverseChron hits hs fs ph pf).execute ()).selected
    out.length ≤ 101 ∧ (out.map (·.id)).Sublist (((hits.getD []).mergeSort fun a b => decide (b.id ≤ a.id)).map (·.id)) ∧
    out.Pairwise (fun a b => b.id ≤ a.id) := by
  intro out
  let src := (hits.getD []).mergeSort fun a b => decide (b.id ≤ a.id)
  have filt : ∀ (gs : List (Filter Unit Cand)), (∀ f ∈ gs, ∀ q cs, ((f.run q cs).1).Sublist cs) → ∀ cs,
      ((runFilters gs () cs).1).Sublist cs := by
    intro gs hg cs
    have : ∀ (l : List (Filter Unit Cand)), (∀ f ∈ l, f ∈ gs) → ∀ acc : List Cand × List Cand,
        ((l.foldl (filterStep ()) acc).1).Sublist acc.1 := by
      intro l
      induction l with
      | nil => intro _ acc; exact .refl _
      | cons a l ih =>
        intro m acc
        exact (ih (fun x hx => m x (List.mem_cons_of_mem _ hx)) _).trans (hg a (m a List.mem_cons_self) () acc.1)
    exact this _ (fun x hx => (List.mem_filter.mp hx).1) (cs, [])
  let a := runHydrators hs () src
  let b := (runFilters fs () a).1
  let c := runHydrators ph () (sortDesc Cand.key b)
  let d := (runFilters pf () c).1
  have eo : out = d.take pageSize := by
    show List.take _ (runFilters _ _ (runHydrators _ _ (select _ _ (runScorers [] _ (runFilters _ _
      (runHydrators _ _ (fetchAll _ _))).1)).1)).1 = _
    have : fetchAll (reverseChron hits hs fs ph pf).sources () = src := by
      cases hits <;> simp [fetchAll, reverseChron, src]
    simp only [runScorers, List.filter_nil, List.foldl_nil, hydrateQuery] at this ⊢
    rw [this]; rfl
  have ta : a.map tag = src.map tag := runHydrators_keys tag hs () src fun h hh => h1 h (List.mem_append_left _ hh)
  have tb : (b.map tag).Sublist (src.map tag) := by
    rw [← ta]; exact (filt fs (fun f hf => h2 f (List.mem_append_left _ hf)) a).map _
  have allzero : ∀ t ∈ src.map tag, t.2 = some 0 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have := List.mem_mergeSort.mp hx
    cases hits with
    | none => simp at this
    | some cs => exact zero cs rfl x this
  have still : sortDesc Cand.key b = b := by
    apply List.mergeSort_of_pairwise
    refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
    intro x y hx hy _
    have sx : x.score = some 0 := allzero _ (tb.mem (List.mem_map_of_mem hx))
    have sy : y.score = some 0 := allzero _ (tb.mem (List.mem_map_of_mem hy))
    simp [Cand.key, sx, sy, Sc.le]
  have tc : c.map tag = b.map tag := by
    show (runHydrators ph () (sortDesc Cand.key b)).map tag = _
    rw [still]; exact runHydrators_keys tag ph () b fun h hh => h1 h (List.mem_append_right _ hh)
  have td : (out.map tag).Sublist (src.map tag) := by
    rw [eo]
    refine ((List.take_sublist _ _).map _).trans ?_
    refine ((filt pf (fun f hf => h2 f (List.mem_append_right _ hf)) c).map tag).trans ?_
    rw [tc]; exact tb
  have ids : (out.map (·.id)).Sublist (src.map (·.id)) := by
    have := td.map Prod.fst
    simpa [List.map_map, Function.comp_def, tag] using this
  refine ⟨by rw [eo]; exact List.length_take_le _ _, ids, ?_⟩
  have s : src.Pairwise fun a b => decide (b.id ≤ a.id) = true :=
    List.pairwise_mergeSort (fun a b c h k => by simp at *; omega) (fun a b => by simp; omega) _
  have : (src.map (·.id)).Pairwise fun a b => b ≤ a := by
    rw [List.pairwise_map]; exact s.imp fun h => by simpa using h
  exact List.pairwise_map.mp (this.sublist ids)

theorem organic_length (xs : List Item) (h : Organic xs) : xs.length = (postsOf xs).length + (adsOf xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases h x List.mem_cons_self with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp <;> omega

/-- If posts and ads fit together, the blender shows every post. -/
theorem following_keeps (least size : Nat) (ps : List Post) (ads : List Ad) (h : ps.length + ads.length ≤ size) :
    postsOf (following least size ps ads).1 = ps := by
  unfold following
  split
  · simp
  · simp only
    obtain ⟨uf, un⟩ := units_flatten ps
    generalize hr : followLoop _ _ _ _ _ = r
    obtain ⟨a, b, _⟩ : _ := hr ▸ followLoop_spec (requested ads) (units ps)
      (requested ads - min (max ((ads.head?.map Ad.pos).getD 1).toNat 1) (requested ads)) (ads.map (·, none)) 0 un
    obtain ⟨i1, i2, i3⟩ := rows_items r.rows
    rw [a, uf] at i1
    have small : (r.rows.flatMap rowItems).length ≤ size := by
      have la : (adsOf (r.rows.flatMap rowItems)).length ≤ ads.length := by
        rw [i2]; have := b.length_eq; simp at this; omega
      have : (r.rows.flatMap rowItems).length = (postsOf (r.rows.flatMap rowItems)).length +
          (adsOf (r.rows.flatMap rowItems)).length :=
        organic_length _ i3
      rw [this, i1]; omega
    -- a list within the limit only loses a trailing ad
    have : ∀ xs : List Item, xs.length ≤ size → postsOf (finish size xs).1 = postsOf xs := by
      intro xs hx
      unfold finish
      simp only [List.take_of_length_le hx]
      split
      · rename_i a h
        obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.mp h
        rw [e]; simp
      · rfl
    rw [this _ small, i1]

theorem conversation_ads (xs : List Item) : adsOf (conversationFilter xs).1 = adsOf xs :=
  filterMap_filter_keep _ _ _ fun x h => by cases x <;> simp [Item.ad?] at h; rfl

theorem posts_filter (f : Item → Bool) (k : Post → Bool) (h : ∀ p, f (.post p) = k p) (xs : List Item) :
    postsOf (xs.filter f) = (postsOf xs).filter k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases x with
    | post p => rw [h, postsOf_post, List.filter_cons]; split <;> simp [ih]
    | _ => split <;> exact ih

theorem conversation_posts (xs : List Item) :
    postsOf (conversationFilter xs).1 = (postsOf xs).filter (moduleKeep (postsOf xs)) :=
  posts_filter _ _ (fun _ => rfl) xs

def followingCandidates (q : FeedQuery) (i : Fetched) : List Item :=
  (runFilters [sameAuthorStage, conversationStage] q i.lists.flatten).1

/-- **Following, whole pipeline.** At most 112 items; organic posts keep the order
they arrived in, newest first; every ad stands between two posts it may sit beside. -/
theorem following_end_to_end (i : Fetched) (q : FeedQuery) (h : q.adsOnly = false) :
    let out := ((followingFeed i).execute q).selected
    let shown := i.posts.filter (moduleKeep i.posts)
    out.length ≤ 112 ∧ postsOf out <+: shown ∧ SubBag (adsOf out) i.ads ∧ Clean fitsBeside out ∧
    (shown.length + i.ads.length ≤ 110 → i.prompts.length ≤ 1 → postsOf out = shown) := by
  intro out shown
  obtain ⟨hp, ha⟩ := i.posts_ads
  let ys := if q.dropSameAuthorAds then (sameAuthorFilter i.lists.flatten).1 else i.lists.flatten
  have e : followingCandidates q i = (conversationFilter ys).1 := by
    simp only [followingCandidates, runFilters, sameAuthorStage, conversationStage, List.filter_cons, List.filter_nil, ys]
    by_cases h1 : q.dropSameAuthorAds = true <;> simp [h1, filterStep]
  have y1 : postsOf ys = i.posts := by
    show postsOf (if _ then _ else _) = _; split
    · rw [sameAuthor_posts, hp]
    · exact hp
  have y2 : (adsOf ys).Sublist i.ads := by
    show (adsOf (if _ then _ else _)).Sublist _; split
    · rw [← ha]; exact filterMap_filter_sublist _ _ _
    · rw [ha]; exact .refl _
  have y3 : modulesOf ys = modulesOf i.lists.flatten := by
    show modulesOf (if _ then _ else _) = _; split
    · exact modulesOf_filter _ (fun x hx => by cases x <;> simp [Item.isModule] at hx <;> rfl) _
    · rfl
  generalize hx : followingCandidates q i = xs at *
  have x1 : postsOf xs = shown := by rw [e, conversation_posts, y1]
  have x2 : (adsOf xs).Sublist i.ads := by rw [e, conversation_ads]; exact y2
  have x3 : (modulesOf xs).prompts = i.prompts := by
    rw [e, show (modulesOf (conversationFilter ys).1) = modulesOf ys from
      modulesOf_filter _ (fun x hx => by cases x <;> simp [Item.isModule] at hx <;> rfl) _, y3]; exact i.modules.1
  obtain ⟨b1, _, b3⟩ := following_spec q.followingMinPosts followingAdLimit (postsOf xs) (adsOf xs)
  generalize hb : (following q.followingMinPosts followingAdLimit (postsOf xs) (adsOf xs)).1 = bl at b1 b3
  let s1 := insertPrompts (modulesOf xs).prompts 0 bl
  let s2 := if 10 < (postsOf xs).length then insertAt 6 ((modulesOf xs).wtf.head?.map .wtf) s1 else s1
  have p1 : Adorned _ bl s1 := insertPrompts_adorned (modulesOf xs).prompts 0 bl (Nat.zero_le _)
  have p2 : ∃ n, n ≤ (modulesOf xs).prompts.length + 1 ∧ Adorned n bl s2 := by
    simp only [s2]; split
    · exact ⟨_, by have := toList_le ((modulesOf xs).wtf.head?.map Item.wtf); omega,
        p1.trans (insertAt_adorned 6 _ s1 (by intro x; cases (modulesOf xs).wtf.head? <;> simp; rintro rfl; rfl))⟩
    · exact ⟨_, by omega, p1⟩
  obtain ⟨n, hn, p2⟩ := p2
  have eo : out = s2.take followingSize := by
    have : out = (followingSelect q (followingCandidates q i)).items.take followingSize := by
      show List.take _ (runFilters [] _ (runHydrators [] _ (select _ _ (runScorers [] _ (runFilters _ _
        (runHydrators [] _ (fetchAll _ _))).1)).1)).1 = _
      simp only [runHydrators, runScorers, List.filter_nil, List.foldl_nil, hydrateQuery]
      rfl
    rw [this, hx]
    simp only [followingSelect, h, Bool.false_eq_true, ite_false, hb]
    rfl
  have pre : out ++ s2.drop followingSize = s2 := by rw [eo]; exact List.take_append_drop _ _
  have cl : Clean fitsBeside s2 := p2.clean _ ((Guard.clean (fun _ _ _ r => r) _ b1.organic).1 b1.guard)
  refine ⟨by rw [eo]; exact List.length_take_le _ _, ?_, ?_, ?_, ?_⟩
  · rw [← x1]
    refine List.IsPrefix.trans ⟨postsOf (s2.drop followingSize), ?_⟩ b3
    rw [← postsOf_append, pre, p2.posts]
  · refine SubBag.trans (SubBag.of_sublist ?_) (b1.ads.trans (.of_sublist x2))
    rw [← p2.ads, eo]; exact (List.take_sublist _ _).filterMap _
  · rw [← pre] at cl; exact cl.append_left
  · intro small few
    have len : bl.length ≤ 110 := by
      have := b1.length
      rw [x1] at this
      simp only [followingAdLimit] at this; omega
    have : out = s2 := by
      rw [eo]; apply List.take_of_length_le
      rw [p2.length]; rw [x3] at hn; simp only [followingSize]; omega
    rw [this, p2.posts, ← hb, following_keeps, x1]
    have := x2.length_le
    rw [x1]; simp only [followingAdLimit]; omega

/-! ### Night Owl pages

The search service is outside the repository. `page` states what the client code
relies on: up to 101 matching ids below the cursor, newest first. -/

def below (b : Option Nat) (i : Nat) : Bool := b.all (i < ·)

def page (ids : List Nat) (b : Option Nat) : List Nat := ((newestFirst ids).filter (below b)).take pageSize

theorem newestFirst_strict {ids : List Nat} (h : ids.Nodup) : (newestFirst ids).Pairwise (· > ·) := by
  have s : (newestFirst ids).Pairwise fun a b => decide (b ≤ a) = true :=
    List.pairwise_mergeSort (fun a b c h k => by simp at *; omega) (fun a b => by simp; omega) _
  have n : (newestFirst ids).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr h
  exact (s.and n).imp fun h => by have := h.1; have := h.2; simp at *; omega

/-- `bottom_tweet_id`: the smallest positive id that survived the filters. -/
def bottomId (kept : List Nat) : Option Nat := (kept.filter (0 < ·)).min?

/-- One step of scrolling. The next page is strictly older than everything shown,
and nothing between two pages is skipped. -/
theorem next_page {ids : List Nat} (h : ids.Nodup) {b : Option Nat} {kept : List Nat} {c : Nat}
    (sub : ∀ x ∈ kept, x ∈ page ids b) (hc : bottomId kept = some c) :
    (∀ x ∈ page ids (some c), ∀ y ∈ kept, 0 < y → x < y) ∧ (∀ b', b = some b' → c < b') ∧
    (∀ i ∈ ids, below b i = true → c ≤ i → i ∈ page ids b) := by
  obtain ⟨cm, cl⟩ := List.min?_eq_some_iff.mp hc
  obtain ⟨ck, c0⟩ := List.mem_filter.mp cm
  have cp := sub c ck
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hy0
    have := (List.mem_filter.mp (List.mem_of_mem_take hx)).2
    have := cl y (List.mem_filter.mpr ⟨hy, by simpa using hy0⟩)
    simp [below] at *; omega
  · intro b' hb
    have := (List.mem_filter.mp (List.mem_of_mem_take cp)).2
    simpa [below, hb] using this
  · intro i hi hb hci
    have hl : i ∈ (newestFirst ids).filter (below b) :=
      List.mem_filter.mpr ⟨(List.mergeSort_perm _ _).mem_iff.mpr hi, hb⟩
    rw [← List.take_append_drop pageSize ((newestFirst ids).filter (below b))] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact hl
    · have s := (newestFirst_strict h).filter (below b)
      rw [← List.take_append_drop pageSize ((newestFirst ids).filter (below b)), List.pairwise_append] at s
      have := s.2.2 c cp i hl
      omega

/-- Scroll to the end, following each page's bottom cursor. `keep` is what the
filters let through. -/
def scroll (ids : List Nat) (keep : Nat → Bool) : Nat → Option Nat → List Nat
  | 0, _ => []
  | n+1, b =>
    let kept := (page ids b).filter keep
    kept ++ match bottomId kept with
      | none => []
      | some c => scroll ids keep n (some c)

/-- **Scrolling returns exactly the filtered timeline**: every post that passes, once,
newest first. The hypothesis matters: a full page with no survivor has no new
cursor, and `stalled_cursor` shows what happens then. -/
theorem scroll_complete {ids : List Nat} (h : ids.Nodup) (pos : ∀ i ∈ ids, 0 < i) (keep : Nat → Bool)
    (alive : ∀ b, page ids b ≠ [] → ((page ids b).filter keep) ≠ []) (n : Nat) (b : Option Nat)
    (hn : ((newestFirst ids).filter (below b)).length < n) :
    scroll ids keep n b = ((newestFirst ids).filter (below b)).filter keep := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    generalize hL : (newestFirst ids).filter (below b) = L at hn
    have hpg : page ids b = L.take pageSize := by simp [page, hL]
    have s : L.Pairwise (· > ·) := hL ▸ (newestFirst_strict h).filter _
    have mem : ∀ x ∈ L, x ∈ ids := fun x hx =>
      (List.mergeSort_perm _ _).mem_iff.mp (List.mem_filter.mp (hL ▸ hx)).1
    simp only [scroll]
    cases hb : bottomId ((page ids b).filter keep) with
    | none =>
      have e0 : (page ids b).filter keep = [] := by
        rw [bottomId, List.min?_eq_none_iff, List.filter_eq_nil_iff] at hb
        rw [List.eq_nil_iff_forall_not_mem]
        intro x hx
        have := hb x hx
        have := pos x (mem x (List.mem_of_mem_take (hpg ▸ (List.mem_filter.mp hx).1)))
        simp at *; omega
      have : L = [] := by
        cases L with
        | nil => rfl
        | cons x L => exact absurd e0 (alive b (by rw [hpg]; simp [pageSize]))
      simp [e0, this]
    | some c =>
      obtain ⟨cm, cl⟩ := List.min?_eq_some_iff.mp hb
      have cg := (List.mem_filter.mp cm).1
      have cT : c ∈ L.take pageSize := hpg ▸ (List.mem_filter.mp cg).1
      have s' := s
      rw [← List.take_append_drop pageSize L, List.pairwise_append] at s'
      have older : (newestFirst ids).filter (below (some c)) = L.filter (below (some c)) := by
        rw [← hL, List.filter_filter]
        apply List.filter_congr
        intro x _
        have := (List.mem_filter.mp (hL ▸ List.mem_of_mem_take cT : c ∈ (newestFirst ids).filter (below b))).2
        cases b <;> simp [below] at this ⊢
        omega
      have shorter : (L.filter (below (some c))).length < L.length := by
        apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
        intro e
        have := List.length_filter_eq_length_iff.mp e c (List.mem_of_mem_take cT)
        simp [below] at this
      simp only []
      rw [ih (some c) (by rw [older]; omega), older, hpg]
      conv => rhs; rw [← List.take_append_drop pageSize L, List.filter_append]
      congr 1
      conv => lhs; rw [← List.take_append_drop pageSize L, List.filter_append, List.filter_append]
      have t0 : ((L.take pageSize).filter (below (some c))).filter keep = [] := by
        rw [List.filter_filter, List.filter_eq_nil_iff]
        intro x hx
        simp only [Bool.and_eq_true, not_and, Bool.not_eq_true]
        intro hk
        have := cl x (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpg ▸ hx, hk⟩, by
          simpa using pos x (mem x (List.mem_of_mem_take hx))⟩)
        simp [below]; omega
      have d0 : (L.drop pageSize).filter (below (some c)) = L.drop pageSize := by
        rw [List.filter_eq_self]
        intro x hx
        have := s'.2.2 c cT x hx
        simp [below]; omega
      rw [t0, d0, List.nil_append]

/-! ### The cursors the server writes -/

theorem positive_some {i : Int} (h : 0 < i) : positive (some i) = some i := by simp [positive, h]

/-- The bottom cursor of a Following page asks for ids below that page's bottom. -/
theorem bottom_cursor_asks (n : Nat) (first : Int) (top bottom : Option Int) (req : Option Cursor) (hasPost : Bool)
    (m : PageMeta) (c : Nat) (hm : m.bottomId = some (c : Int)) (hc : 0 < c)
    (hr : ∀ r ∈ req, r.kind = some .bottom ∨ r.kind = none) :
    askFor (some (followingCursors n first top bottom req hasPost m).2) = some (.before c) := by
  have ng : wantsGap req hasPost m = false := by
    unfold wantsGap
    cases req with
    | none => rfl
    | some r => rcases hr r rfl with e | e <;> simp [e]
  have : (0 : Int) < c := by omega
  simp [followingCursors, ng, hm, askFor, positive_some this]

/-- When filters remove a whole page, no post sets a new bottom. The cursor then
repeats the request, so the client gets the same page again. -/
theorem stalled_cursor (n : Nat) (first : Int) (top : Option Int) (r : Cursor) (hasPost : Bool) (m : PageMeta)
    (kind : r.kind = some .bottom) (hm : m.bottomId = none) (i : Int) (hi : r.id = some i) (h0 : 0 < i) :
    askFor (some (followingCursors n first top none (some r) hasPost m).2) = askFor (some r) := by
  have ng : wantsGap (some r) hasPost m = false := by simp [wantsGap, kind]
  simp [followingCursors, ng, hm, askFor, kind, hi, positive_some h0]

/-- A truncated refresh leaves a gap cursor that asks for exactly the missing span. -/
theorem gap_cursor_asks (n : Nat) (first : Int) (top bottom : Option Int) (r : Cursor) (m : PageMeta) (c i : Int)
    (kind : r.kind = some .top) (nb : r.boundary = none) (tr : m.truncated = true) (hm : m.bottomId = some c)
    (hc : 0 < c) (hi : r.id = some i) (h0 : 0 < i) :
    askFor (some (followingCursors n first top bottom (some r) true m).2) = some (.since i (some c)) := by
  have g : wantsGap (some r) true m = true := by simp [wantsGap, kind, tr]
  simp [followingCursors, g, hm, askFor, hi, positive_some h0, positive_some hc, nb, show positive none = none from rfl]

theorem entrySorts_strict (n : Nat) (first : Int) : (entrySorts n first).Pairwise (· > ·) := by
  unfold entrySorts
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by omega

/-- Sort indices fall through one response and on into the next. -/
theorem sorts_continue (n m : Nat) (first now : Int) (top bottom : Option Int) (req : Option Cursor) (hasPost : Bool)
    (pm : PageMeta) :
    let c := (followingCursors n first top bottom req hasPost pm).2
    ∀ x ∈ entrySorts n first, ∀ y ∈ entrySorts m (firstSort now (some c)), y < (cursorSorts n first).2 ∧
      (cursorSorts n first).2 < x := by
  intro c x hx y hy
  have e : firstSort now (some c) = (cursorSorts n first).2 - 2 := by
    simp only [c, followingCursors]
    split <;> simp [firstSort]
  rw [e] at hy
  simp only [entrySorts, List.mem_map, List.mem_range] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  simp only [cursorSorts]
  split <;> constructor <;> omega

/-! ## 11. Worked cases worth knowing -/

theorem requested_eq (ads : List Ad) : requested ads =
    match minGap (((ads.take 4).map (·.pos)).foldr (insertBy fun a b => decide (a ≤ b)) []) with
    | some d => if 3 ≤ d then d else 3
    | none => 3 := by
  unfold requested
  rw [mergeSort_eq_insert _ (fun a b c h k => by simp at *; omega) (fun a b => by simp; omega)]

/-- The default blender can move the top-ranked post. Post 1 is medium risk, so an
ordinary ad may not touch it: posts 3 and 2 take the places around the ad and post 1
falls to third among the posts. -/
example : (slotSpread {} [{ id := 1, verdict := .medium }, { id := 2 }, { id := 3 }, { id := 4 }, { id := 5 }]
    [{ id := 9 }]).1.map (fun | .post p => p.id | .ad a => a.id | _ => 0) = [3, 9, 2, 1, 4, 5] := by
  simp only [slotSpread, requested_eq]
  decide +kernel

/-- 35 posts, 3 prompts, a user module, a pushed post, 8 frames and a survey make 49
items, so the 48 cap cuts the lowest-ranked post. -/
def fullFeed : Fetched where
  posts := (List.range 35).map fun i => { id := i + 1 }
  prompts := [1, 2, 3]
  wtf := [1]
  push := some { id := 100 }
  frames := (List.range 8).map fun i => ("/cards/soccer/timelineCarousel", i)
  survey := some 1

theorem fullFeed_overflows : ∃ s, forYouSelect {} fullFeed.lists.flatten = some s ∧ s.items.length = 49 ∧
    ((forYou fullFeed).execute { dropSameAuthorAds := false }).selected.length = 48 := by
  have frames : ∀ n, (planFrames fullFeed.frames n).length = 8 := by
    intro n
    simp only [planFrames, List.length_take, List.length_mergeSort, List.length_append, List.length_map]
    refine Nat.min_eq_left (Nat.le_trans ?_ (Nat.le_add_right _ _))
    decide +kernel
  obtain ⟨p, a⟩ := fullFeed.posts_ads
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fullFeed.modules
  have len := (addModules_adorned 6 (modulesOf fullFeed.lists.flatten) (plain fullFeed.posts)).length
  have pl : (plain fullFeed.posts).length = 35 := by simp [plain, fullFeed]
  have count : moduleCount (modulesOf fullFeed.lists.flatten) 35 = 14 := by
    unfold moduleCount
    simp only [m1, m2, m3, m4, m5, m6]
    rw [show fullFeed.directFrames = [] from rfl, List.append_nil, frames]; rfl
  have run : ∀ q : FeedQuery, q.adsOnly = false → q.blender = .slotSpread {} → q.carouselPosition = 6 →
      ∃ s, forYouSelect q fullFeed.lists.flatten = some s ∧ s.items.length = 49 := by
    intro q h1 h2 h3
    refine ⟨_, by simp only [forYouSelect, h1, h2, p, a, Bool.false_eq_true, ite_false, Blender.run]; rfl, ?_⟩
    show (addModules q.carouselPosition (modulesOf fullFeed.lists.flatten)
      (slotSpread {} fullFeed.posts fullFeed.ads).1).length = 49
    rw [h3, show (slotSpread {} fullFeed.posts fullFeed.ads).1 = plain fullFeed.posts by
      simp [slotSpread, show fullFeed.ads = [] from rfl], len, pl, count]
  obtain ⟨s, e, l⟩ := run {} rfl rfl rfl
  obtain ⟨t, e', l'⟩ := run { dropSameAuthorAds := false } rfl rfl rfl
  refine ⟨s, e, l, ?_⟩
  rw [forYou_selected, show forYouCandidates { dropSameAuthorAds := false } fullFeed = fullFeed.lists.flatten from rfl, e',
    runFilters_one]
  show (List.take 48 t.items).length = 48
  rw [List.length_take, l']; rfl

/-- Following blends into 110 places. The code caps posts at 101 but leaves the ad
count to the ad server. With 20 ads, 11 posts fall off the end, yet the bottom
cursor is taken from all 101 posts, so the next page starts below the lost ones. -/
example :
    let ps := (List.range 101).map fun i => ({ id := 101 - i, verdict := .safe } : Post)
    let ads := (List.range 20).map fun (i : Nat) => ({ id := i, pos := 1 + 3 * i } : Ad)
    let shown := (postsOf (following 2 followingAdLimit ps ads).1).map (·.id)
    shown.length = 90 ∧ bottomId (ps.map (·.id)) = some 1 ∧ 5 ∉ shown ∧ 5 ∉ page (ps.map (·.id)) (some 1) := by
  refine ⟨?_, by decide +kernel, ?_, fun h => ?_⟩
  · simp only [following, requested_eq]; decide +kernel
  · simp only [following, requested_eq]; decide +kernel
  · have := (List.mem_filter.mp (List.mem_of_mem_take h)).2
    simp [below] at this

end Delivery
