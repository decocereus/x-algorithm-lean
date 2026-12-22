import HydrationProof.Sources
import HydrationProof.CachedSpec
import HydrationProof.PublishedSource
import HydrationProof.Refused

/-!
# Hydration keeps the length. Does it keep the order?

`framework-4` says that hydrator updates keep length and order when an output has the wrong length or an
error. `framework-2` says that components that run at the same time give the result of the ordered sequential
model. Both are studied on the text of `candidate-pipeline` itself. `HydrationProof` reads the text with a
parser, gives the trees a meaning in `Eval.lean` and proves what each function computes for every input.

**Length** is kept by every hydrator, whatever it returns. The type `&mut [C]` allows nothing else.

**Order** is not guaranteed by the interface, even for an output with the wrong length or an error
(`broken_output_order_not_kept`). A plain hydrator with one error can still overwrite the IDs of the other
candidates. A two-phase hydrator that fetched too few values can still permute the slice. An output of which
nothing can be used changes nothing (`Failed.nothing`). The order holds for a hydrator that keeps the default
methods and whose `update` keeps the ID, and this condition is exact (`one_keeps_iff`). It also holds for all
hydrators that are published (`published_keep_ids`, `published_keep_slots`).

`notes/Hydration.md` lists what is not covered.
-/
namespace Hydration
open Bridge (Rs)
open HydrationProof
variable {Q C : Type}

/-! ## The stage, from `hydrate` down to `update_all` -/

theorem linked (S : Sched Q C) (ps : List (Part Q C)) : Linked (link S ps) "hydrator" (ps.map Part.comp) where
  enable := by
    refine ⟨_, rfl, fun i h q s hi => ?_⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨p, hp, rfl⟩ := hi
    simp only [hp]
  fetch := by
    refine ⟨_, rfl, fun i h q cs t s hi => ?_⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨p, hp, rfl⟩ := hi
    simp only [hp]
    cases p with
    | one h => exact h.fetch_output_run i q cs t s
    | two h => exact h.fetch_output_run i q cs t s
  apply := by
    refine ⟨_, rfl, fun i h q cs₀ cs o a s hi ho hs => ?_⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨p, hp, rfl⟩ := hi
    simp only [hp]
    cases p with
    | one h => exact h.comp_apply i a q cs₀ cs o s ho hs
    | two h => exact h.comp_apply i a q cs₀ cs o s ho hs

/-- The hydrators whose outputs are applied. `sp`: the pipeline has `spawned_hydrators`. -/
def applied (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q) : List Nat :=
  if sp then survivors S (enabledIds (ps.map Part.comp) q) else enabledIds (ps.map Part.comp) q

/-- The candidates after the stage. -/
def after (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q) (cs : List C) : List C :=
  merge (ps.map Part.comp) q cs (applied S ps sp q)

/-- None of the hydrators that count panics. -/
def calm (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q) (cs : List C) : Bool :=
  (applied S ps sp q).all fun i => (fetched (ps.map Part.comp) q cs i).isSome

theorem mapM_futOf {α β : Type} (o : α → Option β) (xs : List α) (v : Val Q C) :
    futOf ((xs.mapM o).map fun _ => v) = if xs.all fun x => (o x).isSome then .fut v else .futPanic := by
  rw [← mapM_all]
  cases xs.mapM o <;> rfl

/-- **The hydration stage of the published pipeline**, for any hydrators, any outputs, any order in which
the tasks finish and any cancelled tasks. If a task panics, so does the stage. Otherwise it returns `after`. -/
theorem hydrate_stage (S : Sched Q C) (hS : SortsByKey S.unstable) (ps : List (Part Q C)) (sp : Bool) (q : Q)
    (cs : List C) (s : St Q C) :
    hydrate S ps sp q cs s =
      .ok (if calm S ps sp q cs then .fut (cands (after S ps sp q cs)) else .futPanic) s := by
  have F : (enabledIds (ps.map Part.comp) q).length < (link S ps).fuel := by
    have := List.length_filter_le (fun i => ((ps.map Part.comp)[i]?).any (·.enable q)) (List.range (ps.map Part.comp).length)
    simp only [List.length_range, List.length_map] at this
    simp only [link, enabledIds, List.length_map]; omega
  have H := hydrate_run (linked S ps) sp hS ⟨_, rfl, fun _ => rfl⟩ q cs s F
  rw [List.length_map] at H
  rw [hydrate, H, mapM_futOf]; rfl

theorem hydrate_post_stage (S : Sched Q C) (ps : List (Part Q C)) (q : Q) (cs : List C) (s : St Q C) :
    hydratePost S ps q cs s =
      .ok (if calm S ps false q cs then .fut (cands (after S ps false q cs)) else .futPanic) s := by
  have H := hydrate_post_selection_run (linked S ps) false q cs s
  rw [List.length_map] at H
  rw [hydratePost, H, mapM_futOf]; rfl

/-! ## framework-4: length and order -/

/-- **Length is kept by any hydrators.** Nothing is assumed about what they return or do. -/
theorem length_kept (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q) (cs : List C) :
    (after S ps sp q cs).length = cs.length := merge_length ..

/-- What the plain hydrator `h` makes of the candidate `c` at position `i`. -/
def slot (h : Hyd Q C) (q : Q) (cs : List C) (i : Nat) (c : C) : C :=
  match h.hydrate q cs with
  | none => c
  | some rs => if rs.length = cs.length then (match rs[i]? with | some (.ok x) => h.update c x | _ => c) else c

theorem one_apply (h : Hyd Q C) (q : Q) (cs acc : List C) (o : Val Q C) (ho : h.comp.fetch q cs = some o)
    (l : acc.length = cs.length) (i : Nat) : (h.comp.apply q acc o)[i]? = acc[i]?.map (slot h q cs i) := by
  simp only [Hyd.comp, Hyd.out, Option.map_eq_some_iff] at ho
  obtain ⟨rs, hr, rfl⟩ := ho
  simp only [Hyd.comp, output, answers, ite_true, Hyd.unanswer_map, settle_get]
  by_cases e : rs.length = cs.length
  · by_cases hi : i < cs.length
    · have h1 : i < acc.length := by omega
      simp [slot, hr, checked, e, h1, apply1]
      rcases rs[i]? with _ | _ | _ <;> rfl
    · simp [List.getElem?_eq_none (show acc.length ≤ i by omega)]
  · by_cases hi : i < cs.length
    · have h1 : i < acc.length := by omega
      simp [slot, hr, checked, e, mismatch, h1, hi, apply1]
    · simp [List.getElem?_eq_none (show acc.length ≤ i by omega)]

/-- **Storage positions, in both ways to run the stage.** With plain hydrators, slot `i` of the result is
candidate `i` of the input, updated by the `i`-th answer of each hydrator that counts, in declaration order. A
hydrator whose task the runtime cancelled does not count. -/
theorem slots_after (S : Sched Q C) (hs : List (Hyd Q C)) (sp : Bool) (q : Q) (cs : List C)
    (hc : calm S (hs.map .one) sp q cs = true) (i : Nat) :
    (after S (hs.map .one) sp q cs)[i]? =
      cs[i]?.map fun c => ((applied S (hs.map .one) sp q).filterMap (hs[·]?)).foldl (fun c h => slot h q cs i c) c := by
  unfold after
  have R := foldl_ids hs (fun c h => slot h q cs i c)
    (fun c j => match hs[j]? with | some h => slot h q cs i c | none => c) (fun _ j => by cases hs[j]? <;> rfl)
  simp only [← R]
  rw [calm] at hc
  unfold merge
  generalize applied S (hs.map .one) sp q = ids at hc
  suffices ∀ acc : List C, acc.length = cs.length →
      (ids.foldl (applyAt ((hs.map .one).map Part.comp) q cs) acc)[i]? =
        acc[i]?.map fun c => ids.foldl (fun c j => match hs[j]? with | some h => slot h q cs i c | none => c) c from
    this cs rfl
  induction ids with
  | nil => intro acc _; simp
  | cons j ids ih =>
    intro acc l
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rw [List.foldl_cons, ih hc.2 _ ((applyAt_length ..).trans l)]
    have h1 := hc.1
    simp only [fetched, List.getElem?_map] at h1
    cases hj : hs[j]? with
    | none => simp [hj] at h1
    | some h =>
      simp only [hj, Option.map_some, Option.bind_some, Part.comp] at h1
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h1
      have : applyAt ((hs.map .one).map Part.comp) q cs acc j = h.comp.apply q acc o := by
        simp [applyAt, fetched, hj, Part.comp, ho]
      rw [this, one_apply h q cs acc o ho l i, Option.map_map]
      simp [hj, Function.comp_def]

/-- **Storage positions.** With plain hydrators, slot `i` of the result is candidate `i` of the input, updated
by the `i`-th answer of each hydrator in declaration order. A hydrator that returned the wrong length, or an
error for candidate `i`, does nothing to slot `i`. Nothing is assumed about IDs. -/
theorem slot_provenance (S : Sched Q C) (hs : List (Hyd Q C)) (q : Q) (cs : List C)
    (hc : calm S (hs.map .one) false q cs = true) (i : Nat) :
    (after S (hs.map .one) false q cs)[i]? =
      cs[i]?.map fun c => (hs.filter (Hyd.enable · q)).foldl (fun c h => slot h q cs i c) c := by
  have E : hs.filter (Hyd.enable · q) = (applied S (hs.map .one) false q).filterMap (hs[·]?) := by
    rw [← ids_filterMap (Hyd.enable · q) hs]
    simp only [applied, Bool.false_eq_true, ite_false, enabledIds, List.length_map, List.map_map, List.getElem?_map,
      Option.any_map]; rfl
  rw [E, slots_after S hs false q cs hc i]

/-- **Wrong length.** A plain hydrator that returns too few or too many answers changes nothing. -/
theorem one_wrong_length (h : Hyd Q C) (q : Q) (cs acc : List C) (rs : List (Answer C)) (o : Val Q C)
    (hr : h.hydrate q cs = some rs) (hl : rs.length ≠ cs.length) (ho : h.comp.fetch q cs = some o) :
    h.comp.apply q acc o = acc := by
  simp only [Hyd.comp, Hyd.out, hr, Option.map_some, Option.some.injEq] at ho
  subst ho
  simp only [Hyd.comp, output, answers, ite_true, Hyd.unanswer_map, checked, hl, ite_false, settle_mismatch]

/-- **Errors.** A plain hydrator changes no candidate whose answer is an error. The others are updated. -/
theorem one_error (h : Hyd Q C) (q : Q) (cs acc : List C) (rs : List (Answer C)) (o : Val Q C) (i : Nat) (e : String)
    (hr : h.hydrate q cs = some rs) (l : acc.length = cs.length) (he : rs[i]? = some (.error e))
    (ho : h.comp.fetch q cs = some o) : (h.comp.apply q acc o)[i]? = acc[i]? := by
  rw [one_apply h q cs acc o ho l i]
  have : slot h q cs i = id := by funext c; simp only [slot, hr, he]; split <;> rfl
  rw [this, Option.map_id]; rfl

/-- **Error.** A two-phase hydrator whose fetch failed changes nothing. `apply` is not called. -/
theorem two_error (h : Two Q C) (q : Q) (cs acc : List C) (e : String) (o : Val Q C)
    (hr : h.fetch q cs = some (.error e)) (ho : h.comp.fetch q cs = some o) : h.comp.apply q acc o = acc := by
  simp only [Two.comp, Two.out, hr, Option.map_some, Option.some.injEq] at ho
  subst ho; rfl

/-- Nothing that the hydrator returned can be used: a plain hydrator returned the wrong number of answers or
errors only, or the fetch of a two-phase hydrator failed. -/
def Failed : Part Q C → Q → List C → Prop
  | .one h, q, cs => ∃ rs, h.hydrate q cs = some rs ∧ (rs.length ≠ cs.length ∨ ∀ r ∈ rs, ∃ e, r = .error e)
  | .two h, q, cs => ∃ e, h.fetch q cs = some (.error e)

/-- **A failed hydrator changes nothing.** The list stays the same: length, slots, IDs and contents. -/
theorem Failed.nothing {p : Part Q C} {q : Q} {cs : List C} (hf : Failed p q cs) (o : Val Q C) (acc : List C)
    (ho : p.comp.fetch q cs = some o) : p.comp.apply q acc o = acc := by
  cases p with
  | two h => obtain ⟨e, he⟩ := hf; exact two_error h q cs acc e o he ho
  | one h =>
    obtain ⟨rs, hr, hl | he⟩ := hf
    · exact one_wrong_length h q cs acc rs o hr hl ho
    · by_cases hl : rs.length = cs.length
      · simp only [Part.comp, Hyd.comp, Hyd.out, hr, Option.map_some, Option.some.injEq] at ho
        subst ho
        simp only [Part.comp, Hyd.comp, output, answers, ite_true, Hyd.unanswer_map, checked, hl]
        apply List.ext_getElem?
        intro i
        rw [settle_get]
        cases hi : rs[i]? with
        | none => cases acc[i]? <;> rfl
        | some r => obtain ⟨e, rfl⟩ := he r (List.mem_of_getElem? hi); cases acc[i]? <;> rfl
      · exact one_wrong_length h q cs acc rs o hr hl ho

/-- **If every enabled hydrator failed, the stage returns its input**, whatever the runtime does. -/
theorem all_failed (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q) (cs : List C)
    (h : ∀ p ∈ ps, p.comp.enable q = true → Failed p q cs) : after S ps sp q cs = cs := by
  have sub : ∀ i ∈ applied S ps sp q, i ∈ enabledIds (ps.map Part.comp) q := by
    intro i hi
    cases sp
    · exact hi
    · exact (survivors_sublist S _).subset hi
  unfold after merge
  generalize applied S ps sp q = ids at sub
  suffices ∀ acc : List C, ids.foldl (applyAt (ps.map Part.comp) q cs) acc = acc from this cs
  induction ids with
  | nil => intro acc; rfl
  | cons i ids ih =>
    intro acc
    rw [List.foldl_cons, ih fun j hj => sub j (List.mem_cons_of_mem _ hj)]
    obtain ⟨x, hx, en⟩ := enabled_get (sub i List.mem_cons_self)
    rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    unfold applyAt
    split
    · rename_i x' o hi ho
      rw [List.getElem?_map, hp] at hi
      cases hi
      rw [fetched, List.getElem?_map, hp] at ho
      exact (h p (List.mem_of_getElem? hp) en).nothing o acc ho
    · rfl

/-- What a hydrator must do for the order to hold. The interface does not ask for it. -/
def Part.Keeps {K : Type} (key : C → K) : Part Q C → Prop
  | .one h => ∀ c x, key (h.update c x) = key c
  | .two h => ∀ q cs v, (h.apply q cs v).map key = cs.map key

theorem Part.Keeps.apply {K : Type} {key : C → K} {p : Part Q C} (h : p.Keeps key) (q : Q) (cs : List C) (o : Val Q C) :
    (p.comp.apply q cs o).map key = cs.map key := by
  cases p with
  | one p =>
    simp only [Part.comp, Hyd.comp]
    split
    · split
      · exact Delivery.updateAll_map key _ h ..
      · rfl
    · rfl
  | two p =>
    simp only [Part.comp, Two.comp]
    split
    · split
      · exact h ..
      · rfl
    · rfl

/-- **Order.** If every hydrator keeps the key, the keys after the stage are the keys before it, in the same
order. Outputs of the wrong length, errors and cancelled tasks are all allowed. -/
theorem order_kept {K : Type} (key : C → K) (S : Sched Q C) (ps : List (Part Q C)) (hk : ∀ p ∈ ps, p.Keeps key)
    (sp : Bool) (q : Q) (cs : List C) : (after S ps sp q cs).map key = cs.map key := by
  unfold after merge
  generalize applied S ps sp q = ids
  suffices ∀ acc : List C, (ids.foldl (applyAt (ps.map Part.comp) q cs) acc).map key = acc.map key from this cs
  induction ids with
  | nil => intro acc; rfl
  | cons i ids ih =>
    intro acc
    rw [List.foldl_cons, ih, applyAt]
    split
    · rename_i h o hi ho
      rw [List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨p, hp, rfl⟩ := hi
      exact (hk p (List.mem_of_getElem? hp)).apply q acc o
    · rfl

/-- **The condition is exact** for a plain hydrator: it keeps the keys of every list if and only if its
`update` keeps the key. -/
theorem one_keeps_iff {K : Type} (key : C → K) (h : Hyd Q C) (q : Q) :
    (∀ cs o, (h.comp.apply q cs o).map key = cs.map key) ↔ ∀ c x, key (h.update c x) = key c := by
  constructor
  · intro H c x
    have := H [c] (output (.box answersTy (answers [.ok x])))
    exact Option.some.inj (congrArg List.head? this)
  · intro H cs o
    exact Part.Keeps.apply (p := .one h) H q cs o

/-! ## The loops over candidates and answers -/

/-- What an answer does to the candidate at the same position. -/
def settled (upd : C → C → C) (c : C) : Option (Answer C) → C
  | some (.ok x) => upd c x
  | _ => c

theorem settle_slot (upd : C → C → C) (cs : List C) (rs : List (Answer C)) (i : Nat) :
    (settle upd cs rs)[i]? = cs[i]?.map fun c => settled upd c rs[i]? := by
  rw [settle_get]; congr 1

/-- **The parsed `update_all`**, for answers of any length. It keeps the length. Position `i` is updated by
answer `i`, and stays as it is if that answer is an error or is missing. Further answers are ignored. -/
theorem update_all_source (G : Ctx Q C) (upd : C → C → C) (hG : G.meth "self" "update" = some fun _ => updateM upd)
    (i a : Nat) (cs : List C) (rs : List (Answer C)) (s : St Q C) (h : s.cells[a]? = some (cands cs)) :
    ∃ ds : List C, callFn G Src.updateAll [.obj "self" i, .ref a none, answers rs] s = .ok .unit (s.put a ds) ∧
      ds.length = cs.length ∧ ∀ j : Nat, ds[j]? = cs[j]?.map fun c => settled upd c rs[j]? :=
  ⟨_, update_all_run G upd hG i a cs rs s h, settle_length .., fun _ => settle_slot ..⟩

/-- **The parsed `apply` of a `CachedHydrator`** does the same. -/
theorem cached_apply_source (upd : C → C → C) (run : Q → List C → Option (List (Answer C))) (i a : Nat) (q : Q)
    (cs : List C) (rs : List (Answer C)) (s : St Q C) (h : s.cells[a]? = some (cands cs)) :
    ∃ ds : List C, callFn (cachedCtx upd run) Src.cachedApply [.obj "self" i, .qry q, .ref a none, answers rs] s =
        .ok .unit (s.put a ds) ∧
      ds.length = cs.length ∧ ∀ j : Nat, ds[j]? = cs[j]?.map fun c => settled upd c rs[j]? :=
  ⟨_, cached_apply_run upd run i a q cs rs s h, settle_length .., fun _ => settle_slot ..⟩

/-! ## `fetch_cached` -/

/-- **The parsed `fetch_cached`**, for any cache and any client. Whenever it returns `Ok`, there is one entry
for each candidate. A candidate with a value of its own keeps it, and so does one that the cache answered.
The `r`-th miss gets the client's `r`-th answer. `scan` is the first loop, `idx` the positions of the misses. -/
theorem cached_fetch (h : Cached Q C) (q : Q) (cs : List C) (t : String) (s : St Q C) (hn : cs.length < 2 ^ 64) :
    (∃ log, callFn h.ctx Src.fetchCached [.obj "self" 0, .qry q, cands cs, stage t] s =
      .ok (futOf ((h.result q cs s.log).map fun r => match r with
        | .ok vs => .good (.list (vs.map Cached.encO))
        | .error e => .bad (.str e))) { s with log := log }) ∧
    ∀ vs, h.result q cs s.log = some (.ok vs) →
      let a := h.scan q cs s.log
      vs.length = cs.length ∧
      (∀ (i : Nat) (hi : i < cs.length) v, h.existing cs[i] = some v → vs[i]? = some (some v)) ∧
      (∀ (i : Nat) v, a.vals[i]? = some (some v) → vs[i]? = some (some v)) ∧
      ∀ r i : Nat, a.idx[r]? = some i → ∃ fetched, h.values q (a.idx.filterMap (cs[·]?)) = some fetched ∧
        fetched.length = a.idx.length ∧ vs[i]? = fetched[r]? := by
  refine ⟨h.fetch_cached_run q cs t s hn, fun vs hr => ?_⟩
  obtain ⟨l, kept, missed⟩ := h.result_ok q cs s.log vs hr
  exact ⟨l, fun i hi v e => kept i v (h.scan_existing q cs s.log i hi v e), kept, missed⟩

/-- **A client answer of the wrong length** makes the whole fetch an error, even for candidates that the
cache had answered. By `two_error` the hydrator then changes nothing. -/
theorem cached_wrong_length (h : Cached Q C) (q : Q) (cs : List C) (t : String) (s : St Q C) (hn : cs.length < 2 ^ 64)
    (fetched : List (Option (Val Q C))) (hm : (h.scan q cs s.log).idx ≠ [])
    (hf : h.values q ((h.scan q cs s.log).idx.filterMap (cs[·]?)) = some fetched)
    (hl : fetched.length ≠ (h.scan q cs s.log).idx.length) :
    ∃ log, callFn h.ctx Src.fetchCached [.obj "self" 0, .qry q, cands cs, stage t] s =
      .ok (.fut (.bad (.str "message"))) { s with log := log } := by
  have := h.fetch_cached_run q cs t s hn
  rw [h.result_wrong_length q cs s.log fetched hm hf hl] at this
  exact this

/-! ## framework-4: what the interface does not guarantee

Each counterexample is a run of the published `hydrate`. A candidate is an ID and a text. -/

abbrev Post := Nat × String

def twoPosts : List Post := [(1, "a"), (2, "b")]

/-- Runs without cancelled tasks. -/
def calmSched : Sched Q C := {}

theorem calmSched_sorts : SortsByKey (Q := Q) (C := C) (calmSched (Q := Q) (C := C)).unstable where
  perm l := List.mergeSort_perm ..
  sorted l := by
    have := List.pairwise_mergeSort (le := fun a b : Nat × Val Q C => decide (a.1 ≤ b.1))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) l
    simpa [calmSched] using this

/-- A two-phase hydrator whose fetch succeeds and whose `apply` reverses the slice. It fits the trait. -/
def reversing : Two Unit Post where
  fetch _ _ := some (.ok .unit)
  apply _ cs _ := cs.reverse
  len := by simp

/-- **A hydrator that succeeds can reverse the order.** The fetch returns no error, so this alone says nothing
about `framework-4`. See `wrong_length_and_order_lost`. -/
theorem order_not_guaranteed (s : St Unit Post) :
    hydrate calmSched [.two reversing] false () twoPosts s = .ok (.fut (cands [(2, "b"), (1, "a")])) s := by
  rw [hydrate_stage _ calmSched_sorts]; rfl

/-- A plain hydrator that returns the right length and whose `update` takes over the whole candidate. -/
def overwriting : Hyd Unit Post where
  hydrate _ cs := some (cs.map fun c => .ok (c.1 + 10, c.2))
  update _ x := x

/-- A plain hydrator with the default methods can change the IDs too. Its output has the right length and no
error. See `error_and_order_lost` for one with an error. -/
theorem update_may_change_ids (s : St Unit Post) :
    hydrate calmSched [.one overwriting] false () twoPosts s = .ok (.fut (cands [(11, "a"), (12, "b")])) s := by
  rw [hydrate_stage _ calmSched_sorts]; rfl

/-- **The same order of IDs does not mean the same storage positions.** Two candidates share an ID. The IDs
read `[7, 7]` before and after, and the texts have changed places. -/
theorem ids_kept_positions_moved (s : St Unit Post) :
    hydrate calmSched [.two reversing] false () [(7, "a"), (7, "b")] s = .ok (.fut (cands [(7, "b"), (7, "a")])) s ∧
      ([(7, "b"), (7, "a")] : List Post).map Prod.fst = ([(7, "a"), (7, "b")] : List Post).map Prod.fst := by
  constructor
  · rw [hydrate_stage _ calmSched_sorts]; rfl
  · rfl

/-- A plain hydrator that answers for the candidates in the wrong order. `update` copies the text only. -/
def misordered : Hyd Unit Post where
  hydrate _ cs := some ((cs.map fun c => .ok (c.1, c.2 ++ "!")).reverse)
  update c x := (c.1, x.2)

/-- **Only the length of the answers is checked.** Answers of the right length in the wrong order go to the
wrong candidates. The IDs stay in place. -/
theorem misordered_answers_undetected (s : St Unit Post) :
    hydrate calmSched [.one misordered] false () twoPosts s = .ok (.fut (cands [(1, "b!"), (2, "a!")])) s := by
  rw [hydrate_stage _ calmSched_sorts]; rfl

/-- A two-phase hydrator that fetched one text only. Its `apply` is the usual loop over `zip`. -/
def short : Two Unit Post where
  fetch _ _ := some (.ok (.list [.str "x"]))
  apply _ cs v := match v with
    | .list [.str t] => match cs with
      | c :: cs => (c.1, t) :: cs
      | [] => []
    | _ => cs
  len _ cs v := by split <;> (try split) <;> simp

/-- **Nobody checks the length of what a two-phase hydrator fetched.** A value that is too short is applied to
the first candidates. "The wrong length changes nothing" is true for plain hydrators only. -/
theorem short_fetch_is_applied (s : St Unit Post) :
    hydrate calmSched [.two short] false () twoPosts s = .ok (.fut (cands [(1, "x"), (2, "b")])) s := by
  rw [hydrate_stage _ calmSched_sorts]; rfl

/-! ### The counterexamples that `framework-4` is about

`framework-4` speaks only of an output with the wrong length or an error. The runs above return neither, so they
do not decide it. These do. -/

/-- The output has the wrong length or an error. This is the condition of `framework-4`. The output of a plain
hydrator is its list of answers, that of a two-phase hydrator what it fetched. -/
def Broken : Part Q C → Q → List C → Prop
  | .one h, q, cs => ∃ rs, h.hydrate q cs = some rs ∧ (rs.length ≠ cs.length ∨ ∃ e, .error e ∈ rs)
  | .two h, q, cs => (∃ e, h.fetch q cs = some (.error e)) ∨
      ∃ vs, h.fetch q cs = some (.ok (.list vs)) ∧ vs.length ≠ cs.length

def threePosts : List Post := [(1, "a"), (2, "b"), (3, "c")]

/-- A plain hydrator with the default methods. It has an error for the first post, and answers for the other two
in the wrong order. Its `update` takes over the whole candidate. -/
def partlyFailing : Hyd Unit Post where
  hydrate _ cs := some [.error "e", .ok (cs.getD 2 (0, "")), .ok (cs.getD 1 (0, ""))]
  update _ x := x

/-- **An output with an error, and the order of the posts changes.** Posts 1, 2, 3 come out as 1, 3, 2. The
error protects its own slot and no other. -/
theorem error_and_order_lost (s : St Unit Post) :
    Broken (.one partlyFailing) () threePosts ∧
      hydrate calmSched [.one partlyFailing] false () threePosts s = .ok (.fut (cands [(1, "a"), (3, "c"), (2, "b")])) s := by
  constructor
  · exact ⟨_, rfl, .inr ⟨"e", List.mem_cons_self⟩⟩
  · rw [hydrate_stage _ calmSched_sorts]; rfl

/-- A two-phase hydrator that fetches one text, whatever the number of posts, and reverses the slice. -/
def shortReversing : Two Unit Post where
  fetch _ _ := some (.ok (.list [.str "x"]))
  apply _ cs _ := cs.reverse
  len := by simp

/-- **An output of the wrong length, and the posts change places.** One value for two posts reaches `apply`,
because only the answers of plain hydrators are counted. -/
theorem wrong_length_and_order_lost (s : St Unit Post) :
    Broken (.two shortReversing) () twoPosts ∧
      hydrate calmSched [.two shortReversing] false () twoPosts s = .ok (.fut (cands [(2, "b"), (1, "a")])) s := by
  constructor
  · exact .inr ⟨_, rfl, by decide⟩
  · rw [hydrate_stage _ calmSched_sorts]; rfl

/-- `framework-4` for the hydrators in `T`: if an output has the wrong length or an error, then the stage with
that hydrator keeps the length and the order of the IDs. -/
def KeepsWhenBroken (T : Part Unit Post → Prop) : Prop :=
  ∀ p, T p → ∀ cs : List Post, Broken p () cs →
    (after calmSched [p] false () cs).length = cs.length ∧
      (after calmSched [p] false () cs).map Prod.fst = cs.map Prod.fst

/-- **`framework-4` is false for the interface**, for each of the two kinds of hydrator. -/
theorem broken_output_order_not_kept :
    ¬ KeepsWhenBroken (fun p => ∃ h, p = .one h) ∧ ¬ KeepsWhenBroken (fun p => ∃ h, p = .two h) := by
  constructor
  · intro H
    have := (H _ ⟨partlyFailing, rfl⟩ threePosts (error_and_order_lost {}).1).2
    revert this; decide
  · intro H
    have := (H _ ⟨shortReversing, rfl⟩ twoPosts (wrong_length_and_order_lost {}).1).2
    revert this; decide

/-- Every hydrator keeps the order of the IDs, whatever its output is. `framework-4` says less than this. -/
def OrderForEveryHydrator : Prop :=
  ∀ (ps : List (Part Unit Post)) (cs : List Post),
    (after calmSched ps false () cs).map Prod.fst = cs.map Prod.fst

theorem not_for_every_hydrator : ¬ OrderForEveryHydrator := fun h => by
  have := h [.two reversing] twoPosts
  revert this; decide

/-! ## framework-2: the same result as the sequential model -/

/-- The model of `Delivery.lean`: each hydrator reads the candidates as they were before the stage, and the
outputs are applied one after another. -/
def model (ps : List (Part Q C)) (q : Q) (cs : List C) : List C :=
  Delivery.runHydrators ((ps.map Part.comp).map Comp.toDelivery) q cs

theorem calm_iff (S : Sched Q C) (ps : List (Part Q C)) (q : Q) (cs : List C)
    (h : ∀ p ∈ ps, p.comp.enable q = true → (p.comp.fetch q cs).isSome = true) (sp : Bool) : calm S ps sp q cs = true := by
  have aux : ∀ i ∈ enabledIds (ps.map Part.comp) q, (fetched (ps.map Part.comp) q cs i).isSome = true := by
    intro i hi
    obtain ⟨x, hx, en⟩ := enabled_get hi
    rw [fetched, hx, Option.bind_some]
    rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact h p (List.mem_of_getElem? hp) en
  simp only [calm, List.all_eq_true]
  intro i hi
  apply aux
  cases sp
  · exact hi
  · exact (survivors_sublist S _).subset hi

/-- **Hydrators.** If no enabled hydrator panics and the runtime cancels no task, both ways to run the stage
give the result of the ordered model, for any order in which the tasks finish. -/
theorem hydrators_sequential (S : Sched Q C) (hS : SortsByKey S.unstable) (hC : ∀ k, S.cancelled k = false)
    (ps : List (Part Q C)) (q : Q) (cs : List C)
    (h : ∀ p ∈ ps, p.comp.enable q = true → (p.comp.fetch q cs).isSome = true) (sp : Bool) (s : St Q C) :
    hydrate S ps sp q cs s = .ok (.fut (cands (model ps q cs))) s := by
  rw [hydrate_stage S hS, calm_iff S ps q cs h sp]
  have : applied S ps sp q = enabledIds (ps.map Part.comp) q := by
    cases sp
    · rfl
    · exact survivors_all S hC _
  simp only [ite_true, after, this, merge_enabled, model]

/-- One hydrator after another, in declaration order. Each reads the `snapshot`, and its output is applied to
what the ones before it left. `none`: a hydrator panics. -/
def inOrder (q : Q) (snapshot : List C) : List (Part Q C) → List C → Option (List C)
  | [], acc => some acc
  | p :: ps, acc => (p.comp.fetch q snapshot).bind fun o => inOrder q snapshot ps (p.comp.apply q acc o)

/-- The enabled hydrators, without those whose task the runtime cancelled. -/
def kept (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q) : List (Part Q C) :=
  (applied S ps sp q).filterMap (ps[·]?)

/-- If the runtime cancels no task, these are the enabled hydrators. -/
theorem kept_enabled (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q)
    (hC : sp = true → ∀ k, S.cancelled k = false) : kept S ps sp q = ps.filter fun p => p.comp.enable q := by
  have : applied S ps sp q = enabledIds (ps.map Part.comp) q := by
    cases sp
    · rfl
    · exact survivors_all S (hC rfl) _
  rw [kept, this, ← ids_filterMap (fun p : Part Q C => p.comp.enable q) ps]
  simp only [enabledIds, List.length_map, List.getElem?_map, Option.any_map]

/-- Cancelling tasks only leaves hydrators out. The others keep their order. -/
theorem kept_sublist (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q) :
    (kept S ps sp q).Sublist (ps.filter fun p => p.comp.enable q) := by
  rw [← kept_enabled S ps false q (by simp)]
  refine List.Sublist.filterMap _ ?_
  cases sp
  · exact List.Sublist.refl _
  · exact survivors_sublist S _

/-- **Hydrators, without conditions.** For any hydrators, finish order, panics and cancelled tasks, both ways to
run the stage give what the hydrators in `kept` give one after another. A panic stops both. -/
theorem hydrators_in_order (S : Sched Q C) (hS : SortsByKey S.unstable) (ps : List (Part Q C)) (sp : Bool) (q : Q)
    (cs : List C) (s : St Q C) :
    hydrate S ps sp q cs s = .ok (futOf ((inOrder q cs (kept S ps sp q) cs).map cands)) s := by
  have F := hydrate_stage S hS ps sp q cs s
  rw [F]
  congr 1
  have lt : ∀ i ∈ applied S ps sp q, i < ps.length := by
    intro i hi
    have : i ∈ enabledIds (ps.map Part.comp) q := by
      cases sp
      · exact hi
      · exact (survivors_sublist S _).subset hi
    simpa using (List.mem_filter.mp this).1
  unfold calm after merge kept
  generalize applied S ps sp q = ids at lt
  suffices ∀ acc : List C,
      (if ids.all (fun i => (fetched (ps.map Part.comp) q cs i).isSome) = true then
        Val.fut (cands (ids.foldl (applyAt (ps.map Part.comp) q cs) acc)) else .futPanic) =
      futOf ((inOrder q cs (ids.filterMap (ps[·]?)) acc).map cands) from this cs
  induction ids with
  | nil => intro acc; rfl
  | cons i ids ih =>
    intro acc
    have hi := lt i List.mem_cons_self
    have ih := ih fun j hj => lt j (List.mem_cons_of_mem _ hj)
    have f : fetched (ps.map Part.comp) q cs i = ps[i].comp.fetch q cs := by simp [fetched, hi]
    simp only [List.filterMap_cons, List.getElem?_eq_getElem hi, List.all_cons, List.foldl_cons, inOrder, f]
    cases e : ps[i].comp.fetch q cs with
    | none => rfl
    | some o =>
      have : applyAt (ps.map Part.comp) q cs acc i = ps[i].comp.apply q acc o := by
        simp [applyAt, f, hi, e]
      simp only [Option.isSome_some, Bool.true_and, Option.bind_some, this]
      exact ih _

/-- **A failed hydrator contributes nothing**, wherever it stands and whatever the others do. The hydrators
before and after it give the same result, or the same panic, without it. -/
theorem failed_left_out (ps₁ ps₂ : List (Part Q C)) (p : Part Q C) (q : Q) (cs acc : List C) (h : Failed p q cs) :
    inOrder q cs (ps₁ ++ p :: ps₂) acc = inOrder q cs (ps₁ ++ ps₂) acc := by
  induction ps₁ generalizing acc with
  | nil =>
    have : ∃ o, p.comp.fetch q cs = some o := by
      cases p with
      | one p => obtain ⟨rs, hr, -⟩ := h; exact ⟨_, by simp only [Part.comp, Hyd.comp, Hyd.out, hr]; rfl⟩
      | two p => obtain ⟨e, he⟩ := h; exact ⟨_, by simp only [Part.comp, Two.comp, Two.out, he]; rfl⟩
    obtain ⟨o, ho⟩ := this
    simp only [List.nil_append, inOrder, ho, Option.bind_some, h.nothing o acc ho]
  | cons x ps₁ ih =>
    simp only [List.cons_append, inOrder]
    cases x.comp.fetch q cs with
    | none => rfl
    | some o => exact ih _

/-- A plain hydrator that fails for the first post only. -/
def halfFailing : Hyd Unit Post where
  hydrate _ cs := some (cs.zipIdx.map fun c => if c.2 = 0 then .error "e" else .ok (c.1.1, c.1.2 ++ "!"))
  update c x := (c.1, x.2)

/-- **A partly failed hydrator does contribute.** X's trace counts one error for it and lists it among the failed
components (`PipelineTrace::failures`). The second post still gets its update. -/
theorem partly_failed_contributes (s : St Unit Post) :
    Broken (.one halfFailing) () twoPosts ∧
      hydrate calmSched [.one halfFailing] false () twoPosts s = .ok (.fut (cands [(1, "a"), (2, "b!")])) s := by
  constructor
  · exact ⟨_, rfl, .inr ⟨"e", List.mem_cons_self⟩⟩
  · rw [hydrate_stage _ calmSched_sorts]; rfl

/-- **`Two` covers every component.** A type may also replace `fetch_output`, `apply_output` or `update_all`.
Whatever it then fetches and does to the slice, some `Two` fetches and does the same. -/
theorem every_component (x : Comp Q C) : ∃ h : Two Q C, h.comp.enable = x.enable ∧ ∀ q cs,
    (x.fetch q cs = none → h.comp.fetch q cs = none) ∧
      ∀ o, x.fetch q cs = some o → ∃ o', h.comp.fetch q cs = some o' ∧ ∀ acc, h.comp.apply q acc o' = x.apply q acc o := by
  refine ⟨{ enable := x.enable, fetch := fun q cs => (x.fetch q cs).map .ok, apply := x.apply, len := x.len }, rfl,
    fun q cs => ⟨fun h => by simp [Two.comp, Two.out, h], fun o h => ⟨output (.box Two.fetchedTy (.good o)), ?_, fun acc => ?_⟩⟩⟩
  · simp [Two.comp, Two.out, h, Two.encF]
  · simp [Two.comp, output]

/-- **A panic is not a failed component.** One panicking hydrator takes the whole stage down, unless the
runtime cancelled its task. -/
theorem panic_stops_the_stage (S : Sched Q C) (hS : SortsByKey S.unstable) (ps : List (Part Q C)) (sp : Bool) (q : Q)
    (cs : List C) (s : St Q C) (i : Nat) (hi : i ∈ applied S ps sp q)
    (hp : fetched (ps.map Part.comp) q cs i = none) : hydrate S ps sp q cs s = .ok .futPanic s := by
  have : calm S ps sp q cs = false := by
    simp only [calm, List.all_eq_false]; exact ⟨i, hi, by simp [hp]⟩
  rw [hydrate_stage S hS, this]; rfl

/-- **A failed hydrator contributes nothing.** If the output of `p` changes no list, the stage without `p`
gives the same result. `one_wrong_length` and `two_error` give such outputs. -/
theorem failed_contributes_nothing (ps₁ ps₂ : List (Part Q C)) (p : Part Q C) (q : Q) (cs : List C)
    (h : ∀ o acc, p.comp.fetch q cs = some o → p.comp.apply q acc o = acc) :
    model (ps₁ ++ p :: ps₂) q cs = model (ps₁ ++ ps₂) q cs := by
  have e : ∀ acc, p.comp.toDelivery.apply q acc (p.comp.toDelivery.fetch q cs) = acc := by
    intro acc
    simp only [Comp.toDelivery]
    cases o : p.comp.fetch q cs with
    | none => rfl
    | some v => exact h v acc o
  simp only [model, Delivery.runHydrators, List.map_append, List.map_cons, List.filter_append, List.filter_cons,
    List.foldl_append]
  split
  · rw [List.foldl_cons, e]
  · rfl

/-- Each hydrator sees what the hydrators before it did. The published pipeline does not run like this. -/
def chained (ps : List (Part Q C)) (q : Q) (cs : List C) : List C :=
  ((ps.map Part.comp).map Comp.toDelivery |>.filter (·.enable q)).foldl (fun acc h => h.apply q acc (h.fetch q acc)) cs

/-- Adds a mark to the text it has read. -/
def marking (m : String) : Hyd Unit Post where
  hydrate _ cs := some (cs.map fun c => .ok (c.1, c.2 ++ m))
  update c x := (c.1, x.2)

/-- **"Sequential" must mean that all hydrators read the same snapshot.** Run one after another on each
other's results, two hydrators give `ab`. The published stage gives `b`. -/
theorem snapshot_not_chained (s : St Unit Post) :
    hydrate calmSched [.one (marking "a"), .one (marking "b")] false () [(1, "")] s = .ok (.fut (cands [(1, "b")])) s ∧
      chained [.one (marking "a"), .one (marking "b")] () [(1, "")] = [(1, "ab")] := by
  constructor
  · rw [hydrate_stage _ calmSched_sorts]; rfl
  · rfl

/-- The two models agree if no hydrator reads what another one writes. `view` is what they read. -/
theorem chained_eq_model {V : Type} (view : C → V) (ps : List (Part Q C)) (q : Q) (cs : List C)
    (reads : ∀ p ∈ ps, ∀ acc : List C, acc.map view = cs.map view → p.comp.fetch q acc = p.comp.fetch q cs)
    (hk : ∀ p ∈ ps, p.Keeps view) : chained ps q cs = model ps q cs := by
  unfold chained model Delivery.runHydrators
  rw [List.map_map, List.filter_map, List.foldl_map, List.foldl_map]
  have sub : ∀ p ∈ ps.filter ((fun h : Delivery.Hydrator Q C => h.enable q) ∘ Comp.toDelivery ∘ Part.comp), p ∈ ps :=
    fun p hp => (List.mem_filter.mp hp).1
  generalize ps.filter _ = l at sub
  suffices ∀ acc : List C, acc.map view = cs.map view → l.foldl (fun acc p =>
      (Comp.toDelivery ∘ Part.comp) p |>.apply q acc ((Comp.toDelivery ∘ Part.comp) p |>.fetch q acc)) acc =
      l.foldl (fun acc p =>
      (Comp.toDelivery ∘ Part.comp) p |>.apply q acc ((Comp.toDelivery ∘ Part.comp) p |>.fetch q cs)) acc from this cs rfl
  induction l with
  | nil => intro acc _; rfl
  | cons p l ih =>
    intro acc ha
    have hp := sub p List.mem_cons_self
    have r := reads p hp acc ha
    simp only [List.foldl_cons, Function.comp_apply, Comp.toDelivery] at ih ⊢
    rw [r]
    refine ih (fun x hx => sub x (List.mem_cons_of_mem _ hx)) _ ?_
    split
    · rw [(hk p hp).apply]; exact ha
    · exact ha

/-- The runtime cancels the first task. -/
def cancelFirst : Sched Unit Post := { cancelled := fun k => k == 0 }

/-- **A cancelled task is dropped with a warning.** The spawned stage returns candidates without that
hydrator's update, and no error. So the result does depend on the runtime if tasks can be cancelled. -/
theorem cancelled_is_dropped (s : St Unit Post) :
    hydrate cancelFirst [.one (marking "a")] true () [(1, "")] s = .ok (.fut (cands [(1, "")])) s ∧
      hydrate cancelFirst [.one (marking "a")] false () [(1, "")] s = .ok (.fut (cands [(1, "a")])) s := by
  constructor <;> rw [hydrate_stage cancelFirst calmSched_sorts] <;> rfl

/-- **Sources.** The lists of the sources that succeed are joined in declaration order. -/
theorem sources_sequential (hs : List (SourceComp Q C)) (q : Q) (s : St Q C)
    (hT : (Delivery.fetchAll (hs.map SourceComp.toDelivery) q).length < 2 ^ 64)
    (h : ∀ x ∈ hs, x.enable q = true → (x.source q).isSome = true) :
    callFn (sourceCtx hs) Src.fetchCandidates [.obj "pipeline" 0, .qry q] s =
      .ok (.fut (cands (Delivery.fetchAll (hs.map SourceComp.toDelivery) q))) s := by
  rw [fetch_candidates_run hs q s hT, fetchResult, mapM_futOf]
  have : ((hs.filter (SourceComp.enable · q)).all fun x => (x.source q).isSome) = true := by
    simp only [List.all_eq_true, List.mem_filter]; exact fun x hx => h x hx.1 hx.2
  rw [this]; rfl

/-- **Sources, panics included.** If an enabled source panics, so does the stage. A cancelled task cannot occur,
because sources are not spawned. -/
theorem sources_in_order (hs : List (SourceComp Q C)) (q : Q) (s : St Q C)
    (hT : (Delivery.fetchAll (hs.map SourceComp.toDelivery) q).length < 2 ^ 64) :
    callFn (sourceCtx hs) Src.fetchCandidates [.obj "pipeline" 0, .qry q] s =
      .ok (futOf (((hs.filter (SourceComp.enable · q)).mapM (SourceComp.source · q)).map fun _ =>
        cands (Delivery.fetchAll (hs.map SourceComp.toDelivery) q))) s := fetch_candidates_run hs q s hT

/-- **A failed source contributes nothing.** The joined list is the same without it. -/
theorem failed_source_left_out (hs₁ hs₂ : List (SourceComp Q C)) (x : SourceComp Q C) (q : Q) (e : String)
    (h : x.source q = some (.error e)) :
    Delivery.fetchAll ((hs₁ ++ x :: hs₂).map SourceComp.toDelivery) q =
      Delivery.fetchAll ((hs₁ ++ hs₂).map SourceComp.toDelivery) q := by
  have : (x.toDelivery.run q).getD [] = [] := by simp [SourceComp.toDelivery, h, Except.toOption]
  simp only [Delivery.fetchAll, List.map_append, List.map_cons, List.filter_append, List.filter_cons, List.flatMap_append]
  split
  · rw [List.flatMap_cons, this, List.nil_append]
  · rfl

/-- **Query hydrators.** All read the query as it was on entry. Successful results are merged in declaration
order. -/
theorem query_hydrators_sequential (hs : List (QueryComp Q)) (q : Q) (s : St Q C)
    (h : ∀ x ∈ hs, x.enable q = true → (x.hydrate q).isSome = true) :
    let r : Res Q C (Val Q C) := .ok (.fut (.qry (Delivery.hydrateQuery (hs.map QueryComp.toDelivery) q))) s
    callFn (queryCtx C hs) Src.hydrateQuery [.obj "pipeline" 0, .qry q] s = r ∧
      callFn (queryCtx C hs) Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s = r := by
  have : ((hs.filter (QueryComp.enable · q)).all fun x => (x.hydrate q).isSome) = true := by
    simp only [List.all_eq_true, List.mem_filter]; exact fun x hx => h x hx.1 hx.2
  have e : (queryResult C hs q : Val Q C) =
      .fut (.qry (Delivery.hydrateQuery (hs.map QueryComp.toDelivery) q)) := by
    rw [queryResult, mapM_futOf, this]; rfl
  exact ⟨by rw [hydrate_query_run, e], by rw [hydrate_dependent_query_run, e]⟩

/-! ## The published hydrators -/

open Fields Published

/-- Fields that no published hydrator may write. -/
def fixed : List String := ["tweet_id", "score"]

/-- The check covers the function, and it writes none of the fields `no`. -/
def spares (no : List String) (ws : Option (List String)) : Bool := ws.any fun ws => no.all fun f => !ws.contains f

theorem spares_some {no : List String} {ws : Option (List String)} (h : spares no ws = true) :
    ∃ l, ws = some l ∧ ∀ f ∈ no, f ∉ l := by
  cases ws with
  | none => cases h
  | some l => exact ⟨l, rfl, by simpa [spares] using h⟩

theorem applies_checked : applies.all (fun f => spares fixed (applyWrites f)) = true := by decide +kernel
theorem other_applies_checked : otherApplies.all (fun f => spares fixed (applyWrites f)) = true := by decide +kernel
theorem updates_checked : (updates ++ merges).all (fun f => spares fixed (updateWrites f)) = true := by decide +kernel

/-- **24 of the 26 published `apply` functions** keep the length, and keep the tweet ID and the score at each
position. -/
theorem published_applies {V : Type} : ∀ f ∈ applies, ∀ rs rs' : List (Rec V), ApplyMay f rs rs' →
    Same (· ∈ fixed) rs rs' := fun f hf rs rs' m => by
  obtain ⟨ws, h, no⟩ := spares_some (List.all_eq_true.mp applies_checked f hf)
  obtain ⟨l, e⟩ := apply_frame h m
  exact ⟨l, fun i r r' hr hr' x hx => e i r r' hr hr' x (no x hx)⟩

/-- The other two do the same. Their texts need the reader of this proof. -/
theorem published_other_applies {V : Type} : ∀ f ∈ otherApplies, ∀ rs rs' : List (Rec V), ApplyMay f rs rs' →
    Same (· ∈ fixed) rs rs' := fun f hf rs rs' m => by
  obtain ⟨ws, h, no⟩ := spares_some (List.all_eq_true.mp other_applies_checked f hf)
  obtain ⟨l, e⟩ := apply_frame h m
  exact ⟨l, fun i r r' hr hr' x hx => e i r r' hr hr' x (no x hx)⟩

/-- **Every published `update` and `merge`** keeps the tweet ID and the score. -/
theorem published_updates {V : Type} : ∀ f ∈ updates ++ merges, ∀ r r' : Rec V, UpdateMay f r r' →
    ∀ x ∈ fixed, r' x = r x := fun f hf r r' m x hx => by
  obtain ⟨ws, h, no⟩ := spares_some (List.all_eq_true.mp updates_checked f hf)
  exact update_frame h m x (no x hx)

/-- The author ID is written by the core data hydrator and by no other. -/
theorem only_core_data_writes_author :
    (applies ++ otherApplies).filter (fun f => !spares ["author_id"] (applyWrites f)) = [coreDataApply] ∧
      (updates ++ merges).filter (fun f => !spares ["author_id"] (updateWrites f)) = [coreDataMerge] := by
  decide +kernel

/-- A hydrator that does only what one of the published texts may do. -/
def IsPublished {V : Type} : Part Q (Rec V) → Prop
  | .one h => ∃ f ∈ updates, ∀ c x, UpdateMay f c (h.update c x)
  | .two h => ∃ f ∈ applies ++ otherApplies, ∀ q cs v, ApplyMay f cs (h.apply q cs v)

/-- All fields that some published hydrator may write. -/
def written : List String :=
  (applies ++ otherApplies).flatMap (fun f => (applyWrites f).getD []) ++ updates.flatMap fun f => (updateWrites f).getD []

/-- **Published hydrators keep the slots.** Every field outside `written` stays where it was. `V` is any type and a
field is any name, so this also holds for a field that `PostCandidate` does not have. Give each candidate a label
of its own there, and the labels do not move, even if two candidates have the same ID and score. -/
theorem published_keep_slots {V : Type} (S : Sched Q (Rec V)) (ps : List (Part Q (Rec V)))
    (hp : ∀ p ∈ ps, IsPublished p) (sp : Bool) (q : Q) (cs : List (Rec V)) (x : String) (hx : x ∉ written) :
    (after S ps sp q cs).map (· x) = cs.map (· x) := by
  simp only [written, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at hx
  refine order_kept (fun r : Rec V => r x) S ps (fun p m => ?_) sp q cs
  have := hp p m
  cases p with
  | one h =>
    obtain ⟨f, hf, may⟩ := this
    obtain ⟨ws, e, -⟩ := spares_some (List.all_eq_true.mp updates_checked f (List.mem_append_left _ hf))
    have n := hx.2 f hf
    rw [e] at n
    exact fun c y => update_frame e (may c y) x n
  | two h =>
    obtain ⟨f, hf, may⟩ := this
    obtain ⟨ws, e, -⟩ : ∃ ws, applyWrites f = some ws ∧ ∀ f ∈ fixed, f ∉ ws := by
      rcases List.mem_append.mp hf with hf | hf
      · exact spares_some (List.all_eq_true.mp applies_checked f hf)
      · exact spares_some (List.all_eq_true.mp other_applies_checked f hf)
    have n := hx.1 f (List.mem_append.mp hf)
    rw [e] at n
    exact fun q cs v => (apply_frame e (may q cs v)).column x n

/-- The ID, the score and a made-up label are not written. The author ID and the text are. -/
theorem written_fields : "tweet_id" ∉ written ∧ "score" ∉ written ∧ "a label" ∉ written ∧
    "author_id" ∈ written ∧ "tweet_text" ∈ written := by decide +kernel

/-- What the published `apply` of `InNetworkCandidateHydrator` does, for a fetched value that is the same for all. -/
def inNetwork (q : Q → Nat) : Two Q (Rec Nat) where
  fetch _ _ := some (.ok .unit)
  apply x cs _ := cs.map fun r f => if f = "in_network" then q x else r f
  len := by simp

/-- **`IsPublished` is not an empty condition.** There are 7 plain and 26 two-phase hydrators, and a hydrator that
does write a field meets it. -/
theorem published_not_empty : updates.length = 7 ∧ (applies ++ otherApplies).length = 26 ∧
    IsPublished (.two (inNetwork fun _ : Unit => 1)) ∧
      ((inNetwork fun _ : Unit => 1).apply () [fun _ => 0] .unit).map (· "in_network") = [1] := by
  refine ⟨rfl, rfl, ⟨inNetworkApply, by decide +kernel, fun q cs v => ?_⟩, rfl⟩
  unfold ApplyMay inNetworkApply
  refine .blk (.seq (.loop (c := "candidate") (by decide +kernel) (by simp [inNetwork]) fun i r r' hr hr' => ?_) (.stop ..))
  simp only [inNetwork, List.getElem?_map, hr, Option.map_some, Option.some.injEq] at hr'
  subst hr'
  exact .blk (.seq (.semi (.set ..)) (.stop ..))

/-- **Published hydrators keep the order.** Take any of them, in any number and order, and let them return
anything. After the stage, position `i` still holds the tweet ID it held before. -/
theorem published_keep_ids {V : Type} (S : Sched Q (Rec V)) (ps : List (Part Q (Rec V)))
    (hp : ∀ p ∈ ps, IsPublished p) (sp : Bool) (q : Q) (cs : List (Rec V)) :
    (after S ps sp q cs).map (· "tweet_id") = cs.map (· "tweet_id") := by
  refine order_kept (fun r : Rec V => r "tweet_id") S ps (fun p m => ?_) sp q cs
  have := hp p m
  cases p with
  | one h =>
    obtain ⟨f, hf, may⟩ := this
    exact fun c x => published_updates f (List.mem_append_left _ hf) _ _ (may c x) _ (by decide)
  | two h =>
    obtain ⟨f, hf, may⟩ := this
    intro q cs v
    rcases List.mem_append.mp hf with hf | hf
    · exact (published_applies f hf _ _ (may q cs v)).column "tweet_id" (by decide)
    · exact (published_other_applies f hf _ _ (may q cs v)).column "tweet_id" (by decide)

end Hydration
