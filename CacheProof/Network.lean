import CacheProof.Survive

/-!
`in_network` of a cached post, and the user ids that come back.
-/
namespace CacheProof
open StageProof (Trace sourceCall)
open WiringProof PathProof ServerProof HandlerProof RouteProof
open ForYou
open ForYou.SideEffects (Reach State ttlMs positive)
open RunnerProof (Cancelled disable)
open NetworkProof (cachedPosts KeyOf)
open ReplyProof (Pair Timeline Blank)
variable {X C : Type}

/-! ## The hydrator that writes `in_network` -/

def candOf : Val C → Option C | .cand c => some c | _ => none

theorem cands_back (cs : List C) : (cs.map Val.cand).filterMap candOf = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.filterMap_cons, candOf, ih]

/-- **What the two texts of `InNetworkCandidateHydrator` make of a list.** `cs` are the candidates as the stage got them and `acc` as they are when its
answers are written. -/
def marked (V : View C) (o : Outside C) (q : Asked) (cs acc : List C) : List C :=
  match run (world V o) Src.mark [self, q.val, .list (cs.map .cand)] with
  | .gave (.ok (.list bs)) _ => match left (world V o) Src.put [self, q.val, .list (acc.map .cand), .list bs] "candidates" with
    | some (.list vs) => vs.filterMap candOf
    | _ => acc
  | _ => acc

theorem marked_eq (V : View C) (o : Outside C) (q : Asked) (cs acc : List C) (l : acc.length = cs.length) :
    marked V o q cs acc = (acc.zip cs).map fun z => V.mark z.1 (follows V q z.2) := by
  unfold marked
  rw [mark_run (V := V) rfl]
  have a : acc.map (Val.cand : C → Val C) = ((acc.zip cs).map fun z => (z.1, follows V q z.2)).map fun z => .cand z.1 := by
    rw [List.map_map]
    conv => lhs; rw [show acc = (acc.zip cs).map Prod.fst from (List.map_fst_zip (Nat.le_of_eq l)).symm]
    rw [List.map_map]; rfl
  have b : (cs.map fun c => (.bool (follows V q c) : Val C)) = ((acc.zip cs).map fun z => (z.1, follows V q z.2)).map fun z => .bool z.2 := by
    rw [List.map_map]
    conv => lhs; rw [show cs = (acc.zip cs).map Prod.snd from (List.map_snd_zip (Nat.le_of_eq l.symm)).symm]
    rw [List.map_map]; rfl
  simp only [a, b, put_run (V := V) (W := world V o) rfl]
  rw [cands_back, List.map_map]; rfl

/-- One hydrator of a row writes `net` and the others keep it. -/
theorem one_marks {N : Type} {net : C → N} {g : C → N} {q : Query X} {cs : List C} (xs ys : List (Delivery.Hydrator (Query X) C)) (x : Delivery.Hydrator (Query X) C)
    (keep : ∀ h ∈ xs ++ ys, h.enable q = true → ∀ cs o, (h.apply q cs o).map net = cs.map net)
    (one : ∀ acc : List C, acc.length = cs.length → (x.apply q acc (x.fetch q cs)).map net = cs.map g) :
    (Delivery.runHydrators (xs ++ x :: ys) q cs).map net = if x.enable q then cs.map g else cs.map net := by
  unfold Delivery.runHydrators
  rw [List.filter_append, List.filter_cons, List.foldl_append]
  have row : ∀ zs : List (Delivery.Hydrator (Query X) C), (∀ h ∈ zs, h ∈ xs ++ ys) → ∀ acc : List C,
      ((zs.filter (·.enable q)).foldl (fun acc h => h.apply q acc (h.fetch q cs)) acc).map net = acc.map net := fun zs sub acc =>
    row_keeps _ (fun h m => let ⟨m, e⟩ := List.mem_filter.mp m; keep h (sub h m) e) acc
  split
  · rw [List.foldl_cons, row ys fun h m => List.mem_append_right _ m]
    exact one _ (Pair.fold_length _ q cs cs)
  · rw [row ys fun h m => List.mem_append_right _ m, row xs fun h m => List.mem_append_left _ m]

section
variable {K : Cache X} {s : Live X} {P : History X Built → Pair (Query X) X} {runs : Nat → Run X → Prop} {key : KeyOf → String}

/-- **What the components do to `net`**, which is `in_network`, in the run `y`. `InNetworkCandidateHydrator` runs its texts, `mark` says that `in_network = Some(b)`
writes it, and no other hydrator does. `id` is kept by all. Another hydrator may change the author: that of the core data does. -/
structure Marks {I : Type} (K : Cache X) (s : Live X) (net : X → Option Bool) (id : X → I) (y : Run X) : Prop where
  mark : ∀ c b, net (K.view.mark c b) = some b
  texts : ∀ past, ∀ k ∈ phoenix.hydrators, k.type = "InNetworkCandidateHydrator" → ∀ cs acc, acc.length = cs.length →
    (s.innerPart y.h past k).comp.toDelivery.apply y.r.query acc ((s.innerPart y.h past k).comp.toDelivery.fetch y.r.query cs) =
      marked K.view (K.writes y.h past y.r.query) (K.asked y.r.query) cs acc
  others : ∀ past, ∀ k ∈ phoenix.hydrators, (s.inner y.h).on k y.r.query = true → k.type ≠ "InNetworkCandidateHydrator" → ∀ cs o,
    ((s.innerPart y.h past k).comp.apply y.r.query cs o).map net = cs.map net
  early : Early (s.inner y.h).on phoenix (s.innerPart y.h) id y.r.query
  keep : Keeps (s.inner y.h).on phoenix (s.innerRun y.h).leaves (fun c => (id c, net c)) y.r.query
  late : Late (s.inner y.h).on phoenix (s.innerRun y.h).leaves (s.innerPart y.h) (fun c => (id c, net c)) y.r.query

/-- The place of the hydrator among the early ones. -/
def seat : Nat := phoenix.hydrators.findIdx (·.type == "InNetworkCandidateHydrator")

theorem seated : ∃ k, phoenix.hydrators = phoenix.hydrators.take seat ++ k :: phoenix.hydrators.drop (seat + 1) ∧ k.type = "InNetworkCandidateHydrator" ∧ (phoenix.hydrators.take seat).length = seat ∧
    ∀ k ∈ phoenix.hydrators.take seat ++ phoenix.hydrators.drop (seat + 1), k.type ≠ "InNetworkCandidateHydrator" :=
  ⟨(phoenix.hydrators[seat]?).getD .none, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **`in_network` as a fresh request hands it over**: whether the viewer wrote the post or follows its author, by the list of followed accounts that this request
had, for the post `d` as its source gave it. If the runtime cancelled the task of the hydrator, `in_network` is what the source gave. -/
theorem handed_mark {I : Type} {net : X → Option Bool} {id : X → I} {y : Run X} (d : s.Sound) (still : ∀ h, ReplyProof.Still (s.innerRun h).leaves (s.innerRun h).fetches)
    (reads : NetworkProof.Reads (s.inner y.h)) (ended : y.Ended s) (miss : y.r.query.hidden.hasCachedPosts = .bool false) (M : Marks K s net id y) :
    ∃ past fetched, ∃ lost : Bool, (lost = true ↔ Cancelled ((s.innerRun y.h).sched past)
        ((phoenix.crew (s.innerQuery y.h) (s.innerPart y.h) (s.innerRun y.h).sched (s.innerRun y.h).dropped).team past) y.r.query seat) ∧
      (∃ rs, Within [] y.t ((s.innerRun y.h).fetches.join ((phoenix.sources.filter ((s.inner y.h).on · y.r.query)).map (sourceCall y.r.query))) rs ∧ fetched = rs.flatMap (·.getD [])) ∧
      ∀ c ∈ y.r.selected ++ y.r.nonSelected, ∃ o ∈ fetched, id o = id c ∧ net c = if lost then net o else some (follows K.view (K.asked y.r.query) o) := by
  obtain ⟨before, ran, mid, rs, picked, rest, all, past, lost, sel, non, joined, lost_, T, back_⟩ := handed (still y.h) (d.inner y.h) phoenix _ ended.dispatched
  refine ⟨past, _, lost seat, lost_ seat, ⟨rs, joined, rfl⟩, ?_⟩
  obtain ⟨k, eq, kt, len, no⟩ := seated
  let hs := phoenix.hydrators.map fun k => (s.innerPart y.h past k).comp.toDelivery
  -- the early stage
  have net_ : (early phoenix (s.innerPart y.h) past lost y.r.query (rs.flatMap (·.getD []))).map net =
      (rs.flatMap (·.getD [])).map fun o => if lost seat then net o else some (follows K.view (K.asked y.r.query) o) := by
    unfold early disable
    rw [eq, List.map_append, List.map_cons, List.mapIdx_append, List.mapIdx_cons]
    have on_ := network_on reads miss (k := k) (by rw [eq]; simp) kt
    have en : (s.innerPart y.h past k).comp.toDelivery.enable y.r.query = true := (congrFun ((d.inner y.h).partOn past k) y.r.query).trans on_
    refine (one_marks (g := fun o => some (follows K.view (K.asked y.r.query) o)) _ _ _ (fun h m e cs o => ?_) fun acc l => ?_).trans ?_
    · have : ∃ k ∈ phoenix.hydrators.take seat ++ phoenix.hydrators.drop (seat + 1), ∃ b, h = { (s.innerPart y.h past k).comp.toDelivery with enable := fun q => (s.innerPart y.h past k).comp.toDelivery.enable q && b } := by
        rcases List.mem_append.mp m with m | m <;> obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp m <;> rw [List.length_map] at hi
        · exact ⟨_, List.mem_append_left _ (List.getElem_mem hi), _, by rw [List.getElem_map]⟩
        · exact ⟨_, List.mem_append_right _ (List.getElem_mem hi), _, by rw [List.getElem_map]⟩
      obtain ⟨k', mk, b, rfl⟩ := this
      have e : ((s.innerPart y.h past k').comp.toDelivery.enable y.r.query && b) = true := e
      cases o with
      | none => rfl
      | some o =>
        refine M.others past k' ?_ ?_ (no k' mk) cs o
        · rw [eq]; rcases List.mem_append.mp mk with m | m <;> simp [m]
        · exact (congrFun ((d.inner y.h).partOn past k') y.r.query).symm.trans (Bool.and_eq_true_iff.mp e).1
    · show ((s.innerPart y.h past k).comp.toDelivery.apply y.r.query acc ((s.innerPart y.h past k).comp.toDelivery.fetch y.r.query _)).map net = _
      rw [M.texts past k (by rw [eq]; simp) kt _ _ l, marked_eq _ _ _ _ _ l, List.map_map]
      conv => rhs; rw [← List.map_snd_zip (l₁ := acc) (Nat.le_of_eq l.symm)]
      rw [List.map_map]
      exact List.map_congr_left fun z _ => M.mark _ _
    · simp only [List.length_map, len, Nat.zero_add, en, Bool.true_and]
      cases lost seat <;> rfl
  have id_ := early_keeps (d.inner y.h).partOn M.early past lost (rs.flatMap (·.getD []))
  have first : ∀ c ∈ early phoenix (s.innerPart y.h) past lost y.r.query (rs.flatMap (·.getD [])), ∃ o ∈ rs.flatMap (·.getD []), id o = id c ∧
      net c = if lost seat then net o else some (follows K.view (K.asked y.r.query) o) := fun c m => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
    have a := congrArg (·[i]?) net_
    have b := congrArg (·[i]?) id_
    simp only [List.getElem?_map, hi, Option.map_some] at a b
    cases e : (rs.flatMap (·.getD []))[i]? with
    | none => rw [e] at b; cases b
    | some o =>
      rw [e] at a b
      exact ⟨o, List.mem_of_getElem? e, (Option.some.inj b).symm, Option.some.inj a⟩
  have go : ∀ c ∈ picked ++ rest, ∃ o ∈ rs.flatMap (·.getD []), id o = id c ∧ net c = if lost seat then net o else some (follows K.view (K.asked y.r.query) o) := fun c m => by
    obtain ⟨g, mg, eg⟩ := back_ _ M.keep c m
    injection eg with e1 e2
    obtain ⟨o, mo, a, b⟩ := first g mg
    exact ⟨o, mo, a.trans e1, e2 ▸ b⟩
  have from_all : ∀ c ∈ all, ∃ o ∈ rs.flatMap (·.getD []), id o = id c ∧ net c = if lost seat then net o else some (follows K.view (K.asked y.r.query) o) := fun c m => by
    obtain ⟨g, mg, eg⟩ := late_back (w := whole phoenix all) (r := { y.r with selected := all }) ⟨M.late.hydrators, M.late.filters⟩ T c m
    injection eg with e1 e2
    obtain ⟨o, mo, a, b⟩ := go g (List.mem_append_left _ mg)
    exact ⟨o, mo, a.trans e1, e2 ▸ b⟩
  intro c m
  rcases List.mem_append.mp m with m | m
  · exact from_all c (List.mem_of_mem_take (sel ▸ m))
  · rw [non] at m
    rcases List.mem_append.mp m with m | m
    · exact go c (List.mem_append_right _ m)
    · exact from_all c (List.mem_of_mem_drop m)
end

end CacheProof
