import CacheProof.Time
import ReplyProof.Feed

/-!
What a request hands to its side effects.

`ReplyProof.Timeline` says what the components of one request did, and when, up to the posts of the response. The writer of
the cache also gets the others: those that the selector left, and those over the size limit. `handed` has all three. It is
about the same text and the same runner.
-/
namespace CacheProof
open StageProof (Trace Event Leaves Fetches sourceCall onSelf ResponseV dispatched)
open WiringProof
open RunnerProof (composed disable Cancelled ask_ok hydrate_ok post_ok)
open HydrationProof (QueryComp Sched)
open ReplyProof
variable {Q C : Type}

/-- `r` with all posts that passed the filters after the selection, and a size limit that lets them through. A `Timeline` with these says what
the late hydrators did to the posts over the limit too. -/
abbrev whole (w : Wiring) (all : List C) : Wiring := { w with size := all.length }

/-- **What the parts between the fetch and the late hydrators do to `φ`** for the query `q`: those that are on keep it, and none makes posts. -/
structure Keeps {I : Type} (on : Built → Q → Bool) (w : Wiring) (L : Leaves Q C Built) (φ : C → I) (q : Q) : Prop where
  filters : ∀ k ∈ w.filters, on k q = true → ∀ cs st h r t, L.filterRun k q cs st h = .ok r t → ∀ c ∈ r.1, c ∈ cs
  scorers : ∀ k ∈ w.scorers, on k q = true → ∀ cs rs h r t, L.scorerApply k cs rs h = .ok r t → r.map φ = cs.map φ
  selector : on w.selector q = true → ∀ cs h r t, L.selectorRun w.selector q cs h = .ok r t → ∀ c ∈ r.1 ++ r.2, c ∈ cs

/-- The early hydrators that are on keep `φ`. -/
def Early {I : Type} (on : Built → Q → Bool) (w : Wiring) (part : Trace Q C Built → Built → Hydration.Part Q C) (φ : C → I) (q : Q) : Prop :=
  ∀ past, ∀ k ∈ w.hydrators, on k q = true → ∀ cs o, ((part past k).comp.apply q cs o).map φ = cs.map φ

/-- The late ones that are on keep `φ`, and the filters after them make no posts. -/
structure Late {I : Type} (on : Built → Q → Bool) (w : Wiring) (L : Leaves Q C Built) (part : Trace Q C Built → Built → Hydration.Part Q C) (φ : C → I) (q : Q) :
    Prop where
  hydrators : ∀ past, ∀ k ∈ w.post, on k q = true → ∀ cs o, ((part past k).comp.apply q cs o).map φ = cs.map φ
  filters : ∀ k ∈ w.postFilters, ∀ q cs st h r t, L.filterRun k q cs st h = .ok r t → ∀ c ∈ r.1, c ∈ cs

theorem back {I : Type} {φ : C → I} {xs ys : List C} (e : xs.map φ = ys.map φ) {c : C} (m : c ∈ xs) : ∃ d ∈ ys, φ d = φ c :=
  let ⟨d, md, ed⟩ := List.mem_map.mp (e ▸ List.mem_map_of_mem m); ⟨d, md, ed⟩

theorem filtered {on : Built → Q → Bool} {t : Trace Q C Built} {L : Leaves Q C Built} {q : Q} {st : String} {ks : List Built} {acc g : List C × List C}
    (sub : ∀ k ∈ ks, on k q = true → ∀ cs st h r t, L.filterRun k q cs st h = .ok r t → ∀ c ∈ r.1, c ∈ cs)
    (x : Within [] t ((ks.filter (on · q)).foldlM (L.filterStep q st) acc) g) : ∀ c ∈ g.1, c ∈ acc.1 := by
  induction ks generalizing acc with
  | nil => rw [List.filter_nil, List.foldlM_nil] at x; rw [x.pure]; exact fun _ m => m
  | cons k ks ih =>
    rw [List.filter_cons] at x
    split at x
    · next on_ =>
      rw [List.foldlM_cons] at x
      obtain ⟨b, a, x⟩ := x.bind
      obtain ⟨r, m, y⟩ := a.bind
      obtain ⟨_, _, _, _, m⟩ := m.call.2
      rw [y.pure] at x
      exact fun c h => sub k (by simp) on_ _ _ _ _ _ m c (ih (fun k h => sub k (by simp [h])) x c h)
    · exact ih (fun k h => sub k (by simp [h])) x

theorem scored {I : Type} {φ : C → I} {on : Built → Q → Bool} {t : Trace Q C Built} {L : Leaves Q C Built} {q : Q} {ks : List Built} {acc g : List C}
    (keep : ∀ k ∈ ks, on k q = true → ∀ cs rs h r t, L.scorerApply k cs rs h = .ok r t → r.map φ = cs.map φ)
    (x : Within [] t ((ks.filter (on · q)).foldlM (L.scoreStep q) acc) g) : g.map φ = acc.map φ := by
  induction ks generalizing acc with
  | nil => rw [List.filter_nil, List.foldlM_nil] at x; rw [x.pure]
  | cons k ks ih =>
    rw [List.filter_cons] at x
    split at x
    · next on_ =>
      rw [List.foldlM_cons] at x
      obtain ⟨b, a, x⟩ := x.bind
      obtain ⟨r, m, y⟩ := a.bind
      obtain ⟨_, _, _, _, m⟩ := y.call.2
      exact (ih (fun k h => keep k (by simp [h])) x).trans (keep k (by simp) on_ _ _ _ _ _ m)
    · exact ih (fun k h => keep k (by simp [h])) x

/-- What the early hydrators made of the posts of the sources. `lost` are the positions whose task was cancelled. -/
def early (w : Wiring) (part : Trace Q C Built → Built → Hydration.Part Q C) (past : Trace Q C Built) (lost : Nat → Bool) (q : Q) (cs : List C) : List C :=
  Delivery.runHydrators (disable lost (w.hydrators.map fun k => (part past k).comp.toDelivery)) q cs

/-- A row of hydrators that keep `φ` for this query keeps it. -/
theorem row_keeps {I : Type} {φ : C → I} {q : Q} {cs : List C} : ∀ hs : List (Delivery.Hydrator Q C), (∀ h ∈ hs, ∀ cs o, (h.apply q cs o).map φ = cs.map φ) →
    ∀ acc : List C, (hs.foldl (fun acc h => h.apply q acc (h.fetch q cs)) acc).map φ = acc.map φ := by
  intro hs
  induction hs with
  | nil => intro _ _; rfl
  | cons x hs ih => intro k acc; rw [List.foldl_cons, ih (fun h m => k h (by simp [m])), k x (by simp)]

theorem early_keeps {I : Type} {φ : C → I} {on : Built → Q → Bool} {w : Wiring} {part : Trace Q C Built → Built → Hydration.Part Q C} {q : Q}
    (partOn : ∀ h k, (part h k).comp.enable = on k) (keep : Early on w part φ q)
    (past : Trace Q C Built) (lost : Nat → Bool) (cs : List C) : (early w part past lost q cs).map φ = cs.map φ := by
  refine row_keeps _ (fun h m cs o => ?_) cs
  obtain ⟨m, e⟩ := List.mem_filter.mp m
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp m
  rw [List.length_map] at hi
  have x : (w.hydrators.map fun k => (part past k).comp.toDelivery)[i] = (part past w.hydrators[i]).comp.toDelivery := List.getElem_map ..
  change ((w.hydrators.map fun k => (part past k).comp.toDelivery)[i].apply q cs o).map φ = _
  change ((w.hydrators.map fun k => (part past k).comp.toDelivery)[i].enable q && !lost i) = true at e
  revert o
  rw [x] at e ⊢
  intro o
  rw [Bool.and_eq_true] at e
  cases o with
  | none => rfl
  | some o => exact keep past _ (List.getElem_mem hi) ((congrFun (partOn past _) q).symm.trans e.1) cs o

variable {on : Built → Q → Bool} {L : Leaves Q C Built} {F : Fetches Q C Built}
  {query : Trace Q C Built → Built → QueryComp Q} {part : Trace Q C Built → Built → Hydration.Part Q C}

/-- **`r` is what this request dispatched.** The stages before the last one gave `r`, and the last call was `run_side_effects` with it. -/
def Hands (w : Wiring) (flag : String → Q → Bool) (L : Leaves Q C Built) (F : Fetches Q C Built)
    (query : Trace Q C Built → Built → QueryComp Q) (part : Trace Q C Built → Built → Hydration.Part Q C) (sched : Trace Q C Built → Sched Q C)
    (dropped : Trace Q C Built → Bool) (q : Q) (t : Trace Q C Built) (r : Delivery.Result Q C) : Prop :=
  ∃ pre inner, (((w.leaves flag L).sourced (w.fetches F)).hydrated (w.crew query part sched dropped)).stages.prepare q [] = .ok r pre ∧
    t = pre ++ dispatched r :: inner

/-- Every finished request dispatched one. The response has its query and its selected posts. -/
theorem hands (w : Wiring) (flag : String → Q → Bool) {sched : Trace Q C Built → Sched Q C} {dropped : Trace Q C Built → Bool}
    (sorts : (w.crew query part sched dropped).Sorts) {q : Q} {t : Trace Q C Built} {v : StageProof.Val Q C Built} {outs : List (StageProof.Val Q C Built)}
    (done : StageProof.run (composed (w.leaves flag L) (w.fetches F) (w.crew query part sched dropped)) StageProof.Src.executeStages
      [.self, .query q] [] = .ok (v, outs) t) :
    ∃ r, v = ResponseV r ∧ Hands w flag L F query part sched dropped q t r := by
  obtain ⟨r, pre, inner, pr, hv, ht, -⟩ := StageRunner.dispatch_last _ _ (RunnerProof.composed_serves _ _ _ sorts) q done
  exact ⟨r, hv, pre, inner, pr, ht⟩

theorem handed_as (s : Still L F) (o : Conditioned on L F query part) (w : Wiring) (flag : String → Q → Bool) {sched : Trace Q C Built → Sched Q C}
    {dropped : Trace Q C Built → Bool} {q : Q} {t : Trace Q C Built} {r r' : Delivery.Result Q C} (same : r'.query = r.query ∧ r'.selected = r.selected)
    (h : Hands w flag L F query part sched dropped q t r') :
    ∃ before ran mid rs picked rest all past lost,
      r'.selected = all.take w.size ∧ r'.nonSelected = rest ++ all.drop w.size ∧
      Within [] t (F.join ((w.sources.filter (on · r.query)).map (sourceCall r.query))) rs ∧
      (∀ i, lost i = true ↔ Cancelled (sched past) ((w.crew query part sched dropped).team past) r.query i) ∧
      Timeline on (whole w all) L F query part sched dropped q t before ran mid rs picked { r' with selected := all } ∧
      ∀ {I : Type} (φ : C → I), Keeps on w L φ r.query → ∀ c ∈ picked ++ rest, ∃ d ∈ early w part past lost r.query (rs.flatMap (·.getD [])), φ d = φ c := by
  obtain ⟨pre, inner, pr, ht⟩ := h
  unfold StageProof.Stages.prepare at pr
  obtain ⟨_, u0, _, x0, y0, e0⟩ := split pr
  obtain ⟨q₁, u1, _, x1, y1, e1⟩ := split y0
  obtain ⟨q₂, u2, _, x2, y2, e2⟩ := split y1
  obtain ⟨fetched, u3, _, x3, y3, e3⟩ := split y2
  obtain ⟨hydrated, u4, _, x4, y4, e4⟩ := split y3
  obtain ⟨retain, u5, _, x5, y5, e5⟩ := split y4
  obtain ⟨f, u6, _, x6, y6, e6⟩ := split y5
  obtain ⟨scored_, u7, _, x7, y7, e7⟩ := split y6
  obtain ⟨sel, u8, _, x8, y8, e8⟩ := split y7
  obtain ⟨post, u9, _, x9, y9, e9⟩ := split y8
  obtain ⟨g, u10, _, x10, y10, e10⟩ := split y9
  obtain ⟨n, u11, _, x11, y11, e11⟩ := split y10
  obtain ⟨final, u12, _, x12, y12, e12⟩ := split y11
  obtain ⟨_, u13, _, x13, y13, e13⟩ := split y12
  obtain ⟨_, u14, _, x14, y14, e14⟩ := split y13
  obtain ⟨_, u15, _, x15, y15, e15⟩ := split y14
  obtain ⟨hr, e16⟩ := made y15
  -- What each call did besides its answer.
  obtain ⟨v1, z1, d1⟩ := called x1
  obtain ⟨-, -, a1, v1e⟩ := ask_ok.mp z1
  obtain ⟨v2, z2, d2⟩ := called x2
  obtain ⟨-, -, a2, v2e⟩ := ask_ok.mp z2
  obtain ⟨v3, z3, d3⟩ := called x3
  obtain ⟨a, rs, ran, b, join, qa, qb, d3', fe⟩ := fetch_split s o.sourceOn z3
  obtain ⟨v4, z4, d4⟩ := called x4
  obtain ⟨-, -, a4, v4e⟩ := hydrate_ok.mp z4
  obtain ⟨v5, z5, d5⟩ := called x5
  obtain ⟨-, v5e⟩ := made z5
  obtain ⟨v6, z6, d6⟩ := called x6
  obtain ⟨v7, z7, d7⟩ := called x7
  obtain ⟨v8, z8, d8⟩ := called x8
  obtain ⟨v9, z9, d9⟩ := called x9
  obtain ⟨-, -, a9, v9e⟩ := post_ok.mp z9
  obtain ⟨v10, z10, d10⟩ := called x10
  obtain ⟨v11, z11, d11⟩ := called x11
  obtain ⟨hn, v11e⟩ := made z11
  obtain ⟨v12, z12, d12⟩ := called x12
  obtain ⟨hf, v12e⟩ := made z12
  have k0 := (tells s _ rfl).quiet x0
  have k6 := (filter_keeps s _ _ _ _ _).quiet z6
  have k7 := (score_keeps s w flag _ _).quiet z7
  have k8 := (select_keeps s w flag _ _).quiet z8
  have one : ∀ (n : String) (as : List (StageProof.Val Q C Built)) (t : Trace Q C Built), Quiet t → Quiet (onSelf n as :: t) := fun n as t k d m => by
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    · exact k d m
  have nil : Quiet ([] : Trace Q C Built) := fun _ m => by cases m
  have hq : r.query = q₂ := by rw [← same.1, hr]
  subst v1e v2e v4e v5e v9e v11e v12e hn hf d3' fe hq
  subst d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12
  subst e16 e15 e14 e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1 e0
  subst ht
  obtain ⟨lost, lost_iff, after⟩ := RunnerProof.after_without (sched _) ((w.crew query part sched dropped).team _) r.query (rs.flatMap (·.getD []))
  have a4 := a4.trans after
  obtain ⟨moment, is_moment⟩ : ∃ m, m = ([] : Trace Q C Built) ++ u0 ++ [onSelf "hydrate_query" [.query q]] ++ [onSelf "hydrate_dependent_query" [.query q₁]] ++
    onSelf "fetch_candidates" [.query r.query] :: (a ++ ran ++ b) ++ [onSelf "hydrate" [.query r.query, .cands (rs.flatMap (·.getD []))]] := ⟨_, rfl⟩
  have w6 := filters_within o (within (rest := []) z6 rfl)
  have w7 := scorers_within o (flag := flag) (within (rest := []) z7 rfl)
  have w8 := selector_within o (flag := flag) (within (rest := []) z8 rfl)
  have w10 := filters_within o (within (rest := []) z10 rfl)
  clear x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 pr after
  let before := u0 ++ [onSelf "hydrate_query" [.query q]] ++ [onSelf "hydrate_dependent_query" [.query q₁]] ++
    onSelf "fetch_candidates" [.query r.query] :: a
  let mid := b ++ [onSelf "hydrate" [.query r.query, .cands (rs.flatMap (·.getD []))]] ++
    [onSelf "retain_retrieved_candidates" [.query r.query]] ++ onSelf "filter" [.query r.query, .cands hydrated] :: v6 ++
    onSelf "score" [.query r.query, .cands f.1] :: v7 ++ onSelf "select" [.query r.query, .cands scored_] :: v8 ++
    [onSelf "hydrate_post_selection" [.query r.query, .cands sel.1]]
  generalize (if retain = true then hydrated else []) = ret at hr
  subst hr
  refine ⟨before, ran, mid, rs, sel.1, sel.2, g.1, moment, lost, rfl, rfl,
    (within (t := before ++ ran ++ mid) (rest := mid) (show F.join _ before = _ by simpa [before] using join) rfl).more (by simp [before, mid]), by simpa [is_moment] using lost_iff, ?_, ?_⟩
  rotate_left
  · intro I φ keep c m
    have a := filtered keep.filters w6
    have b := scored keep.scorers w7
    have m : c ∈ scored_ := by
      split at w8
      · next h =>
        obtain ⟨_, _, _, _, z⟩ := w8
        exact keep.selector h _ _ _ _ z c m
      · rw [w8] at m; simpa using m
    obtain ⟨d, md, ed⟩ := back b m
    have md := a d md
    rw [a4] at md
    simp only [Wiring.crew, List.map_map] at md
    rw [show ([] : Trace Q C Built) ++ u0 ++ [onSelf "hydrate_query" [.query q]] ++ _ ++ _ ++ _ = moment by simp [is_moment]] at md
    exact ⟨d, md, ed⟩
  refine ⟨q₁, lost, _, hydrated, f, scored_, sel.2, post, g,
    ⟨[] ++ u0 ++ [onSelf "hydrate_query" [.query q]], by simp [before], a1.trans (query_on (o.queryOn _) w.query q)⟩,
    ⟨[] ++ u0 ++ [onSelf "hydrate_query" [.query q]] ++ [onSelf "hydrate_dependent_query" [.query q₁]], by simp [before],
      a2.trans (query_on (o.queryOn _) w.dependent q₁)⟩,
    ?_, by simpa [before] using join, ?_, by simp [before, mid], lost_iff, a4.trans ?_, w6.more (by simp), w7.more (by simp), ?_, a9.trans ?_,
    w10.more (by simp), ?_⟩
  · exact ((k0.append (one _ _ _ nil)).append (one _ _ _ nil)).append (one _ _ _ qa)
  · exact (((((qb.append (one _ _ _ nil)).append (one _ _ _ nil)).append (one _ _ _ k6)).append (one _ _ _ k7)).append (one _ _ _ k8)).append
      (one _ _ _ nil)
  · simp only [Wiring.crew, List.map_map]
    rfl
  · split
    · next h => rw [ite_eq_left h] at w8; exact w8.more (by simp)
    · next h => rw [ite_eq_right h] at w8; exact w8
  · have e : ∀ H, H = before ++ ran ++ mid → Hydration.after (sched H) ((w.crew query part sched dropped).team H).post false r.query sel.1 =
        Delivery.runHydrators ((w.post.filter (on · r.query)).map fun k => (part (before ++ ran ++ mid) k).comp.toDelivery) r.query sel.1 := by
      rintro H rfl
      refine Eq.trans (HydrationProof.merge_enabled ((w.post.map (part (before ++ ran ++ mid))).map Hydration.Part.comp) r.query sel.1) ?_
      rw [List.map_map, List.map_map]
      exact parts_on (o.partOn _) w.post r.query sel.1
    exact e _ (by simp [before, mid])
  · exact (List.take_length).symm


/-- **What the side effects of a finished request were given.** `rs` are the answers of its sources. `picked` are the posts of the selector and
`rest` the ones that it left. Then the late hydrators and filters made `all` of `picked`. The first `w.size` of these are the response.
`non_selected` has `rest`, and then those of `all` that are over the limit. What the late filters dropped is in neither list. -/
theorem handed (s : Still L F) (o : Conditioned on L F query part) (w : Wiring) (flag : String → Q → Bool) {sched : Trace Q C Built → Sched Q C}
    {dropped : Trace Q C Built → Bool} {q : Q} {t : Trace Q C Built} {r : Delivery.Result Q C}
    (h : Hands w flag L F query part sched dropped q t r) :
    ∃ before ran mid rs picked rest all past lost,
      r.selected = all.take w.size ∧ r.nonSelected = rest ++ all.drop w.size ∧
      Within [] t (F.join ((w.sources.filter (on · r.query)).map (sourceCall r.query))) rs ∧
      (∀ i, lost i = true ↔ Cancelled (sched past) ((w.crew query part sched dropped).team past) r.query i) ∧
      Timeline on (whole w all) L F query part sched dropped q t before ran mid rs picked { r with selected := all } ∧
      ∀ {I : Type} (φ : C → I), Keeps on w L φ r.query → ∀ c ∈ picked ++ rest, ∃ d ∈ early w part past lost r.query (rs.flatMap (·.getD [])), φ d = φ c :=
  handed_as s o w flag ⟨rfl, rfl⟩ h

/-- The posts after the late stages are some of those that were picked. -/
theorem late_back {I : Type} {φ : C → I} {w : Wiring} {sched : Trace Q C Built → Sched Q C} {dropped : Trace Q C Built → Bool} {q : Q}
    {t before ran mid : Trace Q C Built} {rs : List (Option (List C))} {picked : List C} {r : Delivery.Result Q C}
    (keep : Late on w L part φ r.query) (T : Timeline on w L F query part sched dropped q t before ran mid rs picked r) :
    ∀ c ∈ r.selected, ∃ d ∈ picked, φ d = φ c := by
  obtain ⟨q₁, lost, m, hydrated, f, scored, rest, post, g, -, -, -, -, -, -, -, -, -, -, -, late_, filtered, sel⟩ := T
  intro c m
  rw [sel] at m
  have m := Pair.kept_from (fun k h => keep.filters k (List.mem_filter.mp h).1) filtered c (List.mem_of_mem_take m)
  refine back ?_ m
  rw [late_]
  refine row_keeps _ (fun h m cs x => ?_) _
  obtain ⟨m, -⟩ := List.mem_filter.mp m
  obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
  obtain ⟨mk, on_⟩ := List.mem_filter.mp mk
  cases x with
  | none => rfl
  | some x => exact keep.hydrators _ k mk on_ cs x

end CacheProof
