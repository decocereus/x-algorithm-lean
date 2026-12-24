import VisibilityStageProof.Published

/-!
# From the parsed stage to the two visibility filters

`toFilters` takes what the parsed `hydrate_post_selection` gives, converts each post with `VisibilityTransfer.convert`, and runs the parsed `VFFilter` and `AncillaryVFFilter`.
The stage has the parsed `VFCandidateHydrator` and eleven more hydrators with the texts of `others` (`Wired`).

* `stage_returns`: if none of the eleven panics, the stage returns, every post can be converted, and this is what the filters keep and remove.
* `stage_panics`: if one that is on panics, there is no list, and no filter runs.
* `failed_lookup`: a post whose lookup failed goes through both filters by what it held before the stage.

Each input post must have a visibility reason field, a readable action and a readable flag. The action and flag can be empty. That a post can still be read after the stage is proven here.
-/
namespace VisibilityStage
open TimelineProof (World Reply Val Cand selfV queryV)
open FilterMissing (vfKeeps ancillaryKeeps stays forYou forYouReply actV)
open VisibilityTransfer (Shown look look_iff convert convertAll carry late both remaining gone settled settledAll)
set_option autoImplicit false

/-! ## The way to the filters -/

/-- How the way from the stage to the filters can end. -/
inductive Outcome (F : Type)
  /-- Both filters ran. These are the posts that are left, and the ones that they removed. -/
  | filtered (kept removed : List (Bridge.Val F))
  /-- The stage panicked, so there are no posts to filter. -/
  | panicked
  /-- The stage returned a list, and a post in it cannot be converted, or a filter is stuck. -/
  | refused
  /-- The stage gave no list of posts. `stage_returns` and `stage_panics` exclude this. -/
  | stuck

section
variable {F : Type} (base : Val → Bridge.Cand F) (fm : Bridge.FloatModel F) (fq : Bridge.Query F)

def fromPosts (vs : List Val) : Outcome F :=
  match late base fm fq vs with
  | some x => .filtered x.1 x.2
  | none => .refused

/-- **What the parsed stage gave, handed to the conversion and the two parsed filters.** -/
def toFilters : HydrationProof.Res Val Val (HydrationProof.Val Val Val) → Outcome F
  | .ok (.fut (.list ws)) _ => match HydrationProof.uncands ws with
    | some vs => fromPosts base fm fq vs
    | none => .stuck
  | .ok .futPanic _ => .panicked
  | _ => .stuck

theorem toFilters_posts (vs : List Val) (s : HydrationProof.St Val Val) : toFilters base fm fq (.ok (.fut (HydrationProof.cands vs)) s) = fromPosts base fm fq vs := by
  simp only [toFilters, HydrationProof.cands, HydrationProof.uncands_map]

theorem fromPosts_ran {vs : List Val} {x : List (Bridge.Val F) × List (Bridge.Val F)} (h : late base fm fq vs = some x) :
    fromPosts base fm fq vs = .filtered x.1 x.2 := by
  simp only [fromPosts, h]

theorem fromPosts_refused {vs : List Val} (h : late base fm fq vs = none) : fromPosts base fm fq vs = .refused := by
  simp only [fromPosts, h]
end

/-! ## The stage of For You -/

section
variable (W : World) (msg : Val → String) (strato rust : Val) (on : Val → Bool) (u : Nat) (xai : Bool) (prm os : List (String × Val))

/-- The parsed `VFCandidateHydrator`, and `rest` after it. `on` is its `enable`, which X leaves at the default `true`. -/
abbrev hydrators (rest : List (Hydration.Part Val Val)) : List (Hydration.Part Val Val) := .one (forYou W msg (selfV strato rust) on) :: rest

/-- What the posts hold after the stage, if they held `olds`: what the lookup left, or `olds` if the visibility hydrator is off. -/
def afterStage (cs : List Cand) (olds : List Shown) : List Shown :=
  if on (queryV u xai prm os) = true then settledAll (forYouReply W strato rust u xai prm os cs) cs olds else olds

/-- `VFCandidateHydrator` returns for every client that returns. It does not panic in the model. -/
theorem visibility_returns (cs : List Cand) :
    ∃ o, (Hydration.Part.one (forYou W msg (selfV strato rust) on)).comp.fetch (queryV u xai prm os) (cs.map Cand.enc) = some o :=
  VisibilityTransfer.one_fetches (forYou W msg (selfV strato rust) on) (queryV u xai prm os) (cs.map Cand.enc)
    (FilterMissing.hydrate_answers W msg strato rust u xai prm os cs)

/-- **What every post holds after the hydrators that run.** The eleven do what their texts may do, and this is derived from it. -/
theorem stage_looks {rest : List (Hydration.Part Val Val)} (w : Wired others rest) (cs : List Cand) (olds : List Shown) (old : (cs.map Cand.enc).map look = olds.map some)
    {out : List Val} (r : Hydration.inOrder (queryV u xai prm os) (cs.map Cand.enc)
      ((hydrators W msg strato rust on rest).filter fun p => p.comp.enable (queryV u xai prm os)) (cs.map Cand.enc) = some out) :
    out.map look = (afterStage W strato rust on u xai prm os cs olds).map some := by
  have keep : ∀ ps : List Shown, ∀ p ∈ rest.filter (fun p => p.comp.enable (queryV u xai prm os)), ∀ (acc : List Val) (o : HydrationProof.Val Val Val),
      acc.map look = ps.map some → (p.comp.apply (queryV u xai prm os) acc o).map look = ps.map some :=
    fun _ _ m _ o h => others_keep w (List.mem_filter.mp m).1 _ h o
  cases b : on (queryV u xai prm os) with
  | false =>
    have n : ¬ on (queryV u xai prm os) = true := fun t => Bool.false_ne_true (b.symm.trans t)
    have e : (hydrators W msg strato rust on rest).filter (fun p => p.comp.enable (queryV u xai prm os)) =
        rest.filter fun p => p.comp.enable (queryV u xai prm os) :=
      List.filter_cons_of_neg (p := fun p : Hydration.Part Val Val => p.comp.enable (queryV u xai prm os)) (a := .one (forYou W msg (selfV strato rust) on)) (l := rest) n
    rw [e] at r
    unfold afterStage
    rw [ite_eq_right n]
    exact in_order_inv (fun acc => acc.map look = olds.map some) _ _ _ (keep olds) _ _ old r
  | true =>
    have e : (hydrators W msg strato rust on rest).filter (fun p => p.comp.enable (queryV u xai prm os)) =
        .one (forYou W msg (selfV strato rust) on) :: rest.filter fun p => p.comp.enable (queryV u xai prm os) :=
      List.filter_cons_of_pos (p := fun p : Hydration.Part Val Val => p.comp.enable (queryV u xai prm os)) (a := .one (forYou W msg (selfV strato rust) on)) (l := rest) b
    rw [e] at r
    have r' : ((Hydration.Part.one (forYou W msg (selfV strato rust) on)).comp.fetch (queryV u xai prm os) (cs.map Cand.enc)).bind (fun o =>
        Hydration.inOrder (queryV u xai prm os) (cs.map Cand.enc) (rest.filter fun p => p.comp.enable (queryV u xai prm os))
          ((Hydration.Part.one (forYou W msg (selfV strato rust) on)).comp.apply (queryV u xai prm os) (cs.map Cand.enc) o)) = some out := r
    obtain ⟨o, ho, t⟩ := Option.bind_eq_some_iff.mp r'
    obtain ⟨o', ho', k⟩ := VisibilityTransfer.for_you_looks W msg strato rust on u xai prm os cs (cs.map Cand.enc) olds (List.length_map ..) old
    have same : o' = o := Option.some.inj (ho'.symm.trans ho)
    rw [same] at k
    unfold afterStage
    rw [ite_eq_left b]
    exact in_order_inv (fun acc => acc.map look = (settledAll (forYouReply W strato rust u xai prm os cs) cs olds).map some) _ _ _ (keep _) _ _ k t

section
variable {F : Type} (base : Val → Bridge.Cand F) (fm : Bridge.FloatModel F) (fq : Bridge.Query F)

/-- **The stage returns, and what the two filters then keep and remove.** For X's list of hydrators, any client, any posts, any earlier actions and flags. If none of the eleven that
are on panics, the parsed `hydrate_post_selection` returns a list `out`. Its posts hold `afterStage`, the conversion accepts all of them, and the two parsed filters leave and remove
exactly these. -/
theorem stage_returns {rest : List (Hydration.Part Val Val)} (w : Wired others rest) (S : HydrationProof.Sched Val Val) (s : HydrationProof.St Val Val) (cs : List Cand)
    (olds : List Shown) (old : (cs.map Cand.enc).map look = olds.map some)
    (calm : ∀ p ∈ rest, p.comp.enable (queryV u xai prm os) = true → p.comp.fetch (queryV u xai prm os) (cs.map Cand.enc) ≠ none) :
    ∃ out, Hydration.hydratePost S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s = .ok (.fut (HydrationProof.cands out)) s ∧
      out.map look = (afterStage W strato rust on u xai prm os cs olds).map some ∧
      toFilters base fm fq (Hydration.hydratePost S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s) =
        .filtered (remaining base out (afterStage W strato rust on u xai prm os cs olds)) (gone base out (afterStage W strato rust on u xai prm os cs olds)) := by
  have e := post_in_order S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s
  cases r : Hydration.inOrder (queryV u xai prm os) (cs.map Cand.enc)
      ((hydrators W msg strato rust on rest).filter fun p => p.comp.enable (queryV u xai prm os)) (cs.map Cand.enc) with
  | none =>
    obtain ⟨p, m, n⟩ := in_order_none.mp r
    obtain ⟨m, en⟩ := List.mem_filter.mp m
    rcases List.mem_cons.mp m with k | m
    · obtain ⟨o, ho⟩ := visibility_returns W msg strato rust on u xai prm os cs
      rw [k, ho] at n
      cases n
    · exact absurd n (calm p m en)
  | some out =>
    rw [r] at e
    have run : Hydration.hydratePost S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s = .ok (.fut (HydrationProof.cands out)) s := e
    have v := stage_looks W msg strato rust on u xai prm os w cs olds old r
    exact ⟨out, run, v, (congrArg (toFilters base fm fq) run).trans
      ((toFilters_posts base fm fq out s).trans (fromPosts_ran base fm fq (VisibilityTransfer.late_source base fm fq v)))⟩

/-- **The stage panics, and no filter runs.** One of the hydrators that are on panics. This needs nothing about their texts. -/
theorem stage_panics {rest : List (Hydration.Part Val Val)} (S : HydrationProof.Sched Val Val) (s : HydrationProof.St Val Val) (cs : List Cand)
    {p : Hydration.Part Val Val} (m : p ∈ rest) (en : p.comp.enable (queryV u xai prm os) = true) (n : p.comp.fetch (queryV u xai prm os) (cs.map Cand.enc) = none) :
    Hydration.hydratePost S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s = .ok .futPanic s ∧
      toFilters base fm fq (Hydration.hydratePost S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s) = .panicked := by
  have e := post_in_order S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s
  have r : Hydration.inOrder (queryV u xai prm os) (cs.map Cand.enc)
      ((hydrators W msg strato rust on rest).filter fun p => p.comp.enable (queryV u xai prm os)) (cs.map Cand.enc) = none :=
    in_order_none.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ m, en⟩, n⟩
  rw [r] at e
  have run : Hydration.hydratePost S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s = .ok .futPanic s := e
  exact ⟨run, congrArg (toFilters base fm fq) run⟩

/-! ## One post whose lookup failed -/

theorem settledAll_at (m : Reply) (cs : List Cand) : ∀ (olds : List Shown) (i : Nat) (c : Cand) (p : Shown), cs[i]? = some c → olds[i]? = some p →
    (settledAll m cs olds)[i]? = some (settled m c p) := by
  induction cs with
  | nil =>
    intro _ _ _ _ h
    simp at h
  | cons x cs ih =>
    intro olds i c p h1 h2
    cases olds with
    | nil => simp at h2
    | cons y olds =>
      cases i with
      | zero =>
        have e1 : x = c := by simpa using h1
        have e2 : y = p := by simpa using h2
        subst e1 e2
        rfl
      | succ i => exact ih olds i c p (by simpa using h1) (by simpa using h2)

/-- After an error for the post itself, its place holds what it held before, whether the hydrator is on or not. -/
theorem afterStage_failed (cs : List Cand) (olds : List Shown) (i : Nat) (c : Cand) (p : Shown) (hc : cs[i]? = some c) (hp : olds[i]? = some p) (e : Val)
    (failed : (forYouReply W strato rust u xai prm os cs).get c.id = some (.err e)) : (afterStage W strato rust on u xai prm os cs olds)[i]? = some p := by
  unfold afterStage
  split
  · rw [settledAll_at _ cs olds i c p hc hp, VisibilityTransfer.settled_failed failed]
  · exact hp

/-- **A failed lookup, from the stage to the decision.** The lookup for the post at place `i` failed, and before the stage that post held `p`. If none of the eleven panics:

* the stage returns `out`, and the conversion accepts the whole list, as `bs`;
* `both` runs the two parsed filters on `bs`, and this is what they keep and remove;
* the post at place `i` is `v`, converted `b`, and holds the action and the flag of `p`;
* `b` is among the posts that the filters keep if and only if `p` lets it stay. A post that held nothing is kept. One that still held a `Drop` goes, although its lookup failed. -/
theorem failed_lookup {rest : List (Hydration.Part Val Val)} (w : Wired others rest) (S : HydrationProof.Sched Val Val) (s : HydrationProof.St Val Val) (cs : List Cand)
    (olds : List Shown) (old : (cs.map Cand.enc).map look = olds.map some)
    (calm : ∀ p ∈ rest, p.comp.enable (queryV u xai prm os) = true → p.comp.fetch (queryV u xai prm os) (cs.map Cand.enc) ≠ none)
    (i : Nat) (c : Cand) (p : Shown) (hc : cs[i]? = some c) (hp : olds[i]? = some p) (e : Val)
    (failed : (forYouReply W strato rust u xai prm os cs).get c.id = some (.err e)) :
    ∃ out bs v b, Hydration.hydratePost S (hydrators W msg strato rust on rest) (queryV u xai prm os) (cs.map Cand.enc) s = .ok (.fut (HydrationProof.cands out)) s ∧
      convertAll base out = some bs ∧
      both fm fq (bs.map Bridge.Cand.enc) = some (((bs.filter vfKeeps).filter ancillaryKeeps).map Bridge.Cand.enc,
        (bs.filter fun c => !vfKeeps c).map Bridge.Cand.enc ++ ((bs.filter vfKeeps).filter fun c => !ancillaryKeeps c).map Bridge.Cand.enc) ∧
      out[i]? = some v ∧ convert base v = some b ∧ bs[i]? = some b ∧ b.visibility_action = p.1.map actV ∧ b.drop_ancillary_posts = p.2 ∧
      (b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ stays p.1 p.2 = true) := by
  obtain ⟨out, run, v, _⟩ := stage_returns W msg strato rust on u xai prm os base fm fq w S s cs olds old calm
  have hv := afterStage_failed W strato rust on u xai prm os cs olds i c p hc hp e failed
  obtain ⟨x, hx, lx⟩ := VisibilityTransfer.look_at v hv
  have cx := VisibilityTransfer.convert_of_look base lx
  have hb : ((out.zip (afterStage W strato rust on u xai prm os cs olds)).map (carry base))[i]? = some (carry base (x, p)) := by
    rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (x, p))).mpr ⟨hx, hv⟩]
    rfl
  have wf : ∀ b ∈ (out.zip (afterStage W strato rust on u xai prm os cs olds)).map (carry base), ∃ a : Option Visibility.Act, b.visibility_action = a.map actV := by
    intro b hb
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨y.2.1, rfl⟩
  have rd : FilterMissing.Reads x p.1 p.2 := look_iff.mp lx
  exact ⟨out, _, x, carry base (x, p), run, VisibilityTransfer.convertAll_of_looks base v, VisibilityTransfer.both_source fm fq _ wf, hx, cx, hb, rfl, rfl,
    (FilterMissing.stays_iff (VisibilityTransfer.convert_same base cx) rd _).trans (and_iff_right (List.mem_of_getElem? hb))⟩
end
end

end VisibilityStage
