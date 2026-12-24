import VisibilityTransferProof.Convert

/-!
# The two parsed filters on converted posts

`both` runs the parsed `VFFilter`, hands the posts that it keeps to the parsed `AncillaryVFFilter`, and collects what each removes. `late` converts the posts of the hydrators first.
`late_source` gives its value for every list of posts that hold an action and a flag: which posts stay, which go, and in which order.
-/
namespace VisibilityTransfer
open TimelineProof (Val)
open Visibility (Act callerDrops)
open FilterMissing (Reads Same actV actV_drops vfKeeps ancillaryKeeps stays)
set_option autoImplicit false

section
variable {F : Type}

/-! ## Running the filters -/

/-- The two lists of a `FilterResult`. -/
def parts : Bridge.Val F → Option (List (Bridge.Val F) × List (Bridge.Val F))
  | .struct n [(k, .list xs), (r, .list ys)] => if n = "FilterResult" ∧ k = "kept" ∧ r = "removed" then some (xs, ys) else none
  | _ => none

theorem parts_keeps (p : Bridge.Cand F → Bool) (bs : List (Bridge.Cand F)) :
    parts (Bridge.keeps p bs) = some ((bs.filter p).map Bridge.Cand.enc, (bs.filter fun c => !p c).map Bridge.Cand.enc) := by
  first
    | rfl
    | simp [parts, Bridge.keeps]

/-- One parsed `filter`, on values: what it keeps and what it removes. -/
def step (G : Bridge.Ctx F) (f : Bridge.Rs) (q : Bridge.Query F) (vs : List (Bridge.Val F)) : Option (List (Bridge.Val F) × List (Bridge.Val F)) :=
  (Bridge.run G f [.ctor "Self" [], q.enc, .list vs]).bind parts

theorem step_keeps {G : Bridge.Ctx F} {f : Bridge.Rs} {q : Bridge.Query F} {bs : List (Bridge.Cand F)} {p : Bridge.Cand F → Bool}
    (h : Bridge.runFilter G f q bs = some (Bridge.keeps p bs)) :
    step G f q (bs.map Bridge.Cand.enc) = some ((bs.filter p).map Bridge.Cand.enc, (bs.filter fun c => !p c).map Bridge.Cand.enc) := by
  have h' : Bridge.run G f [.ctor "Self" [], q.enc, .list (bs.map Bridge.Cand.enc)] = some (Bridge.keeps p bs) := h
  unfold step
  rw [h', Option.bind_some]
  exact parts_keeps p bs

/-- **Both parsed filters, one after the other**: what is left, and what the first and then the second removed. -/
def both (fm : Bridge.FloatModel F) (q : Bridge.Query F) (vs : List (Bridge.Val F)) : Option (List (Bridge.Val F) × List (Bridge.Val F)) :=
  (step (Bridge.pctx fm [("should_drop_action", Bridge.shouldDropFn fm)]) Bridge.Src.vfFilter q vs).bind fun a =>
    (step (Bridge.pctx fm) Bridge.Src.ancillaryVfFilter q a.1).map fun b => (b.1, a.2 ++ b.2)

theorem both_source (fm : Bridge.FloatModel F) (q : Bridge.Query F) (bs : List (Bridge.Cand F))
    (h : ∀ b ∈ bs, ∃ a : Option Act, b.visibility_action = a.map actV) :
    both fm q (bs.map Bridge.Cand.enc) = some (((bs.filter vfKeeps).filter ancillaryKeeps).map Bridge.Cand.enc,
      (bs.filter fun c => !vfKeeps c).map Bridge.Cand.enc ++ ((bs.filter vfKeeps).filter fun c => !ancillaryKeeps c).map Bridge.Cand.enc) := by
  have a := step_keeps (FilterMissing.visibility_filters fm q bs h).1
  have b := step_keeps (FilterMissing.visibility_filters fm q (bs.filter vfKeeps) fun x hx => h x (List.mem_filter.mp hx).1).2
  simp only [both, a, b, Option.bind_some, Option.map_some]

/-! ## Converting first -/

variable (base : Val → Bridge.Cand F)

/-- **From the posts of the hydrators to what the two filters leave and remove.** -/
def late (fm : Bridge.FloatModel F) (q : Bridge.Query F) (vs : List Val) : Option (List (Bridge.Val F) × List (Bridge.Val F)) :=
  (convertAll base vs).bind fun bs => both fm q (bs.map Bridge.Cand.enc)

/-- The action lets the post stay. -/
def actionLets (p : Shown) : Bool := p.1.all fun a => !callerDrops a
/-- The flag makes the post go. -/
def flagged (p : Shown) : Bool := p.2.getD false

/-- What is left of the posts `vs`, which hold `ps`: those that `stays` lets stay, in their order. -/
def remaining (vs : List Val) (ps : List Shown) : List (Bridge.Val F) :=
  (((vs.zip ps).filter fun x => stays x.2.1 x.2.2).map (carry base)).map Bridge.Cand.enc

/-- What is removed: first the posts that go for their action, then those that go for their flag only. -/
def gone (vs : List Val) (ps : List Shown) : List (Bridge.Val F) :=
  (((vs.zip ps).filter fun x => !actionLets x.2).map (carry base)).map Bridge.Cand.enc ++
    (((vs.zip ps).filter fun x => flagged x.2 && actionLets x.2).map (carry base)).map Bridge.Cand.enc

theorem vfKeeps_carry (x : Val × Shown) : vfKeeps (carry base x) = actionLets x.2 := by
  obtain ⟨v, a, d⟩ := x
  cases a with
  | none => rfl
  | some a => exact congrArg not (actV_drops (F := F) a)

theorem ancillaryKeeps_carry (x : Val × Shown) : ancillaryKeeps (carry base x) = !flagged x.2 := rfl

theorem filter_carry (p : Bridge.Cand F → Bool) (r : Val × Shown → Bool) (h : ∀ x, p (carry base x) = r x) (xs : List (Val × Shown)) :
    (xs.map (carry base)).filter p = (xs.filter r).map (carry base) := by
  rw [List.filter_map]
  exact congrArg (List.map (carry base)) (List.filter_congr fun x _ => h x)

theorem kept_carry (xs : List (Val × Shown)) :
    ((xs.map (carry base)).filter vfKeeps).filter ancillaryKeeps = (xs.filter fun x => stays x.2.1 x.2.2).map (carry base) := by
  rw [List.filter_filter]
  refine filter_carry base _ _ (fun x => ?_) xs
  show (ancillaryKeeps (carry base x) && vfKeeps (carry base x)) = stays x.2.1 x.2.2
  rw [Bool.and_comm, vfKeeps_carry]
  rfl

theorem flagged_carry (xs : List (Val × Shown)) :
    ((xs.map (carry base)).filter vfKeeps).filter (fun c => !ancillaryKeeps c) = (xs.filter fun x => flagged x.2 && actionLets x.2).map (carry base) := by
  rw [List.filter_filter]
  refine filter_carry base _ _ (fun x => ?_) xs
  show (!ancillaryKeeps (carry base x) && vfKeeps (carry base x)) = (flagged x.2 && actionLets x.2)
  rw [vfKeeps_carry, ancillaryKeeps_carry, Bool.not_not]

/-- **Conversion and both parsed filters, for every list of posts.** If the posts `vs` hold the actions and flags `ps`, the conversion accepts the list, both filters run, and this
is what they leave and remove. No relation between the two kinds of posts is assumed. -/
theorem late_source (fm : Bridge.FloatModel F) (q : Bridge.Query F) {vs : List Val} {ps : List Shown} (h : vs.map look = ps.map some) :
    late base fm q vs = some (remaining base vs ps, gone base vs ps) := by
  have wf : ∀ b ∈ (vs.zip ps).map (carry base), ∃ a : Option Act, b.visibility_action = a.map actV := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨x.2.1, rfl⟩
  have removed : ((vs.zip ps).map (carry base)).filter (fun c => !vfKeeps c) = ((vs.zip ps).filter fun x => !actionLets x.2).map (carry base) :=
    filter_carry base (fun c => !vfKeeps c) (fun x => !actionLets x.2) (fun x => congrArg not (vfKeeps_carry base x)) (vs.zip ps)
  unfold late
  rw [convertAll_of_looks base h, Option.bind_some, both_source fm q _ wf, kept_carry, removed, flagged_carry]
  rfl

/-- **One post that cannot be read stops everything.** No filter is run on a part of the list. -/
theorem late_refuses (fm : Bridge.FloatModel F) (q : Bridge.Query F) {vs : List Val} {v : Val} (hv : v ∈ vs) (h : ¬ ∃ a d, Reads v a d) : late base fm q vs = none := by
  unfold late
  rw [convertAll_refuses base hv ((refused_exact base v).mpr h)]
  rfl

/-- **One post.** It can be converted, the result is the same post, and it comes out of both filters exactly if `stays` lets it. -/
theorem transfer {v : Val} {a : Option Act} {d : Option Bool} (h : Reads v a d) :
    ∃ b, convert base v = some b ∧ Same v b ∧ ∀ bs : List (Bridge.Cand F), b ∈ bs → (b ∈ (bs.filter vfKeeps).filter ancillaryKeeps ↔ stays a d = true) := by
  obtain ⟨b, c, _, _, s⟩ := convert_preserves base h
  exact ⟨b, c, s, fun bs hb => (FilterMissing.stays_iff s h bs).trans (and_iff_right hb)⟩
end

end VisibilityTransfer
