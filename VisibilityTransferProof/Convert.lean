import FilterMissingProof.Lookup

/-!
# From a post of the hydrators to a post of the filters

`TimelineProof` runs the two visibility hydrators and `Bridge` the two filters, each with values of its own. `FilterMissing.Same` says that a post of one is a post of the other,
and the theorems of `FilterMissingProof/Lookup.lean` take it as a premise. Here `convert` computes the second post from the first, and `convert_same` proves `Same` for the result.

`convert` takes a value apart by its constructors. It gives nothing unless the value is a `PostCandidate` with one of the seven published actions or none, some reason, and a
flag that is a Boolean or none (`convert_exact`, `refused_exact`). It copies the action and the flag. Every other field comes from `base`, an arbitrary function: neither filter reads
them, and nothing is claimed about them.

`checks/FilterMissingRust.py` converts with another function, which compares printed values. `checker_agrees` says when the two are equal.
-/
namespace VisibilityTransfer
open TimelineProof (Val optAct optBool encAct)
open Visibility (Act)
open FilterMissing (Reads Same actV)
set_option autoImplicit false

/-! ## Reading the two fields -/

/-- The action with this name and these data. Only `Drop` has data. -/
def actOf (n : String) (vs : List Val) : Option Act :=
  match vs with
  | [] =>
    if n = "Action::NotEvaluated" then some .NotEvaluated
    else if n = "Action::Allow" then some .Allow
    else if n = "Action::Interstitial" then some .Interstitial
    else if n = "Action::Downrank" then some .Downrank
    else if n = "Action::Tombstone" then some .Tombstone
    else if n = "Action::Avoid" then some .Avoid
    else none
  | [.struct d []] => if n = "Action::Drop" ∧ d = "DropReason" then some .Drop else none
  | _ => none

/-- `Option<Action>`. The outer `none` means that the value is no such thing. -/
def readAct : Val → Option (Option Act)
  | .ctor o [] => if o = "None" then some none else none
  | .ctor o [.ctor n vs] => if o = "Some" then (actOf n vs).map some else none
  | _ => none

/-- `Option<bool>`. -/
def readFlag : Val → Option (Option Bool)
  | .ctor o [] => if o = "None" then some none else none
  | .ctor o [.bool b] => if o = "Some" then some (some b) else none
  | _ => none

theorem readAct_enc (a : Option Act) : readAct (optAct a) = some a := by
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

theorem readFlag_enc (d : Option Bool) : readFlag (optBool d) = some d := by
  cases d with
  | none => rfl
  | some d => rfl

theorem actOf_sound {n : String} {vs : List Val} {a : Act} (h : actOf n vs = some a) : Val.ctor n vs = encAct a := by
  unfold actOf at h
  split at h
  · repeat' split at h
    all_goals cases h
    all_goals (subst_vars; rfl)
  · split at h
    · next e =>
      obtain ⟨e1, e2⟩ := e
      cases h
      subst e1 e2
      rfl
    · cases h
  · cases h

theorem readAct_sound {v : Val} {a : Option Act} (h : readAct v = some a) : v = optAct a := by
  unfold readAct at h
  split at h
  · split at h
    · cases h
      subst_vars
      rfl
    · cases h
  · split at h
    · obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      subst_vars
      exact congrArg (fun x => Val.ctor "Some" [x]) (actOf_sound hb)
    · cases h
  · cases h

theorem readFlag_sound {v : Val} {d : Option Bool} (h : readFlag v = some d) : v = optBool d := by
  unfold readFlag at h
  split at h
  · split at h
    · cases h
      subst_vars
      rfl
    · cases h
  · split at h
    · cases h
      subst_vars
      rfl
    · cases h
  · cases h

/-! ## Reading a post -/

/-- An action and a flag, as a post holds them. -/
abbrev Shown := Option Act × Option Bool

/-- The action and the flag of a post. The reason must be there, but may be anything. -/
def look : Val → Option Shown
  | .struct n fs =>
    if n = "PostCandidate" then
      (TimelineProof.assoc "visibility_reason" fs).bind fun _ =>
        ((TimelineProof.assoc "visibility_action" fs).bind readAct).bind fun a =>
          ((TimelineProof.assoc "drop_ancillary_posts" fs).bind readFlag).map fun d => (a, d)
    else none
  | _ => none

theorem look_struct (n : String) (fs : List (String × Val)) : look (.struct n fs) =
    if n = "PostCandidate" then
      (TimelineProof.assoc "visibility_reason" fs).bind fun _ =>
        ((TimelineProof.assoc "visibility_action" fs).bind readAct).bind fun a =>
          ((TimelineProof.assoc "drop_ancillary_posts" fs).bind readFlag).map fun d => (a, d)
    else none := rfl

/-- **`look` is exact.** It reads `a` and `d` from a value if and only if the value is a post that holds them. -/
theorem look_iff {v : Val} {a : Option Act} {d : Option Bool} : look v = some (a, d) ↔ Reads v a d := by
  constructor
  · intro h
    cases v with
    | struct n fs =>
      rw [look_struct] at h
      split at h
      · next e =>
        obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨a', ha, h2⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨d', hd, h3⟩ := Option.map_eq_some_iff.mp h2
        obtain ⟨x, hx, ex⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨y, hy, ey⟩ := Option.bind_eq_some_iff.mp hd
        have h4 : (a', d') = (a, d) := h3
        cases h4
        subst e
        exact ⟨fs, rfl, ⟨hx.trans (congrArg some (readAct_sound ex)), ⟨r, hr⟩, hy.trans (congrArg some (readFlag_sound ey))⟩⟩
      · cases h
    | _ =>
      have h' : (none : Option Shown) = some (a, d) := h
      cases h'
  · rintro ⟨fs, rfl, h⟩
    obtain ⟨r, hr⟩ := h.reason
    rw [look_struct, ite_eq_left rfl, hr, h.action, h.drop]
    simp only [Option.bind_some, readAct_enc, readFlag_enc, Option.map_some]

/-! ## The conversion -/

section
variable {F : Type} (base : Val → Bridge.Cand F)

/-- `base v` with the action `a` and the flag `d`. -/
def carried (v : Val) (a : Option Act) (d : Option Bool) : Bridge.Cand F :=
  { base v with visibility_action := a.map actV, drop_ancillary_posts := d }

/-- `carried`, for a post together with what it holds. -/
def carry (x : Val × Shown) : Bridge.Cand F := carried base x.1 x.2.1 x.2.2

/-- **The conversion.** `none` if `v` is not a post whose action and flag can be read. -/
def convert (v : Val) : Option (Bridge.Cand F) := (look v).map fun p => carried base v p.1 p.2

theorem convert_of_look {v : Val} {p : Shown} (h : look v = some p) : convert base v = some (carry base (v, p)) :=
  congrArg (Option.map fun p : Shown => carried base v p.1 p.2) h

/-- **What `convert` accepts, and what it gives.** -/
theorem convert_exact (v : Val) (b : Bridge.Cand F) : convert base v = some b ↔ ∃ a d, Reads v a d ∧ b = carried base v a d := by
  constructor
  · intro h
    unfold convert at h
    obtain ⟨⟨a, d⟩, hp, e⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a, d, look_iff.mp hp, e.symm⟩
  · rintro ⟨a, d, r, rfl⟩
    exact convert_of_look base (look_iff.mpr r)

/-- **It fails closed**: every other value is refused. -/
theorem refused_exact (v : Val) : convert base v = none ↔ ¬ ∃ a d, Reads v a d := by
  constructor
  · rintro h ⟨a, d, r⟩
    have k := (convert_exact base v (carried base v a d)).mpr ⟨a, d, r, rfl⟩
    rw [h] at k
    cases k
  · intro h
    cases e : convert base v with
    | none => rfl
    | some b =>
      obtain ⟨a, d, r, _⟩ := (convert_exact base v b).mp e
      exact absurd ⟨a, d, r⟩ h

/-- **`Same` is a conclusion.** Whatever `convert` gives is the same post, as far as the two filters can see. -/
theorem convert_same {v : Val} {b : Bridge.Cand F} (h : convert base v = some b) : Same v b := by
  obtain ⟨a, d, r, rfl⟩ := (convert_exact base v b).mp h
  exact ⟨a, d, r.seen, rfl, rfl⟩

/-- **The action and the flag are preserved**, for every post that holds them, whatever they are. -/
theorem convert_preserves {v : Val} {a : Option Act} {d : Option Bool} (h : Reads v a d) :
    ∃ b, convert base v = some b ∧ b.visibility_action = a.map actV ∧ b.drop_ancillary_posts = d ∧ Same v b :=
  have c := convert_of_look base (look_iff.mpr h)
  ⟨_, c, rfl, rfl, convert_same base c⟩

/-- A list of posts, in order. One post that cannot be read refuses the list. -/
def convertAll : List Val → Option (List (Bridge.Cand F))
  | [] => some []
  | v :: vs => (convert base v).bind fun b => (convertAll vs).map fun bs => b :: bs

/-- `vs.map look = ps.map some` says that the posts `vs` hold the actions and flags `ps`, place by place. -/
theorem convertAll_of_looks {vs : List Val} {ps : List Shown} (h : vs.map look = ps.map some) :
    convertAll base vs = some ((vs.zip ps).map (carry base)) := by
  induction vs generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons p ps => simp at h
  | cons v vs ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      have h' : look v :: vs.map look = some p :: ps.map some := h
      have h1 := (List.cons.inj h').1
      have h2 := (List.cons.inj h').2
      show (convert base v).bind (fun b => (convertAll base vs).map fun bs => b :: bs) = _
      rw [convert_of_look base h1, ih h2]
      rfl

theorem convertAll_refuses {vs : List Val} {v : Val} (hv : v ∈ vs) (h : convert base v = none) : convertAll base vs = none := by
  induction vs with
  | nil => cases hv
  | cons w vs ih =>
    show (convert base w).bind (fun b => (convertAll base vs).map fun bs => b :: bs) = none
    rcases List.mem_cons.mp hv with e | m
    · rw [← e, h]
      rfl
    · rw [ih m]
      cases convert base w <;> rfl

/-! ## The conversion of `checks/FilterMissingRust.py` -/

/-- The text of `toBridge` in that check, with its two readers as arguments. There they look up `reprStr v` in a table of printed values. `reprStr` for this type is a partial
function, which Lean cannot unfold in a proof. So what the readers do is a premise of `checker_agrees`, and `checks/VisibilityTransfer.py` evaluates it. -/
def checkerForm (act : Val → Option (Option Act)) (flag : Val → Option (Option Bool)) : Val → Option (Bridge.Cand F)
  | .struct n fs => do
    let a ← act (← fs.lookup "visibility_action")
    let d ← flag (← fs.lookup "drop_ancillary_posts")
    some { base (.struct n fs) with visibility_action := a.map actV, drop_ancillary_posts := d }
  | _ => none

theorem lookup_assoc (k : String) (fs : List (String × Val)) : fs.lookup k = TimelineProof.assoc k fs := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨x, w⟩ := p
    by_cases e : x = k
    · subst e
      simp [TimelineProof.assoc]
    · have b : (k == x) = false := beq_false_of_ne fun h => e h.symm
      rw [List.lookup_cons, b]
      exact ih.trans (ite_eq_right e).symm

/-- **On every post that holds an action and a flag, the check converts as `convert` does**, if its readers know the eight encoded actions and the three encoded flags. -/
theorem checker_agrees (act : Val → Option (Option Act)) (flag : Val → Option (Option Bool)) (ha : ∀ a, act (optAct a) = some a) (hf : ∀ d, flag (optBool d) = some d)
    {v : Val} {a : Option Act} {d : Option Bool} (h : Reads v a d) : checkerForm base act flag v = convert base v := by
  rw [convert_of_look base (look_iff.mpr h)]
  obtain ⟨fs, rfl, k⟩ := h
  show ((fs.lookup "visibility_action").bind fun x => (act x).bind fun a => (fs.lookup "drop_ancillary_posts").bind fun y => (flag y).bind fun d =>
    some (carried base (.struct "PostCandidate" fs) a d)) = _
  rw [lookup_assoc, lookup_assoc, k.action, k.drop]
  show ((act (optAct a)).bind fun a => (flag (optBool d)).bind fun d => some (carried base (.struct "PostCandidate" fs) a d)) = _
  rw [ha, hf]
  rfl
end

end VisibilityTransfer
