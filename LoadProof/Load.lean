import LoadProof.Calls

/-!
**What `UserAdLoad::for_request` answers**, from its text: the default load at the published switches, and for any values of the switches a load that is
written out below, as long as `PageScoreTiers::from_query` finds no page tiers.
-/
namespace LoadProof
open Bridge (Rs)
open ServerProof (Query)
open BlenderProof SlotProof ForYou
variable {X : Type} {R : Reads X}
section
variable {q : Query X} {fs : List (String × Val X)} {a : Asking} (S : Says R q fs a)
include S

/-! ### `for_request` -/

/-- `n as f64 / 100.0` -/
def percent (R : Reads X) (n : Nat) : Nat := R.float "/" true (R.float "of" true n 0) (R.literal 1000 1)
/-- Is one of the two Premium levels. -/
def Asking.premium (a : Asking) : Bool := a.level = some "SubscriptionLevel::Premium" ∨ a.level = some "SubscriptionLevel::PremiumPlus"
/-- No switch for the load has an effect on this request. -/
def Asking.plain (a : Asking) : Bool := !a.byState && decide (a.waits a.topFirst = 0) && decide (100 ≤ a.later)
/-- `base`, before the state of the user is looked at. -/
def Asking.base (R : Reads X) (a : Asking) : Load :=
  let l : Load := { standard R with seed := a.id, even := a.even, first := a.waits a.topFirst }
  if a.later < 100 then { l with keep := percent R (max a.later 50), protect := !a.bottom, state := some "later_thin" } else l
/-- What the state of the user changes. -/
def Asking.forState (R : Reads X) (a : Asking) (u : Int) : Load :=
  let i := if u < 0 then 2 ^ 64 - 1 else u.toNat
  { a.base R with
    keep := percent R (min (max (a.stateKeep[i]?.getD 100) 50) 100)
    spacing := (a.stateSpacing[i]?.filter (0 < ·)).map (max · 3)
    first := ((a.stateFirst[i]?.map a.waits).filter (0 < ·)).getD (a.base R).first
    state := some (stateName u) }
/-- **The load of a request without page tiers.** -/
def Asking.load (R : Reads X) (a : Asking) : Load :=
  if a.plain || a.premium then standard R
  else if a.byState then match a.state with | none => a.base R | some u => a.forState R u
  else a.base R

set_option maxRecDepth 8000 in
theorem plain_runs (none_ : a.NoTiers) (h : a.plain = true) (n : Nat) (s : St X) :
    runText (eval texts R (n+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] s = .ok (standard R).val s := by
  simp only [Asking.plain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨e, w⟩, l⟩ := h
  have c1 := fun n g s => no_tiers S none_ n g s
  have c2 := fun n g s => first_runs S n g s
  have c3 := fun n g s => later_runs S n g s
  have c4 := fun n g s => enabled_runs S n g s
  have c5 := fun n g s => default_runs (R := R) n g s
  have l' : (100 : Int) ≤ a.later := by omega
  rw [w] at c2; rw [e] at c4
  simp only [Src.forRequest]
  loads [↓c1, ↓c2, ↓c3, ↓c4, ↓c5, l']

omit S in
theorem flt_div (a b : Nat) : binary R "/" (.flt a true) (.flt b true) = .ok (.flt (R.float "/" true a b) true) := rfl
omit S in
theorem small_bool (b : Bool) : ((if b then (.bool false) else (.bool true)) : Val X) = .bool !b := by cases b <;> rfl

/-- The run ends with the load `l`, up to the order of its fields. -/
def Gives (l : Load) (s : St X) : Out X (Val X) → Prop
  | .ok v t => inOrder v = l.val ∧ t = s
  | _ => False

/-- The last steps of `for_request`: struct expressions over `base`. -/
macro "built" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| loads [$ls,*, flt_div, ↓run_struct_on, others, List.filter_cons, List.filter_nil, List.any_cons, List.any_nil, Bool.or_self, standard, Load.val, Gives, inOrder, fieldNames, List.filterMap_cons, List.filterMap_nil, BlenderProof.Src.minKeepPct])

set_option maxRecDepth 8000 in
theorem premium_runs (none_ : a.NoTiers) (h : a.plain = false) (p : a.premium = true) (n : Nat) (s : St X) :
    runText (eval texts R (n+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] s = .ok (standard R).val s := by
  have c1 := fun n g s => no_tiers S none_ n g s
  have c2 := fun n g s => first_runs S n g s
  have c3 := fun n g s => later_runs S n g s
  have c4 := fun n g s => enabled_runs S n g s
  have c5 := fun n g s => default_runs (R := R) n g s
  have lv := S.level
  simp only [Asking.premium, decide_eq_true_eq] at p
  simp only [Asking.plain] at h
  simp only [Src.forRequest]
  cases e : a.byState <;> rw [e] at c4 h <;> by_cases w : a.waits a.topFirst = 0 <;> by_cases l : 100 ≤ a.later <;> first | (simp [w, l] at h; done) | skip
  all_goals
    have w' : ((a.waits a.topFirst : Nat) : Int) = 0 ↔ a.waits a.topFirst = 0 := by omega
    have l' : (100 : Int) ≤ a.later ↔ 100 ≤ a.later := by omega
    rcases p with p | p <;> rw [p] at lv <;> loads [↓c1, ↓c2, ↓c3, ↓c4, ↓c5, lv, w', l', w, l]

/-- Any other level, or none. -/
theorem not_premium (p : a.premium = false) : ∃ v, (R.field (.query q) "subscription_level").borrow = opt v ∧ ∀ w, v = some w → ∃ x, w = .tag x ∧ ("SubscriptionLevel::Premium" = x) = False ∧ ("SubscriptionLevel::PremiumPlus" = x) = False := by
  refine ⟨_, S.level, fun w e => ?_⟩
  simp only [Asking.premium, decide_eq_false_iff_not, not_or] at p
  cases k : a.level with
  | none => rw [k] at e; cases e
  | some x =>
    rw [k] at e p; simp only [Option.some.injEq] at p; injection e with e
    exact ⟨x, e.symm, by simpa using fun h : _ = x => p.1 h.symm, by simpa using fun h : _ = x => p.2 h.symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem base_runs (none_ : a.NoTiers) (h : a.plain = false) (p : a.premium = false) (e : a.byState = false) (n : Nat) (s : St X) :
    Gives (a.base R) s (runText (eval texts R (n+50)) "UserAdLoad" "user_load" Src.forRequest [.query q] s) := by
  have c1 := fun n g s => no_tiers S none_ n g s
  have c2 := fun n g s => first_runs S n g s
  have c3 := fun n g s => later_runs S n g s
  have c4 := fun n g s => enabled_runs S n g s
  have c5 := fun n g s => default_runs (R := R) n g s
  have h1 := S.params; have h2 := S.id; have h3 := S.bottom; have h4 := S.even; have h5 := S.look
  obtain ⟨v, lv, other⟩ := not_premium S p
  unfold asks at h4
  simp only [Asking.plain] at h
  rw [e] at c4 h
  simp only [Src.forRequest]
  have key : (a.waits a.topFirst = 0 ∧ 100 ≤ a.later) = False := by simpa using h
  have w2 : (0 : Int) < ((a.waits a.topFirst : Nat) : Int) ↔ ¬ a.waits a.topFirst = 0 := by omega
  have w1 : ((a.waits a.topFirst : Nat) : Int) = 0 ↔ a.waits a.topFirst = 0 := by omega
  have l1 : (100 : Int) ≤ a.later ↔ 100 ≤ a.later := by omega
  have l2 : (a.later : Int) < 100 ↔ a.later < 100 := by omega
  have m : max (a.later : Int) 50 = (max a.later 50 : Nat) := by omega
  by_cases w : a.waits a.topFirst = 0 <;> by_cases l : a.later < 100 <;> first | (exfalso; have := of_eq_false key; omega) | skip
  all_goals
    have l' : (100 ≤ a.later) = ¬ a.later < 100 := by simp
    cases v with
    | none => built [↓c1, ↓c2, ↓c3, ↓c4, ↓c5, lv, w1, w2, l1, l2, m, w, l, l', h1, h2, h3, h4, h5, Asking.base, percent, not_true, not_false_iff]
    | some v =>
      obtain ⟨x, rfl, p1, p2⟩ := other v rfl
      built [↓c1, ↓c2, ↓c3, ↓c4, ↓c5, lv, p1, p2, w1, w2, l1, l2, m, w, l, l', h1, h2, h3, h4, h5, Asking.base, percent, not_true, not_false_iff]
end
end LoadProof
