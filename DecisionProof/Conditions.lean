import DecisionProof.Leaves

/-!
# Conditions

`run_evaluate`: on a value that `TimelineProof.decodeCond` reads as `c`, the parsed `evaluate` returns
`c.eval` of `Visibility.lean`. `evaluate` and `group` call each other, so the proof is by the size of the
value, and the size bounds the depth of calls.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc put unit enumOf decodeUser decodePost decodeCond decodeConds)
open Visibility (Hydrators Truth Leaf Cond)
set_option autoImplicit false

/-! ### What a value that decodes looks like -/

inductive CondV : Val → Cond → Prop
  | leaf {v l} (h : LeafV v l) : CondV (.ctor "RuleCond::Leaf" [v]) (.leaf l)
  | no {v c} (h : decodeCond v = some c) : CondV (.ctor "RuleCond::Not" [v]) (.no c)
  | named {n v c} (h : decodeCond v = some c) :
      CondV (.ctor "RuleCond::Named" [.struct "NamedCond" [("name", .str n), ("condition", v)]]) c
  | all {vs cs} (h : decodeConds vs = some cs) : CondV (.ctor "RuleCond::All" [.list vs]) (.all cs)
  | any {vs cs} (h : decodeConds vs = some cs) : CondV (.ctor "RuleCond::Any" [.list vs]) (.any cs)

theorem condV {v : Val} {c : Cond} (h : decodeCond v = some c) : CondV v c := by
  unfold decodeCond at h
  split at h
  · next n a =>
    split at h
    · next e =>
      subst e; split at h
      · next p x =>
        split at h
        · next e =>
          subst e; obtain ⟨l, d, rfl⟩ := Option.map_eq_some_iff.1 h; exact .leaf (.user d)
        · split at h
          · next e => subst e; obtain ⟨l, d, rfl⟩ := Option.map_eq_some_iff.1 h; exact .leaf (.post d)
          · cases h
      · cases h
    split at h
    · next e => subst e; obtain ⟨l, d, rfl⟩ := Option.map_eq_some_iff.1 h; exact .no d
    split at h
    · next e => subst e; split at h; · exact .named h
                · cases h
    split at h
    · next e =>
      subst e; split at h
      · obtain ⟨l, d, rfl⟩ := Option.map_eq_some_iff.1 h; exact .all d
      · cases h
    split at h
    · next e =>
      subst e; split at h
      · obtain ⟨l, d, rfl⟩ := Option.map_eq_some_iff.1 h; exact .any d
      · cases h
    · cases h
  · cases h
theorem conds_cons {v : Val} {vs : List Val} {cs : List Cond} (h : decodeConds (v :: vs) = some cs) :
    ∃ c ds, cs = c :: ds ∧ decodeCond v = some c ∧ decodeConds vs = some ds := by
  unfold decodeConds at h
  split at h
  · next c ds a b => cases h; exact ⟨c, ds, rfl, a, b⟩
  · cases h
theorem conds_nil {cs : List Cond} (h : decodeConds [] = some cs) : cs = [] := by
  unfold decodeConds at h; cases h; rfl
theorem asRef_cond {v : Val} {c : Cond} (h : decodeCond v = some c) : asRef v = none := by
  cases condV h <;> rfl

/-! ### `group` -/

/-- The value of `Truth::and` or `Truth::or` as an argument. -/
def fnVal (g : String) : Val := .ctor "fn" [.str g]
def comb (all : Bool) : String := if all then "Truth::and" else "Truth::or"
def unitOf (all : Bool) : Truth := if all then .yes else .no
/-- `Cond.evalAll` and `Cond.evalAny` as one loop. -/
def groupOf (t : Leaf → Truth) (all : Bool) (acc : Truth) (cs : List Cond) : Truth :=
  if all then Cond.evalAll t acc cs else Cond.evalAny t acc cs

/-- What is used of the calls one level down. -/
def Evals (W : World) (n : Nat) (cv : Val) (t : Leaf → Truth) (v : Val) (c : Cond) : Prop :=
  call W n "evaluate" [v, cv] = .ok (truthVal (c.eval t)) []

def groupBody : Rs := match Src.group with
  | .fn _ _ _ (.blk (.cons _ (.cons (.forE _ _ b) _))) => b
  | _ => .nil

def groupEnv (q : Req) (b : Bool) (f : Hydrators) (vs : List Val) (all : Bool) (acc : Truth) : Env :=
  [("truth", truthVal acc), ("combine", fnVal (comb all)), ("absorbing", truthVal (unitOf !all)),
   ("identity", truthVal (unitOf all)), ("context", q.ctx b f), ("children", .list vs)]

end DecisionProof
