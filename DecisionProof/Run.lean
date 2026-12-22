import DecisionProof.Attr

/-!
# Running the engine on values that are not fixed

The simp set `de` holds the defining equations of the evaluator, so `simp [de]` runs a parsed body whose
inputs are variables. A call of another function of the program is left as `call W n g vs`, and is
rewritten with the theorem about `g`. Those theorems are in the simp set `runs`.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc put unit enumOf)
open Visibility (Hydrators)
set_option autoImplicit false

/-! ### The program as a table -/

def outsideMuts : List (String × List Nat) :=
  [("rule::validate", []), ("Rule::is_user_only", []), ("interned_name", [0])] ++
  ["RuleGuard::compile", "RuleGuard::rejects_labels",
   "compiled::candidate_facts", "UserLeaf::requirements", "PostLeaf::requirements", "UserLeaf::holds",
   "PostLeaf::holds", "Viewer::user_id", "Folded::default"].map (·, [])
/-- The `&mut` parameters of a function of the program, or `none` if there is no such function. -/
def mutsOf (g : String) : Option (List Nat) :=
  match assoc g table with
  | some (_, f) => some (fnOf {} f).muts
  | none => assoc g outsideMuts

theorem fnOf_muts (G : Ctx) (r : Rs) : (fnOf G r).muts = (fnOf {} r).muts := by cases r <;> rfl

theorem assoc_map {α β} (k : String) (f : α → β) : (l : List (String × α)) →
    assoc k (l.map fun p => (p.1, f p.2)) = (assoc k l).map f
  | [] => rfl
  | (x, v) :: t => by simp only [List.map_cons, assoc, assoc_map k f t]; split <;> rfl

theorem assoc_append {α} (k : String) (b : List (String × α)) : (a : List (String × α)) →
    assoc k (a ++ b) = match assoc k a with | some v => some v | none => assoc k b
  | [] => rfl
  | (x, v) :: t => by simp only [List.cons_append, assoc, assoc_append k b t]; split <;> rfl
theorem outside_muts (W : World) (g : String) :
    (match assoc g (outside W) with | some f => some f | none => assoc g defaultFns).map Fn.muts =
      assoc g outsideMuts := by
  have k := assoc_append g defaultFns (outside W)
  have m := assoc_map g Fn.muts (outside W ++ defaultFns)
  have e : ((outside W ++ defaultFns).map fun p => (p.1, p.2.muts)) = outsideMuts := rfl
  rw [e] at m; rw [m, k]
  cases assoc g (outside W) <;> rfl

/-- A function is its `&mut` parameters and what a call of it does. -/
theorem program_eq (W : World) (n : Nat) (g : String) :
    program W (n+1) g = (mutsOf g).map fun ms => ⟨ms, call W (n+1) g⟩ := by
  have key : (program W (n+1) g).map Fn.muts = mutsOf g := by
    simp only [program, mutsOf]
    cases assoc g table with
    | some e => simp [fnOf_muts]
    | none => exact outside_muts W g
  rw [← key]
  unfold call
  cases e : program W (n+1) g with
  | none => rfl
  | some f => rfl

/-- The body of a parsed function, to be run. -/
theorem call_eq {W : World} {n : Nat} {g self : String} {f : Rs} (vs : List Val)
    (h : assoc g table = some (self, f)) :
    call W (n+1) g vs = (fnOf (ctxOf (program W n) self) f).run vs := by
  simp only [call, program, h]

/-! ### Names -/

def variantOf (self p : String) : Option String := (ctxOf (fun _ => none) self).variant p
def nameOf (self p : String) : String := (ctxOf (fun _ => none) self).name p
theorem variant_eq (F : String → Option Fn) (self p : String) :
    (ctxOf F self).variant p = variantOf self p := rfl
theorem name_eq (F : String → Option Fn) (self p : String) : (ctxOf F self).name p = nameOf self p := rfl
theorem fns_eq (F : String → Option Fn) (self g : String) : (ctxOf F self).fns g = F g := rfl

def leafCond (l : String) : Val := .ctor "RuleCond::Leaf" [.ctor "Predicate::User" [.ctor l []]]
def nonAuthors : Val := .ctor "RuleCond::Not" [leafCond "UserLeaf::ViewerIsAuthor"]
def nonFollowers : Val := .ctor "RuleCond::All" [.list [.ctor "RuleCond::Not" [leafCond "UserLeaf::ViewerIsAuthor"],
  .ctor "RuleCond::Not" [leafCond "UserLeaf::ViewerFollowsAuthor"]]]
/-- `NON_AUTHORS` and `NON_FOLLOWERS` as their parsed text evaluates. -/
theorem consts_eq (F : String → Option Fn) (self : String) : (ctxOf F self).consts =
    [("NON_AUTHORS", nonAuthors), ("NON_FOLLOWERS", nonFollowers), ("MUST_HAVE", hyd Visibility.MUST_HAVE)] := by
  have : audienceConsts = [("NON_AUTHORS", nonAuthors), ("NON_FOLLOWERS", nonFollowers)] := by rfl
  simp only [ctxOf, this, baseConsts, List.cons_append, List.nil_append]

simproc variantOf_lit (variantOf _ _) := groundStep
simproc nameOf_lit (nameOf _ _) := groundStep
simproc mutsOf_lit (mutsOf _) := groundStep
simproc enumOf_lit (enumOf _) := groundStep
simproc prelude_lit (prelude _) := groundStep
simproc index_lit (index _) := groundStep
simproc mutating_lit (mutating.contains _) := groundStep
simproc writers_lit (writers.contains _) := groundStep

attribute [de] program_eq variant_eq name_eq fns_eq consts_eq variantOf_lit nameOf_lit mutsOf_lit enumOf_lit
  prelude_lit index_lit mutating_lit writers_lit
de_eqns Res.bind Res.pop need assoc put beq beqs beqf ref asRef project getAt setAt place readAt writeAt lent
  nth passed writeBack invoke Match.seq agree bindPat bindPats bindFields bindVal optVal typeOf enumFrom
  readMeth writeMeth lib binary enclose Out.bind Out.res mapVals anyVal findVal closMeth keyed loop round collect
  asBool bool? stored withBase eval args inits stmts frame mutParams lasts finishCall fnOf
attribute [de] Option.map_some Option.map_none Option.bind_some Option.bind_none Option.getD_some Option.getD_none
  Option.isSome_some Option.isSome_none Option.isNone_some Option.isNone_none
attribute [de] ite_true ite_false reduceIte Bool.true_eq_false Bool.false_eq_true Bool.not_true
  Bool.not_false List.any_cons List.any_nil List.all_cons List.all_nil List.map_cons List.map_nil List.map_map
  List.length_cons List.length_nil List.append_nil List.nil_append List.cons_append List.append_assoc
  List.drop_zero List.drop_succ_cons Nat.sub_self Nat.zero_add Nat.add_sub_cancel List.getElem?_cons_zero
  List.getElem?_cons_succ List.getElem?_nil List.set_cons_zero List.set_cons_succ Bool.and_true Bool.true_and
  Bool.and_false Bool.false_and Bool.or_false Bool.false_or Bool.or_true Bool.true_or and_true true_and
  or_true true_or false_or or_false and_false false_and not_true not_false_eq_true beq_self_eq_true
  List.contains_cons List.contains_nil List.isEmpty_cons List.isEmpty_nil Function.comp ne_eq reduceCtorEq
  List.getLast?_nil List.any_append eq_self List.cons.injEq String.reduceEq String.reduceAppend String.reduceBEq
  Nat.reduceSub Nat.reduceAdd Nat.reduceBEq Nat.reduceEqDiff Nat.succ_eq_add_one Nat.add_eq_zero_iff and_self
  or_self

@[de] theorem arms_cons (G : Ctx) (p b t : Rs) (v : Val) (s : Env) :
    arms G (.cons (.arm p .nil b) t) v s = match bindVal G s p v with
      | some (some bs) => Res.pop s.length (eval G b (bs ++ s))
      | some none => arms G t v s
      | none => .stuck := by
  rcases h : bindVal G s p v with _ | _ | _ <;> simp only [arms, h]
attribute [de] Bridge.Rs.mcall.injEq Bridge.Rs.clos.injEq Bridge.Rs.cons.injEq Bridge.Rs.init.injEq
  Bridge.Rs.path.injEq Bridge.Rs.str.injEq Bridge.Rs.var.injEq false_implies implies_true forall_eq forall_const
  imp_false Val.ctor.injEq Val.list.injEq

@[de] theorem binary_beq (a b : Val) : binary "==" a b = some (.bool (beq a b)) := by unfold binary; rfl
@[de] theorem binary_bne (a b : Val) : binary "!=" a b = some (.bool !(beq a b)) := by unfold binary; rfl

/-! ### Words -/

theorem word_or (a b : BitVec 64) : Val.nat (a.toNat ||| b.toNat) = word (a ||| b) := by simp
theorem word_and (a b : BitVec 64) : Val.nat (a.toNat &&& b.toNat) = word (a &&& b) := by simp
theorem word_xor (a b : BitVec 64) : Val.nat (a.toNat ^^^ b.toNat) = word (a ^^^ b) := by simp
theorem word_zero (a : BitVec 64) : beq (.nat a.toNat) (.nat 0) = decide (a = 0) := by
  simp only [beq]
  by_cases h : a = 0
  · simp [h]
  · have : a.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [decide_eq_false h]; simpa using this

end DecisionProof
