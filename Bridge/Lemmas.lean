import Bridge.Semantics

/-! Symbolic execution lemmas for `eval`, and the meaning of each iterator
combinator when its closure computes a Lean function. -/
namespace Bridge
variable {F : Type}

@[simp] theorem bind_ok {α β} (a : α) (s : Env F) (f : α → Env F → Res F β) :
    (Res.ok a s).bind f = f a s := rfl
@[simp] theorem bind_ret {α β} (v : Val F) (s : Env F) (f : α → Env F → Res F β) :
    (Res.ret v s : Res F α).bind f = .ret v s := rfl
@[simp] theorem bind_panic {α β} (f : α → Env F → Res F β) :
    (Res.panic : Res F α).bind f = .panic := rfl
@[simp] theorem bind_brk {α β} (s : Env F) (f : α → Env F → Res F β) :
    (Res.brk s : Res F α).bind f = .brk s := rfl
@[simp] theorem bind_cont {α β} (s : Env F) (f : α → Env F → Res F β) :
    (Res.cont s : Res F α).bind f = .cont s := rfl

theorem popTo_append (bs s : Env F) : popTo s.length (bs ++ s) = s := by
  simp [popTo]
@[simp] theorem popTo_self (s : Env F) : popTo s.length s = s := by simp [popTo]
@[simp] theorem popTo_cons (b : String × Val F) (s : Env F) :
    popTo s.length (b :: s) = s := popTo_append [b] s
@[simp] theorem popTo_zero (s : Env F) : popTo 0 s = [] := by simp [popTo]

/-- The part of `s` above height `n` goes, with both lengths known. -/
theorem popTo_drop (n : Nat) (s : Env F) : popTo n s = s.drop (s.length - n) := rfl

theorem splitF_eq {α} (f : Fun F) (e : α → Val F) (p : α → Bool) (s : Env F) (xs : List α)
    (h : ∀ x ∈ xs, f [e x] s = .ok (.bool (p x)) s) :
    splitF f (xs.map e) s = .ok ((xs.filter p).map e, (xs.filter fun x => !p x).map e) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, splitF, h x (by simp), bind_ok, asBool,
      ih fun y hy => h y (by simp [hy])]
    cases hp : p x <;> simp [hp]

theorem mapF_eq {α β} (f : Fun F) (e : α → Val F) (g : α → β) (d : β → Val F) (s : Env F)
    (xs : List α) (h : ∀ x ∈ xs, f [e x] s = .ok (d (g x)) s) :
    mapF f (xs.map e) s = .ok ((xs.map g).map d) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [mapF, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem anyF_eq {α} (f : Fun F) (e : α → Val F) (p : α → Bool) (s : Env F) (xs : List α)
    (h : ∀ x ∈ xs, f [e x] s = .ok (.bool (p x)) s) :
    anyF f (xs.map e) s = .ok (.bool (xs.any p)) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, anyF, h x (by simp), bind_ok, asBool,
      ih fun y hy => h y (by simp [hy]), List.any_cons]
    cases p x <;> simp

theorem allF_eq {α} (f : Fun F) (e : α → Val F) (p : α → Bool) (s : Env F) (xs : List α)
    (h : ∀ x ∈ xs, f [e x] s = .ok (.bool (p x)) s) :
    allF f (xs.map e) s = .ok (.bool (xs.all p)) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, allF, h x (by simp), bind_ok, asBool,
      ih fun y hy => h y (by simp [hy]), List.all_cons]
    cases p x <;> simp

theorem findF_eq {α} (f : Fun F) (e : α → Val F) (p : α → Bool) (s : Env F) (xs : List α)
    (h : ∀ x ∈ xs, f [e x] s = .ok (.bool (p x)) s) :
    findF f (xs.map e) s =
      .ok (match xs.find? p with | .some x => .some (e x) | .none => .none) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, findF, h x (by simp), bind_ok, asBool,
      ih fun y hy => h y (by simp [hy]), List.find?_cons]
    cases p x <;> simp

theorem contains_map {α} [BEq α] [LawfulBEq α] (fm : FloatModel F) (e : α → Val F)
    (h : ∀ a b, eqTrue fm (e a) (e b) = (a == b)) (xs : List α) (k : α) :
    containsV fm (xs.map e) (e k) = xs.contains k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [containsV, List.map_cons, List.any_cons, h] at *
    rw [ih, List.contains_cons, Bool.beq_comm]

/-- Unsigned identifiers. -/
def u64 (n : Nat) : Val F := .int .u64 n
def usz (n : Nat) : Val F := .int .usize n
def optV {α} (e : α → Val F) : Option α → Val F
  | .none => .none
  | .some a => .some (e a)

@[simp] theorem optV_none {α} (e : α → Val F) : optV e .none = .none := rfl
@[simp] theorem optV_some {α} (e : α → Val F) (a : α) : optV e (.some a) = .some (e a) := rfl

theorem eqTrue_int (fm : FloatModel F) (t : IntTy) (a b : Int) :
    eqTrue fm (.int t a) (.int t b) = (a == b) := by
  simp only [eqTrue, valEq, unify, ite_true, Option.map_some]
  by_cases h : a = b <;> simp [h]

theorem eqTrue_u64 (fm : FloatModel F) (a b : Nat) :
    eqTrue fm (u64 a) (u64 b) = (a == b) := by
  rw [u64, u64, eqTrue_int]
  by_cases h : a = b
  · subst h; rw [beq_self_eq_true, beq_self_eq_true]
  · have : (a : Int) ≠ b := by omega
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr this]

@[simp] theorem isRef_u64 (n : Nat) : isRef (u64 n : Val F) = false := rfl
@[simp] theorem isRef_usz (n : Nat) : isRef (usz n : Val F) = false := rfl
@[simp] theorem isRef_optV {α} (e : α → Val F) (a : Option α) : isRef (optV e a) = false := by
  cases a <;> rfl

/-- Lookups among encoded keys with a defined comparison. -/
theorem keysOk_map {α} (fm : FloatModel F) (e : α → Val F)
    (h : ∀ a b, (valEq fm (e a) (e b)).isSome = true) (xs : List α) (k : α) :
    keysOk fm (xs.map e) (e k) = true := by
  simp [keysOk, h]

/-- `g` negates `f` and carries its state inside a larger environment. -/
theorem splitF_not (f g : Fun F) (C : Env F → Env F)
    (xs ks rs : List (Val F)) (s s' : Env F)
    (hg : ∀ v ∈ xs, ∀ st b st', f [v] st = .ok (.bool b) st' →
      g [v] (C st) = .ok (.bool !b) (C st')) (h : splitF f xs s = .ok (ks, rs) s') :
    splitF g xs (C s) = .ok (rs, ks) (C s') := by
  induction xs generalizing s s' ks rs with
  | nil => simp only [splitF, Res.ok.injEq, Prod.mk.injEq] at h ⊢; simp [← h.1.1, ← h.1.2, h.2]
  | cons x xs ih =>
    have ih := fun ks rs s s' => ih ks rs s s' fun v hv => hg v (List.mem_cons_of_mem _ hv)
    have hg := hg x List.mem_cons_self
    simp only [splitF] at h ⊢
    cases hf : f [x] s with
    | ok b st =>
      cases b with
      | bool b =>
        simp only [hf, bind_ok, asBool] at h
        cases hr : splitF f xs st with
        | ok p st' =>
          obtain ⟨l, r⟩ := p
          simp only [hr, bind_ok, Res.ok.injEq] at h
          simp only [hg _ _ _ hf, bind_ok, asBool, ih _ _ _ _ hr]
          cases b <;> simp_all
        | _ => simp [hr, Res.bind] at h
      | _ => simp [hf, asBool, Res.bind] at h
    | _ => simp [hf, Res.bind] at h

/-! Branches without side effects merge, so no case split is needed. -/
@[rust] theorem ite_ok {α} (c : Prop) [Decidable c] (a b : α) (s : Env F) :
    (if c then Res.ok a s else Res.ok b s) = Res.ok (if c then a else b) s := by
  split <;> rfl
@[rust] theorem ite_bool (c : Prop) [Decidable c] (a b : Bool) :
    (if c then Val.bool a else Val.bool b : Val F) = .bool (if c then a else b) := by
  split <;> rfl
@[rust] theorem ite_flt (c : Prop) [Decidable c] (a b : F) :
    (if c then Val.flt a else Val.flt b : Val F) = .flt (if c then a else b) := by
  split <;> rfl

open Lean Meta Simp in
/-- Evaluates `isVariant` on a literal. The proof is `rfl`, checked by the kernel. -/
simproc [rust] reduceIsVariant (isVariant _) := fun e => do
  let .lit (.strVal p) := (← instantiateMVars e.appArg!) | return .continue
  let b := toExpr (isVariant p)
  return .done { expr := b, proof? := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) b }

open Lean Meta Simp in
/-- Evaluates `paramKey` on literals, in the same way. -/
simproc [rust] reduceParamKey (paramKey _ _) := fun e => do
  let .lit (.strVal m) := (← instantiateMVars e.appFn!.appArg!) | return .continue
  let key := match (← instantiateMVars e.appArg!).getAppFnArgs with
    | (``Rs.cons, #[h, t]) => match h.getAppFnArgs, t.isConstOf ``Rs.nil with
      | (``Rs.path, #[.lit (.strVal p)]), true => paramKey m (.cons (.path p) .nil)
      | _, _ => none
    | _ => none
  let b := toExpr key
  return .done { expr := b, proof? := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``String)) b }

attribute [rust] callFn argsOk frame copyOut intTyOf eval stmts args inits arms place find assoc setAssoc
  atLevel setLevel isMutName libMeths libMutMeths libFn vArgs readPl writePl readP writeP
  addProj bindPat bindPats tupName readNames matchIf popTo callClos isPure binop unify valEq eqTrue tupIdx
  catOptions coerce minInt asFlts sumInts  mkStruct fillDefault zeroOf

rust_eqns idxOf varPlace coerceF litArith arithL Res.lazy keyed keyedAt emptySum refOk isRef sumV need orPanic rd rdArg paramName asBool iterOf Bind.seq Res.pop Res.unret arith fieldV
  castV ordV toOrd M.same M.iter M.len M.isEmpty M.isSome M.isNone M.unwrap M.unwrapOr
  M.unwrapOrElse M.isSomeAnd M.isNoneOr M.orElse M.andThen M.mapOr M.map M.filter
  M.filterMap M.any M.all M.findM M.findMap M.position M.partition M.fold M.enumerate M.zip M.chain
  M.take M.first M.contains M.sum M.max M.min M.clamp M.powf M.isFinite M.cmp M.partialCmp
  M.totalCmp M.then_ M.get MM.push MM.insert MM.extend MM.append MM.splitOff MM.next
  MM.entry MM.getMut MM.splitAtMut MM.sortBy MM.extractIf

end Bridge
