import BlenderProof.Eval

/-! Rules to run a text on unknown values: one equation for each form, on a given stack. `simp` applies them from the outside in, so it only
runs what is reached. -/
namespace BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} (T : Texts) (R : Reads X) (ev : Rs → M X (Val X)) (s : St X) (f : Frame X)

section
variable {α β : Type}
theorem run_bind (m : M X α) (g : α → M X β) : (m >>= g) s = match m s with
  | .ok a s => g a s | .ret v s => .ret v s | .brk s => .brk s | .cont s => .cont s | .no w => .no w := rfl
theorem run_pure (a : α) : (pure a : M X α) s = .ok a s := rfl
theorem run_fails (w : Why) : (fails w : M X α) s = .no w := rfl
theorem run_lift (r : Res α) : (lift r : M X α) s = match r with | .ok a => .ok a s | .error w => .no w := by cases r <;> rfl
theorem run_ite (c : Prop) [Decidable c] (a b : M X α) : (if c then a else b) s = if c then a s else b s := by split <;> rfl
theorem run_block (m : M X α) : inBlock m s = match m s with
  | .ok a t => .ok a (trim (depth s) t) | .ret v t => .ret v (trim (depth s) t) | .brk t => .brk (trim (depth s) t) | .cont t => .cont (trim (depth s) t)
  | .no w => .no w := rfl
end
theorem run_push (b : List (String × Val X)) : push b (f :: s) = .ok () ({ f with env := b ++ f.env } :: s) := rfl
theorem run_variable (x : String) : variable? x (f :: s) = .ok ((find x f.env).map fun p => (⟨s.length, p.1, []⟩, p.2.owns, p.2.borrow)) (f :: s) := rfl
theorem run_here : here (f :: s) = .ok (f.type, f.file) (f :: s) := rfl
theorem run_frame (m : M X (Val X)) : inFrame f m s = match m (f :: s) with
  | .ok v t | .ret v t => .ok v t.tail | .brk _ | .cont _ => .no .stuck | .no w => .no w := rfl
theorem run_take (r : Ref) : takeAt r s = match inStack r (fun v => .ok (v, .moved)) s with | .ok (v, s) => .ok v s | .error w => .no w := rfl
theorem run_put (r : Ref) (w : Val X) : putAt r w s = match inStack r (fun _ => .ok ((), w)) s with | .ok (_, s) => .ok () s | .error w => .no w := rfl
theorem run_lookAt (r : Ref) : lookAt r s = match inStack r (fun v => .ok (v.borrow, v)) s with | .ok (v, _) => .ok v s | .error w => .no w := rfl
theorem run_early (v : Val X) : early v s = .ret v s := rfl
theorem run_truth (b : Bool) : truth (.bool b) s = .ok b s := rfl

theorem run_eval (n e) : eval T R (n+1) e s = step T R (eval T R n) e s := rfl

theorem run_text (type file name : String) (ps r b vs) : runText ev type file (.fn name ps r b) vs s = match params ps vs with
    | .some env => inFrame ⟨env, type, file⟩ (ev b) s
    | .none => .no .stuck := by cases h : params ps vs <;> simp only [runText, h] <;> rfl

theorem run_call (g vs) : callFn T R ev g vs (f :: s) = match T.function f.file (named f.type g) with
  | .some (file, text) => runText ev (typeIn (named f.type g)) file text vs (f :: s)
  | .none => lift (libraryFunction R (named f.type g) vs) (f :: s) := by
  show (match T.function f.file (named f.type g) with | .some (file, text) => _ | .none => _ : M X (Val X)) (f :: s) = _
  cases T.function f.file (named f.type g) <;> rfl

/-! ## Statements -/
theorem run_seq0 : seq ev .nil s = .ok .unit s := rfl
theorem run_seq1 (e) : seq ev (.cons e .nil) s = ev e s := rfl
theorem run_seq (e a b) : seq ev (.cons e (.cons a b)) s = (do let _ ← ev e; seq ev (.cons a b) : M X (Val X)) s := rfl
theorem run_args0 : args ev .nil s = .ok [] s := rfl
theorem run_args (e r) : args ev (.cons e r) s = (do let v ← ev e; let vs ← args ev r; pure (v :: vs) : M X (List (Val X))) s := rfl
theorem run_inits0 : inits ev .nil s = .ok [] s := rfl
theorem run_inits (g e r) : inits ev (.cons (.init g e) r) s = (do let v ← ev e; let vs ← inits ev r; pure ((g, v) :: vs) : M X (List (String × Val X))) s := rfl

/-! ## Expressions -/
theorem run_blk (e) : step T R ev (.blk e) s = inBlock (seq ev e) s := rfl
theorem run_let (p t e b) : step T R ev (.letS p t e b) s = if e = .nil then (do push [(nameOf p, .moved)]; pure .unit : M X (Val X)) s else (do
    let v ← ev e
    match ← lift (bindPat p v) with
    | .some b => do push b; pure .unit
    | .none => do let _ ← ev b; stuck : M X (Val X)) s := run_ite ..
theorem run_semi (e) : step T R ev (.semi e) s = (do let _ ← ev e; pure .unit : M X (Val X)) s := rfl
theorem run_var (x) : step T R ev (.var x) s = (do
    match ← variable? x with
    | .some (r, true, _) => takeAt r
    | .some (_, false, v) => pure v
    | .none => pure (.tag x) : M X (Val X)) s := rfl
theorem run_path (p) : step T R ev (.path p) (f :: s) = if p = "None" then .ok .none (f :: s) else if p = "u64::MAX" then .ok (.int 18446744073709551615 false) (f :: s)
    else match T.constant p with
    | .some (.const _ (.ty t _) e) => (do let v ← ev e; if t = "i32" ∨ t = "i64" then lift (castTo R t v) else pure v : M X (Val X)) (f :: s)
    | .some (.const _ _ e) => ev e (f :: s)
    | .some _ => .no .stuck
    | .none => .ok (.tag (named f.type p)) (f :: s) := by
  show (constant T R ev p) (f :: s) = _
  unfold constant
  rw [run_bind, run_here]
  dsimp only
  rw [run_ite, run_ite]
  repeat' split
  all_goals first | rfl | simp_all <;> rfl
theorem run_int (n t) : step T R ev (.int n t) s = .ok (.int n (t = "i32" ∨ t = "i64")) s := rfl
theorem run_bool (b) : step T R ev (.bool b) s = .ok (.bool b) s := rfl
theorem run_tup (es) : step T R ev (.tup es) s = (do let vs ← args ev es; pure (if vs.isEmpty then .unit else .tup vs) : M X (Val X)) s := rfl
theorem run_cast (e t) : step T R ev (.cast e (.ty t .nil)) s = (do let v ← ev e; lift (castTo R t v) : M X (Val X)) s := rfl
theorem run_bin (op a b) : step T R ev (.bin op a b) s = (do let v ← ev a; let w ← ev b; lift (binary R op v w) : M X (Val X)) s := rfl
theorem run_con (p as) : step T R ev (.call (.path p) as) s = (do
    let vs ← args ev as
    if p = "Some" then match vs with | [v] => pure (.some v) | _ => stuck else pure (.con p vs) : M X (Val X)) s := rfl
theorem run_struct (n fs) : step T R ev (.struct n fs .nil) (f :: s) = if named f.type n = "ScoredPost" then .no .forged else
    (do let vs ← inits ev fs; pure (.struct (named f.type n) vs) : M X (Val X)) (f :: s) := by
  show (if named f.type n = "ScoredPost" then fails .forged else (do
      let vs ← inits ev fs
      if Rs.nil = Rs.nil then pure (.struct (named f.type n) vs) else (do let w ← ev .nil; pure (.struct (named f.type n) (vs ++ others vs w))) : M X (Val X))) (f :: s) = _
  rw [run_ite]; rfl
theorem run_ret (e) : step T R ev (.ret e) s = (do let v ← ev e; early v : M X (Val X)) s := rfl
theorem run_if (c t e) : step T R ev (.ite c t e) s = inBlock (do if ← truth (← ev c) then ev t else ev e : M X (Val X)) s := rfl
theorem run_match (e as) : step T R ev (.mtch e as) s = (do let v ← ev e; arms ev as v : M X (Val X)) s := rfl
theorem run_field (e g) : step T R ev (.field e g) s = (do let v ← ev e; through R g v : M X (Val X)) s := rfl
theorem run_addrMut (e) : step T R ev (.addrMut e) s = (do let r ← pointer ev e; pure (.ref r) : M X (Val X)) s := rfl
theorem run_assign (p e) : step T R ev (.assign p e) s = (do let v ← ev e; let r ← place ev p; putAt r v; pure .unit : M X (Val X)) s := rfl
theorem run_for (p e b) : step T R ev (.forE p e b) s = (do
    let v ← ev e
    match items v with
    | .some l => loop (fun v => do bindTo p v; let _ ← ev b; pure ()) l
    | .none => stuck : M X (Val X)) s := rfl
theorem run_function (g as) (h : (g = "while") = False) (h' : (g = "..=") = False) : step T R ev (.call (.var g) as) s = (do
      let known ← variable? g
      let vs ← args ev as
      match known with
      | .some (_, _, .ref r) => do let g ← lookAt r; applyTo T R ev g vs
      | .some (_, _, g) => applyTo T R ev g vs
      | .none => callFn T R ev g vs : M X (Val X)) s := by
  have h : g ≠ "while" := by simpa using h
  have h' : g ≠ "..=" := by simpa using h'
  show (if g = "while" then _ else _ : M X (Val X)) s = _
  rw [ite_eq_right h, ite_eq_right h']; rfl

theorem run_bindTo (p) (v : Val X) : bindTo p v s = (do match ← lift (bindPat p v) with | .some b => push b | .none => stuck : M X Unit) s := rfl
theorem run_not (e) : step T R ev (.not e) s = (do let b ← truth (← ev e); pure (.bool !b) : M X (Val X)) s := rfl

/-! ## Methods and places -/
theorem run_method (e m t as) : step T R ev (.mcall e m t as) s = callMethod T R ev e m as s := rfl
/-- A method that writes. -/
theorem run_write (e m t as) (h : isWrite m (argCount as) = true) (h' : (m = "extend" ∧ e = .field (.var "query") "ad_drops") = False) (h1 : (m = "iter_mut") = False)
    (h2 : (m = "get_mut") = False) : step T R ev (.mcall e m t as) s = (do
    let r ← pointer ev e
    let vs ← args ev as
    let v ← takeAt r
    let p ← lift (write m v vs)
    putAt r p.2
    pure p.1 : M X (Val X)) s := by
  rw [run_method]; unfold callMethod
  simp only [h, h', h1, h2, ite_true, ite_false]
/-- One that writes nothing. -/
theorem run_read (e m t as) (h : isWrite m (argCount as) = false) (h' : writesWith m = false) (h0 : (m = "extend") = False) (h1 : (m = "iter_mut") = False)
    (h2 : (m = "get_mut") = False) : step T R ev (.mcall e m t as) s = if isPlace e = true ∨ e = .path "METRICS" then (do
      let v ← look R ev e
      match T.method (typeOf v) m with
      | .some (file, text) => callText ev e as v file text
      | .none => callOn T R ev e m as : M X (Val X)) s else callOn T R ev e m as s := by
  rw [run_method]; unfold callMethod
  simp only [h, h', h0, h1, h2, ite_false, false_and, Bool.false_eq_true]
  exact run_ite ..
theorem run_callOn (e m as) (h : takesFn m = false) : callOn T R ev e m as s = (((if looks m then look R ev e else ev e) >>= fun v => do
  let vs ← args ev as
  match T.method (typeOf v) m with
    | .some (file, text) => runText ev (typeOf v) file text (v :: vs)
    | .none => lift (method R m v vs)) : M X (Val X)) s := by
  unfold callOn receiver; simp only [h, Bool.false_eq_true, ite_false]; rfl
theorem run_look_var (x) : look R ev (.var x) s = (do
    match ← variable? x with
    | .some (_, _, .ref r) => lookAt r
    | .some (_, _, v) => pure v
    | .none => do let v ← ev (.var x); pure v.borrow : M X (Val X)) s := rfl
theorem run_pointer (e) : pointer ev e s = if isPlace e then place ev e s else (do
    let v ← ev e
    push [("&mut", v)]
    match ← variable? "&mut" with
    | .some (r, _, _) => pure r
    | .none => stuck : M X Ref) s := run_ite ..
theorem run_place_var (x) : place ev (.var x) s = (do
    match ← variable? x with
    | .some (_, _, .ref r) => pure r
    | .some (r, _, _) => pure r
    | .none => stuck : M X Ref) s := rfl

end BlenderProof
