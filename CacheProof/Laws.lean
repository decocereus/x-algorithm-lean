import CacheProof.Model

/-!
Running the evaluator on concrete syntax, by rewriting.
-/
namespace CacheProof
open Bridge (Rs)
variable {C α β : Type}

theorem pure_run (a : α) (s : St C) : (pure a : M C α) s = .ok a s := rfl
theorem bind_run (m : M C α) (f : α → M C β) (s : St C) : (m >>= f) s = match m s with
  | .ok a s => f a s | .ret v s => .ret v s | .panic s => .panic s | .never s => .never s | .stuck => .stuck := rfl
theorem stuck_run (s : St C) : (stuck : M C α) s = .stuck := rfl
theorem lift_run (a : α) (s : St C) : lift (some a) s = .ok a s := rfl
theorem push_run (b : Env C) (s : St C) : push b s = .ok () { s with env := b ++ s.env } := rfl
theorem delay_run (b : Rs) (s : St C) : delay b s = .ok (.task b s.env) s := rfl
theorem result_ok (v : Val C) : result (.ok v) = .ok v := rfl
theorem result_err (e : String) : result (.error e : Except String (Val C)) = .err (.str e) := rfl
theorem truth_run (b : Bool) (s : St C) : truth (.bool b : Val C) s = .ok b s := rfl
theorem leave_run (v : Val C) (s : St C) : (leave v : M C α) s = if s.outer = 0 then .ret v s else .stuck := rfl

theorem block_run (m : M C α) (s : St C) : inBlock m s = match m s with
  | .ok a t => .ok a { t with env := t.env.drop (t.env.length - s.env.length) }
  | .ret v t => .ret v { t with env := t.env.drop (t.env.length - s.env.length) }
  | .panic t => .panic { t with env := t.env.drop (t.env.length - s.env.length) }
  | .never t => .never { t with env := t.env.drop (t.env.length - s.env.length) }
  | .stuck => .stuck := rfl

def finish : Out C (Val C) → Done C
  | .ok v s | .ret v s => .gave v s.sent
  | .panic s => .panicked s.sent
  | .never s => .never s.sent
  | .stuck => .stuck

theorem finish_ok (v : Val C) (s : St C) : finish (.ok v s) = .gave v s.sent := rfl
theorem finish_ret (v : Val C) (s : St C) : finish (.ret v s) = .gave v s.sent := rfl
theorem finish_never (s : St C) : finish (.never s) = .never s.sent := rfl

/-- A call whose body is a block. -/
theorem run_fn {W : World C} {n : String} {ps t ss : Rs} {vs : List (Val C)} {xs : List String} (h : names ps = some xs) (l : xs.length = vs.length) :
    run W (.fn n ps t (.blk ss)) vs = finish (seq W ss { env := (xs.zip vs).reverse }) := by
  have e : eval W (.blk ss) = inBlock (seq W ss) := rfl
  simp only [run, h, l, ne_eq, not_true_eq_false, ite_false, e, inBlock]
  cases seq W ss { env := (xs.zip vs).reverse } <;> rfl

theorem seq_more (W : World C) (e e' r : Rs) : seq W (.cons e (.cons e' r)) = (do let _ ← eval W e; seq W (.cons e' r)) := by rw [seq]; simp

/-- One statement that comes back, and then the others. -/
theorem seq_step {W : World C} {e e' r : Rs} {s s' : St C} {v : Val C} (h : eval W e s = .ok v s') :
    seq W (.cons e (.cons e' r)) s = seq W (.cons e' r) s' := by rw [seq_more, bind_run, h]

/-- A closure with one named parameter. -/
theorem closure_one (x : String) (m : M C (Val C)) (v : Val C) (s : St C) :
    closure [.var x] m [v] s = match m ⟨(x, v) :: s.env, s.env.length, s.sent⟩ with
      | .ok v t => if t.sent = s.sent then .ok v s else .stuck | .panic _ => .panic s | _ => .stuck := rfl

/-- One with two. -/
theorem closure_two (x y : String) (m : M C (Val C)) (v w : Val C) (s : St C) :
    closure [.var x, .var y] m [v, w] s = match m ⟨(x, v) :: (y, w) :: s.env, s.env.length, s.sent⟩ with
      | .ok v t => if t.sent = s.sent then .ok v s else .stuck | .panic _ => .panic s | _ => .stuck := rfl

/-- One without. -/
theorem closure_none (m : M C (Val C)) (s : St C) :
    closure [] m [] s = match m ⟨s.env, s.env.length, s.sent⟩ with
      | .ok v t => if t.sent = s.sent then .ok v s else .stuck | .panic _ => .panic s | _ => .stuck := rfl

/-- The value of a list whose elements are the values of `as`. -/
theorem each_map_run {γ : Type} {k : γ → α} {f : α → M C β} {g : γ → β} {s : St C} (cs : List γ) (h : ∀ c ∈ cs, f (k c) s = .ok (g c) s) :
    each f (cs.map k) s = .ok (cs.map g) s := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, each, bind_run, h a List.mem_cons_self, ih fun b m => h b (List.mem_cons_of_mem _ m), pure_run]

theorem kept_zip {γ : Type} (k : γ → α) (p : γ → Bool) (cs : List γ) :
    ((((cs.map k).zip (cs.map p)).filter (·.2)).map (·.1)) = (cs.filter p).map k ∧
      ((((cs.map k).zip (cs.map p)).filter (!·.2)).map (·.1)) = (cs.filter (!p ·)).map k := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih => cases h : p c <;> simp [h, ih.1, ih.2]

theorem filter_run {f : List (Val C) → M C (Val C)} {p : C → Bool} {s : St C} (cs : List C) (h : ∀ c ∈ cs, f [.cand c] s = .ok (.bool (p c)) s) :
    higher "filter" (.list (cs.map .cand)) f s = .ok (.list ((cs.filter p).map .cand)) s := by
  have := each_map_run (k := Val.cand) (f := fun x => do truth (← f [x])) (g := p) cs fun c m => by rw [bind_run, h c m]; rfl
  show ((each _ (cs.map Val.cand)) >>= _) s = _
  rw [bind_run, this]
  simp only [pure_run, (kept_zip Val.cand p cs).1]

theorem partition_run {f : List (Val C) → M C (Val C)} {p : C → Bool} {s : St C} (cs : List C) (h : ∀ c ∈ cs, f [.cand c] s = .ok (.bool (p c)) s) :
    higher "partition" (.list (cs.map .cand)) f s = .ok (.pair (.list ((cs.filter p).map .cand)) (.list ((cs.filter (!p ·)).map .cand))) s := by
  have := each_map_run (k := Val.cand) (f := fun x => do truth (← f [x])) (g := p) cs fun c m => by rw [bind_run, h c m]; rfl
  show ((each _ (cs.map Val.cand)) >>= _) s = _
  rw [bind_run, this]
  simp only [pure_run, (kept_zip Val.cand p cs).1, (kept_zip Val.cand p cs).2]

theorem place_run {f : List (Val C) → M C (Val C)} {cmp : C → C → Ordering} {s : St C} (x : C) (cs : List C)
    (h : ∀ y ∈ cs, f [.cand x, .cand y] s = .ok (.ord (cmp x y)) s) : placeM f (.cand x) (cs.map .cand) s = .ok ((place cmp x cs).map .cand) s := by
  induction cs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, placeM, bind_run, h y List.mem_cons_self, place]
    split
    · rw [bind_run, ih fun z m => h z (List.mem_cons_of_mem _ m)]; rfl
    · rfl

theorem place_mem {cmp : α → α → Ordering} {x z : α} {cs : List α} : z ∈ place cmp x cs → z = x ∨ z ∈ cs := by
  induction cs with
  | nil => simp [place]
  | cons y ys ih =>
    unfold place
    split
    · intro m
      rcases List.mem_cons.mp m with rfl | m
      · simp
      · rcases ih m with h | h <;> simp [h]
    · simp

theorem sort_mem {cmp : α → α → Ordering} {z : α} {cs : List α} : z ∈ sortBy cmp cs → z ∈ cs := by
  induction cs with
  | nil => exact id
  | cons x xs ih => exact fun m => (place_mem m).elim (fun h => by simp [h]) fun h => by simp [ih h]

theorem sort_run {f : List (Val C) → M C (Val C)} {cmp : C → C → Ordering} {s : St C} (cs : List C)
    (h : ∀ x ∈ cs, ∀ y ∈ cs, f [.cand x, .cand y] s = .ok (.ord (cmp x y)) s) : sortM f (cs.map .cand) s = .ok ((sortBy cmp cs).map .cand) s := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sortM, bind_run, ih fun a m b n => h a (by simp [m]) b (by simp [n])]
    exact place_run x _ fun y m => h x (by simp) y (by simp [sort_mem m])

theorem as_ints (ns : List Int) : asInts (ns.map (.int : Int → Val C)) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [asInts, List.map_cons, List.mapM_cons] at ih ⊢; rw [ih]; rfl

theorem as_cands (cs : List C) : asCands (cs.map .cand) = some cs := by
  induction cs with
  | nil => rfl
  | cons n ns ih => simp only [asCands, List.map_cons, List.mapM_cons] at ih ⊢; rw [ih]; rfl

/-- The statements of a function. -/
def body : Rs → Rs | .fn _ _ _ (.blk ss) => ss | _ => .nil
def dropS : Nat → Rs → Rs | 0, r => r | n+1, .cons _ r => dropS n r | _, _ => .nil

/-! ## Equations of the evaluator, one for each case -/

section
open XFilters (F64)
theorem e_int (W : World C) (n : Nat) (t : String) : eval W (.int n t) = pure (.int n) := rfl
theorem e_flt (W : World C) (m e : Nat) : eval W (.flt m e) = pure (.num (literal m e)) := rfl
theorem e_bool (W : World C) (b : Bool) : eval W (.bool b) = pure (.bool b) := rfl
theorem e_str (W : World C) (s : String) : eval W (.str s) = pure (.str s) := rfl
theorem e_unit (W : World C) : eval W (.tup .nil) = pure .unit := rfl
theorem e_pair (W : World C) (a b : Rs) : eval W (.tup (.cons a (.cons b .nil))) = (do let v ← eval W a; let w ← eval W b; pure (.pair v w)) := rfl
theorem e_var (W : World C) (x : String) : eval W (.var x) = get x := rfl
theorem e_path (W : World C) (p : String) : eval W (.path p) = pure (if p = "None" then .none else if p = "Ordering::Equal" then .ord .eq else (W.const p).getD (.tag p)) := rfl
theorem e_addr (W : World C) (e : Rs) : eval W (.addr e) = eval W e := rfl
theorem e_field (W : World C) (e : Rs) (f : String) : eval W (.field e f) = (do
  let v ← eval W e
  if f = "await" then await W v else match v with
   | .struct _ fs => lift (lookup f fs)
   | .cand c => lift (W.field c f)
   | _ => stuck) := rfl
theorem e_not (W : World C) (e : Rs) : eval W (.not e) = (do let b ← truth (← eval W e); pure (.bool !b)) := rfl
theorem e_and (W : World C) (a b : Rs) : eval W (.and a b) = (do if ← truth (← eval W a) then eval W b else pure (.bool false)) := rfl
theorem e_or (W : World C) (a b : Rs) : eval W (.or a b) = (do if ← truth (← eval W a) then pure (.bool true) else eval W b) := rfl
theorem e_bin (W : World C) (op : String) (a b : Rs) : eval W (.bin op a b) = (do let v ← eval W a; let w ← eval W b; lift (binary op v w)) := rfl
theorem e_cast (W : World C) (e : Rs) : eval W (.cast e (.ty "u64" .nil)) = (do match ← eval W e with | .int n => pure (.int (u64 n)) | _ => stuck) := rfl
theorem e_try (W : World C) (e : Rs) : eval W (.tryE e) = (do let v ← eval W e; question v) := rfl
theorem e_take (W : World C) (e hi : Rs) : eval W (.index e (.range .nil hi)) = ( do
  match ← eval W e, ← eval W hi with | .bytes b, .int n => if n ≤ b.length then pure (.bytes (b.take n.toNat)) else fun s => .panic s | _, _ => stuck : M C (Val C)) := rfl
theorem e_drop (W : World C) (e : Rs) (n : Nat) (t : String) : eval W (.index e (.range (.int n t) .nil)) = ( do
  match ← eval W e, ← eval W (.int n t) with | .bytes b, .int n => if n ≤ b.length then pure (.bytes (b.drop n.toNat)) else fun s => .panic s | _, _ => stuck : M C (Val C)) := rfl
theorem e_struct (W : World C) (n : String) (fs : Rs) : eval W (.struct n fs (.call (.var "Default::default") .nil)) = ( do let fs ← inits W fs; pure (.struct n fs) : M C (Val C)) := rfl
theorem e_variant (W : World C) (p : String) (as : Rs) : eval W (.call (.path p) as) = ( do
  match p, ← args W as with
  | "Some", [v] => pure (.some v)
  | "Ok", [v] => pure (.ok v)
  | "Err", [v] => pure (.err v)
  | _, _ => stuck : M C (Val C)) := rfl
theorem e_call (W : World C) (f : String) (as : Rs) : eval W (.call (.var f) as) = (  if f = "async block" then delay as
  else if f = "%" then do let _ ← args W as; pure .unit
  else if f = "task::spawn_blocking" then do
   match fn W as with | .some (ps, body) => do let v ← closure ps body []; pure (.blocking v) | .none => stuck
  else do
   let vs ← args W as
   if f = "format!" then match vs with
    | .str p :: vs => fun s => lift ((fill s.env (piecesOf p) vs).map .str) s
    | _ => stuck
   else if f = "tokio::join!" then match vs with | [v, w] => both W v w | _ => stuck
   else lift (function W f vs) : M C (Val C)) := rfl
theorem e_mcall (W : World C) (r : Rs) (m : String) (t as : Rs) : eval W (.mcall r m t as) = (  if alters m then match r with
   | .var x => do let vs ← args W as; let v ← get x; let v ← lift (alter m v vs); set x v; pure .unit
   | _ => stuck
  else if m = "sort_by" then match r, fn W as with
   | .var x, .some (ps, body) => do
    match ← get x with | .list l => do let l ← sortM (closure ps body) l; set x (.list l); pure .unit | _ => stuck
   | _, _ => stuck
  else do
   let v ← eval W r
   if m = "unwrap" then unwrap v else
   match fn W as with
   | .some (ps, body) => higher m v (closure ps body)
   | .none => do let vs ← args W as; lift (method W m v vs) : M C (Val C)) := rfl
theorem e_let (W : World C) (p t e : Rs) : eval W (.letS p t e .nil) = ( do let v ← eval W e; bindTo p v; pure .unit : M C (Val C)) := rfl
theorem e_semi (W : World C) (e : Rs) : eval W (.semi e) = ( do let _ ← eval W e; pure .unit : M C (Val C)) := rfl
theorem e_blk (W : World C) (ss : Rs) : eval W (.blk ss) = ( inBlock (seq W ss) : M C (Val C)) := rfl
theorem e_letc (W : World C) (p e : Rs) : eval W (.letc p e) = ( do
  let v ← eval W e
  match bindPat p v with
  | .some (.some b) => do push b; pure (.bool true)
  | .some .none => pure (.bool false)
  | .none => stuck : M C (Val C)) := rfl
theorem e_ite (W : World C) (c t f : Rs) : eval W (.ite c t f) = ( inBlock do if ← truth (← eval W c) then eval W t else eval W f : M C (Val C)) := rfl
theorem e_mtch (W : World C) (e as : Rs) : eval W (.mtch e as) = ( do let v ← eval W e; arms W v as : M C (Val C)) := rfl
theorem e_ret (W : World C) (e : Rs) : eval W (.ret e) = ( do let v ← eval W e; leave v : M C (Val C)) := rfl
theorem e_assign (W : World C) (x f : String) (e : Rs) : eval W (.assign (.field (.var x) f) e) = ( do
  let v ← eval W e
  match ← get x with | .cand c => do let c ← lift (W.assign c f v); set x (.cand c); pure .unit | _ => stuck : M C (Val C)) := rfl
theorem e_each (W : World C) (x m : String) (body : Rs) : eval W (.forE (.var x) (.addrMut (.var m)) body) = ( do
  match ← get m with
  | .list l => do let l ← change x (fun v => [(x, v)]) (do let _ ← eval W body; pure ()) l; set m (.list l); pure .unit
  | _ => stuck : M C (Val C)) := rfl
theorem e_zip (W : World C) (x y m : String) (e body : Rs) : eval W (.forE (.tup (.cons (.var x) (.cons (.var y) .nil))) (.mcall (.mcall (.var m) "iter_mut" .nil .nil) "zip" .nil (.cons e .nil)) body) = ( do
  match ← eval W e, ← get m with
  | .list r, .list l => do
   let new ← change x (fun (p : Val C × Val C) => [(y, p.2), (x, p.1)]) (do let _ ← eval W body; pure ()) (l.zip r)
   set m (.list (new ++ l.drop r.length)); pure .unit
  | _, _ => stuck : M C (Val C)) := rfl
theorem s_nil (W : World C) : seq W .nil = pure .unit := rfl
theorem s_last (W : World C) (e : Rs) : seq W (.cons e .nil) = eval W e := rfl
theorem s_more (W : World C) (e e' r : Rs) : seq W (.cons e (.cons e' r)) = (do let _ ← eval W e; seq W (.cons e' r)) := rfl
theorem a_nil (W : World C) : args W .nil = pure [] := rfl
theorem a_init (W : World C) (f : String) (e r : Rs) : args W (.cons (.init f e) r) = (do let v ← eval W e; let vs ← args W r; pure (v :: vs)) := rfl
theorem a_var (W : World C) (x : String) (q : Rs) : args W (.cons (.var x) q) = (do let v ← eval W (.var x); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_var (W : World C) (x : String) (q : Rs) : fn W (.cons (.var x) q) = none := rfl
theorem a_addr (W : World C) (e : Rs) (q : Rs) : args W (.cons (.addr e) q) = (do let v ← eval W (.addr e); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_addr (W : World C) (e : Rs) (q : Rs) : fn W (.cons (.addr e) q) = none := rfl
theorem a_path (W : World C) (p : String) (q : Rs) : args W (.cons (.path p) q) = (do let v ← eval W (.path p); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_path (W : World C) (p : String) (q : Rs) : fn W (.cons (.path p) q) = none := rfl
theorem a_int (W : World C) (n : Nat) (t : String) (q : Rs) : args W (.cons (.int n t) q) = (do let v ← eval W (.int n t); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_int (W : World C) (n : Nat) (t : String) (q : Rs) : fn W (.cons (.int n t) q) = none := rfl
theorem a_str (W : World C) (s : String) (q : Rs) : args W (.cons (.str s) q) = (do let v ← eval W (.str s); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_str (W : World C) (s : String) (q : Rs) : fn W (.cons (.str s) q) = none := rfl
theorem a_field (W : World C) (e : Rs) (f : String) (q : Rs) : args W (.cons (.field e f) q) = (do let v ← eval W (.field e f); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_field (W : World C) (e : Rs) (f : String) (q : Rs) : fn W (.cons (.field e f) q) = none := rfl
theorem a_mcall (W : World C) (r : Rs) (m : String) (t as : Rs) (q : Rs) : args W (.cons (.mcall r m t as) q) = (do let v ← eval W (.mcall r m t as); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_mcall (W : World C) (r : Rs) (m : String) (t as : Rs) (q : Rs) : fn W (.cons (.mcall r m t as) q) = none := rfl
theorem a_call (W : World C) (f as : Rs) (q : Rs) : args W (.cons (.call f as) q) = (do let v ← eval W (.call f as); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_call (W : World C) (f as : Rs) (q : Rs) : fn W (.cons (.call f as) q) = none := rfl
theorem a_index (W : World C) (e i : Rs) (q : Rs) : args W (.cons (.index e i) q) = (do let v ← eval W (.index e i); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_index (W : World C) (e i : Rs) (q : Rs) : fn W (.cons (.index e i) q) = none := rfl
theorem a_bin (W : World C) (op : String) (a b : Rs) (q : Rs) : args W (.cons (.bin op a b) q) = (do let v ← eval W (.bin op a b); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_bin (W : World C) (op : String) (a b : Rs) (q : Rs) : fn W (.cons (.bin op a b) q) = none := rfl
theorem a_pair (W : World C) (es : Rs) (q : Rs) : args W (.cons (.tup es) q) = (do let v ← eval W (.tup es); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_pair (W : World C) (es : Rs) (q : Rs) : fn W (.cons (.tup es) q) = none := rfl
theorem a_try (W : World C) (e : Rs) (q : Rs) : args W (.cons (.tryE e) q) = (do let v ← eval W (.tryE e); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_try (W : World C) (e : Rs) (q : Rs) : fn W (.cons (.tryE e) q) = none := rfl
theorem a_struct (W : World C) (n : String) (fs b : Rs) (q : Rs) : args W (.cons (.struct n fs b) q) = (do let v ← eval W (.struct n fs b); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_struct (W : World C) (n : String) (fs b : Rs) (q : Rs) : fn W (.cons (.struct n fs b) q) = none := rfl
theorem a_not (W : World C) (e : Rs) (q : Rs) : args W (.cons (.not e) q) = (do let v ← eval W (.not e); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_not (W : World C) (e : Rs) (q : Rs) : fn W (.cons (.not e) q) = none := rfl
theorem a_and (W : World C) (a b : Rs) (q : Rs) : args W (.cons (.and a b) q) = (do let v ← eval W (.and a b); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_and (W : World C) (a b : Rs) (q : Rs) : fn W (.cons (.and a b) q) = none := rfl
theorem a_or (W : World C) (a b : Rs) (q : Rs) : args W (.cons (.or a b) q) = (do let v ← eval W (.or a b); let vs ← args W q; pure (v :: vs)) := rfl
theorem fn_or (W : World C) (a b : Rs) (q : Rs) : fn W (.cons (.or a b) q) = none := rfl
theorem fn_nil (W : World C) : fn W .nil = none := rfl
theorem fn_clos (W : World C) (ps b : Rs) : fn W (.cons (.clos ps b) .nil) = some (unlist ps, eval W b) := rfl
theorem i_nil (W : World C) : inits W .nil = pure [] := rfl
theorem i_cons (W : World C) (f : String) (e r : Rs) : inits W (.cons (.init f e) r) = (do let v ← eval W e; let vs ← inits W r; pure ((f, v) :: vs)) := rfl
theorem arm_nil (W : World C) (v : Val C) (p b r : Rs) : arms W v (.cons (.arm p (.nil) b) r) = (match bindPat p v with
  | .some (.some bs) => inBlock do push bs; eval W b
  | .some .none => arms W v r
  | .none => stuck : M C (Val C)) := by rcases h : bindPat p v with _ | _ | _ <;> simp only [arms, h]
theorem arm_not (W : World C) (v : Val C) (p b r : Rs) (e : Rs) : arms W v (.cons (.arm p (.not e) b) r) = (match bindPat p v with
  | .some (.some bs) => do
    let yes ← inBlock do push bs; truth (← eval W (.not e))
    if yes then inBlock do push bs; eval W b else arms W v r
  | .some .none => arms W v r
  | .none => stuck : M C (Val C)) := by rcases h : bindPat p v with _ | _ | _ <;> simp only [arms, h]
theorem arm_bin (W : World C) (v : Val C) (p b r : Rs) (op : String) (x y : Rs) : arms W v (.cons (.arm p (.bin op x y) b) r) = (match bindPat p v with
  | .some (.some bs) => do
    let yes ← inBlock do push bs; truth (← eval W (.bin op x y))
    if yes then inBlock do push bs; eval W b else arms W v r
  | .some .none => arms W v r
  | .none => stuck : M C (Val C)) := by rcases h : bindPat p v with _ | _ | _ <;> simp only [arms, h]
theorem f_debug (W : World C) (vs : List (Val C)) : function W "tracing::debug!" vs = some .unit := rfl
theorem f_warn (W : World C) (vs : List (Val C)) : function W "tracing::warn!" vs = some .unit := rfl
theorem f_count (W : World C) (vs : List (Val C)) : function W "record_ranker_vm_rank" vs = some .unit := rfl
theorem f_now (W : World C) : function W "Instant::now" [] = some (.tag "instant") := rfl
theorem f_default (W : World C) : function W "ScoredPostsQuery::default" [] = some (.struct "ScoredPostsQuery" []) := rfl
theorem f_capacity (W : World C) (v : Val C) : function W "Vec::with_capacity" [v] = some (.bytes []) := rfl
theorem f_from_le (W : World C) (b : Bytes) : function W "u64::from_le_bytes" [.bytes b] = some (.int (fromLe b)) := rfl
theorem f_copy (W : World C) (b : Bytes) : function W "Bytes::copy_from_slice" [.bytes b] = some (.bytes b) := rfl
theorem f_scoring (W : World C) (v : Val C) : function W "CarouselScoring::from_query" [v] = some (.tag "scoring") := rfl
theorem f_key (W : World C) (u : Int) (ts : List (Val C)) (a b : Bool) : function W "redis_client::cached_posts_key" [.int u, .list ts, .bool a, .bool b] = (asInts ts).map fun ts => .str (W.key ⟨u.toNat, ts, a, b⟩) := rfl
theorem f_to_vec (W : World C) (cs : List (Val C)) : function W "serde_json::to_vec" [.list cs] = (asCands cs).map fun cs => result ((W.encode cs).map .bytes) := rfl
theorem f_from_slice (W : World C) (b : Bytes) : function W "serde_json::from_slice" [.bytes b] = some (result ((W.decode b).map fun cs => .list (cs.map .cand))) := rfl
theorem f_encode (W : World C) (b : Bytes) (n : Int) : function W "zstd::encode_all" [.bytes b, .int n] = some (result ((W.zip b).map .bytes)) := rfl
theorem f_decode (W : World C) (b : Bytes) : function W "zstd::decode_all" [.bytes b] = some (result ((W.unzip b).map .bytes)) := rfl
theorem f_timeout (W : World C) (n : Int) (c : Cmd) : function W "time::timeout" [.int n, .cmd c] = some (.timed c) := rfl
theorem f_own_get_candidates_to_cache (W : World C) (vs : List (Val C)) : function W "Self::get_candidates_to_cache" vs = W.own "Self::get_candidates_to_cache" vs := rfl
theorem f_own_cached_critic_key (W : World C) (vs : List (Val C)) : function W "cached_critic_key" vs = W.own "cached_critic_key" vs := rfl
theorem f_own_pack_cached_critic_entry (W : World C) (vs : List (Val C)) : function W "pack_cached_critic_entry" vs = W.own "pack_cached_critic_entry" vs := rfl
theorem f_own_unpack_cached_critic_entry (W : World C) (vs : List (Val C)) : function W "unpack_cached_critic_entry" vs = W.own "unpack_cached_critic_entry" vs := rfl
theorem m_iter_1 (W : World C) (l : List (Val C)) : method W "iter" (.list l) [] = .some (.list l) := rfl
theorem m_collect_1 (W : World C) (l : List (Val C)) : method W "collect" (.list l) [] = .some (.list l) := rfl
theorem m_chain_1 (W : World C) (l r : List (Val C)) : method W "chain" (.list l) [.list r] = .some (.list (l ++ r)) := rfl
theorem m_len_1 (W : World C) (l : List (Val C)) : method W "len" (.list l) [] = .some (.int l.length) := rfl
theorem m_count_1 (W : World C) (l : List (Val C)) : method W "count" (.list l) [] = .some (.int l.length) := rfl
theorem m_contains_1 (W : World C) (l : List (Val C)) (n : Int) : method W "contains" (.list l) [.int n] = (asInts l).map fun ns => .bool (ns.contains n) := rfl
theorem m_clone_str (W : World C) (s : String) : method W "clone" (.str s) [] = some (.str s) := rfl
theorem m_clone_bytes (W : World C) (b : Bytes) : method W "clone" (.bytes b) [] = some (.bytes b) := rfl
theorem m_to_string_1 (W : World C) (s : String) : method W "to_string" (.str s) [] = .some (.str s) := rfl
theorem m_as_ref_1 (W : World C) (v : Val C) : method W "as_ref" (.some v) [] = .some (.some v) := rfl
theorem m_as_ref_2 (W : World C) : method W "as_ref" (.none) [] = .some .none := rfl
theorem m_unwrap_or_1 (W : World C) (v w : Val C) : method W "unwrap_or" (.some v) [w] = .some v := rfl
theorem m_unwrap_or_2 (W : World C) (v : Val C) : method W "unwrap_or" (.none) [v] = .some v := rfl
theorem m_ok_1 (W : World C) (v : Val C) : method W "ok" (.ok v) [] = .some (.some v) := rfl
theorem m_ok_2 (W : World C) (v : Val C) : method W "ok" (.err v) [] = .some .none := rfl
theorem m_len_2 (W : World C) (b : Bytes) : method W "len" (.bytes b) [] = .some (.int b.length) := rfl
theorem m_is_empty_1 (W : World C) (b : Bytes) : method W "is_empty" (.bytes b) [] = .some (.bool b.isEmpty) := rfl
theorem m_as_slice_1 (W : World C) (b : Bytes) : method W "as_slice" (.bytes b) [] = .some (.bytes b) := rfl
theorem m_to_le_bytes_1 (W : World C) (n : Int) : method W "to_le_bytes" (.int n) [] = .some (.bytes (toLe n.toNat)) := rfl
theorem m_try_into_1 (W : World C) (b : Bytes) : method W "try_into" (.bytes b) [] = .some (if b.length = 8 then .ok (.bytes b) else .err (.tag "TryFromSliceError")) := rfl
theorem m_partial_cmp_1 (W : World C) (x y : F64) : method W "partial_cmp" (.num x) [.num y] = some (match partialCmp x y with | .some o => .some (.ord o) | .none => .none) := rfl
theorem m_rank_1 (W : World C) (c d : C) : method W "rank" (.tag "scoring") [.cand c, .cand d] = some (.ord (W.rank c d)) := rfl
theorem m_get_1 (W : World C) (s : String) (ps : List (String × Val C)) : method W "get" (.struct "params" ps) [.tag s] = lookup s ps := rfl
theorem m_get_2 (W : World C) (k : String) : method W "get" (.tag "redis") [.str k] = .some (.cmd (.get k)) := rfl
theorem m_set_ex_1 (W : World C) (t : Int) (k : String) (b : Bytes) : method W "set_ex" (.tag "redis") [.str k, .bytes b, .int t] = .some (.cmd (.set k b t)) := rfl
theorem m_del_1 (W : World C) (k : String) : method W "del" (.tag "redis") [.str k] = .some (.cmd (.del k)) := rfl
theorem m_elapsed_1 (W : World C) : method W "elapsed" (.tag "instant") [] = .some (.tag "elapsed") := rfl
theorem m_as_millis_1 (W : World C) : method W "as_millis" (.tag "elapsed") [] = .some (.tag "elapsed") := rfl
theorem m_as_millis_2 (W : World C) (n : Int) : method W "as_millis" (.int n) [] = .some (.int n) := rfl
theorem h_map (v : Val C) (f : List (Val C) → M C (Val C)) : higher "map" (.some v) f = (do let y ← f [v]; pure (.some y)) := rfl
theorem h_map_none (f : List (Val C) → M C (Val C)) : higher "map" (.none) f = pure .none := rfl
theorem h_map_list (l : List (Val C)) (f : List (Val C) → M C (Val C)) : higher "map" (.list l) f = (do let ys ← each (fun x => f [x]) l; pure (.list ys)) := rfl
theorem h_filter (v : Val C) (f : List (Val C) → M C (Val C)) : higher "filter" (.some v) f = (do if ← truth (← f [v]) then pure (.some v) else pure .none) := rfl
theorem h_filter_none (f : List (Val C) → M C (Val C)) : higher "filter" (.none) f = pure .none := rfl
theorem h_find (l : List (Val C)) (f : List (Val C) → M C (Val C)) : higher "find_map" (.list l) f = findMap (fun x => f [x]) l := rfl
theorem h_some_and (v : Val C) (f : List (Val C) → M C (Val C)) : higher "is_some_and" (.some v) f = f [v] := rfl
theorem h_some_and_none (f : List (Val C) → M C (Val C)) : higher "is_some_and" (.none) f = pure (.bool false) := rfl
theorem h_map_err_ok (v : Val C) (f : List (Val C) → M C (Val C)) : higher "map_err" (.ok v) f = pure (.ok v) := rfl
theorem h_map_err (v : Val C) (f : List (Val C) → M C (Val C)) : higher "map_err" (.err v) f = (do let e ← f [v]; pure (.err e)) := rfl
theorem c_truncate (l : List (Val C)) (n : Int) : alter "truncate" (.list l) [.int n] = some (.list (l.take n.toNat)) := rfl
theorem c_extend (l r : List (Val C)) : alter "extend" (.list l) [.list r] = some (.list (l ++ r)) := rfl
theorem c_bytes (l r : Bytes) : alter "extend_from_slice" (.bytes l : Val C) [.bytes r] = some (.bytes (l ++ r)) := rfl
theorem b_eq (a b : Int) : binary "==" (.int a : Val C) (.int b) = some (.bool (decide (a = b))) := rfl
theorem b_ge (a b : Int) : binary ">=" (.int a : Val C) (.int b) = some (.bool (decide (b ≤ a))) := rfl
theorem b_le (a b : Int) : binary "<=" (.int a : Val C) (.int b) = some (.bool (decide (a ≤ b))) := rfl
theorem b_gt (a b : F64) : binary ">" (.num a : Val C) (.num b) = some (.bool (b.lt a)) := rfl
theorem b_add (a b : Int) : binary "+" (.int a : Val C) (.int b) = some (.int (a + b)) := rfl
theorem q_ok (v : Val C) : question (.ok v) = pure v := rfl
theorem q_some (v : Val C) : question (.some v) = pure v := rfl
theorem q_err (v : Val C) : question (.err v) = fun s => if s.outer = 0 then .ret (.err v) s else .stuck := rfl
theorem q_none : question (.none : Val C) = fun s => if s.outer = 0 then .ret .none s else .stuck := rfl
theorem u_some (v : Val C) : unwrap (.some v) = pure v := rfl
theorem w_cmd (W : World C) (c : Cmd) : await W (.cmd c) = (do match ← send W c with | .some v => pure v | .none => fun s => .never s) := rfl
theorem w_timed (W : World C) (c : Cmd) : await W (.timed c) = (do match ← send W c with | .some v => pure (.ok v) | .none => pure (.err (.tag "Elapsed"))) := rfl
theorem w_blocking (W : World C) (v : Val C) : await W (.blocking v) = pure (if W.dies then .err (.str "JoinError") else .ok v) := rfl
theorem w_task (W : World C) (b : Rs) (env : Env C) : await W (.task b env) = W.task b env := rfl
theorem p_var (x : String) (v : Val C) : bindPat (.var x) v = some (some [(x, v)]) := rfl
theorem p_mut (x : String) (v : Val C) : bindPat (.bindMut x) v = some (some [(x, v)]) := rfl
theorem p_wild (v : Val C) : bindPat (.wild) v = some (some []) := rfl
theorem p_unit : bindPat (.tup .nil) (.unit : Val C) = some (some []) := rfl
theorem p_pair (p q : Rs) (v w : Val C) : bindPat (.tup (.cons p (.cons q .nil))) (.pair v w) = (do match ← bindPat p v, ← bindPat q w with | .some a, .some b => pure (.some (b ++ a)) | _, _ => pure .none) := rfl
theorem p_none : bindPat (.path "None") (.none : Val C) = some (some []) := rfl
theorem p_none_some (v : Val C) : bindPat (.path "None") (.some v) = some none := rfl
theorem p_Some (q : Rs) (v : Val C) : bindPat (.call (.path "Some") (.cons q .nil)) (.some v) = bindPat q v := rfl
theorem p_Some_none (q : Rs) : bindPat (.call (.path "Some") (.cons q .nil)) (.none : Val C) = some none := rfl
theorem p_Ok (q : Rs) (v : Val C) : bindPat (.call (.path "Ok") (.cons q .nil)) (.ok v) = bindPat q v := rfl
theorem p_Ok_err (q : Rs) (v : Val C) : bindPat (.call (.path "Ok") (.cons q .nil)) (.err v : Val C) = some none := rfl
theorem p_Err (q : Rs) (v : Val C) : bindPat (.call (.path "Err") (.cons q .nil)) (.err v) = bindPat q v := rfl
theorem p_Err_ok (q : Rs) (v : Val C) : bindPat (.call (.path "Err") (.cons q .nil)) (.ok v : Val C) = some none := rfl
theorem k_MaxPostsToCache : (constants "MaxPostsToCache" : Option (Val C)) = none := rfl
theorem k_VideoCarouselExtraCandidates : (constants "VideoCarouselExtraCandidates" : Option (Val C)) = none := rfl
theorem k_EnableCachedCritic : (constants "EnableCachedCritic" : Option (Val C)) = none := rfl
theorem k_RescoreCachedPostsAlways : (constants "RescoreCachedPostsAlways" : Option (Val C)) = none := rfl
theorem k_ttl : (constants "REDIS_TTL_SECONDS" : Option (Val C)) = some (.int 180) := rfl
theorem k_level : (constants "ZSTD_COMPRESSION_LEVEL" : Option (Val C)) = some (.int 6) := rfl
theorem k_threshold : (constants "MIN_CACHED_POSTS_THRESHOLD" : Option (Val C)) = some (.int 500) := rfl
theorem k_patience : (constants "REDIS_GET_TIMEOUT" : Option (Val C)) = some (.int 300) := rfl
end

set_option maxRecDepth 4000 in
/-- Evaluate concrete syntax in a concrete environment. -/
macro "crunch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [e_int, e_flt, e_bool, e_str, e_unit, e_pair, e_var, e_path, e_addr, e_field, e_not, e_and, e_or, e_bin, e_cast, e_try, e_take, e_drop, e_struct, e_variant, e_call, e_mcall, e_let, e_semi, e_blk, e_letc, e_ite, e_mtch, e_ret, e_assign, e_each, e_zip, s_nil, s_last, a_nil, a_init, a_var, fn_var, a_addr, fn_addr, a_path, fn_path, a_int, fn_int, a_str, fn_str, a_field, fn_field, a_mcall, fn_mcall, a_call, fn_call, a_index, fn_index, a_bin, fn_bin, a_pair, fn_pair, a_try, fn_try, a_struct, fn_struct, a_not, fn_not, a_and, fn_and, a_or, fn_or, fn_nil, fn_clos, i_nil, i_cons, arm_nil, arm_not, arm_bin, f_debug, f_warn, f_count, f_now, f_default, f_capacity, f_from_le, f_copy, f_scoring, f_key, f_to_vec, f_from_slice, f_encode, f_decode, f_timeout, f_own_get_candidates_to_cache, f_own_cached_critic_key, f_own_pack_cached_critic_entry, f_own_unpack_cached_critic_entry, m_iter_1, m_collect_1, m_chain_1, m_len_1, m_count_1, m_contains_1, m_clone_str, m_clone_bytes, m_to_string_1, m_as_ref_1, m_as_ref_2, m_unwrap_or_1, m_unwrap_or_2, m_ok_1, m_ok_2, m_len_2, m_is_empty_1, m_as_slice_1, m_to_le_bytes_1, m_try_into_1, m_partial_cmp_1, m_rank_1, m_get_1, m_get_2, m_set_ex_1, m_del_1, m_elapsed_1, m_as_millis_1, m_as_millis_2, h_map, h_map_none, h_map_list, h_filter, h_filter_none, h_find, h_some_and, h_some_and_none, h_map_err_ok, h_map_err, c_truncate, c_extend, c_bytes, b_eq, b_ge, b_le, b_gt, b_add, q_ok, q_some, q_err, q_none, u_some, w_cmd, w_timed, w_blocking, w_task, p_var, p_mut, p_wild, p_unit, p_pair, p_none, p_none_some, p_Some, p_Some_none, p_Ok, p_Ok_err, p_Err, p_Err_ok, k_MaxPostsToCache, k_VideoCarouselExtraCandidates, k_EnableCachedCritic, k_RescoreCachedPostsAlways, k_ttl, k_level, k_threshold, k_patience,
    s_more, pure_run, bind_run, stuck_run, lift_run, push_run, truth_run, finish_ok, finish_ret, finish_never, result_ok, result_err, delay_run, leave_run, get, set, setIn, lookup, bindTo, block_run, unlist, alters,
    closure_one, closure_two, closure_none,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_length,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_add, Nat.zero_le, Nat.le_refl, Int.cast_ofNat_Int,
    ↓reduceIte, ite_true, ite_false, List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, String.reduceEq, decide_true, decide_false, or_false, or_true, true_or, or_self, $ls,*] $[$loc]?)

end CacheProof
