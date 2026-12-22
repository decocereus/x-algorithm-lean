import ReplyProof.Model

/-!
Running the evaluator on concrete syntax, by rewriting.
-/
namespace ReplyProof
open Bridge (Rs)
variable {α β : Type}

theorem pure_run (a : α) (s : St) : (pure a : M α) s = .ok a s := rfl
theorem bind_run (m : M α) (f : α → M β) (s : St) : (m >>= f) s = match m s with
  | .ok a s => f a s | .ret v s => .ret v s | .cont s => .cont s | .panic s => .panic s | .never s => .never s | .stuck => .stuck := rfl
theorem stuck_run (s : St) : (stuck : M α) s = .stuck := rfl
theorem lift_run (a : α) (s : St) : lift (some a) s = .ok a s := rfl
theorem push_run (b : Env) (s : St) : push b s = .ok () { s with env := b ++ s.env } := rfl

theorem lookup_here {α β : Type} [DecidableEq α] (a : α) (v : β) (r : List (α × β)) : lookup a ((a, v) :: r) = some v := by simp [lookup]

theorem each_run {f : α → M β} {g : α → β} {s : St} (as : List α) (h : ∀ a ∈ as, f a s = .ok (g a) s) :
    each f as s = .ok (as.map g) s := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [each, bind_run, h a List.mem_cons_self, ih fun b m => h b (List.mem_cons_of_mem _ m), pure_run, List.map_cons]

/-- The value of a list whose elements are the values of `as`. -/
theorem each_map_run {γ : Type} {k : γ → α} {f : α → M β} {g : γ → β} {s : St} (cs : List γ) (h : ∀ c ∈ cs, f (k c) s = .ok (g c) s) :
    each f (cs.map k) s = .ok (cs.map g) s := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, each, bind_run, h a List.mem_cons_self, ih fun b m => h b (List.mem_cons_of_mem _ m), pure_run]

theorem as_ints (ns : List Int) : asInts (ns.map .int) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [asInts, List.map_cons, List.mapM_cons, asInt] at ih ⊢; rw [ih]; rfl

/-! ## The equations of `eval` -/

theorem eval_int (W : World) (n : Nat) (suf : String) : eval W (.int n suf) = pure (.int n) := rfl
theorem eval_bool (W : World) (b : Bool) : eval W (.bool b) = pure (.bool b) := rfl
theorem eval_str (W : World) (s : String) : eval W (.str s) = pure (.str s) := rfl
theorem eval_unit (W : World) : eval W (.tup .nil) = pure .unit := rfl
theorem eval_var (W : World) (x : String) : eval W (.var x) = get x := rfl
theorem eval_path (W : World) (p : String) : eval W (.path p) = (if p = "None" then pure .none else pure ((W.const p).getD (.tag p))) := rfl
theorem eval_addr (W : World) (e : Rs) : eval W (.addr e) = eval W e := rfl
theorem eval_deref (W : World) (e : Rs) : eval W (.deref e) = eval W e := rfl
theorem eval_field (W : World) (e : Rs) (f : String) : eval W (.field e f) = (do
    let v ← eval W e
    if f = "await" then await W v else match v with
      | .struct _ fs => lift (lookup f fs)
      | _ => stuck) := rfl
theorem eval_not (W : World) (e : Rs) : eval W (.not e) = (do let b ← eval W e; let b ← truth b; pure (.bool !b)) := rfl
theorem eval_and (W : World) (a : Rs) (b : Rs) : eval W (.and a b) = (do let v ← eval W a; if ← truth v then eval W b else pure (.bool false)) := rfl
theorem eval_bin (W : World) (a : Rs) (b : Rs) (op : String) : eval W (.bin op a b) = (do let v ← eval W a; let w ← eval W b; lift (binary op v w)) := rfl
theorem eval_cast (W : World) (e : Rs) (t : String) : eval W (.cast e (.ty t .nil)) = (do let v ← eval W e; lift (castTo t v)) := rfl
theorem eval_try (W : World) (e : Rs) : eval W (.tryE e) = (do let v ← eval W e; question v) := rfl
theorem eval_arr (W : World) (es : Rs) : eval W (.arr es) = (do let vs ← args W es; pure (.list vs)) := rfl
theorem eval_struct (W : World) (b : Rs) (fs : Rs) (n : String) : eval W (.struct n fs b) = (do
    let fs ← inits W fs
    match b with
    | .nil => pure (.struct n fs)
    | .call (.var d) .nil => if d = "Default::default" then pure (.struct n fs) else stuck
    | _ => stuck) := rfl
theorem eval_variant (W : World) (as : Rs) (p : String) : eval W (.call (.path p) as) = (do
    match p, ← args W as with
    | "Some", [v] => pure (.some v)
    | "Ok", [v] => pure (.ok v)
    | "Err", [v] => pure (.err v)
    | _, _ => stuck) := rfl
theorem eval_call (W : World) (as : Rs) (f : String) : eval W (.call (.var f) as) = (do let vs ← args W as; lift (function W f vs)) := rfl
theorem eval_method (W : World) (as : Rs) (m : String) (r : Rs) (ty : Rs) : eval W (.mcall r m ty as) = (if changes m then do
      let p ← place W r; let vs ← args W as; changeAt m vs p
    else if m = "values_mut" then do
      match ← place W r with | .var x => pure (.app "values_mut" [.str x]) | _ => stuck
    else do
      let v ← eval W r
      match v, fn W as with
      | .cell, _ => do let vs ← args W as; cellMethod m vs
      | v, .some (ps, body) => higher m v (closure ps body)
      | v, .none => do let vs ← args W as; lift (method W m v vs)) := rfl
theorem eval_let (W : World) (e : Rs) (p : Rs) (ty : Rs) : eval W (.letS p ty e .nil) = (do let v ← eval W e; bindTo p v; pure .unit) := rfl
theorem eval_semi (W : World) (e : Rs) : eval W (.semi e) = (do let _ ← eval W e; pure .unit) := rfl
theorem eval_blk (W : World) (ss : Rs) : eval W (.blk ss) = inBlock (seq W ss) := rfl
theorem eval_iflet (W : World) (e : Rs) (p : Rs) : eval W (.letc p e) = (do
    let v ← eval W e
    match bindPat p v with
    | .some (.some b) => do push b; pure (.bool true)
    | .some .none => pure (.bool false)
    | .none => stuck) := rfl
theorem eval_ite (W : World) (c : Rs) (f : Rs) (t : Rs) : eval W (.ite c t f) = (inBlock do let v ← eval W c; if ← truth v then eval W t else eval W f) := rfl
theorem eval_op (W : World) (e : Rs) (op : String) (x : String) : eval W (.opAssign op (.var x) e) = (do
    let w ← eval W e
    match op, ← get x, w with
    | "+", .int a, .int b => if a + b < two64 then do set x (.int (a + b)); pure .unit else stuck
    | _, _, _ => stuck) := rfl
theorem eval_assign (W : World) (x f : String) (e : Rs) : eval W (.assign (.field (.var x) f) e) = (do
    let w ← eval W e
    match ← get x with | .struct n fs => do set x (.struct n (withField f w fs)); pure .unit | _ => stuck) := rfl
theorem eval_cont (W : World) : eval W (.cont) = goOn := rfl
theorem eval_for (W : World) (body : Rs) (it : Rs) (p : Rs) : eval W (.forE p it body) = (do
    match ← eval W it with
    | .list l => do loop (fun v => do bindTo p v; let _ ← eval W body; pure ()) l; pure .unit
    | .app "values_mut" [.str m] => match p with
      | .var x => do
        match ← get m with
        | .map kvs => do let kvs ← loopValues x (do let _ ← eval W body; pure ()) kvs; set m (.map kvs); pure .unit
        | _ => stuck
      | _ => stuck
    | _ => stuck) := rfl
theorem seq_nil (W : World) : seq W (.nil) = pure .unit := rfl
theorem seq_last (W : World) (e : Rs) : seq W (.cons e .nil) = eval W e := rfl
theorem args_nil (W : World) : args W (.nil) = pure [] := rfl
theorem args_cons (W : World) (e : Rs) (r : Rs) : args W (.cons e r) = (do let v ← eval W e; let vs ← args W r; pure (v :: vs)) := rfl
theorem inits_nil (W : World) : inits W (.nil) = pure [] := rfl
theorem inits_cons (W : World) (e : Rs) (f : String) (r : Rs) : inits W (.cons (.init f e) r) = (do let v ← eval W e; let vs ← inits W r; pure ((f, v) :: vs)) := rfl
theorem fn_clos (W : World) (b : Rs) (ps : Rs) : fn W (.cons (.clos ps b) .nil) = .some (unlist ps, eval W b) := rfl
theorem place_var (W : World) (x : String) : place W (.var x) = pure (.var x) := rfl
theorem place_entry (W : World) (k : Rs) (r : Rs) : place W (.mcall r "entry" .nil (.cons k .nil)) = (do
    match ← place W r, ← eval W k with | .var x, .int k => pure (.entry x k) | _, _ => stuck) := rfl
theorem place_slot (W : World) (r : Rs) : place W (.mcall r "or_default" .nil .nil) = (do
    match ← place W r with | .entry x k => pure (.slot x k) | _ => stuck) := rfl
theorem seq_more (W : World) (e e' r : Rs) : seq W (.cons e (.cons e' r)) = (do let _ ← eval W e; seq W (.cons e' r)) := rfl

section
variable (W : World) (e r : Rs) (x p : String) (n : Nat)
theorem fn_nil : fn W .nil = none := rfl
theorem fn_path : fn W (.cons (.path p) r) = none := rfl
theorem fn_var : fn W (.cons (.var x) r) = none := rfl
theorem fn_int : fn W (.cons (.int n x) r) = none := rfl
theorem fn_addr : fn W (.cons (.addr e) r) = none := rfl
theorem fn_field : fn W (.cons (.field e x) r) = none := rfl
theorem fn_method (a b : Rs) : fn W (.cons (.mcall e x a b) r) = none := rfl
end

/-! The library, method by method. -/

section
variable (W : World) (l l' vs : List Val) (v w : Val) (n k : Int) (s : String) (f : List Val → M Val) (st : St)
theorem m_iter : method W "iter" (.list l) [] = some (.list l) := rfl
theorem m_into_iter : method W "into_iter" (.list l) [] = some (.list l) := rfl
theorem m_to_vec : method W "to_vec" (.list l) [] = some (.list l) := rfl
theorem m_collect : method W "collect" (.list l) [] = some (.list l) := rfl
theorem m_copied : method W "copied" (.list l) [] = some (.list l) := rfl
theorem m_chain : method W "chain" (.list l) [.list l'] = some (.list (l ++ l')) := rfl
theorem m_take : method W "take" (.list l) [.int n] = some (.list (l.take n.toNat)) := rfl
theorem m_len : method W "len" (.list l) [] = some (.int l.length) := rfl
theorem m_contains : method W "contains" (.list l) [.int n] = (asInts l).map fun ns => .bool (ns.contains n) := rfl
theorem m_clone : method W "clone" (.tag s) [] = some (.tag s) := rfl
theorem m_to_string : method W "to_string" (.str s) [] = some (.str s) := rfl
theorem m_max : method W "max" (.int n) [.int k] = some (.int (max n k)) := rfl
theorem m_as_ref : method W "as_ref" (.some v) [] = some (.some v) := rfl
theorem m_as_ref' : method W "as_ref" .none [] = some .none := rfl
theorem m_is_none : method W "is_none" (.some v) [] = some (.bool false) := rfl
theorem m_is_none' : method W "is_none" .none [] = some (.bool true) := rfl
theorem m_unwrap_or : method W "unwrap_or" (.some v) [w] = some v := rfl
theorem m_unwrap_or' : method W "unwrap_or" .none [w] = some w := rfl
theorem m_unwrap_or_default : method W "unwrap_or_default" (.some (.list l)) [] = some (.list l) := rfl
theorem m_unwrap_or_default' : method W "unwrap_or_default" .none [] = some (.list []) := rfl
theorem m_ok : method W "ok" (.ok v) [] = some (.some v) := rfl
theorem m_ok' : method W "ok" (.err v) [] = some .none := rfl
theorem m_into_inner : method W "into_inner" (.app "Response" [v]) [] = some v := rfl
theorem m_param : method W "get" (.tag "params") [.tag s] = W.param s := rfl
theorem m_get (kvs : List (Int × Val)) : method W "get" (.map kvs) [.int k] = some (match lookup k kvs with | some v => .some v | none => .none) := rfl
theorem m_enabled : method W "enabled" (.tag "decider") [.str s] = some (.bool (W.decides s)) := rfl
theorem m_channel : method W "get_random_channel" (.tag "thunder_client") [] = some (if W.channel then .some (.tag "channel") else .none) := rfl
theorem m_capi : method W "get_in_network_posts" (.tag "capi") [v] = some (.app "future" [.tag "capi", v]) := rfl
theorem m_client : method W "get_in_network_posts" (.app "client" vs) [v] = some (.app "future" [.app "client" vs, v]) := rfl

theorem h_map : higher "map" (.some v) f = (do let y ← f [v]; pure (.some y)) := rfl
theorem h_map' : higher "map" .none f = pure .none := rfl
theorem h_maps : higher "map" (.list l) f = (do let ys ← each (fun x => f [x]) l; pure (.list ys)) := rfl
theorem h_filter : higher "filter" (.some v) f =
  (do match ← f [v] with | .bool true => pure (.some v) | .bool false => pure .none | _ => stuck) := rfl
theorem h_filter' : higher "filter" .none f = pure .none := rfl
theorem h_filters : higher "filter" (.list l) f = (do
    let ys ← each (fun x => do match ← f [x] with | .bool true => pure [x] | .bool false => pure [] | _ => stuck) l
    pure (.list ys.flatten)) := rfl
theorem h_filter_map : higher "filter_map" (.list l) f = (do
    let ys ← each (fun x => do match ← f [x] with | .some y => pure [y] | .none => pure [] | _ => stuck) l
    pure (.list ys.flatten)) := rfl
theorem h_and_then : higher "and_then" (.some v) f = f [v] := rfl
theorem h_and_then' : higher "and_then" .none f = pure .none := rfl
theorem h_is_some_and : higher "is_some_and" (.some v) f = f [v] := rfl
theorem h_is_some_and' : higher "is_some_and" .none f = pure (.bool false) := rfl
theorem h_map_err : higher "map_err" (.ok v) f = pure (.ok v) := rfl
theorem h_map_err' : higher "map_err" (.err v) f = (do let e ← f [v]; pure (.err e)) := rfl
theorem h_ok_or_else : higher "ok_or_else" (.some v) f = pure (.ok v) := rfl
theorem h_ok_or_else' : higher "ok_or_else" .none f = (do let e ← f []; pure (.err e)) := rfl

theorem f_map_new : function W "HashMap::new" [] = some (.map []) := rfl
theorem f_vec_new : function W "Vec::new" [] = some (.list []) := rfl
theorem f_with_capacity : function W "Vec::with_capacity" [v] = some (.list []) := rfl
theorem f_try_from : function W "u64::try_from" [.int n] =
  some (if 0 ≤ n ∧ n < two64 then .ok (.int n) else .err (.tag "TryFromIntError")) := rfl
theorem f_quality : function W "quality_factor::apply" [v] = some (W.quality v) := rfl
theorem f_client : function W "InNetworkPostsServiceClient::new" [v] = some (.app "client" [v]) := rfl
theorem f_retrieval : function W "RetrievalSource::from_served_type" [v] = some (.app "RetrievalSource::from_served_type" [v]) := rfl
theorem f_format : function W "format!" l = some (.app "format!" l) := by cases l <;> rfl
theorem f_own : function W "Self::build_reply_author_map" l = W.own "Self::build_reply_author_map" l := rfl

theorem c_push : change "push" (.list l) [v] = some (.list (l ++ [v])) := rfl
theorem c_sort : change "sort_unstable" (.list l) [] = (asInts l).map fun ns => ints (sortInts ns) := rfl
theorem c_dedup : change "dedup" (.list l) [] = (asInts l).map fun ns => ints (dedup ns) := rfl

theorem question_ok : question (.ok v) = pure v := rfl
theorem question_err : question (.err v) st = if st.outer = 0 then .ret (.err v) st else .stuck := rfl
theorem cont_run : goOn st = if st.outer = 0 then .cont st else .stuck := rfl
theorem truth_bool (b : Bool) : truth (.bool b) = pure b := rfl
theorem await_run : await W (.app "future" [v, w]) st = match W.rpc v w with
    | .posts ps =>
      let reply := Val.struct "GetInNetworkPostsResponse" [("posts", .list ps)]
      .ok (.ok (match v with | .app "client" _ => .app "Response" [reply] | _ => reply)) st
    | .refused e => .ok (.err e) st
    | .panics => .panic st
    | .never => .never st := rfl
theorem b_ne : binary "!=" (.int n) (.int k) = some (.bool (n != k)) := rfl
theorem b_ge : binary ">=" (.int n) (.int k) = some (.bool (decide (k ≤ n))) := rfl
theorem b_lt : binary "<" (.int n) (.int k) = some (.bool (decide (n < k))) := rfl
theorem cast_u64 : castTo "u64" (.int n) = some (.int (u64 n)) := rfl
theorem cast_usize : castTo "usize" (.int n) = some (.int (u64 n)) := rfl

theorem cell_get : cellMethod "get" [] st = .ok (match st.cell with | some v => .some v | none => .none) st := rfl
theorem cell_set : cellMethod "set" [v] st = (if st.outer ≠ 0 then .stuck else match st.cell with
    | none => .ok (.ok .unit) { st with cell := some v }
    | some _ => .ok (.err v) st) := rfl
end

/-- A closure with one named parameter. -/
theorem closure_one (x : String) (m : M Val) (v : Val) (s : St) :
    closure [.var x] m [v] s = match m ⟨(x, v) :: s.env, s.env.length, s.cell⟩ with
      | .ok v _ => .ok v s | .panic _ => .panic s | _ => .stuck := rfl

/-- One statement that comes back, and then the others. -/
theorem seq_step {W : World} {e e' r : Rs} {s s' : St} {v : Val} (h : eval W e s = .ok v s') :
    seq W (.cons e (.cons e' r)) s = seq W (.cons e' r) s' := by rw [seq_more, bind_run, h]

/-- Evaluate concrete syntax in a concrete environment. -/
macro "crunch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [eval_int, eval_bool, eval_str, eval_unit, eval_var, eval_path, eval_addr, eval_deref, eval_field, eval_not, eval_and, eval_bin, eval_cast, eval_try, eval_arr, eval_struct, eval_variant, eval_call, eval_method, eval_let, eval_semi, eval_blk, eval_iflet, eval_ite, eval_op, eval_assign, eval_cont, eval_for, seq_nil, seq_last, args_nil, args_cons, inits_nil, inits_cons, fn_clos, place_var, place_entry, place_slot, seq_more,
    fn_nil, fn_path, fn_var, fn_int, fn_addr, fn_field, fn_method, m_iter, m_into_iter, m_to_vec, m_collect, m_copied, m_chain, m_take, m_len,
    m_contains, m_clone, m_to_string, m_max, m_as_ref, m_as_ref', m_is_none, m_is_none', m_unwrap_or, m_unwrap_or', m_unwrap_or_default,
    m_unwrap_or_default', m_ok, m_ok', m_into_inner, m_param, m_get, m_enabled, m_channel, m_capi, m_client, h_map, h_map', h_maps, h_filter,
    h_filter', h_filters, h_filter_map, h_and_then, h_and_then', h_is_some_and, h_is_some_and', h_map_err, h_map_err', h_ok_or_else,
    h_ok_or_else', f_map_new, f_vec_new, f_with_capacity, f_try_from, f_quality, f_client, f_retrieval, f_format, f_own, c_push, c_sort,
    c_dedup, cell_get, cell_set,
    unlist, get, set, setIn, lookup, bindTo, bindPat, inBlock, closure, question_ok, question_err, cont_run, truth_bool, await_run, b_ne, b_ge, b_lt, cast_u64, cast_usize, changes, changeAt, asInt,
    pure_run, bind_run, stuck_run, lift_run, push_run,
    List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.mapM_cons, List.mapM_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append,
    List.cons_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.join_some, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
    Int.cast_ofNat_Int, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_add, Nat.zero_le, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, String.reduceEq, decide_true, decide_false, or_false, false_or, or_true, true_or, and_true, true_and, $ls,*])

end ReplyProof
