import OuterFilterProof.Model

/-!
Running the evaluator on concrete syntax, by rewriting.
-/
namespace OuterFilter
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X α β : Type}

theorem pure_run (a : α) (s : St X) : (pure a : M X α) s = .ok a s := rfl
theorem bind_run (m : M X α) (f : α → M X β) (s : St X) : (m >>= f) s = match m s with
  | .ok a s => f a s | .ret v s => .ret v s | .cont s => .cont s | .panic => .panic | .tired => .tired | .stuck => .stuck := rfl
theorem stuck_run (s : St X) : (stuck : M X α) s = .stuck := rfl
theorem panic_run (s : St X) : (panic : M X α) s = .panic := rfl
theorem lift_run (a : α) (s : St X) : lift (some a) s = .ok a s := rfl
theorem leave_run (v : Val X) (s : St X) : leave v s = if s.outer = 0 then .ret v s else .stuck := rfl
theorem goOn_run (s : St X) : (goOn : M X (Val X)) s = if s.outer = 0 then .cont s else .stuck := rfl
theorem push_run (b : Env X) (s : St X) : push b s = .ok () { s with env := b ++ s.env } := rfl

/-! ## The equations of `eval` -/

section
variable (W : World X) (a b c e i r f t p ps ss it body ty fs as gs : Rs) (x m g op n : String) (k : Nat)

theorem eval_int : eval W (.int k x) = pure (.int k) := rfl
theorem eval_bool (b : Bool) : eval W (.bool b) = pure (.bool b) := rfl
theorem eval_unit : eval W (.tup .nil) = pure .unit := rfl
theorem eval_tup : eval W (.tup (.cons a b)) = (do let vs ← args W (.cons a b); pure (.tup vs)) := rfl
theorem eval_var : eval W (.var x) = get x := rfl
theorem eval_path : eval W (.path x) = pure (if x = "None" then .none else if x = "u64::MAX" then .int 18446744073709551615 else .tag x) := rfl
theorem eval_addr : eval W (.addr e) = eval W e := rfl
theorem eval_deref : eval W (.deref e) = eval W e := rfl
theorem eval_field : eval W (.field e x) = (do let v ← eval W e; field x v) := rfl
theorem eval_not : eval W (.not e) = (do let b ← truth (← eval W e); pure (.bool !b)) := rfl
theorem eval_and : eval W (.and a b) = (do if ← truth (← eval W a) then eval W b else pure (.bool false)) := rfl
theorem eval_or : eval W (.or a b) = (do if ← truth (← eval W a) then pure (.bool true) else eval W b) := rfl
theorem eval_bin : eval W (.bin op a b) = (do let v ← eval W a; let w ← eval W b; binary op v w) := rfl
theorem eval_cast : eval W (.cast e (.ty x .nil)) = (do let v ← eval W e; castTo x v) := rfl
theorem eval_try : eval W (.tryE e) = (do
    match ← eval W e with
    | .some v => pure v
    | .none => leave .none
    | _ => stuck) := rfl
theorem eval_arr : eval W (.arr e) = (do let vs ← args W e; pure (.list vs)) := rfl
theorem eval_index : eval W (.index a i) = (do let v ← eval W a; let i ← eval W i; index v i) := rfl
theorem eval_from : eval W (.range a .nil) = (do let v ← eval W a; pure (.app ".." [v])) := rfl
theorem eval_range : eval W (.range a (.var x)) = (do match ← eval W a, ← get x with | .int a, .int b => pure (upTo a b) | _, _ => stuck) := rfl
theorem eval_struct : eval W (.struct n fs .nil) = (do let fs ← inits W fs; pure (.struct n fs)) := rfl
theorem eval_variant : eval W (.call (.path x) as) = (do match x, ← args W as with | "Some", [v] => pure (.some v) | _, _ => stuck) := rfl
theorem eval_call0 : eval W (.call (.var g) .nil) = function W g [] := rfl
theorem eval_call : eval W (.call (.var g) (.cons a r)) = callWith W g (refOf a) (eval W a) (args W r) (fn W r) := rfl
theorem eval_method : eval W (.mcall r m ty as) = methodWith W.reads m (varOf r) (eval W r) (args W as) (fn W as) := rfl
theorem eval_let : eval W (.letS p ty e .nil) = (do let v ← eval W e; bindTo W.reads p v; pure .unit) := rfl
theorem eval_semi : eval W (.semi e) = (do let _ ← eval W e; pure .unit) := rfl
theorem eval_blk : eval W (.blk ss) = inBlock (seq W ss) := rfl
theorem eval_iflet : eval W (.letc p e) = (do
    let v ← eval W e
    match bindPat W.reads p v with
    | .some (.some b) => do push b; pure (.bool true)
    | .some .none => pure (.bool false)
    | .none => stuck) := rfl
theorem eval_ite : eval W (.ite c t f) = (do
    match ← inBlock (do if ← truth (← eval W c) then do let v ← eval W t; pure (some v) else pure none) with
    | some v => pure v
    | none => eval W f) := rfl
theorem eval_match : eval W (.mtch e as) = (do let v ← eval W e; arms W as v) := rfl
theorem eval_op : eval W (.opAssign op (.var x) e) = (do let w ← eval W e; let v ← get x; let v ← binary op v w; set x v; pure .unit) := rfl
theorem eval_assign : eval W (.assign (.field (.var x) n) e) = (do
    let w ← eval W e
    match n, ← get x, w with
    | "position", .item i, .int n => do set x (.item { i with position := n }); pure .unit
    | _, _, _ => stuck) := rfl
theorem eval_cont : eval W .cont = goOn := rfl
theorem eval_ret : eval W (.ret e) = (do let v ← eval W e; leave v) := rfl
theorem eval_for : eval W (.forE p it body) = forWith W.reads p (mutOf p it) (eval W it) (eval W body) := rfl

theorem seq_nil : seq W .nil = pure .unit := rfl
theorem seq_last : seq W (.cons e .nil) = eval W e := rfl
theorem seq_more : seq W (.cons e (.cons a r)) = (do let _ ← eval W e; seq W (.cons a r)) := rfl
theorem args_nil : args W .nil = pure [] := rfl
theorem args_cons : args W (.cons e r) = (do let v ← eval W e; let vs ← args W r; pure (v :: vs)) := rfl
theorem inits_nil : inits W .nil = pure [] := rfl
theorem inits_cons : inits W (.cons (.init x e) r) = (do let v ← eval W e; let vs ← inits W r; pure ((x, v) :: vs)) := rfl
theorem arms_cons (v : Val X) : arms W (.cons (.arm p .nil b) r) v = match bindPat W.reads p v with
    | .some (.some e) => inBlock do push e; eval W b
    | .some .none => arms W r v
    | .none => stuck := rfl
theorem fn_clos : fn W (.cons (.clos ps b) .nil) = .some (closure W.reads ps (eval W b)) := rfl
theorem fn_var : fn W (.cons (.var x) .nil) = .some (fun vs => do let a ← ask W x vs; pure a.1) := rfl

/-- One statement that comes back, and then the others. -/
theorem seq_step {W : World X} {e a r : Rs} {s s' : St X} {v : Val X} (h : eval W e s = .ok v s') :
    seq W (.cons e (.cons a r)) s = seq W (.cons a r) s' := by rw [seq_more, bind_run, h]

/-- The body of a function, once its parameters are bound. -/
def back_ (ps : List String) : Out X (Val X) → Ans X
  | .ok v s | .ret v s => .ok v ((ps.head?.bind (lookup · (s.env.drop (s.env.length - ps.length)))).getD .unit)
  | .cont _ | .stuck => .stuck
  | .panic => .panic
  | .tired => .tired
theorem call_body {W : World X} {f : Rs} {vs : List (Val X)} (h : (fnParams f).length = vs.length) :
    call W f vs = back_ (fnParams f) (seq W (fnBody f) { env := (fnParams f).zip vs }) := by
  unfold call; rw [ite_eq_right (not_not_intro h)]; rfl

/-- `for p in v.iter().enumerate()` -/
theorem eval_items {W : World X} {i x v : String} {l : List (Val X)} {body : Rs} {s : St X} (h : lookup v s.env = some (.list l)) :
    eval W (.forE (.tup (.cons (.var i) (.cons (.var x) .nil))) (.mcall (.mcall (.var v) "iter" .nil .nil) "enumerate" .nil .nil) body) s =
    ((loop (fun a => do bindTo W.reads (.tup (.cons (.var i) (.cons (.var x) .nil))) a; let _ ← eval W body; pure ()) (pairs l) >>= fun _ => pure .unit : M X (Val X)) s) := by
  have e : mutOf (.tup (.cons (.var i) (.cons (.var x) .nil))) (.mcall (.mcall (.var v) "iter" .nil .nil) "enumerate" .nil .nil) = none := rfl
  rw [eval_for, e]
  unfold forWith
  simp only [bind_run]
  have g : eval W (.mcall (.mcall (.var v) "iter" .nil .nil) "enumerate" .nil .nil) s = .ok (.list (pairs l)) s := by
    simp only [eval_method, methodWith, takesFn, changes, eval_var, args_nil, bind_run, get, h, pure_run, String.reduceEq, or_false, decide_false, Bool.false_eq_true, ite_false]
    rfl
  rw [g]
  rfl
end

/-! ## Patterns -/

section
variable (R : Reads X) (x p : String) (ps q : Rs) (v : Val X) (vs : List (Val X))
theorem pat_var : bindPat R (.var x) v = some (some [(x, v)]) := by rw [bindPat]
theorem pat_mut : bindPat R (.bindMut x) v = some (some [(x, v)]) := by rw [bindPat]
theorem pat_wild : bindPat R .wild v = some (some []) := by rw [bindPat]
theorem pat_bool (b c : Bool) : bindPat R (.bool b) (.bool c) = some (if b = c then some [] else none) := by rw [bindPat]
theorem pat_tup : bindPat R (.tup ps) (.tup vs) = bindPats R ps vs := by rw [bindPat]
theorem pat_none : bindPat R (.path "None") (.none : Val X) = some (some []) := by rw [bindPat]; rfl
theorem pat_none' : bindPat R (.path "None") (.some v) = some none := by rw [bindPat]; rfl
theorem pat_tag (t : String) : bindPat R (.path p) (.tag t : Val X) =
    if p = "None" then none else if p = t then some (some []) else if ServerProof.apart p t then some none else none := by
  unfold bindPat; split <;> rfl
theorem pat_context (t : String) : bindPat R (.path p) (.context t : Val X) =
    if p = "None" then none else if isContext p then some (if p = t then some [] else none) else none := by
  unfold bindPat; split <;> rfl
/-- The two sides are two variants. -/
theorem sides_apart : ServerProof.apart "Side::Above" "Side::Below" = true ∧ ServerProof.apart "Side::Below" "Side::Above" = true := by decide +kernel
theorem pat_alt (a b : Rs) : bindPat R (.alt a b) v = match bindPat R a v with | some none => bindPat R b v | r => r := by
  conv => lhs; unfold bindPat
  rcases bindPat R a v with _ | _ | _ <;> rfl
theorem pat_some : bindPat R (.call (.path "Some") ps) (.some v) = bindPats R ps [v] := by rw [bindPat]; rfl
theorem pat_some' : bindPat R (.call (.path "Some") ps) .none = some none := by rw [bindPat]; rfl
theorem pat_post (i : Item X) : bindPat R (.call (.path "Item::Post") ps) (.kind i) = match i with
    | .post q => bindPats R ps [.post q] | _ => some none := by unfold bindPat; cases i <;> rfl
theorem pat_ad (i : Item X) : bindPat R (.call (.path "Item::Ad") ps) (.kind i) = match i with
    | .other x => match R.ad x with | some a => bindPats R ps [.ad x a] | none => some none
    | _ => some none := by unfold bindPat; cases i <;> rfl
theorem pats_nil : bindPats R .nil [] = some (some []) := by unfold bindPats; rfl
theorem pats_cons : bindPats R (.cons q ps) (v :: vs) = match bindPat R q v, bindPats R ps vs with
    | some (some a), some (some b) => some (some (b ++ a)) | some _, some _ => some none | _, _ => none := by
  conv => lhs; unfold bindPats
  rcases bindPat R q v with _ | _ | _ <;> rcases bindPats R ps vs with _ | _ | _ <;> rfl
end

/-! ## The library -/

section
variable (W : World X) (R : Reads X) (l l' : List (Val X)) (v w : Val X) (n k : Int) (f : Fun X) (s : St X) (g : String) (q : Query X) (p : Entry.Post) (z : X) (a : Ad)
theorem m_iter : method R "iter" (.list l) [] = pure (.list l) := rfl
theorem m_into_iter : method R "into_iter" (.list l) [] = pure (.list l) := rfl
theorem m_copied : method R "copied" (.list l) [] = pure (.list l) := rfl
theorem m_collect : method R "collect" (.list l) [] = pure (.list l) := rfl
theorem m_rev : method R "rev" (.list l) [] = pure (.list l.reverse) := rfl
theorem m_enumerate : method R "enumerate" (.list l) [] = pure (.list (pairs l)) := rfl
theorem m_chain : method R "chain" (.list l) [.list l'] = pure (.list (l ++ l')) := rfl
theorem m_count : method R "count" (.list l) [] = pure (.int l.length) := rfl
theorem m_len : method R "len" (.list l) [] = pure (.int l.length) := rfl
theorem m_is_empty : method R "is_empty" (.list l) [] = pure (.bool l.isEmpty) := rfl
theorem m_first : method R "first" (.list l) [] = pure (opt l.head?) := rfl
theorem m_last : method R "last" (.list l) [] = pure (opt l.getLast?) := rfl
theorem m_get : method R "get" (.list l) [.int n] = pure (opt l[n.toNat]?) := rfl
theorem m_contains : method R "contains" (.list l) [.int n] = pure (.bool (hasInt n l)) := rfl
theorem m_checked : method R "checked_sub" (.int n) [.int k] = pure (if k ≤ n then .some (.int (n - k)) else .none) := rfl
theorem m_saturating : method R "saturating_sub" (.int n) [.int k] = pure (.int (max (n - k) 0)) := rfl
theorem m_unwrap_or : method R "unwrap_or" (.some v) [w] = pure v := rfl
theorem m_unwrap_or' : method R "unwrap_or" .none [w] = pure w := rfl
theorem m_unwrap : method R "unwrap" (.some v) [] = pure v := rfl
theorem m_is_some : method R "is_some" (.some v) [] = pure (.bool true) := rfl
theorem m_is_some' : method R "is_some" .none [] = pure (.bool false) := rfl
theorem m_ok : method R "ok" (.ok v) [] = pure (.some v) := rfl
theorem m_ok' : method R "ok" .err [] = pure .none := rfl
theorem m_param : method R "get" (.app "params" [.query q]) [.tag g] = pure (.bool (R.flag q g)) := rfl
theorem m_log : method R "extend" (.app "ad_drops" []) [v] = pure .unit := rfl

theorem h_map : higher "map" (.some v) f = (do let y ← f [v]; pure (.some y)) := rfl
theorem h_map' : higher "map" .none f = pure .none := rfl
theorem h_maps : higher "map" (.list l) f = (do let ys ← each (fun x => f [x]) l; pure (.list ys)) := rfl
theorem h_flat_map : higher "flat_map" (.list l) f = (do
    let ys ← each (fun x => do match ← f [x] with | .list r => pure r | _ => stuck) l
    pure (.list ys.flatten)) := rfl
theorem h_filter_map : higher "filter_map" (.list l) f = (do
    let ys ← each (fun x => do match ← f [x] with | .some y => pure [y] | .none => pure [] | _ => stuck) l
    pure (.list ys.flatten)) := rfl
theorem h_filter : higher "filter" (.list l) f = (do let r ← split f l; pure (.list r.1)) := rfl
theorem h_partition : higher "partition" (.list l) f = (do let r ← split f l; pure (.tup [.list r.1, .list r.2])) := rfl
theorem h_find : higher "find" (.list l) f = first f l := rfl
theorem h_and_then : higher "and_then" (.some v) f = f [v] := rfl
theorem h_and_then' : higher "and_then" .none f = pure .none := rfl
theorem h_is_some_and : higher "is_some_and" (.some v) f = f [v] := rfl
theorem h_is_some_and' : higher "is_some_and" .none f = pure (.bool false) := rfl
theorem h_is_none_or : higher "is_none_or" (.some v) f = f [v] := rfl
theorem h_is_none_or' : higher "is_none_or" .none f = pure (.bool true) := rfl

theorem c_push : change "push" (.list l) [v] = pure (.list (l ++ [v]), .unit) := rfl
theorem c_extend : change "extend" (.list l) [.list l'] = pure (.list (l ++ l'), .unit) := rfl
theorem c_pop : change "pop" (.list l) [] = pure (.list l.dropLast, opt l.getLast?) := rfl
theorem c_remove : change "remove" (.list l) [.int n] = match l[n.toNat]? with
    | .some x => pure (.list (l.eraseIdx n.toNat), x) | .none => panic := rfl
theorem c_insert_at : change "insert" (.list l) [.int n, v] = if n.toNat ≤ l.length then pure (.list (l.insertIdx n.toNat v), .unit) else panic := rfl
theorem c_insert : change "insert" (.list l) [.int n] = pure (if hasInt n l then (.list l, .bool false) else (.list (l ++ [.int n]), .bool true)) := rfl

theorem f_served : function W "count_served_posts" l = pure (.tup [.app "served" l, .app "unserved" l]) := by cases l <;> rfl
theorem f_vec : function W "Vec::new" [] = pure (.list []) := rfl
theorem f_set : function W "HashSet::new" [] = pure (.list []) := rfl
theorem f_try : function W "u64::try_from" [.int n] = pure (if isU64 n then .ok (.int n) else .err) := rfl
theorem f_avoid : function W "has_avoid" [.post p] = pure (.bool (W.reads.avoid p)) := rfl
theorem f_low : function W "should_drop_bsr_low" [.ad z a, .some (.post p), .none] = pure (.bool (W.reads.refuses "should_drop_bsr_low" z p)) := rfl
theorem f_handle : function W "should_drop_handle" [.ad z a, .some (.post p), .none] = pure (.bool (W.reads.refuses "should_drop_handle" z p)) := rfl
theorem f_keyword : function W "should_drop_keyword" [.ad z a, .some (.post p), .none] = pure (.bool (W.reads.refuses "should_drop_keyword" z p)) := rfl
theorem f_is_ad : function W "is_ad" l = (do let r ← ask W "is_ad" l; pure r.1) := by cases l <;> rfl
theorem f_as_ad : function W "as_ad" l = (do let r ← ask W "as_ad" l; pure r.1) := by cases l <;> rfl
theorem f_as_post : function W "as_post" l = (do let r ← ask W "as_post" l; pure r.1) := by cases l <;> rfl
theorem f_tweet : function W "post_tweet_id" l = (do let r ← ask W "post_tweet_id" l; pure r.1) := by cases l <;> rfl
theorem f_first : function W "first_served_adjacency" l = (do let r ← ask W "first_served_adjacency" l; pure r.1) := by cases l <;> rfl
theorem f_eligible : function W "is_eligible_neighbour" l = (do let r ← ask W "is_eligible_neighbour" l; pure r.1) := by cases l <;> rfl
theorem f_near : function W "is_ad_neighbour" l = (do let r ← ask W "is_ad_neighbour" l; pure r.1) := by cases l <;> rfl
theorem f_find : function W "find_swap_in_candidate" l = (do let r ← ask W "find_swap_in_candidate" l; pure r.1) := by cases l <;> rfl
theorem f_metric (h : isMetric g = true) : function W g l = pure (.app g l) := by unfold function; rw [ite_eq_left h]

theorem ask_run (g : String) (vs : List (Val X)) : ask W g vs s = match W.own g vs with
    | .ok v w => .ok (v, w) s | .panic => .panic | .tired => .tired | .stuck => .stuck := rfl

theorem b_add : binary "+" (.int n : Val X) (.int k) = pure (.int (n + k)) := rfl
theorem b_sub : binary "-" (.int n : Val X) (.int k) = if k ≤ n then pure (.int (n - k)) else panic := rfl
theorem b_ne : binary "!=" (.int n : Val X) (.int k) = pure (.bool (n != k)) := rfl
theorem b_ge : binary ">=" (.int n : Val X) (.int k) = pure (.bool (decide (k ≤ n))) := rfl
theorem b_gt : binary ">" (.int n : Val X) (.int k) = pure (.bool (decide (k < n))) := rfl
theorem b_lt : binary "<" (.int n : Val X) (.int k) = pure (.bool (decide (n < k))) := rfl
theorem cast_u64 : castTo "u64" (.int n : Val X) = pure (.int n) := rfl
theorem cast_usize : castTo "usize" (.int n : Val X) = pure (.int n) := rfl
theorem cast_i32 : castTo "i32" (.int n : Val X) = pure (.int (i32 n)) := rfl
theorem truth_bool (b : Bool) : truth (.bool b : Val X) = pure b := rfl
theorem index_at : index (.list l) (.int n) = match l[n.toNat]? with | .some v => pure v | .none => panic := rfl
theorem index_from : index (.list l) (.app ".." [.int n]) = if n.toNat ≤ l.length then pure (.list (l.drop n.toNat)) else panic := rfl

theorem d_item (i : FeedItem X) : field "item" (.item i) = pure (match i.item with | .unset => .none | k => .some (.kind k)) := by
  obtain ⟨at_, k⟩ := i; cases k <;> rfl
theorem d_tweet : field "tweet_id" (.post p : Val X) = pure (.int p.tweetId) := rfl
theorem d_author : field "author_id" (.post p : Val X) = pure (.int p.authorId) := rfl
theorem d_of : field "retweeted_tweet_id" (.post p : Val X) = pure (.int p.retweetedTweetId) := rfl
theorem d_of_user : field "retweeted_user_id" (.post p : Val X) = pure (.int p.retweetedUserId) := rfl
theorem d_ancestors : field "ancestor_users" (.post p : Val X) = pure (.list (p.ancestorUsers.map fun (n : Nat) => .int n)) := rfl
theorem d_post_id : field "post_id" (.ad z a) = pure (.int a.postId) := rfl
theorem d_ad_author : field "author_id" (.ad z a) = pure (.int a.author) := rfl
theorem d_served : field "served_ids" (.query q) = pure (.list (q.servedIds.map fun (n : Nat) => .int n)) := rfl
theorem d_pushed : field "push_to_home_post_id" (.query q) = pure (optInt q.pushToHomePostId) := rfl
theorem d_bottom : field "is_bottom_request" (.query q) = pure (.bool q.isBottomRequest) := rfl
theorem d_context : field "request_context" (.query q) = pure (.str q.requestContext) := rfl
theorem d_params : field "params" (.query q) = pure (.app "params" [.query q]) := rfl
theorem d_drops : field "ad_drops" (.query q) = pure (.app "ad_drops" []) := rfl
end

theorem back (i : Nat) : ((i : Int) - 1).toNat = i - 1 := by omega
theorem on_ (i : Nat) : ((i : Int) + 1).toNat = i + 1 := by omega
theorem has_before (i : Nat) : (1 ≤ (i : Int)) = (1 ≤ i) := by rw [eq_iff_iff]; omega

set_option maxRecDepth 4000 in
/-- Evaluate concrete syntax in an environment whose names are concrete. -/
macro "crunch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [eval_int, eval_bool, eval_unit, eval_tup, eval_var, eval_path, eval_addr, eval_deref, eval_field, eval_not, eval_and, eval_or, eval_bin, eval_cast,
    eval_try, eval_arr, eval_index, eval_from, eval_range, eval_struct, eval_variant, eval_call0, eval_call, eval_method, eval_for, eval_let, eval_semi, eval_blk,
    eval_iflet, eval_ite, eval_match, eval_op, eval_assign, eval_cont, eval_ret, seq_nil, seq_last, seq_more, args_nil, args_cons, inits_nil, inits_cons,
    refOf, varOf, mutOf, callWith, methodWith, forWith, takesFn, changes, arms_cons, fn_clos, fn_var, pat_var, pat_mut, pat_wild, pat_bool, pat_tup, pat_none, pat_none', pat_tag, sides_apart.1, sides_apart.2, pat_context, pat_alt, pat_some, pat_some', pat_post, pat_ad,
    pats_nil, pats_cons, m_iter, m_into_iter, m_copied, m_collect, m_rev, m_enumerate, m_chain, m_count, m_len, m_is_empty, m_first, m_last, m_get, m_contains,
    m_checked, m_saturating, m_unwrap_or, m_unwrap_or', m_unwrap, m_is_some, m_is_some', m_ok, m_ok', m_param, m_log, h_map, h_map', h_maps, h_flat_map,
    h_filter_map, h_filter, h_partition, h_find, h_and_then, h_and_then', h_is_some_and, h_is_some_and', h_is_none_or, h_is_none_or', c_push, c_extend, c_pop,
    c_remove, c_insert_at, c_insert, f_served, f_vec, f_set, f_try, f_avoid, f_low, f_handle, f_keyword, f_is_ad, f_as_ad, f_as_post, f_tweet, f_first, f_eligible,
    f_near, f_find, f_metric, isMetric, ask_run, b_add, b_sub, b_ne, b_ge, b_gt, b_lt, cast_u64, cast_usize, cast_i32, truth_bool, index_at, index_from, d_item, d_tweet, d_author,
    d_of, d_of_user, d_ancestors, d_post_id, d_ad_author, d_served, d_pushed, d_bottom, d_context, d_params, d_drops,
    get, set, setIn, lookup, bindTo, inBlock, closure, opt, call, fnBody, fnParams, fnParams.go,
    pure_run, bind_run, stuck_run, panic_run, lift_run, push_run, leave_run, goOn_run,
    List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.reverse_cons, List.reverse_nil, List.head?_cons,
    Option.bind_some, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
    Int.cast_ofNat_Int, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_add, Nat.zero_le, Int.toNat_natCast,
    ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false, reduceIte, reduceCtorEq,
    Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    back, on_, has_before, List.getElem?_map, Option.any_some, Option.any_none, Option.bind_none, Bool.false_eq_true, Bool.true_eq_false, String.reduceEq, decide_true, decide_false, or_false, false_or, or_true, true_or, and_true,
    true_and, $ls,*])

/-! ## Lists of items -/

section
variable (R : Reads X) (n k : Nat)

theorem own_text (g : String) (f : Rs) (h : file g = some f) (vs : List (Val X)) : (linked file R k (n+1)).own g vs = call (linked file R k n) f vs := by
  show (match file g with | some text => call (linked file R k n) text vs | none => .stuck) = _
  rw [h]

theorem linked_reads (T : Texts) : (linked T R k n).reads = R := by cases n <;> rfl
theorem linked_rounds (T : Texts) : (linked T R k n).rounds = k := by cases n <;> rfl

theorem map_erase {α β : Type} (f : α → β) (l : List α) (c : Nat) : (l.map f).eraseIdx c = (l.eraseIdx c).map f := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => cases c with | zero => rfl | succ c => simp only [List.map_cons, List.eraseIdx_cons_succ, ih]
theorem map_insert {α β : Type} (f : α → β) (l : List α) (c : Nat) (a : α) : (l.map f).insertIdx c (f a) = (l.insertIdx c a).map f := by
  induction c generalizing l with
  | zero => rfl
  | succ c ih => cases l with | nil => rfl | cons b l => simp only [List.map_cons, List.insertIdx_succ_cons, ih]

theorem as_items (cs : List (FeedItem X)) : asItems (cs.map .item) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, asItems, ih]; rfl

theorem has_ints (n : Nat) (ns : List Nat) : hasInt (X := X) n (ns.map fun (m : Nat) => .int m) = ns.contains n := by
  induction ns with
  | nil => rfl
  | cons m ns ih =>
    rw [List.map_cons, hasInt, List.any_cons, List.contains_cons]
    congr 1
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega

theorem each_run {γ : Type} {g : γ → α} {f : α → M X β} {h : γ → β} {s : St X} (cs : List γ) (one : ∀ c ∈ cs, f (g c) s = .ok (h c) s) :
    each f (cs.map g) s = .ok (cs.map h) s := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, each, bind_run, one c List.mem_cons_self, ih fun b m => one b (List.mem_cons_of_mem _ m), pure_run]

theorem split_run {γ : Type} {g : γ → Val X} {f : Fun X} {p : γ → Bool} {s : St X} (cs : List γ) (one : ∀ c ∈ cs, f [g c] s = .ok (.bool (p c)) s) :
    split f (cs.map g) s = .ok ((cs.filter p).map g, (cs.filter (!p ·)).map g) s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, split, bind_run, one c List.mem_cons_self, truth_bool, pure_run, ih fun b m => one b (List.mem_cons_of_mem _ m), List.filter_cons]
    cases p c <;> rfl

theorem first_run {γ : Type} {g : γ → Val X} {f : Fun X} {p : γ → Bool} {s : St X} (cs : List γ) (one : ∀ c ∈ cs, f [g c] s = .ok (.bool (p c)) s) :
    first f (cs.map g) s = .ok (opt ((cs.find? p).map g)) s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, first, bind_run, one c List.mem_cons_self, truth_bool, pure_run, List.find?_cons]
    cases p c
    · exact ih fun b m => one b (List.mem_cons_of_mem _ m)
    · rfl
end

end OuterFilter
