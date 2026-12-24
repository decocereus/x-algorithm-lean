import CarouselSelectionProof.Context
import HistoryProof.Link

/-!
One rule for each form of the texts: what `Bridge.eval` gives for it if it gives this for its parts. The proofs of `Leaves`, `Take` and `Select` put them together, so
that every step names the values that it goes from and to.

`kernel_rfl` is from `HistoryProof/Link.lean`: a proof by `rfl` that only the kernel checks. Here it decides equations between names.
-/
namespace CarouselSelectionProof
open Bridge SelectorProof
variable {F : Type} {G : Ctx F} {s s' : Env F} {v w : Val F}

/-! ## Stacks -/

theorem pop_over (bs : Env F) (h : s'.length = s.length) : popTo s.length (bs ++ s') = s' := by rw [← h]; exact popTo_append bs s'
theorem pop_one (a : String × Val F) (s : Env F) : popTo s.length (a :: s) = s := popTo_append [a] s
theorem pop_two (a b : String × Val F) (s : Env F) : popTo s.length (a :: b :: s) = s := popTo_append [a, b] s
theorem pop_three (a b c : String × Val F) (s : Env F) : popTo s.length (a :: b :: c :: s) = s := popTo_append [a, b, c] s

/-! ## Statements -/

theorem let_run {p ty i els t : Rs} (bs : Env F) (hi : eval G i s = .ok v s) (hp : bindPat G.fm s p (coerceF G.fm ty v) = some (some bs)) :
    stmts G (.cons (.letS p ty i els) t) s = stmts G t (bs ++ s) := by
  first
  | (simp only [stmts, hi, bind_ok, hp]; done)
  | (simp [stmts, hi, hp]; done)
theorem let_var {x : String} {ty i els t : Rs} (hi : eval G i s = .ok v s) (hc : coerceF G.fm ty v = w) :
    stmts G (.cons (.letS (.var x) ty i els) t) s = stmts G t ((x, w) :: s) := let_run [(x, w)] hi (by subst hc; rfl)
theorem let_mut {x : String} {ty i els t : Rs} (hi : eval G i s = .ok v s) (hc : coerceF G.fm ty v = w) :
    stmts G (.cons (.letS (.bindMut x) ty i els) t) s = stmts G t ((x, w) :: s) := let_run [(x, w)] hi (by subst hc; rfl)

/-- The last expression of a block. -/
theorem last_run {e : Rs} (h : ∀ p t i l, e = .letS p t i l → False) (s : Env F) : stmts G (.cons e .nil) s = eval G e s := by
  cases e <;> first | rfl | exact (h _ _ _ _ rfl).elim
theorem semi_run {e h t : Rs} (he : eval G e s = .ok v s') : stmts G (.cons (.semi e) (.cons h t)) s = stmts G (.cons h t) s' := by
  have e1 : stmts G (.cons (.semi e) (.cons h t)) s = (eval G (.semi e) s).bind fun _ s => stmts G (.cons h t) s := by
    first | rfl | (simp only [stmts]; done) | (simp [stmts]; done)
  have e2 : eval G (.semi e) s = .ok .unit s' := by
    first | (simp only [eval, he, bind_ok]; done) | (simp [eval, he]; done)
  rw [e1, e2, bind_ok]
theorem semi_last {e : Rs} (he : eval G e s = .ok v s') : stmts G (.cons (.semi e) .nil) s = .ok .unit s' := by
  rw [last_run (e := .semi e) (by intro _ _ _ _ h; cases h) s]
  first | (simp only [eval, he, bind_ok]; done) | (simp [eval, he]; done)

/-- What an `if` without `else` is, before the rest of the block. -/
theorem if_run {c x h t : Rs} : stmts G (.cons (.ite c x (.tup .nil)) (.cons h t)) s =
    (Res.pop s.length ((eval G c s).bind fun b s' => (asBool b s').bind fun b s' => if b then eval G x s' else eval G (.tup .nil) (popTo s.length s'))).bind
      fun _ s => stmts G (.cons h t) s := by
  first | rfl | (simp only [stmts, eval]; done) | (simp [stmts, eval]; done)
theorem unit_run (s : Env F) : eval G (.tup .nil) s = .ok .unit s := by
  first | rfl | (simp [eval, args, vArgs, need]; done)

theorem guard_skip {c x h t : Rs} (hc : eval G c s = .ok (.bool false) s') (hs : popTo s.length s' = s) :
    stmts G (.cons (.ite c x (.tup .nil)) (.cons h t)) s = stmts G (.cons h t) s := by
  rw [if_run, hc]
  simp only [bind_ok, asBool, hs, unit_run, Bool.false_eq_true, ite_false, Res.pop, popTo_self]
theorem guard_cont {c h t : Rs} (hc : eval G c s = .ok (.bool true) s') (hs : popTo s.length s' = s) :
    stmts G (.cons (.ite c (.blk (.cons (.semi .cont) .nil)) (.tup .nil)) (.cons h t)) s = .cont s := by
  have e : eval G (.blk (.cons (.semi .cont) .nil)) s' = .cont s' := by
    have : eval G (.blk (.cons (.semi .cont) .nil)) s' = Res.pop s'.length (.cont s') := by
      first | rfl | (simp [eval, stmts, Res.pop]; done)
    rw [this]; simp only [Res.pop, popTo_self]
  rw [if_run, hc]
  simp only [bind_ok, asBool, ite_true, e, Res.pop, hs, bind_cont]
theorem guard_brk {c h t : Rs} (hc : eval G c s = .ok (.bool true) s') (hs : popTo s.length s' = s) :
    stmts G (.cons (.ite c (.blk (.cons (.semi .brk) .nil)) (.tup .nil)) (.cons h t)) s = .brk s := by
  have e : eval G (.blk (.cons (.semi .brk) .nil)) s' = .brk s' := by
    have : eval G (.blk (.cons (.semi .brk) .nil)) s' = Res.pop s'.length (.brk s') := by
      first | rfl | (simp [eval, stmts, Res.pop]; done)
    rw [this]; simp only [Res.pop, popTo_self]
  rw [if_run, hc]
  simp only [bind_ok, asBool, ite_true, e, Res.pop, hs, bind_brk]
theorem guard_ret {c a h t : Rs} (hc : eval G c s = .ok (.bool true) s) (ha : eval G a s = .ok v s) :
    stmts G (.cons (.ite c (.blk (.cons (.semi (.ret a)) .nil)) (.tup .nil)) (.cons h t)) s = .ret v s := by
  have e : eval G (.blk (.cons (.semi (.ret a)) .nil)) s = .ret v s := by
    have : eval G (.blk (.cons (.semi (.ret a)) .nil)) s = Res.pop s.length (((eval G a s).bind fun v s => (.ret v s : Res F (Val F))).bind fun _ s => .ok .unit s) := by
      first | rfl | (simp [eval, stmts]; done)
    rw [this, ha]; simp only [bind_ok, bind_ret, Res.pop, popTo_self]
  rw [if_run, hc]
  simp only [bind_ok, asBool, ite_true, e, Res.pop, popTo_self, bind_ret]

theorem blk_run (ss : Rs) (s : Env F) : eval G (.blk ss) s = Res.pop s.length (stmts G ss s) := by
  first | rfl | (simp only [eval]; done)

theorem blk_last {e : Rs} (h : ∀ p t i l, e = .letS p t i l → False) (he : eval G e s = .ok v s) : eval G (.blk (.cons e .nil)) s = .ok v s := by
  rw [blk_run, last_run h, he]
  exact congrArg (Res.ok v) (popTo_self s)

/-! ## Expressions -/

theorem rd_list (fm : FloatModel F) (s : Env F) (vs : List (Val F)) : rd fm s (.list vs) = some (.list vs) := rfl
theorem rd_set (fm : FloatModel F) (s : Env F) (vs : List (Val F)) : rd fm s (.set vs) = some (.set vs) := rfl

theorem var_run {x : String} {l : Nat} (h : find x s = some (l, v)) : eval G (.var x) s = .ok v s := by
  first | (simp only [eval, h]; done) | (simp [eval, h]; done)
theorem addr_run (a : Rs) : eval G (.addr a) s = eval G a s := by first | rfl | (simp only [eval]; done)
theorem path_run {p : String} (hn : p ≠ "None") (h : assoc p G.consts = some v) : eval G (.path p) s = .ok v s := by
  first | (simp only [eval, hn, ite_false, h]; done) | (simp [eval, hn, h]; done)
theorem field_run {a : Rs} {f : String} {u : Val F} (ha : eval G a s = .ok v s) (hv : rd G.fm s v = some u) (hf : fieldV f u = some w) :
    eval G (.field a f) s = .ok w s := by
  first | (simp only [eval, ha, bind_ok, hv, Option.bind_some, hf, need]; done) | (simp [eval, ha, hv, hf, need]; done)
theorem bin_run {op : String} {a b : Rs} {x y x' y' : Val F} (ha : eval G a s = .ok x s) (hb : eval G b s = .ok y s) (hx : rd G.fm s x = some x') (hy : rd G.fm s y = some y') :
    eval G (.bin op a b) s = binop G.fm op x' y' s := by
  first | (simp only [eval, ha, bind_ok, hb, hx, hy]; done) | (simp [eval, ha, hb, hx, hy]; done)
theorem and_run {a b : Rs} {x y : Bool} (ha : eval G a s = .ok (.bool x) s') (hb : x = true → eval G b s' = .ok (.bool y) s') :
    eval G (.and a b) s = .ok (.bool (x && y)) s' := by
  have e : eval G (.and a b) s = (eval G a s).bind fun x s => (asBool x s).bind fun x s => if x then eval G b s else .ok (.bool false) s := by
    first | rfl | (simp only [eval]; done)
  rw [e, ha]
  cases x with
  | false => rfl
  | true => exact hb rfl
theorem or_run {a b : Rs} {x y : Bool} (ha : eval G a s = .ok (.bool x) s) (hb : x = false → eval G b s = .ok (.bool y) s) :
    eval G (.or a b) s = .ok (.bool (x || y)) s := by
  have e : eval G (.or a b) s = (eval G a s).bind fun x s => (asBool x s).bind fun x s => if x then .ok (.bool true) s else eval G b s := by
    first | rfl | (simp only [eval]; done)
  rw [e, ha]
  cases x with
  | false => exact hb rfl
  | true => rfl
theorem tup_run {es : Rs} {as : List (Arg F)} {vs : List (Val F)} (ha : args G es s = .ok as s) (hv : vArgs as = some vs) : eval G (.tup es) s = .ok (.tup vs) s := by
  first | (simp only [eval, ha, bind_ok, hv, Option.map_some, need]; done) | (simp [eval, ha, hv, need]; done)
theorem letc_run {p e : Rs} (bs : Env F) (he : eval G e s = .ok v s) (hb : bindPat G.fm s p v = some (some bs)) : eval G (.letc p e) s = .ok (.bool true) (bs ++ s) := by
  first | (simp only [eval, he, bind_ok, hb]; done) | (simp [eval, he, hb]; done)
theorem letc_no {p e : Rs} (he : eval G e s = .ok v s) (hb : bindPat G.fm s p v = some none) : eval G (.letc p e) s = .ok (.bool false) s := by
  first | (simp only [eval, he, bind_ok, hb]; done) | (simp [eval, he, hb]; done)

/-! ## Arguments -/

theorem args_nil (s : Env F) : args G .nil s = .ok [] s := by first | rfl | (simp only [args]; done)
theorem args_var {x : String} {t : Rs} {l : Nat} {vs : List (Arg F)} (h : find x s = some (l, v)) (ht : args G t s = .ok vs s) :
    args G (.cons (.var x) t) s = .ok (.val v :: vs) s := by
  first | (simp only [args, h, ht, bind_ok]; done) | (simp [args, h, ht]; done)
theorem args_val {h t : Rs} {vs : List (Arg F)} (h1 : ∀ x, h = .var x → False) (h2 : ∀ p b, h = .clos p b → False) (he : eval G h s = .ok v s)
    (ht : args G t s = .ok vs s) : args G (.cons h t) s = .ok (.val v :: vs) s := by
  have e : args G (.cons h t) s = (eval G h s).bind fun v s => (args G t s).bind fun as s => .ok (.val v :: as) s := by
    cases h <;> first | rfl | exact (h1 _ rfl).elim | exact (h2 _ _ rfl).elim
  rw [e, he, bind_ok, ht, bind_ok]
/-- A function passed by name. -/
theorem args_fn {x : String} {t : Rs} {f : List (Arg F) → Env F → Res F (Val F)} {vs : List (Arg F)} (h : find x s = none) (hf : assoc x G.fns = some f)
    (ht : args G t s = .ok vs s) : args G (.cons (.var x) t) s = .ok (.fn true (fun vs s₀ => f (vs.map .val) s₀) :: vs) s := by
  first | (simp only [args, h, hf, ht, bind_ok]; done) | (simp [args, h, hf, ht]; done)

/-- What `Bridge.args` makes of the closure `|ps| b`. -/
def clo (G : Ctx F) (ps b : Rs) : Fun F := fun vs s₀ => match bindPats G.fm s₀ ps vs with
  | .some (.some bs) => (eval G b (bs ++ s₀)).unret.pop s₀.length
  | _ => .stuck "closure parameters"
theorem args_clos {ps b t : Rs} {vs : List (Arg F)} (ht : args G t s = .ok vs s) : args G (.cons (.clos ps b) t) s = .ok (.fn (isPure b) (clo G ps b) :: vs) s := by
  first
  | (simp only [args, ht, bind_ok, clo]; done)
  | (simp only [args, ht, bind_ok]; rfl)
  | (have e : args G (.cons (.clos ps b) t) s = (args G t s).bind fun as s => .ok (.fn (isPure b) (clo G ps b) :: as) s := rfl
     rw [e, ht, bind_ok])
theorem clo_run {ps b : Rs} {vs : List (Val F)} (bs : Env F) (hp : bindPats G.fm s ps vs = some (some bs)) (hb : eval G b (bs ++ s) = .ok v (bs ++ s)) :
    clo G ps b vs s = .ok v s := by
  unfold clo
  rw [hp]
  show ((eval G b (bs ++ s)).unret).pop s.length = _
  rw [hb]
  show Res.ok v (popTo s.length (bs ++ s)) = _
  rw [popTo_append]

/-! ## Calls -/

/-- A function that the context defines. -/
theorem call_run {g : String} {as : Rs} {vs : List (Arg F)} {f : List (Arg F) → Env F → Res F (Val F)} (hc : assoc g G.clos = none) (hf : assoc g G.fns = some f)
    (ha : args G as s = .ok vs s) : eval G (.call (.var g) as) s = f vs s := by
  first | (simp only [eval, ha, bind_ok, hc, hf]; done) | (simp [eval, ha, hc, hf]; done)
/-- A function of `Bridge.libFn`. -/
theorem lib_fn {g : String} {as : Rs} {vs : List (Arg F)} {us : List (Val F)} (hc : assoc g G.clos = none) (hf : assoc g G.fns = none) (ha : args G as s = .ok vs s)
    (hu : vArgs vs = some us) : eval G (.call (.var g) as) s = libFn G.fm g us s := by
  first | (simp only [eval, ha, bind_ok, hc, hf, hu, need]; done) | (simp [eval, ha, hc, hf, hu, need]; done)
/-- A method of the context that only reads its receiver. -/
theorem meth_run {r ty as : Rs} {m : String} {vs : List (Arg F)} {f : List (Arg F) → Env F → Res F (Val F)} (hm : assoc m G.meths = some (false, f))
    (hr : eval G r s = .ok v s) (ha : args G as s = .ok vs s) (hv : rd G.fm s v = some w) : eval G (.mcall r m ty as) s = f (.val w :: vs) s := by
  first | (simp only [eval, hm, hr, bind_ok, ha, hv, need]; done) | (simp [eval, hm, hr, ha, hv, need]; done)
/-- A method of the context that changes a variable. -/
theorem mut_run {x m : String} {ty as : Rs} {l : Nat} {vs : List (Arg F)} {f : List (Arg F) → Env F → Res F (Val F)} (hm : assoc m G.meths = some (true, f))
    (hn : readNames.contains m = false) (hx : find x s = some (l, v)) (hp : varPlace l v = (l, [])) (ha : args G as s = .ok vs s) :
    eval G (.mcall (.var x) m ty as) s = f (.val (.ref l []) :: vs) s := by
  have e : Bridge.place G (.var x) s = .ok (some (l, [])) s := by
    first | (simp only [Bridge.place, hx, hp]; done) | (simp [Bridge.place, hx, hp]; done)
  first | (simp only [eval, hm, hn, Bool.false_eq_true, ite_false, e, bind_ok, ha]; done) | (simp [eval, hm, hn, e, ha]; done)
/-- A library method that only reads its receiver. -/
theorem lib_run {r ty as : Rs} {m : String} {vs : List (Arg F)} (f : Meth F) (hm : assoc m G.meths = none) (hw : isMutName m = false) (hk : paramKey m as = none)
    (hi : m ≠ "into_iter") (hf : assoc m libMeths = some f) (hr : eval G r s = .ok v s) (ha : args G as s = .ok vs s) (hv : rd G.fm s v = some w)
    (hkey : keyed G.fm m w vs = true) : eval G (.mcall r m ty as) s = f G.fm w vs s := by
  first
  | (simp only [eval, hm, hw, Bool.false_eq_true, ite_false, hr, bind_ok, hk, ha, hf, hi, hv, need, hkey, ite_true]; done)
  | (simp [eval, hm, hw, hk, hi, hf, hr, ha, hv, hkey, need]; done)
theorem into_run {r ty : Rs} {vs : List (Val F)} (hm : assoc "into_iter" G.meths = none) (hr : eval G r s = .ok (.list vs) s) :
    eval G (.mcall r "into_iter" ty .nil) s = .ok (.list vs) s := by
  have hf : assoc "into_iter" (libMeths (F := F)) = some M.iter := by kernel_rfl
  have hw : isMutName "into_iter" = false := by kernel_rfl
  have hk : paramKey "into_iter" .nil = none := by kernel_rfl
  first
  | (simp only [eval, hm, hw, Bool.false_eq_true, ite_false, hr, bind_ok, hk, args_nil, hf, ite_true, M.iter, iterOf, Option.map_some, need]; done)
  | (simp [eval, hm, hw, hk, hf, hr, args_nil, M.iter, iterOf, need]; done)
theorem iter_run {r ty : Rs} {vs : List (Val F)} (hm : assoc "iter" G.meths = none) (hr : eval G r s = .ok (.list vs) s) :
    eval G (.mcall r "iter" ty .nil) s = .ok (.list vs) s := by
  refine Eq.trans (lib_run M.iter hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_nil s) (rd_list _ _ _) (by kernel_rfl)) ?_
  rfl
theorem collect_run {r ty : Rs} {vs : List (Val F)} (hm : assoc "collect" G.meths = none) (hr : eval G r s = .ok (.list vs) s) :
    eval G (.mcall r "collect" ty .nil) s = .ok (.list vs) s := by
  refine Eq.trans (lib_run M.same hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_nil s) (rd_list _ _ _) (by kernel_rfl)) ?_
  rfl
theorem cloned_run {r ty : Rs} {vs : List (Val F)} (hm : assoc "cloned" G.meths = none) (hr : eval G r s = .ok (.list vs) s) :
    eval G (.mcall r "cloned" ty .nil) s = .ok (.list vs) s := by
  refine Eq.trans (lib_run M.same hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_nil s) (rd_list _ _ _) (by kernel_rfl)) ?_
  rfl
theorem len_run {r ty : Rs} {vs : List (Val F)} (hm : assoc "len" G.meths = none) (hr : eval G r s = .ok (.list vs) s) :
    eval G (.mcall r "len" ty .nil) s = .ok (usz vs.length) s := by
  refine Eq.trans (lib_run M.len hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_nil s) (rd_list _ _ _) (by kernel_rfl)) ?_
  rfl
theorem push_run {x : String} {ty as : Rs} {l : Nat} {vs us : List (Val F)} (hm : assoc "push" G.meths = none) (hx : find x s = some (l, .list vs))
    (hl : atLevel l s = some (.list vs)) (ha : args G as s = .ok [.val v] s) (hv : vs ++ [v] = us) (he : setLevel l (.list us) s = s') :
    eval G (.mcall (.var x) "push" ty as) s = .ok .unit s' := by
  have hw : isMutName "push" = true := by kernel_rfl
  have hf : assoc "push" (libMutMeths (F := F)) = some MM.push := by kernel_rfl
  have hp : Bridge.place G (.var x) s = .ok (some (l, [])) s := by simp [Bridge.place, hx, varPlace]
  have hr : readPl G.fm (l, []) s = some (.list vs) := by simp [readPl, hl, readP]
  have hu : writePl G.fm (l, []) (.list us) s = some s' := by simp [writePl, hl, writeP, he]
  have hk : keyed G.fm "push" (.list vs) [.val v] = true := by kernel_rfl
  simp [eval, hm, hw, hp, ha, hr, hf, hk, MM.push, hv, hu, need]

/-! ## Library methods with a closure

`e` writes the elements as values, `p` or `g` is what the closure computes, and `bs` are the variables that it binds. -/
section
variable {α β : Type} {r ty ps b : Rs}

theorem any_run (e : α → Val F) (xs : List α) (p : α → Bool) (bs : α → Env F) (hm : assoc "any" G.meths = none) (hr : eval G r s = .ok (.list (xs.map e)) s)
    (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x))) (hb : ∀ x ∈ xs, eval G b (bs x ++ s) = .ok (.bool (p x)) (bs x ++ s)) :
    eval G (.mcall r "any" ty (.cons (.clos ps b) .nil)) s = .ok (.bool (xs.any p)) s := by
  refine Eq.trans (lib_run M.any hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clos (args_nil s)) (rd_list _ _ _) (by kernel_rfl)) ?_
  exact (show anyF (clo G ps b) (xs.map e) s = _ from anyF_eq _ e p s xs fun x hx => clo_run (bs x) (hp x) (hb x hx))

theorem filter_run (e : α → Val F) (xs : List α) (p : α → Bool) (bs : α → Env F) (hm : assoc "filter" G.meths = none) (pure : isPure b = true)
    (hr : eval G r s = .ok (.list (xs.map e)) s) (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x)))
    (hb : ∀ x ∈ xs, eval G b (bs x ++ s) = .ok (.bool (p x)) (bs x ++ s)) :
    eval G (.mcall r "filter" ty (.cons (.clos ps b) .nil)) s = .ok (.list ((xs.filter p).map e)) s := by
  have ha : args G (.cons (.clos ps b) .nil) s = .ok [.fn true (clo G ps b)] s := by rw [args_clos (args_nil s), pure]
  refine Eq.trans (lib_run M.filter hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr ha (rd_list _ _ _) (by kernel_rfl)) ?_
  show (splitF (clo G ps b) (xs.map e) s).lazy.bind (fun q s => Res.ok (Val.list q.1) s) = _
  rw [splitF_eq _ e p s xs fun x hx => clo_run (bs x) (hp x) (hb x hx)]
  rfl

theorem catOptions_map (e : β → Val F) (os : List (Option β)) : catOptions (os.map (optV e)) = some ((os.filterMap id).map e) := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp [catOptions, ih]
theorem filterMap_run (e : α → Val F) (d : β → Val F) (xs : List α) (g : α → Option β) (bs : α → Env F) (hm : assoc "filter_map" G.meths = none)
    (pure : isPure b = true) (hr : eval G r s = .ok (.list (xs.map e)) s) (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x)))
    (hb : ∀ x ∈ xs, eval G b (bs x ++ s) = .ok (optV d (g x)) (bs x ++ s)) :
    eval G (.mcall r "filter_map" ty (.cons (.clos ps b) .nil)) s = .ok (.list ((xs.filterMap g).map d)) s := by
  have ha : args G (.cons (.clos ps b) .nil) s = .ok [.fn true (clo G ps b)] s := by rw [args_clos (args_nil s), pure]
  refine Eq.trans (lib_run M.filterMap hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr ha (rd_list _ _ _) (by kernel_rfl)) ?_
  show (mapF (clo G ps b) (xs.map e) s).lazy.bind (fun us s => need ((catOptions us).map Val.list) s "filter_map") = _
  rw [mapF_eq _ e g (optV d) s xs fun x hx => clo_run (bs x) (hp x) (hb x hx)]
  show need ((catOptions ((xs.map g).map (optV d))).map Val.list) s "filter_map" = _
  rw [catOptions_map, List.filterMap_map]
  rfl

theorem someAnd_run (e : α → Val F) (o : Option α) (p : α → Bool) (bs : α → Env F) (hm : assoc "is_some_and" G.meths = none) (hr : eval G r s = .ok (optV e o) s)
    (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x))) (hb : ∀ x, o = some x → eval G b (bs x ++ s) = .ok (.bool (p x)) (bs x ++ s)) :
    eval G (.mcall r "is_some_and" ty (.cons (.clos ps b) .nil)) s = .ok (.bool (o.any p)) s := by
  refine Eq.trans (lib_run M.isSomeAnd hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clos (args_nil s)) (rd_optV _ _ _ _) (by kernel_rfl)) ?_
  cases o with
  | none => rfl
  | some x => exact clo_run (bs x) (hp x) (hb x rfl)
theorem optFilter_run (e : α → Val F) (o : Option α) (p : α → Bool) (bs : α → Env F) (hm : assoc "filter" G.meths = none) (hr : eval G r s = .ok (optV e o) s)
    (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x))) (hb : ∀ x, o = some x → eval G b (bs x ++ s) = .ok (.bool (p x)) (bs x ++ s)) :
    eval G (.mcall r "filter" ty (.cons (.clos ps b) .nil)) s = .ok (optV e (o.filter p)) s := by
  refine Eq.trans (lib_run M.filter hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clos (args_nil s)) (rd_optV _ _ _ _) (by kernel_rfl)) ?_
  cases o with
  | none => rfl
  | some x =>
    show (clo G ps b [e x] s).bind (fun b s => (asBool b s).bind fun b s => Res.ok (if b then Val.some (e x) else Val.none) s) = _
    rw [clo_run (bs x) (hp x) (hb x rfl)]
    cases h : p x <;> simp [asBool, Option.filter, h]
theorem optMap_run (e : α → Val F) (d : β → Val F) (o : Option α) (g : α → β) (bs : α → Env F) (hm : assoc "map" G.meths = none) (hr : eval G r s = .ok (optV e o) s)
    (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x))) (hb : ∀ x, o = some x → eval G b (bs x ++ s) = .ok (d (g x)) (bs x ++ s)) :
    eval G (.mcall r "map" ty (.cons (.clos ps b) .nil)) s = .ok (optV d (o.map g)) s := by
  refine Eq.trans (lib_run M.map hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clos (args_nil s)) (rd_optV _ _ _ _) (by kernel_rfl)) ?_
  cases o with
  | none => rfl
  | some x =>
    show (clo G ps b [e x] s).bind (fun u s => Res.ok (Val.some u) s) = _
    rw [clo_run (bs x) (hp x) (hb x rfl)]
    rfl

theorem foldF_run {σ : Type} (f : Fun F) (e : α → Val F) (d : σ → Val F) (step : σ → α → σ) (s : Env F) (h : ∀ t x, f [d t, e x] s = .ok (d (step t x)) s)
    (xs : List α) (t : σ) : foldF f (d t) (xs.map e) s = .ok (d (xs.foldl step t)) s := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, foldF, h, bind_ok, List.foldl_cons, ih]
theorem fold_run {σ : Type} {z : Rs} (e : α → Val F) (d : σ → Val F) (step : σ → α → σ) (xs : List α) (t : σ) (bs : σ → α → Env F) (hm : assoc "fold" G.meths = none)
    (h1 : ∀ x, z = .var x → False) (h2 : ∀ p b, z = .clos p b → False) (hr : eval G r s = .ok (.list (xs.map e)) s) (hz : eval G z s = .ok (d t) s)
    (hp : ∀ t x, bindPats G.fm s ps [d t, e x] = some (some (bs t x))) (hb : ∀ t x, eval G b (bs t x ++ s) = .ok (d (step t x)) (bs t x ++ s)) :
    eval G (.mcall r "fold" ty (.cons z (.cons (.clos ps b) .nil))) s = .ok (d (xs.foldl step t)) s := by
  refine Eq.trans (lib_run M.fold hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_val h1 h2 hz (args_clos (args_nil s))) (rd_list _ _ _) (by kernel_rfl)) ?_
  exact (show foldF (clo G ps b) (d t) (xs.map e) s = _ from foldF_run _ e d step s (fun t x => clo_run (bs t x) (hp t x) (hb t x)) xs t)
end

/-! ## Loops -/

/-- One turn of `for p in .. { b }`. -/
def turn (G : Ctx F) (p b : Rs) : Val F → Env F → Res F (Val F) := fun v s => match bindPat G.fm s p v with
  | .some (.some bs) => Res.pop s.length (eval G b (bs ++ s))
  | _ => .stuck "for"
theorem for_run {p it b : Rs} {vs : List (Val F)} (hi : eval G it s = .ok v s) (hv : iterOf G.fm s v = some vs) (hl : forLoop (turn G p b) vs s = .ok .unit s') :
    eval G (.forE p it b) s = .ok .unit s' := by
  have e : eval G (.forE p it b) s = (eval G it s).bind fun v s => match iterOf G.fm s v with
      | .some vs => forLoop (turn G p b) vs s
      | .none => .stuck "for" := by
    first | rfl | (simp only [eval, turn]; done)
  rw [e, hi, bind_ok, hv]
  exact hl

/-! ## Functions -/

/-- A call ends with what the body ends with, by `return` or at its end. -/
theorem callFn_run {self n : String} {ps rt body : Rs} {as : List (Arg F)} {e : List (String × Val F)} (h1 : argsOk as = true)
    (h2 : frame G.fm s ps as = some (e, [])) (h3 : eval { G with clos := [], self := self } body e.reverse = .ok v s' ∨
      eval { G with clos := [], self := self } body e.reverse = .ret v s') (h4 : copyOut G.fm s' 0 ps as s = some s) :
    callFn G self (.fn n ps rt body) as s = .ok (coerceF G.fm rt v) s := by
  unfold callFn
  simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false, h2]
  rcases h3 with h | h <;> simp only [h, h4, need, bind_ok]

/-! ## Numbers -/

theorem eq_run (fm : FloatModel F) (a b : Nat) (s : Env F) : binop fm "==" (usz a) (usz b) s = .ok (.bool (decide (a = b))) s := by
  have e : binop fm "==" (usz a) (usz b) s = need ((valEq fm (usz a) (usz b)).map Val.bool) s "==" := by kernel_rfl
  rw [e, eq_usz]; rfl
theorem lt_run (fm : FloatModel F) (a b : Nat) (s : Env F) : binop fm "<" (usz a) (usz b) s = .ok (.bool (decide (a < b))) s := by
  have e : binop fm "<" (usz a) (usz b) s = arithL fm "<" (usz a) (usz b) s := by kernel_rfl
  rw [e, lt_usz]
theorem ge_run (fm : FloatModel F) (a b : Nat) (s : Env F) : binop fm ">=" (usz a) (usz b) s = .ok (.bool (decide (b ≤ a))) s := by
  have e : binop fm ">=" (usz a) (usz b) s = arithL fm ">=" (usz a) (usz b) s := by kernel_rfl
  have g : arithL fm ">=" (usz a) (usz b) s = .ok (.bool (decide (b ≤ a))) s := by
    rw [usz, usz, arithL_nat _ _ _ _ _ _ _ (by simp)]; simp [arith, unify]
  rw [e, g]
theorem pos_run (fm : FloatModel F) (n : Nat) (s : Env F) : binop fm ">" (usz n) (.int .lit 0) s = .ok (.bool (decide (0 < n))) s := by
  have e : binop fm ">" (usz n) (.int .lit 0) s = arithL fm ">" (usz n) (.int .lit 0) s := by kernel_rfl
  rw [e, LateSelectionProof.pos_usz]

/-! ## The methods of the context -/

theorem contains_run {x : String} {ty as : Rs} {l : Nat} {vs : List (Val F)} {k : Val F} {b : Bool} (hm : assoc "contains" G.meths = some (false, containsMeth G.fm))
    (hx : find x s = some (l, .set vs)) (ha : args G as s = .ok [.val k] s) (hk : hasKey G.fm k vs = some b) :
    eval G (.mcall (.var x) "contains" ty as) s = .ok (.bool b) s := by
  refine Eq.trans (meth_run hm (var_run hx) ha (rd_set _ _ _)) ?_
  show need ((hasKey G.fm k vs).map Val.bool) s "contains" = _
  rw [hk]; rfl
theorem insert_run {x : String} {ty as : Rs} {l : Nat} {vs us : List (Val F)} {k : Val F} {b : Bool} (hm : assoc "insert" G.meths = some (true, insertMeth G.fm))
    (hx : find x s = some (l, .set vs)) (hl : atLevel l s = some (.set vs)) (ha : args G as s = .ok [.val k] s) (hk : hasKey G.fm k vs = some b)
    (hv : vs ++ [k] = us) (he : setLevel l (.set us) s = s') : eval G (.mcall (.var x) "insert" ty as) s = .ok (.bool !b) s' := by
  refine Eq.trans (mut_run hm (by kernel_rfl) hx rfl ha) ?_
  have hr : readPl G.fm (l, []) s = some (.set vs) := by simp [readPl, hl, readP]
  have hu : writePl G.fm (l, []) (.set us) s = some s' := by simp [writePl, hl, writeP, he]
  simp only [insertMeth, hr, hk, hv, hu, need, bind_ok]
theorem extend_run {x : String} {ty as : Rs} {l : Nat} {u : Val F} {us : List (Val F)} (hm : assoc "extend" G.meths = some (true, extendMeth G.fm))
    (hx : find x s = some (l, v)) (hp : varPlace l v = (l, [])) (hl : atLevel l s = some v) (ha : args G as s = .ok [.val w] s) (hi : iterOf G.fm s w = some us)
    (hv : addAll v us = some u) (he : setLevel l u s = s') : eval G (.mcall (.var x) "extend" ty as) s = .ok .unit s' := by
  refine Eq.trans (mut_run hm (by kernel_rfl) hx hp ha) ?_
  have hr : readPl G.fm (l, []) s = some v := by simp [readPl, hl, readP]
  have hu : writePl G.fm (l, []) u s = some s' := by simp [writePl, hl, writeP, he]
  simp only [extendMeth, hr, Option.bind_some, hi, hv, hu, need, bind_ok]

section
variable {α : Type} [DecidableEq α]
theorem hasKey_map (fm : FloatModel F) (e : α → Val F) (h : ∀ a b, sameKey fm (e a) (e b) = some (decide (a = b))) (xs : List α) (k : α) :
    hasKey fm (e k) (xs.map e) = some (used xs k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, hasKey, h, ih, used, List.any_cons]
omit [DecidableEq α] in
theorem addAll_set (e : α → Val F) (xs ys : List α) : addAll (.set (xs.map e)) (ys.map e) = some (.set ((xs ++ ys).map e)) := by
  rw [List.map_append]; rfl
omit [DecidableEq α] in
theorem addAll_list (e : α → Val F) (xs ys : List α) : addAll (.list (xs.map e)) (ys.map e) = some (.list ((xs ++ ys).map e)) := by
  rw [List.map_append]; rfl
omit [DecidableEq α] in
theorem snoc_map (e : α → Val F) (xs : List α) (k : α) : xs.map e ++ [e k] = (xs ++ [k]).map e := by rw [List.map_append]; rfl
end

theorem key_nat (fm : FloatModel F) (a b : Nat) : sameKey fm (u64 a) (u64 b) = some (decide (a = b)) := by
  show valEq fm (u64 a) (u64 b) = _
  simp [u64, valEq, unify, Int.natCast_inj]
theorem key_str (fm : FloatModel F) (a b : String) : sameKey fm (.str a) (.str b) = some (decide (a = b)) := rfl
theorem key_code (fm : FloatModel F) (a b : List Int) : sameKey fm (codesV a) (codesV b) = some (decide (a = b)) := by
  show sameAll fm (a.map i32V) (b.map i32V) = _
  induction a generalizing b with
  | nil => cases b <;> simp [sameAll]
  | cons x a ih =>
    cases b with
    | nil => simp [sameAll]
    | cons y b =>
      have e : valEq fm (i32V x) (i32V y) = some (decide (x = y)) := by simp [i32V, valEq, unify]
      simp only [List.map_cons, sameAll, e, ih]
      by_cases h1 : x = y <;> by_cases h2 : a = b <;> simp [h1, h2]

end CarouselSelectionProof
