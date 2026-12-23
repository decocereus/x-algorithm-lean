import HistoryProof.Link

/-!
One rule for each method of an iterator: if the receiver is a list and the closure computes a Lean function on its elements, the call computes the function of
lists. They hold in every context `C` that links the method in question, and for every closure body.
-/
namespace HistoryProof
open Bridge hiding asU64
variable {F α β : Type} {C : Ctx F} {x : String} {body r t : Rs} {s : Env F} {d : α → Val F} {l : List α}

theorem mapM_asI64 (l : List Int) : (l.map (i64V (F := F))).mapM asI64 = .some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [asI64, i64V, ih]

theorem fits_i64 {n : Int} (h : -2^63 ≤ n ∧ n < 2^63) : (mkInt .i64 n : Option (Val F)) = .some (.int .i64 n) := by
  unfold mkInt; rw [ite_eq_left]; simpa [IntTy.lo, IntTy.hi] using h

theorem wrap_small {n : Nat} (h : n < 2^32) : wrap .i64 (n : Int) = n := by
  have : ((n : Int) - IntTy.i64.lo) % (IntTy.i64.hi - IntTy.i64.lo) = n + 9223372036854775808 := by
    show ((n : Int) - -9223372036854775808) % 18446744073709551616 = _; omega
  show _ % _ + (-9223372036854775808 : Int) = _
  rw [this]; omega

theorem wrap_u64 (i : Int) : wrap .u64 i = (asU64 i : Nat) := by
  show (i - 0) % (18446744073709551616 - 0) + 0 = ((i % 18446744073709551616).toNat : Int); omega

theorem flat_lists (fm : FloatModel F) (s : Env F) (f : α → List β) (e : β → Val F) (l : List α) :
    flat fm s (l.map fun a => listV e (f a)) = .some ((l.flatMap f).map e) := by
  have : (l.map fun a => listV e (f a)).mapM (iterOf fm s) = .some (l.map fun a => (f a).map e) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
  rw [flat, this]; simp [List.flatMap, List.map_flatten, Function.comp_def]

/-- `flat_map` with a closure that gives a list. -/
theorem flatMap_eq (fm : FloatModel F) (f : Fun F) (d : α → Val F) (g : α → List β) (e : β → Val F) (s : Env F) (l : List α)
    (h : ∀ a ∈ l, f [d a] s = .ok (listV e (g a)) s) :
    flatMap fm [.val (listV d l), .fn true f] s = .ok (listV e (l.flatMap g)) s := by
  have := mapF_eq f d (fun a => listV e (g a)) (fun v => v) s l h
  simp only [flatMap, listV] at this ⊢
  rw [this]
  simp only [Res.lazy, bind_ok, List.map_map]
  have := flat_lists fm s g e l
  simp only [listV] at this
  simp only [Function.comp_def, this, need, Option.map_some]

/-- What `args` makes of `|x| body`. -/
def clo (C : Ctx F) (x : String) (body : Rs) : Fun F := fun vs s₀ => match bindPats C.fm s₀ (.cons (.var x) .nil) vs with
  | .some (.some bs) => (eval C body (bs ++ s₀)).unret.pop s₀.length
  | _ => .stuck "closure parameters"

theorem args_clo (p : isPure body = true) : args C (.cons (.clos (.cons (.var x) .nil) body) .nil) s = .ok [.fn true (clo C x body)] s := by
  simp only [args, p, bind_ok]; rfl

theorem clo_run {v w : Val F} (h : eval C body ((x, v) :: s) = .ok w ((x, v) :: s)) : clo C x body [v] s = .ok w s := by
  simp only [clo, bindPats, bindPat, Bind.seq, List.nil_append, List.cons_append, h, Res.unret, Res.pop, popTo_cons]

theorem args_nil : args C .nil s = .ok [] s := by simp only [args]

theorem rd_list (fm : FloatModel F) (s : Env F) (vs : List (Val F)) : rd fm s (.list vs) = .some (.list vs) := rfl

/-- A linked method that reads its receiver. -/
theorem call_linked {m : String} {f : List (Arg F) → Env F → Res F (Val F)} {as : Rs} {vs : List (Val F)} {bs : List (Arg F)} (link : assoc m C.meths = .some (false, f))
    (hr : eval C r s = .ok (.list vs) s) (ha : args C as s = .ok bs s) : eval C (.mcall r m t as) s = f (.val (.list vs) :: bs) s := by
  simp only [eval, link, hr, ha, bind_ok, rd_list, need]

theorem eval_flatMap {e : β → Val F} {g : α → List β} (link : assoc "flat_map" C.meths = .some (false, flatMap C.fm)) (p : isPure body = true)
    (hr : eval C r s = .ok (listV d l) s) (h : ∀ a ∈ l, eval C body ((x, d a) :: s) = .ok (listV e (g a)) ((x, d a) :: s)) :
    eval C (.mcall r "flat_map" t (.cons (.clos (.cons (.var x) .nil) body) .nil)) s = .ok (listV e (l.flatMap g)) s := by
  rw [call_linked link hr (args_clo p)]
  exact flatMap_eq C.fm _ d g e s l fun a m => clo_run (h a m)

theorem eval_flatten {e : β → Val F} {l : List (List β)} (link : assoc "flatten" C.meths = .some (false, flatten C.fm))
    (hr : eval C r s = .ok (listV (listV e) l) s) : eval C (.mcall r "flatten" t .nil) s = .ok (listV e l.flatten) s := by
  rw [call_linked link hr args_nil]
  have : flat C.fm s (l.map (listV e)) = .some ((l.flatMap id).map e) := flat_lists C.fm s id e l
  rw [List.flatMap_id] at this
  simp only [flatten, this, listV]; rfl

/-- A library method of `Bridge`. -/
theorem call_lib {m : String} {f : Meth F} {as : Rs} {vs : List (Val F)} {bs : List (Arg F)} (link : assoc m C.meths = .none) (reads : isMutName m = false)
    (key : paramKey m as = .none) (lib : assoc m libMeths = .some f) (into : m ≠ "into_iter") (free : keyed C.fm m (.list vs) bs = true)
    (hr : eval C r s = .ok (.list vs) s) (ha : args C as s = .ok bs s) : eval C (.mcall r m t as) s = f C.fm (.list vs) bs s := by
  simp only [eval, link, reads, key, lib, hr, ha, bind_ok, rd_list, need, into, free, ite_true, ite_false, Bool.false_eq_true]

theorem eval_map {e : β → Val F} {g : α → β} (link : assoc "map" C.meths = .none) (p : isPure body = true)
    (hr : eval C r s = .ok (listV d l) s) (h : ∀ a ∈ l, eval C body ((x, d a) :: s) = .ok (e (g a)) ((x, d a) :: s)) :
    eval C (.mcall r "map" t (.cons (.clos (.cons (.var x) .nil) body) .nil)) s = .ok (listV e (l.map g)) s := by
  rw [call_lib (f := M.map) link (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clo p)]
  simp only [M.map, mapF_eq _ d g e s l fun a m => clo_run (h a m), Res.lazy, bind_ok]; rfl

theorem eval_filter {q : α → Bool} (link : assoc "filter" C.meths = .none) (p : isPure body = true)
    (hr : eval C r s = .ok (listV d l) s) (h : ∀ a ∈ l, eval C body ((x, d a) :: s) = .ok (.bool (q a)) ((x, d a) :: s)) :
    eval C (.mcall r "filter" t (.cons (.clos (.cons (.var x) .nil) body) .nil)) s = .ok (listV d (l.filter q)) s := by
  rw [call_lib (f := M.filter) link (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clo p)]
  simp only [M.filter, splitF_eq _ d q s l fun a m => clo_run (h a m), Res.lazy, bind_ok]; rfl

theorem eval_any {q : α → Bool} (link : assoc "any" C.meths = .none) (p : isPure body = true)
    (hr : eval C r s = .ok (listV d l) s) (h : ∀ a ∈ l, eval C body ((x, d a) :: s) = .ok (.bool (q a)) ((x, d a) :: s)) :
    eval C (.mcall r "any" t (.cons (.clos (.cons (.var x) .nil) body) .nil)) s = .ok (.bool (l.any q)) s := by
  rw [call_lib (f := M.any) link (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clo p)]
  exact anyF_eq _ d q s l fun a m => clo_run (h a m)

theorem cat_optV (e : β → Val F) (os : List (Option β)) : catOptions (os.map (optV e)) = .some ((os.filterMap id).map e) := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp [catOptions, ih]

theorem eval_filterMap {e : β → Val F} {g : α → Option β} (link : assoc "filter_map" C.meths = .none) (p : isPure body = true)
    (hr : eval C r s = .ok (listV d l) s) (h : ∀ a ∈ l, eval C body ((x, d a) :: s) = .ok (optV e (g a)) ((x, d a) :: s)) :
    eval C (.mcall r "filter_map" t (.cons (.clos (.cons (.var x) .nil) body) .nil)) s = .ok (listV e (l.filterMap g)) s := by
  rw [call_lib (f := M.filterMap) link (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clo p)]
  simp only [M.filterMap, mapF_eq _ d g (optV e) s l fun a m => clo_run (h a m), Res.lazy, bind_ok, cat_optV, need, Option.map_some, List.filterMap_map]; rfl

/-- `iter()`, `collect()` and `take(n)` on a list. -/
theorem eval_iter {vs : List (Val F)} (link : assoc "iter" C.meths = .none) (hr : eval C r s = .ok (.list vs) s) :
    eval C (.mcall r "iter" t .nil) s = .ok (.list vs) s := by
  rw [call_lib (f := M.iter) link (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr args_nil]; rfl
theorem eval_collect {vs : List (Val F)} (link : assoc "collect" C.meths = .none) (hr : eval C r s = .ok (.list vs) s) :
    eval C (.mcall r "collect" t .nil) s = .ok (.list vs) s := by
  rw [call_lib (f := M.same) link (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr args_nil]; rfl
theorem eval_intoIter {vs : List (Val F)} (link : assoc "into_iter" C.meths = .none) (hr : eval C r s = .ok (.list vs) s) :
    eval C (.mcall r "into_iter" t .nil) s = .ok (.list vs) s := by
  have h₁ : isMutName "into_iter" = false := by kernel_rfl
  have h₂ : assoc "into_iter" (libMeths (F := F)) = .some M.iter := by kernel_rfl
  have h₃ : paramKey "into_iter" .nil = .none := by kernel_rfl
  simp only [eval, link, h₁, h₂, h₃, hr, args, bind_ok, ite_true, ite_false, Bool.false_eq_true]; rfl

end HistoryProof
