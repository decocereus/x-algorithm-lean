import CarouselSelectionProof.Take
import TopicFilterProof.Context

/-!
# Rules for the forms of the two texts

One rule for each form: what `Bridge.eval` gives for it if it gives this for its parts. Most are from `CarouselSelectionProof/Steps.lean`. This file adds what those do not
have, and what the linked functions of `Context.lean` compute on encoded values.
-/
namespace TopicFilter
open Bridge
open CarouselSelectionProof (let_var last_run blk_run clo args_clos clo_run lib_run rd_list arm_if args_nil args_var addr_run var_run)
variable {F : Type} {G : Ctx F} {s s' u : Env F} {v w : Val F}

/-! ## Stacks -/

theorem pop_one (a : String × Val F) (s : Env F) : popTo s.length (a :: s) = s := popTo_append [a] s
theorem pop_two (a b : String × Val F) (s : Env F) : popTo s.length (a :: b :: s) = s := popTo_append [a, b] s
theorem pop_three (a b c : String × Val F) (s : Env F) : popTo s.length (a :: b :: c :: s) = s := popTo_append [a, b, c] s
theorem pop_four (a b c d : String × Val F) (s : Env F) : popTo s.length (a :: b :: c :: d :: s) = s := popTo_append [a, b, c, d] s

theorem find_top (x : String) (v : Val F) (s : Env F) : find x ((x, v) :: s) = some (s.length, v) := by simp [find]
theorem find_over {x y : String} (h : y ≠ x) (v : Val F) (s : Env F) : find x ((y, v) :: s) = find x s := by simp [find, h]
theorem var_top (x : String) (v : Val F) (s : Env F) : eval G (.var x) ((x, v) :: s) = .ok v ((x, v) :: s) := var_run (find_top x v s)
theorem args_top (x : String) (v : Val F) (s : Env F) : args G (.cons (.var x) .nil) ((x, v) :: s) = .ok [.val v] ((x, v) :: s) :=
  args_var (find_top x v s) (args_nil _)
/-- The argument `&x`. -/
theorem args_ref {x : String} {l : Nat} (h : find x s = some (l, v)) : args G (.cons (.addr (.var x)) .nil) s = .ok [.val v] s :=
  CarouselSelectionProof.args_val (by intro _ g; cases g) (by intro _ _ g; cases g) (Eq.trans (addr_run _) (var_run h)) (args_nil _)

/-! ## Statements -/

def isLet : Rs → Bool
  | .letS .. => true
  | _ => false
theorem not_let {e : Rs} (h : isLet e = false) : ∀ p t i l, e = .letS p t i l → False := by
  intro p t i l g
  rw [g] at h
  exact Bool.noConfusion (show true = false from h)

/-- The last expression of a block. -/
theorem stmt_last {e : Rs} (h : isLet e = false) : stmts G (.cons e .nil) s = eval G e s := last_run (not_let h) s
/-- An expression with a statement after it. -/
theorem stmt_next {e h t : Rs} (hl : isLet e = false) (he : eval G e s = .ok v s') : stmts G (.cons e (.cons h t)) s = stmts G (.cons h t) s' := by
  have e1 : stmts G (.cons e (.cons h t)) s = (eval G e s).bind fun _ s => stmts G (.cons h t) s := by
    have no := not_let hl
    cases e <;> first | rfl | exact (no _ _ _ _ rfl).elim
  rw [e1, he, bind_ok]
/-- `let x = i;` -/
theorem let_plain {x : String} {i els t : Rs} (hi : eval G i s = .ok v s) : stmts G (.cons (.letS (.var x) .nil i els) t) s = stmts G t ((x, v) :: s) :=
  let_var hi rfl

theorem blk_to {ss : Rs} (h : stmts G ss s = .ok v s') (hp : popTo s.length s' = u) : eval G (.blk ss) s = .ok v u := by
  rw [blk_run, h]
  exact congrArg (Res.ok v) hp

theorem ite_run (c x y : Rs) (s : Env F) : eval G (.ite c x y) s =
    Res.pop s.length ((eval G c s).bind fun b s' => (asBool b s').bind fun b s' => if b then eval G x s' else eval G y (popTo s.length s')) := by
  first | rfl | (simp only [eval]; done)
/-- `if` with a test that holds. The test may bind names. -/
theorem ite_yes {c x y : Rs} {t : Env F} (hc : eval G c s = .ok (.bool true) s') (hx : eval G x s' = .ok v u) (hp : popTo s.length u = t) :
    eval G (.ite c x y) s = .ok v t := by
  rw [ite_run, hc]
  simp only [bind_ok, asBool, ite_true, hx, Res.pop, hp]
theorem ite_no {c x y : Rs} {t : Env F} (hc : eval G c s = .ok (.bool false) s') (hs : popTo s.length s' = s) (hy : eval G y s = .ok v u)
    (hp : popTo s.length u = t) : eval G (.ite c x y) s = .ok v t := by
  rw [ite_run, hc]
  simp only [bind_ok, asBool, Bool.false_eq_true, ite_false, hs, hy, Res.pop, hp]

/-! ## Expressions -/

theorem not_run {a : Rs} {b : Bool} (h : eval G a s = .ok (.bool b) s') : eval G (.not a) s = .ok (.bool !b) s' := by
  have e : eval G (.not a) s = (eval G a s).bind fun x s => (asBool x s).bind fun x s => Res.ok (Val.bool !x) s := by
    first | rfl | (simp only [eval]; done)
  rw [e, h] <;> rfl

/-- The arm of a `match` whose pattern fits and that has no test. -/
theorem arm_yes {p b t : Rs} (bs : Env F) (h : bindPat G.fm s p w = some (some bs)) (hb : eval G b (bs ++ s) = .ok v (bs ++ s)) :
    arms G (.cons (.arm p .nil b) t) w s = .ok v s := by
  have e : arms G (.cons (.arm p .nil b) t) w s = Res.pop s.length (eval G b (bs ++ s)) := by
    first | (simp only [arms, h]; done) | (simp [arms, h]; done)
  rw [e, hb]
  exact congrArg (Res.ok v) (popTo_append bs s)
/-- The arm of a `match` whose pattern fits and whose test fails. -/
theorem arm_skip {p g b t : Rs} (bs : Env F) (hg : g ≠ .nil) (h : bindPat G.fm s p w = some (some bs)) (hx : eval G g (bs ++ s) = .ok (.bool false) (bs ++ s)) :
    arms G (.cons (.arm p g b) t) w s = arms G t w s := (arm_if bs hg h hx).trans (ite_eq_right Bool.false_ne_true)
/-- The arm of a `match` whose pattern fits and whose test holds. -/
theorem arm_take {p g b t : Rs} (bs : Env F) (hg : g ≠ .nil) (h : bindPat G.fm s p w = some (some bs)) (hx : eval G g (bs ++ s) = .ok (.bool true) (bs ++ s))
    (hb : eval G b (bs ++ s) = .ok v (bs ++ s)) : arms G (.cons (.arm p g b) t) w s = .ok v s := by
  have yes : true = true := rfl
  rw [arm_if bs hg h hx, ite_eq_left yes, hb]
  exact congrArg (Res.ok v) (popTo_append bs s)

/-! ## Library methods with a closure -/

/-- A closure that may leave by `return`. -/
theorem clo_out {ps b : Rs} {vs : List (Val F)} (bs : Env F) (hp : bindPats G.fm s ps vs = some (some bs)) (hb : (eval G b (bs ++ s)).unret = .ok v (bs ++ s)) :
    clo G ps b vs s = .ok v s := by
  unfold clo
  rw [hp]
  show ((eval G b (bs ++ s)).unret).pop s.length = _
  rw [hb]
  exact congrArg (Res.ok v) (popTo_append bs s)

section
variable {α : Type} {r ty ps b : Rs}

/-- `any` with a closure that may leave by `return`. -/
theorem any_out (e : α → Val F) (xs : List α) (p : α → Bool) (bs : α → Env F) (hm : assoc "any" G.meths = none) (hr : eval G r s = .ok (.list (xs.map e)) s)
    (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x))) (hb : ∀ x ∈ xs, (eval G b (bs x ++ s)).unret = .ok (.bool (p x)) (bs x ++ s)) :
    eval G (.mcall r "any" ty (.cons (.clos ps b) .nil)) s = .ok (.bool (xs.any p)) s := by
  refine Eq.trans (lib_run M.any hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clos (args_nil s)) (rd_list _ _ _) (by kernel_rfl)) ?_
  exact (show anyF (clo G ps b) (xs.map e) s = _ from anyF_eq _ e p s xs fun x hx => clo_out (bs x) (hp x) (hb x hx))

theorem all_run (e : α → Val F) (xs : List α) (p : α → Bool) (bs : α → Env F) (hm : assoc "all" G.meths = none) (hr : eval G r s = .ok (.list (xs.map e)) s)
    (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x))) (hb : ∀ x ∈ xs, eval G b (bs x ++ s) = .ok (.bool (p x)) (bs x ++ s)) :
    eval G (.mcall r "all" ty (.cons (.clos ps b) .nil)) s = .ok (.bool (xs.all p)) s := by
  refine Eq.trans (lib_run M.all hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clos (args_nil s)) (rd_list _ _ _) (by kernel_rfl)) ?_
  exact (show allF (clo G ps b) (xs.map e) s = _ from allF_eq _ e p s xs fun x hx => clo_run (bs x) (hp x) (hb x hx))

/-- `partition` keeps the order on both sides. -/
theorem partition_run (e : α → Val F) (xs : List α) (p : α → Bool) (bs : α → Env F) (hm : assoc "partition" G.meths = none)
    (hr : eval G r s = .ok (.list (xs.map e)) s) (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x)))
    (hb : ∀ x ∈ xs, eval G b (bs x ++ s) = .ok (.bool (p x)) (bs x ++ s)) :
    eval G (.mcall r "partition" ty (.cons (.clos ps b) .nil)) s =
      .ok (.tup [.list ((xs.filter p).map e), .list ((xs.filter fun x => !p x).map e)]) s := by
  refine Eq.trans (lib_run M.partition hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_clos (args_nil s)) (rd_list _ _ _) (by kernel_rfl)) ?_
  exact congrArg (fun q : Res F (List (Val F) × List (Val F)) => q.bind fun q s => Res.ok (Val.tup [Val.list q.1, Val.list q.2]) s)
    (splitF_eq (clo G ps b) e p s xs fun x hx => clo_run (bs x) (hp x) (hb x hx))

theorem same_map (l : List α) : l.map (fun x => x) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

/-- `map` with a closure that has no effect. -/
theorem map_run (e d : α → Val F) (xs : List α) (bs : α → Env F) (hm : assoc "map" G.meths = none) (pure : isPure b = true)
    (hr : eval G r s = .ok (.list (xs.map e)) s) (hp : ∀ x, bindPats G.fm s ps [e x] = some (some (bs x)))
    (hb : ∀ x ∈ xs, eval G b (bs x ++ s) = .ok (d x) (bs x ++ s)) :
    eval G (.mcall r "map" ty (.cons (.clos ps b) .nil)) s = .ok (.list (xs.map d)) s := by
  have ha : args G (.cons (.clos ps b) .nil) s = .ok [.fn true (clo G ps b)] s := by rw [args_clos (args_nil s), pure]
  have hf : mapF (clo G ps b) (xs.map e) s = .ok ((xs.map fun x => x).map d) s :=
    mapF_eq (clo G ps b) e (fun x => x) d s xs fun x hx => clo_run (bs x) (hp x) (hb x hx)
  rw [same_map] at hf
  refine Eq.trans (lib_run M.map hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr ha (rd_list _ _ _) (by kernel_rfl)) ?_
  exact congrArg (fun q : Res F (List (Val F)) => q.lazy.bind fun us s => Res.ok (Val.list us) s) hf
end

theorem copied_run {r ty : Rs} {vs : List (Val F)} (hm : assoc "copied" G.meths = none) (hr : eval G r s = .ok (.list vs) s) :
    eval G (.mcall r "copied" ty .nil) s = .ok (.list vs) s := by
  refine Eq.trans (lib_run M.same hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_nil s) (rd_list _ _ _) (by kernel_rfl)) ?_
  rfl

theorem forLoop_unit (f : Val F → Env F → Res F (Val F)) (vs : List (Val F)) (s : Env F) (h : ∀ v ∈ vs, f v s = .ok .unit s) : forLoop f vs s = .ok .unit s := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [forLoop, h v List.mem_cons_self]
    exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)

/-! ## Lists of topics -/

section
variable (fm : FloatModel F)

theorem ids_contains (l : List Int) (t : Int) : containsV fm (l.map idV) (idV t) = l.contains t := contains_map fm idV (fun a b => eqTrue_int fm .i64 a b) l t
theorem id_eq (a b : Int) : valEq fm (idV a) (idV b) = some (decide (a = b)) := by simp [idV, valEq, unify]
theorem ids_ok (l : List Int) (t : Int) : keysOk fm (l.map idV) (idV t) = true :=
  keysOk_map fm idV (fun a b => by rw [id_eq fm a b] <;> rfl) l t
theorem ids_all_ok (a b : List Int) : (a.map (idV (F := F))).all (keysOk fm (b.map idV)) = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hv
  exact ids_ok fm b n
theorem map_join {α β : Type} (f : α → β) (a b : List α) : a.map f ++ b.map f = (a ++ b).map f := by rw [List.map_append]

/-- `set.contains(&t)` -/
theorem in_set {r ty as : Rs} {l : List Int} {t : Int} (hm : assoc "contains" G.meths = none) (hr : eval G r s = .ok (setV l) s)
    (ha : args G as s = .ok [.val (idV t)] s) : eval G (.mcall r "contains" ty as) s = .ok (.bool (l.contains t)) s := by
  have hk : keyed G.fm "contains" (setV l) [.val (idV t)] = true := Eq.trans (b := keysOk G.fm (l.map idV) (idV t)) (by kernel_rfl) (ids_ok G.fm l t)
  refine Eq.trans (lib_run M.contains (w := setV l) hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr ha rfl hk) ?_
  show Res.ok (Val.bool (containsV G.fm (l.map idV) (idV t))) s = _
  rw [ids_contains]
/-- `slice.contains(&t)` -/
theorem in_list {r ty as : Rs} {l : List Int} {t : Int} (hm : assoc "contains" G.meths = none) (hr : eval G r s = .ok (idsV l) s)
    (ha : args G as s = .ok [.val (idV t)] s) : eval G (.mcall r "contains" ty as) s = .ok (.bool (l.contains t)) s := by
  have hk : keyed G.fm "contains" (idsV l) [.val (idV t)] = true := Eq.trans (b := keysOk G.fm (l.map idV) (idV t)) (by kernel_rfl) (ids_ok G.fm l t)
  refine Eq.trans (lib_run M.contains (w := idsV l) hm (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr ha rfl hk) ?_
  show Res.ok (Val.bool (containsV G.fm (l.map idV) (idV t))) s = _
  rw [ids_contains]

/-! ## The linked functions -/

theorem ids_back (l : List Int) : idsOf (l.map (idV (F := F))) = some l := by
  induction l with
  | nil => rfl
  | cons t l ih => exact congrArg (Option.map (t :: ·)) ih

theorem expand_ok (T : Topics) (l : List Int) (s : Env F) : expandFn T [.val (setV l)] s = .ok (setV (T.expand l)) s := by
  show need ((idsOf (l.map idV)).map fun l => setV (T.expand l)) s "expand" = _
  rw [ids_back] <;> rfl

theorem filter_ids (b a : List Int) : (a.map idV).filter (fun x => !containsV fm (b.map idV) x) = (a.filter fun t => !b.contains t).map idV := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    simp only [List.map_cons, List.filter_cons, ids_contains, ih]
    cases b.contains t <;> rfl
/-- What `difference` gives, as a list. -/
theorem difference_ok (a b : List Int) (s : Env F) : difference fm [.val (setV a), .val (setV b)] s = .ok (idsV (a.filter fun t => !b.contains t)) s := by
  show (if (a.map idV).all (keysOk fm (b.map idV)) then Res.ok (Val.list ((a.map idV).filter fun x => !containsV fm (b.map idV) x)) s
    else Res.stuck "difference") = _
  rw [ite_eq_left (ids_all_ok fm a b)]
  exact congrArg (fun l => Res.ok (Val.list l) s) (filter_ids fm b a)

/-- One entry of the map of supertopics. -/
def entry (T : Topics) (t : Int) : Val F := .tup [idV t, setV (T.supertopic t)]
/-- Every entry of a topic has the same value, so it does not matter which of two counts. -/
theorem last_entry (T : Topics) (k : Int) (l : List Int) :
    (lastOf fm (idV k) (l.map (entry T)) = some none ∧ k ∉ l) ∨ lastOf fm (idV k) (l.map (entry T)) = some (some (setV (T.supertopic k))) := by
  induction l with
  | nil => exact .inl ⟨rfl, List.not_mem_nil⟩
  | cons a l ih =>
    have step : lastOf fm (idV k) ((a :: l).map (entry T)) =
        (valEq fm (idV a) (idV k)).bind fun same => (lastOf fm (idV k) (l.map (entry T))).map fun later => pick later same (setV (T.supertopic a)) := by kernel_rfl
    rw [id_eq] at step
    rcases ih with ⟨h, no⟩ | h
    · by_cases same : a = k
      · refine .inr ?_
        rw [step, h, decide_eq_true same, same] <;> rfl
      · refine .inl ⟨?_, fun m => (List.mem_cons.mp m).elim (fun e => same e.symm) no⟩
        rw [step, h, decide_eq_false same] <;> rfl
    · refine .inr ?_
      rw [step, h] <;> rfl
/-- `supertopic_expanded.get(&t)` finds every topic of the request. -/
theorem get_ok (T : Topics) (l : List Int) {k : Int} (h : k ∈ l) (s : Env F) :
    mapGet fm [.val (.list (l.map (entry T))), .val (idV k)] s = .ok (.some (setV (T.supertopic k))) s := by
  have e : lastOf fm (idV k) (l.map (entry T)) = some (some (setV (T.supertopic k))) := (last_entry fm T k l).elim (fun g => absurd h g.2) id
  show need ((lastOf fm (idV k) (l.map (entry T))).map (optV fun v => v)) s "get" = _
  rw [e] <;> rfl

/-! ## The three questions about the request -/

theorem topic_helper (q : Ask F) (s : Env F) : helper fm Src.isTopicRequest [.val q.enc] s = .ok (.bool !q.topics.isEmpty) s := by
  have e : helper fm Src.isTopicRequest [.val q.enc] s = .ok (.bool !(q.topics.map (idV (F := F))).isEmpty) s := by kernel_rfl
  rw [e, List.isEmpty_map]
theorem excluded_helper (q : Ask F) (s : Env F) : helper fm Src.hasExcludedTopics [.val q.enc] s = .ok (.bool !q.excluded.isEmpty) s := by
  have e : helper fm Src.hasExcludedTopics [.val q.enc] s = .ok (.bool !(q.excluded.map (idV (F := F))).isEmpty) s := by kernel_rfl
  rw [e, List.isEmpty_map]
theorem bulk_helper (q : Ask F) (s : Env F) : helper fm Src.isBulkTopicRequest [.val q.enc] s = .ok (.bool (decide (6 < q.topics.length))) s := by
  have e : helper fm Src.isBulkTopicRequest [.val q.enc] s =
      .ok (.bool (decide (((6 : Nat) : Int) < (((q.topics.map (idV (F := F))).length : Nat) : Int)))) s := by kernel_rfl
  have n : decide (((6 : Nat) : Int) < (((q.topics.map (idV (F := F))).length : Nat) : Int)) = decide (6 < q.topics.length) := by
    rw [List.length_map]
    exact decide_eq_decide.mpr Int.ofNat_lt
  rw [e, n]
end

/-! ## Membership -/

theorem contains_filter (l : List Int) (p : Int → Bool) (t : Int) : (l.filter p).contains t = (l.contains t && p t) :=
  Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (List.mem_filter.trans ((and_congr List.contains_iff_mem Iff.rfl).symm.trans Bool.and_eq_true_iff.symm)))

/-- `excluded` of a bulk request, as the filter builds it. -/
def Topics.others (T : Topics) (asked : List Int) : List Int := T.production.filter fun t => !(T.expand asked).contains t
theorem others_contains (T : Topics) (asked : List Int) : (T.others asked).contains = T.gone asked :=
  funext fun t => contains_filter T.production (fun t => !(T.expand asked).contains t) t

end TopicFilter
