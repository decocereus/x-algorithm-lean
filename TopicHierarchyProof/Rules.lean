import TopicHydrationProof.Rules
import TopicHierarchyProof.Shape

/-!
# Rules for the forms of these texts

Most rules are from `CarouselSelectionProof/Steps.lean` and `TopicFilterProof/Rules.lean`. This file adds a `match` on constants, an array of constants, `insert` into a set
and a loop that only adds to a set.
-/
namespace TopicHierarchy
open Bridge
open TopicFilter (idV idsV setV id_eq ids_contains ids_ok ids_back var_top args_top arm_yes arm_skip arm_take not_let)
open CarouselSelectionProof (path_run bin_run or_run args_nil args_val turn pop_over blk_last)
variable {F : Type} {G : Ctx F} {s s' u : Env F} {v w : Val F}

/-! ## Expressions -/

theorem arr_run {es : Rs} {as : List (Arg F)} {vs : List (Val F)} (ha : args G es s = .ok as s) (hv : vArgs as = some vs) : eval G (.arr es) s = .ok (.list vs) s := by
  first | (simp only [eval, ha, bind_ok, hv, Option.map_some, need]; done) | (simp [eval, ha, hv, need]; done)
theorem some_run {a : Rs} (h1 : ∀ x, a = .var x → False) (h2 : ∀ p b, a = .clos p b → False) (ha : eval G a s = .ok v s) :
    eval G (.call (.path "Some") (.cons a .nil)) s = .ok (.some v) s := by
  have one : args G (.cons a .nil) s = .ok [.val v] s := args_val h1 h2 ha (args_nil s)
  have vals : vArgs [Arg.val v] = some [v] := rfl
  simp [eval, one, vals]

theorem vals_back {α : Type} (e : α → Val F) (l : List α) : vArgs (l.map fun x => .val (e x)) = some (l.map e) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (Option.map (e x :: ·)) ih

/-- `[Self::A, Self::B, ..]` -/
theorem names_run (s : Env F) (ns : List String) (hk : ∀ n, n ∈ ns → assoc n G.consts = some (idV (value n)) ∧ n ≠ "None") :
    eval G (.arr (pathsOf ns)) s = .ok (idsV (ns.map value)) s := by
  have each : args G (pathsOf ns) s = .ok ((ns.map value).map fun k => .val (idV k)) s := by
    induction ns with
    | nil => exact args_nil s
    | cons n ns ih =>
      have one : eval G (.path n) s = .ok (idV (value n)) s := path_run (hk n List.mem_cons_self).2 (hk n List.mem_cons_self).1
      exact args_val (by intro _ g; cases g) (by intro _ _ g; cases g) one (ih fun m hm => hk m (List.mem_cons_of_mem _ hm))
  exact arr_run each (vals_back idV (ns.map value))

/-! ## A `match` on constants -/

theorem same_run {n : String} {k : Int} (t : Int) (s : Env F) (h : assoc n G.consts = some (idV k)) (hn : n ≠ "None") :
    eval G (same n) (("it'", idV t) :: s) = .ok (.bool (t == k)) (("it'", idV t) :: s) := by
  have e : binop G.fm "==" (idV t) (idV k) (("it'", idV t) :: s) = need ((valEq G.fm (idV t) (idV k)).map Val.bool) (("it'", idV t) :: s) "==" := by kernel_rfl
  refine Eq.trans (bin_run (op := "==") (x := idV t) (y := idV k) (x' := idV t) (y' := idV k) (var_top _ _ _) (path_run hn h) rfl rfl) (e.trans ?_)
  rw [id_eq] <;> rfl

theorem more_run (t : Int) (s : Env F) (ns : List String) (hk : ∀ n, n ∈ ns → assoc n G.consts = some (idV (value n)) ∧ n ≠ "None") :
    ∀ (g : Rs) (x : Bool), eval G g (("it'", idV t) :: s) = .ok (.bool x) (("it'", idV t) :: s) →
      eval G (ns.foldl (fun g m => .or g (same m)) g) (("it'", idV t) :: s) = .ok (.bool (x || (ns.map value).contains t)) (("it'", idV t) :: s) := by
  induction ns with
  | nil =>
    intro g x h
    rw [show (x || (([] : List String).map value).contains t) = x from Bool.or_false x]
    exact h
  | cons n ns ih =>
    intro g x h
    have one := same_run (G := G) t s (hk n List.mem_cons_self).1 (hk n List.mem_cons_self).2
    have two := ih (fun m hm => hk m (List.mem_cons_of_mem _ hm)) (.or g (same n)) (x || t == value n) (or_run h fun _ => one)
    have e : (x || ((n :: ns).map value).contains t) = ((x || t == value n) || (ns.map value).contains t) := by
      rw [List.map_cons, List.contains_cons, Bool.or_assoc]
    rw [e]
    exact two
/-- The test of an arm is whether `t` is one of its constants. -/
theorem test_run (t : Int) (s : Env F) (ns : List String) (hk : ∀ n, n ∈ ns → assoc n G.consts = some (idV (value n)) ∧ n ≠ "None") :
    eval G (test ns) (("it'", idV t) :: s) = .ok (.bool ((ns.map value).contains t)) (("it'", idV t) :: s) := by
  cases ns with
  | nil => kernel_rfl
  | cons n ns =>
    rw [List.map_cons, List.contains_cons]
    exact more_run t s ns (fun m hm => hk m (List.mem_cons_of_mem _ hm)) (same n) (t == value n)
      (same_run t s (hk n List.mem_cons_self).1 (hk n List.mem_cons_self).2)

theorem more_ne (ns : List String) : ∀ g : Rs, g ≠ .nil → ns.foldl (fun g m => .or g (same m)) g ≠ .nil := by
  induction ns with
  | nil => exact fun _ h => h
  | cons n ns ih => exact fun g _ => ih (.or g (same n)) (by intro h; cases h)
theorem test_ne (ns : List String) : test ns ≠ .nil := by
  cases ns with
  | nil =>
    show Rs.bool false ≠ .nil
    intro h
    cases h
  | cons n ns =>
    refine more_ne ns (same n) ?_
    show Rs.bin "==" (.var "it'") (.path n) ≠ .nil
    intro h
    cases h

/-- **The arms, on any number.** The first row that has `t` counts, and without one the last arm does. `out` is the value of a row, and `enc` writes it. -/
theorem arms_run {β γ : Type} (tree : β → Rs) (out : β → γ) (enc : γ → Val F) (t : Int) (s : Env F) (d : Rs) (w : Val F) (hd : eval G d s = .ok w s)
    (rows : List (List String × β)) (hk : ∀ r, r ∈ rows → ∀ n, n ∈ r.1 → assoc n G.consts = some (idV (value n)) ∧ n ≠ "None")
    (hb : ∀ r, r ∈ rows → ∀ s' : Env F, eval G (tree r.2) s' = .ok (enc (out r.2)) s') :
    arms G (armsOf tree d rows) (idV t) s = .ok (((pick t (rows.map fun r => (r.1.map value, out r.2))).map enc).getD w) s := by
  induction rows with
  | nil =>
    show arms G (.cons (.arm .wild .nil d) .nil) (idV t) s = .ok w s
    exact arm_yes [] (by kernel_rfl) hd
  | cons r rs ih =>
    have g := test_run (G := G) t s r.1 (hk r List.mem_cons_self)
    have rest := ih (fun q hq => hk q (List.mem_cons_of_mem _ hq)) (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    show arms G (.cons (.arm (.var "it'") (test r.1) (tree r.2)) (armsOf tree d rs)) (idV t) s =
      .ok (((if (r.1.map value).contains t then some (out r.2) else pick t (rs.map fun r => (r.1.map value, out r.2))).map enc).getD w) s
    cases h : (r.1.map value).contains t with
    | true =>
      rw [h] at g
      exact arm_take [("it'", idV t)] (test_ne r.1) (by kernel_rfl) g (hb r List.mem_cons_self _)
    | false =>
      rw [h] at g
      exact (arm_skip [("it'", idV t)] (test_ne r.1) (by kernel_rfl) g).trans rest

/-- The arm of a `match` whose pattern fits and whose body changes a variable. -/
theorem arm_to {p b r : Rs} (bs : Env F) (h : bindPat G.fm s p w = some (some bs)) (hb : eval G b (bs ++ s) = .ok v s') (hp : popTo s.length s' = u) :
    arms G (.cons (.arm p .nil b) r) w s = .ok v u := by
  have e : arms G (.cons (.arm p .nil b) r) w s = Res.pop s.length (eval G b (bs ++ s)) := by
    first | (simp only [arms, h]; done) | (simp [arms, h]; done)
  rw [e, hb]
  exact congrArg (Res.ok v) hp

/-! ## Sets -/

/-- `x.insert(v)` -/
theorem insert_run {x : String} {ty as : Rs} {l : Nat} {vs us : List (Val F)} {b : Bool} (hm : assoc "insert" G.meths = none) (hx : find x s = some (l, .set vs))
    (hl : atLevel l s = some (.set vs)) (ha : args G as s = .ok [.val v] s) (hk : keysOk G.fm vs v = true)
    (hv : (if containsV G.fm vs v then (Val.set vs, Val.bool false) else (Val.set (vs ++ [v]), Val.bool true)) = (Val.set us, Val.bool b))
    (he : setLevel l (.set us) s = s') : eval G (.mcall (.var x) "insert" ty as) s = .ok (.bool b) s' := by
  have hw : isMutName "insert" = true := by kernel_rfl
  have hf : assoc "insert" (libMutMeths (F := F)) = some MM.insert := by kernel_rfl
  have hp : Bridge.place G (.var x) s = .ok (some (l, [])) s := by simp [Bridge.place, hx, varPlace]
  have hr : readPl G.fm (l, []) s = some (.set vs) := by simp [readPl, hl, readP]
  have hu : writePl G.fm (l, []) (.set us) s = some s' := by simp [writePl, hl, writeP, he]
  have hy : keyed G.fm "insert" (.set vs) [.val v] = true := Eq.trans (b := keysOk G.fm vs v) (by kernel_rfl) hk
  have hi : MM.insert G.fm (some (l, [])) (.set vs) [.val v] s = .ok (Val.set us, Val.bool b) s :=
    Eq.trans (b := Res.ok (if containsV G.fm vs v then (Val.set vs, Val.bool false) else (Val.set (vs ++ [v]), Val.bool true)) s) (by kernel_rfl)
      (congrArg (fun p => Res.ok p s) hv)
  simp [eval, hm, hw, hp, ha, hr, hf, hy, hi, hu, need]

theorem add_ok (fm : FloatModel F) (l : List Int) (t : Int) :
    (if containsV fm (l.map idV) (idV t) then (Val.set (l.map idV), Val.bool false) else (Val.set (l.map idV ++ [idV t]), Val.bool true)) =
      (Val.set ((add l t).map idV), Val.bool !l.contains t) := by
  rw [ids_contains]
  unfold add
  cases l.contains t with
  | true => rfl
  | false => exact congrArg (fun vs => (Val.set vs, Val.bool true)) (List.map_append (f := idV) (l₁ := l) (l₂ := [t])).symm

/-! ## Loops -/

theorem turn_run {x : String} {b : Rs} (hb : eval G b ((x, v) :: s) = .ok .unit ((x, v) :: s')) (hl : s'.length = s.length) : turn G (.var x) b v s = .ok .unit s' := by
  refine Eq.trans (b := Res.pop s.length (eval G b ((x, v) :: s))) (by kernel_rfl) ?_
  rw [hb]
  exact congrArg (Res.ok Val.unit) (pop_over [(x, v)] hl)

/-- A loop whose turns take one state to the next. -/
theorem loop_fold {α σ : Type} {f : Val F → Env F → Res F (Val F)} (e : α → Val F) (st : σ → Env F) (next : σ → α → σ)
    (h : ∀ a x, f (e x) (st a) = .ok .unit (st (next a x))) (xs : List α) (a : σ) : forLoop f (xs.map e) (st a) = .ok .unit (st (xs.foldl next a)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (TopicHydration.loop_ok (h a x)).trans (ih (next a x))

theorem visited_ok (order : List Int → List Int) (l : List Int) (s : Env F) : visited order [.val (setV l)] s = .ok (idsV (order l)) s := by
  show need ((TopicFilter.idsOf (l.map idV)).map fun l => idsV (order l)) s "visited'" = _
  rw [ids_back] <;> rfl

theorem nameOf_run (s : Env F) (b : Bool × String) (hk : assoc b.2 G.consts = some (idV (value b.2)) ∧ b.2 ≠ "None") :
    eval G (nameOf b) s = .ok (idV (value b.2)) s := by
  obtain ⟨x, n⟩ := b
  have one : eval G (.path n) s = .ok (idV (value n)) s := path_run hk.2 hk.1
  cases x with
  | false => exact one
  | true => exact blk_last (not_let rfl) one

end TopicHierarchy
