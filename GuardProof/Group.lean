import GuardProof.Evaluate

/-! # `evaluate`, `group` and `evaluate_rule` -/
namespace GuardProof
open Visibility
open Bridge (Rs)
set_option maxRecDepth 20000

variable (w : World) (c : Ctx)

/-- What `group` needs from the functions that it calls. -/
structure Calls (S : Sem) (w : World) (c : Ctx) (x : SCond) : Prop where
  leaf : ∀ l, S.call "truth_of" [leafV w l, ctxV w c] = some (truthV (c.truth l))
  not : ∀ a, S.call "Truth::not" [truthV a] = some (truthV a.not)
  eval : S.call "evaluate" [x.val w, ctxV w c] = some (truthV (x.cond.eval c.truth))

/-! ## The loop of `group` -/

def forBody : Rs → Rs | .forE _ _ (.blk b) => b | r => r
def initOf : Rs → Rs | .letS _ _ e _ => e | r => r
abbrev groupTree : Rs := forBody (headOf (after 1 Src.group.code))
abbrev answerTree : Rs := initOf (headOf groupTree)
def groupBody (S : Sem) (v : Val) (s : Env) : Option Out :=
  match bindPat (.var "child") v with
  | some (some bs) => (exec S [] (.blk groupTree) (bs ++ s)).map (Out.pop s.length)
  | _ => none
def groupEnv (cs x i a : Val) (g : String) (t : Truth) : Env :=
  [("truth", truthV t), ("combine", .fn g), ("absorbing", a), ("identity", i), ("context", x), ("children", cs)]

variable (S : Sem) (x : SCond) (g : String) (comb : Truth → Truth → Truth) (stop : Truth) (cs i : Val) (t : Truth)

theorem group_answer (h : Calls S w c x) : val (exec S [] answerTree
    (("child", x.val w) :: groupEnv cs (ctxV w c) i (truthV stop) g t)) = some (truthV (x.cond.eval c.truth)) := by
  have tree : answerTree = initOf (headOf (forBody (headOf (after 1 Src.group.code)))) := rfl
  rw [Src.group.code_eq] at tree
  simp only [after, headOf, forBody, initOf] at tree
  rw [tree]
  have ev := h.eval
  cases x with
  | leaf l => simp only [SCond.val, groupEnv]; rust; rw [h.leaf l]; rfl
  | no y =>
    cases y with
    | leaf l =>
      have d : ∃ n fs, truthV (c.truth l) = .data "Truth" n fs := by cases c.truth l <;> exact ⟨_, _, rfl⟩
      obtain ⟨n, fs, d⟩ := d
      have k := h.not (c.truth l)
      rw [d] at k
      simp only [SCond.val, groupEnv]; rust; rw [h.leaf l, d]; rust; rw [k]; rfl
    | _ => simp only [SCond.val, groupEnv] at ev ⊢; rust; rw [ev]; rfl
  | _ => simp only [SCond.val, groupEnv] at ev ⊢; rust; rw [ev]; rfl

literal groupRest := dropS 1 groupTree
theorem group_rest (hg : ∀ a b, S.call g [truthV a, truthV b] = some (truthV (comb a b)))
    (hs : stop = .yes ∨ stop = .no) (v y : Val) (a : Truth) :
    stmts S [] (dropS 1 groupTree) (("answer", truthV a) :: ("child", v) :: groupEnv cs y i (truthV stop) g t) =
      some (if a = stop then .ret (truthV stop)
        else .go unit (("answer", truthV a) :: ("child", v) :: groupEnv cs y i (truthV stop) g (comb t a))) := by
  rw [groupRest_eq]; delta groupRest
  simp only [groupEnv]
  rust
  rw [binop_eq, equal_truth a stop hs]
  by_cases e : a = stop
  · subst e; simp only [decide_true, ite_true]; rust
  · simp only [decide_eq_false e, ite_eq_right e]; rust; rw [hg]; rfl

theorem group_step (h : Calls S w c x) (hg : ∀ a b, S.call g [truthV a, truthV b] = some (truthV (comb a b)))
    (hs : stop = .yes ∨ stop = .no) :
    groupBody S (x.val w) (groupEnv cs (ctxV w c) i (truthV stop) g t) =
      some (if x.cond.eval c.truth = stop then .ret (truthV stop)
        else .go unit (groupEnv cs (ctxV w c) i (truthV stop) g (comb t (x.cond.eval c.truth)))) := by
  have shape : groupTree = .cons (.letS (.var "answer") .nil answerTree .nil) (dropS 1 groupTree) := by krfl
  have ⟨as, ha⟩ : ∃ as, answerTree = .mtch (.var "child") as := ⟨_, rfl⟩
  have one := group_answer w c S x g stop cs i t h
  have two := group_rest S g comb stop cs i t hg hs (x.val w) (ctxV w c) (x.cond.eval c.truth)
  have let_ := stmts_let (S := S) (L := []) (p := .var "answer") (ty := .nil) (x := .nil) (t := dropS 1 groupTree) one rfl
    (fun q b e => by rw [ha] at e; cases e) (fun q e => by rw [ha] at e; cases e)
  have all := let_.trans two
  rw [← shape] at all
  show ((exec S [] (.blk groupTree) (("child", x.val w) :: groupEnv cs (ctxV w c) i (truthV stop) g t)).map (Out.pop 6)) = _
  rw [exec, all]
  split <;> rfl

/-- The loop returns from the function at the first absorbing answer. -/
theorem group_loop (R : Truth → List SCond → Truth) (hn : ∀ a, R a [] = a)
    (hc : ∀ a y ys, R a (y :: ys) = if y.cond.eval c.truth = stop then stop else R (comb a (y.cond.eval c.truth)) ys)
    (hg : ∀ a b, S.call g [truthV a, truthV b] = some (truthV (comb a b)))
    (hs : stop = .yes ∨ stop = .no) (l : List SCond) (h : ∀ y ∈ l, Calls S w c y) (t : Truth) :
    loop (groupBody S) (l.map (SCond.val w)) (groupEnv cs (ctxV w c) i (truthV stop) g t) = some (.ret (truthV (R t l))) ∨
    loop (groupBody S) (l.map (SCond.val w)) (groupEnv cs (ctxV w c) i (truthV stop) g t) =
      some (.go unit (groupEnv cs (ctxV w c) i (truthV stop) g (R t l))) := by
  induction l generalizing t with
  | nil => rw [hn]; exact .inr rfl
  | cons y ys ih =>
    have st := group_step w c S y g comb stop cs i t (h y (List.mem_cons_self ..)) hg hs
    rw [List.map_cons, loop, st, hc]
    by_cases e : y.cond.eval c.truth = stop
    · simp only [ite_eq_left e]; exact .inl trivial
    · simp only [ite_eq_right e]
      exact ih (fun z m => h z (List.mem_cons_of_mem _ m)) _

theorem group_call (n : Nat) (R : Truth → List SCond → Truth) (hn : ∀ a, R a [] = a)
    (hc : ∀ a y ys, R a (y :: ys) = if y.cond.eval c.truth = stop then stop else R (comb a (y.cond.eval c.truth)) ys)
    (hg : ∀ a b, (G n).call g [truthV a, truthV b] = some (truthV (comb a b)))
    (hs : stop = .yes ∨ stop = .no) (l : List SCond) (h : ∀ y ∈ l, Calls (G n) w c y) (t : Truth) :
    (G (n + 1)).call "group" [.list (l.map (SCond.val w)), ctxV w c, truthV t, truthV stop, .fn g] =
      some (truthV (R t l)) := by
  rw [call_eq n _ (r := Src.group.code) (by krfl)]
  have e : runFn (G n) Src.group.code [.list (l.map (SCond.val w)), ctxV w c, truthV t, truthV stop, .fn g] =
      ((match loop (groupBody (G n)) (l.map (SCond.val w))
          (groupEnv (.list (l.map (SCond.val w))) (ctxV w c) (truthV t) (truthV stop) g t) with
        | some (.go _ s) => exec (G n) [] (.var "truth") s
        | r => r).map (Out.pop 5)).map result := by krfl
  rw [e]
  rcases group_loop w c (G n) g comb stop (.list (l.map (SCond.val w))) (truthV t) R hn hc hg hs l h t with q | q <;> rw [q] <;> rfl

/-! ## `evaluate` -/

/-- The functions that `group` calls, once calls may nest ten deep. -/
theorem calls_at (v : Valid c) (n : Nat) (y : SCond)
    (h : (G (n + 10)).call "evaluate" [y.val w, ctxV w c] = some (truthV (y.cond.eval c.truth))) : Calls (G (n + 10)) w c y :=
  ⟨truth_of w c v n, truth_not (n + 8), h⟩

theorem evaluate_all (v : Valid c) (n : Nat) (l : List SCond)
    (h : ∀ y ∈ l, (G (n + 10)).call "evaluate" [y.val w, ctxV w c] = some (truthV (y.cond.eval c.truth))) :
    (G (n + 12)).call "evaluate" [(SCond.all l).val w, ctxV w c] = some (truthV ((SCond.all l).cond.eval c.truth)) := by
  have k := group_call w c "Truth::and" .and .no (n + 10) (fun a l => Cond.evalAll c.truth a (SCond.conds l))
    (fun _ => rfl) (fun a y ys => by rw [SCond.conds, Cond.evalAll]) (truth_and (n + 7)) (.inr rfl) l
    (fun y m => calls_at w c v n y (h y m)) .yes
  rw [call_eq (n + 11) _ (r := Src.evaluate.code) (by krfl), SCond.val, cond_vals]
  exact through (f := "group") (us := [.list (l.map (SCond.val w)), ctxV w c, truthV .yes, truthV .no, .fn "Truth::and"])
    (fun h => by krfl) k (by krfl)
theorem evaluate_any (v : Valid c) (n : Nat) (l : List SCond)
    (h : ∀ y ∈ l, (G (n + 10)).call "evaluate" [y.val w, ctxV w c] = some (truthV (y.cond.eval c.truth))) :
    (G (n + 12)).call "evaluate" [(SCond.any l).val w, ctxV w c] = some (truthV ((SCond.any l).cond.eval c.truth)) := by
  have k := group_call w c "Truth::or" .or .yes (n + 10) (fun a l => Cond.evalAny c.truth a (SCond.conds l))
    (fun _ => rfl) (fun a y ys => by rw [SCond.conds, Cond.evalAny]) (truth_or (n + 7)) (.inl rfl) l
    (fun y m => calls_at w c v n y (h y m)) .no
  rw [call_eq (n + 11) _ (r := Src.evaluate.code) (by krfl), SCond.val, cond_vals]
  exact through (f := "group") (us := [.list (l.map (SCond.val w)), ctxV w c, truthV .no, truthV .yes, .fn "Truth::or"])
    (fun h => by krfl) k (by krfl)
theorem evaluate_leaf (v : Valid c) (n : Nat) (l : Leaf) :
    (G (n + 11)).call "evaluate" [(SCond.leaf l).val w, ctxV w c] = some (truthV ((SCond.leaf l).cond.eval c.truth)) := by
  rw [call_eq (n + 10) _ (r := Src.evaluate.code) (by krfl), SCond.val]
  exact through (f := "truth_of") (us := [leafV w l, ctxV w c]) (fun h => by krfl) (truth_of w c v n l) (by krfl)
theorem evaluate_named (n : Nat) (s : String) (y : SCond) {r : Truth}
    (h : (G n).call "evaluate" [y.val w, ctxV w c] = some (truthV r)) :
    (G (n + 1)).call "evaluate" [(SCond.named s y).val w, ctxV w c] = some (truthV r) := by
  rw [call_eq n _ (r := Src.evaluate.code) (by krfl), SCond.val]
  exact through (f := "evaluate") (us := [y.val w, ctxV w c]) (fun h => by krfl) h (by krfl)
theorem evaluate_no (n : Nat) (y : SCond) {r : Truth}
    (h : (G (n + 2)).call "evaluate" [y.val w, ctxV w c] = some (truthV r)) :
    (G (n + 3)).call "evaluate" [(SCond.no y).val w, ctxV w c] = some (truthV r.not) := by
  have ⟨m, fs, d⟩ : ∃ m fs, truthV r = .data "Truth" m fs := by cases r <;> exact ⟨_, _, rfl⟩
  have k := truth_not n r
  rw [d] at k h
  rw [call_eq (n + 2) _ (r := Src.evaluate.code) (by krfl), Src.evaluate.code_eq, SCond.val]
  rust; rw [h]; rust; rw [k]

mutual
/-- `evaluate` is the model's three-valued evaluation, for every condition. -/
theorem evaluate_cond (v : Valid c) : (x : SCond) →
    ∃ k, ∀ n, (G (n + k)).call "evaluate" [x.val w, ctxV w c] = some (truthV (x.cond.eval c.truth))
  | .leaf l => ⟨11, fun n => evaluate_leaf w c v n l⟩
  | .no y => by
    obtain ⟨k, h⟩ := evaluate_cond v y
    exact ⟨k + 3, fun n => evaluate_no w c (n + k) y (by have := h (n + 2); rwa [Nat.add_right_comm] at this)⟩
  | .named s y => by
    obtain ⟨k, h⟩ := evaluate_cond v y
    exact ⟨k + 1, fun n => evaluate_named w c (n + k) s y (h n)⟩
  | .all l => by
    obtain ⟨k, h⟩ := evaluate_conds v l
    exact ⟨k + 12, fun n => evaluate_all w c v (n + k) l fun y m => by
      have := h (n + 10) y m; rwa [Nat.add_right_comm] at this⟩
  | .any l => by
    obtain ⟨k, h⟩ := evaluate_conds v l
    exact ⟨k + 12, fun n => evaluate_any w c v (n + k) l fun y m => by
      have := h (n + 10) y m; rwa [Nat.add_right_comm] at this⟩
theorem evaluate_conds (v : Valid c) : (l : List SCond) → ∃ k, ∀ n, ∀ y ∈ l,
    (G (n + k)).call "evaluate" [y.val w, ctxV w c] = some (truthV (y.cond.eval c.truth))
  | [] => ⟨0, fun _ _ m => nomatch m⟩
  | y :: l => by
    obtain ⟨j, h⟩ := evaluate_cond v y
    obtain ⟨k, i⟩ := evaluate_conds v l
    refine ⟨j + k, fun n z m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · have := h (n + k); rwa [Nat.add_assoc, Nat.add_comm k j] at this
    · have := i (n + j) z m; rwa [Nat.add_assoc] at this
end
end GuardProof
