import GuardProof.Evaluate

/-! # `leaves` and `requirements` of a rule -/
namespace GuardProof
open Visibility
open Bridge (Rs)
set_option maxRecDepth 20000

variable (w : World)

def leavesV (ls : List Leaf) : Val := .list (ls.map (leafV w))
/-- `c.leaves(&mut v)` appends the leaves of `c`. -/
def Appends (S : Sem) (y : SCond) : Prop := ∀ ls : List Leaf,
  S.out "RuleCond::leaves" [y.val w, leavesV w ls] = some (leavesV w (ls ++ y.cond.leaves))

def armBody : Nat → Rs → Rs
  | 0, .cons (.arm _ _ b) _ => b
  | k + 1, .cons _ t => armBody k t
  | _, r => r
def armsOf : Rs → Rs | .mtch _ as => as | r => r
def forBlock : Rs → Rs | .blk (.cons (.forE _ _ b) _) => b | .forE _ _ b => b | r => r
abbrev leavesTree : Rs := forBlock (armBody 1 (armsOf (headOf (after 0 Src.ruleCondLeaves.code))))
def leavesBody (S : Sem) (v : Val) (s : Env) : Option Out :=
  match bindPat (.var "child") v with
  | some (some bs) => (exec S [] leavesTree (bs ++ s)).map (Out.pop s.length)
  | _ => none
literal leavesLit := leavesTree
def leavesEnv (cs self : Val) (ls : List Leaf) : Env := [("children", cs), ("leaves", leavesV w ls), ("self", self)]
theorem leaves_step (S : Sem) (y : SCond) (h : Appends w S y) (cs self : Val) (ls : List Leaf) :
    leavesBody S (y.val w) (leavesEnv w cs self ls) = some (.go unit (leavesEnv w cs self (ls ++ y.cond.leaves))) := by
  have d : ∃ n fs, y.val w = .data "RuleCond" n fs := by cases y <;> exact ⟨_, _, rfl⟩
  obtain ⟨n, fs, d⟩ := d
  have k := h ls
  rw [d] at k
  rw [leavesBody, leavesLit_eq, d]; delta leavesLit
  simp only [leavesEnv]
  rust
  rw [k]; rfl
theorem leaves_loop (S : Sem) (cs self : Val) (l : List SCond) (h : ∀ y ∈ l, Appends w S y) (ls : List Leaf) :
    loop (leavesBody S) (l.map (SCond.val w)) (leavesEnv w cs self ls) =
      some (.go unit (leavesEnv w cs self (ls ++ Cond.leavesOf (SCond.conds l)))) := by
  induction l generalizing ls with
  | nil => rw [SCond.conds, Cond.leavesOf, List.append_nil]; rfl
  | cons y ys ih =>
    rw [List.map_cons, loop, leaves_step w S y (h y (List.mem_cons_self ..))]
    simp only [ih fun z m => h z (List.mem_cons_of_mem _ m), SCond.conds, Cond.leavesOf, List.append_assoc]
theorem leaves_all (n : Nat) (l : List SCond) (h : ∀ y ∈ l, Appends w (G n) y) : Appends w (G (n + 1)) (.all l) := by
  intro ls
  rw [out_eq n _ (r := Src.ruleCondLeaves.code) (by krfl), SCond.val, cond_vals]
  have e : runOut (G n) Src.ruleCondLeaves.code [.data "RuleCond" "RuleCond::All" [("0", .list (l.map (SCond.val w)))], leavesV w ls] =
      match (((loop (leavesBody (G n)) (l.map (SCond.val w)) (leavesEnv w (.list (l.map (SCond.val w)))
        (.data "RuleCond" "RuleCond::All" [("0", .list (l.map (SCond.val w)))]) ls)).map (Out.pop 3)).map (Out.pop 2)).map (Out.pop 2) with
      | some (.go _ s) => assoc "leaves" s
      | _ => none := by krfl
  rw [e, leaves_loop w (G n) _ _ l h ls]; rfl
theorem leaves_any (n : Nat) (l : List SCond) (h : ∀ y ∈ l, Appends w (G n) y) : Appends w (G (n + 1)) (.any l) := by
  intro ls
  rw [out_eq n _ (r := Src.ruleCondLeaves.code) (by krfl), SCond.val, cond_vals]
  have e : runOut (G n) Src.ruleCondLeaves.code [.data "RuleCond" "RuleCond::Any" [("0", .list (l.map (SCond.val w)))], leavesV w ls] =
      match (((loop (leavesBody (G n)) (l.map (SCond.val w)) (leavesEnv w (.list (l.map (SCond.val w)))
        (.data "RuleCond" "RuleCond::Any" [("0", .list (l.map (SCond.val w)))]) ls)).map (Out.pop 3)).map (Out.pop 2)).map (Out.pop 2) with
      | some (.go _ s) => assoc "leaves" s
      | _ => none := by krfl
  rw [e, leaves_loop w (G n) _ _ l h ls]; rfl
theorem leaves_leaf (n : Nat) (l : Leaf) : Appends w (G (n + 1)) (.leaf l) := by
  intro ls
  rw [out_eq n _ (r := Src.ruleCondLeaves.code) (by krfl), SCond.val, leavesV, leavesV, SCond.cond, Cond.leaves,
    List.map_append]
  krfl
theorem cond_data (y : SCond) : ∃ n fs, y.val w = .data "RuleCond" n fs := by cases y <;> exact ⟨_, _, rfl⟩
theorem leaves_no (n : Nat) (y : SCond) (h : Appends w (G n) y) : Appends w (G (n + 1)) (.no y) := by
  intro ls
  obtain ⟨m, fs, d⟩ := cond_data w y
  have k := h ls
  rw [d] at k
  rw [out_eq n _ (r := Src.ruleCondLeaves.code) (by krfl), Src.ruleCondLeaves.code_eq, SCond.val, d]
  simp only [runOut]
  rust
  rw [k]; rfl
theorem leaves_named (n : Nat) (s : String) (y : SCond) (h : Appends w (G n) y) : Appends w (G (n + 1)) (.named s y) := by
  intro ls
  obtain ⟨m, fs, d⟩ := cond_data w y
  have k := h ls
  rw [d] at k
  rw [out_eq n _ (r := Src.ruleCondLeaves.code) (by krfl), Src.ruleCondLeaves.code_eq, SCond.val, d]
  simp only [runOut]
  rust
  rw [k]; rfl

mutual
theorem cond_leaves : (x : SCond) → ∃ k, ∀ n, Appends w (G (n + k)) x
  | .leaf l => ⟨1, fun n => leaves_leaf w n l⟩
  | .no y => by obtain ⟨k, h⟩ := cond_leaves y; exact ⟨k + 1, fun n => leaves_no w (n + k) y (h n)⟩
  | .named s y => by obtain ⟨k, h⟩ := cond_leaves y; exact ⟨k + 1, fun n => leaves_named w (n + k) s y (h n)⟩
  | .all l => by obtain ⟨k, h⟩ := conds_leaves l; exact ⟨k + 1, fun n => leaves_all w (n + k) l (h n)⟩
  | .any l => by obtain ⟨k, h⟩ := conds_leaves l; exact ⟨k + 1, fun n => leaves_any w (n + k) l (h n)⟩
theorem conds_leaves : (l : List SCond) → ∃ k, ∀ n, ∀ y ∈ l, Appends w (G (n + k)) y
  | [] => ⟨0, fun _ _ m => nomatch m⟩
  | y :: l => by
    obtain ⟨j, h⟩ := cond_leaves y
    obtain ⟨k, i⟩ := conds_leaves l
    refine ⟨j + k, fun n z m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · have := h (n + k); rwa [Nat.add_assoc, Nat.add_comm k j] at this
    · have := i (n + j) z m; rwa [Nat.add_assoc] at this
end

/-! ## The audience and the action -/

/-- `Audience::condition` as it is written. -/
def audienceCond : Audience → SCond
  | .Everyone => .all []
  | .NonAuthors => .no (.leaf (.user .ViewerIsAuthor))
  | .NonFollowers => .all [.no (.leaf (.user .ViewerIsAuthor)), .no (.leaf (.user .ViewerFollowsAuthor))]
  | .OnlyAuthor => .leaf (.user .ViewerIsAuthor)
theorem audienceCond_cond (a : Audience) : (audienceCond a).cond = a.cond := by cases a <;> rfl
theorem audience_condition (n : Nat) (a : Audience) :
    (G (n + 5)).call "Audience::condition" [audienceV a] = some ((audienceCond a).val w) := by cases a <;> krfl
theorem action_kind (n : Nat) (a : Action) (p : Val) :
    (G (n + 3)).call "ActionSpec::kind" [actionV a p] = some (kindV a.kind) := by cases a <;> krfl
theorem action_requirements (n : Nat) (a : Action) (p : Val) :
    (G (n + 3)).call "ActionSpec::requirements" [actionV a p] = some (hydratorsV (nodes a.requirements)) := by
  cases a <;> krfl!

/-! ## `Rule::requirements` -/

theorem union_fold (l : List Leaf) (a : Hydrators) :
    l.foldl (fun s l => s ||| l.requirements) a = (l.map Leaf.requirements).foldr (· ||| ·) a := by
  have h (l : List Leaf) (a b : Hydrators) :
      (l.map Leaf.requirements).foldr (· ||| ·) (a ||| b) = b ||| (l.map Leaf.requirements).foldr (· ||| ·) a := by
    induction l with
    | nil => exact BitVec.or_comm ..
    | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, ← BitVec.or_assoc, BitVec.or_comm b]
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, h, List.map_cons, List.foldr_cons]

theorem rule_leaves (n : Nat) (r : SRule) (ha : Appends w (G (n + 5)) (audienceCond r.rule.audience))
    (hc : Appends w (G (n + 5)) r.cond) (ls : List Leaf) :
    (G (n + 6)).out "Rule::leaves" [r.val w, leavesV w ls] =
      some (leavesV w (ls ++ (r.rule.audience.cond.leaves ++ r.rule.cond.leaves))) := by
  have a := audience_condition w n r.rule.audience
  obtain ⟨m, fs, d⟩ := cond_data w (audienceCond r.rule.audience)
  obtain ⟨m', fs', d'⟩ := cond_data w r.cond
  have k := ha ls
  have k' := hc (ls ++ (audienceCond r.rule.audience).cond.leaves)
  rw [d] at k a
  rw [d'] at k'
  rw [out_eq (n + 5) _ (r := Src.ruleLeaves.code) (by krfl), Src.ruleLeaves.code_eq, SRule.val, d']
  simp only [runOut, audienceV] at a ⊢
  rust
  rw [a]; rust; rw [k]; rust; rw [k', audienceCond_cond, r.same, List.append_assoc]; rfl
theorem rule_requirements (n : Nat) (r : SRule) (ha : Appends w (G (n + 5)) (audienceCond r.rule.audience))
    (hc : Appends w (G (n + 5)) r.cond) :
    (G (n + 7)).call "Rule::requirements" [r.val w] = some (hydratorsV r.rule.requirements) := by
  have k := rule_leaves w n r ha hc []
  have a := action_requirements (n + 3) r.rule.action r.payload
  have v : (G (n + 6)).call "Vec::new" [] = some (leavesV w []) := by krfl
  rw [call_eq (n + 6) _ (r := Src.ruleRequirements.code) (by krfl), Src.ruleRequirements.code_eq]
  simp only [SRule.val, actionV] at k a ⊢
  rust
  rw [v]; rust
  rw [k, leavesV]
  rust
  rw [a]
  rust
  rw [foldOf_enc _ hydratorsV (leafV w) (fun s l => s ||| l.requirements)]
  · rw [union_fold]; rfl
  · intro s l _
    have q := leaf_requirements w n l
    have u := union_ (n + 4) s l.requirements
    obtain ⟨m, gs, e⟩ : ∃ m gs, leafV w l = .data "Predicate" m gs := by cases l <;> exact ⟨_, _, rfl⟩
    rw [e] at q ⊢
    simp only [hydratorsV, wrap] at q u ⊢
    rust; rw [q]; rust; rw [u]
end GuardProof
