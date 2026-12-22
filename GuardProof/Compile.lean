import GuardProof.Run

/-! # The compiler: `compile_leaf`, `GuardAcc`, `compile_cond` and `RuleGuard::compile` -/
namespace GuardProof
open Visibility

/-- `f` gives `v` when enough nested calls are allowed. -/
def Runs (f : String) (vs : List Val) (v : Val) : Prop := ∃ k, ∀ n, (G (n + k)).call f vs = some v

/-! ## Names -/

def unname {α} (f : α → String) : List α → String → Option α
  | [], _ => none
  | a :: l, s => if f a = s then some a else unname f l s
theorem name_beq {α} [BEq α] [LawfulBEq α] {f : α → String} {l : List α}
    (h : ∀ a, unname f l (f a) = some a) (a b : α) : (f a == f b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => Option.some.inj ((h a).symm.trans ((congrArg _ e).trans (h b))), congrArg f⟩

def allAuthorLabels : List AuthorLabel := [.NsfwHighRecall, .NsfwHighPrecision, .NsfwNearPerfect,
  .NsfwAvatarImage, .NsfwBannerImage, .SpamHighRecall, .AbusiveHighRecall, .Compromised, .ReadOnly,
  .ImpersonationHighPrecision, .DoNotAmplify, .NotGraduated, .AgathaSpamTopUser, .EngagementSpammer,
  .BlinkWorst, .DownrankSpamReply, .SearchBlacklist, .NsfwText, .EgregiousNsfw,
  .SpammyUserModelHighPrecision, .DelayedRemediation]
theorem authorLabel_beq (a b : AuthorLabel) : (authorLabelName a == authorLabelName b) = (a == b) :=
  name_beq (l := allAuthorLabels) (by intro a; cases a <;> rfl) a b

/-! ## Facts as bits -/

theorem Fact.idx_inj : ∀ a b : Fact, a.ctorIdx = b.ctorIdx → a = b := by
  intro a b h
  have (a : Fact) : (Fact.ofNat a.ctorIdx) = a := by cases a <;> rfl
  rw [← this a, ← this b, h]
theorem Fact.idx_lt (a : Fact) : a.ctorIdx < 64 := by cases a <;> decide

/-- The mask of a list of facts: fact number `i` is bit `i`. -/
abbrev bits (fs : List Fact) : Nat := bitsOf Fact.ctorIdx fs
theorem bits_append (a b : List Fact) : bits (a ++ b) = bits a ||| bits b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [testBit_bitsOf, Nat.testBit_or]
theorem bits_filter (a b : List Fact) : bits (a.filter b.contains) = bits a &&& bits b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, testBit_bitsOf, testBit_bitsOf, testBit_bitsOf, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter, List.contains_iff_mem, beq_iff_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨f, ⟨x, y⟩, e⟩; exact ⟨⟨f, x, e⟩, f, y, e⟩
  · rintro ⟨⟨f, x, e⟩, g, y, e'⟩
    cases Fact.idx_inj f g (e.trans e'.symm); exact ⟨f, ⟨x, y⟩, e⟩

variable (w : World)

/-- A `GuardAcc`. -/
def guardV (g : Guard) : Val := .data "GuardAcc" "GuardAcc"
  [("must_hold", .int (bits g.must)), ("must_not_hold", .int (bits g.mustNot)),
   ("required_tweet_label", optV (labelV w) g.tweet), ("required_author_label", optV authorLabelV g.author),
   ("unsatisfiable", .bool g.unsat), ("exact", .bool g.exact)]

set_option maxRecDepth 20000

/-- Every arm of `compile_leaf`, in both polarities. -/
theorem compile_user (n : Nat) (l : UserLeaf) (p : Bool) :
    (G (n + 3)).call "compile_leaf" [leafV w (.user l), .bool p] = some (guardV w (l.guard.compile p)) := by
  cases p <;> cases l <;> (try rename_i x; cases x) <;> krfl!
theorem compile_post (n : Nat) (l : PostLeaf) (p : Bool) :
    (G (n + 3)).call "compile_leaf" [leafV w (.post l), .bool p] = some (guardV w (l.guard.compile p)) := by
  cases p <;> cases l <;> krfl!
theorem compile_leaf (n : Nat) (l : Leaf) (p : Bool) :
    (G (n + 3)).call "compile_leaf" [leafV w l, .bool p] = some (guardV w (l.guard.compile p)) := by
  cases l with
  | user l => exact compile_user w n l p
  | post l => exact compile_post w n l p

theorem label_beq (a b : Label) : (w.code a == w.code b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨w.inj a b, congrArg _⟩
theorem equal_labels (a b : Option Label) :
    equal (optV (labelV w) a) (optV (labelV w) b) = some (decide (a = b)) := by
  cases a <;> cases b <;> try rfl
  rename_i a b
  show some (true && w.code a == w.code b) = _
  rw [label_beq]; simp [Bool.beq_eq_decide_eq]
theorem equal_authorLabels (a b : Option AuthorLabel) :
    equal (optV authorLabelV a) (optV authorLabelV b) = some (decide (a = b)) := by
  cases a <;> cases b <;> try rfl
  rename_i a b
  show some (authorLabelName a == authorLabelName b) = _
  rw [authorLabel_beq]; simp [Bool.beq_eq_decide_eq]
theorem guard_and (n : Nat) (g h : Guard) :
    (G (n + 3)).call "GuardAcc::and" [guardV w g, guardV w h] = some (guardV w (g.and h)) := by
  obtain ⟨gm, gn, gt, ga, gu, ge⟩ := g
  obtain ⟨hm, hn, ht, ha, hu, he⟩ := h
  cases gu
  · cases hu
    · have e : (G (n + 3)).call "GuardAcc::and" [guardV w ⟨gm, gn, gt, ga, false, ge⟩, guardV w ⟨hm, hn, ht, ha, false, he⟩] =
        some (.data "GuardAcc" "GuardAcc"
          [("must_hold", .int (bits gm ||| bits hm)), ("must_not_hold", .int (bits gn ||| bits hn)),
           ("required_tweet_label", optV (labelV w) (gt.or ht)),
           ("required_author_label", optV authorLabelV (ga.or ha)), ("unsatisfiable", .bool false),
           ("exact", .bool (ge && he &&
             !(match gt, ht with | some a, some b => !(w.code a == w.code b) | _, _ => false) &&
             !(match ga, ha with | some a, some b => !(authorLabelName a == authorLabelName b) | _, _ => false)))]) := by
        cases gt <;> cases ht <;> cases ga <;> cases ha <;> krfl
      rw [e]
      simp only [guardV, Guard.and, Bool.or_self, Bool.false_eq_true, ite_false, bits_append]
      cases gt <;> cases ht <;> cases ga <;> cases ha <;>
        simp [label_beq, authorLabel_beq, bne]
    · krfl
  · cases hu <;> krfl

theorem guard_or (n : Nat) (g h : Guard) :
    (G (n + 3)).call "GuardAcc::or" [guardV w g, guardV w h] = some (guardV w (g.or h)) := by
  obtain ⟨gm, gn, gt, ga, gu, ge⟩ := g
  obtain ⟨hm, hn, ht, ha, hu, he⟩ := h
  cases gu
  · cases hu
    · rw [call_eq (n + 2) _ (r := Src.guardAccOr.code) (by krfl), Src.guardAccOr.code_eq]
      simp only [guardV]
      rust
      rw [binop_eq, binop_eq, equal_labels, equal_authorLabels]
      simp only [Guard.or, Bool.false_eq_true, ite_false, bits_filter]
      have c : (G (n + 2)).ctor "GuardAcc" = some ("GuardAcc", "GuardAcc", 0) := by krfl
      by_cases p : gt = ht <;> by_cases q : ga = ha <;> simp only [p, q] <;> rust <;> rw [c] <;> rfl
    · cases ge <;> krfl
  · cases hu <;> krfl
theorem tautology (n : Nat) : (G (n + 2)).const "GuardAcc::TAUTOLOGY" = some (guardV w {}) := by krfl
theorem unsatisfiable (n : Nat) : (G (n + 2)).const "GuardAcc::UNSATISFIABLE" = some (guardV w .unsatisfiable) := by krfl
theorem cond_vals (cs : List SCond) : SCond.vals w cs = cs.map (SCond.val w) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [SCond.vals, ih]; rfl
theorem compile_all (n : Nat) (cs : List SCond) (g : SCond → Guard)
    (h : ∀ c ∈ cs, (G (n + 3)).call "compile_cond" [c.val w, .bool true] = some (guardV w (g c))) :
    (G (n + 4)).call "compile_cond" [(SCond.all cs).val w, .bool true] =
      some (guardV w (cs.foldl (fun a c => a.and (g c)) {})) := by
  rw [call_eq (n + 3) _ (r := Src.compileCond.code) (by krfl), Src.compileCond.code_eq, SCond.val, cond_vals]
  rust
  rw [tautology w (n + 1)]
  rust
  rw [foldOf_enc _ (guardV w) (SCond.val w) (fun a c => a.and (g c)) cs]
  · intro a b m
    rw [h b m]
    simp only [guardV]
    rust
    exact guard_and w n a (g b)

theorem compile_any_no (n : Nat) (cs : List SCond) (g : SCond → Guard)
    (h : ∀ c ∈ cs, (G (n + 3)).call "compile_cond" [c.val w, .bool false] = some (guardV w (g c))) :
    (G (n + 4)).call "compile_cond" [(SCond.any cs).val w, .bool false] =
      some (guardV w (cs.foldl (fun a c => a.and (g c)) {})) := by
  rw [call_eq (n + 3) _ (r := Src.compileCond.code) (by krfl), Src.compileCond.code_eq, SCond.val, cond_vals]
  rust
  rw [tautology w (n + 1)]
  rust
  rw [foldOf_enc _ (guardV w) (SCond.val w) (fun a c => a.and (g c)) cs]
  · intro a b m
    rw [h b m]
    simp only [guardV]
    rust
    exact guard_and w n a (g b)

theorem compile_any (n : Nat) (cs : List SCond) (g : SCond → Guard)
    (h : ∀ c ∈ cs, (G (n + 3)).call "compile_cond" [c.val w, .bool true] = some (guardV w (g c))) :
    (G (n + 4)).call "compile_cond" [(SCond.any cs).val w, .bool true] =
      some (guardV w (cs.foldl (fun a c => a.or (g c)) .unsatisfiable)) := by
  rw [call_eq (n + 3) _ (r := Src.compileCond.code) (by krfl), Src.compileCond.code_eq, SCond.val, cond_vals]
  rust
  rw [unsatisfiable w (n + 1)]
  rust
  rw [foldOf_enc _ (guardV w) (SCond.val w) (fun a c => a.or (g c)) cs]
  · intro a b m
    rw [h b m]
    simp only [guardV]
    rust
    exact guard_or w n a (g b)

theorem compile_all_no (n : Nat) (cs : List SCond) (g : SCond → Guard)
    (h : ∀ c ∈ cs, (G (n + 3)).call "compile_cond" [c.val w, .bool false] = some (guardV w (g c))) :
    (G (n + 4)).call "compile_cond" [(SCond.all cs).val w, .bool false] =
      some (guardV w (cs.foldl (fun a c => a.or (g c)) .unsatisfiable)) := by
  rw [call_eq (n + 3) _ (r := Src.compileCond.code) (by krfl), Src.compileCond.code_eq, SCond.val, cond_vals]
  rust
  rw [unsatisfiable w (n + 1)]
  rust
  rw [foldOf_enc _ (guardV w) (SCond.val w) (fun a c => a.or (g c)) cs]
  · intro a b m
    rw [h b m]
    simp only [guardV]
    rust
    exact guard_or w n a (g b)

theorem compile_no (n : Nat) (c : SCond) (p : Bool) (r : Option Val)
    (h : (G n).call "compile_cond" [c.val w, .bool !p] = r) :
    (G (n + 1)).call "compile_cond" [(SCond.no c).val w, .bool p] = r := by
  rw [call_eq n _ (r := Src.compileCond.code) (by krfl), Src.compileCond.code_eq, SCond.val]
  rust
  rw [h]
theorem compile_named (n : Nat) (c : SCond) (s : String) (p : Bool) (r : Option Val)
    (h : (G n).call "compile_cond" [c.val w, .bool p] = r) :
    (G (n + 1)).call "compile_cond" [(SCond.named s c).val w, .bool p] = r := by
  rw [call_eq n _ (r := Src.compileCond.code) (by krfl), Src.compileCond.code_eq, SCond.val]
  rust
  rw [h]
theorem compile_at_leaf (n : Nat) (l : Leaf) (p : Bool) (r : Option Val)
    (h : (G n).call "compile_leaf" [leafV w l, .bool p] = r) :
    (G (n + 1)).call "compile_cond" [(SCond.leaf l).val w, .bool p] = r := by
  rw [call_eq n _ (r := Src.compileCond.code) (by krfl), Src.compileCond.code_eq, SCond.val]
  rust
  rw [h]

theorem guardAll_foldl (cs : List SCond) (p : Bool) (a : Guard) :
    Cond.guardAll (SCond.conds cs) p a = cs.foldl (fun a c => a.and (c.cond.guard p)) a := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => exact ih _
theorem guardAny_foldl (cs : List SCond) (p : Bool) (a : Guard) :
    Cond.guardAny (SCond.conds cs) p a = cs.foldl (fun a c => a.or (c.cond.guard p)) a := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => exact ih _

mutual
/-- `compile_cond` gives the model's guard, for every condition. -/
theorem compile_cond : (c : SCond) → (p : Bool) →
    Runs "compile_cond" [c.val w, .bool p] (guardV w (c.cond.guard p))
  | .leaf l, p => ⟨4, fun n => compile_at_leaf w (n + 3) l p _ (compile_leaf w n l p)⟩
  | .no c, p => by
    obtain ⟨k, h⟩ := compile_cond c (!p)
    exact ⟨k + 1, fun n => compile_no w (n + k) c p _ (h n)⟩
  | .named s c, p => by
    obtain ⟨k, h⟩ := compile_cond c p
    exact ⟨k + 1, fun n => compile_named w (n + k) c s p _ (h n)⟩
  | .all cs, true => by
    obtain ⟨k, h⟩ := compile_conds cs true
    refine ⟨k + 4, fun n => ?_⟩
    rw [SCond.cond, Cond.guard, guardAll_foldl]
    exact compile_all w (n + k) cs _ fun c m => by have := h (n + 3) c m; rwa [Nat.add_right_comm] at this
  | .any cs, false => by
    obtain ⟨k, h⟩ := compile_conds cs false
    refine ⟨k + 4, fun n => ?_⟩
    rw [SCond.cond, Cond.guard, guardAll_foldl]
    exact compile_any_no w (n + k) cs _ fun c m => by have := h (n + 3) c m; rwa [Nat.add_right_comm] at this
  | .any cs, true => by
    obtain ⟨k, h⟩ := compile_conds cs true
    refine ⟨k + 4, fun n => ?_⟩
    rw [SCond.cond, Cond.guard, guardAny_foldl]
    exact compile_any w (n + k) cs _ fun c m => by have := h (n + 3) c m; rwa [Nat.add_right_comm] at this
  | .all cs, false => by
    obtain ⟨k, h⟩ := compile_conds cs false
    refine ⟨k + 4, fun n => ?_⟩
    rw [SCond.cond, Cond.guard, guardAny_foldl]
    exact compile_all_no w (n + k) cs _ fun c m => by have := h (n + 3) c m; rwa [Nat.add_right_comm] at this
theorem compile_conds : (cs : List SCond) → (p : Bool) → ∃ k, ∀ n, ∀ c ∈ cs,
    (G (n + k)).call "compile_cond" [c.val w, .bool p] = some (guardV w (c.cond.guard p))
  | [], _ => ⟨0, fun _ _ m => nomatch m⟩
  | c :: cs, p => by
    obtain ⟨j, h⟩ := compile_cond c p
    obtain ⟨k, i⟩ := compile_conds cs p
    refine ⟨j + k, fun n d m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · have := h (n + k); rwa [Nat.add_assoc, Nat.add_comm k j] at this
    · have := i (n + j) d m; rwa [Nat.add_assoc] at this
end

end GuardProof
