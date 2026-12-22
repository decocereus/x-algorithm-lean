import GuardProof.Compile

/-!
# Runs of `bits |= flag(e, FACT);`

`request_facts` and `candidate_facts` are mostly runs of such statements. `run_flags` gives the effect of a
run: `bits` gains the bit of each fact that holds.
-/
namespace GuardProof
open Bridge (Rs)
open Visibility

name_of factName Fact ""
def allFacts : List Fact := (List.range 64).map Fact.ofNat
theorem mem_allFacts (f : Fact) : f ∈ allFacts := by cases f <;> decide

set_option maxRecDepth 20000

/-- Each constant of `compiled.rs` named after a fact is that fact's own bit. -/
theorem fact_const (n : Nat) (f : Fact) : (G (n + 2)).const (factName f) = some (.int (bits [f])) := by
  cases f <;> krfl!
theorem flag_call (n : Nat) (b : Bool) (m : Nat) :
    (G (n + 1)).call "flag" [.bool b, .int m] = some (.int (if b then m else 0)) := by cases b <;> krfl

/-- The word with the bits of the facts that hold. -/
def word (p : Fact → Bool) : Nat := bits (allFacts.filter p)

theorem bits_or_filter (p : Fact → Bool) (b : Nat) (f : Fact) (fs : List Fact) :
    b ||| (if p f then bits [f] else 0) ||| bits (fs.filter p) = b ||| bits ((f :: fs).filter p) := by
  rw [Nat.or_assoc, List.filter_cons]
  cases p f
  · simp
  · simp only [ite_true]; rw [← bits_append]; rfl

/-! ## Statements -/

variable {S : Sem} {L : List (String × Fn)}

theorem stmts_go {a t : Rs} {s s' : Env} (h : exec S L a s = some (.go unit s')) :
    stmts S L (.cons a t) s = stmts S L t s' := by
  cases a <;> (try cases h; done) <;> cases t <;>
    first | (simp only [stmts, h]; done) | (simp only [stmts, h]; rfl) | skip
theorem stmts_let {p ty i x t : Rs} {s : Env} {v : Val} {bs : Env} (h : val (exec S L i s) = some v)
    (hp : bindPat p v = some (some bs)) (hi : ∀ q b, i ≠ .clos q b) (ht : ∀ e, i ≠ .tryE e) :
    stmts S L (.cons (.letS p ty i x) t) s = stmts S L t (bs ++ s) := by
  rw [stmts.eq_4] <;> simp_all

/-- `bits |= flag(e, F);` for a fact `F`. -/
def flagStmt (x : Rs × Fact) : Rs :=
  .semi (.opAssign "|" (.var "bits") (.call (.var "flag") (.cons x.1 (.cons (.path (factName x.2)) .nil))))
def withFlags (xs : List (Rs × Fact)) (t : Rs) : Rs := xs.foldr (fun x t => .cons (flagStmt x) t) t
/-- The leading statements of this form, and the rest. -/
def flags : Rs → List (Rs × Fact)
  | .cons (.semi (.opAssign "|" (.var "bits") (.call (.var "flag") (.cons e (.cons (.path m) .nil))))) t =>
    match unname factName allFacts m with
    | some f => (e, f) :: flags t
    | none => []
  | _ => []
def afterFlags : Rs → Rs
  | .cons (.semi (.opAssign "|" (.var "bits") (.call (.var "flag") (.cons e (.cons (.path m) .nil))))) t =>
    match unname factName allFacts m with
    | some _ => afterFlags t
    | none => .cons (.semi (.opAssign "|" (.var "bits") (.call (.var "flag") (.cons e (.cons (.path m) .nil))))) t
  | t => t

/-- `E b` are the variables when `bits` is `b`. -/
structure HasBits (E : Nat → Env) : Prop where
  get : ∀ b, assoc "bits" (E b) = some (.int b)
  set : ∀ b c, put "bits" (.int c) (E b) = some (E c)
  flag : ∀ b, assoc "flag" (E b) = none
  mask : ∀ b f, assoc (factName f) (E b) = none

theorem run_flags {n : Nat} {E : Nat → Env} (hE : HasBits E) (hL : assoc "flag" L = none)
    (p : Fact → Bool) (xs : List (Rs × Fact)) (t : Rs)
    (h : ∀ x ∈ xs, ∀ b, val (exec (G (n + 2)) L x.1 (E b)) = some (.bool (p x.2))) (b : Nat) :
    stmts (G (n + 2)) L (withFlags xs t) (E b) =
      stmts (G (n + 2)) L t (E (b ||| bits ((xs.map (·.2)).filter p))) := by
  induction xs generalizing b with
  | nil => simp [withFlags, bitsOf]
  | cons x xs ih =>
    have step : exec (G (n + 2)) L (flagStmt x) (E b) =
        some (.go unit (E (b ||| if p x.2 then bits [x.2] else 0))) := by
      have hm : val (exec (G (n + 2)) L (.path (factName x.2)) (E b)) = some (.int (bits [x.2])) := by
        have : factName x.2 ≠ "None" := by cases x.2 <;> decide
        simp only [exec, hE.mask, this, ite_false, fact_const]; rfl
      have ha : args (G (n + 2)) L (.cons x.1 (.cons (.path (factName x.2)) .nil)) (E b) =
          some [.bool (p x.2), .int (bits [x.2])] := by
        rw [args, h x (List.mem_cons_self ..), args, hm, args]; rfl
      simp only [flagStmt, exec, ha, Option.bind_some, Option.map_some, hL, hE.flag, flag_call n.succ,
        hE.get, valOf, pure, val, binop_or, hE.set]
    rw [withFlags, List.foldr_cons, stmts_go step]
    have := ih (fun y m => h y (List.mem_cons_of_mem _ m)) (b ||| if p x.2 then bits [x.2] else 0)
    rw [withFlags] at this
    rw [this, bits_or_filter]; rfl
where
  binop_or (a b : Nat) : binop "|" (.int a) (.int b) = some (.int (a ||| b)) := rfl

/-- `P` holds for each element. -/
def Each {α} (P : α → Prop) : List α → Prop
  | [] => True
  | [a] => P a
  | a :: l => P a ∧ Each P l
theorem each_mem {α} {P : α → Prop} : {l : List α} → Each P l → ∀ a ∈ l, P a
  | [], _, _, m => nomatch m
  | [_], h, _, m => by cases List.mem_singleton.1 m; exact h
  | _ :: _ :: _, h, a, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact each_mem h.2 a m

/-- `run_flags` for a tree `t` that starts with the statements `xs`. -/
theorem run_flags_of {n : Nat} {E : Nat → Env} (hE : HasBits E) (hL : assoc "flag" L = none)
    (p : Fact → Bool) (t : Rs) (xs : List (Rs × Fact)) (fs : List Fact)
    (ht : withFlags xs (afterFlags t) = t) (hf : xs.map (·.2) = fs)
    (h : Each (fun x => ∀ b, val (exec (G (n + 2)) L x.1 (E b)) = some (.bool (p x.2))) xs) (b : Nat) :
    stmts (G (n + 2)) L t (E b) = stmts (G (n + 2)) L (afterFlags t) (E (b ||| bits (fs.filter p))) := by
  have := run_flags hE hL p xs (afterFlags t) (each_mem h) b
  rwa [ht, hf] at this

theorem exec_skip {c t e : Rs} {s s' : Env} {b : Bool} (h : exec S L c s = some (.go (.bool b) s')) (hb : b = false)
    (he : exec S L e s = some (.go unit s)) : exec S L (.ite c t e) s = some (.go unit s) := by
  subst hb; simp only [exec, h, he, Option.map_some, Out.pop, Nat.sub_self, List.drop_zero]
theorem stmts_return {c t e r : Rs} {s : Env} {v : Val} {b : Bool} (h : exec S L c s = some (.go (.bool b) s)) (hb : b = true)
    (ht : exec S L t s = some (.ret v)) : stmts S L (.cons (.ite c t e) r) s = some (.ret v) := by
  subst hb
  have : exec S L (.ite c t e) s = some (.ret v) := by simp only [exec, h, ht, Option.map_some, Out.pop]
  cases r <;> simp only [stmts, this]

/-- The statements of a function after the first `k`. -/
def after : Nat → Rs → Rs
  | 0, .fn _ _ _ (.blk b) => b
  | 0, r => r
  | k + 1, r => match after k r with
    | .cons _ t => t
    | r => r

theorem val_pure (s : Env) (o : Option Val) : val (pure s o) = o := by cases o <;> rfl
theorem bool_congr {a b : Bool} {o : Option Val} (h : o = some (.bool a)) (e : a = b) : o = some (.bool b) := e ▸ h
theorem of_call {e : Rs} {s : Env} {g : String} {vs : List Val} {v : Val}
    (h : exec S L e s = pure s (S.call g vs)) (k : S.call g vs = some v) : val (exec S L e s) = some v := by
  rw [h, val_pure, k]
/-- The statement at the head of a list, and the block of the second arm of a `match`. -/
def headOf : Rs → Rs | .cons h _ => h | r => r
def secondArm : Rs → Rs | .mtch _ (.cons _ (.cons (.arm _ _ (.blk b)) _)) => b | r => r
def dropS : Nat → Rs → Rs
  | 0, r => r
  | k + 1, r => match r with | .cons _ t => dropS k t | r => r
/-- Masking hides every bit outside the mask, so only the facts in it have to be right. -/
theorem word_mask (p : Fact → Bool) (fs : List Fact) (m : Nat)
    (h : ∀ f : Fact, m.testBit f.ctorIdx = true → p f = true → f ∈ fs) :
    bits (fs.filter p) &&& m = word p &&& m := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, word, testBit_bitsOf, testBit_bitsOf]
  cases k : m.testBit i with
  | false => simp
  | true =>
    simp only [Bool.and_true]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]
    exact ⟨fun ⟨f, ⟨_, x⟩, e⟩ => ⟨f, ⟨mem_allFacts f, x⟩, e⟩,
      fun ⟨f, ⟨_, x⟩, e⟩ => ⟨f, ⟨h f (e ▸ k) x, x⟩, e⟩⟩

end GuardProof
