import BlenderProof.NoAdsFeed

/-!
More rules to run a text of the ads blender on unknown values, next to those of `BlenderProof.Rules`: a `&mut` into a stack that is not known, loops that may end early, closures that
are called from another function, and the forms that only runs with ads reach.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type}

/-! ## A `&mut` into an unknown stack -/

/-- `K v` is a stack of `n` frames that has `v` at the place `r`, and nothing else of it depends on `v`. -/
structure Hole (r : Ref) (n : Nat) (K : Val X → St X) : Prop where
  low : r.level < n
  len : ∀ v, (K v).length = n
  hits : ∀ {β : Type} (g : Val X → Res (β × Val X)) (v : Val X), inStack r g (K v) = (g v).map fun p => (p.1, K p.2)

section
variable {r : Ref} {n : Nat} {K : Val X → St X} (H : Hole r n K)
include H
theorem Hole.far : (n = r.level) = False := by have := H.low; simp; omega
theorem Hole.far1 : (n + 1 = r.level) = False := by have := H.low; simp; omega
theorem Hole.far2 : (n + 1 + 1 = r.level) = False := by have := H.low; simp; omega

theorem Hole.up (f : Frame X) : Hole r (n+1) fun v => f :: K v where
  low := by have := H.low; omega
  len v := by simp [H.len]
  hits g v := by
    simp only [inStack, H.len, H.far, ite_false, H.hits]
    cases g v <;> rfl
end

theorem walk_append {β : Type} (g : Val X → Res (β × Val X)) (a b : List Step) (v : Val X) : walk g (a ++ b) v = walk (walk g b) a v := by
  induction a generalizing v with
  | nil => simp [walk]
  | cons s a ih =>
    have ih : walk g (a ++ b) = walk (walk g b) a := funext ih
    cases s <;> cases v <;> simp only [List.cons_append, walk, ih]

/-- A way further into the value. -/
theorem Hole.deep {r : Ref} {n : Nat} {K : Val X → St X} (H : Hole r n K) (p : List Step) {β : Type} (g : Val X → Res (β × Val X)) (v : Val X) :
    inStack ⟨r.level, r.slot, r.path ++ p⟩ g (K v) = (walk g p v).map fun q => (q.1, K q.2) := by
  rw [← H.hits]
  suffices ∀ s : St X, inStack ⟨r.level, r.slot, r.path ++ p⟩ g s = inStack r (walk g p) s from this _
  intro s; induction s with
  | nil => rfl
  | cons f s ih => simp only [inStack, ih]; rw [show walk g (r.path ++ p) = walk (walk g p) r.path from funext (walk_append g r.path p)]

/-- Two steps further. -/
theorem Hole.deep2 {r : Ref} {n : Nat} {K : Val X → St X} (H : Hole r n K) (a b : Step) {β : Type} (g : Val X → Res (β × Val X)) (v : Val X) :
    inStack ⟨r.level, r.slot, r.path ++ [a] ++ [b]⟩ g (K v) = (walk g [a, b] v).map fun q => (q.1, K q.2) := by
  rw [List.append_assoc]; exact H.deep _ g v

theorem inList_at {β : Type} (g : Val X → Res (β × Val X)) {l : List (Val X)} {i : Nat} {v : Val X} (h : l[i]? = some v) : inList g i l = (g v).map fun p => (p.1, l.set i p.2) := by
  induction l generalizing i with
  | nil => simp at h
  | cons w l ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ i => simp only [List.getElem?_cons_succ] at h; simp only [inList, ih h, List.set_cons_succ]; cases g v <;> rfl

theorem inEnv_at {β : Type} (g : Val X → Res (β × Val X)) (a b : List (String × Val X)) (x : String) (v : Val X) :
    inEnv b.length g (a ++ (x, v) :: b) = (g v).map fun p => (p.1, a ++ (x, p.2) :: b) := by
  induction a with
  | nil => simp [inEnv]
  | cons q a ih =>
    obtain ⟨y, w⟩ := q
    simp only [List.cons_append, inEnv, ih]
    rw [ite_eq_right (by simp; omega)]
    cases g v <;> rfl

/-- A variable of the running function. -/
theorem hole_var (a b : List (String × Val X)) (x type file : String) (s : St X) : Hole ⟨s.length, b.length, []⟩ (s.length + 1) fun v => ⟨a ++ (x, v) :: b, type, file⟩ :: s where
  low := by simp
  len v := by simp
  hits g v := by
    simp only [inStack, ite_true, walk, inEnv_at]
    cases g v <;> rfl

/-! ## Loops that may end early -/

/-- What a round of a loop leaves: `Q` if the loop goes on, `E` if it ends here, and `F` for a `return`. -/
def Left {α : Type} (o : Out X α) (Q E : St X → Prop) (F : Val X → St X → Prop) : Prop := match o with
  | .ok _ t | .cont t => Q t
  | .brk t => E t
  | .ret v t => F v t
  | .no _ => False

/-- **A loop with an invariant.** It ends, or its function returns. -/
theorem loop_left {α : Type} {body : α → M X Unit} {l : List α} (Q : Nat → St X → Prop) (F : Val X → St X → Prop)
    (h : ∀ i a, l[i]? = some a → ∀ s, Q i s → Left (inBlock (body a) s) (Q (i+1)) (Q l.length) F) {s : St X} (h0 : Q 0 s) :
    (∃ t, loop body l s = .ok .unit t ∧ Q l.length t) ∨ ∃ v t, loop body l s = .ret v t ∧ F v t := by
  suffices ∀ (l : List α) (k : Nat) (E : St X → Prop), (∀ i a, l[i]? = some a → ∀ s, Q (k+i) s → Left (inBlock (body a) s) (Q (k+i+1)) E F) → (∀ s, Q (k+l.length) s → E s) → ∀ s, Q k s →
      (∃ t, loop body l s = .ok .unit t ∧ E t) ∨ ∃ v t, loop body l s = .ret v t ∧ F v t from
    this l 0 (Q l.length) (by simpa using h) (by simp) s h0
  intro l; induction l with
  | nil => intro k E _ hE s hs; exact .inl ⟨s, rfl, hE s hs⟩
  | cons a l ih =>
    intro k E h hE s hs
    have h1 := h 0 a rfl s hs
    have next := ih (k+1) E (fun i b hb s hs => by
      have := h (i+1) b (by simpa using hb) s (by rw [show k + (i+1) = k+1+i by omega]; exact hs)
      rwa [show k + (i+1) + 1 = k+1+i+1 by omega] at this) (fun s hs => hE s (by simpa [Nat.add_assoc, Nat.add_comm 1] using hs))
    simp only [loop]
    cases e : inBlock (body a) s with
    | ok u t => rw [e] at h1; exact next t h1
    | cont t => rw [e] at h1; exact next t h1
    | brk t => rw [e] at h1; exact .inl ⟨t, rfl, h1⟩
    | ret v t => rw [e] at h1; exact .inr ⟨v, t, rfl, h1⟩
    | no w => rw [e] at h1; exact h1.elim

/-- A loop with an invariant and no `return`. -/
theorem loop_ends {α : Type} {body : α → M X Unit} {l : List α} (Q : Nat → St X → Prop)
    (h : ∀ i a, l[i]? = some a → ∀ s, Q i s → Left (inBlock (body a) s) (Q (i+1)) (Q l.length) fun _ _ => False) {s : St X} (h0 : Q 0 s) : ∃ t, loop body l s = .ok .unit t ∧ Q l.length t := by
  rcases loop_left Q (fun _ _ => False) h h0 with h | ⟨_, _, _, h⟩
  · exact h
  · exact h.elim

/-! ## Closures -/

/-- **A closure that is called from another function.** Its own function waits below, with the variables `top` that it got since. -/
theorem run_closure_below (T : Texts) (R : Reads X) (ev : Rs → M X (Val X)) (a k : Nat) (ps b : Rs) (vs : List (Val X)) (g : Frame X) (top base : List (String × Val X)) (type file : String) (s : St X)
    (ha : s.length = a) (hk : base.length = k) : applyTo T R ev (.clo a k ps b) vs (g :: ⟨top ++ base, type, file⟩ :: s) = match bindPats ps vs with
    | .error w => .no w
    | .ok .none => .no .stuck
    | .ok (.some e) => match ev b (⟨e ++ base, type, file⟩ :: s) with
      | .ok v t | .ret v t => .ok v (g :: match trim k t with | h :: hs => { h with env := top ++ h.env } :: hs | [] => [])
      | .brk _ | .cont _ => .no .stuck
      | .no w => .no w := by
  subst ha hk
  show (do match ← lift (bindPats ps vs) with | .some e => inClosure s.length base.length e (ev b) | .none => stuck : M X (Val X)) _ = _
  rw [run_bind, run_lift]
  cases bindPats ps vs with
  | error w => rfl
  | ok o => cases o with
    | none => rfl
    | some e =>
      dsimp only
      unfold inClosure
      have h1 : (g :: ⟨top ++ base, type, file⟩ :: s : St X).length - (s.length + 1) = 1 := by simp
      simp only [h1, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.length_append, Nat.add_sub_cancel, List.take_left, List.drop_left]
      cases ev b (⟨e ++ base, type, file⟩ :: s) with
      | ok v t | ret v t => dsimp only; cases trim base.length t <;> rfl
      | _ => rfl

/-- `find` with a test that changes nothing. -/
theorem pickFirst_all {f : Fun X} (B : Val X → Bool) {l : List (Val X)} {s : St X} (h : ∀ v ∈ l, f [v.borrow] s = .ok (.bool (B v)) s) : pickFirst f l s = .ok (opt (l.find? B)) s := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    show (do if ← truth (← f [v.borrow]) then pure (.some v) else pickFirst f l : M X (Val X)) s = _
    have hv := h v (by simp)
    generalize f [v.borrow] = m at hv
    have hv : (m : M X (Val X)) s = _ := hv
    rw [run_bind, hv]; dsimp only; rw [run_bind, run_truth]; dsimp only; rw [List.find?_cons]
    cases B v
    · exact ih fun v m => h v (by simp [m])
    · rfl

/-! ## More forms -/
section
variable (T : Texts) (R : Reads X) (ev : Rs → M X (Val X)) (s : St X)
theorem run_opAssign (op p e) : step T R ev (.opAssign op p e) s = (do
    let w ← ev e
    let r ← place ev p
    let v ← lookAt r
    let u ← lift (binary R op v w)
    putAt r u
    pure .unit : M X (Val X)) s := rfl
theorem run_rep (e n) : step T R ev (.rep e n) s = (do
    let v ← lift (← ev e).copy
    match ← ev n with | .int n _ => pure (.list ((List.replicate n.toNat v).map Val.borrow)) | _ => stuck : M X (Val X)) s := rfl
theorem run_arr (es) : step T R ev (.arr es) s = (do let vs ← args ev es; pure (.list vs) : M X (Val X)) s := rfl
theorem run_look_arr (e) : look R ev (.arr e) s = (do let v ← ev (.arr e); pure v.borrow : M X (Val X)) s := rfl
theorem run_look_cast (e t) : look R ev (.cast e t) s = (do let v ← ev (.cast e t); pure v.borrow : M X (Val X)) s := rfl
theorem run_brk : step T R ev .brk s = .brk s := rfl
theorem run_cont : step T R ev .cont s = .cont s := rfl
theorem run_deref (e) : step T R ev (.deref e) s = look R ev e s := rfl
theorem run_index (e i) : step T R ev (.index e i) s = look R ev (.index e i) s := rfl
theorem run_flt (m e) : step T R ev (.flt m e) s = .ok (.flt (R.literal m e) true) s := rfl
theorem run_place_field (e g) : place ev (.field e g) s = (do let r ← place ev e; pure { r with path := r.path ++ [.field g] } : M X Ref) s := rfl
theorem run_place_index (e i) : place ev (.index e i) s = (do
    let r ← place ev e
    match ← ev i with
    | .int n _ => pure { r with path := r.path ++ [.at_ n.toNat] }
    | _ => stuck : M X Ref) s := rfl
theorem run_place_deref (e) : place ev (.deref e) s = place ev e s := rfl
theorem run_writeWith (e m t as) (h : isWrite m (argCount as) = false) (h' : writesWith m = true) (h0 : (m = "extend") = False) (h1 : (m = "iter_mut") = False) (h2 : (m = "get_mut") = False) :
    step T R ev (.mcall e m t as) s = (do
    let r ← pointer ev e
    match ← args ev as with
    | [f] => writeWith T R ev m r f
    | _ => stuck : M X (Val X)) s := by
  rw [run_method]; unfold callMethod
  simp only [h, h', h0, h1, h2, ite_false, ite_true, false_and, Bool.false_eq_true]; rfl
theorem run_get_mut (e t as) : step T R ev (.mcall e "get_mut" t as) s = (do
    let r ← place ev e
    match ← args ev as, ← lookAt r with
    | [.int n _], .list l => pure (if n.toNat < l.length then .some (.ref { r with path := r.path ++ [.at_ n.toNat] }) else .none)
    | _, _ => stuck : M X (Val X)) s := by
  rw [run_method]; unfold callMethod; simp only [String.reduceEq, false_and, ite_false, ite_true]; rfl
theorem run_iter_mut (e t as) : step T R ev (.mcall e "iter_mut" t as) s = (do
    let r ← place ev e
    match ← lookAt r with | .list l => pure (.list (pointers r l.length)) | _ => stuck : M X (Val X)) s := by
  rw [run_method]; unfold callMethod; simp only [String.reduceEq, false_and, ite_false, ite_true]; rfl
/-- An arm with a guard. -/
theorem run_arm_if (p g b r : Rs) (v : Val X) (hg : (g = .nil) = False) : arms ev (.cons (.arm p g b) r) v s = match bindPat p v.borrow with
    | .error w => .no w
    | .ok .none => arms ev r v s
    | .ok (.some e) => (do
      let yes ← inBlock do push e; truth (← ev g)
      if yes then match ← lift (bindPat p v) with | .some e => inBlock do push e; ev b | .none => stuck
      else arms ev r v : M X (Val X)) s := by
  show (do match ← lift (bindPat p v.borrow) with
    | .none => arms ev r v
    | .some e => do
      let yes ← if g = Rs.nil then pure true else inBlock do push e; truth (← ev g)
      if yes then match ← lift (bindPat p v) with | .some e => inBlock do push e; ev b | .none => stuck
      else arms ev r v : M X (Val X)) s = _
  rw [run_bind, run_lift]
  cases bindPat p v.borrow with
  | error w => rfl
  | ok o => cases o with
    | none => rfl
    | some e => dsimp only; rw [ite_eq_right (by simpa using hg)]
end

theorem run_apply_fn {X : Type} (T : Texts) (R : Reads X) (ev : Rs → M X (Val X)) (n : String) (vs : List (Val X)) (s : St X) (h : (n = "Some") = False) : applyTo T R ev (.tag n) vs s = callFn T R ev n vs s := by
  show (if n = "Some" then _ else _ : M X (Val X)) s = _
  rw [ite_eq_right (by simpa using h)]
theorem run_apply_some {X : Type} (T : Texts) (R : Reads X) (ev : Rs → M X (Val X)) (v : Val X) (s : St X) : applyTo T R ev (.tag "Some") [v] s = .ok (.some v) s := rfl
theorem run_loop1 {X α : Type} (body : α → M X Unit) (a : α) (as : List α) (s : St X) : loop body (a :: as) s = match inBlock (body a) s with
    | .ok _ s | .cont s => loop body as s
    | .brk s => .ok .unit s
    | .ret v s => .ret v s
    | .no w => .no w := rfl

/-! ## Reads that move nothing -/

theorem leave_loadx (x : X) : leave (.load x : Val X) = .load x := rfl
theorem leave_seen (p) : leave (.seen p : Val X) = .seen p := rfl
theorem leave_some_seen (p) : leave (.some (.seen p) : Val X) = .some (.seen p) := rfl
theorem leave_some_int (a b) : leave (.some (.int a b) : Val X) = .some (.int a b) := rfl
theorem leave_flt (a b) : leave (.flt a b : Val X) = .flt a b := rfl
theorem leave_clo (a b c d) : leave (.clo a b c d : Val X) = .clo a b c d := rfl

theorem through_seen (R : Reads X) (g : String) (p : Entry.Post) (s : St X) : through R g (.seen p) s = match postField g p with | .ok v => .ok v s | .error w => .no w := by
  show lift (postField g p) s = _
  rw [run_lift]; cases postField g p <;> rfl
theorem through_load (R : Reads X) (g : String) (x : X) (s : St X) : through R g (.load x) s = .ok (R.field (.load x) g).borrow s := rfl
theorem through_tup (R : Reads X) (g : String) (vs : List (Val X)) (s : St X) : through R g (.tup vs) s = match (place? g).bind (vs[·]?) with | .some v => .ok v s | .none => .no .stuck := by
  show lift (field R g (.tup vs)) s = _
  rw [run_lift]; unfold field; cases (place? g).bind (vs[·]?) <;> rfl

theorem fieldOf_borrow (g : String) (fs : List (String × Val X)) : fieldOf g (borrowFields fs) = (fieldOf g fs).map Val.borrow := by
  induction fs with
  | nil => rfl
  | cons p fs ih => obtain ⟨h, v⟩ := p; simp only [borrowFields, fieldOf, ih]; split <;> rfl

/-! ## Numbers -/

theorem small_nat {n : Int} (h : 0 ≤ n) (h' : n < 2 ^ 64) : small n false = (.ok (.int n false) : Res (Val X)) := by
  unfold small; rw [ite_eq_right (by decide), ite_eq_right (by omega)]

section
variable (R : Reads X) (a b : Int) (s t : Bool)
theorem int_lt : binary R "<" (.int a s) (.int b t) = .ok (.bool (decide (a < b))) := by
  show compared "<" (some (compare a b)) = _
  simp only [compared, String.reduceEq, ite_false, ite_true]; rw [show (some (compare a b) == some Ordering.lt) = decide (a < b) by rw [Bool.eq_iff_iff]; simp [Int.compare_eq_lt]]
theorem int_gt : binary R ">" (.int a s) (.int b t) = .ok (.bool (decide (b < a))) := by
  show compared ">" (some (compare a b)) = _
  simp only [compared, String.reduceEq, ite_false, ite_true]; rw [show (some (compare a b) == some Ordering.gt) = decide (b < a) by rw [Bool.eq_iff_iff]; simp [Int.compare_eq_gt]]
theorem int_ge : binary R ">=" (.int a s) (.int b t) = .ok (.bool (decide (b ≤ a))) := by
  show compared ">=" (some (compare a b)) = _
  simp only [compared, String.reduceEq, ite_false, ite_true]
  rw [show (some (compare a b) == some Ordering.gt || some (compare a b) == some Ordering.eq) = decide (b ≤ a) by rw [Bool.eq_iff_iff]; simp [Int.compare_eq_gt]; omega]
theorem int_eq : binary R "==" (.int a s) (.int b t) = .ok (.bool (decide (a = b))) := by
  show compared "==" (some (compare a b)) = _
  simp only [compared, ite_true]; rw [show (some (compare a b) == some Ordering.eq) = decide (a = b) by rw [Bool.eq_iff_iff]; simp]
theorem int_ne : binary R "!=" (.int a s) (.int b t) = .ok (.bool (!decide (a = b))) := by
  show compared "!=" (some (compare a b)) = _
  simp only [compared, String.reduceEq, ite_false, ite_true, bne]; rw [show (some (compare a b) == some Ordering.eq) = decide (a = b) by rw [Bool.eq_iff_iff]; simp]
theorem int_add : binary R "+" (.int a s) (.int b t) = small (a + b) (s || t) := by simp only [binary, isOrder, String.reduceEq, or_false, decide_false, Bool.false_eq_true, ite_false, ite_true]
theorem int_sub : binary R "-" (.int a s) (.int b t) = small (a - b) (s || t) := by simp only [binary, isOrder, String.reduceEq, or_false, decide_false, Bool.false_eq_true, ite_false, ite_true]
theorem int_mul : binary R "*" (.int a s) (.int b t) = small (a * b) (s || t) := by simp only [binary, isOrder, String.reduceEq, or_false, decide_false, Bool.false_eq_true, ite_false, ite_true]
theorem int_div : binary R "/" (.int a s) (.int b t) = if b = 0 then .error .panic else small (a.tdiv b) (s || t) := by simp only [binary, isOrder, String.reduceEq, or_false, decide_false, Bool.false_eq_true, ite_false, ite_true]
theorem int_mod : binary R "%" (.int a s) (.int b t) = if b = 0 then .error .panic else small (a.tmod b) (s || t) := by simp only [binary, isOrder, String.reduceEq, or_false, decide_false, Bool.false_eq_true, ite_false, ite_true]
end

theorem free_each {l : List (Val X)} : anyHolds true false l = false ↔ ∀ v ∈ l, v.holds true false = false := by induction l <;> simp_all [anyHolds]
theorem free_nats (l : List Nat) : anyHolds true false (l.map nat : List (Val X)) = false := by induction l <;> simp_all [anyHolds, Val.holds]
theorem borrow_nats (l : List Nat) : borrows (l.map nat : List (Val X)) = l.map nat := looks_free _ (free_nats l)
theorem free_bools (l : List Bool) : anyHolds true false (l.map .bool : List (Val X)) = false := by induction l <;> simp_all [anyHolds, Val.holds]
theorem borrow_bools (l : List Bool) : borrows (l.map .bool : List (Val X)) = l.map .bool := looks_free _ (free_bools l)
theorem free_seen (l : List Entry.Post) : anyHolds true false (l.map .seen : List (Val X)) = false := by induction l <;> simp_all [anyHolds, Val.holds]
theorem borrow_seen (l : List Entry.Post) : borrows (l.map .seen : List (Val X)) = l.map .seen := looks_free _ (free_seen l)
theorem leave_seens (l : List Entry.Post) : leave (.list (l.map .seen) : Val X) = .list (l.map .seen) := leave_free (by simpa [Val.holds] using free_seen l)
theorem leave_nats (l : List Nat) : leave (.list (l.map nat) : Val X) = .list (l.map nat) := leave_free (by simpa [Val.holds] using free_nats l)
theorem leave_bools (l : List Bool) : leave (.list (l.map .bool) : Val X) = .list (l.map .bool) := leave_free (by simpa [Val.holds] using free_bools l)
theorem borrow_posts (l : List Entry.Post) : borrows (l.map .post : List (Val X)) = l.map .seen := by induction l <;> simp_all [borrows, Val.borrow]
theorem items_upTo (n : Nat) : (upTo 0 n : List (Val X)) = (List.range n).map nat := by simp [upTo, List.range_eq_range']

/-! ## Names -/

open Lean Meta in
/-- Look a written name up in the tables of the evaluator. The kernel checks the answer. -/
def lookUp (e : Expr) : Simp.SimpM Simp.DStep := do
  let r ← whnfD e
  if r.isAppOf ``Option.none || r.isAppOf ``Option.some || r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then return .done r else return .continue
dsimproc_decl at_constant (Texts.constant published _) := lookUp
dsimproc_decl at_function (Texts.function published _ _) := lookUp
dsimproc_decl at_method (Texts.method published _ _) := lookUp
dsimproc_decl at_outsideMethod (outsideMethod _) := lookUp
dsimproc_decl at_outsideFunction (outsideFunction _) := lookUp
dsimproc_decl at_telemetryFunction (telemetryFunction _) := lookUp

/-- `blends`, with the forms above. -/
macro "steps" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| blends [$ls,*, ↓run_opAssign, ↓run_rep, ↓run_arr, ↓run_brk, ↓run_cont, ↓run_deref, ↓run_index, ↓run_flt, ↓run_not, ↓run_and, ↓run_letc, ↓run_bool,
  ↓run_place_field, ↓run_place_index, ↓run_place_deref, ↓run_arm, ↓run_arm_if, ↓run_look_field, ↓run_look_addr, ↓run_look_index, ↓run_look_path, ↓run_look_call, ↓run_look_arr, ↓run_look_cast, ↓run_field, ↓through_struct, ↓through_seen, ↓through_load, ↓through_tup, postField, place?, ↓run_higher, ↓run_clos, ↓run_closure_at, lastFn, higher,
  field, fieldOf, index, anyField, borrowFields, Int.toNat_natCast, Int.toNat_zero, List.getElem?_map, free_nats, borrow_nats, free_bools, borrow_bools, free_seen, borrow_seen, Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.true_or,
  Nat.add_sub_cancel_left, int_lt, int_gt, int_ge, int_eq, int_ne, int_add, int_sub, int_mul, int_div, int_mod, leave_loadx, leave_seen, leave_some_seen, leave_some_int, leave_seens, leave_nats, leave_bools, leave_flt, leave_clo, at_constant, at_function, at_method, at_outsideMethod, at_outsideFunction, at_telemetryFunction, String.reduceAppend])

end SlotProof
