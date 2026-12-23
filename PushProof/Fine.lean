import BlenderProof.Eval

/-!
**What a value may hold, and what a run may touch.** The proof that `BlenderSelector` makes no push item needs a rule for texts that never name one.

`clean e` reads the text `e`: it builds no `Item::PushToHome`, and it calls neither `pin_push_to_home`, which does, nor `select`, which calls that. Patterns are left out, since a pattern makes nothing.

`Fine W v` says of a value: every `Item::PushToHome` in it holds one payload that the world `W` allows, and nothing else. A forged push item, `Item::PushToHome` around an ad or around a new
struct, is a value like any other for the evaluator, which does not stop at one. `Fine` is false for it.

`W` also names one frame, the ground, some of whose variables are kept: no pointer leads to them and no text reads them. So `push_to_home` still holds what `partition_feed_items` put there after
the ads blender ran.
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type}

/-- The one function whose text builds a push item. -/
@[simp] abbrev pin : String := "pin_push_to_home"

/-- The text builds no push item and calls nothing that does. -/
def clean : Rs → Bool
  | .path p => p != "Item::PushToHome" && p != pin
  | .var x => x != pin
  | .mcall e m _ a => m != "select" && clean e && clean a
  | .cons a b | .and a b | .or a b | .index a b | .call a b | .range a b | .bin _ a b | .assign a b | .opAssign _ a b | .rep a b | .mtch a b => clean a && clean b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a | .semi a | .ret a | .init _ a | .tup a | .arr a | .cast a _ | .clos _ a | .letc _ a => clean a
  | .arm _ a b | .letS _ _ a b | .forE _ a b => clean a && clean b
  | .struct n a b => n != pin && clean a && clean b
  | .ite a b c => clean a && clean b && clean c
  | .fn _ _ _ b | .const _ _ b => clean b
  | _ => true

structure World (X : Type) where
  /-- The frames below the ground. They stay as they are. -/
  below : St X
  /-- The places of the ground that are kept. -/
  kept : Nat → Prop
  /-- The names of the variables in those places. -/
  names : List String
  /-- What is known of their values. -/
  holds : String → Val X → Prop
  /-- The functions that the text of the ground calls by name. -/
  calls : List String
  /-- The text of the ground has no `return`. -/
  quiet : Bool
  /-- The payloads that a push item may have. -/
  O : X → Prop

/-- Names that a pattern of the ground does not bind. -/
def World.taken (W : World X) (x : String) : Bool := W.names.contains x || W.calls.contains x

/-- The pattern binds none of them. -/
def World.binds (W : World X) : Rs → Bool
  | .var x | .bindMut x => !W.taken x
  | .alt a b | .cons a b => W.binds a && W.binds b
  | .call _ a | .tup a | .arr a | .init _ a | .struct _ a _ => W.binds a
  | _ => true

/-- The last argument is a closure that is written there. -/
def closes : Rs → Bool | .cons (.clos _ _) .nil | .cons _ (.cons (.clos _ _) .nil) => true | _ => false

/-- What the text of the ground may do besides: it does not read what is kept, it calls what `W.calls` lists, it returns early only if `W` lets it, and it gives a method no function but a closure that it writes there. -/
def World.calm (W : World X) : Rs → Bool
  | .var x => !W.names.contains x
  | .mcall e m _ a => W.calm e && W.calm a && (closes a || !(takesFn m || writesWith m))
  | .call (.path _) a => W.calm a
  | .call (.var f) a => (f == "while" || f == "..=" || W.calls.contains f) && W.calm a
  | .call _ _ => false
  | .cons a b | .and a b | .or a b | .index a b | .range a b | .bin _ a b | .assign a b | .opAssign _ a b | .rep a b | .mtch a b => W.calm a && W.calm b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .blk a | .semi a | .init _ a | .tup a | .arr a | .cast a _ => W.calm a
  | .tryE a | .ret a => !W.quiet && W.calm a
  | .clos p a | .letc p a => W.binds p && W.calm a
  | .arm p a b | .letS p _ a b | .forE p a b => W.binds p && W.calm a && W.calm b
  | .struct _ a b => W.calm a && W.calm b
  | .ite a b c => W.calm a && W.calm b && W.calm c
  | .fn _ _ _ b | .const _ _ b => W.calm b
  | _ => true

/-- The level of the ground. -/
def World.base (W : World X) : Nat := W.below.length
/-- The places that a pointer may lead to. -/
def World.may (W : World X) (r : Ref) : Prop := W.base < r.level ∨ r.level = W.base ∧ ¬W.kept r.slot

variable (W : World X)

mutual
/-- See the head of this file. -/
def Fine : Val X → Prop
  | .some v => Fine v
  | .list vs | .tup vs => Fines vs
  | .con n vs => (n = "Item::PushToHome" → ∃ x, vs = [.load x] ∧ W.O x) ∧ Fines vs
  | .struct n fs => n ≠ pin ∧ FineFields fs
  | .tag n => n ≠ pin
  | .ref r => W.may r
  | .clo l d ps b => W.base ≤ l ∧ clean b = true ∧ (l = W.base → W.binds ps = true ∧ W.calm b = true ∧ ∀ j, d ≤ j → ¬W.kept j)
  | _ => True
def Fines : List (Val X) → Prop
  | [] => True
  | v :: vs => Fine v ∧ Fines vs
def FineFields : List (String × Val X) → Prop
  | [] => True
  | (_, v) :: r => Fine v ∧ FineFields r
end

attribute [simp] Fine

variable {W}

@[simp] theorem fines_nil : Fines W ([] : List (Val X)) ↔ True := by simp [Fines]
@[simp] theorem fines_cons {v : Val X} {vs} : Fines W (v :: vs) ↔ Fine W v ∧ Fines W vs := by simp [Fines]
@[simp] theorem fields_nil : FineFields W ([] : List (String × Val X)) ↔ True := by simp [FineFields]
@[simp] theorem fields_cons {p : String × Val X} {vs} : FineFields W (p :: vs) ↔ Fine W p.2 ∧ FineFields W vs := by obtain ⟨f, v⟩ := p; simp [FineFields]

theorem fines_iff {vs : List (Val X)} : Fines W vs ↔ ∀ v ∈ vs, Fine W v := by induction vs <;> simp_all
theorem fields_iff {vs : List (String × Val X)} : FineFields W vs ↔ ∀ p ∈ vs, Fine W p.2 := by induction vs <;> simp_all

@[simp] theorem fines_append {a b : List (Val X)} : Fines W (a ++ b) ↔ Fines W a ∧ Fines W b := by
  simp only [fines_iff, List.mem_append]; exact ⟨fun h => ⟨fun v m => h v (.inl m), fun v m => h v (.inr m)⟩, fun h v m => m.elim (h.1 v) (h.2 v)⟩
@[simp] theorem fields_append {a b : List (String × Val X)} : FineFields W (a ++ b) ↔ FineFields W a ∧ FineFields W b := by
  simp only [fields_iff, List.mem_append]; exact ⟨fun h => ⟨fun v m => h v (.inl m), fun v m => h v (.inr m)⟩, fun h v m => m.elim (h.1 v) (h.2 v)⟩
theorem fines_sub {a b : List (Val X)} (h : ∀ v ∈ a, v ∈ b) (hb : Fines W b) : Fines W a := fines_iff.2 fun v m => fines_iff.1 hb v (h v m)
theorem fields_sub {a b : List (String × Val X)} (h : ∀ v ∈ a, v ∈ b) (hb : FineFields W b) : FineFields W a := fields_iff.2 fun v m => fields_iff.1 hb v (h v m)
theorem fines_get {l : List (Val X)} (h : Fines W l) {n : Nat} {v} (e : l[n]? = some v) : Fine W v := fines_iff.1 h v (List.mem_of_getElem? e)
theorem fine_opt {o : Option (Val X)} (h : ∀ v, o = some v → Fine W v) : Fine W (opt o) := by
  cases o with
  | none => simp [opt]
  | some v => simpa [opt] using h v rfl
theorem fines_map {α : Type} {f : α → Val X} {l : List α} (h : ∀ a ∈ l, Fine W (f a)) : Fines W (l.map f) :=
  fines_iff.2 fun _ m => let ⟨a, ma, e⟩ := List.mem_map.1 m; e ▸ h a ma

mutual
/-- A look at a fine value is fine. -/
theorem fine_borrow {v : Val X} (h : Fine W v) : Fine W v.borrow := by
  cases v with
  | some v => simp only [Val.borrow, Fine] at h ⊢; exact fine_borrow h
  | list vs => simp only [Val.borrow, Fine] at h ⊢; exact fines_borrows h
  | tup vs => simp only [Val.borrow, Fine] at h ⊢; exact fines_borrows h
  | con n vs =>
    simp only [Val.borrow, Fine] at h ⊢
    refine ⟨fun e => ?_, fines_borrows h.2⟩
    obtain ⟨x, rfl, o⟩ := h.1 e
    exact ⟨x, by simp [borrows, Val.borrow], o⟩
  | struct n fs => simp only [Val.borrow, Fine] at h ⊢; exact ⟨h.1, fields_borrow h.2⟩
  | _ => exact h
theorem fines_borrows {vs : List (Val X)} (h : Fines W vs) : Fines W (borrows vs) := by
  cases vs with
  | nil => simp [borrows]
  | cons v vs => simp only [borrows, fines_cons] at h ⊢; exact ⟨fine_borrow h.1, fines_borrows h.2⟩
theorem fields_borrow {fs : List (String × Val X)} (h : FineFields W fs) : FineFields W (borrowFields fs) := by
  cases fs with
  | nil => simp [borrowFields]
  | cons p fs => obtain ⟨f, v⟩ := p; simp only [borrowFields, fields_cons] at h ⊢; exact ⟨fine_borrow h.1, fields_borrow h.2⟩
end

/-- **An outside function hands out no push item that it was not given**, and no pointer and no closure either: what holds of its arguments holds of its answer. In Rust the types say so. None of
these functions gives a `FeedItem`, a `PushToHomePost` or a reference to a variable of the caller. -/
structure Honest (R : Reads X) : Prop where
  field : ∀ (W : World X) v f, Fine W v → Fine W (R.field v f)
  method : ∀ (W : World X) m v as, Fine W v → Fines W as → Fine W (R.method m v as)
  function : ∀ (W : World X) f as, Fines W as → Fine W (R.function f as)

/-! ## The library -/

/-- If it gives something, `P` holds for that. -/
def Gives {α : Type} (P : α → Prop) (r : Res α) : Prop := ∀ a, r = .ok a → P a
section
variable {α : Type} {P Q : α → Prop}
theorem Gives.error {e} : Gives P (.error e) := by intro a h; cases h
theorem Gives.ok {a : α} (h : P a) : Gives P (.ok a) := by intro b e; cases e; exact h
theorem gives_ite {c : Prop} [Decidable c] {a b : Res α} (ha : Gives P a) (hb : Gives P b) : Gives P (if c then a else b) := by split <;> assumption
theorem Gives.mono {r : Res α} (h : Gives P r) (g : ∀ a, P a → Q a) : Gives Q r := fun a e => g a (h a e)
end

macro "leaf" : tactic => `(tactic| first
  | exact Gives.error
  | (refine Gives.ok ?_; first | (simp; done) | (simp_all; done)))

theorem fines_nats (l : List Nat) : Fines W (l.map (nat : Nat → Val X)) := fines_map (by simp)
@[simp] theorem fines_upTo (a b : Int) : Fines W (upTo a b : List (Val X)) := fines_nats _
@[simp] theorem fine_nats (l : List Nat) : Fine W (nats l : Val X) := by simp [nats, fines_nats]

theorem items_fine {v : Val X} {l : List (Val X)} (e : items v = some l) (h : Fine W v) : Fines W l := by
  unfold items at e; split at e <;> simp at e <;> subst e <;> simp_all

theorem flat_fine {l r : List (Val X)} (e : flat l = some r) (h : Fines W l) : Fines W r := by
  induction l generalizing r with
  | nil => simp [flat] at e; subst e; simp
  | cons v l ih =>
    simp only [flat] at e; split at e
    · rename_i h1 h2; simp at e; subst e
      simp only [fines_cons] at h
      exact fines_append.2 ⟨items_fine h1 h.1, ih h2 h.2⟩
    · simp at e

theorem unzipped_fine {l : List (Val X)} {p} (e : unzipped l = some p) (h : Fines W l) : Fines W p.1 ∧ Fines W p.2 := by
  induction l generalizing p with
  | nil => simp [unzipped] at e; subst e; simp
  | cons v l ih =>
    unfold unzipped at e; split at e
    · simp_all
    · rename_i he; cases he
      cases hu : unzipped l with
      | none => simp [hu] at e
      | some q => simp [hu] at e; subst e; have := ih hu (by simp_all); simp_all
    · simp at e

theorem compared_fine {op r} : Gives (Fine W) (compared op r : Res (Val X)) := by
  unfold compared; repeat' apply gives_ite
  all_goals leaf
theorem small_fine {n s} : Gives (Fine W) (small n s : Res (Val X)) := by
  unfold small; repeat' apply gives_ite
  all_goals leaf
theorem binary_fine (R : Reads X) (op a b) : Gives (Fine W) (binary R op a b) := by
  unfold binary; split <;> (try dsimp only) <;> repeat' apply gives_ite
  all_goals first | leaf | exact compared_fine | exact small_fine
theorem cast_fine (R : Reads X) (t v) : Gives (Fine W) (castTo R t v) := by
  unfold castTo; dsimp only; repeat' apply gives_ite
  all_goals (try split) <;> leaf
theorem postField_fine (f p) : Gives (Fine W) (postField f p : Res (Val X)) := by
  unfold postField; split
  all_goals first
    | leaf
    | (refine Gives.ok (fine_opt fun v e => ?_); simp only [Option.map_eq_some_iff] at e; obtain ⟨_, _, rfl⟩ := e; simp; done)
theorem fieldOf_fine {f : String} {l : List (String × Val X)} {v : Val X} (e : fieldOf f l = some v) (h : FineFields W l) : Fine W v := by
  induction l with
  | nil => simp [fieldOf] at e
  | cons a l ih =>
    simp only [fieldOf] at e; simp only [fields_cons] at h; split at e
    · simp at e; exact e ▸ h.1
    · exact ih e h.2
theorem field_fine {R : Reads X} (H : Honest R) (f) {v} (h : Fine W v) : Gives (Fine W) (field R f v) := by
  unfold field; split
  · split
    · rename_i e; exact Gives.ok (fieldOf_fine e (by simp_all))
    · leaf
  · split
    · rename_i e
      refine Gives.ok ?_
      cases hn : place? f with
      | none => simp [hn] at e
      | some n => simp [hn] at e; exact fines_get (by simpa using h) e
    · leaf
  · exact postField_fine _ _
  · exact postField_fine _ _
  all_goals first | leaf | exact Gives.ok (fine_borrow (H.field _ _ _ h))
theorem index_fine {v : Val X} (i : Val X) (h : Fine W v) : Gives (Fine W) (index v i) := by
  unfold index; split
  · split
    · rename_i e; exact Gives.ok (fines_get (by simpa using h) e)
    · leaf
  · split
    · refine Gives.ok ?_; simp only [Fine] at h ⊢; exact fines_sub (fun v m => List.mem_of_mem_drop m) h
    · leaf
  · split
    · refine Gives.ok ?_; simp only [Fine] at h ⊢; exact fines_sub (fun v m => List.mem_of_mem_take (List.mem_of_mem_drop m)) h
    · leaf
  · leaf

theorem fines_windows (n : Nat) {l : List (Val X)} (h : Fines W l) : Fines W (windows n l) := by
  induction l with
  | nil => simp [windows]
  | cons v l ih =>
    simp only [windows]; split
    · refine fines_cons.2 ⟨?_, ih (by simp_all)⟩
      simp only [Fine]
      exact fines_map fun a m => fine_borrow (fines_iff.1 h a (List.mem_of_mem_take m))
    · simp
theorem fines_chunks (n k : Nat) {l : List (Val X)} (h : Fines W l) : Fines W (chunks n k l) := by
  induction k generalizing l with
  | zero => simp [chunks]
  | succ k ih =>
    simp only [chunks]; split
    · refine fines_cons.2 ⟨?_, ih (fines_sub (fun v m => List.mem_of_mem_drop m) h)⟩
      simp only [Fine]; exact fines_sub (fun v m => List.mem_of_mem_take m) h
    · simp

theorem sum'_fine (R : Reads X) {a l} (h : Fine W a) : Gives (Fine W) (sumOf.sumOf' R a l) := by
  induction l generalizing a with
  | nil => simp only [sumOf.sumOf']; exact Gives.ok h
  | cons v l ih =>
    simp only [sumOf.sumOf']; split
    · rename_i e; exact ih (binary_fine R _ _ _ _ e)
    · leaf
theorem sum_fine (R : Reads X) {l} (h : Fines W l) : Gives (Fine W) (sumOf R l) := by
  unfold sumOf; split
  · leaf
  · leaf
  · split
    · rename_i e; exact sum'_fine R (binary_fine R _ _ _ _ e)
    · leaf
theorem least_fine (o) {l : List (Val X)} {b : Option (Val X)} (h : Fines W l) (hb : ∀ v, b = some v → Fine W v) : Gives (Fine W) (least o l b) := by
  induction l generalizing b with
  | nil => simp only [least]; exact Gives.ok (fine_opt hb)
  | cons v l ih =>
    simp only [fines_cons] at h
    cases b with
    | none => simp only [least]; exact ih h.2 (by rintro _ ⟨⟩; exact h.1)
    | some b =>
      simp only [least]; split
      · refine ih h.2 ?_; rintro _ ⟨⟩; split
        · exact h.1
        · exact hb b rfl
      · leaf
theorem copy_fine {v : Val X} (h : Fine W v) : Gives (Fine W) v.copy := by
  unfold Val.copy; split
  · leaf
  · exact Gives.ok h

theorem listMethod_fine (R : Reads X) (m) {l as} (h : Fines W l) (ha : Fines W as) : Gives (Fine W) (listMethod R m l as) := by
  have mem {l' : List (Val X)} (s : ∀ v ∈ l', v ∈ l) : Fine W (.list l') := by simp only [Fine]; exact fines_sub s h
  unfold listMethod; split
  all_goals repeat' apply gives_ite
  all_goals first
    | leaf
    | exact copy_fine (by simpa using h)
    | exact sum_fine R h
    | exact least_fine _ h (by simp)
    | exact Gives.ok (mem fun v m => List.mem_reverse.1 m)
    | exact Gives.ok (mem fun v m => List.mem_of_mem_take m)
    | exact Gives.ok (fine_opt fun v e => fines_iff.1 h v (List.mem_of_mem_head? e))
    | exact Gives.ok (fine_opt fun v e => fines_iff.1 h v (List.mem_of_getLast? e))
    | exact Gives.ok (fine_opt fun v e => fines_get h e)
    | (refine Gives.ok ?_; simp only [Fine]; exact fines_windows _ h)
    | (refine Gives.ok ?_; simp only [Fine]; refine fines_map fun p m => ?_; have := fines_iff.1 h p.1 (List.fst_mem_of_mem_zipIdx m); simpa using this)
    | (refine Gives.ok ?_; simp only [Fine, fines_cons, fines_nil, and_true]; exact ⟨fines_sub (fun v m => List.mem_of_mem_take m) h, fines_sub (fun v m => List.mem_of_mem_drop m) h⟩)
    | (refine Gives.ok ?_; simp only [Fine, fines_cons, fines_nil, and_true]; exact ⟨fines_chunks _ _ h, fines_sub (fun v m => List.mem_of_mem_drop m) h⟩)
    | (split
       · rename_i e; refine Gives.ok ?_; simp only [Fine]; exact flat_fine e h
       · leaf)
    | (split
       · rename_i e; have := unzipped_fine e h; refine Gives.ok ?_; simpa using this
       · leaf)
    | (split
       · rename_i r e; have := items_fine e (by simpa using ha); refine Gives.ok ?_; simp only [Fine]; exact fines_append.2 ⟨h, this⟩
       · leaf)
    | (split
       · rename_i r e; have hr := items_fine e (by simpa using ha); refine Gives.ok ?_; simp only [Fine]
         refine fines_map fun p m => ?_
         have := List.of_mem_zip m
         simpa using ⟨fines_iff.1 h _ this.1, fines_iff.1 hr _ this.2⟩
       · leaf)

theorem optMethod_fine (m) {v : Option (Val X)} {as} (h : ∀ w, v = some w → Fine W w) (ha : Fines W as) : Gives (Fine W) (optMethod m v as) := by
  unfold optMethod; split
  all_goals repeat' apply gives_ite
  all_goals first
    | leaf
    | exact Gives.ok (fine_opt h)
    | exact copy_fine (fine_opt h)
    | (split
       · exact Gives.ok (h _ rfl)
       · leaf)
    | exact Gives.ok (h _ rfl)
theorem intMethod_fine (m a s) (as : List (Val X)) : Gives (Fine W) (intMethod m a s as) := by
  unfold intMethod; split
  all_goals repeat' apply gives_ite
  all_goals first
    | leaf
    | (refine Gives.ok ?_; split <;> simp)
theorem fine_order (o : Option Ordering) : Fine W (orderV o) := by rcases o with _ | _ | _ | _ <;> simp [orderV]
theorem floatMethod_fine (R : Reads X) (m a d as) : Gives (Fine W) (floatMethod R m a d as) := by
  unfold floatMethod; split
  all_goals repeat' apply gives_ite
  all_goals first
    | leaf
    | exact Gives.ok (fine_order _)
    | (split <;> leaf)

/-- A method that writes nothing. -/
theorem method_fine {R : Reads X} (H : Honest R) (m) {v as} (h : Fine W v) (ha : Fines W as) : Gives (Fine W) (method R m v as) := by
  unfold method; split
  · exact listMethod_fine R m (by simpa using h) ha
  · exact listMethod_fine R m (by simp) ha
  · exact optMethod_fine m (by rintro _ ⟨⟩; simpa using h) ha
  · exact optMethod_fine m (by simp) ha
  · exact intMethod_fine m _ _ as
  · exact floatMethod_fine R m _ _ as
  · split
    · apply gives_ite
      · refine Gives.ok ?_; split <;> simp_all
      · leaf
    · leaf
  all_goals repeat' apply gives_ite
  all_goals first | leaf | exact Gives.ok (fine_borrow (H.method _ _ _ _ h ha))

theorem mem_insertIdx {α : Type} {a b : α} {l : List α} {n : Nat} (m : a ∈ l.insertIdx n b) : a = b ∨ a ∈ l := by
  by_cases h : n ≤ l.length
  · exact (List.mem_insertIdx h).1 m
  · rw [List.insertIdx_of_length_lt (by omega)] at m; exact .inr m

/-- A method that writes: its answer and what it leaves. -/
theorem write_fine (m) {v : Val X} {as} (h : Fine W v) (ha : Fines W as) : Gives (fun p => Fine W p.1 ∧ Fine W p.2) (write m v as) := by
  unfold write; split
  · rename_i l; have h : Fines W l := by simpa using h
    repeat' apply gives_ite
    · exact Gives.ok ⟨fine_opt fun v e => fines_iff.1 h v (List.mem_of_getLast? e), by simp only [Fine]; exact fines_sub (fun v m => List.dropLast_subset _ m) h⟩
    · exact Gives.ok ⟨fine_opt fun v e => fines_iff.1 h v (List.mem_of_mem_head? e), by simp only [Fine]; exact fines_sub (fun v m => List.mem_of_mem_tail m) h⟩
    · exact Gives.ok ⟨by simp, by simp only [Fine]; exact fines_sub (fun v m => (sorted_perm leInt l).mem_iff.1 m) h⟩
    · leaf
  · rename_i l n _; have h : Fines W l := by simpa using h
    repeat' apply gives_ite
    · exact Gives.ok (by simpa using h)
    · exact Gives.ok ⟨by simp, by simp only [Fine]; exact fines_sub (fun v m => List.mem_of_mem_take m) h⟩
    · split
      · rename_i e; exact Gives.ok ⟨fines_get h e, by simp only [Fine]; exact fines_sub (fun v m => List.mem_of_mem_eraseIdx m) h⟩
      · leaf
    · exact Gives.ok ⟨by simp only [Fine]; exact fines_sub (fun v m => List.mem_of_mem_drop m) h, by simp only [Fine]; exact fines_sub (fun v m => List.mem_of_mem_take m) h⟩
    · leaf
    · leaf
  · rename_i l a _ x; have h : Fines W l := by simpa using h
    repeat' apply gives_ite
    · refine Gives.ok ⟨by simp, ?_⟩
      simp only [Fine]
      refine fines_iff.2 fun v m => ?_
      rcases mem_insertIdx m with rfl | m
      · simp_all
      · exact fines_iff.1 h v m
    · leaf
    · split
      · split
        · rename_i ha' hb
          refine Gives.ok ⟨by simp, ?_⟩
          simp only [Fine]
          refine fines_iff.2 fun v m => ?_
          rcases List.mem_or_eq_of_mem_set m with m | rfl
          · rcases List.mem_or_eq_of_mem_set m with m | rfl
            · exact fines_iff.1 h v m
            · exact fines_get h hb
          · exact fines_get h ha'
        · leaf
      · leaf
    · leaf
  · rename_i l x _; have h : Fines W l := by simpa using h
    repeat' apply gives_ite
    · refine Gives.ok ⟨by simp, ?_⟩; simp only [Fine]; exact fines_append.2 ⟨h, ha⟩
    · split
      · rename_i e; refine Gives.ok ⟨by simp, ?_⟩; simp only [Fine]; exact fines_append.2 ⟨h, items_fine e (by simpa using ha)⟩
      · leaf
    · split
      · rename_i e; split
        · leaf
        · refine Gives.ok ⟨by simp, ?_⟩; simp only [Fine]; exact fines_append.2 ⟨h, items_fine e (by simpa using ha)⟩
      · leaf
    · split
      · repeat' apply gives_ite
        · exact Gives.ok ⟨by simp only [Fine]; exact fines_sub (fun v m => List.mem_of_mem_take m) h, by simp only [Fine]; exact fines_sub (fun v m => List.mem_of_mem_drop m) h⟩
        all_goals leaf
      · leaf
    · leaf
  all_goals repeat' apply gives_ite
  all_goals first
    | leaf
    | (refine Gives.ok ⟨fine_borrow ?_, ?_⟩ <;> simp_all; done)

theorem function_fine {R : Reads X} (H : Honest R) (f) {as} (ha : Fines W as) : Gives (Fine W) (libraryFunction R f as) := by
  unfold libraryFunction; repeat' apply gives_ite
  all_goals first | leaf | exact Gives.ok (fine_borrow (H.function _ _ _ ha)) | (split <;> leaf) | (refine Gives.ok ?_; simp [nat]; done)

/-! ## Patterns -/

/-- What a pattern may bind: fine values, and in the ground no name that is taken. -/
def Bound (W : World X) (c : Bool) (e : List (String × Val X)) : Prop := ∀ p ∈ e, Fine W p.2 ∧ (c = true → W.taken p.1 = false)
theorem bound_nil {c} : Bound W c [] := by intro p m; cases m
theorem bound_one {c x v} (h : Fine W v) (hc : c = true → W.binds (.var x) = true) : Bound W c [(x, v)] := by
  intro p m; simp only [List.mem_singleton] at m; subst m; exact ⟨h, fun e => by simpa [World.binds] using hc e⟩
theorem bound_append {c a b} (ha : Bound W c a) (hb : Bound W c b) : Bound W c (a ++ b) := fun p m => (List.mem_append.1 m).elim (ha p) (hb p)
theorem Bound.fields {c e} (h : Bound W c e) : FineFields W e := fields_iff.2 fun p m => (h p m).1

def Binds (W : World X) (c : Bool) : Option (List (String × Val X)) → Prop := fun o => ∀ e, o = some e → Bound W c e
theorem binds_none {c} : Binds W c none := by rintro _ ⟨⟩
theorem binds_some {c} {e : List (String × Val X)} (h : Bound W c e) : Binds W c (some e) := by rintro _ ⟨⟩; exact h

macro "pat" : tactic => `(tactic| first
  | exact Gives.error
  | exact Gives.ok binds_none
  | exact Gives.ok (binds_some bound_nil)
  | (refine Gives.ok (binds_some (bound_one ?_ ?_)) <;> assumption)
  | (refine Gives.ok ?_; split <;> first | exact binds_none | exact binds_some bound_nil))

mutual
theorem bind_fine (p : Rs) {c : Bool} {v : Val X} (h : Fine W v) (hc : c = true → W.binds p = true) : Gives (Binds W c) (bindPat p v) := by
  cases p with
  | alt p q =>
    simp only [World.binds, Bool.and_eq_true] at hc
    simp only [bindPat]; split
    · exact bind_fine q h fun e => (hc e).2
    · exact bind_fine p h fun e => (hc e).1
  | tup ps => cases v <;> simp only [bindPat] <;> first | pat | exact binds_fine ps (by simpa using h) hc
  | arr ps => cases v <;> simp only [bindPat] <;> first | pat | exact binds_fine ps (by simpa using h) hc
  | call f ps =>
    cases f with
    | path p =>
      cases v <;> simp only [bindPat] <;> repeat' apply gives_ite
      all_goals first | pat | exact binds_fine ps (by simp_all) hc
    | _ => simp only [bindPat]; pat
  | struct n ps b =>
    cases v <;> simp only [bindPat] <;> repeat' apply gives_ite
    all_goals first | pat | exact bindFields_fine ps (by simp_all) hc
  | path p => simp only [bindPat]; split <;> repeat' apply gives_ite
              all_goals pat
  | var x => simp only [bindPat]; pat
  | bindMut x => simp only [bindPat]; pat
  | wild => simp only [bindPat]; pat
  | bool b => cases v <;> simp only [bindPat] <;> pat
  | str b => cases v <;> simp only [bindPat] <;> pat
  | int b _ => cases v <;> simp only [bindPat] <;> pat
  | _ => simp only [bindPat]; pat
theorem binds_fine (ps : Rs) {c : Bool} {vs : List (Val X)} (h : Fines W vs) (hc : c = true → W.binds ps = true) : Gives (Binds W c) (bindPats ps vs) := by
  cases ps with
  | nil => cases vs <;> simp only [bindPats] <;> pat
  | cons p ps =>
    simp only [World.binds, Bool.and_eq_true] at hc
    simp only [bindPats]; repeat' apply gives_ite
    · exact binds_fine ps (fines_sub (fun v m => List.mem_of_mem_drop m) h) fun e => (hc e).2
    · pat
    · cases vs with
      | nil => pat
      | cons v vs =>
        have h1 := bind_fine p (c := c) (fines_cons.1 h).1 fun e => (hc e).1
        have h2 := binds_fine ps (c := c) (fines_cons.1 h).2 fun e => (hc e).2
        dsimp only; split
        · rename_i a b ha hb
          exact Gives.ok (binds_some (bound_append (h2 _ hb _ rfl) (h1 _ ha _ rfl)))
        all_goals pat
  | _ => simp only [bindPats]; pat
theorem bindFields_fine (ps : Rs) {c : Bool} {fs : List (String × Val X)} (h : FineFields W fs) (hc : c = true → W.binds ps = true) : Gives (Binds W c) (bindFields ps fs) := by
  cases ps with
  | nil => simp only [bindFields]; pat
  | cons p ps =>
    simp only [World.binds, Bool.and_eq_true] at hc
    cases p with
    | init f p =>
      simp only [World.binds] at hc
      cases fs with
      | nil => simp only [bindFields]; pat
      | cons q fs =>
        obtain ⟨g, v⟩ := q
        have h1 := bind_fine p (c := c) (fields_cons.1 h).1 fun e => (hc e).1
        have h2 := bindFields_fine ps (c := c) (fields_cons.1 h).2 fun e => (hc e).2
        simp only [bindFields]; apply gives_ite
        · split
          · rename_i a b ha hb
            exact Gives.ok (binds_some (bound_append (h2 _ hb _ rfl) (h1 _ ha _ rfl)))
          all_goals pat
        · pat
    | _ => simp only [bindFields]; pat
  | _ => simp only [bindFields]; pat
end

theorem params_fine (ps : Rs) {vs : List (Val X)} (h : Fines W vs) : ∀ e, params ps vs = some e → FineFields W e := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp only [params] <;> rintro _ ⟨⟩; simp
  | cons p ps ih' ih =>
    clear ih'; unfold params; split
    · rintro _ ⟨⟩; simp
    · rename_i he; cases he; rename_i v vs
      intro e he; simp only [Option.map_eq_some_iff] at he; obtain ⟨a, ha, rfl⟩ := he
      exact fields_cons.2 ⟨(fines_cons.1 h).1, ih (fines_cons.1 h).2 a ha⟩
    · rename_i he; cases he; rename_i v vs
      intro e he; simp only [Option.map_eq_some_iff] at he; obtain ⟨a, ha, rfl⟩ := he
      exact fields_cons.2 ⟨(fines_cons.1 h).1, ih (fines_cons.1 h).2 a ha⟩
    · rename_i he; cases he; rename_i v vs _ _
      split
      · rename_i a b ha hb; rintro _ ⟨⟩
        exact fields_append.2 ⟨(bind_fine _ (c := false) (fines_cons.1 h).1 (by simp) _ ha _ rfl).fields, ih (fines_cons.1 h).2 _ hb⟩
      · rintro _ ⟨⟩
    · rintro _ ⟨⟩
  | _ => simp only [params]; rintro _ ⟨⟩

end PushProof
