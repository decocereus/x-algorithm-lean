import PushProof.Fine

/-!
**Memory under a run.** `Frames W s` says that the memory `s` is in order: below the ground it is what it was, a kept variable holds what is known of it, and every other value is `Fine`.

`Stays W c P m` says that `m` leaves such a memory in order and that what it gives has `P`. No frame goes and none comes, and only the last one may get new variables. `c` tells whether `m` runs in the
ground itself. The rest of the file has one rule for each step that the evaluator is made of.
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} {W : World X} {α β : Type}

/-! ## The invariant -/

/-- The variables of the ground. The place of a variable is the number of those before it. -/
def GroundEnv (W : World X) : List (String × Val X) → Prop
  | [] => True
  | (x, v) :: r => ((W.kept r.length ∧ W.names.contains x = true ∧ W.calls.contains x = false ∧ W.holds x v) ∨ (¬W.kept r.length ∧ W.taken x = false ∧ Fine W v)) ∧ GroundEnv W r

def Frames (W : World X) : St X → Prop
  | [] => False
  | f :: fs => f.type ≠ pin ∧ ((fs = W.below ∧ GroundEnv W f.env ∧ ∀ j, f.env.length ≤ j → ¬W.kept j) ∨ (Frames W fs ∧ FineFields W f.env))

theorem Frames.length {s : St X} (h : Frames W s) : W.base < s.length := by
  induction s with
  | nil => exact h.elim
  | cons f fs ih =>
    rcases h.2 with ⟨rfl, _⟩ | ⟨h, _⟩
    · simp [World.base]
    · have := ih h; simp; omega

/-- The last frame is the ground. -/
theorem Frames.ground {f : Frame X} {fs : St X} (h : Frames W (f :: fs)) (e : fs.length = W.base) :
    fs = W.below ∧ GroundEnv W f.env ∧ ∀ j, f.env.length ≤ j → ¬W.kept j := by
  rcases h.2 with h | ⟨h, _⟩
  · exact h
  · have := h.length; omega
/-- It is not. -/
theorem Frames.above {f : Frame X} {fs : St X} (h : Frames W (f :: fs)) (e : fs.length ≠ W.base) : Frames W fs ∧ FineFields W f.env := by
  rcases h.2 with ⟨rfl, _⟩ | h
  · exact absurd rfl e
  · exact h

def sizes (s : St X) : List Nat := s.map (·.env.length)
@[simp] theorem sizes_cons {f : Frame X} {fs} : sizes (f :: fs) = f.env.length :: sizes fs := rfl
@[simp] theorem sizes_nil : sizes ([] : St X) = [] := rfl
theorem sizes_length {s t : St X} (h : sizes t = sizes s) : t.length = s.length := by simpa [sizes] using congrArg List.length h
theorem sizes_depth {s t : St X} (h : sizes t = sizes s) : depth t = depth s := by
  cases s <;> cases t <;> simp_all [depth]

/-- The same frames, and no variable less. -/
def Grown (s t : St X) : Prop := t.length = s.length ∧ depth s ≤ depth t ∧ sizes t.tail = sizes s.tail
theorem Grown.rfl {s : St X} : Grown s s := ⟨by simp, Nat.le_refl _, by simp⟩
theorem Grown.trans {s t u : St X} (h : Grown s t) (g : Grown t u) : Grown s u := ⟨g.1.trans h.1, Nat.le_trans h.2.1 g.2.1, g.2.2.trans h.2.2⟩
theorem Grown.of {s t : St X} (h : sizes t = sizes s) : Grown s t := by
  refine ⟨sizes_length h, by rw [sizes_depth h]; exact Nat.le_refl _, ?_⟩
  cases s <;> cases t <;> simp_all

def Post (W : World X) (s : St X) (P : α → Prop) : Out X α → Prop
  | .ok a t => P a ∧ Frames W t ∧ Grown s t
  | .ret v t => (Fine W v ∧ (W.quiet = true → s.length ≠ W.base + 1)) ∧ Frames W t ∧ Grown s t
  | .brk t | .cont t => Frames W t ∧ Grown s t
  | .no _ => True

/-- See the head of this file. -/
def Stays (W : World X) (c : Bool) (P : α → Prop) (m : M X α) : Prop := ∀ s, Frames W s → (c = true ↔ s.length = W.base + 1) → Post W s P (m s)

/-! ## Rules -/

section
variable {c : Bool} {P Q : α → Prop} {S : β → Prop}

theorem Post.mono {s : St X} {o : Out X α} (h : Post W s P o) (g : ∀ a, P a → Q a) : Post W s Q o := by
  cases o <;> first | exact ⟨g _ h.1, h.2⟩ | exact h
theorem Post.after {s t : St X} {o : Out X α} (h : Post W t P o) (g : Grown s t) : Post W s P o := by
  cases o <;> first | exact ⟨h.1, h.2.1, g.trans h.2.2⟩ | exact ⟨⟨h.1.1, g.1 ▸ h.1.2⟩, h.2.1, g.trans h.2.2⟩ | exact ⟨h.1, g.trans h.2⟩ | trivial
theorem Stays.mono {m : M X α} (h : Stays W c P m) (g : ∀ a, P a → Q a) : Stays W c Q m := fun s hs hc => (h s hs hc).mono g

theorem stays_pure {a : α} (h : P a) : Stays W c P (pure a : M X α) := fun _ hs _ => ⟨h, hs, Grown.rfl⟩
theorem stays_fails {e} : Stays W c P (fails e : M X α) := fun _ _ _ => trivial
theorem stays_lift {r : Res α} (h : Gives P r) : Stays W c P (lift r : M X α) := by
  cases r with
  | error => exact stays_fails
  | ok a => exact stays_pure (h a rfl)

theorem grown_mode {s t : St X} (g : Grown s t) (hc : c = true ↔ s.length = W.base + 1) : c = true ↔ t.length = W.base + 1 := by rw [g.1]; exact hc

theorem Post.bind {s : St X} {m : M X α} {f : α → M X β} (h : Post W s P (m s)) (hf : ∀ a t, P a → Frames W t → Grown s t → Post W t S (f a t)) : Post W s S ((m >>= f) s) := by
  show Post W s S (M.bind m f s)
  unfold M.bind
  cases hm : m s <;> rw [hm] at h
  · exact (hf _ _ h.1 h.2.1 h.2.2).after h.2.2
  all_goals exact h
theorem Stays.bind {m : M X α} {f : α → M X β} (h : Stays W c P m) (hf : ∀ a, P a → Stays W c S (f a)) : Stays W c S (m >>= f) :=
  fun s hs hc => (h s hs hc).bind fun a t pa ht g => hf a pa t ht (grown_mode g hc)

theorem Stays.both {m : M X α} (h : Stays W c P m) (g : Stays W c Q m) : Stays W c (fun a => P a ∧ Q a) m := by
  intro s hs hc; have h := h s hs hc; have g := g s hs hc
  cases hm : m s <;> rw [hm] at h g <;> first | exact ⟨⟨h.1, g.1⟩, h.2⟩ | exact h
theorem stays_ite {b : Prop} [Decidable b] {m n : M X α} (hm : Stays W c P m) (hn : Stays W c P n) : Stays W c P (if b then m else n) := by split <;> assumption
end

/-! ## Memory -/

section
variable {Q : β → Prop} {g : Val X → Res (β × Val X)}

theorem inFields_fine (f : String) (hg : ∀ v, Fine W v → Gives (fun p => Q p.1 ∧ Fine W p.2) (g v)) {l : List (String × Val X)} (h : FineFields W l) :
    Gives (fun p => Q p.1 ∧ FineFields W p.2) (inFields f g l) := by
  induction l with
  | nil => exact Gives.error
  | cons p l ih =>
    obtain ⟨x, v⟩ := p; simp only [fields_cons] at h
    simp only [inFields]; split
    · cases e : g v with
      | error => exact Gives.error
      | ok q => have := hg v h.1 q e; exact Gives.ok ⟨this.1, fields_cons.2 ⟨this.2, h.2⟩⟩
    · cases e : inFields f g l with
      | error => exact Gives.error
      | ok q => have := ih h.2 q e; exact Gives.ok ⟨this.1, fields_cons.2 ⟨h.1, this.2⟩⟩
theorem inList_fine (n : Nat) (hg : ∀ v, Fine W v → Gives (fun p => Q p.1 ∧ Fine W p.2) (g v)) {l : List (Val X)} (h : Fines W l) :
    Gives (fun p => Q p.1 ∧ Fines W p.2) (inList g n l) := by
  induction l generalizing n with
  | nil => simp only [inList]; exact Gives.error
  | cons v l ih =>
    simp only [fines_cons] at h
    cases n with
    | zero =>
      simp only [inList]
      cases e : g v with
      | error => exact Gives.error
      | ok q => have := hg v h.1 q e; exact Gives.ok ⟨this.1, fines_cons.2 ⟨this.2, h.2⟩⟩
    | succ n =>
      simp only [inList]
      cases e : inList g n l with
      | error => exact Gives.error
      | ok q => have := ih n h.2 q e; exact Gives.ok ⟨this.1, fines_cons.2 ⟨h.1, this.2⟩⟩
theorem walk_fine (hg : ∀ v, Fine W v → Gives (fun p => Q p.1 ∧ Fine W p.2) (g v)) (p : List Step) : ∀ v, Fine W v → Gives (fun p => Q p.1 ∧ Fine W p.2) (walk g p v) := by
  induction p with
  | nil => exact fun v h => hg v h
  | cons a p ih =>
    intro v h; unfold walk; split
    · rename_i e; cases e
    · rename_i e; cases e; rename_i _ f n fs
      have := inFields_fine f ih (l := fs) (by simpa using (show n ≠ pin ∧ _ from h).2)
      cases e : inFields f (walk g p) fs with
      | error => exact Gives.error
      | ok q => exact Gives.ok ⟨(this q e).1, (show n ≠ pin ∧ _ from h).1, (this q e).2⟩
    · exact Gives.error
    · exact Gives.error
    · rename_i e; cases e; rename_i _ n vs
      have := inList_fine n ih (l := vs) h
      cases e : inList (walk g p) n vs with
      | error => exact Gives.error
      | ok q => exact Gives.ok ⟨(this q e).1, (this q e).2⟩
    · exact Gives.error

theorem inEnv_fine (n : Nat) (hg : ∀ v, Fine W v → Gives (fun p => Q p.1 ∧ Fine W p.2) (g v)) {l : List (String × Val X)} (h : FineFields W l) :
    Gives (fun p => Q p.1 ∧ FineFields W p.2 ∧ p.2.length = l.length) (inEnv n g l) := by
  induction l with
  | nil => exact Gives.error
  | cons p l ih =>
    obtain ⟨x, v⟩ := p; simp only [fields_cons] at h
    simp only [inEnv]; split
    · cases e : g v with
      | error => exact Gives.error
      | ok q => have := hg v h.1 q e; exact Gives.ok ⟨this.1, fields_cons.2 ⟨this.2, h.2⟩, by simp⟩
    · cases e : inEnv n g l with
      | error => exact Gives.error
      | ok q => have := ih h.2 q e; exact Gives.ok ⟨this.1, fields_cons.2 ⟨h.1, this.2.1⟩, by simp [this.2.2]⟩
theorem inEnv_ground (n : Nat) (hn : ¬W.kept n) (hg : ∀ v, Fine W v → Gives (fun p => Q p.1 ∧ Fine W p.2) (g v)) {l : List (String × Val X)} (h : GroundEnv W l) :
    Gives (fun p => Q p.1 ∧ GroundEnv W p.2 ∧ p.2.length = l.length) (inEnv n g l) := by
  induction l with
  | nil => exact Gives.error
  | cons p l ih =>
    obtain ⟨x, v⟩ := p; simp only [GroundEnv] at h
    simp only [inEnv]; split
    · rename_i hl
      cases e : g v with
      | error => exact Gives.error
      | ok q =>
        rcases h.1 with k | ⟨k, t, fv⟩
        · exact absurd (hl ▸ k.1) hn
        · have := hg v fv q e; exact Gives.ok ⟨this.1, ⟨.inr ⟨k, t, this.2⟩, h.2⟩, by simp⟩
    · cases e : inEnv n g l with
      | error => exact Gives.error
      | ok q =>
        have := ih h.2 q e
        refine Gives.ok ⟨this.1, ⟨?_, this.2.1⟩, by simp [this.2.2]⟩
        show (W.kept q.2.length ∧ _) ∨ (¬W.kept q.2.length ∧ _)
        rw [this.2.2]; exact h.1

theorem inStack_level {r : Ref} {s : St X} {p} (h : inStack r g s = .ok p) : r.level < s.length := by
  induction s generalizing p with
  | nil => cases h
  | cons f fs ih =>
    unfold inStack at h; split at h
    · simp; omega
    · cases e : inStack r g fs with
      | error => rw [e] at h; cases h
      | ok q => have := ih e; simp; omega

/-- A change through a pointer that may be. -/
theorem inStack_frames {r : Ref} (hr : W.may r) (hg : ∀ v, Fine W v → Gives (fun p => Q p.1 ∧ Fine W p.2) (g v)) {s : St X} (h : Frames W s) :
    Gives (fun p => Q p.1 ∧ Frames W p.2 ∧ sizes p.2 = sizes s) (inStack r g s) := by
  have hw := walk_fine hg r.path
  induction s with
  | nil => exact Gives.error
  | cons f fs ih =>
    by_cases hl : fs.length = W.base
    · obtain ⟨e1, e2, e3⟩ := h.ground hl
      unfold inStack; split
      · rename_i hf
        have hk : ¬W.kept r.slot := by rcases hr with hr | hr; omega; exact hr.2
        cases e : inEnv r.slot (walk g r.path) f.env with
        | error => exact Gives.error
        | ok q =>
          have := inEnv_ground r.slot hk hw e2 q e
          exact Gives.ok ⟨this.1, ⟨h.1, .inl ⟨e1, this.2.1, fun j hj => e3 j (by rw [← this.2.2]; exact hj)⟩⟩, by simp [this.2.2]⟩
      · rename_i hf
        cases e : inStack r g fs with
        | error => exact Gives.error
        | ok q => have := inStack_level e; rcases hr with hr | hr <;> omega
    · obtain ⟨e1, e2⟩ := h.above hl
      unfold inStack; split
      · cases e : inEnv r.slot (walk g r.path) f.env with
        | error => exact Gives.error
        | ok q =>
          have := inEnv_fine r.slot hw e2 q e
          exact Gives.ok ⟨this.1, ⟨h.1, .inr ⟨e1, this.2.1⟩⟩, by simp [this.2.2]⟩
      · cases e : inStack r g fs with
        | error => exact Gives.error
        | ok q => have := ih e1 q e; exact Gives.ok ⟨this.1, ⟨h.1, .inr ⟨this.2.1, e2⟩⟩, by simp [this.2.2]⟩
end

section
variable {c : Bool}

theorem stays_take {r : Ref} (hr : W.may r) : Stays W c (Fine W) (takeAt r) := by
  intro s hs _; unfold takeAt
  have := inStack_frames (Q := Fine W) (g := fun v => .ok (v, .moved)) hr (fun v h => Gives.ok ⟨h, by simp⟩) hs
  cases e : inStack r (fun v => .ok (v, .moved)) s with
  | error => trivial
  | ok p => have := this p e; exact ⟨this.1, this.2.1, Grown.of this.2.2⟩
theorem stays_put {r : Ref} {v : Val X} (hr : W.may r) (hv : Fine W v) : Stays W c (fun _ => True) (putAt r v) := by
  intro s hs _; unfold putAt
  have := inStack_frames (Q := fun _ : Unit => True) (g := fun _ => .ok ((), v)) hr (fun _ _ => Gives.ok ⟨trivial, hv⟩) hs
  cases e : inStack r (fun _ => .ok ((), v)) s with
  | error => trivial
  | ok p => have := this p e; exact ⟨this.1, this.2.1, Grown.of this.2.2⟩
theorem stays_lookAt {r : Ref} (hr : W.may r) : Stays W c (Fine W) (lookAt r) := by
  intro s hs _; unfold lookAt
  have := inStack_frames (Q := Fine W) (g := fun v => .ok (v.borrow, v)) hr (fun v h => Gives.ok ⟨fine_borrow h, h⟩) hs
  cases e : inStack r (fun v => .ok (v.borrow, v)) s with
  | error => trivial
  | ok p => exact ⟨(this p e).1, hs, Grown.rfl⟩

theorem find_fine {x : String} {l : List (String × Val X)} (h : FineFields W l) {p} (e : find x l = some p) : Fine W p.2 := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    obtain ⟨y, v⟩ := a; simp only [fields_cons] at h
    simp only [find] at e; split at e
    · cases e; exact h.1
    · exact ih h.2 e
theorem find_ground {x : String} {l : List (String × Val X)} (h : GroundEnv W l) {p} (e : find x l = some p) :
    (W.names.contains x = true ∧ W.calls.contains x = false) ∨ (W.taken x = false ∧ ¬W.kept p.1 ∧ Fine W p.2) := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    obtain ⟨y, v⟩ := a; simp only [GroundEnv] at h
    simp only [find] at e; split at e
    · rename_i hx; subst hx; cases e
      rcases h.1 with k | k
      · exact .inl ⟨k.2.1, k.2.2.1⟩
      · exact .inr ⟨k.2.1, k.1, k.2.2⟩
    · exact ih h.2 e

/-- A variable that is not kept. -/
theorem stays_variable {x : String} (hx : c = true → W.names.contains x = false) :
    Stays W c (fun o => ∀ r own v, o = some (r, own, v) → W.may r ∧ Fine W v) (variable? x) := by
  intro s hs hc; unfold variable?
  cases s with
  | nil => exact hs.elim
  | cons f fs =>
    refine ⟨?_, hs, Grown.rfl⟩
    intro r own v e
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨p, hp, e⟩ := e; cases e
    by_cases hl : fs.length = W.base
    · have ct : c = true := hc.2 (by simp [hl])
      rcases find_ground (hs.ground hl).2.1 hp with k | k
      · rw [hx ct] at k; simp at k
      · exact ⟨.inr ⟨hl, k.2.1⟩, fine_borrow k.2.2⟩
    · have := hs.length
      exact ⟨.inl (by simp at this ⊢; omega), fine_borrow (find_fine (hs.above hl).2 hp)⟩
/-- No variable of the ground has the name of a function that its text calls. -/
theorem stays_callee {x : String} (hx : W.calls.contains x = true) : Stays W true (fun o => o = none) (variable? x) := by
  intro s hs hc; unfold variable?
  cases s with
  | nil => exact hs.elim
  | cons f fs =>
    refine ⟨?_, hs, Grown.rfl⟩
    have hl : fs.length = W.base := by simpa using hc.1 rfl
    cases e : find x f.env with
    | none => simp [e]
    | some p =>
      rcases find_ground (hs.ground hl).2.1 e with k | k
      · rw [hx] at k; simp at k
      · have := k.1; simp only [World.taken, hx, Bool.or_true] at this; cases this

theorem ground_append {b l : List (String × Val X)} (hb : Bound W true b) (hl : ∀ j, l.length ≤ j → ¬W.kept j) (h : GroundEnv W l) : GroundEnv W (b ++ l) := by
  induction b with
  | nil => exact h
  | cons p b ih =>
    obtain ⟨x, v⟩ := p
    have := hb (x, v) (by simp)
    exact ⟨.inr ⟨hl _ (by simp), this.2 rfl, this.1⟩, ih fun q m => hb q (by simp [m])⟩
theorem stays_push {b : List (String × Val X)} (hb : Bound W c b) : Stays W c (fun _ => True) (push b) := by
  intro s hs hc
  cases s with
  | nil => exact hs.elim
  | cons f fs =>
    refine ⟨trivial, ⟨hs.1, ?_⟩, by simp, by simp [depth], by simp⟩
    by_cases hl : fs.length = W.base
    · obtain ⟨e1, e2, e3⟩ := hs.ground hl
      have ct : c = true := hc.2 (by simp [hl])
      exact .inl ⟨e1, ground_append (ct ▸ hb) e3 e2, fun j hj => e3 j (by simp at hj; omega)⟩
    · exact .inr ⟨(hs.above hl).1, fields_append.2 ⟨hb.fields, (hs.above hl).2⟩⟩

theorem stays_here : Stays W c (fun h => h.1 ≠ pin) (here (X := X)) := by
  intro s hs _
  cases s with
  | nil => exact hs.elim
  | cons f fs => exact ⟨hs.1, hs, Grown.rfl⟩

theorem ground_drop {n : Nat} {l : List (String × Val X)} (h : GroundEnv W l) : GroundEnv W (l.drop n) := by
  induction l generalizing n with
  | nil => simpa using h
  | cons p l ih => cases n with
    | zero => exact h
    | succ n => exact ih h.2

theorem depth_trim {n : Nat} {t : St X} (h : n ≤ depth t) : depth (trim n t) = n := by
  cases t with
  | nil => simp [depth, trim] at h ⊢; omega
  | cons f fs => simp [depth, trim] at h ⊢; omega

/-- The end of a block. -/
theorem trim_frames {s t : St X} (hs : Frames W s) (ht : Frames W t) (g : Grown s t) : Frames W (trim (depth s) t) ∧ Grown s (trim (depth s) t) := by
  cases s with
  | nil => exact hs.elim
  | cons f fs => cases t with
    | nil => exact ht.elim
    | cons u us =>
      have gl : us.length = fs.length := by simpa using g.1
      have gd : f.env.length ≤ u.env.length := g.2.1
      have hd : (u.env.drop (u.env.length - f.env.length)).length = f.env.length := by simp; omega
      refine ⟨⟨ht.1, ?_⟩, by simpa [trim] using gl, by simp only [trim, depth, hd]; exact Nat.le_refl _, g.2.2⟩
      by_cases hl : us.length = W.base
      · obtain ⟨e1, e2, e3⟩ := ht.ground hl
        exact .inl ⟨e1, ground_drop e2, fun j hj => (hs.ground (gl ▸ hl)).2.2 j (by simp only [depth, hd] at hj; exact hj)⟩
      · exact .inr ⟨(ht.above hl).1, fields_sub (fun v m => List.mem_of_mem_drop m) (ht.above hl).2⟩

theorem post_block {P : α → Prop} {m : M X α} {s : St X} (hs : Frames W s) (h1 : Post W s P (m s)) : Post W s P (inBlock m s) := by
  unfold inBlock
  cases hm : m s <;> rw [hm] at h1
  · exact ⟨h1.1, trim_frames hs h1.2.1 h1.2.2⟩
  · exact ⟨h1.1, trim_frames hs h1.2.1 h1.2.2⟩
  · exact trim_frames hs h1.1 h1.2
  · exact trim_frames hs h1.1 h1.2
  · trivial
theorem stays_block {P : α → Prop} {m : M X α} (h : Stays W c P m) : Stays W c P (inBlock m) := fun s hs hc => post_block hs (h s hs hc)

/-- The body of a function, in a new frame. -/
theorem post_frame {f : Frame X} {m : M X (Val X)} {s : St X} (hs : Frames W s) (h1 : Post W (f :: s) (Fine W) (m (f :: s))) : Post W s (Fine W) (inFrame f m s) := by
  have hl := hs.length
  have back : ∀ t, Frames W t → Grown (f :: s) t → Frames W t.tail ∧ Grown s t.tail := by
    intro t ht g
    cases t with
    | nil => exact ht.elim
    | cons u us =>
      have : us.length = s.length := by simpa using g.1
      exact ⟨(ht.above (by omega)).1, Grown.of g.2.2⟩
  unfold inFrame
  cases hm : m (f :: s) <;> rw [hm] at h1 <;> first | exact ⟨h1.1, back _ h1.2.1 h1.2.2⟩ | exact ⟨h1.1.1, back _ h1.2.1 h1.2.2⟩ | trivial
theorem stays_frame {f : Frame X} {m : M X (Val X)} (hf : FineFields W f.env) (ht : f.type ≠ pin) (h : Stays W false (Fine W) m) : Stays W c (Fine W) (inFrame f m) := by
  intro s hs _
  have hl := hs.length
  exact post_frame hs (h (f :: s) ⟨ht, .inr ⟨hs, hf⟩⟩ (by simp; omega))

/-! ### Closures -/

/-- Put the frames `up` back on. -/
theorem frames_up {up : St X} {t u : St X} (h : Frames W (up ++ t)) (ht : Frames W t) (hu : Frames W u) (g : sizes u = sizes t) :
    Frames W (up ++ u) ∧ sizes (up ++ u) = sizes (up ++ t) := by
  induction up with
  | nil => exact ⟨hu, g⟩
  | cons f up ih =>
    have := ht.length
    have ha := Frames.above (f := f) (fs := up ++ t) h (by simp; omega)
    exact ⟨⟨h.1, .inr ⟨(ih ha.1).1, ha.2⟩⟩, by simpa using (ih ha.1).2⟩
theorem frames_down {up t : St X} (h : Frames W (up ++ t)) (ht : W.base < t.length) : Frames W t := by
  induction up with
  | nil => exact h
  | cons f up ih => exact ih (Frames.above (f := f) (fs := up ++ t) h (by simp; omega)).1

theorem ground_rejoin {a l m : List (String × Val X)} (h : GroundEnv W (a ++ l)) (hm : GroundEnv W m) (e : m.length = l.length) : GroundEnv W (a ++ m) := by
  induction a with
  | nil => exact hm
  | cons p a ih =>
    obtain ⟨x, v⟩ := p
    refine ⟨?_, ih h.2⟩
    have := h.1
    simp only [List.append_eq, List.length_append, e] at this ⊢; exact this

/-- The body of a closure, where it was made. If that is the ground, the body is a text for the ground. -/
theorem stays_closure {l d : Nat} {b : List (String × Val X)} {m : M X (Val X)} (hl : W.base ≤ l) (top : c = true → l = W.base)
    (kept : l = W.base → ∀ j, d ≤ j → ¬W.kept j) (hb : Bound W (l = W.base : Bool) b) (h : Stays W (l = W.base : Bool) (Fine W) m) : Stays W c (Fine W) (inClosure l d b m) := by
  intro s hs hc
  have hlen := hs.length
  unfold inClosure; dsimp only
  have cut := List.take_append_drop (s.length - (l + 1)) s
  have ld : (s.drop (s.length - (l+1))).length = min s.length (l+1) := by simp; omega
  have hd := frames_down (cut.symm ▸ hs) (by rw [ld]; omega)
  generalize s.take (s.length - (l + 1)) = up at cut ⊢
  generalize s.drop (s.length - (l + 1)) = low at cut ld hd ⊢
  cases low with
  | nil => trivial
  | cons f fs =>
    dsimp only
    have lf : fs.length + 1 = min s.length (l+1) := by simpa using ld
    -- The frame is the ground just if the closure was made there.
    have hg : fs.length = W.base ↔ l = W.base := by
      constructor
      · intro e
        by_cases hsl : s.length ≤ l
        · exact top (hc.2 (by omega))
        · omega
      · intro e; omega
    have cutE := List.take_append_drop (f.env.length - d) f.env
    have bl : (f.env.drop (f.env.length - d)).length = min f.env.length d := by simp; omega
    generalize f.env.take (f.env.length - d) = above at cutE ⊢
    generalize f.env.drop (f.env.length - d) = base at cutE bl ⊢
    have start : Frames W ({ f with env := b ++ base } :: fs) := by
      refine ⟨hd.1, ?_⟩
      by_cases e : fs.length = W.base
      · obtain ⟨e1, e2, e3⟩ := hd.ground e
        have k : ∀ j, base.length ≤ j → ¬W.kept j := by
          intro j hj
          by_cases dj : d ≤ j
          · exact kept (hg.1 e) j dj
          · exact e3 j (by omega)
        refine .inl ⟨e1, ground_append (by simpa [hg.1 e] using hb) k ?_, fun j hj => k j (by simp at hj; omega)⟩
        have := ground_drop (n := above.length) e2; rw [← cutE] at this; simpa using this
      · obtain ⟨e1, e2⟩ := hd.above e
        rw [← cutE] at e2
        exact .inr ⟨e1, fields_append.2 ⟨hb.fields, (fields_append.1 e2).2⟩⟩
    have h1 := h _ start (by simp only [decide_eq_true_eq, List.length_cons]; omega)
    have back : ∀ t, Frames W t → Grown ({ f with env := b ++ base } :: fs) t →
        Frames W (up ++ (match trim base.length t with | g :: gs => { g with env := above ++ g.env } :: gs | [] => [])) ∧
        Grown s (up ++ (match trim base.length t with | g :: gs => { g with env := above ++ g.env } :: gs | [] => [])) := by
      intro t ht g
      cases t with
      | nil => exact ht.elim
      | cons u us =>
        have gl : us.length = fs.length := by simpa using g.1
        have gd : base.length ≤ u.env.length := by have := g.2.1; simp [depth] at this; omega
        have gs : sizes us = sizes fs := g.2.2
        have hdl : (u.env.drop (u.env.length - base.length)).length = base.length := by simp; omega
        simp only [trim]
        have new : Frames W ({ u with env := above ++ u.env.drop (u.env.length - base.length) } :: us) := by
          refine ⟨ht.1, ?_⟩
          by_cases e : fs.length = W.base
          · obtain ⟨e1, e2, _⟩ := ht.ground (gl.trans e)
            obtain ⟨_, f2, f3⟩ := hd.ground e
            refine .inl ⟨e1, ground_rejoin (by rw [cutE]; exact f2) (ground_drop e2) hdl, fun j hj => f3 j ?_⟩
            rw [← cutE]; simpa [hdl] using hj
          · obtain ⟨e1, e2⟩ := ht.above (by omega)
            have f2 := (hd.above e).2; rw [← cutE] at f2
            exact .inr ⟨e1, fields_append.2 ⟨(fields_append.1 f2).1, fields_sub (fun v m => List.mem_of_mem_drop m) e2⟩⟩
        have sz : sizes ({ u with env := above ++ u.env.drop (u.env.length - base.length) } :: us) = sizes (f :: fs) := by
          rw [sizes_cons, sizes_cons, gs, ← cutE]; simp only [List.length_append, hdl]
        have := frames_up (cut.symm ▸ hs) hd new sz
        exact ⟨this.1, Grown.of (this.2.trans (by rw [cut]))⟩
    cases hm : m ({ f with env := b ++ base } :: fs) <;> rw [hm] at h1 <;> first | exact ⟨h1.1, back _ h1.2.1 h1.2.2⟩ | exact ⟨h1.1.1, back _ h1.2.1 h1.2.2⟩ | trivial
end

/-! ## Control -/

section
variable {c : Bool}

theorem stays_truth {v : Val X} : Stays W c (fun _ => True) (truth v) := by
  unfold truth; split
  · exact stays_pure trivial
  · exact stays_fails
theorem stays_early {v : Val X} (h : Fine W v) (q : c = true → W.quiet = false) : Stays W c (Fine W) (early v) := fun _ hs hc =>
  ⟨⟨h, fun e l => by rw [q (hc.2 l)] at e; cases e⟩, hs, Grown.rfl⟩

theorem stays_loop {f : α → M X Unit} {l : List α} (hf : ∀ a ∈ l, Stays W c (fun _ => True) (f a)) : Stays W c (Fine W) (loop f l) := by
  induction l with
  | nil => exact stays_pure (by simp)
  | cons a l ih =>
    have ih := ih fun b m => hf b (by simp [m])
    intro s hs hc; have h1 := stays_block (hf a (by simp)) s hs hc
    simp only [loop]
    cases hm : inBlock (f a) s <;> rw [hm] at h1 <;> dsimp only
    · exact (ih _ h1.2.1 (grown_mode h1.2.2 hc)).after h1.2.2
    · exact h1
    · exact ⟨by simp, h1⟩
    · exact (ih _ h1.1 (grown_mode h1.2 hc)).after h1.2
    · trivial
theorem stays_while {r : M X Bool} {a : M X (Val X)} (hr : Stays W c (fun _ => True) r) (ha : Stays W c (Fine W) a) : Stays W c (Fine W) (whileOnce r a) := by
  intro s hs hc; have h1 := stays_block hr s hs hc
  unfold whileOnce
  cases hm : inBlock r s <;> rw [hm] at h1
  case ok b t =>
    cases b
    · exact ⟨by simp, h1.2⟩
    · exact (ha _ h1.2.1 (grown_mode h1.2.2 hc)).after h1.2.2
  case ret => exact h1
  case brk => exact ⟨by simp, h1⟩
  case cont => exact (ha _ h1.1 (grown_mode h1.2 hc)).after h1.2
  case no => trivial

/-! ## Functions as arguments -/

def FunStays (W : World X) (c : Bool) (f : Fun X) : Prop := ∀ vs, Fines W vs → Stays W c (Fine W) (f vs)

section
variable {f : Fun X} (hf : FunStays W c f)
include hf

theorem FunStays.one {v : Val X} (h : Fine W v) : Stays W c (Fine W) (f [v]) := hf _ (by simpa using h)
theorem FunStays.look {v : Val X} (h : Fine W v) : Stays W c (Fine W) (f [v.borrow]) := hf.one (fine_borrow h)
/-- Ask whether `v` satisfies `f`. -/
theorem FunStays.ask {β : Type} {S : β → Prop} {v : Val X} (h : Fine W v) {k : Bool → M X β} (hk : ∀ b, Stays W c S (k b)) :
    Stays W c S (do let b ← truth (← f [v]); k b) := (hf.one h).bind fun _ _ => stays_truth.bind fun b _ => hk b

theorem stays_mapM {l : List (Val X)} (h : Fines W l) : Stays W c (Fines W) (mapM (fun v => f [v]) l) := by
  induction l with
  | nil => exact stays_pure (by simp)
  | cons v l ih =>
    simp only [fines_cons] at h
    exact (hf.one h.1).bind fun a ha => (ih h.2).bind fun b hb => stays_pure (by simp [ha, hb])
theorem stays_mapM_look {l : List (Val X)} (h : Fines W l) : Stays W c (Fines W) (mapM (fun v => f [v.borrow]) l) := by
  induction l with
  | nil => exact stays_pure (by simp)
  | cons v l ih =>
    simp only [fines_cons] at h
    exact (hf.look h.1).bind fun a ha => (ih h.2).bind fun b hb => stays_pure (by simp [ha, hb])
theorem stays_split {l : List (Val X)} (h : Fines W l) : Stays W c (fun r => Fines W r.1 ∧ Fines W r.2) (split f l) := by
  induction l with
  | nil => exact stays_pure (by simp)
  | cons v l ih =>
    simp only [fines_cons] at h
    refine hf.ask (fine_borrow h.1) fun b => (ih h.2).bind fun r hr => stays_pure ?_
    split <;> simp [h.1, hr]
theorem stays_search (see : Bool) (n : Nat) {l : List (Val X)} (h : Fines W l) : Stays W c (fun o => ∀ p, o = some p → Fine W p.2) (search f see n l) := by
  induction l generalizing n with
  | nil => exact stays_pure (by simp)
  | cons v l ih =>
    simp only [fines_cons] at h
    refine hf.ask (by split; exact fine_borrow h.1; exact h.1) fun b => ?_
    apply stays_ite
    · exact stays_pure (by rintro _ ⟨⟩; exact fine_borrow h.1)
    · exact ih _ h.2
theorem stays_pickFirst {l : List (Val X)} (h : Fines W l) : Stays W c (Fine W) (pickFirst f l) := by
  induction l with
  | nil => exact stays_pure (by simp)
  | cons v l ih =>
    simp only [fines_cons] at h
    refine hf.ask (fine_borrow h.1) fun b => stays_ite (stays_pure (by simpa using h.1)) (ih h.2)
theorem stays_findMap {l : List (Val X)} (h : Fines W l) : Stays W c (Fine W) (findMap f l) := by
  induction l with
  | nil => exact stays_pure (by simp)
  | cons v l ih =>
    simp only [fines_cons] at h
    refine (hf.one h.1).bind fun a ha => ?_
    split
    · exact ih h.2
    · exact stays_pure ha
    · exact stays_fails
theorem stays_whileTrue {l : List (Val X)} (h : Fines W l) : Stays W c (Fines W) (whileTrue f l) := by
  induction l with
  | nil => exact stays_pure (by simp)
  | cons v l ih =>
    simp only [fines_cons] at h
    refine hf.ask (fine_borrow h.1) fun b => stays_ite ((ih h.2).bind fun r hr => stays_pure (by simp [h.1, hr])) (stays_pure (by simp))
theorem stays_insertBy {v : Val X} (hv : Fine W v) {l : List (Val X)} (h : Fines W l) : Stays W c (Fines W) (insertBy f v l) := by
  induction l with
  | nil => exact stays_pure (by simpa using hv)
  | cons u l ih =>
    simp only [fines_cons] at h
    refine (hf [v.borrow, u.borrow] (by simp [fine_borrow hv, fine_borrow h.1])).bind fun a _ => ?_
    split
    · exact stays_pure (by simp [hv, h])
    · exact (ih h.2).bind fun r hr => stays_pure (by simp [h.1, hr])
    · exact stays_fails
theorem stays_sortBy {acc l : List (Val X)} (ha : Fines W acc) (h : Fines W l) : Stays W c (Fines W) (sortBy f acc l) := by
  induction l generalizing acc with
  | nil => exact stays_pure ha
  | cons v l ih =>
    simp only [fines_cons] at h
    exact (stays_insertBy hf h.1 ha).bind fun a ha => ih ha h.2
theorem stays_sortByKey {l : List (Val X)} (h : Fines W l) : Stays W c (Fines W) (sortByKey f l) := by
  refine (stays_mapM_look hf h).bind fun ks _ => stays_pure (fines_map fun p m => ?_)
  have := (sorted_perm leKey ((ks.map Val.borrow).zip l)).mem_iff.1 m
  exact fines_iff.1 h _ (List.of_mem_zip this).2

theorem stays_higher (m : String) {v : Val X} {as : List (Val X)} (hv : Fine W v) (ha : Fines W as) : Stays W c (Fine W) (higher m v f as) := by
  unfold higher; split
  · rename_i v; have hv : Fine W v := by simpa using hv
    repeat' apply stays_ite
    · exact (hf.one hv).bind fun a ha => stays_pure (by simpa using ha)
    · exact hf.one hv
    · exact hf.ask (fine_borrow hv) fun b => stays_ite (stays_pure (by simpa using hv)) (stays_pure (by simp))
    · exact stays_pure (by simpa using hv)
    · exact stays_pure hv
    · exact stays_fails
  · repeat' apply stays_ite
    · exact stays_pure (by simp)
    · exact stays_pure (by simp)
    · exact stays_pure (by simp)
    · exact hf [] (by simp)
    · exact stays_fails
  · exact stays_ite (hf.one (by simpa using hv)) stays_fails
  · exact stays_ite (stays_pure (by simpa using ha)) stays_fails
  · split
    · exact stays_fails
    · rename_i l h
      have hl := items_fine h hv
      repeat' apply stays_ite
      · exact (stays_mapM hf hl).bind fun r hr => stays_pure (by simpa using hr)
      · exact (stays_split hf hl).bind fun r hr => stays_pure (by simpa using hr.1)
      · refine (stays_mapM hf hl).bind fun r hr => ?_
        split
        · rename_i h; exact stays_pure (by simpa using flat_fine h hr)
        · exact stays_fails
      · exact stays_pickFirst hf hl
      · exact stays_findMap hf hl
      · exact (stays_search hf _ _ hl).bind fun r _ => stays_pure (by simp)
      · refine (stays_search (f := fun vs => do let b ← truth (← f vs); pure (.bool !b)) ?_ _ _ hl).bind fun r _ => stays_pure (by simp)
        exact fun vs h => (hf vs h).bind fun a _ => stays_truth.bind fun b _ => stays_pure (by simp)
      · refine (stays_search hf _ _ hl).bind fun r _ => stays_pure (fine_opt fun v e => ?_)
        simp only [Option.map_eq_some_iff] at e; obtain ⟨_, _, rfl⟩ := e; simp
      · exact (stays_whileTrue hf hl).bind fun r _ => stays_pure (by simp)
      · exact (stays_whileTrue hf hl).bind fun r hr => stays_pure (by simpa using hr)
      · exact (stays_sortByKey hf hl).bind fun r hr => stays_pure (fine_opt fun v e => fines_iff.1 hr v (List.mem_of_mem_head? e))
      · exact stays_fails
  · exact stays_fails
end
end

end PushProof
