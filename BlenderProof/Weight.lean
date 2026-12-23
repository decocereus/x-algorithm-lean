import BlenderProof.Eval

/-!
How much post a value owns, for any weight `w` of a post. `BlenderProof.Keeps` shows that no run of any text makes this grow.
With the weight that is 1 for one post and 0 for the others, it says that no post is made or doubled.
-/
namespace BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} (w : Entry.Post → Nat)

mutual
/-- The weight of the posts that a value owns. A borrowed post weighs nothing. -/
def Val.weigh : Val X → Nat
  | .post p => w p
  | .some v => v.weigh
  | .list vs | .tup vs | .con _ vs => weighs vs
  | .struct _ fs => weighFields fs
  | _ => 0
def weighs : List (Val X) → Nat
  | [] => 0
  | v :: vs => v.weigh + weighs vs
def weighFields : List (String × Val X) → Nat
  | [] => 0
  | (_, v) :: r => v.weigh + weighFields r
end

/-- The weight of a whole stack. -/
def weighStack : St X → Nat
  | [] => 0
  | f :: fs => weighFields w f.env + weighStack fs

/-- What a run hands on may hold posts. -/
class Holds (α : Type) where
  weight : (Entry.Post → Nat) → α → Nat
export Holds (weight)
instance : Holds (Val X) := ⟨fun w v => v.weigh w⟩
instance : Holds (List (Val X)) := ⟨fun w v => weighs w v⟩
instance : Holds (List (String × Val X)) := ⟨fun w v => weighFields w v⟩
instance {α β : Type} [Holds α] [Holds β] : Holds (α × β) := ⟨fun w p => weight w p.1 + weight w p.2⟩
instance {α : Type} [Holds α] : Holds (Option α) := ⟨fun w o => match o with | .some a => weight w a | .none => 0⟩
instance : Holds Unit := ⟨fun _ _ => 0⟩
instance : Holds Bool := ⟨fun _ _ => 0⟩
instance : Holds Nat := ⟨fun _ _ => 0⟩
instance : Holds String := ⟨fun _ _ => 0⟩
instance : Holds Ref := ⟨fun _ _ => 0⟩

@[simp] theorem weight_val (v : Val X) : weight w v = v.weigh w := rfl
@[simp] theorem weight_list (v : List (Val X)) : weight w v = weighs w v := rfl
@[simp] theorem weight_fields (v : List (String × Val X)) : weight w v = weighFields w v := rfl
@[simp] theorem weight_pair {α β : Type} [Holds α] [Holds β] (p : α × β) : weight w p = weight w p.1 + weight w p.2 := rfl
@[simp] theorem weight_some {α : Type} [Holds α] (a : α) : weight w (Option.some a) = weight w a := rfl
@[simp] theorem weight_none {α : Type} [Holds α] : weight w (Option.none : Option α) = 0 := rfl
@[simp] theorem weight_unit (a : Unit) : weight w a = 0 := rfl
@[simp] theorem weight_bool (a : Bool) : weight w a = 0 := rfl
@[simp] theorem weight_nat (a : Nat) : weight w a = 0 := rfl
@[simp] theorem weight_string (a : String) : weight w a = 0 := rfl
@[simp] theorem weight_ref (a : Ref) : weight w a = 0 := rfl

/-! ## Lists -/

@[simp] theorem weighs_nil : weighs w ([] : List (Val X)) = 0 := by simp [weighs]
@[simp] theorem weighs_cons (v : Val X) (vs) : weighs w (v :: vs) = v.weigh w + weighs w vs := by simp [weighs]
@[simp] theorem weighFields_nil : weighFields w ([] : List (String × Val X)) = 0 := by simp [weighFields]
@[simp] theorem weighFields_cons (p : String × Val X) (vs) : weighFields w (p :: vs) = p.2.weigh w + weighFields w vs := by simp [weighFields]
@[simp] theorem weighStack_nil : weighStack w ([] : St X) = 0 := rfl
@[simp] theorem weighStack_cons (f : Frame X) (fs) : weighStack w (f :: fs) = weighFields w f.env + weighStack w fs := rfl

attribute [simp] Val.weigh

theorem weighs_sum (l : List (Val X)) : weighs w l = (l.map (·.weigh w)).sum := by induction l <;> simp_all
theorem weighFields_sum (l : List (String × Val X)) : weighFields w l = (l.map (·.2.weigh w)).sum := by induction l <;> simp_all

@[simp] theorem weighs_append (a b : List (Val X)) : weighs w (a ++ b) = weighs w a + weighs w b := by simp [weighs_sum]
@[simp] theorem weighFields_append (a b : List (String × Val X)) : weighFields w (a ++ b) = weighFields w a + weighFields w b := by simp [weighFields_sum]
@[simp] theorem weighStack_append (a b : St X) : weighStack w (a ++ b) = weighStack w a + weighStack w b := by
  induction a with | nil => simp | cons f fs ih => simp [ih]; omega
theorem weighs_perm {a b : List (Val X)} (h : a.Perm b) : weighs w a = weighs w b := by
  simp only [weighs_sum]; exact (h.map _).sum_nat
@[simp] theorem weighs_reverse (a : List (Val X)) : weighs w a.reverse = weighs w a := weighs_perm w a.reverse_perm

theorem weighs_split (n : Nat) (l : List (Val X)) : weighs w (l.take n) + weighs w (l.drop n) = weighs w l := by
  rw [← weighs_append, List.take_append_drop]
theorem weighFields_split (n : Nat) (l : List (String × Val X)) : weighFields w (l.take n) + weighFields w (l.drop n) = weighFields w l := by
  rw [← weighFields_append, List.take_append_drop]
theorem weighStack_split (n : Nat) (l : St X) : weighStack w (l.take n) + weighStack w (l.drop n) = weighStack w l := by
  rw [← weighStack_append, List.take_append_drop]
theorem weighs_take (n : Nat) (l : List (Val X)) : weighs w (l.take n) ≤ weighs w l := by have := weighs_split w n l; omega
theorem weighs_drop (n : Nat) (l : List (Val X)) : weighs w (l.drop n) ≤ weighs w l := by have := weighs_split w n l; omega
theorem weighs_get {l : List (Val X)} {n : Nat} {v : Val X} (h : l[n]? = some v) : v.weigh w ≤ weighs w l := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih => cases n with
    | zero => simp at h; simp [h]
    | succ n => simp at h; have := ih h; simp; omega
theorem weighs_erase {l : List (Val X)} {n : Nat} {v : Val X} (h : l[n]? = some v) : v.weigh w + weighs w (l.eraseIdx n) = weighs w l := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih => cases n with
    | zero => simp at h; simp [h]
    | succ n => simp at h; have := ih h; simp; omega
theorem weighs_set {l : List (Val X)} {n : Nat} {v u : Val X} (h : l[n]? = some v) : v.weigh w + weighs w (l.set n u) = u.weigh w + weighs w l := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih => cases n with
    | zero => simp at h; subst h; simp; omega
    | succ n => simp at h; have := ih h; simp; omega
theorem weighs_insert (l : List (Val X)) (n : Nat) (v : Val X) : weighs w (l.insertIdx n v) ≤ v.weigh w + weighs w l := by
  induction l generalizing n with
  | nil => cases n <;> simp
  | cons a l ih => cases n with
    | zero => simp
    | succ n => have := ih n; simp; omega
theorem weighs_swap {l : List (Val X)} {a b : Nat} {u v : Val X} (ha : l[a]? = some u) (hb : l[b]? = some v) :
    weighs w ((l.set a v).set b u) = weighs w l := by
  have h1 := weighs_set w (u := v) ha
  by_cases h : a = b
  · subst h
    have : u = v := by simpa [ha] using hb
    subst this; simp; omega
  · have : (l.set a v)[b]? = some v := by rw [List.getElem?_set_ne h, hb]
    have h2 := weighs_set w (u := u) this
    omega
theorem weighFields_filter (p : String × Val X → Bool) (l : List (String × Val X)) : weighFields w (l.filter p) ≤ weighFields w l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.filter_cons]; split <;> simp <;> omega
theorem weighs_head (l : List (Val X)) : weighs w l.head?.toList + weighs w l.tail = weighs w l := by cases l <;> simp
theorem weighs_last (l : List (Val X)) : weighs w l.getLast?.toList + weighs w l.dropLast = weighs w l := by
  rcases l.eq_nil_or_concat with rfl | ⟨a, b, rfl⟩
  · simp
  · simp; omega
theorem weighs_zero {l : List (Val X)} (h : ∀ v ∈ l, v.weigh w = 0) : weighs w l = 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h a (by simp), ih fun v hv => h v (by simp [hv])]
theorem weighFields_find {f : String} {l : List (String × Val X)} {v : Val X} (h : fieldOf f l = some v) : v.weigh w ≤ weighFields w l := by
  induction l with
  | nil => simp [fieldOf] at h
  | cons a l ih =>
    simp only [fieldOf] at h; split at h
    · simp at h; simp [h]
    · have := ih h; simp; omega

@[simp] theorem weigh_opt (o : Option (Val X)) : (opt o).weigh w = weighs w o.toList := by cases o <;> simp [opt]

/-! ## A look weighs nothing -/

mutual
@[simp] theorem weigh_borrow (v : Val X) : v.borrow.weigh w = 0 := by
  cases v with
  | some v => simpa [Val.borrow] using weigh_borrow v
  | list vs => simpa [Val.borrow] using weighs_borrows vs
  | tup vs => simpa [Val.borrow] using weighs_borrows vs
  | con n vs => simpa [Val.borrow] using weighs_borrows vs
  | struct n fs => simpa [Val.borrow] using weighFields_borrow fs
  | _ => simp [Val.borrow]
@[simp] theorem weighs_borrows (vs : List (Val X)) : weighs w (borrows vs) = 0 := by
  cases vs with
  | nil => simp [borrows]
  | cons v vs => simp [borrows, weigh_borrow v, weighs_borrows vs]
@[simp] theorem weighFields_borrow (fs : List (String × Val X)) : weighFields w (borrowFields fs) = 0 := by
  cases fs with
  | nil => simp [borrowFields]
  | cons p fs => obtain ⟨f, v⟩ := p; simp [borrowFields, weigh_borrow v, weighFields_borrow fs]
end

theorem weighs_map_borrow (vs : List (Val X)) : weighs w (vs.map Val.borrow) = 0 := weighs_zero w (by simp)

mutual
theorem weigh_free (v : Val X) (h : v.holds true true = false) : v.weigh w = 0 := by
  cases v with
  | some v => simp only [Val.holds] at h; simpa using weigh_free v h
  | list vs => simp only [Val.holds] at h; simpa using weighs_free vs h
  | tup vs => simp only [Val.holds] at h; simpa using weighs_free vs h
  | con n vs => simp only [Val.holds] at h; simpa using weighs_free vs h
  | struct n fs => simp only [Val.holds] at h; simpa using weighFields_free fs h
  | post p => simp [Val.holds] at h
  | _ => simp
theorem weighs_free (vs : List (Val X)) (h : anyHolds true true vs = false) : weighs w vs = 0 := by
  cases vs with
  | nil => simp
  | cons v vs => simp only [anyHolds, Bool.or_eq_false_iff] at h; simp [weigh_free v h.1, weighs_free vs h.2]
theorem weighFields_free (fs : List (String × Val X)) (h : anyField true true fs = false) : weighFields w fs = 0 := by
  cases fs with
  | nil => simp
  | cons p fs => obtain ⟨f, v⟩ := p; simp only [anyField, Bool.or_eq_false_iff] at h; simp [weigh_free v h.1, weighFields_free fs h.2]
end

/-! ## Memory -/

section
variable {β : Type} [Holds β] {w} {k : Nat} {g : Val X → Res (β × Val X)}

/-- `g` adds at most `k`. -/
def Adds (w : Entry.Post → Nat) (k : Nat) (g : Val X → Res (β × Val X)) : Prop :=
  ∀ v b u, g v = .ok (b, u) → weight w b + u.weigh w ≤ v.weigh w + k

theorem inFields_adds (h : Adds w k g) {f : String} {fs b us} (e : inFields f g fs = .ok (b, us)) :
    weight w b + weighFields w us ≤ weighFields w fs + k := by
  induction fs generalizing b us with
  | nil => simp [inFields] at e
  | cons p fs ih =>
    obtain ⟨n, v⟩ := p
    simp only [inFields] at e
    split at e
    · cases hg : g v with
      | error _ => simp [hg, Except.map] at e
      | ok q => simp only [hg, Except.map, Except.ok.injEq, Prod.mk.injEq] at e; have := h v q.1 q.2 hg; obtain ⟨rfl, rfl⟩ := e; simp; omega
    · cases hg : inFields f g fs with
      | error _ => simp [hg, Except.map] at e
      | ok q => simp only [hg, Except.map, Except.ok.injEq, Prod.mk.injEq] at e; have := ih hg; obtain ⟨rfl, rfl⟩ := e; simp; omega

theorem inList_adds (h : Adds w k g) {n : Nat} {fs b us} (e : inList g n fs = .ok (b, us)) :
    weight w b + weighs w us ≤ weighs w fs + k := by
  induction fs generalizing b us n with
  | nil => simp [inList] at e
  | cons v fs ih =>
    cases n with
    | zero =>
      simp only [inList] at e
      cases hg : g v with
      | error _ => simp [hg, Except.map] at e
      | ok q => simp only [hg, Except.map, Except.ok.injEq, Prod.mk.injEq] at e; have := h v q.1 q.2 hg; obtain ⟨rfl, rfl⟩ := e; simp; omega
    | succ n =>
      simp only [inList] at e
      cases hg : inList g n fs with
      | error _ => simp [hg, Except.map] at e
      | ok q => simp only [hg, Except.map, Except.ok.injEq, Prod.mk.injEq] at e; have := ih hg; obtain ⟨rfl, rfl⟩ := e; simp; omega

theorem mapped {α γ : Type} {f : α → γ} {r : Res α} {c : γ} (e : r.map f = .ok c) : ∃ a, r = .ok a ∧ f a = c := by
  cases r with
  | error _ => simp [Except.map] at e
  | ok a => exact ⟨a, rfl, by simpa [Except.map] using e⟩

theorem walk_adds (h : Adds w k g) (p : List Step) : Adds w k (walk g p) := by
  induction p with
  | nil => intro v b u e; simp only [walk] at e; exact h v b u e
  | cons s p ih =>
    intro v b u e
    unfold walk at e
    split at e
    · simp_all
    · rename_i he; cases he
      obtain ⟨q, hq, hu⟩ := mapped e
      have := inFields_adds ih (b := q.1) (us := q.2) hq; cases hu; simpa using this
    · simp at e
    · simp at e
    · rename_i he; cases he
      obtain ⟨q, hq, hu⟩ := mapped e
      have := inList_adds ih (b := q.1) (us := q.2) hq; cases hu; simpa using this
    · simp at e

theorem inEnv_adds (h : Adds w k g) {n : Nat} {fs b us} (e : inEnv n g fs = .ok (b, us)) :
    weight w b + weighFields w us ≤ weighFields w fs + k := by
  induction fs generalizing b us with
  | nil => simp [inEnv] at e
  | cons p fs ih =>
    obtain ⟨x, v⟩ := p
    simp only [inEnv] at e
    split at e
    · cases hg : g v with
      | error _ => simp [hg, Except.map] at e
      | ok q => simp only [hg, Except.map, Except.ok.injEq, Prod.mk.injEq] at e; have := h v q.1 q.2 hg; obtain ⟨rfl, rfl⟩ := e; simp; omega
    · cases hg : inEnv n g fs with
      | error _ => simp [hg, Except.map] at e
      | ok q => simp only [hg, Except.map, Except.ok.injEq, Prod.mk.injEq] at e; have := ih hg; obtain ⟨rfl, rfl⟩ := e; simp; omega

theorem inStack_adds (h : Adds w k g) {r : Ref} {s : St X} {b t} (e : inStack r g s = .ok (b, t)) :
    weight w b + weighStack w t ≤ weighStack w s + k := by
  induction s generalizing b t with
  | nil => simp [inStack] at e
  | cons f s ih =>
    simp only [inStack] at e
    split at e
    · cases hg : inEnv r.slot (walk g r.path) f.env with
      | error _ => simp [hg, Except.map] at e
      | ok q => simp only [hg, Except.map, Except.ok.injEq, Prod.mk.injEq] at e; have := inEnv_adds (walk_adds h _) hg; obtain ⟨rfl, rfl⟩ := e; simp; omega
    · cases hg : inStack r g s with
      | error _ => simp [hg, Except.map] at e
      | ok q => simp only [hg, Except.map, Except.ok.injEq, Prod.mk.injEq] at e; have := ih hg; obtain ⟨rfl, rfl⟩ := e; simp; omega
end

/-- The answer of a change in memory is an answer of `g`. -/
theorem inStack_only {β : Type} {P : β → Prop} {g : Val X → Res (β × Val X)} (hg : ∀ v p, g v = .ok p → P p.1) {r : Ref} {s : St X} {p}
    (h : inStack r g s = .ok p) : P p.1 := by
  have hf : ∀ (g : Val X → Res (β × Val X)), (∀ v p, g v = .ok p → P p.1) → ∀ f fs q, inFields f g fs = .ok q → P q.1 := by
    intro g hg f fs; induction fs with
    | nil => intro q e; simp [inFields] at e
    | cons a fs ih =>
      intro q e; simp only [inFields] at e; split at e <;> obtain ⟨c, hc, he⟩ := mapped e <;> subst he
      · exact hg _ _ hc
      · exact ih c hc
  have hl : ∀ (g : Val X → Res (β × Val X)), (∀ v p, g v = .ok p → P p.1) → ∀ n fs q, inList g n fs = .ok q → P q.1 := by
    intro g hg n fs; induction fs generalizing n with
    | nil => intro q e; simp [inList] at e
    | cons a fs ih =>
      intro q e; cases n <;> simp only [inList] at e <;> obtain ⟨c, hc, he⟩ := mapped e <;> subst he
      · exact hg _ _ hc
      · exact ih _ c hc
  have hw : ∀ p v q, walk g p v = .ok q → P q.1 := by
    intro p; induction p with
    | nil => intro v q e; simp only [walk] at e; exact hg _ _ e
    | cons a p ih =>
      intro v q e; unfold walk at e; split at e
      · simp_all
      · rename_i he; cases he; obtain ⟨c, hc, he⟩ := mapped e; subst he; exact hf _ ih _ _ _ hc
      · simp at e
      · simp at e
      · rename_i he; cases he; obtain ⟨c, hc, he⟩ := mapped e; subst he; exact hl _ ih _ _ _ hc
      · simp at e
  have he : ∀ n fs q, inEnv n (walk g r.path) fs = .ok q → P q.1 := by
    intro n fs; induction fs with
    | nil => intro q e; simp [inEnv] at e
    | cons a fs ih =>
      intro q e; simp only [inEnv] at e; split at e <;> obtain ⟨c, hc, he⟩ := mapped e <;> subst he
      · exact hw _ _ _ hc
      · exact ih c hc
  induction s generalizing p with
  | nil => simp [inStack] at h
  | cons a s ih =>
    simp only [inStack] at h; split at h <;> obtain ⟨c, hc, hq⟩ := mapped h <;> subst hq
    · exact he _ _ _ hc
    · exact ih (p := c) hc

theorem trim_le (n : Nat) (s : St X) : weighStack w (trim n s) ≤ weighStack w s := by
  cases s with
  | nil => simp [trim]
  | cons f s => have := weighFields_split w (f.env.length - n) f.env; simp [trim]; omega

end BlenderProof
