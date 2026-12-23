import BlenderProof.KeepsLibrary

/-! Every form of expression keeps posts, if what is inside does. -/
namespace BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} {w : Entry.Post → Nat}

/-- What is in hand is enough. -/
macro "enough" : tactic => `(tactic| (simp <;> omega))

theorem keeps_truth {v : Val X} {k} : Keeps w k (truth v) := by
  unfold truth; split
  · exact keeps_pure (by simp)
  · exact keeps_fails
theorem keeps_early {v : Val X} {k} (h : v.weigh w ≤ k) : Keeps w k (early v) := by intro s; simp [early]; omega

/-! ## Control -/

theorem keeps_loop {α : Type} {f : α → M X Unit} (g : α → Nat) (hf : ∀ a, Keeps w (g a) (f a)) (l : List α) : Keeps w (l.map g).sum (loop f l) := by
  induction l with
  | nil => exact keeps_pure (by simp)
  | cons a l ih =>
    intro s; have h1 := keeps_block (hf a) s
    simp only [loop]
    cases hm : inBlock (f a) s <;> rw [hm] at h1 <;> simp at h1 ⊢
    case ok t => have h2 := ih t; revert h2; cases loop f l t <;> simp <;> omega
    case cont t => have h2 := ih t; revert h2; cases loop f l t <;> simp <;> omega
    all_goals omega

theorem keeps_while {r : M X Bool} {a : M X (Val X)} (hr : Keeps w 0 r) (ha : Keeps w 0 a) : Keeps w 0 (whileOnce r a) := by
  intro s; have h1 := keeps_block hr s
  unfold whileOnce
  cases hm : inBlock r s <;> rw [hm] at h1 <;> simp at h1
  case ok b t =>
    cases b <;> simp
    · omega
    · have h2 := ha t; revert h2; cases a t <;> simp <;> omega
  case cont t => have h2 := ha t; simp only; revert h2; cases a t <;> simp <;> omega
  all_goals simp <;> omega

/-! ## Functions as arguments -/

/-- A function that keeps posts: what it gives and leaves weighs no more than its arguments and the memory. -/
def KeepsFun (w : Entry.Post → Nat) (f : Fun X) : Prop := ∀ vs, Keeps w (weighs w vs) (f vs)

section
variable {f : Fun X} (hf : KeepsFun w f)
include hf

theorem KeepsFun.seen {vs : List (Val X)} (h : weighs w vs = 0) : Keeps w 0 (f vs) := h ▸ hf vs
theorem KeepsFun.one (v : Val X) : Keeps w (v.weigh w) (f [v]) := by simpa using hf [v]
theorem KeepsFun.look (v : Val X) : Keeps w 0 (f [v.borrow]) := hf.seen (by simp)

theorem keeps_mapM (l : List (Val X)) : Keeps w (weighs w l) (mapM (fun v => f [v]) l) := by
  induction l with
  | nil => exact keeps_pure (by simp)
  | cons v l ih =>
    refine (hf.one v).bind (by enough) fun a => ?_
    exact ih.bind (by enough) fun b => keeps_pure (by enough)
theorem keeps_mapM_look (l : List (Val X)) : Keeps w 0 (mapM (fun v => f [v.borrow]) l) := by
  induction l with
  | nil => exact keeps_pure (by simp)
  | cons v l ih => exact (hf.look v).then fun a => ih.then fun b => keeps_pure (by enough)
theorem keeps_split (l : List (Val X)) : Keeps w (weighs w l) (split f l) := by
  induction l with
  | nil => exact keeps_pure (by simp)
  | cons v l ih =>
    refine (hf.look v).then fun a => (keeps_truth (k := 0)).then fun b => ?_
    refine ih.bind (by enough) fun r => keeps_pure ?_
    split <;> enough
theorem keeps_search (see : Bool) (n : Nat) (l : List (Val X)) : Keeps w (weighs w l) (search f see n l) := by
  induction l generalizing n with
  | nil => exact keeps_pure (by simp)
  | cons v l ih =>
    refine Keeps.bind (k := v.weigh w) ?_ (by enough) fun a => (keeps_truth (k := 0)).then fun b => ?_
    · split
      · exact (hf.look v).more (Nat.zero_le _)
      · exact hf.one v
    · apply keeps_ite
      · exact keeps_pure (by simp)
      · exact (ih _).more (by enough)
theorem keeps_pickFirst (l : List (Val X)) : Keeps w (weighs w l) (pickFirst f l) := by
  induction l with
  | nil => exact keeps_pure (by simp)
  | cons v l ih =>
    refine (hf.look v).then fun a => (keeps_truth (k := 0)).then fun b => ?_
    apply keeps_ite
    · exact keeps_pure (by enough)
    · exact ih.more (by enough)
theorem keeps_findMap (l : List (Val X)) : Keeps w (weighs w l) (findMap f l) := by
  induction l with
  | nil => exact keeps_pure (by simp)
  | cons v l ih =>
    refine (hf.one v).bind (by enough) fun a => ?_
    split
    · exact ih.more (by enough)
    · exact keeps_pure (by enough)
    · exact keeps_fails
theorem keeps_whileTrue (l : List (Val X)) : Keeps w (weighs w l) (whileTrue f l) := by
  induction l with
  | nil => exact keeps_pure (by simp)
  | cons v l ih =>
    refine (hf.look v).then fun a => (keeps_truth (k := 0)).then fun b => ?_
    apply keeps_ite
    · exact ih.bind (by enough) fun r => keeps_pure (by enough)
    · exact keeps_pure (by simp)
theorem keeps_insertBy (v : Val X) (l : List (Val X)) : Keeps w (v.weigh w + weighs w l) (insertBy f v l) := by
  induction l with
  | nil => exact keeps_pure (by simp)
  | cons u l ih =>
    refine (hf.seen (vs := [v.borrow, u.borrow]) (by simp)).then fun a => ?_
    split
    · exact keeps_pure (by enough)
    · exact ih.bind (by enough) fun r => keeps_pure (by enough)
    · exact keeps_fails
theorem keeps_sortBy (acc l : List (Val X)) : Keeps w (weighs w acc + weighs w l) (sortBy f acc l) := by
  induction l generalizing acc with
  | nil => exact keeps_pure (by simp)
  | cons v l ih =>
    refine (keeps_insertBy hf v acc).bind (by enough) fun a => ?_
    exact (ih a).more (by enough)
omit hf in
theorem weighs_zip_right (l r : List (Val X)) : weighs w ((l.zip r).map (·.2)) ≤ weighs w r := by
  induction l generalizing r with
  | nil => simp
  | cons v l ih => cases r with
    | nil => simp
    | cons u r => have := ih r; simp; omega
theorem keeps_sortByKey (l : List (Val X)) : Keeps w (weighs w l) (sortByKey f l) := by
  refine (keeps_mapM_look hf l).then fun ks => keeps_pure ?_
  have h1 := weighs_perm w ((sorted_perm leKey ((ks.map Val.borrow).zip l)).map (·.2))
  have h2 := weighs_zip_right (w := w) (ks.map Val.borrow) l
  simp only [weight_list]; omega

theorem keeps_higher (m : String) (v : Val X) (as : List (Val X)) : Keeps w (v.weigh w + weighs w as) (higher m v f as) := by
  unfold higher; split
  · rename_i v
    repeat' apply keeps_ite
    · exact (hf.one v).bind (by enough) fun a => keeps_pure (by enough)
    · exact (hf.one v).more (by enough)
    · refine (hf.look v).then fun a => (keeps_truth (k := 0)).then fun b => ?_
      apply keeps_ite
      · exact keeps_pure (by enough)
      · exact keeps_pure (by simp)
    · exact keeps_pure (by simp)
    · exact keeps_pure (by simp)
    · exact keeps_fails
  · repeat' apply keeps_ite
    · exact keeps_pure (by simp)
    · exact keeps_pure (by simp)
    · exact keeps_pure (by simp)
    · exact (hf.seen (vs := []) (by simp)).more (Nat.zero_le _)
    · exact keeps_fails
  · rename_i v _
    apply keeps_ite
    · exact (hf.one v).more (by enough)
    · exact keeps_fails
  · apply keeps_ite
    · exact keeps_pure (by simp)
    · exact keeps_fails
  · split
    · exact keeps_fails
    · rename_i l h
      have hl := items_weigh (w := w) h
      refine Keeps.more (k := weighs w l) ?_ (by simp; omega)
      repeat' apply keeps_ite
      · exact (keeps_mapM hf l).bind (Nat.le_refl _) fun r => keeps_pure (by simp)
      · exact (keeps_split hf l).bind (Nat.le_refl _) fun r => keeps_pure (by enough)
      · refine (keeps_mapM hf l).bind (Nat.le_refl _) fun r => ?_
        split
        · rename_i h; have := flat_weigh (w := w) h; exact keeps_pure (by enough)
        · exact keeps_fails
      · exact keeps_pickFirst hf l
      · exact keeps_findMap hf l
      · exact (keeps_search hf _ _ l).bind (Nat.le_refl _) fun r => keeps_pure (by simp)
      · refine (keeps_search (f := fun vs => do let b ← truth (← f vs); pure (.bool !b)) ?_ _ _ l).bind (Nat.le_refl _) fun r => keeps_pure (by simp)
        intro vs; exact (hf vs).bind (Nat.le_refl _) fun a => (keeps_truth (k := 0)).then fun b => keeps_pure (by simp)
      · refine (keeps_search hf _ _ l).bind (Nat.le_refl _) fun r => keeps_pure ?_
        cases r <;> simp
      · exact (keeps_whileTrue hf l).bind (Nat.le_refl _) fun r => keeps_pure (by simp)
      · exact (keeps_whileTrue hf l).bind (Nat.le_refl _) fun r => keeps_pure (by simp)
      · refine (keeps_sortByKey hf l).bind (Nat.le_refl _) fun r => keeps_pure ?_
        have := weighs_head w r; simp; omega
      · exact keeps_fails
  · exact keeps_fails
end

end BlenderProof
