import BlenderProof.Weight

/-!
**No text can make a post.** Every run of every expression, with any texts, any outside world and any fuel, ends with at most the post that
it began with: what it returns and what stays in memory weigh no more than what was in memory.
-/
namespace BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} {w : Entry.Post → Nat} {α β : Type}

/-- `m` starts with `k` in hand, besides the memory, and does not end with more. -/
def Keeps [Holds α] (w : Entry.Post → Nat) (k : Nat) (m : M X α) : Prop := ∀ s, match m s with
  | .ok a t => weight w a + weighStack w t ≤ weighStack w s + k
  | .ret v t => v.weigh w + weighStack w t ≤ weighStack w s + k
  | .brk t | .cont t => weighStack w t ≤ weighStack w s + k
  | .no _ => True

/-- The same for a pure step. -/
def Fits [Holds α] (w : Entry.Post → Nat) (k : Nat) (r : Res α) : Prop := ∀ a, r = .ok a → weight w a ≤ k

theorem Fits.error [Holds α] {k e} : Fits w k (.error e : Res α) := by intro a h; simp at h
theorem Fits.ok [Holds α] {k} {a : α} (h : weight w a ≤ k) : Fits w k (.ok a) := by intro b e; simp at e; exact e ▸ h
theorem Fits.more [Holds α] {j k} {r : Res α} (h : Fits w j r) (hk : j ≤ k) : Fits w k r := fun a e => Nat.le_trans (h a e) hk

section
variable [Holds α] [Holds β] {k n : Nat}

theorem Keeps.more {m : M X α} (h : Keeps w k m) (hk : k ≤ n) : Keeps w n m := by
  intro s; have := h s; revert this; cases m s <;> simp <;> intros <;> omega

theorem keeps_pure {a : α} (h : weight w a ≤ k) : Keeps w k (pure a : M X α) := by
  intro s; show weight w a + weighStack w s ≤ _; omega
theorem keeps_fails {e : Why} : Keeps w k (fails e : M X α) := by intro s; simp [fails]
theorem keeps_lift {r : Res α} (h : Fits w k r) : Keeps w k (lift r : M X α) := by
  cases r with
  | error => exact keeps_fails
  | ok a => exact keeps_pure (h a rfl)

/-- Spend `k` of what is in hand on `m`. What it gives is in hand after that. -/
theorem Keeps.bind {m : M X α} {f : α → M X β} (h : Keeps w k m) (hk : k ≤ n) (hf : ∀ a, Keeps w (weight w a + (n - k)) (f a)) : Keeps w n (m >>= f) := by
  intro s
  show match (M.bind m f) s with | .ok a t => _ | .ret v t => _ | .brk t | .cont t => _ | .no _ => _
  unfold M.bind
  have h1 := h s
  cases hm : m s with
  | ok a t =>
    rw [hm] at h1
    have h2 := hf a t
    simp only at h1 h2 ⊢
    cases hr : f a t <;> rw [hr] at h2 <;> simp at h2 ⊢ <;> omega
  | ret v t => rw [hm] at h1; simp at h1 ⊢; omega
  | brk t => rw [hm] at h1; simp at h1 ⊢; omega
  | cont t => rw [hm] at h1; simp at h1 ⊢; omega
  | no e => trivial

theorem Keeps.then {m : M X α} {f : α → M X β} (h : Keeps w 0 m) (hf : ∀ a, Keeps w (weight w a + n) (f a)) : Keeps w n (m >>= f) :=
  h.bind (Nat.zero_le _) (by simpa using hf)

theorem keeps_ite {c : Prop} [Decidable c] {a b : M X α} (ha : Keeps w k a) (hb : Keeps w k b) : Keeps w k (if c then a else b) := by
  split <;> assumption
theorem fits_ite {c : Prop} [Decidable c] {a b : Res α} (ha : Fits w k a) (hb : Fits w k b) : Fits w k (if c then a else b) := by
  split <;> assumption
end

/-! ## Memory -/

theorem keeps_take (r : Ref) : Keeps (X := X) w 0 (takeAt r) := by
  intro s; unfold takeAt
  cases h : inStack r (fun v => .ok (v, .moved)) s with
  | error => trivial
  | ok p => exact inStack_adds (β := Val X) (k := 0) (by intro v b u e; cases e; simp) h
theorem keeps_put (r : Ref) (v : Val X) : Keeps w (v.weigh w) (putAt r v) := by
  intro s; unfold putAt
  cases h : inStack r (fun _ => .ok ((), v)) s with
  | error => trivial
  | ok p => exact inStack_adds (w := w) (β := Unit) (k := v.weigh w) (by intro v b u e; cases e; simp) h
theorem keeps_lookAt (r : Ref) : Keeps (X := X) w 0 (lookAt r) := by
  intro s; unfold lookAt
  cases h : inStack r (fun v => .ok (v.borrow, v)) s with
  | error => trivial
  | ok p =>
    have := inStack_only (P := fun v : Val X => v.weigh w = 0) (by intro v p e; cases e; simp) h
    simp [this]

theorem keeps_variable (x : String) : Keeps (X := X) w 0 (variable? x) := by
  intro s
  simp only [variable?]
  cases s with
  | nil => simp
  | cons f s => cases h : find x f.env <;> simp [h]

theorem keeps_push (b : List (String × Val X)) : Keeps w (weighFields w b) (push b) := by
  intro s; cases s with
  | nil => simp [push]
  | cons f s => simp [push]; omega

theorem keeps_here : Keeps (X := X) w 0 here := by intro s; cases s <;> simp [here]

section
variable [Holds α] {k : Nat}
theorem keeps_block {m : M X α} (h : Keeps w k m) : Keeps w k (inBlock m) := by
  intro s; have h1 := h s; unfold inBlock
  cases hm : m s <;> rw [hm] at h1 <;> simp at h1 ⊢
  all_goals
    rename_i t
    have := trim_le (w := w) (depth s) t
    omega
end

theorem weighStack_tail (s : St X) : weighStack w s.tail ≤ weighStack w s := by cases s <;> simp

theorem keeps_frame {f : Frame X} {m : M X (Val X)} (h : Keeps w 0 m) : Keeps w (weighFields w f.env) (inFrame f m) := by
  intro s; have h1 := h (f :: s); unfold inFrame
  cases hm : m (f :: s) <;> rw [hm] at h1 <;> simp at h1 ⊢
  all_goals
    rename_i t
    have := weighStack_tail (w := w) t
    omega

theorem keeps_closure {l d : Nat} {b : List (String × Val X)} {m : M X (Val X)} (h : Keeps w 0 m) : Keeps w (weighFields w b) (inClosure l d b m) := by
  intro s; unfold inClosure; dsimp only
  have hs := weighStack_split w (s.length - (l+1)) s
  cases hd : s.drop (s.length - (l+1)) with
  | nil => trivial
  | cons f fs =>
    rw [hd] at hs
    have he := weighFields_split w (f.env.length - d) f.env
    have h1 := h ({ f with env := b ++ f.env.drop (f.env.length - d) } :: fs)
    have back : ∀ t : St X, weighStack w (s.take (s.length - (l+1)) ++ (match trim (f.env.drop (f.env.length - d)).length t with
        | g :: gs => { g with env := f.env.take (f.env.length - d) ++ g.env } :: gs | [] => []))
        ≤ weighStack w (s.take (s.length - (l+1))) + weighFields w (f.env.take (f.env.length - d)) + weighStack w t := by
      intro t
      have ht := trim_le (w := w) (f.env.drop (f.env.length - d)).length t
      cases hr : trim (f.env.drop (f.env.length - d)).length t with
      | nil => simp; omega
      | cons g gs => rw [hr] at ht; simp at ht ⊢; omega
    dsimp only
    cases hm : m ({ f with env := b ++ f.env.drop (f.env.length - d) } :: fs) <;> rw [hm] at h1
    all_goals first
      | trivial
      | (rename_i t; refine Nat.le_trans (Nat.add_le_add_left (back t) _) ?_
         simp only [weight_val, weighStack_cons, weighFields_append] at h1 hs ⊢; omega)

end BlenderProof
