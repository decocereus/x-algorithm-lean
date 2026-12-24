import PartitionFilterProof.Meaning
import Bridge.Filters

/-!
`FilterResult::partition` is `cut`.

`Meaning.lean` gives `FilterResult::partition(xs, p)` the meaning `cut`. Here that is a theorem about the parsed text of `partition`, for the interpreter of `Bridge`. The question `p`
is any closure of that interpreter. It may change what it captured, so its answers can depend on the posts before.
-/
namespace PartitionFilterProof
open Bridge
variable {F : Type}
set_option linter.unusedVariables false

theorem bind_inv {α β : Type} {m : Res F α} {k : α → Env F → Res F β} {b : β} {s' : Env F} (h : m.bind k = .ok b s') : ∃ a t, m = .ok a t ∧ k a t = .ok b s' := by
  cases m with
  | ok a t => exact ⟨a, t, rfl, h⟩
  | ret _ _ => simp [Res.bind] at h
  | brk _ => simp [Res.bind] at h
  | cont _ => simp [Res.bind] at h
  | panic => simp [Res.bind] at h
  | stuck _ => simp [Res.bind] at h

section
variable {C : Type}

/-- Only the answers from the first place on matter. -/
theorem cut_congr {d e : Nat → C → Bool} : ∀ (n : Nat) (xs : List C), (∀ i x, n ≤ i → d i x = e i x) → cut d n xs = cut e n xs
  | _, [], _ => rfl
  | n, x :: xs, h => by
    have here : d n x = e n x := h n x (Nat.le_refl n)
    have rest : cut d (n+1) xs = cut e (n+1) xs := cut_congr (n+1) xs fun i y l => h i y (Nat.le_of_succ_le l)
    rw [cut_cons, cut_cons, here, rest]

theorem cut_step {d e : Nat → C → Bool} {b : Bool} {n : Nat} {x : C} {xs : List C} (here : e n x = b) (rest : cut e (n+1) xs = cut d (n+1) xs) :
    cut e n (x :: xs) = if b = true then (x :: (cut d (n+1) xs).1, (cut d (n+1) xs).2) else ((cut d (n+1) xs).1, x :: (cut d (n+1) xs).2) := by
  rw [cut_cons, here, rest]
end

/-- If the interpreter splits a list, there are answers with which `cut` gives the same two lists. -/
theorem splitF_cut (f : Fun F) : ∀ (xs ks rs : List (Val F)) (s s' : Env F), splitF f xs s = .ok (ks, rs) s' → ∀ n, ∃ d : Nat → Val F → Bool, (ks, rs) = cut d n xs
  | [], ks, rs, s, s', h, n => by
    have h : (Res.ok ([], []) s : Res F (List (Val F) × List (Val F))) = .ok (ks, rs) s' := h
    injection h with h _
    exact ⟨fun _ _ => true, h.symm⟩
  | v :: vs, ks, rs, s, s', h, n => by
    have h : ((f [v] s).bind fun b s => (asBool b s).bind fun b s => (splitF f vs s).bind fun (l, r) s =>
      .ok (if b then (v :: l, r) else (l, v :: r)) s) = .ok (ks, rs) s' := h
    obtain ⟨a, s₁, -, h⟩ := bind_inv h
    obtain ⟨b, s₂, -, h⟩ := bind_inv h
    obtain ⟨⟨l, r⟩, s₃, q, h⟩ := bind_inv h
    have h : (Res.ok (if b = true then (v :: l, r) else (l, v :: r)) s₃ : Res F (List (Val F) × List (Val F))) = .ok (ks, rs) s' := h
    injection h with h _
    obtain ⟨d, e⟩ := splitF_cut f vs l r s₂ s₃ q (n+1)
    have both : ∃ g : Nat → Val F → Bool, g n v = b ∧ ∀ i x, n + 1 ≤ i → g i x = d i x :=
      ⟨fun i x => if i = n then b else d i x, show (if n = n then b else d n v) = b from ite_eq_left rfl,
        fun i x l => show (if i = n then b else d i x) = d i x from ite_eq_right (by omega)⟩
    obtain ⟨g, here, later⟩ := both
    refine ⟨g, ?_⟩
    rw [cut_step here (cut_congr (n+1) vs later), ← e]
    exact h.symm

/-- **The text of `partition` gives `cut`**, for some answers. `hr` says that the elements are values. -/
theorem partition_text (fm : FloatModel F) (xs : List (Val F)) (f : Fun F) (b : Bool) (s s' : Env F) (ks rs : List (Val F)) (hr : ∀ v ∈ xs, isRef v = false)
    (h : splitF f xs s = .ok (ks, rs) s') : ∃ d : Nat → Val F → Bool, partitionFn fm [.val (.list xs), .fn b f] s =
      .ok (.struct "FilterResult" [("kept", .list (cut d 0 xs).1), ("removed", .list (cut d 0 xs).2)]) s' := by
  obtain ⟨d, e⟩ := splitF_cut f xs ks rs s s' h 0
  refine ⟨d, ?_⟩
  rw [← e]
  exact partition_state fm xs f b s s' ks rs hr h
end PartitionFilterProof
