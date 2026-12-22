import ScalaSource.Ann

/-!
Exact arithmetic for the embedded Scala.

`Exact fm` says that the operations of a `FloatModel` are those of an ordered field. The
real numbers are one example and the rationals another. No law about square roots is
assumed here. A theorem that needs a root says which one.
-/
namespace ScalaSource
open Lean.Grind Std

variable {R : Type} [Field R]

/-! ## Sums -/

def sum : List R → R
  | [] => 0
  | x :: l => x + sum l

theorem sum_append (a b : List R) : sum (a ++ b) = sum a + sum b := by
  induction a with
  | nil => simp only [List.nil_append, sum]; grind
  | cons x a ih => simp only [List.cons_append, sum, ih]; grind

theorem sum_perm {a b : List R} (h : a.Perm b) : sum a = sum b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sum, ih]
  | swap x y l => simp only [sum]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem foldl_sum {α} (f : α → R) (l : List α) (s : R) :
    l.foldl (fun s x => s + f x) s = s + sum (l.map f) := by
  induction l generalizing s with
  | nil => simp only [List.foldl, List.map, sum]; grind
  | cons a l ih => simp only [List.foldl, List.map, sum, ih]; grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure Exact (fm : FloatModel R) : Prop where
  zero : fm.lit 0 1 = 0
  one : fm.ofInt 1 = 1
  add : ∀ a b, fm.add a b = a + b
  sub : ∀ a b, fm.sub a b = a - b
  mul : ∀ a b, fm.mul a b = a * b
  div : ∀ a b, fm.div a b = a / b
  neg : ∀ a, fm.neg a = -a
  lt : ∀ a b, fm.lt a b = true ↔ a < b
  le : ∀ a b, fm.le a b = true ↔ a ≤ b
  max_le : ∀ a b, a ≤ b → fm.max a b = b
  max_ge : ∀ a b, b ≤ a → fm.max a b = a
  abs_pos : ∀ a, 0 < a → fm.abs a = a
  cmp_gt : ∀ a b, fm.cmp a b = .gt ↔ b < a
  cmp_lt : ∀ a b, fm.cmp a b = .lt ↔ a < b

/-! ## Ordered fields -/
namespace Fld

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases Std.le_total (a := (0 : R)) (b := a) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (R := R) (a := -a) (b := -a) (by grind) (by grind)
    grind

theorem mul_le_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have := OrderedRing.mul_nonneg (R := R) (a := b - a) (b := c) (by grind) hc
  grind

theorem le_of_sq {a b : R} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction; intro hn
  have := OrderedRing.mul_pos (R := R) (a := a - b) (b := a + b) (by grind) (by grind)
  grind

theorem inv_pos {a : R} (h : 0 < a) : 0 < a⁻¹ := Field.IsOrdered.inv_pos_iff.2 h

theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg ha (by have := inv_pos hb; grind)

theorem div_le_iff {a b c : R} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor <;> intro h
  · have := mul_le_right h (c := b) (by grind)
    grind
  · have := mul_le_right h (c := b⁻¹) (by have := inv_pos hb; grind)
    grind

end Fld

/-! ## Sums of products -/

theorem sum_nonneg {a : List R} (h : ∀ x ∈ a, 0 ≤ x) : 0 ≤ sum a := by
  induction a with
  | nil => simp only [sum]; grind
  | cons x a ih =>
    have h1 := h x (.head _); have h2 := ih fun y hy => h y (.tail _ hy)
    simp only [sum]; grind

/-- One cluster of a comparison: source score and post score. -/
abbrev Pairs (R : Type) := List (R × R)
def dot (l : Pairs R) : R := sum (l.map fun p => p.1 * p.2)
def src (l : Pairs R) : R := sum (l.map fun p => p.1 * p.1)
def post (l : Pairs R) : R := sum (l.map fun p => p.2 * p.2)

theorem src_nonneg (l : Pairs R) : 0 ≤ src l :=
  sum_nonneg fun x hx => by
    simp only [List.mem_map] at hx; obtain ⟨p, _, rfl⟩ := hx; exact Fld.sq_nonneg _
theorem post_nonneg (l : Pairs R) : 0 ≤ post l :=
  sum_nonneg fun x hx => by
    simp only [List.mem_map] at hx; obtain ⟨p, _, rfl⟩ := hx; exact Fld.sq_nonneg _

theorem cauchy (l : Pairs R) : dot l * dot l ≤ src l * post l := by
  -- the discriminant of `Σ (t s - p)²`, which is never negative
  have quad (t u : R) : 0 ≤ t * t * src l - 2 * (t * u) * dot l + u * u * post l := by
    induction l with
    | nil => simp only [src, dot, post, List.map, sum]; grind
    | cons p l ih =>
      have := Fld.sq_nonneg (t * p.1 - u * p.2)
      simp only [src, dot, post, List.map, sum] at ih ⊢
      grind
  have hs := src_nonneg l
  have h1 := quad (dot l) (src l)
  by_cases h : src l = 0
  · -- then `-2 t (dot l) + post l ≥ 0` for every `t`
    have hd : dot l = 0 := by
      apply Classical.byContradiction; intro hd
      have h2 := quad ((post l + 1) / (2 * dot l)) 1
      rw [h] at h2
      have : (post l + 1) / (2 * dot l) * (2 * dot l) = post l + 1 := by grind
      grind
    rw [hd, h]; grind
  · have hp : 0 < src l := by grind
    have : 0 ≤ (src l * post l - dot l * dot l) * src l := by grind
    apply Classical.byContradiction; intro hn
    have := OrderedRing.mul_pos (R := R) (a := dot l * dot l - src l * post l) (b := src l)
      (by grind) hp
    grind

end ScalaSource
