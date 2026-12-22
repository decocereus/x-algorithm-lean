import GuardProof.Flags

/-!
# Running a function with one of its calls answered

The kernel runs a function by itself only while every branch is decided. A call with an answer that needs a
lemma stops it. `through` replaces that call by its answer, and the kernel goes on.
-/
namespace GuardProof
open Visibility

/-- `S` with `h` as the function `f`. -/
def Sem.patch (S : Sem) (f : String) (h : Fn) : Sem where
  call g vs := if g = f then h vs else S.call g vs
  out := S.out
  const := S.const
  ctor := S.ctor
theorem patch_self (S : Sem) (f : String) : S.patch f (S.call f) = S := by
  have : (S.patch f (S.call f)).call = S.call := by
    funext g vs; simp only [Sem.patch]; split
    · rename_i h; rw [h]
    · rfl
  cases S; simp only [Sem.patch, Sem.mk.injEq] at *; exact ⟨this, trivial, trivial, trivial⟩
/-- `r` calls `f` on nothing but `us`, and that call gives `v`. -/
theorem through {S : Sem} {r : Bridge.Rs} {vs us : List Val} {f : String} {v : Val} {x : Option Val}
    (only : ∀ h : Fn, runFn (S.patch f h) r vs = runFn (S.patch f fun _ => h us) r vs)
    (k : S.call f us = some v) (e : runFn (S.patch f fun _ => some v) r vs = x) : runFn S r vs = x := by
  have := only (S.call f)
  rw [patch_self, k] at this; exact this.trans e

theorem anyOf_enc {α} (F : Val → Option Val) (e : α → Val) (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l, F (e a) = some (.bool (p a))) : anyOf F (l.map e) = some (l.any p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, anyOf, h a (List.mem_cons_self ..), ih fun b m => h b (List.mem_cons_of_mem _ m), List.any_cons]
    cases p a <;> rfl
theorem findOf_enc {α} (F : Val → Option Val) (e : α → Val) (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l, F (e a) = some (.bool (p a))) : findOf F (l.map e) = some ((l.find? p).map e) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, findOf, h a (List.mem_cons_self ..), ih fun b m => h b (List.mem_cons_of_mem _ m), List.find?_cons]
    cases p a <;> rfl
theorem filterMap_enc {α β} (F : Val → Option Val) (e : α → Val) (d : β → Val) (p : α → Option β) (l : List α)
    (h : ∀ a ∈ l, F (e a) = some (optV d (p a))) : filterMap F (l.map e) = some ((l.filterMap p).map d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, filterMap, h a (List.mem_cons_self ..), ih fun b m => h b (List.mem_cons_of_mem _ m),
      List.filterMap_cons]
    cases p a <;> rfl
theorem hasV_enc {α} [BEq α] [LawfulBEq α] (e : α → Val) (h : ∀ a b, same (e a) (e b) = some (a == b)) (a : α)
    (l : List α) : hasV (e a) (l.map e) = some (l.contains a) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, hasV, h, ih, List.contains_cons]
    simp only [Option.some.injEq]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
end GuardProof
