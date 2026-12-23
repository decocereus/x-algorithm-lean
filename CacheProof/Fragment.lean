import CacheProof.Model

/-!
Rust that `CacheProof.parseItem` or `CacheProof.eval` does not read.

`eval` would give a wrong value for two forms: an `if let` with an `else`, where the names of a pattern that matched would still be there, and an `async` block that changes a
variable around it, where the change would be lost. The parser gives no tree for either (`plain`), so no `parses` theorem can be about one. `checks/PostCache.py` runs
both in rustc. For a pattern that `bindPat` does not know, `eval` is stuck. It does not go on to the next arm.
-/
namespace CacheProof.Fragment
open Bridge (Rs)
variable {C : Type}

/-- `else` could read the `x` of the pattern. Rust gives 1 for `f(Some(2), false)`. -/
def elseText : String := "fn f(a: Option<u64>, b: bool) -> u64 {
    let x = 1;
    if let Some(x) = a && b { 3 } else { x }
}"
/-- The same condition without an `else` is read. -/
def noElseText : String := "fn f(a: Option<u64>, b: bool) -> u64 {
    let x = 1;
    if let Some(x) = a && b { return 3; }
    x
}"
/-- `x` is a list of one element afterwards. -/
def asyncText : String := "async fn g(mut x: Vec<u64>) -> usize {
    let t = async {
        x.truncate(1);
    };
    t.await;
    x.len()
}"
def noAsyncText : String := "async fn g(mut x: Vec<u64>) -> usize {
    x.truncate(1);
    let t = async {
        return;
    };
    t.await;
    x.len()
}"

theorem not_read : parseItem elseText = none ∧ (parseItem noElseText).isSome ∧ parseItem asyncText = none ∧ (parseItem noAsyncText).isSome := by decide +kernel

/-- **A pattern outside the fragment does not fall through.** `match` is stuck there, whatever the later arms are. -/
theorem unknown_pattern {W : World C} {v : Val C} {p g b r : Rs} (h : bindPat p v = none) : arms W v (.cons (.arm p g b) r) = stuck := by
  unfold arms; rw [h]

/-- Patterns that Rust has and `bindPat` does not: a literal, a constant, `|`, another variant, and a reference. -/
theorem unknown_patterns (n : Int) (v : Val C) : bindPat (.int 1 "") (.int n : Val C) = none ∧ bindPat (.path "MAX") (.int n : Val C) = none ∧
    bindPat (.alt (.int 1 "") .wild) v = none ∧ bindPat (.call (.path "Kind::A") (.cons .wild .nil)) v = none ∧ bindPat (.addr (.var "x")) v = none :=
  ⟨rfl, rfl, rfl, by unfold bindPat; split <;> simp_all, rfl⟩

end CacheProof.Fragment
