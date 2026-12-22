import DecisionProof.Loop

/-!
# `named` and `named_rows`

Each names the rules of one list in order. `interned_name` is a callback. It may panic.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit decodeRule decodeRow decodeAll)
open Visibility (Hydrators Rule)
set_option autoImplicit false

/-- The rows read as the rules that they carry. -/
def Decodes (rows : List Row) : Prop := ∀ r ∈ rows, decodeRule r.2.1 = some r.2.2

/-- A rule with its name, and with its name and no experiment. -/
def pairVal (r : Row) : Val := .tup [.str r.1, r.2.1]
def wiredVal (r : Row) : Val := .tup [.str r.1, r.2.1, .ctor "None" []]
@[de] theorem asRef_pair (r : Row) : asRef (pairVal r) = none := rfl
@[de] theorem asRef_wired (r : Row) : asRef (wiredVal r) = none := rfl

theorem asRef_action {x : Val} {a : Visibility.Action} (h : TimelineProof.decodeAction x = some a) : asRef x = none := by
  cases actionV h <;> rfl
theorem asRef_rule {v : Val} {r : Rule} (h : decodeRule v = some r) : asRef v = none := by
  obtain ⟨i, a, w, x, rfl, -⟩ := ruleV h; rfl

def lastClos : Rs → Rs × Rs
  | .fn _ _ _ (.blk (.cons (.mcall (.mcall _ _ _ (.cons (.clos p b) .nil)) _ _ _) .nil)) => (p, b)
  | _ => (.nil, .nil)

section
variable {W : World} {n : Nat}

/-- What a closure `f` of a list does with one element: it names the rule and wraps it with `g`. -/
def Names (W : World) (n : Nat) (x : String) (f : Rs × Rs) (g : Row → Val) (d : Val → Option Rule) : Prop :=
  ∀ (l v : Val) (r : Rule) (T : List Val), d v = some r → ∃ bs,
    bindPats (ctxOf (program W (n+1)) "") f.1 [v] = some (some bs) ∧
    (eval (ctxOf (program W (n+1)) "") f.2 (bs ++ [(x, l), ("names", .list T)]) = .panic ∨
      ∃ nm u T' b, decodeRule u = some r ∧
        eval (ctxOf (program W (n+1)) "") f.2 (bs ++ [(x, l), ("names", .list T)]) =
          .ok (g (nm, u, r)) [b, (x, l), ("names", .list T')])

theorem interned (W : World) (n : Nat) : program W (n+1) "interned_name" = some { muts := [0], run := fun
    | [.list t, i, a] => match W.intern t i a with | some (n, t) => .ok (.str n) [.list t] | none => .panic
    | _ => .stuck } := rfl

theorem named_rule : Names W n "rules" (lastClos Src.named) pairVal decodeRule := by
  intro l v r T h
  have h' := h
  obtain ⟨i, a, w, x, rfl, -, -, -, hx⟩ := ruleV h
  refine ⟨[("rule", ruleVal i a w x)], rfl, ?_⟩
  cases e : W.intern T (.ctor i []) x with
  | none => left; simp only [de, lastClos, Src.named, ruleVal, interned, asRef_action hx, e]
  | some y =>
    refine .inr ⟨y.1, _, y.2, ("rule", ruleVal i a w x), h', ?_⟩
    simp only [de, lastClos, Src.named, ruleVal, interned, asRef_action hx, e, pairVal]

theorem named_row : Names W n "rows" (lastClos Src.namedRows) wiredVal decodeRow := by
  intro l v r T h
  unfold decodeRow at h
  split at h
  · next v =>
    have h' := h
    obtain ⟨i, a, w, x, rfl, -, -, -, hx⟩ := ruleV h
    refine ⟨[("row", .struct "PostRow" [("rule", ruleVal i a w x), ("experiment", .ctor "None" [])])], rfl, ?_⟩
    cases e : W.intern T (.ctor i []) x with
    | none => left; simp only [de, lastClos, Src.namedRows, ruleVal, interned, asRef_action hx, e]
    | some y =>
      refine .inr ⟨y.1, _, y.2, ("row", .struct "PostRow" [("rule", ruleVal i a w x), ("experiment", .ctor "None" [])]), h', ?_⟩
      simp only [de, lastClos, Src.namedRows, ruleVal, interned, asRef_action hx, e, wiredVal]
  · cases h

theorem names_all {f : Rs × Rs} {g : Row → Val} {d : Val → Option Rule} {x : String} (H : Names W n x f g d)
    (hg : ∀ r, asRef (g r) = none) (l : Val) : (vs : List Val) → (rs : List Rule) → decodeAll d vs = some rs →
    (T : List Val) →
    collect (ctxOf (program W (n+1)) "") f.1 (eval (ctxOf (program W (n+1)) "") f.2) vs
      [(x, l), ("names", .list T)] = .panic ∨
    ∃ (rows : List Row) (T' : List Val), Decodes rows ∧ rows.map (·.2.2) = rs ∧
      collect (ctxOf (program W (n+1)) "") f.1 (eval (ctxOf (program W (n+1)) "") f.2) vs
        [(x, l), ("names", .list T)] = .ok (rows.map g) [(x, l), ("names", .list T')]
  | [], rs, h, T => by
    cases h
    exact .inr ⟨[], T, (by intro r m; cases m), rfl, rfl⟩
  | v :: vs, rs, h, T => by
    unfold decodeAll at h
    split at h
    · next r rs' e e' =>
      cases h
      obtain ⟨bs, hb, k⟩ := H l v r T e
      rcases k with k | ⟨nm, u, T', b, hu, k⟩
      · left; simp only [collect, hb, k, Res.pop]
      · rcases names_all H hg l vs rs' e' T' with ih | ⟨rows, T'', D, m, ih⟩
        · left
          simp only [collect, hb, k, de, hg, ih]
        · refine .inr ⟨(nm, u, r) :: rows, T'', ?_, by simp [m], ?_⟩
          · intro r' m'
            rcases List.mem_cons.1 m' with rfl | m'
            · exact hu
            · exact D r' m'
          · simp only [collect, hb, k, de, hg, ih]
    · cases h

theorem run_named {vs : List Val} {rs : List Rule} (h : decodeAll decodeRule vs = some rs) (T : List Val) :
    call W (n+2) "named" [.list T, .list vs] = .panic ∨ ∃ (rows : List Row) (T' : List Val), Decodes rows ∧
      rows.map (·.2.2) = rs ∧
      call W (n+2) "named" [.list T, .list vs] = .ok (.list (rows.map pairVal)) [.list T'] := by
  have := names_all (W := W) (n := n) named_rule (fun _ => rfl) (.list vs) vs rs h T
  simp only [lastClos, Src.named] at this
  rcases this with k | ⟨rows, T', D, m, k⟩
  · left; rw [call_eq _ rfl]; simp only [de, Src.named, k]
  · refine .inr ⟨rows, T', D, m, ?_⟩
    rw [call_eq _ rfl]; simp only [de, Src.named, k]
theorem run_namedRows {vs : List Val} {rs : List Rule} (h : decodeAll decodeRow vs = some rs) (T : List Val) :
    call W (n+2) "named_rows" [.list T, .list vs] = .panic ∨ ∃ (rows : List Row) (T' : List Val), Decodes rows ∧
      rows.map (·.2.2) = rs ∧
      call W (n+2) "named_rows" [.list T, .list vs] = .ok (.list (rows.map wiredVal)) [.list T'] := by
  have := names_all (W := W) (n := n) named_row (fun _ => rfl) (.list vs) vs rs h T
  simp only [lastClos, Src.namedRows] at this
  rcases this with k | ⟨rows, T', D, m, k⟩
  · left; rw [call_eq _ rfl]; simp only [de, Src.namedRows, k]
  · refine .inr ⟨rows, T', D, m, ?_⟩
    rw [call_eq _ rfl]; simp only [de, Src.namedRows, k]
end
end DecisionProof
