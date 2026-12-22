import DecisionProof.Order
import DecisionProof.FoldPost

/-!
# `Policy::gated`

A list of named rules without experiments compiles to `listVal` of its rows by descending severity, or
the program panics.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit decodeRule)
open Visibility (Hydrators Rule)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

@[de] theorem read_contains (vs : List Val) (a : Val) :
    readMeth "contains" (.list vs) [a] = some (.bool (vs.any (beq a))) := rfl
@[de] theorem read_last (vs : List Val) : readMeth "last" (.list vs) [] = some (optVal vs.getLast?) := rfl
@[de] theorem read_len (vs : List Val) : readMeth "len" (.list vs) [] = some (.nat vs.length) := rfl
@[de] theorem write_push (vs : List Val) (a : Val) : writeMeth "push" (.list vs) [a] = some (.list (vs ++ [a])) := rfl
@[de] theorem write_clear (vs : List Val) : writeMeth "clear" (.list vs) [] = some (.list []) := rfl

theorem map_rows (f : List Val → Out) (g h : Row → Val) : (rows : List Row) → (∀ r ∈ rows, f [g r] = .ok (h r) []) →
    mapVals f (rows.map g) = .ok (.list (rows.map h)) []
  | [], _ => rfl
  | r :: t, H => by
    simp only [List.map_cons, mapVals, H r (List.mem_cons_self ..), Out.bind,
      map_rows f g h t fun r m => H r (List.mem_cons_of_mem _ m)]
theorem keyed_rows (k : Row → Nat) (g : Row → Val) : (rows : List Row) →
    keyed (rows.map fun r => .ctor "Reverse" [.nat (k r)]) (rows.map g) = some (rows.map fun r => (k r, g r))
  | [] => rfl
  | r :: t => by simp only [List.map_cons, keyed, keyed_rows k g t, Option.map_some]

/-- The statement at place `i` of a body. -/
def stmt (i : Nat) : Rs → Rs
  | .fn _ _ _ (.blk b) => nth i b
  | _ => .nil
def loopPat : Rs → Rs | .forE p _ _ => p | _ => .nil
def loopBody : Rs → Rs | .forE _ _ b => b | _ => .nil
def closOf : Rs → Rs × Rs
  | .letS _ _ (.mcall (.mcall _ _ _ (.cons (.clos p b) .nil)) _ _ _) _ => (p, b)
  | _ => (.nil, .nil)

/-- The facts and the nodes that the rows use. -/
def usedFacts (W : World) (rows : List Row) (u : BitVec 64) : BitVec 64 := rows.foldl (fun u r => u ||| (W.compile r.2.1).mask) u
def allReads (W : World) (rows : List Row) (h : Hydrators) : Hydrators :=
  rows.foldl (fun h r => h ||| (W.compile r.2.1).requirements) h

section
variable {W : World} {n : Nat}

@[runs] theorem run_validate (rs : List Val) : call W (n+1) "rule::validate" [.list rs] =
    .ok (match W.invalid rs with | some e => .ctor "Err" [e] | none => .ctor "Ok" [unit]) [] := rfl
@[runs] theorem run_compile (v : Val) : call W (n+1) "RuleGuard::compile" [v] =
    .ok (.tup [(W.compile v).masks, (W.compile v).guard]) [] := rfl
@[runs] theorem run_userOnly (v : Val) : call W (n+1) "Rule::is_user_only" [v] = .ok (.bool (W.userOnly v)) [] := rfl

/-- The key of `sort_by_key`. -/
theorem run_key {v : Val} {r : Rule} (h : decodeRule v = some r) : ∃ i a w x k, v = ruleVal i a w x ∧ asRef x = none ∧
    typeOf x = "ActionSpec" ∧ call W (n+1) "ActionSpec::kind" [x] = .ok (.ctor k []) [] ∧ typeOf (.ctor k []) = "ActionKind" ∧
    call W (n+1) "ActionKind::severity" [.ctor k []] = .ok (.nat r.action.kind.severity) [] := by
  obtain ⟨i, a, w, x, rfl, -, -, -, hx⟩ := ruleV h
  generalize r.action = act at hx
  cases actionV hx with
  | drop _ => exact ⟨i, a, w, _, "ActionKind::Drop", rfl, rfl, (by simp only [de]), run_kind_drop W n _, (by simp only [de]), run_severity_drop W n⟩
  | blur _ => exact ⟨i, a, w, _, "ActionKind::MediaRestriction", rfl, rfl, (by simp only [de]), run_kind_blur W n _, (by simp only [de]), run_severity_blur W n⟩

/-! ### The duplicate check -/

/-- The check for a rule that is wired twice panics or changes only its own two variables. -/
theorem check_loop (l : Val) : (rows : List Row) → Decodes rows → (R Q : List Val) →
    let G := ctxOf (program W (n+1)) "Policy"
    let L := loop (round G (loopPat (stmt 4 Src.policyGated)) (eval G (loopBody (stmt 4 Src.policyGated))))
      (rows.map wiredVal) [("run", .list Q), ("runs", .list R), ("rules", l)]
    L = .panic ∨ ∃ R' Q', L = .ok unit [("run", .list Q'), ("runs", .list R'), ("rules", l)]
  | [], _, R, Q => .inr ⟨R, Q, rfl⟩
  | r :: t, D, R, Q => by
    intro G L
    have hr := asRef_rule (D r (List.mem_cons_self ..))
    have ih := fun R Q => check_loop l t (fun r m => D r (List.mem_cons_of_mem _ m)) R Q
    have opt : asRef (optVal R.getLast?) = none := by cases R.getLast? <;> rfl
    have step : round G (loopPat (stmt 4 Src.policyGated)) (eval G (loopBody (stmt 4 Src.policyGated))) (wiredVal r)
          [("run", .list Q), ("runs", .list R), ("rules", l)] = .panic ∨
        ∃ R' Q', round G (loopPat (stmt 4 Src.policyGated)) (eval G (loopBody (stmt 4 Src.policyGated))) (wiredVal r)
          [("run", .list Q), ("runs", .list R), ("rules", l)] =
          .ok unit [("run", .list Q'), ("runs", .list R'), ("rules", l)] := by
      cases last : beq (optVal R.getLast?) (.ctor "Some" [.str r.1]) with
      | true =>
        cases dup : Q.any (beq r.2.1) with
        | true => left; simp only [G, de, loopPat, loopBody, stmt, Src.policyGated, wiredVal, hr, opt, last, dup]
        | false =>
          right; refine ⟨R, Q ++ [r.2.1], ?_⟩
          simp only [G, de, loopPat, loopBody, stmt, Src.policyGated, wiredVal, hr, opt, last, dup]
      | false =>
        cases old : R.any (beq (.str r.1)) with
        | true => left; simp only [G, de, loopPat, loopBody, stmt, Src.policyGated, wiredVal, hr, opt, last, old]
        | false =>
          right; refine ⟨R ++ [.str r.1], [r.2.1], ?_⟩
          simp only [G, de, loopPat, loopBody, stmt, Src.policyGated, wiredVal, hr, opt, last, old]
    simp only [L, List.map_cons, loop]
    rcases step with k | ⟨R', Q', k⟩
    · left; simp only [k]
    · simp only [k]; exact ih R' Q'

/-! ### Compiling -/

theorem compile_all (Q R l : Val) : (rows : List Row) → Decodes rows → (H : List Val) → (u : BitVec 64) → (h : Hydrators) →
    collect (ctxOf (program W (n+1)) "Policy") (closOf (stmt 9 Src.policyGated)).1
      (eval (ctxOf (program W (n+1)) "Policy") (closOf (stmt 9 Src.policyGated)).2) (rows.map wiredVal)
      (("hydrators", hyd h) :: ("has_experiments", .bool false) :: ("used_facts", word u) :: ("hot_masks", .list H) :: [("run", Q), ("runs", R), ("rules", l)]) =
    .ok (rows.map (Row.val W))
      (("hydrators", hyd (allReads W rows h)) :: ("has_experiments", .bool false) :: ("used_facts", word (usedFacts W rows u)) ::
        ("hot_masks", .list (H ++ rows.map (Row.hot W))) :: [("run", Q), ("runs", R), ("rules", l)])
  | [], _, H, u, h => by simp only [List.map_nil, collect, List.append_nil]; rfl
  | r :: t, D, H, u, h => by
    have hr := asRef_rule (D r (List.mem_cons_self ..))
    have ih := compile_all Q R l t (fun r m => D r (List.mem_cons_of_mem _ m)) (H ++ [Row.hot W r])
      (u ||| (W.compile r.2.1).mask) (h ||| (W.compile r.2.1).requirements)
    have a0 : BitVec.ofNat 64 0 = 0 := rfl
    simp only [Row.hot] at ih
    simp only [List.map_cons, collect, closOf, stmt, nth, Src.policyGated] at ih ⊢
    simp only [de, runs, wiredVal, hr, Compiled.masks, Compiled.guard, word_or] at ih ⊢
    simp only [ih]
    rfl

/-- `|(_, rule, _)| rule`. -/
theorem map_rule {rows : List Row} (D : Decodes rows) (G : Ctx) (s : Env) :
    mapVals (enclose G (.cons (.tup (.cons .wild (.cons (.var "rule") (.cons .wild .nil)))) .nil) (eval G (.var "rule")) s)
      (rows.map wiredVal) = .ok (.list (rows.map (·.2.1))) [] := by
  refine map_rows _ _ _ rows fun r m => ?_
  have hr := asRef_rule (D r m)
  simp only [de, wiredVal, hr]

def keyClos : Rs → Rs
  | .semi (.mcall _ _ _ (.cons (.clos _ b) .nil)) => b
  | _ => .nil
/-- The sort of `Policy::gated`. -/
theorem sort_rows {rows : List Row} (D : Decodes rows) (s : Env) :
    sortByKey (enclose (ctxOf (program W (n+1)) "Policy")
      (.cons (.tup (.cons .wild (.cons (.var "rule") (.cons .wild .nil)))) .nil)
      (eval (ctxOf (program W (n+1)) "Policy") (keyClos (stmt 1 Src.policyGated))) s) (.list (rows.map wiredVal)) =
    .ok (.list ((order rows).map wiredVal)) [] := by
  have K : mapVals (enclose (ctxOf (program W (n+1)) "Policy")
      (.cons (.tup (.cons .wild (.cons (.var "rule") (.cons .wild .nil)))) .nil)
      (eval (ctxOf (program W (n+1)) "Policy") (keyClos (stmt 1 Src.policyGated))) s) (rows.map wiredVal) =
      .ok (.list (rows.map fun r => .ctor "Reverse" [.nat r.key])) [] := by
    refine map_rows _ _ _ rows fun r m => ?_
    obtain ⟨i, a, w, x, k, e, hx, tx, ek, tk, es⟩ := run_key (W := W) (n := n) (D r m)
    simp only [wiredVal, e, ruleVal, Row.key]
    simp only [de, keyClos, stmt, Src.policyGated] at tx tk ⊢
    simp only [de, tx, tk, hx, ek, es]
  simp only [sortByKey, K, Out.bind, keyed_rows, sort_keyed]

/-- `Policy::gated` on named rules without experiments. -/
theorem run_gated {rows : List Row} (D : Decodes rows) :
    call W (n+2) "Policy::gated" [.list (rows.map wiredVal)] = .panic ∨
    call W (n+2) "Policy::gated" [.list (rows.map wiredVal)] =
      .ok (listVal W (order rows) (usedFacts W (order rows) 0) (allReads W (order rows) 0)) [] := by
  have D' : Decodes (order rows) := fun r m => D r (mem_order.1 m)
  have S := sort_rows (W := W) (n := n) D
  simp only [keyClos, stmt, nth, Src.policyGated] at S
  rw [call_eq _ rfl]
  cases v : W.invalid (rows.map (·.2.1)) with
  | some e => left; simp only [de, runs, Src.policyGated, map_rule D, v]
  | none =>
    have C := check_loop (W := W) (n := n) (.list ((order rows).map wiredVal)) (order rows) D' [] []
    simp only [loopPat, loopBody, stmt, nth, Src.policyGated] at C
    rcases C with C | ⟨R, Q, C⟩
    · left; simp only [de, runs, Src.policyGated, map_rule D, v, S, C]
    · right
      have A := compile_all (W := W) (n := n) (.list Q) (.list R) (.list ((order rows).map wiredVal)) (order rows) D' [] 0 0
      simp only [closOf, stmt, nth, Src.policyGated, List.nil_append] at A
      have z' : word 0 = .nat 0 := rfl
      simp only [z'] at A
      simp only [de, runs, Src.policyGated, map_rule D, v, S, C, A]
end
end DecisionProof
