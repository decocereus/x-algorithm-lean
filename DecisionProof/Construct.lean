import DecisionProof.Gated

/-!
# `named_policy`

From the two lists that the level text evaluates to, `named_policy` panics or returns `postPolicyVal` of
two lists of rows that carry the rules in `rank` order.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit decodeRule decodeRow decodeAll)
open Visibility (Hydrators Rule)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- The rows of a compiled list, with the facts and nodes that they use. -/
abbrev compiledVal (W : World) (rows : List Row) : Val :=
  listVal W (order rows) (usedFacts W (order rows) 0) (allReads W (order rows) 0)

section
variable {W : World} {n : Nat}

theorem collect_wired : (rows : List Row) → Decodes rows → (l : Val) →
    collect (ctxOf (program W (n+1)) "Policy") (.cons (.tup (.cons (.var "name") (.cons (.var "rule") .nil))) .nil)
      (eval (ctxOf (program W (n+1)) "Policy") (.tup (.cons (.var "name") (.cons (.var "rule") (.cons (.path "None") .nil)))))
      (rows.map pairVal) [("rules", l)] = .ok (rows.map wiredVal) [("rules", l)]
  | [], _, _ => rfl
  | r :: t, D, l => by
    have hr := asRef_rule (D r (List.mem_cons_self ..))
    have ih := collect_wired t (fun r m => D r (List.mem_cons_of_mem _ m)) l
    simp only [List.map_cons, collect]
    simp only [de, pairVal, wiredVal, hr] at ih ⊢
    simp only [ih]; rfl

theorem run_new {rows : List Row} (D : Decodes rows) :
    call W (n+3) "Policy::new" [.list (rows.map pairVal)] = .panic ∨
    call W (n+3) "Policy::new" [.list (rows.map pairVal)] = .ok (compiledVal W rows) [] := by
  rw [call_eq _ rfl]
  rcases run_gated (W := W) (n := n) D with k | k
  · left; simp only [de, runs, Src.policyNew, collect_wired rows D, k]
  · right; simp only [de, runs, Src.policyNew, collect_wired rows D, k]

/-- The loop of `Policy::user` panics or changes nothing. -/
theorem user_loop (E : Env) : (rows : List Row) → Decodes rows →
    let G := ctxOf (program W (n+1)) "Policy"
    let L := loop (round G (loopPat (stmt 1 Src.policyUser)) (eval G (loopBody (stmt 1 Src.policyUser))))
      (rows.map (Row.val W)) E
    L = .panic ∨ L = .ok unit E
  | [], _ => .inr rfl
  | r :: t, D => by
    intro G L
    have ih := user_loop E t (fun r m => D r (List.mem_cons_of_mem _ m))
    have hr := asRef_rule (D r (List.mem_cons_self ..))
    obtain ⟨i, a, w, x, e, -⟩ := ruleV (D r (List.mem_cons_self ..))
    have ty : typeOf r.2.1 = "Rule" := by rw [e]; simp only [de, ruleVal]
    have pop : ∀ a b, List.drop (E.length + 1 + 1 - E.length) (a :: b :: E : Env) = E := by
      intro a b; rw [show E.length + 1 + 1 - E.length = 2 by omega]; rfl
    simp only [L, List.map_cons, loop]
    cases u : W.userOnly r.2.1 with
    | false =>
      left
      have : round G (loopPat (stmt 1 Src.policyUser)) (eval G (loopBody (stmt 1 Src.policyUser))) (Row.val W r) E = .panic := by
        simp only [G, de, runs, loopPat, loopBody, stmt, Src.policyUser, Row.val, ty, hr, u]
      simp only [this]
    | true =>
      have : round G (loopPat (stmt 1 Src.policyUser)) (eval G (loopBody (stmt 1 Src.policyUser))) (Row.val W r) E = .ok unit E := by
        simp only [G, de, runs, loopPat, loopBody, stmt, Src.policyUser, Row.val, ty, hr, u, pop]
      simp only [this]; exact ih

theorem run_user {rows : List Row} (D : Decodes rows) :
    call W (n+4) "Policy::user" [.list (rows.map pairVal)] = .panic ∨
    call W (n+4) "Policy::user" [.list (rows.map pairVal)] = .ok (compiledVal W rows) [] := by
  have D' : Decodes (order rows) := fun r m => D r (mem_order.1 m)
  rw [call_eq _ rfl]
  rcases run_new (W := W) (n := n) D with k | k
  · left; simp only [de, runs, Src.policyUser, k]
  · have L := user_loop (W := W) (n := n+2) [("policy", compiledVal W rows), ("rules", .list (rows.map pairVal))] (order rows) D'
    simp only [loopPat, loopBody, stmt, nth, Src.policyUser] at L
    rcases L with L | L
    · left; simp only [de, runs, Src.policyUser, k, L]
    · right; simp only [de, runs, Src.policyUser, k, L]

/-! ### `PostPolicy::gated` -/

/-- `|(other, ..)| other == name` over the post rows gives some answer. -/
theorem any_name (s : Env) (nm : String) (hs : assoc "name" s = some (.str nm)) : (rows : List Row) → ∃ b,
    anyVal (enclose (ctxOf (program W (n+1)) "PostPolicy")
      (.cons (.tup (.cons (.var "other") (.cons (.init ".." .wild) .nil))) .nil)
      (eval (ctxOf (program W (n+1)) "PostPolicy") (.bin "==" (.var "other") (.var "name"))) s) (rows.map wiredVal) =
    .ok (.bool b) []
  | [] => ⟨false, rfl⟩
  | r :: t => by
    obtain ⟨b, ih⟩ := any_name s nm hs t
    simp only [List.map_cons, anyVal]
    cases h : r.1 == nm with
    | true => exact ⟨true, by simp only [de, wiredVal, hs, h]⟩
    | false => exact ⟨b, by simp only [de, wiredVal, hs, h, ih]⟩

def findClos : Rs → Rs
  | .ite (.letc _ (.mcall _ _ _ (.cons (.clos _ b) .nil))) _ _ => b
  | _ => .nil
/-- The search for a name in both lists finds one or none. -/
theorem find_name (u : Val) (ps : List Row) : (rows : List Row) →
    let F := findVal (enclose (ctxOf (program W (n+1)) "PostPolicy")
      (.cons (.tup (.cons (.var "name") (.cons .wild .nil))) .nil)
      (eval (ctxOf (program W (n+1)) "PostPolicy") (findClos (stmt 0 Src.postGated)))
      [("post", .list (ps.map wiredVal)), ("user", u)]) (rows.map pairVal)
    F = .ok (.ctor "None" []) [] ∨ ∃ r : Row, F = .ok (.ctor "Some" [pairVal r]) []
  | [] => .inl rfl
  | r :: t => by
    intro F
    have ih := find_name u ps t
    obtain ⟨b, h⟩ := any_name (W := W) (n := n) [("name", .str r.1), ("post", .list (ps.map wiredVal)), ("user", u)] r.1 rfl ps
    simp only [F, List.map_cons, findVal]
    cases b with
    | true =>
      exact .inr ⟨r, by simp only [de, findClos, stmt, Src.postGated, pairVal, h]⟩
    | false =>
      have : enclose (ctxOf (program W (n+1)) "PostPolicy")
        (.cons (.tup (.cons (.var "name") (.cons .wild .nil))) .nil)
        (eval (ctxOf (program W (n+1)) "PostPolicy") (findClos (stmt 0 Src.postGated)))
        [("post", .list (ps.map wiredVal)), ("user", u)] [pairVal r] = .ok (.bool false) [] := by
        simp only [de, findClos, stmt, Src.postGated, pairVal, h]
      simp only [this, Out.bind]; exact ih

/-- `|(_, rule)| rule`. -/
theorem map_pair {rows : List Row} (D : Decodes rows) (G : Ctx) (s : Env) :
    mapVals (enclose G (.cons (.tup (.cons .wild (.cons (.var "rule") .nil))) .nil) (eval G (.var "rule")) s)
      (rows.map pairVal) = .ok (.list (rows.map (·.2.1))) [] := by
  refine map_rows _ _ _ rows fun r m => ?_
  have hr := asRef_rule (D r m)
  simp only [de, pairVal, hr]

theorem run_postGated {us ps : List Row} (Du : Decodes us) (Dp : Decodes ps) :
    call W (n+5) "PostPolicy::gated" [.list (us.map pairVal), .list (ps.map wiredVal)] = .panic ∨
    call W (n+5) "PostPolicy::gated" [.list (us.map pairVal), .list (ps.map wiredVal)] =
      .ok (postPolicyVal W (order us) (order ps) (usedFacts W (order us) 0) (usedFacts W (order ps) 0)
        (allReads W (order us) 0) (allReads W (order ps) 0)) [] := by
  rw [call_eq _ rfl]
  have F := find_name (W := W) (n := n+3) (.list (us.map pairVal)) ps us
  simp only [findClos, stmt, nth, Src.postGated] at F
  rcases F with F | ⟨r, F⟩
  · cases v : W.invalid (us.map (·.2.1) ++ ps.map (·.2.1)) with
    | some e => left; simp only [de, runs, Src.postGated, F, map_pair Du, map_rule Dp, v]
    | none =>
      rcases run_user (W := W) (n := n) Du with k | k
      · left; simp only [de, runs, Src.postGated, F, map_pair Du, map_rule Dp, v, k]
      · rcases run_gated (W := W) (n := n+2) Dp with g | g
        · left; simp only [de, runs, Src.postGated, F, map_pair Du, map_rule Dp, v, k, g]
        · right; simp only [de, runs, Src.postGated, F, map_pair Du, map_rule Dp, v, k, g, word_or, postPolicyVal]
  · left; simp only [de, runs, Src.postGated, F, pairVal]

@[de] theorem asRef_policy (us ps : List Row) (U P : BitVec 64) (hU hP : Hydrators) :
    asRef (postPolicyVal W us ps U P hU hP) = none := rfl

/-! ### `named_policy` -/

/-- What `named_policy` returns if it does not panic. -/
structure Built (W : World) (p : Visibility.PostRules) (v : Val) : Prop where
  rows : ∃ us ps : List Row, Decodes us ∧ Decodes ps ∧
    us.map (·.2.2) = Visibility.rank p.user ∧ ps.map (·.2.2) = Visibility.rank p.post ∧
    v = postPolicyVal W us ps (usedFacts W us 0) (usedFacts W ps 0) (allReads W us 0) (allReads W ps 0)

theorem run_namedPolicy {v : Val} {p : Visibility.PostRules} (h : TimelineProof.decodeRules v = some p) (T : List Val) :
    call W (n+6) "named_policy" [.list T, v] = .panic ∨
    ∃ pol T', call W (n+6) "named_policy" [.list T, v] = .ok pol [.list T'] ∧ Built W p pol := by
  unfold TimelineProof.decodeRules at h
  split at h
  · next us ps =>
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨ru, hu, rp, hp, e⟩ := h
    cases e
    rw [call_eq _ rfl]
    rcases run_named (W := W) (n := n+3) hu T with k | ⟨rows, T1, Du, mu, k⟩
    · left; simp only [de, runs, Src.namedPolicy, k]
    · rcases run_namedRows (W := W) (n := n+3) hp T1 with g | ⟨rows', T2, Dp, mp, g⟩
      · left; simp only [de, runs, Src.namedPolicy, k, g]
      · rcases run_postGated (W := W) (n := n) Du Dp with q | q
        · left; simp only [de, runs, Src.namedPolicy, k, g, q]
        · right
          refine ⟨_, T2, by simp only [de, runs, Src.namedPolicy, k, g, q], ⟨order rows, order rows',
            fun r m => Du r (mem_order.1 m), fun r m => Dp r (mem_order.1 m), ?_, ?_, rfl⟩⟩
          · rw [order_rank, mu]
          · rw [order_rank, mp]
  · cases h
end
end DecisionProof
