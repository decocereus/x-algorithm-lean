import DecisionProof.Round

/-!
# `fold_from`

`run_foldFrom`: on rules that decode, the parsed `fold_from` ends in a state that reads as
`Visibility.foldRules`.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit plainCtor decodeRule decodeAction decodeCond)
open Visibility (Hydrators Truth Folded Rule foldRules)
set_option autoImplicit false

/-- `step` on a drop, in the terms of the engine. -/
theorem step_drop_state {s : Folded} {media : Option Val} (V : StateV s media none) (c : Visibility.Ctx) {r : Rule}
    {i nm : String} {x : Visibility.DropAs} (hx : r.action = .drop x)
    (hi : plainCtor TimelineProof.ruleIds (.ctor i []) = some r.id) (t : Truth) :
    let s' := s.step c r t
    StateV s' media (if t.resolves then
      some (.ctor "Verdict::Withheld" [decidedVal (.ctor "Withholding::Drop" [reasonVal x]) i nm]) else none) ∧
    s'.onWithholding = dropped t s.onWithholding ∧ s'.onMedia = s.onMedia ∧ s'.onEngagement = s.onEngagement := by
  have e : readWithheld (.ctor "Verdict::Withheld" [decidedVal (.ctor "Withholding::Drop" [reasonVal x]) i nm]) =
      some (.Withheld ⟨.drop x, r.id⟩) := by
    simp only [readWithheld, readDecided, readWithholding, read_reason, hi, Option.map_some]
  have t0 : s.terminal = none := by have := V.term; simpa using this.symm
  obtain ⟨i', a', c', ac⟩ := r
  subst hx
  rcases t with _ | _ | ⟨_ | _, f⟩ <;>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [Folded.step, Folded.apply, Folded.admits, Folded.suppresses, Folded.admit, Visibility.Action.kind,
      Visibility.Action.complete, Visibility.ActionKind.bucket, Truth.resolves, dropped, V.label, V.engagement, V.media,
      t0, e]

/-- `step` on a blur, in the terms of the engine. -/
theorem step_blur_state {s : Folded} {media : Option Val} (V : StateV s media none) (c : Visibility.Ctx) {r : Rule}
    {i nm d : String} {x : Visibility.BlurReason} (hx : r.action = .media (.blur x false))
    (hd : assoc d TimelineProof.blurReasons = some x)
    (hi : plainCtor TimelineProof.ruleIds (.ctor i []) = some r.id) (t : Truth) :
    let s' := s.step c r t
    StateV s' (if t.resolves && media.isNone then some (decidedVal (restrictionVal d) i nm) else media) none ∧
    s'.onWithholding = s.onWithholding ∧ s'.onMedia = blurred t media s.onMedia ∧
    s'.onEngagement = s.onEngagement := by
  have e : readDecided readBlur (decidedVal (restrictionVal d) i nm) = some ⟨.blur x false, r.id⟩ := by
    simp only [readDecided, readBlur, hd, hi, Option.map_some]
  have t0 : s.terminal = none := by have := V.term; simpa using this.symm
  have m := V.isSome
  have M := V.media
  obtain ⟨i', a', c', ac⟩ := r
  subst hx
  cases media with
  | none =>
    have m0 : s.media = none := by simpa using m.symm
    rcases t with _ | _ | ⟨_ | _, f⟩ <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [Folded.step, Folded.apply, Folded.admits, Folded.suppresses, Folded.admit, Visibility.Action.kind,
        Visibility.Action.complete, Visibility.ActionKind.bucket, Truth.resolves, blurred, V.label, V.engagement, m0,
        t0, e]
  | some v =>
    have m1 : s.media.isSome = true := by simpa using m.symm
    rcases t with _ | _ | ⟨_ | _, f⟩ <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [Folded.step, Folded.admits, Folded.suppresses, Visibility.Action.kind, Truth.resolves, blurred, V.label,
        V.engagement, m1, t0] <;> simpa using M

theorem pop_pop {α} {m n : Nat} (h : m ≤ n) (r : Res α) : Res.pop m (Res.pop n r) = Res.pop m r := by
  cases r <;> simp only [Res.pop, List.drop_drop, List.length_drop] <;> congr 2 <;> omega

/-- `Goes r s`: the round is over, and the variables are `s`. -/
def Goes (r : Res Val) (s : Env) : Prop := r = .ok unit s ∨ r = .next s

/-- The pattern of the loop. -/
def foldPat : Rs := match Src.foldFrom with
  | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons (.forE p _ _) _))))))) => p
  | _ => .nil

section
variable {W : World} {n : Nat} {q : Req} {b : Bool} {c : Visibility.Ctx} {facts used : BitVec 64} {h : Hydrators}
  {rows masks : List Val}

/-- The variables of the loop, in state `s`. -/
abbrev loopEnv (q : Req) (b : Bool) (f : Hydrators) (rows masks : List Val) (used : BitVec 64) (h : Hydrators)
    (facts : BitVec 64) (s : Folded) (media term : Option Val) : Env :=
  foldEnv q b f (policyVal rows masks used h) facts (stateVal s media term)
/-- One round, on row `j`. -/
abbrev foldRound (W : World) (n : Nat) (j : Nat) (k : Compiled) (s : Env) : Res Val :=
  round (ctxOf (program W (n+3)) "") foldPat (eval (ctxOf (program W (n+3)) "") (.blk foldBody))
    (.tup [.nat j, k.masks]) s

theorem round_eq (j : Nat) (k : Compiled) (s : Env) (hs : s.length = 9) : foldRound W n j k s =
    Res.pop 9 (stmts (ctxOf (program W (n+3)) "") foldBody
      ([("expected", word k.expected), ("mask", word k.mask), ("index", .nat j)] ++ s)) := by
  unfold foldRound
  simp only [de, foldPat, Src.foldFrom, Compiled.masks, hs]
  exact pop_pop (by omega) _

/-- After a terminal verdict the loop stops. -/
theorem round_done (j : Nat) (k : Compiled) (s : Folded) (media : Option Val) (t : Val) :
    foldRound W n j k (loopEnv q b c.failed rows masks used h facts s media (some t)) =
      .brk (loopEnv q b c.failed rows masks used h facts s media (some t)) := by
  rw [round_eq _ _ _ rfl]
  simp only [de, foldBody, Src.foldFrom, loopEnv, foldEnv]

theorem round_step {j : Nat} {nm : String} {v : Val} {r : Rule} {s : Folded} {media : Option Val}
    (hrow : rows[j]? = some (rowVal nm v (W.compile v))) (hd : decodeRule v = some r)
    (G : GuardOK W q b c facts v r)
    (E : call W (n+3) "observed::evaluate_rule" [v, q.ctx b c.failed] = .ok (truthVal (r.truth c)) [])
    (V : StateV s media none) :
    ∃ media' term', StateV (s.step c r (r.truth c)) media' term' ∧
      Goes (foldRound W n j (W.compile v) (loopEnv q b c.failed rows masks used h facts s media none))
        (loopEnv q b c.failed rows masks used h facts (s.step c r (r.truth c)) media' term') := by
  rw [round_eq _ _ _ rfl, fold_split]
  have tail_ne : after 6 foldBody ≠ .nil := by simp [after, foldBody, Src.foldFrom]
  obtain ⟨i, a, w, x, rfl, hi, ha, hw, hx⟩ := ruleV hd
  have exact_yes : ∀ sup, skips W (W.compile (ruleVal i a w x)) q b facts c.failed sup = false →
      (W.compile (ruleVal i a w x)).exact = true →
      (c.failed = 0 ∨ c.failed &&& (W.compile (ruleVal i a w x)).requirements = 0) → r.truth c = .yes := by
    intro sup k e z
    rw [G.requirements] at z
    have z' : c.failed &&& r.requirements = 0 := by
      rcases z with z | z
      · rw [z]; simp
      · exact z
    have bl : (W.compile (ruleVal i a w x)).blocks W q b facts = false := by
      unfold skips at k
      split at k
      · exact (Bool.or_eq_false_iff.1 k).1
      · simpa [G.requirements, z'] using k
    rw [Visibility.truth_settled z', G.exact z' e bl]; rfl
  have K := G.kind
  cases A : r.action with
  | drop d =>
    rw [A] at hx K
    cases actionV hx with
    | @drop dn _ hdn =>
    rw [guard_drop W n q b media hrow K tail_ne]
    cases sk : skips W (W.compile (ruleVal i a w _)) q b facts c.failed false with
    | true =>
      rw [skip_step G s (by rw [A]; rfl) sk]
      exact ⟨media, none, V, .inr (by simp only [ite_true])⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [tail_split, truth_phase W n q b rfl E (exact_yes _ sk)]
      obtain ⟨V', e1, e2, e3⟩ := step_drop_state V c A hi (nm := nm) (r.truth c)
      refine ⟨_, _, V', ?_⟩
      simp only [loopEnv, stateVal, e1, e2, e3]
      exact tail_drop W n q b media K hdn
  | media m =>
    rw [A] at hx K
    cases actionV hx with
    | @blur dn y hdn =>
    rw [guard_blur W n q b media hrow K tail_ne]
    cases sk : skips W (W.compile (ruleVal i a w _)) q b facts c.failed media.isSome with
    | true =>
      rw [skip_step G s (by rw [A, V.isSome]; rfl) sk]
      exact ⟨media, none, V, .inr (by simp only [ite_true])⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [tail_split, truth_phase W n q b rfl E (exact_yes _ sk)]
      obtain ⟨V', e1, e2, e3⟩ := step_blur_state V c A hdn hi (nm := nm) (r.truth c)
      refine ⟨_, _, V', ?_⟩
      simp only [loopEnv, stateVal, e1, e2, e3]
      exact tail_blur W n q b media K
  | _ => rw [A] at hx; cases actionV hx

/-! ### The loop -/

/-- A rule in a policy: its metric name, its value and what the value reads as. -/
abbrev Row := String × Val × Rule
def Row.val (W : World) (r : Row) : Val := rowVal r.1 r.2.1 (W.compile r.2.1)
def Row.hot (W : World) (r : Row) : Val := (W.compile r.2.1).masks

/-- What the engine needs of a rule to fold it as the model does. -/
structure RowOK (W : World) (k : Nat) (q : Req) (b : Bool) (c : Visibility.Ctx) (facts : BitVec 64) (r : Row) : Prop where
  decodes : decodeRule r.2.1 = some r.2.2
  guard : GuardOK W q b c facts r.2.1 r.2.2
  truth : call W k "observed::evaluate_rule" [r.2.1, q.ctx b c.failed] = .ok (truthVal (r.2.2.truth c)) []

theorem fold_loop : (rs : List Row) → (j : Nat) → rows.drop j = rs.map (Row.val W) →
    (∀ r ∈ rs, RowOK W (n+3) q b c facts r) → (s : Folded) → (media term : Option Val) → StateV s media term →
    ∃ media' term', StateV (foldRules c (rs.map (·.2.2)) s) media' term' ∧
      loop (round (ctxOf (program W (n+3)) "") foldPat (eval (ctxOf (program W (n+3)) "") (.blk foldBody)))
        (enumFrom j (rs.map (Row.hot W))) (loopEnv q b c.failed rows masks used h facts s media term) =
      .ok unit (loopEnv q b c.failed rows masks used h facts (foldRules c (rs.map (·.2.2)) s) media' term')
  | [], _, _, _, s, media, term, V => ⟨media, term, V, rfl⟩
  | r :: rs, j, hj, H, s, media, term, V => by
    have R := H r (List.mem_cons_self ..)
    simp only [List.map_cons, enumFrom, loop]
    cases term with
    | some t =>
      have ts : s.terminal.isSome := by have := congrArg Option.isSome V.term; simpa using this.symm
      rw [Visibility.fold_done ts]
      refine ⟨media, some t, V, ?_⟩
      have D := round_done (W := W) (n := n) (q := q) (b := b) (c := c) (facts := facts) (used := used) (h := h)
        (rows := rows) (masks := masks) j (W.compile r.2.1) s media t
      unfold foldRound at D
      simp only [Row.hot, D]
    | none =>
      have t0 : s.terminal = none := by have := V.term; simpa using this.symm
      have at_ : rows[j]? = some (rowVal r.1 r.2.1 (W.compile r.2.1)) := by
        have := congrArg (·[0]?) hj; simpa [Row.val] using this
      have next_ : rows.drop (j+1) = rs.map (Row.val W) := by
        rw [← List.drop_drop, hj]; rfl
      obtain ⟨m', t', V', go⟩ := round_step (n := n) (masks := masks) (used := used) (h := h) at_ R.decodes R.guard R.truth V
      rw [Visibility.fold_cons t0]
      obtain ⟨m'', t'', V'', e⟩ := fold_loop rs (j+1) next_ (fun r m => H r (List.mem_cons_of_mem _ m)) _ m' t' V'
      refine ⟨m'', t'', V'', ?_⟩
      unfold foldRound at go
      rcases go with go | go <;> simp only [Row.hot, go] <;> exact e
end
end DecisionProof
