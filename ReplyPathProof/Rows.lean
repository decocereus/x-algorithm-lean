import ReplyPathProof.Parts

/-! `ranked_candidates`, for lists of any length. -/
namespace ReplyPathProof
open Bridge (Rs Val FloatModel assoc u64 u32V i64V usz optV boolV)
open ScoringInputs (Ans Fn Req Sent sentV reqV outputV paramsV)
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

/-- One value-model output as the parsed code holds it. -/
def modelV (vm : Option (VmOut α)) : Val α := optV (outputV headsV) vm

/-- The value model has what the row of post `i` needs. -/
def CoversAt (vm : Option (VmOut α)) (i : Nat) : Prop := ∀ v, vm = some v → i < v.weighted.length ∧ ∀ h, v.top_heads = some h → i < h.length

omit [Arith α] in
theorem covers_each {vm : Option (VmOut α)} {n : Nat} : Covers vm n ↔ ∀ i < n, CoversAt vm i := by
  constructor
  · intro h i hi v e; exact ⟨by have := (h v e).1; omega, fun a b => by have := (h v e).2 a b; omega⟩
  · intro h v e
    cases n with
    | zero => simp
    | succ n => exact ⟨(h n (by omega) v e).1, fun a b => (h n (by omega) v e).2 a b⟩

omit [Arith α] in
theorem at_map {β : Type} (f : β → Val α) (l : List β) (i : Nat) : at' (.list (l.map f)) (.int .usize (i : Int)) = match l[i]? with
    | some x => .ok (f x) | none => .panic := by
  simp only [at', List.getElem?_map, Int.toNat_natCast]; cases l[i]? <;> rfl

omit [Arith α] in
theorem numbered_rows {f : ScoringInputs.Fun α} {s : ScoringInputs.Env α} {vm : Option (VmOut α)}
    (good : ∀ i (c : Sent α) (x : α), CoversAt vm i → f [.tup [.int .usize (i : Int), .tup [sentV c, .flt x]]] s = .ok (rowAt' vm i c x).enc s)
    (bad : ∀ i (c : Sent α) (x : α), ¬ CoversAt vm i → f [.tup [.int .usize (i : Int), .tup [sentV c, .flt x]]] s = .panic)
    (cs : List (Sent α)) : ∀ (l : List α) (i : Nat),
    ((∀ j < min cs.length l.length, CoversAt vm (i + j)) → ScoringInputs.mapF f (numbered i (List.zipWith (fun a b => .tup [sentV a, .flt b]) cs l)) s =
      .ok ((rowsFrom vm i cs l).map Row.enc) s) ∧
    ((¬ ∀ j < min cs.length l.length, CoversAt vm (i + j)) → ScoringInputs.mapF f (numbered i (List.zipWith (fun a b => .tup [sentV a, .flt b]) cs l)) s =
      .panic) := by
  induction cs with
  | nil => intro l i; simp [numbered, ScoringInputs.mapF, rowsFrom]
  | cons c cs h =>
    intro l i
    cases l with
    | nil => simp [numbered, ScoringInputs.mapF, rowsFrom]
    | cons x l =>
      obtain ⟨h1, h2⟩ := h l (i + 1)
      have split : (∀ j < min (c :: cs).length (x :: l).length, CoversAt vm (i + j)) ↔
          CoversAt vm i ∧ ∀ j < min cs.length l.length, CoversAt vm (i + 1 + j) := by
        constructor
        · intro a; exact ⟨a 0 (by simp), fun j hj => by have := a (j + 1) (by simp; omega); rwa [show i + (j + 1) = i + 1 + j by omega] at this⟩
        · rintro ⟨a, b⟩ j hj
          cases j with
          | zero => exact a
          | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact b j (by simp at hj; omega)
      rw [split]
      simp only [List.zipWith_cons_cons, List.map_cons, numbered, ScoringInputs.mapF, rowsFrom]
      constructor
      · rintro ⟨a, b⟩
        rw [good i c x a]; simp only [ScoringInputs.Res.bind]; rw [h1 b]
      · intro n
        by_cases a : CoversAt vm i
        · rw [good i c x a]; simp only [ScoringInputs.Res.bind]; rw [h2 fun b => n ⟨a, b⟩]
        · rw [bad i c x a]; rfl

/-- **`ranked_candidates`**: one row for each post that has a score, if the value model is long enough. If not, it panics. -/
theorem rows_run (fm : FloatModel α) (q : Call α) (l : List α) (vm : Option (VmOut α)) :
    (Covers vm (min q.core.candidates.length l.length) → rowsFn fm [q.enc, .list (l.map .flt), modelV vm] =
      .ok (.list ((rowsOf vm q.core.candidates l).map Row.enc), [none, none, none])) ∧
    (¬ Covers vm (min q.core.candidates.length l.length) → rowsFn fm [q.enc, .list (l.map .flt), modelV vm] = .panic) := by
  obtain ⟨⟨id, viewer, f, tp, a, b, cs⟩, mid, comp, dpp⟩ := q
  rw [covers_each]
  have key : ∀ X, ((∀ i < min cs.length l.length, CoversAt vm i) → X = .ok (.list ((rowsOf vm cs l).map Row.enc), [none, none, none])) →
      ((¬ ∀ i < min cs.length l.length, CoversAt vm i) → X = .panic) →
      rowsFn fm [Call.enc ⟨⟨id, viewer, f, tp, a, b, cs⟩, mid, comp, dpp⟩, .list (l.map .flt), modelV vm] = X := by
    intro X yes no
    simp [rowsFn, sir, Src.rankedCandidates, Call.enc, reqV]
    generalize hf : ScoringInputs.enclose _ _ = f
    generalize hs : (_ :: _ : ScoringInputs.Env α) = s
    have good : ∀ i (c : Sent α) (x : α), CoversAt vm i →
        f [.tup [.int .usize (i : Int), .tup [sentV c, .flt x]]] s = .ok (rowAt' vm i c x).enc s := by
      intro i c x h
      subst hf; subst hs
      cases vm with
      | none => simp [ScoringInputs.enclose, sir, sentV, modelV, rowAt', Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV]
      | some v =>
        obtain ⟨h1, h2⟩ := h v rfl
        obtain ⟨⟨we, sc⟩, db, th⟩ := v
        cases th with
        | none => simp [ScoringInputs.enclose, sir, sentV, modelV, rowAt', Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV, outputV, at_map, List.getElem?_eq_getElem h1]
        | some hs => simp [ScoringInputs.enclose, sir, sentV, modelV, rowAt', Row.enc, u64, OutcomeProof.u64, OutcomeProof.optV, outputV, at_map, List.getElem?_eq_getElem h1,
            List.getElem?_eq_getElem (h2 hs rfl), headsV, headV]
    have bad : ∀ i (c : Sent α) (x : α), ¬ CoversAt vm i → f [.tup [.int .usize (i : Int), .tup [sentV c, .flt x]]] s = .panic := by
      intro i c x h
      subst hf; subst hs
      cases vm with
      | none => exact absurd (fun v e => by cases e) h
      | some v =>
        obtain ⟨⟨we, sc⟩, db, th⟩ := v
        by_cases h1 : i < we.length
        · cases th with
          | none => exact absurd (fun w e => by cases e; exact ⟨h1, fun a b => by cases b⟩) h
          | some hs =>
            have h2 : ¬ i < hs.length := fun h2 => h fun w e => by cases e; exact ⟨h1, fun a b => by cases b; exact h2⟩
            simp [ScoringInputs.enclose, sir, sentV, modelV, outputV, at_map, List.getElem?_eq_getElem h1, List.getElem?_eq_none (Nat.le_of_not_lt h2)]
        · simp [ScoringInputs.enclose, sir, sentV, modelV, outputV, at_map, List.getElem?_eq_none (Nat.le_of_not_lt h1)]
    have go := numbered_rows good bad cs l 0
    simp only [Nat.zero_add] at go
    by_cases h : ∀ i < min cs.length l.length, CoversAt vm i
    · rw [yes h, go.1 h]; subst hs; simp [sir, rowsOf]
    · rw [no h, go.2 h]; simp [sir]
  exact ⟨fun h => key _ (fun _ => rfl) fun n => absurd h n, fun h => key _ (fun n => absurd n h) fun _ => rfl⟩

def covers (vm : Option (VmOut α)) (n : Nat) : Bool := match vm with
  | none => true
  | some v => decide (n ≤ v.weighted.length) && match v.top_heads with | none => true | some h => decide (n ≤ h.length)
omit [Arith α] in
theorem covers_iff (vm : Option (VmOut α)) (n : Nat) : covers vm n = true ↔ Covers vm n := by
  cases vm with
  | none => simp [covers, Covers]
  | some v => cases h : v.top_heads <;> simp [covers, Covers, h]
instance (vm : Option (VmOut α)) (n : Nat) : Decidable (Covers vm n) := decidable_of_iff _ (covers_iff vm n)

/-- The rows, or a panic. -/
def reply (vm : Option (VmOut α)) (cs : List (Sent α)) (l : List α) : Ans (List (Row α)) :=
  if Covers vm (min cs.length l.length) then .ok (rowsOf vm cs l) else .panic

theorem reply_run (fm : FloatModel α) (q : Call α) (l : List α) (vm : Option (VmOut α)) : rowsFn fm [q.enc, .list (l.map .flt), modelV vm] =
    match reply vm q.core.candidates l with
    | .ok r => .ok (.list (r.map Row.enc), [none, none, none]) | .panic => .panic | .stuck w => .stuck w := by
  unfold reply
  by_cases h : Covers vm (min q.core.candidates.length l.length)
  · rw [(rows_run fm q l vm).1 h, ite_eq_left h]
  · rw [(rows_run fm q l vm).2 h, ite_eq_right h]

end ReplyPathProof
