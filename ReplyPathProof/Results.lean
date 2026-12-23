import ReplyPathProof.Dpp

/-! What `rank` answers, in terms of the posts of the request. -/
namespace ReplyPathProof
open Bridge (Rs Val FloatModel assoc u64 u32V i64V usz optV boolV)
open ScoringInputs (Ans Fn Req Sent sentV reqV outputV paramsV)
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α]

/-! ## 1. Rows -/

theorem rows_from (vm : Option (VmOut α)) (cs : List (Sent α)) : ∀ (l : List α) (n i : Nat),
    (rowsFrom vm n cs l)[i]? = match cs[i]?, l[i]? with | some c, some s => some (rowAt' vm (n + i) c s) | _, _ => none := by
  induction cs with
  | nil => intro l n i; simp [rowsFrom]
  | cons c cs h =>
    intro l n i
    cases l with
    | nil => simp only [rowsFrom, List.getElem?_nil]; cases (c :: cs)[i]? <;> rfl
    | cons s l => cases i with
      | zero => simp [rowsFrom]
      | succ i => simp only [rowsFrom, List.getElem?_cons_succ]; rw [h l (n + 1) i, show n + 1 + i = n + (i + 1) by omega]

/-- **Row `i` is about post `i`**: its id, the score with index `i`, and the value model's number and heads with index `i`. There is no row
without a post or without a score. -/
theorem row_at (vm : Option (VmOut α)) (cs : List (Sent α)) (l : List α) (i : Nat) :
    (rowsOf vm cs l)[i]? = match cs[i]?, l[i]? with | some c, some s => some (rowAt' vm i c s) | _, _ => none := by
  unfold rowsOf; rw [rows_from, Nat.zero_add]

theorem rows_length (vm : Option (VmOut α)) (cs : List (Sent α)) (l : List α) : (rowsOf vm cs l).length = min cs.length l.length := by
  have go : ∀ (l : List α) n, (rowsFrom vm n cs l).length = min cs.length l.length := by
    induction cs with
    | nil => intro l n; simp [rowsFrom]
    | cons c cs h => intro l n; cases l with
      | nil => simp [rowsFrom]
      | cons s l => simp only [rowsFrom, List.length_cons, h]; omega
  exact go l 0

/-- The ids are those of the first posts, in order. -/
theorem rows_ids (vm : Option (VmOut α)) (cs : List (Sent α)) (l : List α) :
    (rowsOf vm cs l).map (·.id) = (cs.map (·.2.tweet_id)).take l.length := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, row_at, List.getElem?_take, List.getElem?_map]
  by_cases h : i < l.length
  · rw [ite_eq_left h, List.getElem?_eq_getElem h]; cases cs[i]? <;> rfl
  · rw [ite_eq_right h, List.getElem?_eq_none (Nat.le_of_not_lt h)]; cases cs[i]? <;> rfl

/-- One row for each post, in the same order. -/
def OneEach (cs : List (Sent α)) (r : List (Row α)) : Prop := r.length = cs.length ∧ r.map (·.id) = cs.map (·.2.tweet_id)

theorem one_each (vm : Option (VmOut α)) (cs : List (Sent α)) (l : List α) : OneEach cs (rowsOf vm cs l) ↔ cs.length ≤ l.length := by
  constructor
  · intro h; have := h.1; rw [rows_length] at this; omega
  · intro h
    refine ⟨by rw [rows_length]; omega, ?_⟩
    rw [rows_ids, List.take_of_length_le (by simpa using h)]

/-- With enough scores an id has as many rows as the request has posts with it. So it has one row only if no id repeats. -/
theorem rows_count (vm : Option (VmOut α)) (cs : List (Sent α)) (l : List α) (h : cs.length ≤ l.length) :
    (∀ id, ((rowsOf vm cs l).map (·.id)).count id = (cs.map (·.2.tweet_id)).count id) ∧
      (((rowsOf vm cs l).map (·.id)).Nodup ↔ (cs.map (·.2.tweet_id)).Nodup) := by
  rw [((one_each vm cs l).mpr h).2]; exact ⟨fun _ => rfl, Iff.rfl⟩

/-! ## 2. The stages after the value model -/

/-- The stages write into a slice. So Rust gives them no way to change its length. -/
structure Keeps (O : Outside α) : Prop where
  demote : ∀ l l', O.demote l = .ok l' → l'.length = l.length
  dedup : ∀ l l', O.dedup l = .ok l' → l'.length = l.length
  critic : ∀ l l', O.critic l = .ok l' → l'.length = l.length

theorem chain_length {fm : FloatModel α} {O : Outside α} (K : Keeps O) {k : Option (Switches α)} {l l' : List (Option α)} (h : chain fm O k l = .ok l') :
    l'.length = l.length := by
  have a : ∀ l l', demoted O k l = .ok l' → l'.length = l.length := by
    intro l l' h; unfold demoted at h
    split at h
    · split at h
      · exact K.demote _ _ h
      · cases h; rfl
    · cases h; rfl
  have b : ∀ l l', deduped O k l = .ok l' → l'.length = l.length := by
    intro l l' h; unfold deduped at h
    split at h
    · split at h
      · exact K.dedup _ _ h
      · cases h; rfl
    · cases h; rfl
  have c : ∀ l l', criticised fm O k l = .ok l' → l'.length = l.length := by
    intro l l' h; unfold criticised at h
    split at h
    · split at h
      · cases h; rfl
      · exact K.critic _ _ h
    · cases h; rfl
  unfold chain at h
  split at h
  · next l1 e1 =>
    split at h
    · next l2 e2 => rw [c _ _ h, b _ _ e2, a _ _ e1]
    · next e => exact absurd h (e l')
  · next e => exact absurd h (e l')

/-- Without parameters no stage changes anything. -/
theorem chain_none (fm : FloatModel α) (O : Outside α) (l : List (Option α)) : chain fm O none l = .ok l := rfl

/-- The switches that leave the scores alone. The critic needs only one of its four. -/
structure Quiet (fm : FloatModel α) (k : Switches α) : Prop where
  demotion : k.demotion = false
  dedup : k.dedup = false
  critic : fm.finite k.critic = false ∨ fm.eq k.critic (fm.lit 0 1) = true ∨ k.critic_top = 0

theorem chain_quiet {fm : FloatModel α} {O : Outside α} {k : Switches α} (h : Quiet fm k) (l : List (Option α)) : chain fm O (some k) l = .ok l := by
  have c : (!fm.finite k.critic || fm.eq k.critic (fm.lit 0 1) || k.critic_top == 0 || l.isEmpty) = true := by
    rcases h.critic with h | h | h <;> simp [h]
  simp [chain, demoted, deduped, criticised, h.demotion, h.dedup, c]

/-- With only content dedup on, as published, the stages are content dedup. -/
theorem chain_dedup {fm : FloatModel α} {O : Outside α} {k : Switches α} (a : k.demotion = false) (b : k.dedup = true)
    (h : fm.finite k.critic = false ∨ fm.eq k.critic (fm.lit 0 1) = true ∨ k.critic_top = 0) (l : List (Option α)) : chain fm O (some k) l = O.dedup l := by
  have c : ∀ l : List (Option α), (!fm.finite k.critic || fm.eq k.critic (fm.lit 0 1) || k.critic_top == 0 || l.isEmpty) = true := by
    intro l; rcases h with h | h | h <;> simp [h]
  simp only [chain, demoted, deduped, criticised, a, b, c, ite_true, Bool.false_eq_true, ite_false]
  cases O.dedup l <;> rfl

/-! ## 3. The value model -/

/-- The value model has one number for each post, and one list of heads if it has any. -/
structure Even (vm : Option (VmOut α)) (n : Nat) : Prop where
  scores : ∀ v, vm = some v → v.scores.length = n
  weighted : ∀ v, vm = some v → v.weighted.length = n
  heads : ∀ v h, vm = some v → v.top_heads = some h → h.length = n

theorem Even.covers {vm : Option (VmOut α)} {n : Nat} (h : Even vm n) : Covers vm n :=
  fun v e => ⟨by rw [h.weighted v e]; exact Nat.le_refl _, fun a b => by rw [h.heads v a e b]; exact Nat.le_refl _⟩

theorem Even.none (n : Nat) : Even (none : Option (VmOut α)) n := ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ e => (by cases e)⟩

theorem before_length {vm : Option (VmOut α)} {cs : List (Sent α)} (h : Even vm cs.length) : (before vm cs).length = cs.length := by
  cases vm with
  | none => simp [before]
  | some v => simp [before, h.scores v rfl]

/-- **Without DPP there is one row for each post**, if the stages end. -/
theorem plain_each {fm : FloatModel α} {O : Outside α} (K : Keeps O) {k : Option (Switches α)} {vm : Option (VmOut α)} {cs : List (Sent α)} (E : Even vm cs.length)
    {l : List (Option α)} (h : chain fm O k (before vm cs) = .ok l) :
    l.length = cs.length ∧ plain fm O k vm cs = .ok (rowsOf vm cs (filled fm l)) ∧ OneEach cs (rowsOf vm cs (filled fm l)) := by
  have n : l.length = cs.length := (chain_length K h).trans (before_length E)
  have f : (filled fm l).length = cs.length := by simp [filled, n]
  refine ⟨n, ?_, (one_each _ _ _).mpr (by omega)⟩
  unfold plain; rw [h]
  simp only [reply, f, Nat.min_self, E.covers, ite_true]

end ReplyPathProof
