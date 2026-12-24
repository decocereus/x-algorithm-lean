import RankReplyPath

/-!
The order in which the parsed `rank` calls its stages, as one sequence for both of its paths. Every equation comes from the theorems of
`RankReplyPath.lean`. Nothing here runs a text again.
-/
namespace RankOrderProof
open ReplyPathProof
open Bridge (Val FloatModel)
open ScoringInputs (Ans Sent)
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false

/-! ## 1. The sequence -/

/-- The next step gets what this one gave. If this one panics, the next is not called. -/
def followed {β γ : Type} : Ans β → (β → Ans γ) → Ans γ
  | .ok x, f => f x
  | .panic, _ => .panic
  | .stuck w, _ => .stuck w

/-- What `value_model::compute` gives for the arguments that `rank` passes: an output, no output, or a panic. That the evaluator has no answer
is excluded. -/
def ModelGives {α : Type} [Arith α] (O : Outside α) (v : Server α) (q : Call α) (D : Val α) (k : Option (Switches α)) (m : Ans (Option (VmOut α))) : Prop :=
  match m with
  | .ok vm => Computes O v q D (resolved O v q) (wants q k) vm
  | .panic => Breaks O v q D (resolved O v q) (wants q k)
  | .stuck _ => False

/-- **The calls in order:** the value model, demotion, content dedup, the critic, and then `closing`. Each gets the scores of the one before it.
The rows are made of what `closing` gives. -/
def inOrder {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (cs : List (Sent α)) (m : Ans (Option (VmOut α)))
    (closing : List (Option α) → Ans (List α)) : Ans (List (Row α)) :=
  followed m fun vm =>
  followed (demoted O k (before vm cs)) fun a =>
  followed (deduped O k a) fun b =>
  followed (criticised fm O k b) fun c =>
  followed (closing c) fun s => reply vm cs s

/-- Without DPP the scores after the critic are final. A post without one gets 0.0. -/
def plainPath {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (q : Call α) (k : Option (Switches α)) (m : Ans (Option (VmOut α))) : Ans (List (Row α)) :=
  inOrder fm O k q.core.candidates m fun c => .ok (filled fm c)

/-- With DPP it gets the scores after the critic, and its list is final. -/
def dppPath {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (k : Option (Switches α)) (d : DppCfg α)
    (m : Ans (Option (VmOut α))) : Ans (List (Row α)) :=
  inOrder fm O k q.core.candidates m fun c => O.diversify (tuned fm d k q.dpp) (codesOf fm O v.sid (tuned fm d k q.dpp).window) c

/-! ## 2. The switches -/

/-- Demotion does something only with parameters and its switch. -/
def demotes {α : Type} (k : Option (Switches α)) : Bool := k.any fun s => s.demotion
/-- So does content dedup. -/
def dedups {α : Type} (k : Option (Switches α)) : Bool := k.any fun s => s.dedup
/-- The critic needs parameters, a weight that is finite and not zero, a pool, and a score in the list. -/
def criticises {α : Type} (fm : FloatModel α) (k : Option (Switches α)) (l : List (Option α)) : Bool :=
  k.any fun s => fm.finite s.critic && !fm.eq s.critic (fm.lit 0 1) && !(s.critic_top == 0) && !l.isEmpty

theorem demoted_is {α : Type} [Arith α] (O : Outside α) (k : Option (Switches α)) (l : List (Option α)) :
    demoted O k l = if demotes k then O.demote l else .ok l := by cases k <;> rfl
theorem deduped_is {α : Type} [Arith α] (O : Outside α) (k : Option (Switches α)) (l : List (Option α)) :
    deduped O k l = if dedups k then O.dedup l else .ok l := by cases k <;> rfl
theorem criticised_is {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (l : List (Option α)) :
    criticised fm O k l = if criticises fm k l then O.critic l else .ok l := by
  cases k with
  | none => rfl
  | some s =>
    show (if (!fm.finite s.critic || fm.eq s.critic (fm.lit 0 1) || s.critic_top == 0 || l.isEmpty) = true then Ans.ok l else O.critic l) =
      if (fm.finite s.critic && !fm.eq s.critic (fm.lit 0 1) && !(s.critic_top == 0) && !l.isEmpty) = true then O.critic l else Ans.ok l
    cases fm.finite s.critic <;> cases fm.eq s.critic (fm.lit 0 1) <;> cases (s.critic_top == 0) <;> cases l.isEmpty <;> rfl

/-- DPP runs exactly if the server has it and `dpp_enabled` allows it. -/
theorem uses_iff {α : Type} [Arith α] (v : Server α) (q : Call α) (k : Option (Switches α)) :
    usesDpp v q k = true ↔ ∃ d, v.dpp = some d ∧ dppOn k q.core.topic = true := by
  unfold usesDpp
  cases v.dpp <;> simp

/-! ## 3. Both paths are this sequence -/

theorem plain_steps {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (vm : Option (VmOut α)) (cs : List (Sent α)) :
    plain fm O k vm cs = inOrder fm O k cs (.ok vm) fun c => .ok (filled fm c) := by
  unfold plain chain inOrder
  simp only [followed]
  cases demoted O k (before vm cs) with
  | panic => rfl
  | stuck _ => rfl
  | ok a =>
    simp only [followed]
    cases deduped O k a with
    | panic => rfl
    | stuck _ => rfl
    | ok b =>
      simp only [followed]
      cases criticised fm O k b <;> rfl

theorem diverse_steps {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (d : DppCfg α) (sid : Bool) (vm : Option (VmOut α))
    (cs : List (Sent α)) : diverse fm O k d sid vm cs = inOrder fm O k cs (.ok vm) fun c => O.diversify d (codesOf fm O sid d.window) c := by
  unfold diverse chain inOrder
  simp only [followed]
  cases demoted O k (before vm cs) with
  | panic => rfl
  | stuck _ => rfl
  | ok a =>
    simp only [followed]
    cases deduped O k a with
    | panic => rfl
    | stuck _ => rfl
    | ok b =>
      simp only [followed]
      cases criticised fm O k b with
      | panic => rfl
      | stuck _ => rfl
      | ok c =>
        simp only [followed]
        cases O.diversify d (codesOf fm O sid d.window) c <;> rfl

/-- `rank` without DPP, also if the value model panics. -/
theorem plain_order {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) (off : usesDpp v q k = false) :
    rankFn fm O [q.enc, v.enc D] = told (plainPath fm O q k m) := by
  cases m with
  | ok vm => exact (RankReplyPath.rank_source fm O v q D h off a).trans (congrArg told (plain_steps fm O k vm q.core.candidates))
  | panic => exact (RankReplyPath.model_panics (fm := fm) h a).1 off
  | stuck _ => exact False.elim a

/-- `rank` with DPP, also if the value model panics. -/
theorem dpp_order {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) {d : DppCfg α} (hd : v.dpp = some d)
    (on : dppOn k q.core.topic = true) (F : Fits fm q) : rankFn fm O [q.enc, v.enc D] = settled O.dropped (dppPath fm O v q k d m) := by
  cases m with
  | ok vm =>
    exact (RankReplyPath.dpp_source fm O v q D h F a hd on).trans
      (congrArg (settled O.dropped) (diverse_steps fm O k (tuned fm d k q.dpp) v.sid vm q.core.candidates))
  | panic =>
    refine ((RankReplyPath.model_panics (fm := fm) h a).2 d hd on F).trans ?_
    show _ = settled O.dropped .panic
    unfold settled
    cases O.dropped <;> rfl
  | stuck _ => exact False.elim a

/-- The path without DPP does not contain it. -/
theorem plain_same {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (q : Call α) (k : Option (Switches α)) (m : Ans (Option (VmOut α)))
    (other : DppCfg α → List (Val α × Val α) → List (Option α) → Ans (List α)) :
    plainPath fm { O with diversify := other } q k m = plainPath fm O q k m := by cases k <;> rfl

/-- What the value model gives does not depend on DPP either. -/
theorem gives_same {α : Type} [Arith α] {O : Outside α} {v : Server α} {q : Call α} {D : Val α} {k : Option (Switches α)} {m : Ans (Option (VmOut α))}
    (a : ModelGives O v q D k m) (other : DppCfg α → List (Val α × Val α) → List (Option α) → Ans (List α)) :
    ModelGives { O with diversify := other } v q D k m := by cases m <;> exact a

/-! ## 4. Failures -/

theorem told_panics {α : Type} [Arith α] (r : Ans (List (Row α))) : told r = .panic ↔ r = .panic := by cases r <;> simp [told]

theorem settled_returns {α : Type} [Arith α] (z : Bool) (r : Ans (List (Row α))) : settled z r ≠ .panic := by
  cases z <;> cases r <;> simp [settled]

theorem settled_error {α : Type} [Arith α] (z : Bool) (r : Ans (List (Row α))) (e : z = true ∨ r = .panic) :
    settled z r = .ok (.ctor "Err" [.ctor "String" []], [none, none]) := by
  rcases e with rfl | rfl
  · rfl
  · cases z <;> rfl

theorem settled_rows {α : Type} [Arith α] {z : Bool} {r : Ans (List (Row α))} {vs : List (Val α)} {o : List (Option (Val α))}
    (e : settled z r = .ok (.ctor "Ok" vs, o)) : ∃ l, r = .ok l := by
  cases r with
  | ok l => exact ⟨l, rfl⟩
  | panic => cases z <;> simp [settled] at e
  | stuck _ => cases z <;> simp [settled] at e

/-- No rows come out if the closing step never ends. -/
theorem no_rows {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (k : Option (Switches α)) (cs : List (Sent α)) (m : Ans (Option (VmOut α)))
    {closing : List (Option α) → Ans (List α)} (bad : ∀ l, closing l = .panic) (r : List (Row α)) : inOrder fm O k cs m closing ≠ .ok r := by
  unfold inOrder
  cases m with
  | panic => simp [followed]
  | stuck _ => simp [followed]
  | ok vm =>
    simp only [followed]
    cases demoted O k (before vm cs) with
    | panic => simp [followed]
    | stuck _ => simp [followed]
    | ok a =>
      simp only [followed]
      cases deduped O k a with
      | panic => simp [followed]
      | stuck _ => simp [followed]
      | ok b =>
        simp only [followed]
        cases criticised fm O k b with
        | panic => simp [followed]
        | stuck _ => simp [followed]
        | ok c => simp [followed, bad]

end RankOrderProof
