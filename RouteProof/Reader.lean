import Activation

/-!
`enable` methods on one query.

`Activation.enabled` asks an oracle at every place of the text, so two reads of the same field may get two answers.
That is enough to say what the published defaults decide. It is not enough to compare two components: the oracle may
tell `ThunderSource` that `has_cached_posts` is false and tell `CachedPostsSource` that it is true
(`RetrievalRoutes.one_query_is_needed`).

Here the oracle answers from a `Store`. Every read of `query.f` gives the value of the field `f`, and every read of
`query.params.get(P)` the value of the switch `P`, in every component, helper and query method. All other
expressions, such as deciders, `is_prod()`, `matches!` and lengths, still get any answer at each place. No published
default is used, so a theorem about all stores covers every configuration and every override.

The evaluator and the texts are those of `Activation.lean`. New are `ask`, which says what the evaluator reads at a
place, and `possAt`, which is `Activation.poss` with an answer known at some places.
-/
namespace RouteProof
open Bridge (Rs)
open Activation

/-! ## One query -/

/-- What a query holds. The values are those of `Activation.V`. -/
structure Store where
  field : String → V
  switch : String → V

/-- What the evaluator asks the oracle for. -/
inductive Ask
  | field (f : String)
  | switch (p : String)
  /-- Something else, at the place `π`. -/
  | other (π : List Nat)
  deriving DecidableEq

/-- The published program without defaults: the oracle also answers the reads of switches. -/
def program : Ctx := { ctx with defaults := fun _ => none }

/-- What `eval` reads at the place `π`, given from the outside in. It takes the same steps as `eval`. `who` is the
variable that holds the query: `query` in `enable` and in helpers, `self` in methods of the query. A place inside a
closure, or after the variable was bound again, is `other`, which allows more. `asks` fills in which place it is. -/
def ask : Nat → String → String → List Nat → Rs → Ask
  | 0, _, _, _, _ => .other []
  | n+1, φ, who, π, e =>
    match view program.defaults e, π with
    | .and a _, 0 :: π | .or a _, 0 :: π | .not a, 0 :: π | .ite a _ _, 0 :: π | .same a, 0 :: π | .ret a, 0 :: π
    | .letS _ a _, 0 :: π | .seq a _, 0 :: π | .via _ a, 0 :: π | .filter a _ _, 0 :: π | .call _ a, 0 :: π
    | .method a _, 0 :: π => ask n φ who π a
    | .and _ b, 1 :: π | .or _ b, 1 :: π | .ite _ b _, 1 :: π | .ite _ _ b, 2 :: π | .seq _ b, 1 :: π => ask n φ who π b
    | .letS x _ b, 1 :: π | .touch x _ b, 1 :: π => if x = who then .other [] else ask n φ who π b
    | .call f _, 1 :: π => match program.helper φ f with
      | some (ψ, b) => ask n ψ "query" π b
      | none => .other []
    | .method _ m, 1 :: π => match program.method m with
      | some b => ask n "query" "self" π b
      | none => .other []
    | .via _ _, [] => match e with
      | .mcall (.field (.var x) "params") "get" .nil (.cons (.path p) .nil) => if x = who then .switch p else .other []
      | _ => .other []
    | .free, [] => match e with
      | .field (.var x) f => if x = who then .field f else .other []
      | _ => .other []
    | _, _ => .other []

/-- What the `enable` of `c` reads at `π`, which `eval` builds from the inside out. -/
def asks (c : Component) (π : List Nat) : Ask :=
  match ask depth c.file "query" π.reverse (bodyOf c.enable) with
  | .other _ => .other π
  | a => a

/-- The oracle for `c` on the query `s`. -/
def Store.oracle (s : Store) (other : List Nat → V) (c : Component) (π : List Nat) : V :=
  match asks c π with
  | .field f => s.field f
  | .switch p => s.switch p
  | .other π => other π

/-- **What the text of `enable` returns on the query `s`.** `other` answers everything that is not a field or a
switch of the query. `none` means that the text leaves the fragment. -/
def Store.enabled (s : Store) (other : List Nat → V) (c : Component) : Option Bool :=
  Activation.enabled program (s.oracle other c) c

/-! ## Everything that is read -/

/-- The places at which `eval` may ask the oracle. A place is left out only if the value there is known without it:
a bound variable, `query.params`, or a helper that got the query. `reads_all` says that nothing else matters. -/
def places (C : Ctx) : Nat → String → List Nat → AEnv → Rs → List (List Nat)
  | 0, _, _, _, _ => []
  | n+1, φ, π, σ, e =>
    match view C.defaults e with
    | .known _ | .stuck => []
    | .var x => if findA x σ = .top then [π] else []
    | .and a b | .or a b | .seq a b => places C n φ (0 :: π) σ a ++ places C n φ (1 :: π) σ b
    | .not a | .same a | .ret a => places C n φ (0 :: π) σ a
    | .ite c t f => places C n φ (0 :: π) σ c ++ places C n φ (1 :: π) σ t ++ places C n φ (2 :: π) σ f
    | .letS x a r => places C n φ (0 :: π) σ a ++ places C n φ (1 :: π) ((x, (poss C n φ σ a).val) :: σ) r
    | .touch x _ r => π :: places C n φ (1 :: π) ((x, .top) :: σ) r
    | .via f a => places C n φ (0 :: π) σ a ++ (match (poss C n φ σ a).val with
        | .one v => if (f v).isSome then [] else [π]
        | _ => [π])
    | .filter a x b => π :: (2 :: π) :: places C n φ (0 :: π) σ a ++ places C n φ (1 :: π) ((x, .top) :: σ) b
    | .call f a => places C n φ (0 :: π) σ a ++ (match C.helper φ f with
        | none => [π]
        | some (ψ, b) => (if (poss C n φ σ a).val = .one .query then [] else [π]) ++
            places C n ψ (1 :: π) [("query", .one .query)] b)
    | .method a m => places C n φ (0 :: π) σ a ++ (match C.method m with
        | none => [π]
        | some b => (if (poss C n φ σ a).val = .one .query then [] else [π]) ++
            places C n "query" (1 :: π) [("self", .one .query)] b)
    | .free => [π]

theorem O.bind_congr {a b : O} {f g : V → O} (h : a = b) (k : ∀ v, b = .val v → f v = g v) : a.bind f = b.bind g := by
  subst h
  cases a with
  | val v => exact k v rfl
  | _ => rfl

/-- `eval` gives the same for two oracles that agree on `places`. -/
theorem places_all (C : Ctx) {ρ ρ' : List Nat → V} : ∀ (n : Nat) (φ : String) (π : List Nat) (s : AEnv) (σ : Env) (e : Rs),
    Covers s σ → (∀ p ∈ places C n φ π s e, ρ p = ρ' p) → eval C ρ n φ π σ e = eval C ρ' n φ π σ e := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro φ π s σ e hs
    -- What the abstract reading knows about the value of a part.
    have knows : ∀ {π' a v}, eval C ρ' n φ π' σ a = .val v → (poss C n φ s a).val.has v := fun {π' a v} h => by
      have := poss_sound C ρ' n φ π' s σ a hs
      rwa [h] at this
    have one : ∀ {π' a v w}, eval C ρ' n φ π' σ a = .val v → (poss C n φ s a).val = .one w → v = w := fun h k => by
      have := knows h
      rwa [k] at this
    simp only [places, eval]
    cases view C.defaults e with
    | known v | stuck => intro _; rfl
    | var x =>
      intro h
      cases f : Activation.find x σ with
      | some v => simp only [f]; rfl
      | none =>
        -- An unbound variable is unknown to both.
        have top : findA x s = .top := by
          clear ih knows one h
          induction s generalizing σ with
          | nil => rfl
          | cons p s ih =>
            match σ, hs with
            | (y, v) :: t, ⟨hy, _, ht⟩ =>
              simp only [Activation.find] at f
              simp only [findA, hy]
              split at f
              · cases f
              · rename_i n; rw [ite_eq_right n]; exact ih t ht f
        simp only [top, ite_true, List.mem_singleton, forall_eq] at h
        simp only [f, Option.getD_none, h]
    | and a b | or a b | seq a b =>
      intro h
      simp only [List.mem_append] at h
      refine O.bind_congr (ih φ _ s σ a hs fun p m => h p (.inl m)) fun v _ => ?_
      try rw [ih φ _ s σ b hs fun p m => h p (.inr m)]
    | not a | same a | ret a =>
      intro h
      try exact O.bind_congr (ih φ _ s σ a hs h) fun _ _ => rfl
      try exact ih φ _ s σ a hs h
    | ite c t f =>
      intro h
      simp only [List.mem_append] at h
      refine O.bind_congr (ih φ _ s σ c hs fun p m => h p (.inl (.inl m))) fun v _ => ?_
      rw [ih φ _ s σ t hs fun p m => h p (.inl (.inr m)), ih φ _ s σ f hs fun p m => h p (.inr m)]
    | letS x a r =>
      intro h
      simp only [List.mem_append] at h
      exact O.bind_congr (ih φ _ s σ a hs fun p m => h p (.inl m)) fun v k =>
        ih φ _ ((x, (poss C n φ s a).val) :: s) _ r ⟨rfl, knows k, hs⟩ fun p m => h p (.inr m)
    | touch x m r =>
      intro h
      rw [h π (.head _)]
      exact ih φ _ ((x, .top) :: s) _ r ⟨rfl, trivial, hs⟩ fun p m => h p (.tail _ m)
    | via f a =>
      intro h
      simp only [List.mem_append] at h
      refine O.bind_congr (ih φ _ s σ a hs fun p m => h p (.inl m)) fun v k => ?_
      cases e : f v with
      | some u => rfl
      | none =>
        have : ρ π = ρ' π := h π (.inr (by
          split
          · rename_i w q; rw [← one k q, e]; exact .head _
          · exact .head _))
        simp [this]
    | filter a x b =>
      intro h
      have h1 := h π (by simp)
      have h2 := h (2 :: π) (by simp)
      refine O.bind_congr (ih φ _ s σ a hs fun p m => h p (by simp [m])) fun v _ => ?_
      rw [h1, h2]
      split
      · rfl
      · exact O.bind_congr (ih φ _ ((x, .top) :: s) _ b ⟨rfl, trivial, hs⟩ fun p m => h p (by simp [m])) fun _ _ => rfl
    | call f a =>
      intro h
      simp only [List.mem_append] at h
      refine O.bind_congr (ih φ _ s σ a hs fun p m => h p (.inl m)) fun v k => ?_
      have h := fun p m => h p (.inr m)
      split
      · rfl
      · cases r : C.helper φ f with
        | none => simp only [r] at h ⊢; rw [h π (.head _)]
        | some t =>
          obtain ⟨ψ, b⟩ := t
          simp only [r, List.mem_append] at h ⊢
          split
          · rw [ih ψ _ [("query", .one .query)] [("query", .query)] b ⟨rfl, rfl, trivial⟩ fun p m => h p (.inr m)]
          · rename_i no
            rw [h π (.inl (by rw [ite_eq_right fun q => no (one k q)]; exact .head _))]
    | method a m =>
      intro h
      simp only [List.mem_append] at h
      refine O.bind_congr (ih φ _ s σ a hs fun p m => h p (.inl m)) fun v k => ?_
      have h := fun p m => h p (.inr m)
      cases r : C.method m with
      | none => simp only [r] at h ⊢; rw [h π (.head _)]
      | some b =>
        simp only [r, List.mem_append] at h ⊢
        split
        · rw [ih "query" _ [("self", .one .query)] [("self", .query)] b ⟨rfl, rfl, trivial⟩ fun p m => h p (.inr m)]
        · rename_i no
          rw [h π (.inl (by rw [ite_eq_right fun q => no (one k q)]; exact .head _))]
    | free => intro h; rw [h π (.head _)]

/-- All that the `enable` of `c` reads, in the order of the text. -/
def reads (c : Component) : List Ask :=
  (places program depth c.file [] [("query", .one .query)] (bodyOf c.enable)).map (asks c)

/-- The value of a read. -/
def Store.answer (s : Store) (other : List Nat → V) : Ask → V
  | .field f => s.field f
  | .switch p => s.switch p
  | .other π => other π

/-- **`reads` leaves nothing out.** Two queries that agree on it give the same `enable`. -/
theorem reads_all (c : Component) {s s' : Store} {other other' : List Nat → V}
    (same : ∀ a ∈ reads c, s.answer other a = s'.answer other' a) : s.enabled other c = s'.enabled other' c := by
  have answer : ∀ (s : Store) other π, s.oracle other c π = s.answer other (asks c π) := by
    intro s other π
    unfold Store.oracle Store.answer
    cases asks c π <;> rfl
  unfold Store.enabled Activation.enabled
  rw [places_all program (ρ := s.oracle other c) (ρ' := s'.oracle other' c) depth c.file []
    [("query", .one .query)] [("query", .query)] _ ⟨rfl, rfl, trivial⟩ fun p m => by
      rw [answer, answer]; exact same _ (List.mem_map_of_mem m)]

/-! ## The same reading with some answers known -/

/-- `Activation.poss`, with `A π` for the answer at `π`. -/
def possAt (C : Ctx) (A : List Nat → Abs) : Nat → String → List Nat → AEnv → Rs → AO
  | 0, _, _, _, _ => ⟨.bot, .bot, true⟩
  | n+1, φ, π, σ, e =>
    match view C.defaults e with
    | .known v => .pure (.one v)
    | .var x => .pure (findA x σ)
    | .and a b => (possAt C A n φ (0 :: π) σ a).bind fun v =>
        v.branch V.truth (possAt C A n φ (1 :: π) σ b) (.pure (.one (.ofBool false)))
    | .or a b => (possAt C A n φ (0 :: π) σ a).bind fun v =>
        v.branch V.truth (.pure (.one (.ofBool true))) (possAt C A n φ (1 :: π) σ b)
    | .not a => (possAt C A n φ (0 :: π) σ a).bind fun v =>
        v.branch V.truth (.pure (.one (.ofBool false))) (.pure (.one (.ofBool true)))
    | .ite c t f => (possAt C A n φ (0 :: π) σ c).bind fun v =>
        v.branch V.truth (possAt C A n φ (1 :: π) σ t) (possAt C A n φ (2 :: π) σ f)
    | .same a => possAt C A n φ (0 :: π) σ a
    | .ret a => (possAt C A n φ (0 :: π) σ a).bind fun v => ⟨.bot, v, false⟩
    | .letS x a r => (possAt C A n φ (0 :: π) σ a).bind fun v => possAt C A n φ (1 :: π) ((x, v) :: σ) r
    | .seq a r => (possAt C A n φ (0 :: π) σ a).bind fun _ => possAt C A n φ (1 :: π) σ r
    | .touch x m r =>
        possAt C A n φ (1 :: π)
          ((x, if keepsInPlace m = true ∧ findA x σ = .one .empty then .one .empty else .top) :: σ) r
    | .via f a => (possAt C A n φ (0 :: π) σ a).bind fun v => .pure (match v with
        | .bot => .bot
        | .one w => match f w with | some u => .one u | none => A π
        | .top => .top)
    | .filter a x b => (possAt C A n φ (0 :: π) σ a).bind fun v =>
        v.branch (· = .empty) (.pure (.one .empty))
          ((possAt C A n φ (1 :: π) ((x, .top) :: σ) b).bind fun k =>
            k.branch V.truth (.pure .top) (.pure (.one .empty)))
    | .call f a => (possAt C A n φ (0 :: π) σ a).bind fun v =>
        if C.given f then .pure (.one .empty)
        else match C.helper φ f with
          | none => .pure (A π)
          | some (ψ, b) =>
            v.branch (· = .query) (possAt C A n ψ (1 :: π) [("query", .one .query)] b).finish (.pure .top)
    | .method a m => (possAt C A n φ (0 :: π) σ a).bind fun v =>
        match C.method m with
          | none => .pure (A π)
          | some b => v.branch (· = .query) (possAt C A n "query" (1 :: π) [("self", .one .query)] b).finish (.pure .top)
    | .free => .pure (A π)
    | .stuck => ⟨.bot, .bot, true⟩

/-- `eval` ends in an outcome that `possAt` allows, if the oracle answers as `A` says. -/
theorem possAt_sound (C : Ctx) {A : List Nat → Abs} {ρ : List Nat → V} (fits : ∀ π, (A π).has (ρ π)) :
    ∀ (n : Nat) (φ : String) (π : List Nat) (s : AEnv) (σ : Env) (e : Rs), Covers s σ →
      (possAt C A n φ π s e).has (eval C ρ n φ π σ e) := by
  intro n
  induction n with
  | zero => intros; simp [possAt, eval, AO.has]
  | succ n ih =>
    intro φ π s σ e hs
    simp only [possAt, eval]
    cases view C.defaults e with
    | known v => rfl
    | var x => exact hs.find x _
    | and a b =>
      exact AO.bind_has (ih φ _ s σ a hs) fun v hv =>
        Abs.branch_has hv (fun _ => ih φ _ s σ b hs) fun _ => rfl
    | or a b =>
      exact AO.bind_has (ih φ _ s σ a hs) fun v hv =>
        Abs.branch_has hv (fun _ => rfl) fun _ => ih φ _ s σ b hs
    | not a =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      have := Abs.branch_has (p := V.truth) (s := .val (.ofBool false)) (t := .val (.ofBool true))
        (x := .pure (.one (.ofBool false))) (y := .pure (.one (.ofBool true))) hv
        (fun _ => rfl) (fun _ => rfl)
      cases h : v.truth <;> simpa [h] using this
    | ite c t f =>
      exact AO.bind_has (ih φ _ s σ c hs) fun v hv =>
        Abs.branch_has hv (fun _ => ih φ _ s σ t hs) fun _ => ih φ _ s σ f hs
    | same a => exact ih φ _ s σ a hs
    | ret a => exact AO.bind_has (ih φ _ s σ a hs) fun v hv => hv
    | letS x a r =>
      exact AO.bind_has (ih φ _ s σ a hs) fun v hv => ih φ _ _ _ r ⟨rfl, hv, hs⟩
    | seq a r => exact AO.bind_has (ih φ _ s σ a hs) fun v _ => ih φ _ s σ r hs
    | touch x m r =>
      refine ih φ _ _ _ r ⟨rfl, ?_, hs⟩
      by_cases h : keepsInPlace m = true ∧ findA x s = .one .empty
      · have := hs.find_empty h.2
        simp [h, this, Abs.has]
      · rw [ite_eq_right h]; trivial
    | via f a =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      revert hv
      cases (possAt C A n φ (0 :: π) s a).val with
      | bot => exact False.elim
      | one w =>
        intro hv
        cases hv
        cases e : f v with
        | none => simp only [e]; exact fits π
        | some u => simp only [e]; rfl
      | top => intro _; trivial
    | filter a x b =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      rw [ite_decide]
      refine Abs.branch_has (p := fun v => decide (v = .empty)) hv (fun _ => rfl) fun _ => ?_
      exact AO.bind_has (ih φ _ _ _ b ⟨rfl, trivial, hs⟩) fun k hk =>
        Abs.branch_has hk (fun _ => trivial) fun _ => rfl
    | call f a =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      split
      · rfl
      · cases C.helper φ f with
        | none => exact fits π
        | some r =>
          obtain ⟨ψ, b⟩ := r
          simp only
          rw [ite_decide]
          exact Abs.branch_has (p := fun v => decide (v = .query)) hv
            (fun _ => AO.finish_has (ih ψ _ _ _ b ⟨rfl, rfl, trivial⟩)) fun _ => trivial
    | method a m =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      cases C.method m with
      | none => exact fits π
      | some b =>
        simp only
        rw [ite_decide]
        exact Abs.branch_has (p := fun v => decide (v = .query)) hv
          (fun _ => AO.finish_has (ih "query" _ _ _ b ⟨rfl, rfl, trivial⟩)) fun _ => trivial
    | free => exact fits π
    | stuck => rfl

/-- The answer that `enable` gives on every query on which the reads `known` have those values. -/
def decided (known : Ask → Abs) (c : Component) : Option Bool :=
  match (possAt program (fun π => known (asks c π)) depth c.file [] [("query", .one .query)] (bodyOf c.enable)).finish with
  | ⟨.one (.lit (.bool b)), _, false⟩ => some b
  | _ => none

/-- `s` and `other` have the values `known`. -/
structure Store.Has (s : Store) (other : List Nat → V) (known : Ask → Abs) : Prop where
  field : ∀ f, (known (.field f)).has (s.field f)
  switch : ∀ p, (known (.switch p)).has (s.switch p)
  other : ∀ π, (known (.other π)).has (other π)

/-- **From the kernel's run of `decided` to every query** with the known values, and every answer elsewhere. -/
theorem decided_sound {known : Ask → Abs} {c : Component} {b : Bool} (h : decided known c = some b) {s : Store}
    {other : List Nat → V} (has : s.Has other known) : s.enabled other c = some b := by
  have fits : ∀ π, (known (asks c π)).has (s.oracle other c π) := by
    intro π
    unfold Store.oracle
    cases asks c π with
    | field f => exact has.field f
    | switch p => exact has.switch p
    | other π => exact has.other π
  have key := AO.finish_has (possAt_sound program fits depth c.file [] [("query", .one .query)]
    [("query", .query)] (bodyOf c.enable) ⟨rfl, rfl, trivial⟩)
  unfold decided at h
  unfold Store.enabled Activation.enabled
  split at h
  · rename_i r _ hp
    rw [hp] at key
    cases h
    generalize eval program (s.oracle other c) depth c.file [] [("query", .query)] (bodyOf c.enable) = o at key ⊢
    cases o with
    | val v => rw [show v = _ from key]; rfl
    | ret v => rw [show v = _ from key]; rfl
    | stuck => simp [O.finish, AO.has] at key
  · simp at h

/-! ## Known fields and switches -/

/-- The Boolean fields and switches of the lists are known, and the answers at the listed places. -/
def knowing (fields switches : List (String × Bool)) (places : List (List Nat × Bool) := []) : Ask → Abs
  | .field f => at_ f fields
  | .switch p => at_ p switches
  | .other π => at_ π places
where
  at_ {α : Type} [DecidableEq α] (x : α) : List (α × Bool) → Abs
    | [] => .top
    | (y, b) :: l => if y = x then .one (.ofBool b) else at_ x l

theorem at_has {α : Type} [DecidableEq α] {g : α → V} : ∀ {l : List (α × Bool)}, (∀ p ∈ l, g p.1 = .ofBool p.2) →
    ∀ x, (knowing.at_ x l).has (g x)
  | [], _, _ => trivial
  | (y, b) :: l, h, x => by
    unfold knowing.at_
    split
    · rename_i e; exact e ▸ h _ (.head _)
    · exact at_has (fun p m => h p (.tail _ m)) x

theorem has_knowing {s : Store} {other : List Nat → V} {fields switches : List (String × Bool)} {places : List (List Nat × Bool)}
    (hf : ∀ p ∈ fields, s.field p.1 = .ofBool p.2) (hs : ∀ p ∈ switches, s.switch p.1 = .ofBool p.2)
    (ho : ∀ p ∈ places, other p.1 = .ofBool p.2) : s.Has other (knowing fields switches places) :=
  ⟨at_has hf, at_has hs, at_has ho⟩

end RouteProof
