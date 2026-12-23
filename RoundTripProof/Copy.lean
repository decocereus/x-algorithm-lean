import RoundTripProof.Run

/-! The round with a service that has no config and no DPP, as in the release. It copies the scores that the home mixer sent. -/
namespace RoundTripProof
open Bridge (Rs Val FloatModel assoc optV)
open ReplyPathProof
open RequestPathProof (Elsewhere Marks Flags Ask Extras Sent Typed Reads' Rest)
open LocalValueProof (Holds Drawn copyOf)
open ForYou.Scoring (Arith Post')
open OutcomeProof hiding copies
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α] {fm : FloatModel α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : Elsewhere α}
  {marks : List (Val α) → List (Event α) → Nat → Marks} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)}
  {p : ColdProof.Switches α} {k : Knobs α}

/-- **What the service copies is the reply `copyOf`.** The rows of the request are those of `Sent`, so this is not a condition on the request. -/
theorem sent_copies {o : ColdProof.Outcome α} {ts : List (Option (Val α))} {ls : List (Label α)} {mk : Nat → Marks} {R : Message α}
    (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (scored : o.scores.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) : copies fm (posts R) = copyOf cs o.scores := by
  refine List.ext_getElem? fun i => ?_
  unfold copies copyOf
  rw [posts_eq, List.map_map, List.getElem?_map, List.getElem?_zipWith]
  by_cases lt : i < cs.length
  · have c := List.getElem?_eq_getElem lt
    have pp := List.getElem?_eq_getElem (l := ps) (i := i) (by omega)
    have x := List.getElem?_eq_getElem (l := o.scores) (i := i) (by omega)
    obtain ⟨r, hr, A⟩ := s.each i _ _ c pp
    have e1 : r.post.tweet_id = cs[i].id := by rw [A.post]; exact (hold i _ _ c pp).1.id
    have e2 : r.score = some o.scores[i] := by rw [A.score, x]
    rw [hr, c, x]
    simp only [Option.map_some, Function.comp, Line.posted, RequestPathProof.Row.rank, e1, e2, Option.getD_some]
  · have h1 : R.rows[i]? = none := by rw [List.getElem?_eq_none_iff, s.length]; omega
    have h2 : cs[i]? = none := by rw [List.getElem?_eq_none_iff]; omega
    rw [h1, h2]; rfl

theorem copy_ids {cs : List (Cand α)} {ss : List α} (len : ss.length = cs.length) : (copyOf cs ss).map (·.id) = cs.map Cand.id := by
  refine List.ext_getElem? fun i => ?_
  unfold copyOf
  rw [List.getElem?_map, List.getElem?_zipWith, List.getElem?_map]
  by_cases lt : i < cs.length
  · rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (l := ss) (i := i) (by omega)]; rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt lt)]; rfl

/-- **A server as in the release**, that has a permit. Its `compute` is the parsed one, around any weights, scorer, rules and debias. -/
structure Plain (fm : FloatModel α) (s : Site α) : Prop where
  permit : s.around.permit = true
  no_config : s.server.config = false
  no_dpp : s.server.dpp = none
  compute : ∃ H, s.outside.compute = ScoringInputs.computeFn fm H

/-- Such a server sends the scores of the request back. -/
theorem plain_serves {s : Site α} (P : Plain fm s) (R : Message α)
    (sorts : ∃ l, s.around.sorts order ((copies fm (posts R)).map Row.enc) = .ok l) :
    s.serve fm R.seen = .ok (sentBack (copies fm (posts R)), [none, none]) := by
  obtain ⟨H, link⟩ := P.compute
  exact method_answers P.permit (rank_copies link P.no_config P.no_dpp R _) sorts

/-- The conclusion for one candidate: its score is from a row under its own id, and that row has the score that was sent. -/
structure FromRow (O : OutcomeProof.Outside α) (q : Req α) (cs : List (Cand α)) (o : ColdProof.Outcome α) (rows : List (Row α)) (i : Nat) (c x : Cand α) : Prop where
  row : ∃ s, o.scores[i]? = some s ∧ rowAt cs (some rows) i c = some ⟨c.id, s, none, []⟩ ∧ x.score = some s
  weighted : x.weighted = some (weigh O q c)
  same : Same c x

/-- **There and back, with nothing assumed about the rows.** The parsed `score` sends its request, the parsed service answers it, and `score` merges the answer, all in one run.
Every candidate comes back at its place, with the score that the cold start gave it, and that score is from the row with its own id. -/
theorem copy_round (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) (P : ∀ vs past, (at' vs past).down = none → Plain fm (at' vs past)) (b : Built) (st : Val α) (t : Past α)
    (sorts : ∀ o, Drawn (World fm at' M E marks) q cs t o → ∀ vs past, (at' vs past).down = none → ∃ l, (at' vs past).around.sorts order ((copyOf cs o.scores).map Row.enc) = .ok l) :
    ∃ o R cs' t', RankerOutcome.Local (World fm at' M E marks) q cs p o ∧ Drawn (World fm at' M E marks) q cs t o ∧
      Round fm at' M E marks q f a cs ps k b st t o R (copyOf cs o.scores) cs' t' ∧
      cs'.map Cand.id = cs.map Cand.id ∧ cs'.map Cand.score = o.scores.map some ∧
      ∀ i c, cs[i]? = some c → ∃ x, cs'[i]? = some x ∧ FromRow (World fm at' M E marks) q cs o (copyOf cs o.scores) i c x := by
  obtain ⟨o, R, cs', t', L, D, r⟩ := closed C U b st t (fun R => copies fm (posts R)) (by
    intro o R L D ⟨ts, ls, mk, _, _, s⟩
    have n := RankerOutcome.scored_each L
    have e := sent_copies (fm := fm) s C.length n C.holds
    simp only [e]
    exact ⟨copy_ids n, fun vs past u => by rw [plain_serves (P vs past u) R (by rw [e]; exact sorts o D vs past u), e]⟩)
  have n := RankerOutcome.scored_each L
  obtain ⟨ts, ls, mk, _, _, s⟩ := r.sent
  rw [sent_copies s C.length n C.holds] at r
  have each : ∀ i c, cs[i]? = some c → ∃ x, cs'[i]? = some x ∧ FromRow (World fm at' M E marks) q cs o (copyOf cs o.scores) i c x := by
    intro i c hc
    obtain ⟨x, hx, same, A⟩ := r.kept.each i c hc
    obtain ⟨s, hs, row⟩ := LocalValueProof.last_of C.once (fun c s => ⟨c.id, s, none, []⟩) (fun _ _ => rfl) o.scores n hc
    obtain ⟨s', h1, h2⟩ := A.score
    have w := A.weighted
    have row : rowAt cs (some (copyOf cs o.scores)) i c = some ⟨c.id, s, none, []⟩ := row
    rw [row] at h2 w
    rw [hs] at h1; cases h1
    exact ⟨x, hx, ⟨s, hs, row, h2⟩, w, same⟩
  refine ⟨o, R, cs', t', L, D, r, r.kept.ids, ?_, each⟩
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hc : cs[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hc
    rw [List.getElem?_eq_none (by rw [r.kept.length]; exact hc), List.getElem?_eq_none (by rw [n]; exact hc)]; rfl
  | some c =>
    obtain ⟨x, hx, ⟨s, hs, -, e⟩, -⟩ := each i c hc
    rw [hx, hs]; exact congrArg some e

end RoundTripProof
