import RoundTripProof.Configured
import ContentReplyProof.Value

/-!
The ranker service with the parsed content dedup inside, as the network of `score`.

`RoundTripProof.Site.serve` runs `rankFn`, in which the body of content dedup is a parameter: a function of the scores alone. Here the service runs `ContentReplyProof.rankWith` with the parsed
`content_dedup::apply`. That text gets the request of the same call, so what it does follows from the posts that `score` sent. `parameter_unread` says that the old parameter has no say any more.
-/
namespace ContentRoundTripProof
open Bridge (Val FloatModel)
open ScoringInputs (Ans)
open ReplyPathProof
open RoundTripProof (Site Message asked handler_message heard heard_rows carried carried_seen)
open ContentReplyProof (rankWith)
open ContentProof (applyFn)
open ForYou.Scoring (Arith)
open OutcomeProof (Event Row)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α]

/-! ## 1. One call -/

/-- The parsed method, around the parsed `rank` with the parsed `content_dedup::apply`, for one request value. -/
def serve (fm : FloatModel α) (s : Site α) (Q : Val α) : Ans (Val α × List (Option (Val α))) :=
  handlerFn fm s.around (rankWith fm s.outside (applyFn fm)) [serviceV s.server s.around, .ctor "Request" [Q]]

/-- **Nobody says what content dedup does.** A `Site` still has a field for it, and whatever stands there, the service is the same. -/
theorem parameter_unread (fm : FloatModel α) (s : Site α) (d : List (Option α) → Ans (List (Option α))) :
    serve fm { s with outside := { s.outside with dedup := d } } = serve fm s := rfl

/-- What the client gets for its three arguments: the client, the cluster and the request. As `RoundTripProof.Site.reach`, around this service. -/
def reach (fm : FloatModel α) (s : Site α) : List (Val α) → Except (Val α) (List (Row α))
  | [_, _, Q] => match s.down with | some e => .error e | none => heard (serve fm s (carried Q))
  | _ => .error (.str "arguments")

/-- `RoundTripProof.method_answers` for this `rank`, with the same proof: the method sends back the rows of `rank`. -/
theorem method_answers {fm : FloatModel α} {s : Site α} {R : Message α} {rows : List (Row α)} (permit : s.around.permit = true)
    (run : rankWith fm s.outside (applyFn fm) [R.seen, s.server.enc (debiasV s.around)] = .ok (.ctor "Ok" [.list (rows.map Row.enc)], [none, none]))
    (sorts : ∃ l, s.around.sorts order (rows.map Row.enc) = .ok l) :
    serve fm s R.seen = .ok (sentBack rows, [none, none]) := by
  obtain ⟨l, so⟩ := sorts
  have h := handler_message (fm := fm) (A := s.around) (rank := rankWith fm s.outside (applyFn fm)) (v := s.server) (Q := asked R)
    (by show Answered (rankWith fm s.outside (applyFn fm) [R.seen, _]); rw [run]; trivial)
  rw [show (asked R).value = R.seen from rfl, run, permit] at h
  simp only [ite_true, handled, so] at h
  exact h

/-! ## 2. The network -/

/-- One route to the ranker: an answer for the arguments of a call and all earlier calls. -/
abbrev Route (α : Type) := List (Val α) → List (Event α) → OutcomeProof.Reply (Except (Val α) (List (Row α)))
/-- `M` with these two routes. -/
abbrev routed (M : OutcomeProof.Outside α) (dns xds : Route α) : OutcomeProof.Outside α := { M with dns := dns, xds := xds }
/-- The home mixer with this service on both routes. `at'` says which instance a call meets. -/
def wired (fm : FloatModel α) (at' : List (Val α) → List (Event α) → Site α) (M : OutcomeProof.Outside α) : OutcomeProof.Outside α :=
  routed M (fun vs past => .gave (reach fm (at' vs past) vs)) (fun vs past => .gave (reach fm (at' vs past) vs))

theorem wired_answers {fm : FloatModel α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} (A : M.Answers) : (wired fm at' M).Answers :=
  ⟨A.topics, A.labels, A.build, A.recent, A.gate, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, A.phoenix⟩

/-- **The home mixer with the parsed value model and the parsed request, and the service with the parsed content dedup.** It differs from `RoundTripProof.World` in the two routes only. -/
abbrev Live (fm : FloatModel α) (at' : List (Val α) → List (Event α) → Site α) (M : OutcomeProof.Outside α) (E : RequestPathProof.Elsewhere α)
    (marks : List (Val α) → List (Event α) → Nat → RequestPathProof.Marks) : OutcomeProof.Outside α := RankRequestPath.filled fm (wired fm at' M) E marks

/-! ## 3. What does not depend on the routes

So the conditions of `RoundTripProof.Client`, and `RoundTripProof.Posted`, can be used here as they are. The routes are variables in these lemmas, so that nothing about a service is computed. -/

section
variable {fm : FloatModel α} {M : OutcomeProof.Outside α} {E : RequestPathProof.Elsewhere α} {marks : List (Val α) → List (Event α) → Nat → RequestPathProof.Marks}
  {q : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)}

theorem setting_any (d x d' x' : Route α) {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α}
    (S : RankerOutcome.Setting (RankRequestPath.filled fm (routed M d x) E marks) q cs p k) : RankerOutcome.Setting (RankRequestPath.filled fm (routed M d' x') E marks) q cs p k :=
  ⟨S.laws, S.cold, S.knobs, S.counts⟩
theorem critic_any (d x d' x' : Route α) {k : OutcomeProof.Knobs α}
    (h : OutcomeProof.wants (RankRequestPath.filled fm (routed M d x) E marks) q k = false) : OutcomeProof.wants (RankRequestPath.filled fm (routed M d' x') E marks) q k = false := h
theorem weigh_any (d x d' x' : Route α) :
    OutcomeProof.weigh (RankRequestPath.filled fm (routed M d x) E marks) q = OutcomeProof.weigh (RankRequestPath.filled fm (routed M d' x') E marks) q := rfl
theorem answered_any (d x d' x' : Route α) {h : RequestPathProof.Shape} {vs : List (Val α)} {ts : List (Option (Val α))} {ls : List (OutcomeProof.Label α)}
    (A : RequestPathProof.Answered (RankRequestPath.filled fm (routed M d x) E marks) h vs ts ls) :
    RequestPathProof.Answered (RankRequestPath.filled fm (routed M d' x') E marks) h vs ts ls := ⟨A.topics, A.labels⟩
end

end ContentRoundTripProof
