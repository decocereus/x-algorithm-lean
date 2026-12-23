import RoundTripProof.Method

/-!
The ranker service as the network of `score`.

`RankerOutcome.lean` leaves the two routes to the ranker open: `dns` and `xds` are any functions. Here both are the parsed service, which gets the request of
that very call. So nothing about the rows is assumed: they are what the service makes of what `score` sent.
-/
namespace RoundTripProof
open Bridge (Rs Val FloatModel assoc optV)
open ScoringInputs (Ans Fn)
open ReplyPathProof
open ForYou.Scoring (Arith)
open OutcomeProof (Event Reply)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α]

/-! ## 1. Between the two programs -/

/-- The bytes between client and server are not modeled. Both sides use the types that `prost` makes from one schema, and what one side writes the other reads.
The texts of the home mixer call the type `pb::RankRequest` and those of the ranker `RankRequest`. -/
def carried : Val α → Val α
  | .struct "pb::RankRequest" fs => .struct "RankRequest" fs
  | v => v
theorem carried_seen (r : Message α) : carried r.enc = r.seen := rfl

/-- The rows in a `RankResponse`. -/
def headBack : Val α → Option (Val α × Val α × Val α)
  | .struct _ [(_, h), (_, c), (_, s)] => some (h, c, s)
  | _ => none
def numberBack : Val α → Option (Option α)
  | .none => some none
  | .some (.flt x) => some (some x)
  | _ => none
def allBack {β : Type} (f : Val α → Option β) : List (Val α) → Option (List β)
  | [] => some []
  | v :: vs => match f v, allBack f vs with | some x, some xs => some (x :: xs) | _, _ => none
def rowBack : Val α → Option (OutcomeProof.Row α)
  | .struct _ [(_, .int _ n), (_, .flt s), (_, w), (_, .list hs)] => match numberBack w, allBack headBack hs with
    | some w, some hs => some ⟨n.toNat, s, w, hs⟩
    | _, _ => none
  | _ => none
def rowsBack : Val α → Option (List (OutcomeProof.Row α))
  | .struct _ [(_, .list vs)] => allBack rowBack vs
  | _ => none

theorem all_back {β γ : Type} {f : Val α → Option β} {e : γ → Val α} {g : γ → β} (h : ∀ x, f (e x) = some (g x)) : ∀ l : List γ, allBack f (l.map e) = some (l.map g)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, allBack, h, all_back h l]
theorem row_back (r : OutcomeProof.Row α) : rowBack r.enc = some r := by
  obtain ⟨id, s, w, hs⟩ := r
  have h : allBack headBack (hs.map fun x : Val α × Val α × Val α => Val.struct "HeadContribution" [("head", x.1), ("contribution", x.2.1), ("share", x.2.2)]) = some hs := by
    exact (all_back (e := fun x : Val α × Val α × Val α => Val.struct "HeadContribution" [("head", x.1), ("contribution", x.2.1), ("share", x.2.2)]) (g := fun x => x)
      (fun _ => rfl) hs).trans (by rw [List.map_id'])
  cases w <;> simp only [OutcomeProof.Row.enc, rowBack, OutcomeProof.u64, OutcomeProof.optV, numberBack, h, Int.toNat_natCast]
/-- **The home mixer reads the rows that the service sent.** `respV` is what `RankerOutcome.lean` calls a reply. -/
theorem rows_back (rs : List (OutcomeProof.Row α)) : rowsBack (OutcomeProof.respV rs) = some rs := by
  show allBack rowBack (rs.map OutcomeProof.Row.enc) = _
  rw [all_back (g := fun x => x) row_back, List.map_id']

/-! ## 2. The service as an answer -/

/-- One instance of the service at the time of one call. -/
structure Site (α : Type) where
  /-- The call does not arrive or its answer gets lost, with this error. -/
  down : Option (Val α) := none
  outside : ReplyPathProof.Outside α
  around : Around α
  server : Server α

/-- The parsed method, around the parsed `rank`, for one request value. -/
def Site.serve (fm : FloatModel α) (s : Site α) (Q : Val α) : Ans (Val α × List (Option (Val α))) :=
  handlerFn fm s.around (rankFn fm s.outside) [serviceV s.server s.around, .ctor "Request" [Q]]

/-- What the client gets. A refusal and an error are errors. So is a panic, because the connection ends. The last two cases are no answers of Rust: the theorems
that use this say what `serve` returns, so they do not rest on them. -/
def heard : Ans (Val α × List (Option (Val α))) → Except (Val α) (List (OutcomeProof.Row α))
  | .ok (.ctor "Ok" [.ctor "Response" [r]], _) => match rowsBack r with | some rows => .ok rows | none => .error (.str "no response")
  | .ok (.ctor "Err" [e], _) => .error e
  | .panic => .error (.str "connection closed")
  | _ => .error (.str "no answer")

theorem heard_rows (rs : List (OutcomeProof.Row α)) (l : List (Option (Val α))) : heard (.ok (sentBack rs, l)) = .ok rs := by
  unfold sentBack heard; simp only [rows_back]

/-- One call of the client's `rank`: its arguments are the client, the cluster and the request. -/
def Site.reach (fm : FloatModel α) (s : Site α) : List (Val α) → Except (Val α) (List (OutcomeProof.Row α))
  | [_, _, Q] => match s.down with | some e => .error e | none => heard (s.serve fm (carried Q))
  | _ => .error (.str "arguments")

/-- **The home mixer with the parsed service on both routes.** `at'` says which instance a call meets. It may depend on the client, on the cluster and on all
earlier calls. The two functions that `M` has for the routes are not used. -/
def wired (fm : FloatModel α) (at' : List (Val α) → List (Event α) → Site α) (M : OutcomeProof.Outside α) : OutcomeProof.Outside α :=
  { M with dns := fun vs past => .gave ((at' vs past).reach fm vs), xds := fun vs past => .gave ((at' vs past).reach fm vs) }

theorem wired_answers {fm : FloatModel α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} (A : M.Answers) : (wired fm at' M).Answers :=
  ⟨A.topics, A.labels, A.build, A.recent, A.gate, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, A.phoenix⟩

end RoundTripProof
