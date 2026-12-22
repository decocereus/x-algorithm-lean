import ServerProof.Frames

/-!
`heads_card::add_cards`, run from its text: which posts ask for a card, how long the answers may take, and where the
cards go.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-! ## The loops as folds over typed values -/

def cardPlace (supplementary : Bool) : String := if supplementary then "post" else "row"

/-- How one request for a card ended. -/
inductive Reply
  | card (payload : String)
  | empty
  | error
  | timeout

def Reply.payload? : Reply → Option String
  | .card p => .some p
  | _ => .none

def Reply.toV : Reply → V X
  | .card p => .ok (.ok (.some (.str p)))
  | .empty => .ok (.ok .none)
  | .error => .ok (.err (.handle "error"))
  | .timeout => .err (.handle "Elapsed")

/-- An index and a string: a request body or a payload. -/
def pairV (b : Nat × String) : V X := .tup [.nat b.1, .str b.2]

def indexedV (b : FeedItem X × Nat) : V X := .tup [.nat b.2, itemV b.1]

theorem enumerate_items (items : List (FeedItem X)) (i : Nat) :
    enumerate i (items.map itemV) = (items.zipIdx i).map indexedV := by
  induction items generalizing i with
  | nil => rfl
  | cons a as ih => simp [enumerate, ih, indexedV]

namespace Services
variable (S : Services X K)

/-- The card that an item asks for. -/
def bodyOf (exact supplementary : Bool) (i : FeedItem X) : Option String :=
  match i.item with
  | .post p => S.cardBody p exact (cardPlace supplementary)
  | _ => .none

/-- The first loop: the bodies, and how many posts have none. -/
def gather (exact supplementary : Bool) (s : List (Nat × String) × Nat) (b : FeedItem X × Nat) : List (Nat × String) × Nat :=
  match b.1.item with
  | .post _ => match S.bodyOf exact supplementary b.1 with
    | .some body => (s.1 ++ [(b.2, body)], s.2)
    | .none => (s.1, s.2 + 1)
  | _ => s

def cardStmts : Rs := match Src.addCards with | .fn _ _ _ (.blk b) => b | _ => .nil
def cardParams : Rs := match Src.addCards with | .fn _ ps _ _ => ps | _ => .nil
/-- The body of the loop that is statement `n`. -/
def loopBody (ss : Rs) (n : Nat) : Rs := match back n ss with | .cons (.forE _ _ b) _ => b | _ => .nil
def loopPat (ss : Rs) (n : Nat) : Rs := match back n ss with | .cons (.forE p _ _) _ => p | _ => .nil

/-- One turn of a `for` loop of the text. -/
def turn (G : World X (Event X K)) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (p b : Rs) (v : V X) (env : Env X) :
    Ev X (Event X K) (Env X) := do
  let b' ← orStuck (matchPat p v .none)
  let (_, env') ← eval G deep b (b' ++ env)
  return leave env.length env'

section
variable (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (q : Query X)

def cardEnv (exact supplementary : Bool) (items : List (FeedItem X)) : Env X :=
  [("placement", .str (cardPlace supplementary)), ("supplementary", .bool supplementary), ("exact", .bool exact),
   ("jetfuel_client", .obj "JetfuelClient"), ("query", queryV q), ("items", itemsV items)]

def gatherEnv (exact supplementary : Bool) (items : List (FeedItem X)) (s : List (Nat × String) × Nat) : Env X :=
  ("no_heads", .nat s.2) :: ("bodies", .list (s.1.map pairV)) :: cardEnv q exact supplementary items

theorem gather_turn (exact supplementary : Bool) (items : List (FeedItem X)) (b : FeedItem X × Nat) (s : List (Nat × String) × Nat) :
    turn (S.world n) deep (loopPat cardStmts 4) (loopBody cardStmts 4) (indexedV b) (gatherEnv q exact supplementary items s) =
      pure (gatherEnv q exact supplementary items (S.gather exact supplementary s b)) := by
  obtain ⟨⟨pos, i⟩, k⟩ := b
  cases i with
  | post p =>
    cases h : S.cardBody p exact (cardPlace supplementary) with
    | none => runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, indexedV, itemV, innerV, gatherEnv, cardEnv, pureCall, h, gather, bodyOf]
    | some b => runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, indexedV, itemV, innerV, gatherEnv, cardEnv, pureCall, h, gather, bodyOf,
        List.map_append, List.map_cons, List.map_nil, pairV]
  | frame f => computes
  | other x => computes
  | unset => computes

/-! ### Requests -/

/-- What the text makes of an answer for a card. -/
def settleCard : Remote (Option (Option String)) → M (Event X K) Empty Reply
  | .returns ms late a => pure (if ms < 300 ∨ late = true then (match a with
      | .some (.some p) => .card p
      | .some .none => .empty
      | .none => .error) else .timeout)
  | .panics ms late => if ms < 300 ∨ late = true then panic else pure .timeout
  | .hangs => pure .timeout

/-- The request for one card. -/
def askCard (body : String) : M (Event X K) Empty Reply :=
  observed (jetfuelCall Entry.headsRoute body q) _root_.id (S.jetfuel Entry.headsRoute body q) >>= settleCard

def askAll : List (Nat × String) → M (Event X K) Empty (List Reply)
  | [] => pure []
  | b :: bs => do
    let r ← S.askCard q b.2
    let rs ← askAll bs
    return r :: rs

def askV (b : Nat × String) : V X :=
  .timed 300 (.fut (.obj "JetfuelClient") "post_frame" [.str Entry.headsRoute, .str b.2, .con "view" (queryV q)] [])

theorem await_cards (bs : List (Nat × String)) :
    awaitEach (S.world n) (bs.map (askV q)) = lift (S.askAll q bs) >>= fun rs => pure (rs.map Reply.toV) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have one : awaitTimed (S.world n) 300 ⟨.obj "JetfuelClient", "post_frame", [.str Entry.headsRoute, .str b.2, .con "view" (queryV q)]⟩ =
        lift (S.askCard q b.2) >>= fun r => pure r.toV := by
      runs [remote, asQuery_enc, askCard]
      refine lift_observed_congr fun r => ?_
      rcases r with ⟨ms, late, _ | _ | p⟩ | ⟨ms, late⟩ | _
      all_goals first
        | (by_cases h : ms < 300 ∨ late = true <;> runs [id_eq, Remote.map, replyV, h, settleCard, Reply.toV])
        | runs [id_eq, Remote.map, settleCard, Reply.toV]
    simp only [List.map_cons, askV, awaitEach, askAll, lift_bind, bind_assoc, lift_pure, pure_bind] at ih ⊢
    rw [one]
    simp only [bind_assoc, pure_bind]
    refine step_congr rfl fun r => ?_
    rw [ih]
    simp only [bind_assoc, pure_bind]

/-! ### Answers -/

structure Tally where
  cards : List (Nat × String) := []
  empty : Nat := 0
  errors : Nat := 0
  timeouts : Nat := 0
  failed : Bool := false

/-- The second loop. -/
def tally (s : Tally) (b : (Nat × String) × Reply) : Tally :=
  match b.2 with
  | .card p => { s with cards := s.cards ++ [(b.1.1, p)] }
  | .empty => { s with empty := s.empty + 1 }
  | .error => { s with errors := s.errors + 1, failed := true }
  | .timeout => { s with timeouts := s.timeouts + 1 }

def answeredV (b : (Nat × String) × Reply) : V X := .tup [pairV b.1, b.2.toV]

theorem zip_replies (bs : List (Nat × String)) (rs : List Reply) :
    List.zipWith (fun a b => V.tup [a, b]) (bs.map (pairV (X := X))) (rs.map Reply.toV) = (bs.zip rs).map answeredV := by
  induction bs generalizing rs with
  | nil => rfl
  | cons b bs ih => cases rs <;> simp [ih, answeredV]

def tallyEnv (rest : Env X) (s : Tally) : Env X :=
  ("first_error", if s.failed then .some (.handle "error") else .none) :: ("timeouts", .nat s.timeouts) :: ("errors", .nat s.errors) ::
    ("empty", .nat s.empty) :: ("cards", .list (s.cards.map pairV)) :: rest

theorem tally_turn (rest : Env X) (b : (Nat × String) × Reply) (s : Tally) :
    turn (S.world n) deep (loopPat cardStmts 12) (loopBody cardStmts 12) (answeredV b) (tallyEnv rest s) =
      pure (tallyEnv rest (tally s b)) := by
  obtain ⟨⟨i, b⟩, r⟩ := b
  obtain ⟨cs, e, r', t, f⟩ := s
  cases r with
  | card p => runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, answeredV, Reply.toV, tallyEnv, tally, pairV, List.map_append, List.map_cons, List.map_nil]; pops
  | empty => runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, answeredV, Reply.toV, tallyEnv, tally, pairV]; pops
  | error => cases f <;> (runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, answeredV, Reply.toV, tallyEnv, tally, pairV]; pops)
  | timeout => runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, answeredV, Reply.toV, tallyEnv, tally, pairV]; pops

end
end Services
end ServerProof
