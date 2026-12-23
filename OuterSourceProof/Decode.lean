import OuterSourceProof.Run
import WiringProof.Runner
import ServerProof.Services

/-!
The items and queries of the server, and what a run of a source is for the join.
-/
namespace OuterSource
open Bridge (Rs)
open ServerProof (FeedItem Item Query P)
open WiringProof
open ForYou

variable {X : Type}

/-! ## Between the two kinds of values -/

/-- How the values of the sources are written in the server. `X` holds every item that is no post and no frame. -/
structure Reads (X : Type) where
  /-- An item of another kind, with the name of its variant. -/
  hold : String → Val → X
  /-- The payload of an `Item::Post`. No text here makes one. The edited texts of `Edited.lean` do. -/
  post : Val → Entry.Post
  dsp : Nat → Dsp
  /-- `decider.enabled(name)` -/
  enabled : P X → String → Bool
  cursor : Entry.Cursor → Val
  /-- `served_history`, which `Query` keeps among its hidden fields. -/
  history : Query X → List (List ServedEntry)

variable (D : Reads X)

/-- The query, as the sources see it. -/
def Reads.asked (q : Query X) : Asked where
  userId := q.userId
  requestType := q.requestType
  clientAppId := q.clientAppId
  countryCode := q.countryCode
  languageCode := q.languageCode
  ipAddress := q.ipAddress
  userAgent := q.userAgent
  userRoles := q.userRoles
  deviceId := q.deviceId
  mobileDeviceId := q.mobileDeviceId
  mobileDeviceAdId := q.mobileDeviceAdId
  clientVersion := q.clientVersion
  timeZoneName := q.timeZoneName
  requestContext := q.requestContext
  cursor := q.cursor.map D.cursor
  seenIds := q.seenIds
  dsp := q.dspClientContext.map D.dsp
  decider := q.decider.map D.enabled
  history := D.history q
  pushedPost := q.pushToHomePostId

def frameOf : Val → Option Entry.Frame
  | .struct _ [(_, .str p), (_, .int h), (_, .bool d), (_, .int i), (_, .str r), (_, .int o), (_, .str f)] =>
    some { payload := p, height := h, dismissible := d, placementId := i, route := r, occurrence := o.toNat, fetchRoute := f }
  | _ => none

/-- An item that a text made, with its variant. An `Item::Post` is a post here too, so a text that makes one is seen. -/
def Reads.item : Val → Option (FeedItem X)
  | .struct _ [(_, .int p), (_, .none)] => some ⟨p, .unset⟩
  | .struct _ [(_, .int p), (_, .some (.app tag [v]))] =>
    if tag = "Item::Post" then some ⟨p, .post (D.post v)⟩
    else if tag = "Item::Frame" then (frameOf v).map fun f => ⟨p, .frame f⟩
    else some ⟨p, .other (D.hold tag v)⟩
  | _ => none

abbrev Answers (X : Type) := StageProof.M (Query X) (FeedItem X) Built (Option (List (FeedItem X)))
def gives (r : Option (List (FeedItem X))) : Answers X := fun _ => .ok r []

/-- What a run of a source is for the join: a list, an `Err`, a panic, or a future that never completes. A run that the evaluator cannot follow is `stuck`. -/
def Reads.reply : Done → Answers X
  | .gave (.ok (.list vs)) => match vs.mapM D.item with | some l => gives (some l) | none => StageProof.stuck
  | .gave (.err _) => gives none
  | .panicked => StageProof.panic
  | .never => fun _ => .never []
  | _ => StageProof.stuck

/-- `Source::run` of the text `f`, for the query `q`. -/
def Reads.runOf (C : Clients) (f : Rs) (q : Query X) : Answers X := D.reply (around C (D.asked q) f PathProof.Src.sourceRun)

/-- A made item in the server. -/
def Reads.inner : Piece → Item X
  | .ad v => .other (D.hold "Item::Ad" v)
  | .who us rest => .other (D.hold "Item::WhoToFollow" (.struct "WhoToFollowModule" [("who_to_follow_response", .some (usersV (us, rest)))]))
  | .prompt b => .other (D.hold "Item::Prompt" (.struct "Prompt" [("injection", b)]))
  | .push p => .other (D.hold "Item::PushToHome" (pushedV p))
  | .frame f => .frame f
  | .survey => .other (D.hold "Item::FeedSurvey" (.struct "FeedSurvey" []))
def Reads.feed (m : Made) : FeedItem X := ⟨m.position, D.inner m.piece⟩

theorem item_made (m : Made) : D.item (madeV m) = some (D.feed m) := by
  obtain ⟨p, k⟩ := m
  cases k with
  | frame f => cases f; simp [Reads.item, madeV, pieceV, frameItemV, frameOf, Reads.feed, Reads.inner, nat]
  | _ => rfl

theorem items_made (l : List Made) : (l.map madeV).mapM D.item = some (l.map D.feed) := by
  induction l with
  | nil => rfl
  | cons m l ih => simp [item_made, ih]

/-- **No item of the seven sources is a post.** -/
theorem feed_no_post (m : Made) (p : Entry.Post) : (D.feed m).item ≠ .post p := by
  obtain ⟨_, k⟩ := m
  cases k <;> exact fun e => by cases e

def Reads.answer : Reply → Answers X
  | .gave (.ok l) => gives (some (l.map D.feed))
  | .gave (.error _) => gives none
  | .panics => StageProof.panic
  | .never => fun _ => .never []

/-- **What each source is for the join**, for any clients. -/
theorem runOf_text (k : Kind) (C : Clients) (q : Query X) : D.runOf C k.text q = D.answer (k.reply C (D.asked q)) := by
  unfold Reads.runOf
  rw [run_text]
  cases k.reply C (D.asked q) with
  | gave r =>
    cases r with
    | ok l => show (match (l.map madeV).mapM D.item with | some l => _ | none => _) = _; rw [items_made]; rfl
    | error e => rfl
  | _ => rfl

theorem answer_ok {r : Reply} {h t : StageProof.Trace (Query X) (FeedItem X) Built} {o : Option (List (FeedItem X))} (e : D.answer r h = .ok o t) :
    (∃ l, r = .gave (.ok l) ∧ o = some (l.map D.feed)) ∨ ∃ v, r = .gave (.error v) ∧ o = none := by
  unfold Reads.answer at e
  split at e
  · injection e with e _; exact .inl ⟨_, rfl, e.symm⟩
  · injection e with e _; exact .inr ⟨_, rfl, e.symm⟩
  · cases e
  · cases e

end OuterSource
