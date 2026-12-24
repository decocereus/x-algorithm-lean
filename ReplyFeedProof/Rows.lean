import ReplyFeedProof.Run

/-!
The reply of the ranker, and the scores.

The history of a run has the calls of the runner. The calls that a scorer makes to a service are not in it, because `FiveProof.ran` drops them. So `trips` takes the query and the posts that `VMRanker`
got from the history of the run, and applies the parsed `Scorer::run` of `VMRanker` to them once more, from the same empty past. **This is a second evaluation of the same function on the same arguments.**
-/
namespace ReplyFeedProof
open Bridge
open FiveProof (History)
open ForYou.Scoring (Post')
open LateSelectionProof.Examples (V)
open ActivePhoenixProof.Examples (Row)
open LocalValueProof.Witness (pow knobs)

/-- The query and the posts of each call to `VMRanker` in a history. -/
def rankings (t : History Float) : List (AttachProof.Query Float × List V) := t.filterMap fun e => match e with
  | ⟨.comp .scorer k, "run", [.query q, .cands cs, _]⟩ => if k.type = "VMRanker" then some (q, cs) else none
  | _ => none

/-- What went to the ranker and what came back: ids and scores of the rows, and how many fallbacks `VMRanker` recorded. It records one if a post has no row. -/
structure Trip where
  asked : List (Nat × Option UInt64)
  answered : List (Nat × UInt64)
  fallbacks : Nat
  deriving DecidableEq
def trip (c : Case) (q : AttachProof.Query Float) (cs : List V) : Option Trip :=
  match (AttachProof.ranker c.outer.A).run [OutcomeProof.Built.enc ⟨false, false⟩, q.enc, .list cs, AttachProof.stageV] {} with
  | .ok _ h =>
    let sent := h.calls.filterMap fun e => if e.name = "rank" then some e.args else none
    some {
      asked := sent.flatMap fun Q => (RoundTripProof.Examples.Case.rowsOf (Q.getLastD .unit)).map fun v =>
        (RoundTripProof.Examples.Case.natAt "tweet_id" v, OutcomeProof.Examples.float (ColdProof.fieldOf "score" v))
      answered := sent.flatMap fun Q => match site.reach fm Q with
        | .ok rs => rs.map fun r => (r.id, r.score.toBits)
        | .error _ => []
      fallbacks := (h.calls.filter fun e => e.name = "record_fallback").length }
  | _ => none
def trips (c : Case) : Option (List (Option Trip)) := match ran_ c with
  | .ok _ t => some ((rankings t).map fun x => trip c x.1 x.2)
  | _ => none

/-! ## The scores that are expected -/

/-- The local score of upstream's value model at the published weights, as `Scoring.lean` defines it, for a post with this like and no other prediction. `LocalValueProof.weigh_text` says that the parsed
text gives it. -/
def weight (r : Row) (like : Float) : Float :=
  ForYou.Scoring.localWeighted (Bridge.Machine.floatLibm pow) (LocalValueProof.homeS (knobs fm "weighted")) false
    ({ tweet_id := r.id, author_id := r.author, in_network := r.network, in_reply_to := r.reply, retweeted := r.repost, phoenix_scores := { favorite_score := some like } } : Post' Float)
/-- A post of the case with its like. A repost has the like of its original. -/
def Case.liked (c : Case) (i : Nat) : Option (Row × Float) :=
  (c.rows.find? (·.id = i)).bind fun r => (c.likes.find? (·.1 = r.repost.getD r.id)).map fun l => (r, l.2)
/-- These posts with their likes, and with their scores if `scored`. -/
def Case.shows (c : Case) (scored : Bool) (ids : List Nat) : List Seen :=
  (ids.filterMap c.liked).map fun x => { id := x.1.id, like := some x.2.toBits, score := if scored then some (weight x.1 x.2).toBits else none }
/-- One row for each of these posts, in this order, with the score that was sent. -/
def Case.full (c : Case) (ids : List Nat) : Trip :=
  let l := (ids.filterMap c.liked).map fun x => (x.1.id, (weight x.1 x.2).toBits)
  ⟨l.map fun x => (x.1, some x.2), l, 0⟩

/-- What a run shows if it scores 2, 1, 3, 4 like this and ends with `response`. -/
def Case.expected (c : Case) (response removed : List Nat) : Report where
  calls := [⟨"PhoenixScorer", ([2, 1, 3, 4] : List Nat).map fun i => { id := i }⟩, ⟨"VMRanker", c.shows false [2, 1, 3, 4]⟩, ⟨"TopKScoreSelector", c.shows true [2, 1, 3, 4]⟩]
  response := c.shows true response
  removed := removed

/-- `ReplyFeed.scores_of_the_runs` explains the statements. -/
theorem parent_report : report parentAhead = some (parentAhead.expected [1, 2] [1, 5, 30, 4, 3]) := by decide +kernel
theorem reply_report : report replyMore = some (replyMore.expected [3, 2] [1, 5, 30, 4, 1]) := by decide +kernel
theorem less_report : report parentLess = some (parentLess.expected [2, 3] [1, 5, 30, 4, 1]) := by decide +kernel

/-- `ReplyFeed.a_row_for_every_post` explains the statements. -/
theorem parent_trip : trips parentAhead = some [some (parentAhead.full [2, 1, 3, 4])] := by decide +kernel
theorem reply_trip : trips replyMore = some [some (replyMore.full [2, 1, 3, 4])] := by decide +kernel
theorem less_trip : trips parentLess = some [some (parentLess.full [2, 1, 3, 4])] := by decide +kernel
/-- The four expected posts are there, so the lists above are not short. -/
theorem four_rows : ((parentAhead.full [2, 1, 3, 4]).answered.map (·.1), (replyMore.full [2, 1, 3, 4]).answered.map (·.1), (parentLess.full [2, 1, 3, 4]).answered.map (·.1)) =
    ([2, 1, 3, 4], [2, 1, 3, 4], [2, 1, 3, 4]) := by decide +kernel

/-- **The value model of the ranker is not skipped by hand.** The server of `site` has an answer written down for `value_model::compute`. It is what the parsed `compute` gives without a config, for every
request of the home mixer. -/
theorem compute_is (H : ScoringInputs.Host Float) (r : RoundTripProof.Message Float) (D : V) (on : Bool) :
    ScoringInputs.computeFn fm H [r.seen, .none, ScoringInputs.rulesV on, .bool true, D] = site.outside.compute [r.seen, .none, ScoringInputs.rulesV on, .bool true, D] :=
  RoundTripProof.compute_nothing fm H r D on
end ReplyFeedProof
