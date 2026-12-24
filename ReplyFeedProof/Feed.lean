import FullPostFeedProof.Example
import ReplyFeedProof.Run

/-!
The same requests behind the For You server of `FullPostFeed.Example`.

As there, the run on full posts does not depend on the request of For You: its query is that of the case.
-/
namespace ReplyFeedProof
open ServerProof (tweets)
open WiringProof (Built)
open OutputProof.Linked (Held)
open FullPostFeed (Full FromRun)
open FullPostFeed.Example (posts server seen shown)
open LateSelectionProof.Examples (V idOf)

variable {A : Type}

/-- **The components of the case**, the same at each moment. -/
def full (c : Case) : Full (AttachProof.Query Float) V A where
  flag _ _ _ := true
  leaves _ := ReplyFeedProof.live c
  fetches _ := ReplyFeedProof.fetches c
  query _ := ReplyFeedProof.query
  part _ := ReplyFeedProof.part c
  sched _ _ := { unstable := RunnerComposition.sortKeys }
  dropped _ _ := false
  sorts _ := ReplyFeedProof.sorts c
  enter _ _ := c.query
  back q _ := q
  read := seen

/-- Its run is that of the case. -/
theorem same_run (c : Case) (h : ServerProof.History (Held A) Built) (q : ServerProof.Query (Held A)) : (full c).run h q = ran_ c := rfl

/-- `ReplyFeed.other_posts_in_the_feed` explains the statements. -/
theorem parent_feed : posts (full parentAhead).stages 0 = some [1, 2] := by decide +kernel
theorem reply_feed : posts (full replyMore).stages 0 = some [3, 2] := by decide +kernel
theorem less_feed : posts (full parentLess).stages 0 = some [2, 3] := by decide +kernel
theorem videos_feed : posts (full withoutVideos).stages 0 = some [1, 2] := by decide +kernel

/-- **The run behind a feed of a case is the one that the report is about.** -/
theorem behind (c : Case) {ids : List Nat} {ps : List (String × List Nat) × List Nat × List Nat} (some_ : ids ≠ []) (e : posts (full c).stages 0 = some ids) (r : through c = some ps) :
    ∃ v outs t f, FullPostFeed.Example.answer (full c).stages 0 = .ok (v, outs) t ∧
      v = .ok (ServerProof.respondV (PathProof.Method.plain.header (server (full c).stages).server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧
      tweets f.items = ids ∧ ∃ h t₁ q r₀ t₀, FromRun OuterComposition.Example.U (full c) (server (full c).stages) h t₁ f q r₀ ∧ ran_ c = .ok (StageProof.ResponseV r₀, []) t₀ ∧
        Report.ids ⟨turns t₀, r₀.selected.map see, r₀.filtered.map idOf⟩ = ps := by
  obtain ⟨v, outs, t, f, done, shows, ids, h, t₁, q, r₀, R⟩ := shown (full c) some_ e
  obtain ⟨u, t₀, ran⟩ := R.ran
  have ran : ran_ c = .ok (StageProof.ResponseV r₀, []) t₀ := ran
  unfold through at r
  rw [report_is c ran rfl] at r
  exact ⟨v, outs, t, f, done, shows, ids, h, t₁, q, r₀, t₀, R, ran, Option.some.inj r⟩
end ReplyFeedProof
