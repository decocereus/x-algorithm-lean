import ActivePhoenixProof.Met
import ActivePhoenixProof.Run
import FullPostFeedProof.Example

/-!
The request of `ActivePhoenixProof.Examples` behind the same For You server. Its posts arrive without a score. `PhoenixScorer` and `VMRanker` are on, and their parsed texts write the scores.

What Phoenix predicts and the rows of the ranker are made up, as there.
-/
namespace FullPostFeed.Scored
open ServerProof (History tweets)
open WiringProof (Built)
open OutputProof.Linked (Held)
open LateSelectionProof.Examples (V idOf)
open ActivePhoenixProof.Examples (Case active ran_ see scores predictions turns turn choice report_is active_report)
open FullPostFeed.Example (posts answer server seen shown)

variable {A : Type}

/-- **The components of the case**, the same at each moment. As in `Example.full`, the query of the run is that of the case. -/
def full (c : Case) : Full (AttachProof.Query Float) V A where
  flag _ _ _ := true
  leaves _ := ActivePhoenixProof.Examples.live c
  fetches _ := ActivePhoenixProof.Examples.fetches c
  query _ := ActivePhoenixProof.Examples.query c
  part _ := ActivePhoenixProof.Examples.part c
  sched _ _ := { unstable := RunnerComposition.sortKeys }
  dropped _ _ := false
  sorts _ := ActivePhoenixProof.Examples.sorts c
  enter _ _ := c.query
  back q _ := q
  read := seen

/-- Its run is the one that `ActivePhoenix` is about. -/
theorem same_run (c : Case) (h : History (Held A) Built) (q : ServerProof.Query (Held A)) : (full c).run h q = ran_ c := rfl

/-- **The feed has 3 and then 2.** The posts came as 2, 1, 30, 1, 5, 3, 4. -/
theorem scored_feed : posts (full active).stages 0 = some [3, 2] := by decide +kernel

/-- **The run behind the feed called both scorers**, and its response has the scores that `VMRanker` wrote. The calls are those in the history of that run. -/
theorem scored_shown : ∃ v outs t f, answer (full active).stages 0 = .ok (v, outs) t ∧
    v = .ok (ServerProof.respondV (PathProof.Method.plain.header (server (full active).stages).server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧
    tweets f.items = [3, 2] ∧ ∃ h t₁ q r₀ t₀, FromRun OuterComposition.Example.U (full active) (server (full active).stages) h t₁ f q r₀ ∧
      ran_ active = .ok (StageProof.ResponseV r₀, []) t₀ ∧
      turns t₀ = turn "PhoenixScorer" (ActivePhoenixProof.Examples.bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)]) ++
        choice (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.875), (4, 0.5, 0.75)]) ∧
      r₀.selected.map see = scores [(3, 0.0625, 0.875), (2, 0.125, 0.5)] ∧ r₀.filtered.map idOf = [1, 5, 30, 4, 1] := by
  obtain ⟨v, outs, t, f, done, shows, ids, h, t₁, q, r₀, R⟩ := shown (full active) (by decide) scored_feed
  obtain ⟨u, t₀, ran⟩ := R.ran
  have ran : ran_ active = .ok (StageProof.ResponseV r₀, []) t₀ := ran
  have is := Option.some.inj ((report_is active ran rfl).symm.trans active_report)
  exact ⟨v, outs, t, f, done, shows, ids, h, t₁, q, r₀, t₀, R, ran, congrArg ActivePhoenixProof.Examples.Report.calls is, congrArg ActivePhoenixProof.Examples.Report.response is,
    congrArg ActivePhoenixProof.Examples.Report.removed is⟩

end FullPostFeed.Scored
