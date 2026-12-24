import FullPostFeedProof.Example

/-! Negative controls: what the feed of `Copies.lean` rests on. -/
namespace FullPostFeed.Example
open PhoenixSelectionProof.Examples (Case copies)

/-- `copies` for a viewer who muted nobody. -/
def heard : Case := { copies with muted := [] }
/-- `copies` when the visibility service drops nothing. -/
def visible : Case := { copies with rows := copies.rows.map fun r => { r with hide := false } }

/-- **An answer that only a full post carries reaches the feed.** Nothing about For You changes, and the server's candidates have the same fields. If the author of 6 is not muted, 6 is first by its score.
If the visibility service drops nothing, 4 is last. So the feed follows the filters that ran on full posts. -/
theorem follows_full : posts (full heard).stages 0 = some [6, 1, 2] ∧ posts (full visible).stages 0 = some [1, 2, 4] := by decide +kernel

/-- **A server that hands on another list of the same run shows other posts.** With the removed posts in place of the selected ones the feed has 1, 5, 30, 6 and 4. The texts of For You do not stop
that. So the conclusion rests on `run_pipeline` reading `selected_candidates`. -/
theorem wrong_list : posts (removed (full copies).stages) 0 = some [1, 5, 30, 6, 4] := by decide +kernel

end FullPostFeed.Example
