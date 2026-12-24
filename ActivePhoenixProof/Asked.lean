import ActivePhoenixProof.Cases

/-!
Which components are on, and which services the two scorers ask.

The history of the whole run has the calls of the runner. The calls that a scorer makes to a service are not in it, because `FiveProof.ran` drops them. So the parsed loop over the five
scorers is run here once more, on the four posts that are left, with the same query and the same answers. **This is another evaluation and not the run of `Run.lean`.** The posts that it gives
are those that the selector got there.
-/
namespace ActivePhoenixProof.Examples
open WiringProof (phoenix)
open FiveProof (Whole)
open AttachProof.Examples (Ask asks)

/-- What the parsed `enable` of the scorers and of the late filters says to the query of `active`. -/
theorem active_on : (phoenix.scorers.filter (on active · active.query)).map (·.type) = ["PhoenixScorer", "VMRanker"] ∧
    (phoenix.postFilters.filter (on active · active.query)).map (·.type) = ["VFFilter", "AncillaryVFFilter", "DedupConversationFilter"] ∧
    phoenix.scorers.map (·.type) = ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"] := by decide +kernel

/-- The posts of `active` that the early filters leave, by their places. -/
def stayed : List Row := [0, 1, 5, 6].filterMap (active.rows[·]?)
/-- The scorer stage alone: the posts after it, and who was asked. -/
def Case.asked (c : Case) : Option (List Seen × List Ask) := match c.outer.stage5 ⟨false, false⟩ c.query (stayed.map Row.whole) {} with
  | .ok (.list vs) h => some (vs.map see, asks h)
  | _ => none

theorem active_asked : active.asked = some (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.875), (4, 0.5, 0.75)], [.home, .ranker]) ∧
    rankingOff.asked = some (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)], [.home]) ∧ bothOff.asked = some (bare [2, 1, 3, 4], []) := by decide +kernel
end ActivePhoenixProof.Examples
