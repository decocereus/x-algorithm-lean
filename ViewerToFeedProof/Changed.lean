import ViewerToFeedProof.Example

/-! Negative controls: which links the difference between the viewers rests on. -/
namespace ViewerToFeed
open OuterComposition.Example (Thing)

/-- **`enter` that does not look at the request**, as in `FullPostFeed.Example.full`: every query is one for the viewer 5. It is not X's. -/
def fixed : FullPostFeed.Full (AttachProof.Query Float) LateSelectionProof.Examples.V Thing := { viewed table silent with enter := fun _ _ => entered silent 5 [] }
/-- The same table, and nobody asks it. It is not X's, where the hydrator is always on. -/
def unasked : Graph := { table with asked := false }
/-- Another table: 5 muted the account 1 and not 7. -/
def changed : Graph := { muted := fun n => if n = 5 then .ok [1] else .ok [] }

/-- **With a fixed `enter` the viewer 9 gets the feed of 5.** Handler, server, services and posts are the same as for `feed_nine`. -/
theorem fixed_feed : feedOf fixed.stages 9 = some [1, 2] := by decide +kernel
/-- **Without the lookup the viewer 5 gets 6**, by a muted author. The `viewer_id` alone removes nothing. -/
theorem unasked_feed : feedOf (viewed unasked silent).stages 5 = some [6, 1, 2] := by decide +kernel
/-- **With another answer for 5 the same message gets another feed.** -/
theorem changed_feed : feedOf (viewed changed silent).stages 5 = some [6] := by decide +kernel

end ViewerToFeed
