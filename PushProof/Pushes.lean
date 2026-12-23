import PushProof.World

/-!
How the examples run the selector, and what they look at.
-/
namespace PushProof.Example
open BlenderProof
open Small ServerProof

/-- What stands inside a push item: the kind and the ID of a payload, or that the text made it. -/
def inside : List V → String × Int
  | [.load t] => (t.kind, t.id)
  | _ => ("made", 0)

/-- The push items in the evaluator's value for a run, selected or not, or `none` if there is no value. -/
def pushes (T : Texts) (s : Setting) (cs : List I) : Option (List (String × Int)) := match result (runM T (reads s) 1000 query cs) with
  | .ok v => some ((pushArgs v).map inside)
  | .error _ => none

/-- Nine posts, three ads and modules, without a push item. -/
def bare : List I := BlenderProof.Example.feed.filter fun i => match i.item with | .other t => t.kind != "PushToHome" | _ => true

/-- The names of the ads blenders, and one that the selector does not know. -/
def blenders : List String := ["slot_spread", "safe_gap", "partition_organic_low_risk", "multi_risk", "least_movement", "time_gap", "an unknown name"]

end PushProof.Example
