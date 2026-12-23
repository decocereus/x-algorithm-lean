import OuterFilterProof.Enable
import OuterSourceProof.Decode
import BlenderProof.Eval

/-!
One outside world for the three groups of texts of For You.

The seven sources, the three filters and the selector were run by three evaluators, each with its own `Reads`. Those could contradict each other: one could say that an item is an ad and another that
it is a survey. Then a server could satisfy all three files and still be no server of the release. Here the sources write an item, and everything after them reads that item.

* `World D` has the outside of the selector, with the law that it finds the kind of item that a source wrote (`named`).
* `World.filters` is the outside of the filters, and it is defined by the rest. An item is an ad if the selector takes it for one. A switch is what the selector gets for it. `has_avoid`,
  `should_drop_bsr_low` and `should_drop_handle` are X's texts, which the ads blenders call too.
-/
namespace OuterComposition
open Bridge (Rs)
open BlenderProof (runText eval published functions result)

variable {X : Type}

/-- **What is outside the texts of one request.** `D` says how the sources write their items. -/
structure World (D : OuterSource.Reads X) where
  /-- The outside of `BlenderSelector` and the ads blenders. -/
  blender : BlenderProof.Reads X
  /-- `post_id` and `author_id` of an ad. -/
  ad : X → OuterFilter.Ad
  /-- `RequestContext::parse` -/
  context : String → String
  /-- An item keeps its kind on the way from a source to the selector. -/
  named : ∀ tag v, blender.kind (D.hold tag v) = tag

variable {D : OuterSource.Reads X}

def truth : BlenderProof.Val X → Bool | .bool b => b | _ => false
/-- A panic, or a run without an end, counts as `false`. -/
def said : BlenderProof.Res (BlenderProof.Val X) → Bool | .ok v => truth v | .error _ => false

/-- A function of `ads/util.rs`, from its text if the ads blenders have it. `should_drop_keyword` is not among them, as only the filter calls it. -/
def World.asks (W : World D) (f : String) (vs : List (BlenderProof.Val X)) : Bool := match functions "util" f with
  | some (file, text) => said (result (runText (eval published W.blender 100) "" file text vs))
  | none => truth (W.blender.function f vs)

/-- **What the filters read, from the same world.** -/
def World.filters (W : World D) : OuterFilter.Reads X where
  ad x := if W.blender.kind x = "Item::Ad" then some (W.ad x) else none
  avoid p := W.asks "has_avoid" [.seen p]
  refuses f x p := W.asks f [.load x, .some (.seen p), .none]
  flag q p := truth (W.blender.method "get" (W.blender.field (.query q) "params") [.tag p])
  context := W.context

end OuterComposition
