import OuterCompositionProof.Example

/-!
What becomes of the items in `Example.server`, from the join to the cut. The kernel runs the texts of the seven sources, of the filters and of the selector with its ads blender, each on what the one
before it gave. `Flow` says that a finished request is this.
-/
namespace OuterComposition.Example
open ServerProof (Query FeedItem)
open WiringProof PathProof
open StageProof (sourceCall)
open OuterSource (Kind)
open BlenderProof (published runSelector)
open ForYou
open Bridge (Rs)

def asked (pushed : Option Nat) (served : List Nat := []) : Query Z := OuterFilter.Small.queryOf (.other ⟨"", 0, 0, 0⟩) served pushed

/-- What `ScoredPostsSource` gives when Phoenix selected the candidates of `c`: a post for each, and then the carousel. -/
def phoenix_ (c : Case) : List (FeedItem Z) :=
  c.candidates.map (fun x => ⟨0, .post { tweetId := x.tweetId, authorId := x.authorId, inReplyToTweetId := x.inReplyToTweetId.getD 0, ancestors := x.ancestors, ancestorUsers := x.ancestorUsers, brandSafetyVerdict := 1 }⟩) ++
    if c.video.isEmpty then [] else [⟨0, .other (.carousel (c.video.map fun id => { tweetId := id }))⟩]

/-- Kind and ID. -/
def shown (i : FeedItem Z) : String × Int := match i.item with
  | .post p => ("Item::Post", p.tweetId) | .frame f => ("Item::Frame", f.occurrence) | .other x => ((thing x).kind, (thing x).id) | .unset => ("", 0)

/-- Texts that may be edited. -/
structure Texts where
  sources : Kind → Rs := Kind.text
  filters : OuterFilter.Texts := OuterFilter.file
  organic : Rs := OuterFilter.Src.organic
  selector : BlenderProof.Texts := published

/-- `server` with the text of a source edited. The filters and the selector do not touch the join. -/
def join (c : Case) (T : Texts) : Live Z := OuterSource.withTexts T.sources forms (fun _ _ => clients c) false (base c)

structure Stages where
  /-- What the filters took out, before and after the selector. -/
  filtered : List (String × Int)
  /-- How many items the selector left out. -/
  left : Nat
  /-- What the third filter gave, before the cut. -/
  whole : List (String × Int)
  deriving DecidableEq, Repr

/-- The first 48. -/
def Stages.response (r : Stages) : List (String × Int) := r.whole.take 48
def Stages.has (r : Stages) (kind : String) (id : Int) : Bool := r.response.contains (kind, id)

def gives {α : Type} : OuterFilter.Ran α → Option α | .gives a => some a | _ => none

/-- A filter of the two before the selector, if it is on. -/
def filter (c : Case) (T : Texts) (on : Bool) (text : Rs) (q : Query Z) (cs : List (FeedItem Z)) : Option (List (FeedItem Z) × List (FeedItem Z)) :=
  if on then gives (OuterFilter.runFilter T.filters (world c).filters text (OuterFilter.enough cs) q cs) else some (cs, [])

/-- **From the join to the third filter**, each text on what the one before it gave. -/
def stages (c : Case) (q : Query Z) (T : Texts := {}) : Option Stages :=
  match ((join c T).outerRun []).fetches.join ((forYou.sources.tail.filter ((outer c).on · q)).map (sourceCall q)) [] with
  | .ok rs _ => do
    let a ← filter c T (OuterFilter.organicOn (world c).filters q) T.organic q (merged (some (phoenix_ c) :: rs))
    let b ← filter c T (OuterFilter.pushOn q) OuterFilter.Src.push q a.1
    match runSelector T.selector (blender c) 1000 q b.1 with
    | .ok out =>
      let l ← filter c T (OuterFilter.adjacentOn (world c).filters q) OuterFilter.Src.adjacent q out.items
      some ⟨(a.2 ++ b.2 ++ l.2).map shown, out.left.length, l.1.map shown⟩
    | .error _ => none
  | _ => none

/-- Posts of the answer. -/
def posts (r : Option Stages) : Option (List Int) := r.map fun r => (r.response.filter (·.1 = "Item::Post")).map (·.2)
/-- Whether the answer has the pushed post as a push item, and as a post. -/
def forms_ (r : Option Stages) (id : Int) : Option (Bool × Bool) := r.map fun r => (r.has "Item::PushToHome" id, r.has "Item::Post" id)

end OuterComposition.Example
