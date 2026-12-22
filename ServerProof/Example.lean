import ServerProof.Model
import ServerProof.Edited

/-!
One server that the kernel can run, with the parsed runner behind it. It shows that the theorems are about something,
and what happens at their edges: test users, slow profiles, a hung trace call, and edited text.
-/
namespace ServerProof.Example
open Bridge (Rs)
open ForYou
open StageRunner (ofPipeline ofSources)
open RunnerProof (Crew)
open RunnerComposition (teamOf sortKeys sortKeys_sorts)

abbrev Q := Query Nat
abbrev C := FeedItem Nat
abbrev K := StageRunner.Part Q C

/-- A post. One with a head asks for a card. -/
def post (id : Nat) (head : Bool := true) : Entry.Post :=
  { tweetId := id, underTheHood := if head then some ⟨none, "m", [⟨"like", 1, 1⟩]⟩ else none }

/-- One source finds two posts with heads around an item of another kind, and a post without heads. A filter drops post 9. -/
def pipeline : Delivery.Pipeline Q C where
  sources := [{ run := fun _ => some [⟨0, .post (post 1)⟩, ⟨1, .other 8⟩, ⟨2, .post (post 2)⟩, ⟨3, .post (post 9)⟩, ⟨4, .post (post 3 false)⟩] },
    { run := fun _ => none }]
  filters := [{ run := fun _ cs => cs.partition fun c => match c.item with | .post p => p.tweetId != 9 | _ => true }]
  selector := { run := fun _ cs => (cs, []) }
  resultSize _ := 10

/-- The hydrators of the pipeline, sorted by a function that the kernel can run. -/
def crew : Crew Q C K where
  team _ := teamOf pipeline fun _ => false
  sched _ := { unstable := sortKeys }

structure Setting where
  /-- What the profile service does. -/
  viewer : Remote (Option Entry.ViewerData) := .returns 10 false (some {})
  /-- What Jetfuel does for the trace frame. -/
  trace : Remote (Option (Option String)) := .returns 4 false (some (some "trace"))
  /-- What it does for the card of post 1. -/
  card : Remote (Option (Option String)) := .returns 299 false (some (some "card"))
  /-- Frames on posts, not rows. -/
  supplementary : Bool := false

/-- The card for post 2 is answered with an error if `s` says nothing else. All switches are on. -/
def services (s : Setting := {}) : Services Nat K where
  viewer _ _ := s.viewer
  revived _ _ := .returns 3 false (some (some 5))
  jetfuel route body _ _ := if route = Entry.traceRoute then s.trace else if body = "1" then s.card else .hangs
  stages := onRunner (fun _ => ofPipeline pipeline []) (fun _ => ofSources pipeline.sources false) (fun _ => crew)
  clock _ := some 1000
  predictionId _ := 4
  requestId n _ := n
  matched _ _ := 0
  override x _ _ := x + 1
  toParams x := x
  flags _ := ⟨{ underTheHood := true, underTheHoodFrame := true, postHeadsCard := true, supplementaryFrame := s.supplementary }, false, false⟩
  viewerDefault := {}
  datacenter := "dc"
  decider := 0
  decide _ _ := 0
  isShadow _ _ := false
  timeZone _ := 0
  networkType _ := 0
  nonZero := Entry.nonZero
  context s := if s = "background" then .backgroundFetch else .other
  cardBody p _ _ := if Entry.wantsCard (.post p) then some (if p.tweetId = 1 then "1" else "2") else none
  traceBody _ := "stages"
  forceSample x := x
  traceInfo x := x
  traceHeader x := x
  strato _ := none
  cursor _ := none
  summary _ := some 7
  finishTrace x := x
  wireTrace x := x + 1
  timeline _ _ := 3
  serialize x := some x

theorem crew_sorts : crew.Sorts := fun _ => sortKeys_sorts

/-! ## Reading an outcome -/

inductive Shown
  | post (id : Nat) (card : Option String)
  | frame (route payload : String) (occurrence : Nat)
  | other
  deriving DecidableEq, Repr

def shown (i : C) : Int × Shown := (i.position, match i.item with
  | .post p => .post p.tweetId (p.supplementaryFrame.map (·.payload))
  | .frame f => .frame f.route f.payload f.occurrence
  | _ => .other)

inductive Got
  | items (is : List (Int × Shown))
  | flag (b : Bool)
  | value
  | refused
  | panicked
  | silent
  | stuck
  deriving DecidableEq, Repr

/-- What a method returned, and the calls of the server. -/
def got (o : Out (Event Nat K) Empty (V Nat × List (V Nat))) : Got × List String :=
  let calls (t : History Nat K) := t.filterMap fun | .call c => some c.name | .stage _ => none
  let look (v : V Nat) : Got := match asItems v with | .some is => .items (is.map shown) | .none => .value
  match o with
  | .ok (v, _) t => (match v with
      | .ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)) => look v
      | .ok (.struct "ForYouFeedOutput" ((_, v) :: _)) => look v
      | .ok (.struct "RequestContext" [_, (_, .struct _ fs), _]) => (match lookup "in_network_only" fs with | .some (.bool b) => .flag b | _ => .value)
      | .struct "ViewerData" fs => (match lookup "allow_for_you_recommendations" fs with | .some (.some (.bool b)) => .flag b | _ => .value)
      | .err _ => .refused
      | _ => .value, calls t)
  | .panic t => (.panicked, calls t)
  | .never t => (.silent, calls t)
  | .stuck => (.stuck, [])

/-- A request to the text of `get_for_you_feed`. -/
def request (s : Setting) (p : Entry.ProtoQuery) (f : Rs := Src.forYouHandler) : Got × List String :=
  got (run ((services s).world 5) f [(services s).server, requestV 1 (some p) none] [])

abbrev buildNames := ["get_viewer_data_with_fields", "fetch", "SystemTime::now", "match_recipient", "generate_request_id", "resolve_request_id",
  "SystemTime::now"]

end ServerProof.Example
