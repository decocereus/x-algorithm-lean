import FeedLimitProof.Switches
import OuterCompositionProof.Finished
import OuterCompositionProof.Timeline

/-!
A server that can add cards and a trace frame, for requests that the kernel runs.

It is the server of `OuterCompositionProof/Example.lean` with three changes, and X's texts stay as they are. Its switches can be overridden, and each starts at the default of `params/param.rs`. The posts of Phoenix have a
top head, as they have when VMRanker answers. Jetfuel answers in time, and there is a trace. The last three are assumptions about services that are not in the release.
-/
namespace FeedLimit.Example
open ServerProof (Query FeedItem requestV Services Remote tweets)
open WiringProof PathProof
open OutputProof.Linked (Held)
open SharedTimeline (liveLinked pairOf serverOf server_met askedIn)
open OuterComposition (FromTexts Agrees assembled ends)
open OuterComposition.Example
open ForYou

/-- The switches that an override can set, with their names in `params/param.rs` and one bit each. -/
def keys : List (String × Nat) := [("rust_home_mixer_enable_under_the_hood", 1), ("rust_home_mixer_enable_under_the_hood_frame", 2), ("rust_home_mixer_enable_post_heads_card", 4),
  ("rust_home_mixer_enable_post_heads_supplementary_frame", 8)]

/-- Which bits are set. A switch value is a `Thing`, whose ID nothing else reads. -/
def bits (x : Z) : Nat := match x with | .other t => t.id.toNat | _ => 0
def on (x : Z) (b : Nat) : Bool := bits x / b % 2 == 1

/-- `override_fs`: the last value counts. An unknown name changes nothing. -/
def set (x : Z) (key value : String) : Z := match keys.lookup key with
  | some b => .other ⟨"", (if value = "true" then (if on x b then bits x else bits x + b) else if on x b then bits x - b else bits x : Nat), 0, 0⟩
  | none => x

/-- **The services of the server.** With no override every switch is as published: the four are off and ranking is on. -/
def services : Services Z Built := { OutputProof.Linked.base caller with
  override := set
  flags := fun x => ⟨{ underTheHood := on x 1, underTheHoodFrame := on x 2, postHeadsCard := on x 4, supplementaryFrame := on x 8 }, false, false⟩
  jetfuel := fun _ _ _ _ => .returns 10 false (some (some "payload"))
  summary := fun _ => some caller
  cardBody := fun p _ _ => if Entry.wantsCard (.post p) then some "body" else none }

/-- Phoenix, whose candidates have a head that adds to their score. -/
def headed (c : Case) : Works (Query Z) Z := { inner c with
  source := fun k _ => some (if k.type = "PopularPostsSource" then c.candidates.map fun x => .candidate { x with topHeads := [⟨"like", 1, 1⟩] } else []) }

def site_ (c : Case) : Site Z := { site c with
  servers := { OutputProof.Linked.servers caller with base := services }
  inner := fun _ => headed c
  innerRun := fun _ => calmRun (headed c) }

def base_ (c : Case) : Live Z := serverOf U (fun _ => noReplies) (site_ c)

theorem base_sound (c : Case) : (liveLinked U (base_ c)).Sound ∧ ReplyProof.Pair.InPhoenix (fun _ => pairOf U noReplies) (liveLinked U (base_ c)) := by
  refine server_met (U := U) (K := fun _ => noReplies) (s := site_ c) (fun _ q => ?_) (fun _ k q e => ?_) (fun _ k q e => ?_) (fun _ k mk _ q cs o => ?_) fun _ _ _ _ _ _ h => h
  · exact conditions c.adjacent q.isBottomRequest (rest_ c scoredPosts q) c.look c.posts c.ads c.prompts c.answers c.video
  · show (SharedTimeline.Example.text _ _ _ k).getD false = _
    unfold SharedTimeline.Example.text condition
    rw [e]
    exact ReplyProof.Example.text_thunder _ _ _
  · show (SharedTimeline.Example.text _ _ _ k).getD false = _
    unfold SharedTimeline.Example.text condition
    rw [e, ReplyProof.Example.text_reader]
    exact (Bool.and_false _).symm
  · exact congrArg _ (ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs o)

/-- **The server**, with the texts of the sources, the filters and the selector. -/
def hooded (c : Case) : Live Z := assembled (fun _ => world c) (fun _ _ => clients c) 1000 (base_ c)

/-- **It meets every assumption of `request_limits`.** -/
theorem met (c : Case) : (liveLinked U (hooded c)).Sound ∧ FromTexts forms (fun _ => world c) (hooded c) ∧ ReplyProof.Pair.InPhoenix (fun _ => pairOf U noReplies) (liveLinked U (hooded c)) ∧
    SharedTimeline.Quiet (hooded c) := by
  have b := base_sound c
  have m := OuterComposition.assembled_meets (W := fun _ => world c) (C := fun _ _ => clients c) (n := 1000) (s := liveLinked U (base_ c)) b.1 fun _ => agrees c
  have z : SharedTimeline.Quiet (base_ c) := SharedTimeline.server_quiet (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨m.1, ⟨m.2.sources, m.2.filters, m.2.selector⟩, b.2, ⟨z.outer, z.inner⟩⟩

/-- Its query hydrators keep the switches, as `off_for_request` assumes. -/
theorem keeps (c : Case) : KeepsSwitches (hooded c) := fun _ _ _ _ _ _ => rfl

/-- **Its switch service turns nothing on by itself.** So `off_for_request` applies to the plain methods, and to a debug method without overrides. -/
theorem off_alone (c : Case) (i : Entry.SwitchInputs) (h : ServerProof.History Z Built) :
    let S := (liveLinked U (hooded c)).server; (S.flags (S.toParams (S.overridden (S.matched i h) []))).flags.underTheHood = false := by
  show on caller 1 = false
  decide +kernel

/-! ## Requests -/

/-- The three switches that both additions need. -/
def cards : List (String × String) := [("rust_home_mixer_enable_under_the_hood", "true"), ("rust_home_mixer_enable_under_the_hood_frame", "true"), ("rust_home_mixer_enable_post_heads_card", "true")]
/-- Two of them. With these there is a trace frame and no card. -/
def traceOnly : List (String × String) := cards.take 2
def onPosts : List (String × String) := cards ++ [("rust_home_mixer_enable_post_heads_supplementary_frame", "true")]

/-- The method `e` from its text, for this viewer. Only the debug methods have overrides (`Method.given`). -/
def ask (c : Case) (e : Method) (os : List (String × String) := []) (viewer : Nat := 5) :=
  ends U e [] (ServerProof.run ((liveLinked U (hooded c)).server.world 6) e.text [(liveLinked U (hooded c)).server.server, requestV caller (some { viewerId := viewer }) (e.given os)] [])

/-- The items of a plain response. -/
def feedOf (c : Case) (e : Method) (os : List (String × String) := []) (viewer : Nat := 5) : Option (List (String × Int)) :=
  match ask c e os viewer with | .ok (v, _) _ => itemsIn v | _ => none

/-- The entries of a URT response: ID, sort index and the posts that it shows. -/
def entriesOf (c : Case) (e : Method) (os : List (String × String) := []) (viewer : Nat := 5) : Option (List (String × Int × List Int)) :=
  match ask c e os viewer with
  | .ok (.ok (.struct "Response" ((_, .struct _ ((_, .con "bytes" (.ext (.timeline v))) :: _)) :: _)), _) _ => entries v
  | _ => none

/-- How many items, posts and frames. -/
def sizes (r : Option (List (String × Int))) : Option (Nat × Nat × Nat) := r.map fun is => (is.length, (is.filter (·.1 = "Item::Post")).length, (is.filter (·.1 = "Item::Frame")).length)

end FeedLimit.Example
