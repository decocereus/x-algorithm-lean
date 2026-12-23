import OuterCompositionProof.Request
import OuterSourceProof.Example
import BlenderProof.Small

/-!
A server in which one item is the same thing for the sources, the filters, the selector and the timeline.

X's texts are the four handlers, both pipelines, `ScoredPostsSource`, the other seven sources of For You, its three filters, `BlenderSelector` with its ads blenders, and the two conversions. The other
components and all clients are made up. `Case` is what differs between the examples: how many posts Phoenix has, the ads and prompts of the clients, what the service knows of the pushed post, whether post 7
answers post 6, and the videos of the carousel.
-/
namespace OuterComposition.Example
open ServerProof (Query FeedItem requestV)
open WiringProof PathProof RouteProof
open StageProof (sourceCall)
open OutputProof.Linked (Held Rest settled)
open OuterSource (Clients Kind)
open OuterSource.Example (Look)
open SharedTimeline (Knobs askedIn pairOf liveLinked serverOf server_met)
open BlenderProof (published nat opt fieldOf)
open ForYou

/-- An item that is no post and no frame: its variant, and what its source wrote. -/
structure Thing where
  kind : String
  id : Int := 0
  author : Int := 0
  /-- The place that an ad wishes for. -/
  place : Int := 0
  deriving DecidableEq, Repr

abbrev Z := Held Thing

/-- One item, read by everyone. A carousel has the ID of its first video. -/
def thing : Z → Thing
  | .other t => t
  | .carousel ps => { kind := "Item::VideoCarousel", id := (ps.head?.map (·.tweetId)).getD 0 }
  | _ => ⟨"", 0, 0, 0⟩

structure Case where
  look : Look := .found
  /-- Phoenix has the posts 1, 2, … of the accounts 1001, 1002, … -/
  posts : Nat := 7
  /-- ID, author and place of each ad. -/
  ads : List (Int × Int × Int) := [(100, 900, 1), (101, 1003, 4)]
  prompts : Nat := 1
  /-- `EnableAdAdjacentServedFilter`, which is off as published. -/
  adjacent : Bool := false
  /-- Post 7 answers post 6. -/
  answers : Bool := false
  /-- The videos of Phoenix's carousel. -/
  video : List Nat := []
  deriving Repr

/-- The candidates of Phoenix. -/
def Case.candidates (c : Case) : List Entry.Candidate := (List.range c.posts).map fun i =>
  let plain : Entry.Candidate := { tweetId := i + 1, authorId := 1001 + i, brandSafetyVerdict := some 1 }
  if c.answers && i == 6 then { plain with inReplyToTweetId := some 6, ancestors := [6], ancestorUsers := [1006] } else plain

/-! ## The one world -/

def forms : OuterSource.Reads Z where
  hold tag v := .other (match v with
    | .struct "Ad" [(_, .int id), (_, .int author), (_, .int place)] => { kind := tag, id, author, place }
    | .struct _ ((_, .int id) :: _) => { kind := tag, id }
    | _ => { kind := tag })
  post v := match v with | .struct _ ((_, .int id) :: _) => { tweetId := id.toNat } | _ => {}
  dsp _ := { google := none }
  enabled _ _ := false
  cursor _ := .unit
  history _ := []

abbrev V := BlenderProof.Val Z

/-- As `BlenderProof.Small.field`, on these items. -/
def field (v : V) (f : String) : V := match v with
  | .load x => match f with
    | "insert_position" => .int (thing x).place true
    | "impression_id" => .int (thing x).id true
    | "keywords" => .list []
    | "ad_adjacency_control" => .some (.struct "Control" [("handles", .list []), ("risk", .tag "BrandSafetyRiskLevel::BsrMedium"), ("keywords", .list [])])
    | _ => .unit
  | .query _ => if f = "params" then .struct "Params" [] else .unit
  | _ => .unit

def method (c : Case) (m : String) (v : V) (as : List V) : V := match m, v, as with
  | "brand_safety_verdict", .seen p, [] => .tag s!"BrandSafetyVerdict::{BlenderProof.Small.verdict p.brandSafetyVerdict}"
  | "brand_safety_risk", .struct _ fs, [] => (fieldOf "risk" fs).getD .unit
  | "get", .struct "Params" _, [.tag p] => match p with
    | "AdsBlenderType" => .str "slot_spread"
    | "VideoCarouselPosition" => nat 6
    | "EnableOrganicSameAuthorAdFilter" => .bool true
    | "EnableAdAdjacentServedFilter" => .bool c.adjacent
    | _ => .unit
  | "is_ads_only_timeline", _, [] => .bool false
  | "keywords", .struct _ _, [] => .none
  | _, _, _ => .unit

/-- Every ad is kept, and `frames::plan` puts each frame at its occurrence. -/
def function (f : String) (as : List V) : V := match f, as with
  | "tokenize_tweet_text", _ => .struct "TokenSequence" [("words", .list [])]
  | "ad_keywords", _ | "tokenize_ad_keywords", _ => .none
  | "UserAdLoad::for_request", _ => .struct "UserAdLoad" [("keep_rate", .flt 10 true), ("spacing", .none), ("even_spread", .bool false), ("first_slot", nat 0), ("protect_first", .bool false),
      ("seed", nat 0), ("state", .none), ("page", .none)]
  | "frames::plan", [.list fs, _] => .list (fs.map fun f => .tup [nat (match f with | .frame f => f.occurrence | _ => 0), f])
  | "dropped_ad", _ | "adjacency_drop", _ => .tag "DroppedAd"
  | "serving_limitation", _ => .str ""
  | "unit_hash", _ => .flt 0 true
  | _, _ => .unit

def blender (c : Case) : BlenderProof.Reads Z where
  kind x := (thing x).kind
  field := field
  method := method c
  function := function
  literal m e := m * 10 / 10 ^ e
  float op _ a b := BlenderProof.Small.tenths op a b
  floatOrder _ a b := some (compare a b)
  convert _ a := a
  finite _ _ := true
  truncate _ a := a / 10

/-- The sources and the selector agree on every item, by `named`. -/
def world (c : Case) : World forms where
  blender := blender c
  ad x := ⟨(thing x).id, (thing x).author⟩
  context s := if s = "launch" then "RequestContext::Launch" else "RequestContext::Other"
  named tag v := by
    show (thing (.other _)).kind = tag
    dsimp only [thing]
    split <;> rfl

/-- The timeline reads the same items. -/
def shownAs (t : Thing) : OutputProof.Kind Z :=
  if t.kind = "Item::Ad" then .ad {
      postId := t.id, impression := .nat 171, hex := "ab", prints := by decide +kernel, authorId := .int t.author, skan := .none, salesCta := .bool false,
      quickPromote := .none, externalBrowser := .none, overlayOnFirst := .none, spineClicks := .none }
  else if t.kind = "Item::PushToHome" then .push { tweetId := t.id.toNat }
  else .survey .unit

def U : Rest Thing := { label := some, kind := shownAs, outside := fun _ => OutputProof.Example.plain }

def clients (c : Case) : Clients where
  ads _ _ := .gave (.ok (c.ads.map fun (i, a, p) => .struct "Ad" [("id", .int i), ("author", .int a), ("place", .int p)]))
  recommend _ := .gave (.ok ([.int 31, .int 32, .int 33, .int 34], .unit))
  injections _ := .gave (.ok (List.replicate c.prompts (.str "prompt")))
  serialize v := .ok v
  core ids := match c.look with
    | .found => .gave (ids.map fun i => (i, .ok (some { author := 12 })))
    | .missing => .gave (ids.map fun i => (i, .ok none))
    | .absent => .gave []
    | .failed => .gave (ids.map fun i => (i, .error (.str "down")))
    | .panics => .panics
    | .never => .never
  replies _ _ _ _ := .gave (.ok [])
  strato _ _ _ := .gave (.ok (some ("card", 80)))
  jetfuel _ _ _ := .gave (.error (.str "down"))
  eligible := []

/-! ## The components -/

def store (c : Case) (bottom : Bool) : Store where
  field f := .ofBool (f == "is_bottom_request" && bottom)
  switch p := if p = "EnableAdAdjacentServedFilter" then .ofBool c.adjacent
    else if ["EnableAdsSource", "EnablePrompts", "EnableOrganicSameAuthorAdFilter"].contains p then .ofBool true else (Activation.published p).getD (.ofBool false)

def rest_ (c : Case) (k : Built) (q : Query Z) : Bool :=
  if k.type = "PushToHomeSource" ∨ k.type = "PushToHomeDedupFilter" then q.pushToHomePostId.isSome
  else k.type = "AdAdjacentServedFilter" && OuterFilter.quiet.contains ((world c).filters.context q.requestContext)

def text (c : Case) (bottom rest : Bool) (k : Built) : Option Bool := (condition k).bind ((store c bottom).enabled fun _ => .ofBool rest)

/-- Components that pass on what they get, each under the condition in its text. -/
def outer (c : Case) : Works (Query Z) (FeedItem Z) where
  store q := store c q.isBottomRequest
  other k q _ := .ofBool (rest_ c k q)
  on k q := (text c q.isBottomRequest (rest_ c k q) k).getD false
  on_text k c' q b h e := by simp only [text, h, Option.bind_some, e, Option.getD_some]
  flag f q := f == "is_bottom_request" && q.isBottomRequest
  flag_store f q b h := by injection h with h; injection h
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => q }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source _ _ := some []
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

def noReplies : Knobs Thing where
  capi := true
  outside _ _ := { rpc := fun _ _ => .posts [] }
  switch _ := false
  min _ := 1
  max _ := 2

/-- Phoenix. One of its sources has all the posts, and the rest pass them on. -/
def inner (c : Case) : Works (Query Z) Z where
  store q := ReplyProof.Example.store (askedIn q).cached false
  other _ _ _ := .ofBool false
  on k q := (SharedTimeline.Example.text (askedIn q).cached false false k).getD false
  on_text k c' q b h e := by simp only [SharedTimeline.Example.text, h, Option.bind_some, e, Option.getD_some]
  flag f q := f == "has_cached_posts" && (askedIn q).cached
  flag_store f q b h := by injection h with h; injection h
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => { q with hidden := { q.hidden with hasCachedPosts := .bool false } } }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source k _ := some (if k.type = "PopularPostsSource" then c.candidates.map .candidate else [])
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

def site (c : Case) : Site Z where
  servers := OutputProof.Linked.servers (.other ⟨"", 0, 0, 0⟩)
  ads := ⟨fun _ => false, fun _ => []⟩
  post := fun _ => {}
  carousel := fun _ => .other ⟨"", 0, 0, 0⟩
  outer := fun _ => outer c
  inner := fun _ => inner c
  outerRun := fun _ => calmRun (outer c)
  innerRun := fun _ => calmRun (inner c)
  cells := fun _ _ _ => { carousel := if c.video.isEmpty then none else some (c.video.map fun id => .candidate { tweetId := id }) }

def base (c : Case) : Live Z := serverOf U (fun _ => noReplies) (site c)

/-! ## It meets every assumption -/

theorem conditions (adj bottom rest : Bool) (look : Look) (posts : Nat) (ads : List (Int × Int × Int)) (prompts : Nat) (answers : Bool) (video : List Nat) :
    (text ⟨look, posts, ads, prompts, adj, answers, video⟩ bottom rest scoredPosts).getD false = true := by
  show (text ⟨.found, 0, [], 0, adj, false, []⟩ bottom rest scoredPosts).getD false = true
  cases adj <;> cases bottom <;> cases rest <;> decide +kernel

theorem base_sound (c : Case) : (liveLinked U (base c)).Sound ∧ ReplyProof.Pair.InPhoenix (fun _ => pairOf U noReplies) (liveLinked U (base c)) := by
  refine server_met (U := U) (K := fun _ => noReplies) (s := site c) (fun _ q => ?_) (fun _ k q e => ?_) (fun _ k q e => ?_) (fun _ k mk _ q cs o => ?_) fun _ _ _ _ _ _ h => h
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

/-- The store holds what the world says. -/
theorem agrees (c : Case) : Agrees (world c).filters (outer c) where
  organic _ := rfl
  adjacent _ := rfl
  bottom _ := rfl
  pushed k q _ h := by show Activation.V.ofBool (rest_ c k q) = _; unfold rest_; rw [ite_eq_left h]
  quiet k q _ h := by
    show Activation.V.ofBool (rest_ c k q) = _
    unfold rest_
    rw [h, ite_eq_right (by decide)]
    simp

/-- **The server**: `assembled`, with fuel 1000 for the selector. -/
def server (c : Case) : Live Z := assembled (fun _ => world c) (fun _ _ => clients c) 1000 (base c)

/-- **Every assumption of `request_to_response` holds for this server**, for each `Case`. -/
theorem met (c : Case) : (liveLinked U (server c)).Sound ∧ FromTexts forms (fun _ => world c) (server c) ∧ ReplyProof.Pair.InPhoenix (fun _ => pairOf U noReplies) (liveLinked U (server c)) ∧
    SharedTimeline.Quiet (server c) := by
  have b := base_sound c
  have m := assembled_meets (W := fun _ => world c) (C := fun _ _ => clients c) (n := 1000) (s := liveLinked U (base c)) b.1 fun _ => agrees c
  have z : SharedTimeline.Quiet (base c) := SharedTimeline.server_quiet (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨m.1, ⟨m.2.sources, m.2.filters, m.2.selector⟩, b.2, ⟨z.outer, z.inner⟩⟩

end OuterComposition.Example
