import PathProof.Runs
import PathProof.Edited

/-!
One request that the kernel runs through both pipelines, and what goes wrong with other texts.

All components of both constructors are there, each under the condition in its text. The switches have their published
defaults, except that the video carousel is on, and the query is one that may get it. What the components do is made up. Most pass on what they get. These
do something:

* `ServedHistoryQueryHydrator` of For You writes `served_ids := [2]`.
* `ThunderSource` of Phoenix finds the posts 1, 2 and 3.
* `PreviouslyServedPostsFilter` of Phoenix drops what is in `served_ids`. So the response shows which query Phoenix got.
* `VideoCarouselFilter` of Phoenix leaves the video 9 in the cell of the query.
* `PromptsSource` of For You gives one item.
-/
namespace PathProof.Example
open Bridge (Rs)
open ServerProof HandlerProof WiringProof RouteProof
open ForYou

abbrev X := Nat
abbrev K := Built

/-- Whom the ads-only feed is for. At the published defaults that is nobody. -/
abbrev Viewers := Option (List Nat)

def ads (v : Viewers) : Ads X := ⟨fun _ => v.isSome, fun _ => v.getD []⟩

/-- The fields and switches of every query. -/
def store (adsOnly : Bool) : Store where
  field f := .ofBool (f == "video_carousel_eligible")
  switch p := if p = "EnableVideoCarousel" then .ofBool true else if p = "EnableAdsOnlyTimeline" then .ofBool adsOnly
    else if p = "AdsOnlyTimelineViewerIds" ∧ adsOnly then .other
    else (Activation.published p).getD (.ofBool false)

/-- Two conditions read more. `VideoCarouselFilter` tests whether the request is for For You, and `ScoredPostsSource`
whether the viewer is in the list. -/
def more (v : Viewers) (k : Built) (q : Query X) : Bool :=
  k.type == "VideoCarouselFilter" || (k.type == "ScoredPostsSource" && (v.getD []).any (· == q.userId))

def text (adsOnly more : Bool) (k : Built) : Option Bool := (condition k).bind ((store adsOnly).enabled fun _ => .ofBool more)

/-- Components under their conditions that pass on what they get. -/
def works (v : Viewers) (C : Type) : Works (Query X) C where
  store _ := store v.isSome
  other k q _ := .ofBool (more v k q)
  on k q := (text v.isSome (more v k q) k).getD false
  on_text k c q b h e := by simp only [text, h, Option.bind_some, e, Option.getD_some]
  flag f _ := f == "video_carousel_eligible"
  flag_store f q b h := by injection h with h; injection h
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => q }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source _ _ := some []
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

def outer (v : Viewers) : Works (Query X) (FeedItem X) := { works v (FeedItem X) with
  query := fun k => { hydrate := fun q => some (.ok q), update := fun q _ =>
    if k.type = "ServedHistoryQueryHydrator" then { q with servedIds := [2] } else q }
  source := fun k _ => some (if k.type = "PromptsSource" then [⟨7, .other 70⟩] else []) }

def inner (v : Viewers) : Works (Query X) X := { works v X with
  source := fun k _ => some (if k.type = "ThunderSource" then [1, 2, 3] else [])
  filter := fun k q cs => if k.type = "PreviouslyServedPostsFilter" then cs.partition (!q.servedIds.contains ·) else (cs, []) }

/-- Whether `VideoCarouselFilter` ran. -/
def carouselRan (t : StageProof.Trace (Query X) X Built) : Bool := t.any fun e => match e.who with
  | .comp .filter k => k.type == "VideoCarouselFilter" && e.name == "run"
  | _ => false

def base : Services X K where
  viewer _ _ := .returns 10 false (some {})
  revived _ _ := .returns 3 false (some (some 5))
  jetfuel _ _ _ _ := .hangs
  stages _ := never
  clock _ := some 1000
  predictionId _ := 4
  requestId n _ := n
  matched _ _ := 0
  override x _ _ := x + 1
  toParams x := x
  flags _ := ⟨{}, false, false⟩
  viewerDefault := {}
  datacenter := "dc"
  decider := 0
  decide _ _ := 0
  isShadow _ _ := false
  timeZone _ := 0
  networkType _ := 0
  nonZero := Entry.nonZero
  context _ := .other
  cardBody _ _ _ := none
  traceBody _ := ""
  forceSample x := x
  traceInfo x := x
  traceHeader x := x
  strato _ := none
  cursor _ := none
  summary _ := none
  finishTrace x := x
  wireTrace x := x
  timeline _ _ := 3
  serialize x := some x

/-- `candidates_to_scored_posts` adds 100, so its work shows. -/
def site (v : Viewers := none) : Site X where
  servers := { base, stages := fun _ _ => never, blank := base.queryAt {} [] .scoredPosts {} none [], pageLogging := fun _ => false, noPage := 0
               posts := fun _ xs => xs.map (· + 100), scores := id, debugJson := fun _ => "", chronological := fun _ _ => 0 }
  ads := ads v
  post x := { tweetId := x }
  carousel vs := vs.sum
  outer _ := outer v
  inner _ := inner v
  outerRun _ := calmRun (outer v)
  innerRun _ := calmRun (inner v)
  cells _ _ t := { carousel := if carouselRan t then some [9] else none }

/-! ## Reading an outcome -/

inductive Shown
  | post (id : Nat)
  | other (x : Nat)
  | none
  deriving DecidableEq, Repr

inductive Got
  | items (is : List (Int × Shown))
  | refused | panicked | silent | stuck
  deriving DecidableEq, Repr

def shown (i : FeedItem X) : Int × Shown := (i.position, match i.item with
  | .post p => .post p.tweetId
  | .other x => .other x
  | _ => .none)

def got : Out (Event X K) Empty (V X × List (V X)) → Got
  | .ok (.ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)), _) _ =>
    match asItems v with | .some is => .items (is.map shown) | .none => .stuck
  | .ok (.err _, _) _ => .refused
  | .panic _ => .panicked
  | .never _ => .silent
  | _ => .stuck

/-- `get_for_you_feed` for a viewer, on the server with this source text. -/
def request (viewer : Nat) (text : Rs := Src.source) (s : Site X := site) (e : Rs := ServerProof.Src.forYouHandler) : Got :=
  let S := (s.running text).server
  got (run (S.world 5) e [S.server, requestV 1 (some { viewerId := viewer }) none] [])

/-! ## The site meets the assumptions -/

theorem source_text_on (adsOnly more : Bool) : text adsOnly more scoredPosts = some !(adsOnly && more) := by
  cases adsOnly <;> cases more <;> decide +kernel

theorem enabled (v : Viewers) (h : History X Built) (q : Query X) : ((site v).outer h).on scoredPosts q = !(site v).ads.only q := by
  show (text v.isSome (more v scoredPosts q) scoredPosts).getD false = !(v.isSome && (v.getD []).any (· == q.userId))
  rw [source_text_on]
  rfl

theorem sound (v : Viewers) : (site v).running.Sound := Site.running_sound (enabled v)

theorem calm (v : Viewers) (h : History X Built) : Calm ((site v).inner h) phoenix ∧ Calm ((site v).outer h) forYou := by
  constructor <;> refine ⟨fun _ _ _ _ => rfl, fun k _ q cs _ => ?_⟩ <;>
    simp [Works.hydrator, site, inner, outer, works, withEnable, Hydration.Part.comp, HydrationProof.Hyd.comp, HydrationProof.Hyd.out]

end PathProof.Example
