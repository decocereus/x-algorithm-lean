import FollowingProof.Runs
import FollowingProof.Kept

/-!
Requests that the kernel runs through both pipelines.

All components of both constructors are there, each under the condition in its text. What they do is made up. Most pass on what they get. These do something:

* `FollowedUserIdsQueryHydrator` writes the followed accounts, and `ServedHistoryQueryHydrator` writes `served_ids := [2]`.
* `FollowingNightOwlSource` gives those posts of the setting whose author is a followed account of the query that it gets, or an `Err`.
* `AuthorSocialgraphFilter`, the first filter after the selection, drops posts with an author in `blocked`.
* `PromptsSource` gives one item.
-/
namespace FollowingProof.Example
open WiringProof (Built Works condition reversePosts following)
open RouteProof (Store)
open HandlerProof (Servers Found)
open ForYou

structure Setting where
  /-- The accounts that the hydrator finds. `none` is an `Err` of that hydrator. -/
  follows : Option (List Nat) := some [11, 12]
  /-- For whom the timeline is ads-only. -/
  adsOnly : Option (List Nat) := none
  posts : Option (List Entry.Candidate) := some []
  blocked : List Nat := []
  /-- The sources finish from last to first. -/
  reversed : Bool := false

/-- A post of account 11, or of another one. -/
abbrev post (id : Nat) (author : Nat := 11) : Entry.Candidate := { tweetId := id, authorId := author, score := some 0 }

def facts (s : Setting) : Facts Nat := ⟨fun n => some n, fun n => n, fun _ => s.adsOnly.isSome, fun _ => s.adsOnly.getD [], fun _ => true⟩

/-! ## Conditions -/

def isEmpty (q : Q Nat) : Bool := match followed q with | .list ids => ids.isEmpty | _ => true

def store (adsOnly : Bool) : Store where
  field _ := .ofBool false
  switch p := if p = "EnableAdsOnlyTimeline" then .ofBool adsOnly
    else if p = "AdsOnlyTimelineViewerIds" ∧ adsOnly then .other else (Activation.published p).getD (.ofBool false)

/-- What is not a field or a switch: whether the viewer follows nobody, at the two places where the text asks, and whether the viewer is in the list. -/
def more (type : String) (nobody member : Bool) (π : List Nat) : Activation.V :=
  .ofBool (if type = "ReverseChronPostsSource" ∧ ¬ (π = [0, 0, 0, 0] ∨ π = [0, 0, 0, 0, 0]) then member else nobody)

def text (adsOnly nobody member : Bool) (k : Built) : Option Bool := (condition k).bind ((store adsOnly).enabled (more k.type nobody member))

/-- Components under their conditions that pass on what they get. -/
def works (s : Setting) (D : Type) : Works (Q Nat) D where
  store _ := store s.adsOnly.isSome
  other k q := more k.type (isEmpty q) ((s.adsOnly.getD []).contains q.userId)
  on k q := (text s.adsOnly.isSome (isEmpty q) ((s.adsOnly.getD []).contains q.userId) k).getD false
  on_text k c q b h e := by simp only [text, h, Option.bind_some, e, Option.getD_some]
  flag _ _ := false
  flag_store f q b h := by injection h with h; injection h
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => q }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source _ _ := some []
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

/-- The hydrators of Following: `update` as in their texts. -/
def hydrator (s : Setting) (k : Built) : HydrationProof.QueryComp (Q Nat) :=
  if k.type = "ServedHistoryQueryHydrator" then { hydrate := fun q => some (.ok { q with servedIds := [2] }), update := withHistory }
  else if k.type = "PastRequestTimestampsQueryHydrator" then { hydrate := fun q => some (.ok q), update := withTimestamps }
  else { hydrate := fun q => some (match s.follows with
          | some ids => .ok { q with userFeatures := { q.userFeatures with followedUserIds := natsV ids } } | none => .error "strato")
         update := withFollowed }

def outer (s : Setting) : Works (Q Nat) (C Nat) := { works s (C Nat) with
  query := hydrator s
  source := fun k _ => some (if k.type = "PromptsSource" then [⟨7, .other 70⟩] else []) }

/-- Whether an account is in the list of the query. -/
def follows (q : Q Nat) (id : Nat) : Bool := match asNats (followed q) with | some ids => ids.contains id | none => false

def inner (s : Setting) : Works (Q Nat) Entry.Candidate := { works s Entry.Candidate with
  source := fun k q => if k.type = "FollowingNightOwlSource" then s.posts.map (·.filter fun p => follows q p.authorId) else some []
  filter := fun k _ cs => if k.type = "AuthorSocialgraphFilter" then cs.partition (!s.blocked.contains ·.authorId) else (cs, []) }

/-! ## The server -/

def base : ServerProof.Services Nat Built where
  viewer _ _ := .returns 10 false (some {})
  revived _ _ := .returns 3 false (some (some 5))
  jetfuel _ _ _ _ := .hangs
  stages _ := ServerProof.never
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
  summary _ := some 7
  finishTrace x := x
  wireTrace x := x
  timeline _ _ := 3
  serialize x := some x

/-- A post becomes its ID, and any other item its payload plus 1000. -/
def itemCode (i : C Nat) : Nat := match i.item with | .post p => p.tweetId | .other x => x + 1000 | _ => 0

/-- A page as one number: 0 without an ID, ten times the ID plus 10 with one, and 1 more if the page is truncated. -/
def pageCode (p : Entry.Pagination) : Nat := (match p.bottomTweetId with | some id => 10 * id + 10 | none => 0) + p.truncated.toNat

def host (s : Setting) (source : Bridge.Rs := Src.source) (convert : Bridge.Rs := Src.toScoredPost) : Host Nat Built :=
  .running base (facts s) (outer s) (inner s) itemCode pageCode s.reversed source convert

/-- `FollowingPaginationMeta::default()` is `pageCode ⟨false, none⟩`. -/
def servers (s : Setting) (source : Bridge.Rs := Src.source) : Servers Nat Built where
  base := base
  stages p := match p with | .following => (host s source).stages | _ => fun _ => ServerProof.never
  blank := base.queryAt {} [] .scoredPosts {} none []
  pageLogging _ := false
  noPage := pageCode {}
  posts _ xs := xs
  scores xs := xs
  debugJson _ := ""
  chronological _ _ := 6

/-! ## The setting meets the assumptions -/

theorem updates (s : Setting) (fns : Fns Nat) : Updates (facts s) fns (outer s).query := by
  intro k m
  simp only [WiringProof.following, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨_, .unit, rfl, history_update _ _ _⟩
  · exact ⟨_, .unit, rfl, timestamps_update _ _ _⟩
  · exact ⟨_, .unit, rfl, followed_update _ _ _⟩

theorem good (s : Setting) : (host s).Good ∧ (host s).around.Runs (inner s) :=
  running_good base (facts s) (outer s) (inner s) itemCode pageCode s.reversed (fun _ _ => none) (updates s _)

theorem serves (s : Setting) : Serves (servers s) fun _ => host s := fun _ _ => rfl

theorem source_text_on (adsOnly nobody member : Bool) : text adsOnly nobody member reversePosts = some (!nobody && !(adsOnly && member)) ∧
    text adsOnly nobody member nightOwl = some !nobody := by
  revert adsOnly nobody member; decide +kernel

/-- Both conditions are those of the texts. -/
theorem reads (s : Setting) : Reads (facts s) reversePosts Src.enable (host s).on ∧ Reads (facts s) nightOwl Src.nightOwlEnable (inner s).on := by
  constructor
  · intro q ids b list e
    rw [enable_text _ _ 0 _ q list] at e
    injection e with e; injection e with e; injection e with e
    rw [← e]
    show (text _ (isEmpty q) _ reversePosts).getD false = _
    rw [(source_text_on _ _ _).1, isEmpty, list]; rfl
  · intro q ids b list e
    rw [night_owl_text _ _ _ q list] at e
    injection e with e; injection e with e; injection e with e
    rw [← e]
    show (text _ (isEmpty q) _ nightOwl).getD false = _
    rw [(source_text_on _ _ _).2, isEmpty, list]; rfl

/-- What the hydrator gives holds a list. -/
theorem lists (s : Setting) : (host s).Lists := by
  intro m q d e
  replace e : (Option.bind (((outer s).query followedHydrator).hydrate q) Except.toOption) = some d := e
  have h : ((outer s).query followedHydrator).hydrate q = some (match s.follows with
      | some ids => .ok { q with userFeatures := { q.userFeatures with followedUserIds := natsV ids } } | none => .error "strato") := rfl
  rw [h] at e
  cases f : s.follows with
  | none => rw [f] at e; cases e
  | some ids => rw [f] at e; injection e with e; subst e; exact ⟨_, rfl⟩

theorem finds_text (adsOnly nobody member : Bool) : text adsOnly nobody member followedHydrator = some nobody := by
  revert adsOnly nobody member; decide +kernel

theorem finds (s : Setting) : Reads (facts s) followedHydrator Src.followedEnable (host s).on := by
  intro q ids b list e
  rw [followed_text _ _ _ q list] at e
  injection e with e; injection e with e; injection e with e
  rw [← e]
  show (text s.adsOnly.isSome (isEmpty q) ((s.adsOnly.getD []).contains q.userId) followedHydrator).getD false = _
  rw [finds_text, isEmpty, list]; rfl

/-- The components of the inner pipeline are `Plain` if each post of the setting has the score 0. -/
theorem plain (s : Setting) (zero : ∀ ps, s.posts = some ps → ∀ p ∈ ps, p.score = some 0) : Plain (inner s) where
  scores q ps e p m := by
    have e : s.posts.map (·.filter fun p => follows q p.authorId) = some ps := e
    obtain ⟨all, h, rfl⟩ := Option.map_eq_some_iff.mp e
    exact zero all h p (List.mem_filter.mp m).1
  hydrators k _ q cs o := by
    have same : ∀ (h : HydrationProof.Hyd (Q Nat) Cand), h.update = (fun c _ => c) → ∀ o, (h.comp.toDelivery.apply q cs o).map mark = cs.map mark := by
      intro h keep o
      cases o with
      | none => rfl
      | some o =>
        show (h.comp.apply q cs o).map mark = _
        unfold HydrationProof.Hyd.comp
        dsimp only
        split
        · split
          · exact Delivery.updateAll_map mark _ (fun _ _ => by rw [keep]) cs _
          · rfl
        · rfl
    exact same { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c, enable := (inner s).on k } rfl o
  filters k _ q cs := by
    show (if k.type = "AuthorSocialgraphFilter" then cs.partition (!s.blocked.contains ·.authorId) else (cs, [])).1.Sublist cs
    split
    · rw [List.partition_eq_filter_filter]; exact List.filter_sublist
    · exact .refl _
  selector _ _ _ := rfl

/-! ## Reading an outcome -/

inductive Got
  /-- The selected items, the page, and the `served_ids` of the returned query. -/
  | found (items : List Nat) (page : Option Nat) (served : List Nat)
  | panicked | silent | stuck
  deriving DecidableEq, Repr

def got : ServerProof.Out (ServerProof.Event Nat Built) Empty (Found Nat) → Got
  | .ok r _ => .found r.selected r.page r.query.servedIds
  | .panic _ => .panicked
  | .never _ => .silent
  | _ => .stuck

/-- The query of a viewer before the pipeline. -/
def ask (viewer : Nat) : Q Nat := base.queryAt { viewerId := viewer } [] .scoredPosts {} none []

/-- `execute_stages` of Following for a viewer. -/
def request (s : Setting) (viewer : Nat := 5) (source : Bridge.Rs := Src.source) (convert : Bridge.Rs := Src.toScoredPost) : Got :=
  got ((host s source convert).stages (ask viewer) [])

abbrev five : HandlerProof.Ask := { query := some { viewerId := 5 } }

/-- What `make_urt_timeline` gets in `GetFollowingFeedUrt` for viewer 5: the items and the page. The text of the method runs from the request on. -/
def timeline (s : Setting) (source : Bridge.Rs := Src.source) : List (List Nat × Nat) :=
  (HandlerProof.eventsOf ((servers s source).handle 0 .followingUrt 1 five [])).filterMap fun
    | .call ⟨.unit, _, [items, _, _, _, _, _, _, .ext page]⟩ => (HandlerProof.asExts items).map (·, page)
    | _ => none

/-- The same for a request with a cursor: also the cursor that `make_urt_timeline` gets. -/
def timelineAfter (c : Entry.Cursor) (s : Setting) : List (Option Entry.Cursor × List Nat × Nat) :=
  let T := servers s
  let T : Servers Nat Built := { T with base := { T.base with cursor := fun _ => some (some c) } }
  (HandlerProof.eventsOf (T.handle 0 .followingUrt 1 { query := some { viewerId := 5, cursor := "c" } } [])).filterMap fun
    | .call ⟨.unit, _, [items, cursor, _, _, _, _, _, .ext page]⟩ => (HandlerProof.asExts items).bind fun is => (ServerProof.dec cursor).map fun c => (c, is, page)
    | _ => none

/-- The `n` posts with the IDs from `top` down. -/
def posts (n top : Nat) (author : Nat := 11) : List Entry.Candidate := (List.range n).map fun i => post (top - i) author

end FollowingProof.Example
