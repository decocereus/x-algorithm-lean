import CacheProof.Network
import ReplyProof.Example

/-!
Two requests of one viewer, less than three minutes apart, that the kernel runs.

Phoenix has every component of its constructor under the condition in its text. These run their texts: `ThunderSource`, `FollowingRepliedUsersHydrator`,
`InNetworkCandidateHydrator`, `CachedPostsQueryHydrator`, and the side effect that writes the cache. What the others do is made up: a scorer that gives
earlier posts more, a selector that takes the 40 root posts with the lowest ids, and filters that keep all. The bytes of an entry are a simple list instead of JSON and zstd.
-/
namespace CacheProof.Example
open StageProof (Trace sourceCall)
open PathProof ServerProof HandlerProof WiringProof RouteProof
open ForYou
open XFilters (F64)
open ReplyProof.Example (Post)
open ReplyProof (Pair Light)
open NetworkProof (KeyOf)

/-- A candidate: the fields that the texts of this file and of `ReplyProof` name. -/
structure Item where
  post : Post := {}
  /-- `weighted_score` -/
  score : Option F64 := none
  /-- `carousel_only` -/
  only : Bool := false
  /-- `in_network` -/
  net : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

/-- What differs between the examples. The first request is the one with an empty history. -/
structure Case where
  /-- How many root posts there are, with the ids from 1 on. There are three replies on top. -/
  roots : Nat := 497
  /-- The weighted scores that the first request gives -/
  score : Nat → Option F64 := fun n => some (.fin (2000 - n : Nat))
  /-- The followers of the viewer, as the first request and the later ones know the number -/
  followers : Option Int := some 1000
  later : Option Int := none
  /-- `EnableFollowingRepliedUsersFacepile`. The published default is `false`. -/
  faces : Bool := true
  /-- Whom the viewer follows, for the first request and for later ones -/
  follows : List Int := [10]
  unfollows : List Int := [11]
  deriving Inhabited

abbrev X := Item
variable (c : Case)

/-! ## Thunder -/

/-- Author 10 wrote post 1, author 11 the others. 20 replied to post 1, 21 to post 38 and 22 to post 45. -/
def network : List Light := [{ post := 1, author := 10 }, { post := 2, author := 11 }, { post := 38, author := 11 }, { post := 45, author := 11 },
  { post := 1001, author := 20, replyTo := some 1, conversation := some 1 }, { post := 1002, author := 21, replyTo := some 38, conversation := some 38 },
  { post := 1003, author := 22, replyTo := some 45, conversation := some 45 }]

/-- The other root posts, from `PopularPostsSource`. Author 11 wrote them too. -/
def rest : List X := (((List.range c.roots).map (· + 1)).filter fun n => ![1, 2, 38, 45].contains n).map fun n => { post := { tweet := .ofNat n, author := 11 } }

def isCached (q : Query X) : Bool := match q.hidden.hasCachedPosts with | .bool b => b | _ => false

def pair (h : History X Built) : Pair (Query X) X where
  asked q := { user := q.userId, followers := if h.isEmpty then c.followers else c.later, cached := isCached q }
  start _ := none
  capi := false
  outside _ _ := { rpc := fun _ _ => .posts network }
  switch _ := c.faces
  min _ := 1
  max _ := 2
  fields i := i.post.fields
  read v := { post := Post.read v }
  update a b := { a with post := { a.post with faces := b.post.faces } }

/-! ## The cache -/

def view : View X where
  author i := i.post.author.toNat
  score := Item.score
  only := Item.only
  prediction _ := none
  blob _ := none
  unscored i := { i with score := none }
  mark i b := { i with net := some b }

/-- One post as numbers. The score is left out, as a JSON number need not come back exactly. -/
def pack (i : X) : Bytes := [i.post.tweet.toNat, i.post.author.toNat, i.post.replyTo.elim 0 (·.toNat + 1), i.only.toNat, i.net.elim 0 (·.toNat + 1), i.post.faces.length] ++ i.post.faces.map UInt64.toNat

def unpackOne (t a r o w : Nat) (faces : Bytes) : X where
  post := { tweet := .ofNat t, author := .ofNat a, replyTo := if r = 0 then none else some (.ofNat (r - 1)), faces := faces.map .ofNat }
  only := o == 1
  net := if w = 0 then none else some (w == 2)

def unpackAll : Nat → Bytes → Option (List X)
  | _, [] => some []
  | n + 1, t :: a :: r :: o :: w :: k :: rest => (unpackAll n (rest.drop k)).map (unpackOne t a r o w (rest.take k) :: ·)
  | _, _ => none

/-- `cached_posts_key` is not published. This one shows the viewer. -/
def key (k : KeyOf) : String := "posts_" ++ toString k.user

/-- The services of one request. `entry` is what a `GET` finds under the key of viewer 5. -/
def outside (entry : Bytes) : Outside X where
  key := key
  encode cs := .ok (cs.flatMap pack)
  decode b := match unpackAll b.length b with | some cs => .ok cs | none => .error "json"
  reads _ k := .gave (if k = key ⟨5, [], false, false⟩ then entry else [])
  writes _ _ := .done

def intsOf : V X → List Int
  | .list vs => vs.filterMap fun | .int n => some n | _ => none
  | _ => []

def cellsOf : V X → List X
  | .list vs => vs.filterMap fun | .ext i => some i | _ => none
  | _ => []

/-! ## The rest of the server -/

def base : Services X Built where
  viewer _ _ := .returns 10 false (some {})
  revived _ _ := .returns 3 false (some none)
  jetfuel _ _ _ _ := .hangs
  stages _ := ServerProof.never
  clock _ := some 1000
  predictionId _ := 4
  requestId n _ := n
  matched _ _ := default
  override x _ _ := x
  toParams x := x
  flags _ := ⟨{}, false, false⟩
  viewerDefault := {}
  datacenter := "dc"
  decider := default
  decide x _ := x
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
  timeline _ _ := default
  serialize x := some x

/-- The query of a new request. -/
def ask (viewer : Nat) : Query X := { base.queryAt {} [] .scoredPosts {} none [] with userId := viewer }

def cache (entry : Bytes) : Cache X where
  view := view
  asked q := { user := q.userId, topics := q.topicIds, flag := q.inNetworkOnly, noVideos := q.excludeVideos, followed := intsOf q.userFeatures.followedUserIds }
  reads h _ _ := outside (if h.isEmpty then [] else entry)
  writes h _ _ := outside (if h.isEmpty then [] else entry)
  back v := match v with
    | .struct _ [(_, .list vs), (_, .bool b), _, _] => { ask 0 with hidden.cachedPosts := .list (vs.filterMap fun | .cand i => some (.ext i) | _ => none), hidden.hasCachedPosts := .bool b }
    | _ => ask 0
  cells := cellsOf

def store (flag cached switch : Bool) : Store where
  field f := .ofBool (if f = NetworkProof.flagName then flag else f == "has_cached_posts" && cached)
  switch p := if p = "EnableFollowingRepliedUsersFacepile" then .ofBool switch else (Activation.published p).getD (.ofBool false)

/-- What a condition reads that is neither. -/
def more (followers : Option Int) (type : String) : Bool :=
  if type = "FollowingRepliedUsersHydrator" then followers.any (fun n => decide (1000 ≤ n)) else type == "FollowedUserIdsQueryHydrator"

def text (flag cached switch : Bool) (followers : Option Int) (k : Built) : Option Bool :=
  (condition k).bind ((store flag cached switch).enabled fun _ => .ofBool (more followers k.type))

def works (C : Type) (h : History X Built) : Works (Query X) C where
  store q := store q.inNetworkOnly (isCached q) c.faces
  other k _ _ := .ofBool (more (if h.isEmpty then c.followers else c.later) k.type)
  on k q := (text q.inNetworkOnly (isCached q) c.faces (if h.isEmpty then c.followers else c.later) k).getD false
  on_text k d q b h e := by simp only [text, h, Option.bind_some, e, Option.getD_some]
  flag f q := if f = NetworkProof.flagName then q.inNetworkOnly else f == "has_cached_posts" && isCached q
  flag_store f q b h := by injection h with h; injection h
  query k := { hydrate := fun q => some (.ok q), update := NetworkProof.effect k.type }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source _ _ := some []
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

/-- The posts that the later requests pick. -/
def favourites : List UInt64 := [1, 2, 38, 45]

def inner (entry : Bytes) (h : History X Built) : Works (Query X) X := { works c X h with
  query := fun k => {
    hydrate := fun q => if k.type = "CachedPostsQueryHydrator" then (cache entry).answer h [] q
      else if k.type = "FollowedUserIdsQueryHydrator" then some (.ok { q with userFeatures.followedUserIds := .list ((if h.isEmpty then c.follows else c.unfollows).map .int) })
      else some (.ok q)
    update := NetworkProof.effect k.type }
  part := fun k => if k.type = "InNetworkCandidateHydrator" then
      .one { hydrate := fun q cs => some (cs.map fun i => .ok (view.mark i (follows view ((cache entry).asked q) i))), update := fun c d => { c with net := d.net } }
    else .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source := fun k q => some (if k.type = "CachedPostsSource" then cellsOf q.hidden.cachedPosts else if k.type = "PopularPostsSource" then rest c else [])
  score := fun _ _ cs => cs.map fun i => some { i with score := if h.isEmpty then c.score i.post.tweet.toNat else some (.fin 1) }
  update := fun _ c d => { c with score := d.score }
  select := fun _ _ cs => if h.isEmpty then (cs.filter (·.post.tweet ≤ 40), cs.filter (¬ ·.post.tweet ≤ 40)) else (cs.filter (favourites.contains ·.post.tweet), cs.filter (!favourites.contains ·.post.tweet)) }

def site (entry : Bytes) : Site X where
  servers := { base, stages := fun _ _ => ServerProof.never, blank := base.queryAt {} [] .scoredPosts {} none [], pageLogging := fun _ => false, noPage := default
               posts := fun _ xs => xs, scores := id, debugJson := fun _ => "", chronological := fun _ _ => default }
  ads := ⟨fun _ => false, fun _ => []⟩
  post x := { tweetId := x.post.tweet.toNat, followingRepliedUserIds := x.post.faces.map UInt64.toNat }
  carousel _ := default
  outer h := works c (FeedItem X) h
  inner h := inner c entry h
  outerRun h := calmRun (works c (FeedItem X) h)
  innerRun h := calmRun (inner c entry h)
  cells _ _ _ := { carousel := none }

def server (entry : Bytes) : Live X := Pair.living (pair c) (site c entry)

/-- The stages of Phoenix, up to the side effects. -/
def prepared (entry : Bytes) (h : History X Built) (q : Query X) : StageProof.Out (Query X) X Built (Delivery.Result (Query X) X) :=
  let s := server c entry
  (((phoenix.leaves (s.inner h).flag (s.innerRun h).leaves).sourced (phoenix.fetches (s.innerRun h).fetches)).hydrated
    (phoenix.crew (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped)).stages.prepare q []

/-- What one sees of a post: its id, the user ids, and `in_network`. -/
def Item.seen (i : X) : Nat × List Nat × Option Bool := (i.post.tweet.toNat, i.post.faces.map UInt64.toNat, i.net)

/-- A history that is not empty. -/
def after : History X Built := [.call Services.summaryCall]

/-- One run: what `prepared` computes, and the call that dispatches it. -/
def runOf (entry : Bytes) (h : History X Built) : Option (Run X) := match prepared c entry h (ask 5) with
  | .ok r pre => some ⟨h, ask 5, pre ++ [StageProof.dispatched r], r⟩
  | _ => none

/-- The bytes that the text of `side_effect` stores for a request (`write_run`). -/
def bytesOf (r : Delivery.Result (Query X) X) : Bytes :=
  match payload (outside []) (kept view (outside []) ((cache []).asked r.query) r.selected r.nonSelected) with | .ok b => b | .error _ => []

/-- What the first request shows: whether it used the cache, its key, and the bytes that it stores. -/
def first : Option (Bool × KeyOf × Bytes) := (runOf c [] []).map fun x => (isCached x.r.query, NetworkProof.keyOf x.r.query, bytesOf x.r)

/-- What a later request shows that finds `entry`: whether it used the cache, and its posts. -/
def later (entry : Bytes) : Option (Bool × List (Nat × List Nat × Option Bool)) := (runOf c entry after).map fun x => (isCached x.r.query, x.r.selected.map (·.seen))

def item (id author : Nat) (parent : Option Nat) (faces : List UInt64) (net : Bool) : X where
  post := { tweet := .ofNat id, author := .ofNat author, replyTo := parent.map .ofNat, faces }
  net := some net

/-- An entry, written down: root posts in order without those in `skip`, then the three replies. -/
def book (roots : Nat) (faces : Bool) (skip : List Nat := []) : Bytes :=
  ((((List.range roots).map (· + 1)).filter (!skip.contains ·)).map (fun n => item n (if n = 1 then 10 else 11) none
      (if faces && n == 1 then [20] else if faces && n == 38 then [21] else []) (n == 1)) ++
    [item 1001 20 (some 1) [] false, item 1002 21 (some 38) [] false, item 1003 22 (some 45) [] false]).flatMap pack

end CacheProof.Example
