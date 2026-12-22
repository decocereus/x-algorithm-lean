import ReplyProof.Meets
import ReplyProof.Edited
import PathProof.Example

/-!
Requests that the kernel runs through the server, both pipelines and the two texts.

Phoenix has every component of its constructor under the condition in its text, and a candidate is a record with the types
of Rust. What the other components do is made up: they pass on what they get, and `CachedPostsSource` has one post. The user
ids are read in the response of the server, in the field that `candidates_to_scored_posts` copies.
-/
namespace ReplyProof.Example
open PathProof ServerProof HandlerProof WiringProof RouteProof
open ForYou
open Bridge (Rs)
open PathProof.Example (Got Shown)

/-- A candidate: the fields that the two texts share, with their types in `PostCandidate`. -/
structure Post where
  tweet : UInt64 := 0
  author : UInt64 := 0
  replyTo : Option UInt64 := none
  faces : List UInt64 := []
  deriving DecidableEq, Repr, Inhabited

abbrev X := Post

def int (n : UInt64) : Int := n.toNat
def word (n : Int) : UInt64 := .ofNat n.toNat

theorem int_word {n : Int} (h : IsU64 n) : int (word n) = n := by
  have h' : (n.toNat : Int) < two64 := by rw [Int.toNat_of_nonneg h.1]; exact h.2
  unfold int word
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold two64 at h'; omega), Int.toNat_of_nonneg h.1]

theorem int_words {ns : List Int} (h : ∀ x ∈ ns, IsU64 x) : (ns.map word).map int = ns := by
  rw [List.map_map]
  exact List.map_id'' (f := int ∘ word) (l := ns) |> fun _ => (List.map_congr_left fun x m => int_word (h x m)).trans (List.map_id' ns)

def fieldsOf : Val → List (String × Val) | .struct _ fs => fs | _ => []

def Post.fields (c : Post) : List (String × Val) := [("tweet_id", .int (int c.tweet)), ("author_id", .int (int c.author)),
  ("in_reply_to_tweet_id", optV (c.replyTo.map int)), ("following_replied_user_ids", ints (c.faces.map int))]

/-- The other fields of a value are left out. A field that it lacks gets the default of Rust. -/
def Post.read (v : Val) : Post :=
  let s := seenIn (fieldsOf v)
  { tweet := word s.tweet, author := word s.author, replyTo := s.replyTo.map word, faces := (shownIn (fieldsOf v)).map word }

/-! ## The viewers and what Thunder has -/

/-- 5 has 1000 followers, 6 has 999, for 4 the number is unknown. 7 and 12 have cached posts. For 8 and 12 the switch is as
published. -/
def asked (q : Query X) : Asked where
  user := q.userId
  blocked := [40]
  muted := [-3]
  followers := if q.userId = 6 then some 999 else if q.userId = 4 then none else some 1000
  cached := q.userId == 7 || q.userId == 12

/-- Author 10 has the root posts 1 and 5. Four accounts reply to post 1: 30, 20 twice, 40 (blocked), and 10 themself. Then
the root posts 6 and 7 of author 11, each with a reply of 20. Post 9 answers a post that is not here. -/
def network : List Light := [
  { post := 1, author := 10 },
  { post := 2, author := 30, replyTo := some 1, conversation := some 1 },
  { post := 3, author := 20, replyTo := some 1, conversation := some 1 },
  { post := 4, author := 20, replyTo := some 1, conversation := some 1 },
  { post := 11, author := 40, replyTo := some 1, conversation := some 1 },
  { post := 12, author := 10, replyTo := some 1, conversation := some 1 },
  { post := 5, author := 10 },
  { post := 6, author := 11 },
  { post := 13, author := 20, replyTo := some 6, conversation := some 6 },
  { post := 7, author := 11 },
  { post := 14, author := 20, replyTo := some 7, conversation := some 7 },
  { post := 9, author := 50, replyTo := some 99, conversation := some 98 }]

/-- Thunder. It fails for viewer 9, panics for 10 and never answers 11. -/
def outside (q : Query X) : Outside where
  rpc _ _ := if q.userId = 9 then .refused (.str "down") else if q.userId = 10 then .panics else if q.userId = 11 then .never else .posts network

/-- What `CachedPostsSource` has: post 1 as an earlier request left it, when 20 was among its user ids. The release caches
candidates as JSON with this field. -/
def old : Post := { tweet := 1, author := 10, faces := [20] }

def pair : Pair (Query X) X where
  asked := asked
  start _ := none
  capi := true
  outside _ := outside
  switch q := q.userId != 8 && q.userId != 12
  min _ := 1
  max _ := 2
  fields := Post.fields
  read := Post.read
  update c d := { c with faces := d.faces }

/-- **A record with typed fields is enough.** -/
theorem faithful : pair.Faithful where
  made q p := by
    show seenIn (Post.read (candidateV q p)).fields = seenOf p
    have e : seenIn (fieldsOf (candidateV q p)) = seenOf p := by
      show Seen.mk _ _ (match some (optV (p.replyTo.bind natural)) with | some (.some (.int n)) => some n | _ => none) = _
      unfold seenOf
      cases p.replyTo.bind natural <;> rfl
    unfold Post.read
    rw [e]
    show Seen.mk (int (word (u64 p.post))) (int (word (u64 p.author)))
      (match some (optV (((p.replyTo.bind natural).map word).map int)) with | some (.some (.int n)) => some n | _ => none) = _
    rw [int_word (u64_is _), int_word (u64_is _)]
    unfold seenOf
    cases h : p.replyTo.bind natural with
    | none => rfl
    | some n => simp only [Option.map_some, optV, int_word (natural_is h)]
  hydrated ids h := by
    show some (ints (((shownIn [("following_replied_user_ids", ints ids)]).map word).map int)) = _
    have e : shownIn [("following_replied_user_ids", ints ids)] = ids := by
      show (asInts (ids.map .int)).getD [] = ids
      rw [as_ints]; rfl
    rw [e, int_words h]
  held _ _ h := by cases h
  update c d v h := by
    rw [update_run _ _ _ _ _ _ v h]
    injection h with h
    rw [← h]
    rfl
  small _ := ⟨show (1 : Int) < two64 by decide, show (2 : Int) < two64 by decide⟩

/-! ## The site -/

def store (cached switch : Bool) : Store where
  field f := .ofBool (f == "has_cached_posts" && cached)
  switch p := if p = "EnableFollowingRepliedUsersFacepile" then .ofBool switch else (Activation.published p).getD (.ofBool false)

/-- What `enable` reads that is neither: the number of followers, and the request type for `VideoCarouselFilter`. -/
def more (k : Built) (q : Query X) : Bool :=
  if k.type = "FollowingRepliedUsersHydrator" then (asked q).followers.any (fun n => decide (1000 ≤ n)) else k.type == "VideoCarouselFilter"

def text (cached switch more : Bool) (k : Built) : Option Bool := (condition k).bind ((store cached switch).enabled fun _ => .ofBool more)

def works (C : Type) : Works (Query X) C where
  store q := store (asked q).cached (pair.switch q)
  other k q _ := .ofBool (more k q)
  on k q := (text (asked q).cached (pair.switch q) (more k q) k).getD false
  on_text k c q b h e := by simp only [text, h, Option.bind_some, e, Option.getD_some]
  flag f q := f == "has_cached_posts" && (asked q).cached
  flag_store f q b h := by injection h with h; injection h
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => q }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source _ _ := some []
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

def phoenixWorks : Works (Query X) X := { works X with source := fun k _ => some (if k.type = "CachedPostsSource" then [old] else []) }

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

/-- `candidates_to_scored_posts` copies the id and the faces. -/
def site : Site X where
  servers := { base, stages := fun _ _ => ServerProof.never, blank := base.queryAt {} [] .scoredPosts {} none [], pageLogging := fun _ => false, noPage := default
               posts := fun _ xs => xs, scores := id, debugJson := fun _ => "", chronological := fun _ _ => default }
  ads := ⟨fun _ => false, fun _ => []⟩
  post x := { tweetId := x.tweet.toNat, followingRepliedUserIds := x.faces.map UInt64.toNat }
  carousel _ := default
  outer _ := works (FeedItem X)
  inner _ := phoenixWorks
  outerRun _ := calmRun (works (FeedItem X))
  innerRun _ := calmRun phoenixWorks
  cells _ _ _ := { carousel := none }

def server : Live X := Pair.living (fun _ => pair) site

/-- What a caller sees: the posts with their faces, or how it ended. -/
inductive Got
  | posts (ps : List (Nat × List Nat))
  | refused | panicked | silent | stuck
  deriving DecidableEq, Repr

def got : ServerProof.Out (ServerProof.Event X Built) Empty (V X × List (V X)) → Got
  | .ok (.ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)), _) _ =>
    match asItems v with
    | .some is => .posts (is.filterMap fun i => match i.item with | .post p => some (p.tweetId, p.followingRepliedUserIds) | _ => none)
    | .none => .stuck
  | .ok (.err _, _) _ => .refused
  | .panic _ => .panicked
  | .never _ => .silent
  | _ => .stuck

/-- `get_for_you_feed`, from its text, for this viewer. -/
def request (viewer : Nat) : Got :=
  got (ServerProof.run (server.server.world 5) ServerProof.Src.forYouHandler [server.server.server, requestV default (some { viewerId := viewer }) none] [])

/-! ## The example is one of the servers that the theorems are about -/

theorem text_thunder (c w m : Bool) : (((RouteProof.components.find? (·.name == "ThunderSource")).bind ((store c w).enabled fun _ => .ofBool m)).getD false) = !c := by
  cases c <;> cases w <;> cases m <;> decide +kernel

theorem text_reader (c w m : Bool) :
    (((RouteProof.components.find? (·.name == "FollowingRepliedUsersHydrator")).bind ((store c w).enabled fun _ => .ofBool m)).getD false) = (m && w) := by
  cases c <;> cases w <;> cases m <;> decide +kernel

theorem text_first (c w m : Bool) : (text c w m scoredPosts).getD false = true := by cases c <;> cases w <;> cases m <;> decide +kernel

/-- A hydrator whose `update` keeps the candidate changes nothing. -/
theorem idle_applies {Q C : Type} (h : HydrationProof.Hyd Q C) (u : ∀ c d, h.update c d = c) (q : Q) (cs : List C) (o : HydrationProof.Val Q C) :
    h.comp.apply q cs o = cs := by
  have go : ∀ (cs : List C) rs, Delivery.updateAll h.update cs rs = cs := by
    intro cs
    induction cs with
    | nil => intro rs; cases rs <;> rfl
    | cons c cs ih => intro rs; cases rs with
      | nil => rfl
      | cons r rs => cases r <;> simp only [Delivery.updateAll, ih, u]
  unfold HydrationProof.Hyd.comp
  dsimp only
  split
  · split
    · unfold HydrationProof.settle; exact go _ _
    · rfl
  · rfl

theorem sound : server.Sound ∧ Pair.InPhoenix (fun _ => pair) server := by
  refine Pair.living_sound (P := fun _ => pair) (fun _ => faithful) (fun _ q => text_first (asked q).cached (pair.switch q) (more scoredPosts q)) (fun _ k q e => ?_) (fun _ k q e => ?_) (fun _ k _ _ q cs o => ?_) fun _ _ _ _ _ _ h => h
  · show (text _ _ _ k).getD false = _
    unfold text condition
    rw [e]
    exact text_thunder _ _ _
  · show (text _ _ _ k).getD false = _
    unfold text condition more
    rw [e, text_reader, ite_eq_left rfl]
    rfl
  · exact congrArg _ (idle_applies _ (fun _ _ => rfl) q cs o)

theorem fresh : Pair.Fresh (fun _ => pair) server := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

end ReplyProof.Example
