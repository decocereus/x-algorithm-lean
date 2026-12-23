import SharedTimelineProof.Met

/-!
A server with the four texts, for which every assumption of `SharedTimeline.answered` holds. `Requests.lean` sends it requests.

Thunder has the posts of `ReplyProof.Example.network`. The other components are made up and pass on what they get. Phoenix's
selector takes the root posts, so the replies are in no entry: their only trace is the state that they changed.

Viewer 14 is about another case. `CoreDataCandidateHydrator` of the release sets `in_reply_to_tweet_id` to `None` for a post that its
service does not have, and leaves the ancestors from Thunder. Here it does that for each post, and the selector takes the reply 2.
-/
namespace SharedTimeline.Example
open ServerProof (V Query FeedItem requestV)
open WiringProof PathProof RouteProof
open OutputProof (Faced facesIn Outside Placed)
open OutputProof.Linked (Held Rest settled)
open OutputProof.Example (cursorLine)
open ReplyProof (Pair)
open ReplyProof.Example (network store text_thunder text_reader)
open ForYou

abbrev Z := Held Unit

/-- What `UserFeatures` holds for each viewer. 6 has 999 followers and 4 an unknown number. -/
def features (viewer : Nat) : ServerProof.UserFeatures Z where
  mutedKeywords := []
  blockedUserIds := .list [.int 40]
  mutedUserIds := .list [.int (-3)]
  followedUserIds := .list [.int 10, .int 11, .int 20, .int 30, .int 40, .int 50]
  subscribedUserIds := .list []
  followerCount := if viewer = 6 then some 999 else if viewer = 4 then none else some 1000

/-- For viewer 14 Thunder also has a reply of 50 to the reply 2. -/
def deeper : List ReplyProof.Light := network ++ [{ post := 15, author := 50, replyTo := some 2, conversation := some 1 }]

/-- 7 and 12 have cached posts. For 8 and 12 the switch is as published. Thunder fails for 9, panics for 10, and never answers 11. -/
def knobs : Knobs Unit where
  capi := true
  outside _ q := { rpc := fun _ _ => if q.userId = 9 then .refused (.str "down") else if q.userId = 10 then .panics else if q.userId = 11 then .never else .posts (if q.userId = 14 then deeper else network) }
  switch q := q.userId != 8 && q.userId != 12
  min _ := 1
  max _ := 2
  served _ := 3

abbrev U : Rest Unit := OutputProof.Linked.rest
abbrev pair : Pair (Query Z) Z := pairOf U knobs

def more (k : Built) (q : Query Z) : Bool :=
  if k.type = "FollowingRepliedUsersHydrator" then (askedIn q).followers.any (fun n => decide (1000 ≤ n)) else k.type == "VideoCarouselFilter"

def text (cached switch more : Bool) (k : Built) : Option Bool := (condition k).bind ((store cached switch).enabled fun _ => .ofBool more)

/-- Each component under the condition in its text, on the fields of the query. Every query hydrator of Phoenix loads the features. -/
def works (C : Type) : Works (Query Z) C where
  store q := store (askedIn q).cached (knobs.switch q)
  other k q _ := .ofBool (more k q)
  on k q := (text (askedIn q).cached (knobs.switch q) (more k q) k).getD false
  on_text k c q b h e := by simp only [text, h, Option.bind_some, e, Option.getD_some]
  flag f q := f == "has_cached_posts" && (askedIn q).cached
  flag_store f q b h := by injection h with h; injection h
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => { q with
    userFeatures := features q.userId, hidden := { q.hidden with hasCachedPosts := .bool (q.userId == 7 || q.userId == 12) } } }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source _ _ := some []
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

/-- Post 1 as an earlier request left it in the cache, when 20 had replied. -/
def old : Entry.Candidate := { tweetId := 1, authorId := 10, followingRepliedUserIds := [20] }

def isRoot (x : Z) : Bool := (U.reads.candidate x).ancestors.isEmpty

/-- What Phoenix's selector takes. -/
def chosen (q : Query Z) (x : Z) : Bool := if q.userId = 14 then (U.reads.candidate x).tweetId == 2 else isRoot x

/-- `CoreDataCandidateHydrator`, whose service has no post for viewer 14. -/
def coreData : HydrationProof.Hyd (Query Z) Z where
  hydrate q cs := some (cs.map fun x => .ok (if q.userId = 14 then .candidate { U.reads.candidate x with inReplyToTweetId := none } else x))
  update _ d := d

def inner : Works (Query Z) Z := { works Z with
  part := fun k => if k.type = "CoreDataCandidateHydrator" then .one coreData else (works Z).part k
  source := fun k _ => some (if k.type = "CachedPostsSource" then [.candidate old] else [])
  select := fun _ q cs => (cs.filter (chosen q), cs.filter (!chosen q ·)) }

/-- One source of For You has a survey. For viewer 13 the selector turns the list around, as a blender may. `AdAdjacentServedFilter` gives
each item a new position, as in the release. -/
def outer : Works (Query Z) (FeedItem Z) := { works (FeedItem Z) with
  source := fun k _ => some (if k.type = "PromptsSource" then [⟨7, .other (.other ())⟩] else [])
  filter := fun k _ cs => (if k.type = "AdAdjacentServedFilter" then numbered cs else cs, [])
  select := fun _ q cs => (if q.userId = 13 then cs.reverse else cs, []) }

def site : Site Z where
  servers := OutputProof.Linked.servers (.other ())
  ads := ⟨fun _ => false, fun _ => []⟩
  post := fun _ => {}
  carousel := fun _ => .other ()
  outer := fun _ => outer
  inner := fun _ => inner
  outerRun := fun _ => calmRun outer
  innerRun := fun _ => calmRun inner
  cells := fun _ _ _ => { carousel := none }

def server : Live Z := serverOf U (fun _ => knobs) site

/-! ## It is one of the servers that `answered` is about -/

theorem text_first (c w m : Bool) : (text c w m scoredPosts).getD false = true := by cases c <;> cases w <;> cases m <;> decide +kernel

/-- **Every assumption of `answered` holds for this server**, and the two conversions are in it. -/
theorem met : liveLinked U server = server ∧ (liveLinked U server).Sound ∧ Pair.InPhoenix (fun _ => pairOf U knobs) (liveLinked U server) ∧ Quiet server ∧ Passes server := by
  have m := server_met (U := U) (K := fun _ => knobs) (s := site) (fun _ q => text_first (askedIn q).cached (knobs.switch q) (more scoredPosts q)) (fun _ k q e => by
      show (text _ _ _ k).getD false = _
      unfold text condition
      rw [e]
      exact text_thunder _ _ _) (fun _ k q e => by
      show (text _ _ _ k).getD false = _
      unfold text condition more
      rw [e, text_reader, ite_eq_left rfl]
      rfl) (fun _ k mk _ q cs o => by
      have part : inner.hydrator k = (works Z).hydrator k := by
        show withEnable _ (ite _ _ _) = _
        rw [ite_eq_right (ReplyProof.one_writer.2.2.2 k mk)]
        rfl
      show List.map _ ((inner.hydrator k).comp.apply q cs o) = _
      rw [part]
      exact congrArg _ (ReplyProof.Example.idle_applies _ (fun _ _ => rfl) q cs o)) fun _ _ _ _ _ _ h => h
  refine ⟨rfl, m.1, m.2, server_quiet (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl), server_passes (fun _ k q items _ e x mx p hx => ?_) (fun _ k _ q cs x mx p hx => ?_) fun _ q cs x mx p hx => ?_⟩
  · injection e with e
    subst e
    split at mx
    · rw [List.mem_singleton.1 mx] at hx; cases hx
    · cases mx
  · change x ∈ (if k.type = "AdAdjacentServedFilter" then numbered cs else cs) at mx
    split at mx
    · exact numbered_posts (fun _ h => h) x mx p hx
    · exact ⟨x, mx, hx⟩
  · refine ⟨x, ?_, hx⟩
    change x ∈ (if q.userId = 13 then cs.reverse else cs) at mx
    split at mx
    · exact List.mem_reverse.1 mx
    · exact mx

end SharedTimeline.Example
