import ReplyProof.Example
import OutputProof.Linked

/-!
The two texts that share `in_network_replies`, on the candidates that the published conversions read.

`ReplyProof.Pair` leaves open what a candidate is and assumes that its fields agree with the values of the evaluator
(`Pair.Faithful`). `OutputProof.Linked` has candidates with all fields that `candidates_to_scored_posts` reads. Here both are
one record. So the user ids that the hydrator writes are the ones that the conversion copies, and `faithful` is proved.

The query is no longer open either: what the two bodies ask of it are the fields of `ServerProof.Query`.
-/
namespace SharedTimeline
open ForYou
open ServerProof (V Query)
open WiringProof (Built)
open ReplyProof (Pair Val Light Reply two64 IsU64 u64_is natural natural_is seenIn shownIn seenOf candidateV withField)
open OutputProof.Linked (Held Rest)
open StageProof (Trace)

variable {A : Type}

/-- What the two bodies read of the query, from its own fields. -/
def askedIn (q : Query (Held A)) : ReplyProof.Asked where
  user := q.userId
  followed := OutputProof.ints q.userFeatures.followedUserIds
  blocked := OutputProof.ints q.userFeatures.blockedUserIds
  muted := OutputProof.ints q.userFeatures.mutedUserIds
  seen := q.seenIds.map Int.ofNat
  decider := q.decider.isSome
  inNetworkOnly := q.inNetworkOnly
  followers := q.userFeatures.followerCount
  cached := match q.hidden.hasCachedPosts with | .bool b => b | _ => false

/-- **What stays open about the two components**: the answers from outside, three parameters and the number of a served type. -/
structure Knobs (A : Type) where
  /-- `ThunderSource` has a capi client. -/
  capi : Bool
  /-- What Thunder and the rest of the outside answer after these calls. -/
  outside : Trace (Query (Held A)) (Held A) Built → Query (Held A) → ReplyProof.Outside
  /-- `EnableFollowingRepliedUsersFacepile` -/
  switch : Query (Held A) → Bool
  /-- `FollowingRepliedUsersFacepileMinUsers` and `FollowingRepliedUsersFacepileMaxPosts` are `i64`. -/
  min : Query (Held A) → Int64
  max : Query (Held A) → Int64
  /-- What the cell holds if it is not the one of `Default::default()`. -/
  filled : Query (Held A) → List Reply := fun _ => []
  /-- `ServedType` as a number -/
  served : String → Int := fun _ => 0

def ofInts (ns : List Nat) : List Int := ns.map Int.ofNat

/-- A candidate as the fields that the two bodies and `update` touch. -/
def fieldsIn (c : Entry.Candidate) : List (String × Val) :=
  [("tweet_id", .int c.tweetId), ("author_id", .int c.authorId), ("in_reply_to_tweet_id", ReplyProof.optV (c.inReplyToTweetId.map Int.ofNat)),
   ("following_replied_user_ids", ReplyProof.ints (ofInts c.followingRepliedUserIds))]

/-- The candidate that a value is. A field that the value lacks has the default of Rust. -/
def candidateOf (served : String → Int) (v : Val) : Entry.Candidate :=
  let fs := ReplyProof.Example.fieldsOf v
  let nat (f : String) : Option Nat := match ReplyProof.lookup f fs with | some (.some (.int n)) => some n.toNat | _ => none
  let s := seenIn fs
  { tweetId := s.tweet.toNat, authorId := s.author.toNat, inReplyToTweetId := s.replyTo.map Int.toNat
    followingRepliedUserIds := (shownIn fs).map Int.toNat
    retweetedTweetId := nat "retweeted_tweet_id", retweetedUserId := nat "retweeted_user_id"
    ancestors := (match ReplyProof.lookup "ancestors" fs with | some (.list vs) => (ReplyProof.asInts vs).getD [] | _ => []).map Int.toNat
    servedType := match ReplyProof.lookup "served_type" fs with | some (.some (.tag t)) => some (served t) | _ => none }

/-- **The two components on the candidates of the conversions.** -/
def pairOf (U : Rest A) (K : Knobs A) : Pair (Query (Held A)) (Held A) where
  asked := askedIn
  start q := match q.hidden.inNetworkReplies with
    | .handle s => if s = "in_network_replies" then none else some ((K.filled q).map fun r => ⟨ReplyProof.u64 r.author, r.target⟩)
    | _ => some ((K.filled q).map fun r => ⟨ReplyProof.u64 r.author, r.target⟩)
  capi := K.capi
  outside := K.outside
  switch := K.switch
  min q := (K.min q).toInt
  max q := (K.max q).toInt
  fields x := fieldsIn (U.reads.candidate x)
  read v := .candidate (candidateOf K.served v)
  update c d := .candidate { U.reads.candidate c with followingRepliedUserIds := (U.reads.candidate d).followingRepliedUserIds }

variable (U : Rest A) (K : Knobs A)

theorem back {n : Int} (h : IsU64 n) : Int.ofNat n.toNat = n := Int.toNat_of_nonneg h.1

theorem backs {ns : List Int} (h : ∀ x ∈ ns, IsU64 x) : ofInts (ns.map Int.toNat) = ns := by
  rw [ofInts, List.map_map]
  exact (List.map_congr_left fun x m => back (h x m)).trans (List.map_id' ns)

theorem shown_in (c : Entry.Candidate) : shownIn (fieldsIn c) = ofInts c.followingRepliedUserIds := by
  show (ReplyProof.asInts ((ofInts c.followingRepliedUserIds).map .int)).getD [] = _
  rw [ReplyProof.as_ints]; rfl

theorem seen_in (c : Entry.Candidate) : seenIn (fieldsIn c) = ⟨c.tweetId, c.authorId, c.inReplyToTweetId.map Int.ofNat⟩ := by
  show ReplyProof.Seen.mk _ _ (match some (ReplyProof.optV (c.inReplyToTweetId.map Int.ofNat)) with | some (.some (.int n)) => some n | _ => none) = _
  cases c.inReplyToTweetId <;> rfl

/-- The ids that the pipeline has on a candidate are the ones that `candidates_to_scored_posts` reads. -/
theorem pair_shown (x : Held A) : (pairOf U K).shown x = ofInts (U.reads.candidate x).followingRepliedUserIds := shown_in _
theorem pair_seen (x : Held A) : (pairOf U K).seen x =
    ⟨(U.reads.candidate x).tweetId, (U.reads.candidate x).authorId, (U.reads.candidate x).inReplyToTweetId.map Int.ofNat⟩ := seen_in _

/-- **`Pair.Faithful` holds**, for any functions outside. -/
theorem faithful : (pairOf U K).Faithful where
  made q p := by
    show seenIn (fieldsIn (candidateOf K.served (candidateV q p))) = seenOf p
    have e : seenIn (ReplyProof.Example.fieldsOf (candidateV q p)) = seenOf p := by
      show ReplyProof.Seen.mk _ _ (match some (ReplyProof.optV (p.replyTo.bind natural)) with | some (.some (.int n)) => some n | _ => none) = _
      unfold seenOf
      cases p.replyTo.bind natural <;> rfl
    rw [seen_in]
    simp only [candidateOf, e]
    unfold seenOf
    simp only [ReplyProof.Seen.mk.injEq]
    refine ⟨back (u64_is _), back (u64_is _), ?_⟩
    cases h : p.replyTo.bind natural with
    | none => rfl
    | some n => exact congrArg some (back (natural_is h))
  hydrated ids h := by
    show some (ReplyProof.ints (ofInts ((shownIn [("following_replied_user_ids", ReplyProof.ints ids)]).map Int.toNat))) = _
    have e : shownIn [("following_replied_user_ids", ReplyProof.ints ids)] = ids := by
      show (ReplyProof.asInts (ids.map .int)).getD [] = ids
      rw [ReplyProof.as_ints]; rfl
    rw [e, backs h]
  held q rs h r m := by
    have same : rs = (K.filled q).map fun r => ⟨ReplyProof.u64 r.author, r.target⟩ := by
      simp only [pairOf] at h
      split at h
      · split at h
        · cases h
        · injection h with h; exact h.symm
      · injection h with h; exact h.symm
    rw [same] at m
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 m
    exact u64_is _
  update c d v h := by
    rw [ReplyProof.update_run _ _ _ _ _ _ v h]
    injection h with h
    rw [← h]
    rfl
  small q := by
    have a := (K.min q).toInt_lt
    have b := (K.max q).toInt_lt
    constructor
    · show (K.min q).toInt < two64; unfold two64; omega
    · show (K.max q).toInt < two64; unfold two64; omega

/-- The cell that `ScoredPostsQuery::new` made is empty. -/
theorem starts_empty {q : Query (Held A)} (b : ReplyProof.Blank q) : (pairOf U K).start q = none := by
  simp only [pairOf]
  rw [show q.hidden.inNetworkReplies = _ from b]
  rfl

end SharedTimeline
