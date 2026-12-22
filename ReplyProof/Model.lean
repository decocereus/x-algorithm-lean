import ReplyProof.Eval
import ReplyProof.Source

/-!
What the two bodies compute, written out, and the values their arguments have in the evaluator.
-/
namespace ReplyProof

/-! ## The data -/

/-- A post as Thunder sends it: the fields that `ThunderSource` reads, all `i64`. -/
structure Light where
  post : Int
  author : Int
  replyTo : Option Int := none
  conversation : Option Int := none
  sourcePost : Option Int := none
  sourceUser : Option Int := none
  deriving DecidableEq, Repr

/-- `InNetworkReply` -/
structure Reply where
  author : Int
  target : Int
  deriving DecidableEq, Repr

/-- The fields of a `PostCandidate` that `hydrate` reads. -/
structure Seen where
  tweet : Int
  author : Int
  replyTo : Option Int := none
  deriving DecidableEq, Repr

/-! ## `ThunderSource::source` -/

/-- The replies among the posts. Ids wrap to `u64`, also a negative one. -/
def repliesOf (ps : List Light) : List Reply := ps.filterMap fun p => p.replyTo.map fun t => ⟨u64 p.author, u64 t⟩

/-- `u64::try_from(id).ok()`: a negative id is dropped. -/
def natural (n : Int) : Option Int := if 0 ≤ n ∧ n < two64 then some n else none

/-- `OnceLock::set`: the first write stays. -/
def writeOnce {α : Type} (cell : Option α) (v : α) : Option α := match cell with | some w => some w | none => some v

/-- The ancestors: the post replied to, then the root if it is another one. -/
def ancestorsOf (p : Light) : List Int := match p.replyTo.bind natural with
  | some r => r :: match p.conversation.bind natural with
    | some root => if root ≠ r then [root] else []
    | none => []
  | none => []

/-- What `hydrate` will read of the candidate made from a post. -/
def seenOf (p : Light) : Seen := ⟨u64 p.post, u64 p.author, p.replyTo.bind natural⟩

/-! ## `FollowingRepliedUsersHydrator::hydrate` -/

/-- The authors of replies to `target`, without the excluded ones: ascending, each once. -/
def authorsOf (excluded : List Int) (rs : List Reply) (target : Int) : List Int :=
  dedup (sortInts ((rs.filter fun r => !excluded.contains r.author && r.target == target).map (·.author)))

/-- Those that a candidate can show: without its own author. -/
def othersOf (excluded : List Int) (rs : List Reply) (c : Seen) : List Int :=
  (authorsOf excluded rs c.tweet).filter (· != c.author)

/-- A root post with at least `min` such authors. -/
def eligible (min : Int) (excluded : List Int) (rs : List Reply) (c : Seen) : Bool :=
  c.replyTo.isNone && decide (min ≤ (othersOf excluded rs c).length)

/-- The user ids for each candidate, from first to last, when `used` slots are taken. -/
def faces (min max : Int) (excluded : List Int) (rs : List Reply) : Int → List Seen → List (List Int)
  | _, [] => []
  | used, c :: cs =>
    if eligible min excluded rs c ∧ used < max then (othersOf excluded rs c).take 3 :: faces min max excluded rs (used + 1) cs
    else [] :: faces min max excluded rs used cs

/-! ## Their values -/

def optV : Option Int → Val | some n => .some (.int n) | none => .none

def Light.val (p : Light) : Val := .struct "LightPost" [("post_id", .int p.post), ("author_id", .int p.author),
  ("in_reply_to_post_id", optV p.replyTo), ("conversation_id", optV p.conversation), ("source_post_id", optV p.sourcePost),
  ("source_user_id", optV p.sourceUser)]

def Reply.val (r : Reply) : Val := .struct "InNetworkReply" [("author_id", .int r.author), ("in_reply_to_tweet_id", .int r.target)]

def cellV (c : Option (List Reply)) : Option Val := c.map fun rs => .list (rs.map Reply.val)

def Seen.fields (c : Seen) : List (String × Val) :=
  [("tweet_id", .int c.tweet), ("author_id", .int c.author), ("in_reply_to_tweet_id", optV c.replyTo)]

def Seen.val (c : Seen) : Val := .struct "PostCandidate" c.fields

/-- The fields of `ScoredPostsQuery` that the two bodies read. Other fields cannot be read. -/
structure Asked where
  user : Int := 0
  followed : List Int := []
  blocked : List Int := []
  muted : List Int := []
  seen : List Int := []
  /-- `query.decider` is `Some`. -/
  decider : Bool := false
  inNetworkOnly : Bool := false
  /-- `user_features.follower_count`: how many accounts follow the **viewer**. -/
  followers : Option Int := none
  /-- `has_cached_posts` -/
  cached : Bool := false

def Asked.val (q : Asked) : Val := .struct "ScoredPostsQuery" [
  ("user_id", .int q.user),
  ("user_features", .struct "UserFeatures" [("followed_user_ids", ints q.followed), ("blocked_user_ids", ints q.blocked), ("muted_user_ids", ints q.muted), ("follower_count", optV q.followers)]),
  ("seen_ids", ints q.seen), ("params", .tag "params"), ("decider", if q.decider then .some (.tag "decider") else .none),
  ("in_network_only", .bool q.inNetworkOnly), ("has_cached_posts", .bool q.cached), ("in_network_replies", .cell)]

/-- `excluded_author_ids` -/
def Asked.excluded (q : Asked) : List Int := (q.blocked ++ q.muted).map u64

/-- `ThunderSource`, with or without its capi client. -/
def thunder (capi : Bool) : Val := .struct "ThunderSource" [("thunder_client", .tag "thunder_client"),
  ("thunder_capi_client", if capi then .some (.tag "capi") else .none)]

def servedType (q : Asked) : Val := .tag (if q.inNetworkOnly then "ServedType::RankedFollowing" else "ServedType::ForYouInNetwork")

/-- The candidate made from a post. `hydrate` reads the first three fields. -/
def candidateV (q : Asked) (p : Light) : Val := .struct "PostCandidate" ((seenOf p).fields ++ [
  ("retweeted_tweet_id", optV (p.sourcePost.bind natural)), ("retweeted_user_id", optV (p.sourceUser.bind natural)),
  ("ancestors", ints (ancestorsOf p)), ("served_type", .some (servedType q)),
  ("retrieval_sources", .list [.app "RetrievalSource::from_served_type" [servedType q]])])

/-! ## What each asks outside -/

inductive Answer
  | posts (ps : List Light)
  | refused (e : Val)
  | panics
  | never

/-- What `source` asks outside. -/
structure Outside where
  maxResults : Val := .int 0
  algorithm : Val := .int 0
  /-- `quality_factor::apply` -/
  quality : Val → Val := id
  /-- The decider `enable_thunder_capi_home_mixer`. -/
  viaCapi : Bool := false
  channel : Bool := true
  /-- What Thunder answers to a request. `true`: through the capi client. -/
  rpc : Bool → Val → Answer := fun _ _ => .never

/-- The constant that a `const` item declares. -/
def constant (item : Bridge.Rs) (x : String) : Option Val := match item with
  | .const n _ (.int v _) => if x = n then some (.int v) else none
  | .const n _ (.str v) => if x = n then some (.str v) else none
  | _ => none

def Answer.remote : Answer → Remote
  | .posts ps => .posts (ps.map Light.val)
  | .refused e => .refused e
  | .panics => .panics
  | .never => .never

def Outside.world (o : Outside) : World where
  param p := if p = "ThunderMaxResults" then some o.maxResults else if p = "ThunderAlgorithm" then some o.algorithm else none
  const := constant Src.capiDecider
  decides d := d = "enable_thunder_capi_home_mixer" && o.viaCapi
  quality := o.quality
  channel := o.channel
  rpc who r := match who with
    | .tag _ => (o.rpc true r).remote
    | _ => (o.rpc false r).remote

/-- `GetInNetworkPostsRequest` -/
def request (o : Outside) (q : Asked) : Val := .struct "GetInNetworkPostsRequest" [
  ("user_id", .int q.user), ("following_user_ids", ints (q.followed.map u64)), ("max_results", o.quality o.maxResults),
  ("exclude_tweet_ids", ints q.seen), ("algorithm", o.algorithm), ("debug", .bool false), ("is_video_request", .bool false),
  ("per_author_limits", .none)]

/-- **What Thunder answered `source`.** Without a channel it is not asked. -/
def answered (o : Outside) (capi : Bool) (q : Asked) : Answer :=
  let byCapi := capi && q.decider && o.viaCapi
  if byCapi || o.channel then
    match o.rpc byCapi (request o q) with
    | .refused e => .refused (.app "format!" (if byCapi then [.str "ThunderSource(capi): {e}"] else [.str "ThunderSource: {}", e]))
    | a => a
  else .refused (.str "ThunderSource: no available channel")

/-- **`source`**: the cell changes only if posts came, and only if it was empty. -/
def fetches (q : Asked) (cell : Option (List Reply)) : Answer → Done
  | .posts ps => .gave (.ok (.list (ps.map (candidateV q)))) (cellV (writeOnce cell (repliesOf ps)))
  | .refused e => .gave (.err e) (cellV cell)
  | .panics => .panicked (cellV cell)
  | .never => .never (cellV cell)

/-- What `hydrate` asks outside: two parameters. `build_reply_author_map` runs its text. -/
def hydrating (min max : Int) : World where
  param p := if p = "FollowingRepliedUsersFacepileMinUsers" then some (.int min)
    else if p = "FollowingRepliedUsersFacepileMaxPosts" then some (.int max) else none
  const := constant Src.facepileMaxUsers
  own f vs := if f = "Self::build_reply_author_map" then
    match run {} Src.buildReplyAuthorMap vs none with | .gave v _ => some v | _ => none
    else none

/-- One answer of `hydrate`. -/
def faceV (ids : List Int) : Val := .ok (.struct "PostCandidate" [("following_replied_user_ids", ints ids)])

end ReplyProof
