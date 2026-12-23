import CacheProof.Eval

/-!
What the bodies do, without syntax. `CacheProof/Write.lean` and `CacheProof/Read.lean` prove that the texts do this.
-/
namespace CacheProof
open Bridge (Rs)
open XFilters (F64)
open NetworkProof (KeyOf)
variable {C : Type}

/-- **What the bodies see of a `PostCandidate`**, for candidates of any type. -/
structure View (C : Type) where
  author : C → Nat
  /-- `weighted_score` -/
  score : C → Option F64
  /-- `carousel_only` -/
  only : C → Bool
  /-- `prediction_request_id` -/
  prediction : C → Option Nat
  /-- `critic_cache_blob` of `ranker_vm_rank` -/
  blob : C → Option Bytes
  /-- `weighted_score = None` -/
  unscored : C → C
  /-- `in_network = Some(b)` -/
  mark : C → Bool → C

/-- **What the bodies see of a `ScoredPostsQuery`**, with the five switches that they read. -/
structure Asked where
  user : Nat := 0
  topics : List Int := []
  flag : Bool := false
  noVideos : Bool := false
  prediction : Nat := 0
  /-- `followed_user_ids`, as `i64` -/
  followed : List Int := []
  /-- `MaxPostsToCache` and `VideoCarouselExtraCandidates` -/
  cap : Nat := 750
  extras : Nat := 30
  /-- `EnableCachedCritic` and `RescoreCachedPostsAlways` -/
  critic : Bool := false
  rescore : Bool := false

def Asked.keyOf (q : Asked) : KeyOf := ⟨q.user, q.topics, q.flag, q.noVideos⟩

def ints (ns : List Int) : Val C := .list (ns.map .int)
def cands (cs : List C) : Val C := .list (cs.map .cand)
def optV {α : Type} (f : α → Val C) : Option α → Val C | some a => .some (f a) | none => .none

def Asked.params (q : Asked) : Val C := .struct "params" [("MaxPostsToCache", .int q.cap), ("VideoCarouselExtraCandidates", .int q.extras),
  ("EnableCachedCritic", .bool q.critic), ("RescoreCachedPostsAlways", .bool q.rescore)]

def Asked.val (q : Asked) : Val C := .struct "ScoredPostsQuery" [("user_id", .int q.user), ("topic_ids", ints q.topics),
  ("in_network_only", .bool q.flag), ("exclude_videos", .bool q.noVideos), ("params", q.params), ("prediction_id", .int q.prediction),
  ("user_features", .struct "UserFeatures" [("followed_user_ids", ints q.followed)])]

/-- What one call of the writer or the reader gets from the libraries, from Redis and from the two functions that these files do not
have. -/
structure Outside (C : Type) where
  key : KeyOf → String
  rank : C → C → Ordering := fun _ _ => .eq
  encode : List C → Except String Bytes
  decode : Bytes → Except String (List C)
  zip : Bytes → Except String Bytes := .ok
  unzip : Bytes → Except String Bytes := .ok
  dies : Bool := false
  reads : List Cmd → String → Read := fun _ _ => .silent
  writes : List Cmd → Cmd → Wrote := fun _ _ => .silent

def View.field (V : View C) (c : C) : String → Option (Val C)
  | "author_id" => some (.int (V.author c))
  | "weighted_score" => some (optV .num (V.score c))
  | "carousel_only" => some (.bool (V.only c))
  | "prediction_request_id" => some (optV (fun n : Nat => .int n) (V.prediction c))
  | "ranker_vm_rank" => some (optV (fun b => .struct "RankerVmRank" [("critic_cache_blob", .bytes b)]) (V.blob c))
  | _ => none

def View.assign (V : View C) (c : C) (f : String) (v : Val C) : Option C := match f, v with
  | "weighted_score", .none => some (V.unscored c)
  | "in_network", .some (.bool b) => some (V.mark c b)
  | _, _ => none

/-- The world before its functions and constants. -/
def base (V : View C) (o : Outside C) : World C :=
  { field := V.field, assign := V.assign, key := o.key, rank := o.rank, encode := o.encode, decode := o.decode, zip := o.zip, unzip := o.unzip
    dies := o.dies, reads := o.reads, writes := o.writes }

/-! ## The writer -/

/-- What the writer reads, for `SideEffects.toCache`, which was there before and is not derived from the text. -/
def writer (V : View C) (o : Outside C) (q : Asked) : ForYou.SideEffects.Writer C where
  weight := V.score
  only := V.only
  rank := sortBy o.rank
  rank_perm := by
    have one : ∀ (x : C) ys, (place o.rank x ys).Perm (x :: ys) := by
      intro x ys
      induction ys with
      | nil => exact .refl _
      | cons y ys ih => unfold place; split
                        · exact (ih.cons y).trans (.swap ..)
                        · exact .refl _
    intro xs
    induction xs with
    | nil => exact .refl _
    | cons x xs ih => exact (one x _).trans (ih.cons x)
  cap := q.cap
  extras := q.extras

/-- The posts of an entry: those of `selected`, then those of `non_selected`, if the weighted score is positive. The first `cap`
by score, then up to `extras` that are only for the carousel. -/
def kept (V : View C) (o : Outside C) (q : Asked) (selected others : List C) : List C :=
  ForYou.SideEffects.toCache (writer V o q) (selected ++ others)

def criticKey (k : String) : String := "critic-inputs_" ++ k

/-- The one blob that is stored beside the posts: the first that is not empty. -/
def firstBlob (V : View C) : List C → Option Bytes
  | [] => none
  | c :: cs => match V.blob c with | some b => if b = [] then firstBlob V cs else some b | none => firstBlob V cs

def ttl : Int := 180

/-- The bytes of an entry, or the error of the step that failed. -/
def payload (o : Outside C) (cs : List C) : Except String Bytes := match o.encode cs with
  | .error e => .error e
  | .ok json => if o.dies then .error "JoinError" else o.zip json

/-- The command for the critic, which the published default of its switch leaves out. -/
def criticCmd (V : View C) (o : Outside C) (q : Asked) (cs : List C) : Option Cmd :=
  if q.critic then some (match firstBlob V cs with
    | some b => .set (criticKey (o.key q.keyOf)) (toLe q.prediction ++ b) ttl
    | none => .del (criticKey (o.key q.keyOf)))
  else none

/-- **`side_effect`.** One `SET` of the posts, if they could be packed. What Redis says to it is the result. What it says about the
critic is not. -/
def written (V : View C) (o : Outside C) (q : Asked) (selected others : List C) : Done C :=
  match payload o (kept V o q selected others) with
  | .error e => .gave (.err (.str e)) []
  | .ok b =>
    let posts := Cmd.set (o.key q.keyOf) b ttl
    match criticCmd V o q (selected ++ others) with
    | none => match o.writes [] posts with
      | .done => .gave (.ok .unit) [posts]
      | .failed e => .gave (.err (.str e)) [posts]
      | .silent => .never [posts]
    | some c => match o.writes [] posts, o.writes [posts] c with
      | .silent, _ | _, .silent => .never [posts, c]
      | .done, _ => .gave (.ok .unit) [posts, c]
      | .failed e, _ => .gave (.err (.str e)) [posts, c]

/-! ## The reader -/

/-- What the reader gives to the query. -/
structure Found (C : Type) where
  posts : List C := []
  /-- `has_cached_posts` -/
  use : Bool := false
  rescore : Bool := false
  blob : Option Bytes := none

/-- `ScoredPostsQuery { cached_posts, .. }`. The fields that are not listed have the values of `Default`. -/
def Found.val (f : Found C) : Val C := .struct "ScoredPostsQuery" [("cached_posts", cands f.posts), ("has_cached_posts", .bool f.use),
  ("rescore_cached_posts", .bool f.rescore), ("cached_critic_blob", optV .bytes f.blob)]

/-- The posts that are not only for the carousel. -/
def normal (V : View C) (cs : List C) : List C := cs.filter (!V.only ·)

def unpack (b : Bytes) : Option (Nat × Bytes) := if b.length ≤ 8 then none else some (fromLe (b.take 8), b.drop 8)

/-- The blob, if it was written with the posts. -/
def criticOf (V : View C) (raw : Option Bytes) (cs : List C) : Option Bytes :=
  match raw, (normal V cs).findSome? V.prediction with
  | some raw, some pid => match unpack raw with
    | some (p, b) => if p = pid then some b else none
    | none => none
  | _, _ => none

/-- The posts of an entry as the reader takes them. -/
def opened (V : View C) (rescore : Bool) (cs : List C) : List C := if rescore then cs.map V.unscored else cs

/-- The command for the critic, and what came. -/
def criticRead (o : Outside C) (q : Asked) : List Cmd × Option Bytes :=
  let posts := Cmd.get (o.key q.keyOf)
  if q.critic && !q.rescore then
    ([posts, .get (criticKey (o.key q.keyOf))], match o.reads [posts] (criticKey (o.key q.keyOf)) with
      | .gave b => if b = [] then none else some b
      | _ => none)
  else ([posts], none)

/-- **`hydrate`.** An entry that is missing gives no posts, and one that cannot be read gives an error. -/
def found (V : View C) (o : Outside C) (q : Asked) : Except String (Option (Found C)) :=
  match o.reads [] (o.key q.keyOf) with
  | .silent => .error "Redis GET timed out after 300ms"
  | .failed e => .error e
  | .gave b => if b = [] then .ok none else match o.unzip b with
    | .error e => .error e
    | .ok json => match o.decode json with
      | .error e => .error e
      | .ok cs =>
        let posts := opened V q.rescore cs
        let use := decide (500 ≤ (normal V posts).length)
        .ok (some { posts, use, rescore := use && q.rescore, blob := if use then criticOf V (criticRead o q).2 posts else none })

/-! ## `in_network` -/

/-- **`InNetworkCandidateHydrator`.** The viewer wrote the post, or follows the author. -/
def follows (V : View C) (q : Asked) (c : C) : Bool := decide (V.author c = q.user) || (q.followed.map u64).contains (V.author c : Int)

end CacheProof
