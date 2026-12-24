import LateSelectionProof.Run

/-!
A post as `select_videos` reads it, and which videos it should return, written without its text.

`LateSelectionProof.Late` is a post whose fields the late filters can find by name. `select_videos` reads ten more fields. A `Clip` is a `Late` post in which these can
be found too. Their values are arbitrary. No law says what a service wrote, only that a field has the type of its declaration.
-/
namespace CarouselSelectionProof
open Bridge SelectorProof
open LateSelectionProof (Late)
variable {F : Type}

/-! ## Data -/

/-- An element of a slice `[f32]` with this value. It is not a `Val.flt`, so `Bridge.eval` is stuck on arithmetic with it. Only `f64::from` opens it. -/
def num32 (x : F) : Val F := .ctor "f32" [.flt x]
def vectorV (v : List F) : Val F := .list (v.map num32)
def codesV (c : List Int) : Val F := .list (c.map i32V)

/-- What `select_videos` and the functions that it calls read of a post, besides the media id and the hashes, which are in `Late.facts`. -/
structure Details (F : Type) where
  author : Nat
  /-- `retweeted_user_id`: the author of the reposted post. -/
  via : Option Nat := none
  replyTo : Option Nat := none
  quoted : Option Nat := none
  hasVideo : Option Bool := none
  mediaCount : Option Int := none
  /-- `video_aspect_ratio`, an `f32`. It is only compared with 1. `f32` embeds in `f64` with its order and its NaN, so the value in `f64` decides the same. -/
  aspect : Option F := none
  /-- `phoenix_scores.video_open_score` -/
  opening : Option F := none
  /-- `semantic_ids` -/
  codes : Option (List Int) := none
  /-- `video_embedding`, as the exact values of its `f32` numbers. -/
  vector : Option (List F) := none

/-- The fields `fs` have these values. They may have any others, in any order. -/
structure Details.In (d : Details F) (fs : List (String × Val F)) : Prop where
  author : assoc "author_id" fs = some (u64 d.author)
  via : assoc "retweeted_user_id" fs = some (optV u64 d.via)
  replyTo : assoc "in_reply_to_tweet_id" fs = some (optV u64 d.replyTo)
  quoted : assoc "quoted_tweet_id" fs = some (optV u64 d.quoted)
  hasVideo : assoc "has_video" fs = some (optV boolV d.hasVideo)
  mediaCount : assoc "media_count" fs = some (optV i32V d.mediaCount)
  aspect : assoc "video_aspect_ratio" fs = some (optV .flt d.aspect)
  opening : ∃ rest, assoc "phoenix_scores" fs = some (.struct "PhoenixScores" rest) ∧ assoc "video_open_score" rest = some (optV .flt d.opening)
  codes : assoc "semantic_ids" fs = some (optV codesV d.codes)
  vector : assoc "video_embedding" fs = some (optV vectorV d.vector)

/-- **A post that `select_videos` can read.** -/
structure Clip (F : Type) where
  post : Late F
  more : Details F
  has : more.In post.fields

abbrev Clip.enc (c : Clip F) : Val F := c.post.enc

/-! ## The three switches -/

/-- The last three arguments of `select_videos`. -/
structure Rule (F : Type) where
  /-- `dedupe_by_author` -/
  byAuthor : Bool
  /-- `semantic_id_dedupe_levels` -/
  levels : Nat
  /-- `embedding_dedupe_threshold` -/
  threshold : Option F

/-- `VIDEO_CAROUSEL_MAX_VIDEOS`. `most_source` proves that it is the published one. -/
def most : Nat := 5
/-- `VIDEO_CAROUSEL_MIN_VIDEOS`. `least_source` proves that it is the published one. -/
def least : Nat := 3

/-! ## Which posts may be shown -/

/-- One video, not a reply, with a video-open prediction. -/
def Clip.eligible (c : Clip F) : Bool :=
  c.more.hasVideo == some true && c.more.mediaCount.all (· ≤ 1) && c.more.replyTo.isNone && c.more.opening.isSome
/-- Taller than wide. An aspect ratio that is missing, 1 or NaN is not enough. -/
def Clip.vertical (fm : FloatModel F) (c : Clip F) : Bool := c.more.aspect.any fun r => fm.lt r (fm.lit 10 1)
def shown (fm : FloatModel F) (c : Clip F) : Bool := c.eligible && c.vertical fm

/-! ## The order -/

/-- A missing prediction counts as 0. An eligible post has one. -/
def Clip.opened (fm : FloatModel F) (c : Clip F) : F := c.more.opening.getD (fm.lit 0 1)
/-- Higher carousel score first, then higher video-open prediction, both by `total_cmp`. -/
def order (fm : FloatModel F) (score : Late F → F) (a b : Clip F) : Ordering :=
  if fm.total (score b.post) (score a.post) = .eq then fm.total (b.opened fm) (a.opened fm) else fm.total (score b.post) (score a.post)
/-- The posts that may be shown, best first. Ties stay in the order of the pool. -/
def ranked (fm : FloatModel F) (score : Late F → F) (pool : List (Clip F)) : List (Clip F) :=
  (pool.filter (shown fm)).mergeSort fun a b => order fm score a b != .gt

/-! ## When two videos are too alike -/

/-- `get_original_author_id`: of a repost, the author of the reposted post. -/
def Clip.author (c : Clip F) : Nat := c.more.via.getD c.more.author
/-- `semantic_id_prefix`: the first `n` codes. None if there are fewer than `n`, if the ids are missing, or if `n` is 0. -/
def Clip.code (n : Nat) (c : Clip F) : Option (List Int) := (c.more.codes.filter fun l => decide (n ≤ l.length) && decide (0 < n)).map (·.take n)
/-- The embedding, if embeddings are compared and the post quotes none. -/
def Clip.vector (t : Option F) (c : Clip F) : Option (List F) := if t.isSome && c.more.quoted.isNone then c.more.vector else none

/-- Dot product and both squared norms, over the pairs. -/
def sums (fm : FloatModel F) (t : F × F × F) (p : F × F) : F × F × F :=
  (fm.add t.1 (fm.mul p.1 p.2), fm.add t.2.1 (fm.mul p.1 p.1), fm.add t.2.2 (fm.mul p.2 p.2))
/-- `cosine_similarity`. `root` is `f64::sqrt`. The longer vector is cut. A vector with norm 0 is like nothing. -/
def cosine (fm : FloatModel F) (root : F → F) (a b : List F) : F :=
  let t := (a.zip b).foldl (sums fm) (fm.lit 0 1, fm.lit 0 1, fm.lit 0 1)
  if fm.eq t.2.1 (fm.lit 0 1) || fm.eq t.2.2 (fm.lit 0 1) then fm.lit 0 1 else fm.div t.1 (fm.mul (root t.2.1) (root t.2.2))

def used {α : Type} [DecidableEq α] (xs : List α) (k : α) : Bool := xs.any fun x => decide (x = k)

/-- The post has a media id among `ms` or a hash among `hs`. -/
def copied (ms : List Nat) (hs : List String) (v : Clip F) : Bool := v.post.facts.media.any (used ms) || v.post.md5s.any (used hs)
def authored (g : Rule F) (as : List Nat) (v : Clip F) : Bool := g.byAuthor && used as v.author
def coded (g : Rule F) (ps : List (List Int)) (v : Clip F) : Bool := (v.code g.levels).any (used ps)
/-- The embedding is at least as close to one of `es` as the threshold. -/
def close (fm : FloatModel F) (root : F → F) (t : Option F) (es : List (List F)) (o : Option (List F)) : Bool :=
  t.any fun t => o.any fun e => es.any fun k => fm.le t (cosine fm root k e)

/-- The media ids of the feed above and of the videos kept so far. -/
def mediaOf (above : List (Late F)) (kept : List (Clip F)) : List Nat := above.filterMap (·.facts.media) ++ kept.filterMap (·.post.facts.media)
def hashesOf (above : List (Late F)) (kept : List (Clip F)) : List String := above.flatMap (·.md5s) ++ kept.flatMap (·.post.md5s)

section
variable (fm : FloatModel F) (root : F → F) (g : Rule F) (above : List (Late F))

/-- `v` may not stand next to the videos in `kept`. -/
def clash (kept : List (Clip F)) (v : Clip F) : Bool :=
  copied (mediaOf above kept) (hashesOf above kept) v || authored g (kept.map Clip.author) v || coded g (kept.filterMap (Clip.code g.levels)) v ||
    close fm root g.threshold (kept.filterMap (Clip.vector g.threshold)) (v.vector g.threshold)

/-- One video more. -/
def addClip (kept : List (Clip F)) (v : Clip F) : List (Clip F) :=
  if kept.length = most then kept else if clash fm root g above kept v then kept else kept ++ [v]
/-- What `take_distinct` keeps of a list. -/
def distinct (vs : List (Clip F)) : List (Clip F) := vs.foldl (addClip fm root g above) []

/-- **What `select_videos` returns**: from the best to the worst, each video that does not clash with one kept before it, five at most. Fewer than three are none. -/
def choose (score : Late F → F) (pool : List (Clip F)) : List (Clip F) :=
  let kept := distinct fm root g above (ranked fm score pool)
  if kept.length < least then [] else kept
end

end CarouselSelectionProof
