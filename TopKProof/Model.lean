import Bridge.Filters
import SelectorProof.Context

/-!
Posts and requests as the selector reads them, and what it should return, written without its text.
-/
namespace TopKProof
open Bridge SelectorProof
variable {F : Type}

/-! ## Data -/

/-- The `PostCandidate` fields that selection reads or writes. `rest` holds all the others, and
`phoenix_rest` those of `phoenix_scores`, so a theorem about all `Post` covers any values there. -/
structure Post (F : Type) where
  tweet_id : Nat
  retweeted_tweet_id : Option Nat := .none
  in_reply_to_tweet_id : Option Nat := .none
  score : Option F := .none
  has_video : Option Bool := .none
  media_count : Option Int := .none
  carousel_only : Bool := false
  video_carousel_extra : Bool := false
  retrieval_sources : List (Source F) := []
  video_open_score : Option F := .none
  phoenix_rest : List (String × Val F) := []
  rest : List (String × Val F) := []
  /-- A structure has one field of each name. These are the three that selection writes. -/
  rest_ok : ∀ p ∈ rest, p.1 ≠ "score" ∧ p.1 ≠ "carousel_only" ∧ p.1 ≠ "video_carousel_extra" := by simp

def Post.fields (c : Post F) : List (String × Val F) :=
  [("tweet_id", u64 c.tweet_id), ("retweeted_tweet_id", optV u64 c.retweeted_tweet_id),
   ("in_reply_to_tweet_id", optV u64 c.in_reply_to_tweet_id), ("score", optV .flt c.score),
   ("has_video", optV boolV c.has_video), ("media_count", optV i32V c.media_count),
   ("carousel_only", .bool c.carousel_only), ("video_carousel_extra", .bool c.video_carousel_extra),
   ("retrieval_sources", .list (c.retrieval_sources.map Source.enc)),
   ("phoenix_scores", .struct "PhoenixScores"
     (("video_open_score", optV .flt c.video_open_score) :: c.phoenix_rest))] ++ c.rest

def Post.enc (c : Post F) : Val F := .struct "PostCandidate" c.fields

/-- The `ScoredPostsQuery` fields and feature switches that selection reads. -/
structure Request (F : Type) where
  request_type : String := "RequestType::ForYou"
  video_carousel_eligible : Bool := false
  video_carousel_hidden : Bool := false
  is_bottom_request : Bool := false
  seen_carousel_video_ids : List Nat := []
  enable_video_carousel : Bool := false
  enable_video_carousel_moe_source : Bool := false
  enable_phoenix_moe_source : Bool := false
  enable_sid_source : Bool := false
  enable_video_carousel_moe_only : Bool := false
  enable_video_carousel_popular_only : Bool := false
  video_carousel_extra_candidates : Nat := 30
  params_rest : List (String × Val F) := []
  rest : List (String × Val F) := []

def Request.fields (q : Request F) : List (String × Val F) :=
  [("request_type", ctorV q.request_type),
   ("video_carousel_eligible", .bool q.video_carousel_eligible),
   ("video_carousel_hidden", .bool q.video_carousel_hidden),
   ("is_bottom_request", .bool q.is_bottom_request),
   ("seen_carousel_video_ids", .set (q.seen_carousel_video_ids.map u64)),
   ("params", .struct "Params" (
     [("EnableVideoCarousel", .bool q.enable_video_carousel),
      ("EnableVideoCarouselMoeSource", .bool q.enable_video_carousel_moe_source),
      ("EnablePhoenixMOESource", .bool q.enable_phoenix_moe_source),
      ("EnableSidSource", .bool q.enable_sid_source),
      ("EnableVideoCarouselMoeOnly", .bool q.enable_video_carousel_moe_only),
      ("EnableVideoCarouselPopularOnly", .bool q.enable_video_carousel_popular_only),
      ("VideoCarouselExtraCandidates", usz q.video_carousel_extra_candidates)] ++ q.params_rest))] ++ q.rest

def Request.enc (q : Request F) : Val F := .struct "ScoredPostsQuery" q.fields

/-! ## What selection should do -/

def popular : String := "ServedType::ForYouPhoenixRetrievalPopularVideo"
def moe : String := "ServedType::ForYouPhoenixRetrievalMoe"

/-- Posts from the mixture-of-experts source are for the carousel only. -/
def Request.moeCarouselOnly (q : Request F) : Bool :=
  q.enable_video_carousel_moe_source && !q.enable_phoenix_moe_source && !q.enable_sid_source

/-- The carousel is on for this request. -/
def Request.carousel (q : Request F) : Bool :=
  q.request_type == "RequestType::ForYou" && q.enable_video_carousel && !q.video_carousel_hidden &&
    !q.is_bottom_request && q.video_carousel_eligible

/-- The post may not take one of the 50 places. -/
def carouselOnly (q : Request F) (c : Post F) : Bool :=
  c.carousel_only || (!c.retrieval_sources.isEmpty && c.retrieval_sources.all fun s =>
    s.served == popular || s.served == moe && q.moeCarouselOnly)

/-- The switches that restrict carousel sources let this post through. -/
def allowed (q : Request F) (c : Post F) : Bool :=
  let moeOnly := q.enable_video_carousel_moe_only && !q.enable_sid_source
  let popularOnly := q.enable_video_carousel_popular_only
  !(moeOnly || popularOnly) || c.retrieval_sources.any fun s =>
    s.served == moe && moeOnly || s.served == popular && popularOnly

/-- One video, not a reply, with a video-open prediction. -/
def carouselVideo (c : Post F) : Bool :=
  c.has_video == some true && c.media_count.all (· ≤ 1) && c.in_reply_to_tweet_id.isNone &&
    c.video_open_score.isSome

def seen (q : Request F) (c : Post F) : Bool :=
  q.seen_carousel_video_ids.contains c.tweet_id ||
    q.seen_carousel_video_ids.contains (c.retweeted_tweet_id.getD c.tweet_id)

/-- The post may be appended as an extra. -/
def eligible (q : Request F) (c : Post F) : Bool := allowed q c && (carouselVideo c && !seen q c)

/-- What happens to a carousel-only post on its way to `non_selected`. -/
def Post.clear (c : Post F) : Post F := { c with score := .none, carousel_only := true }
def Post.mark (c : Post F) : Post F := { c with video_carousel_extra := true }

/-- A missing score counts as negative infinity. -/
def scoreOf (fm : FloatModel F) (c : Post F) : F := c.score.getD fm.negInf
def openScore (fm : FloatModel F) (c : Post F) : F := c.video_open_score.getD (fm.lit 0 1)

/-- Higher carousel score first, then higher video-open prediction, both by `total_cmp`. -/
def rankOrd (fm : FloatModel F) (score : Post F → F) (a b : Post F) : Ordering :=
  if fm.total (score b) (score a) = .eq then fm.total (openScore fm b) (openScore fm a)
  else fm.total (score b) (score a)

/-- The limit in `params/config.rs`. `limit_source` proves that it is the published one. -/
def limit : Nat := 50

/-- What is left after the first 50 of `order`: the others in that order, then the carousel-only posts,
cleared, in input order. -/
def leftOver (q : Request F) (order cs : List (Post F)) : List (Post F) :=
  order.drop limit ++ (cs.filter (carouselOnly q)).map Post.clear

/-- Eligible posts of `rest`, best first. -/
def ranking (fm : FloatModel F) (score : Post F → F) (q : Request F) (rest : List (Post F)) : List (Post F) :=
  (rest.filter (eligible q)).mergeSort fun a b => rankOrd fm score a b != .gt

/-- The copies that are appended when the carousel is on. -/
def extras (fm : FloatModel F) (score : Post F → F) (q : Request F) (rest : List (Post F)) : List (Post F) :=
  if q.carousel then ((ranking fm score q rest).take q.video_carousel_extra_candidates).map Post.mark else []

/-- The posts that compete for the 50 places. -/
def contenders (q : Request F) (cs : List (Post F)) : List (Post F) := cs.filter (!carouselOnly q ·)

/-- The contenders, highest score first, ties in input order. -/
def ordered (fm : FloatModel F) (q : Request F) (cs : List (Post F)) : List (Post F) :=
  descending fm (scoreOf fm) (contenders q cs)

/-- `selected` and `non_selected`, for contenders in the given order. -/
def pickFrom (fm : FloatModel F) (score : Post F → F) (q : Request F) (order cs : List (Post F)) :
    List (Post F) × List (Post F) :=
  (order.take limit ++ extras fm score q (leftOver q order cs), leftOver q order cs)

/-- **What `TopKScoreSelector::select` returns** if no contender's score is NaN. -/
def pick (fm : FloatModel F) (score : Post F → F) (q : Request F) (cs : List (Post F)) :
    List (Post F) × List (Post F) := pickFrom fm score q (ordered fm q cs) cs

end TopKProof
