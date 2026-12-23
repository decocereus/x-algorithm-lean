import FiveProof.Whole
import FiveProof.Order
import AttachProof.Ranked

/-!
One outside for all five scorers and the selector, and one request.

`AttachProof`, `PageProof` and `TopKProof` each have their own type of outside. Here the last two are *defined* from the first and from what is
new, so that nothing has to be assumed about how they agree: they have the same numbers, and one `PostCandidate::default()`.
-/
namespace FiveProof
open Bridge SelectorProof
open OutcomeProof (Fn M Past)
open AttachProof (Services Scorer Entry Dials Reads scorer)
open PageProof (asScore)
variable {F : Type}

/-! ## The outside -/

/-- Everything that the texts get from outside. All of it is arbitrary. -/
structure Outer (F : Type) where
  /-- What the first three scorers get: Phoenix, the ranker, the other services, the clock, the numbers, `PostCandidate::default()`. -/
  A : Services F
  /-- `f64::exp` -/
  exp : F → F
  /-- The numbers that `rand::rng()` gives to the exploration. -/
  draw : Nat → F
  /-- `sort_by`, `sort_unstable`, `sort_unstable_by` and `select_nth_unstable_by`. -/
  stable : SortFn F
  unstable : SortFn F
  nth : PageProof.NthFn F
  /-- How often a `while` may go round. -/
  fuel : Nat
  /-- `size_of::<PostCandidate>()` -/
  size : Nat
  /-- `global_stats_receiver()` for the last two scorers, and its `incr`. `none` is a panic. -/
  receiver : Option (Option (List (String × Val F)))
  incr : Val F → Val F → Val F → Option Unit
  /-- `CarouselScoring::from_query` and `CarouselScoring::score` -/
  scoring : Val F → Val F
  carouselScore : List (Arg F) → Env F → Res F (Val F)
  /-- The statistics and spans of `Selector::run`. -/
  probes : TopKProof.Probes F

/-- The numbers. All five scorers and the selector have the same. -/
abbrev Outer.fm (X : Outer F) : FloatModel F := X.A.core.cold.fm

/-- The fields of `PostCandidate::default()`. -/
def blankFields (A : Services F) : List (String × Val F) := match A.blank.enc with
  | .struct _ fs => fs
  | _ => []

/-- The outside of the last two scorers. -/
def Outer.page (X : Outer F) : PageProof.World F where
  fm := X.fm
  exp := X.exp
  draw := X.draw
  unstable := X.unstable
  nth := X.nth
  fuel := X.fuel
  blank := blankFields X.A
  receiver := X.receiver
  incr := X.incr

/-- The outside of `select`. Its `score` is the parsed `TopKScoreSelector::score`. -/
def Outer.top (X : Outer F) : TopKProof.World F where
  sel := { fm := X.fm, size := X.size, fuel := X.fuel, score := SelectorOrder.scoreMeth X.fm, stable := X.stable, unstable := X.unstable }
  scoring := X.scoring
  carouselScore := X.carouselScore

/-! ## The five scorers -/

/-- `PageDecodeRerankScorer`: the parsed `enable`, `score` and `update`, with the parsed `run` and `update_all` of the trait. -/
def Outer.decoder (X : Outer F) : Scorer F := scorer X.A (asScore (callFn { fm := X.fm } "Self" PageProof.Src.decodeEnable)) (asScore X.page.decodeScore)
  (OutcomeProof.updateFn X.A.out OutcomeProof.Src.decodeUpdate)
/-- `PageRlExplorationScorer` -/
def Outer.explorer (X : Outer F) : Scorer F := scorer X.A (asScore (callFn { fm := X.fm } "Self" PageProof.Src.exploreEnable)) (asScore X.page.exploreScore)
  (OutcomeProof.updateFn X.A.out OutcomeProof.Src.exploreUpdate)

/-- The scorers after the first two, by the names of their types. -/
def Outer.lastThree (X : Outer F) : List (String × Scorer F) :=
  [("VMRanker", AttachProof.ranker X.A), ("PageDecodeRerankScorer", X.decoder), ("PageRlExplorationScorer", X.explorer)]

/-- **The parsed scorer stage of the pipeline with all five scorers**, in the order of the parsed constructor (`constructor_order`). -/
def Outer.stage5 (X : Outer F) (b : OutcomeProof.Built) (q : AttachProof.Query F) (ws : List (Whole F)) : M F (Val F) :=
  AttachProof.pipelineFn X.A X.lastThree [AttachProof.pipelineV [b.enc, PageProof.decoder, PageProof.explorer], q.enc, .list (ws.map Whole.enc)]

/-- **The parsed `Selector::run`**, which calls the parsed `TopKScoreSelector::select`. -/
def Outer.selectorRun (X : Outer F) : Fn F := asScore (X.probes.run X.fm X.top.select)

abbrev selectorStage : String := "PipelineStage::Selector"

/-- **One request through the five scorers and into the selection.** The second line gets the value that the first one returned. -/
def Outer.request (X : Outer F) (b : OutcomeProof.Built) (q : AttachProof.Query F) (ws : List (Whole F)) : M F (Val F) := do
  let scored ← X.stage5 b q ws
  X.selectorRun [me, q.enc, scored, ctorV selectorStage]

/-! ## One request -/

/-- The switches that only the last two scorers and `select` read. `EnablePageDecodeRerank` and `EnableVideoCarousel` are in `Dials`, because the
first two scorers read them too. -/
structure Later (F : Type) where
  explore : Bool
  temperature : F
  topK : Nat
  moeSource : Bool
  phoenixMoe : Bool
  sid : Bool
  moeOnly : Bool
  popularOnly : Bool
  extra : Nat

/-- The same feature table has these values as well. -/
structure Reads' (tbl : List (String × Val F)) (l : Later F) : Prop where
  explore : assoc "EnablePageRlExploration" tbl = .some (.bool l.explore)
  temperature : assoc "PageRlExplorationTemperature" tbl = .some (.flt l.temperature)
  topK : assoc "PageRlExplorationTopK" tbl = .some (usz l.topK)
  moeSource : assoc "EnableVideoCarouselMoeSource" tbl = .some (.bool l.moeSource)
  phoenixMoe : assoc "EnablePhoenixMOESource" tbl = .some (.bool l.phoenixMoe)
  sid : assoc "EnableSidSource" tbl = .some (.bool l.sid)
  moeOnly : assoc "EnableVideoCarouselMoeOnly" tbl = .some (.bool l.moeOnly)
  popularOnly : assoc "EnableVideoCarouselPopularOnly" tbl = .some (.bool l.popularOnly)
  extra : assoc "VideoCarouselExtraCandidates" tbl = .some (usz l.extra)

/-- What the last two scorers read of this request. -/
def knobs (q : AttachProof.Query F) (k : Dials F) (l : Later F) : PageProof.Knobs F where
  cached := q.req.hasCached
  decode := k.decode
  explore := l.explore
  temperature := l.temperature
  topK := l.topK

/-- What `select` reads of this request. `ids` are the `seen_carousel_video_ids`. -/
def wanted (q : AttachProof.Query F) (k : Dials F) (l : Later F) (ids : List Nat) : TopKProof.Request F where
  request_type := q.kind
  video_carousel_eligible := q.eligible
  video_carousel_hidden := q.hidden
  is_bottom_request := q.bottom
  seen_carousel_video_ids := ids
  enable_video_carousel := k.carousel
  enable_video_carousel_moe_source := l.moeSource
  enable_phoenix_moe_source := l.phoenixMoe
  enable_sid_source := l.sid
  enable_video_carousel_moe_only := l.moeOnly
  enable_video_carousel_popular_only := l.popularOnly
  video_carousel_extra_candidates := l.extra

/-- The fields of the encoded request. -/
def queryFields (q : AttachProof.Query F) : List (String × Val F) := match q.enc with
  | .struct _ fs => fs
  | _ => []
theorem query_enc (q : AttachProof.Query F) : q.enc = PageProof.queryV (queryFields q) := rfl

theorem asks {q : AttachProof.Query F} {k : Dials F} {l : Later F} (r : Reads q.req.base.params k) (r' : Reads' q.req.base.params l) :
    PageProof.Asks (queryFields q) q.req.base.params (knobs q k l) where
  params := AttachProof.q_params q
  cached := AttachProof.q_cached q
  decode := r.decode
  explore := r'.explore
  temperature := r'.temperature
  topK := r'.topK

theorem wants {q : AttachProof.Query F} {k : Dials F} {l : Later F} {ids : List Nat} (r : Reads q.req.base.params k) (r' : Reads' q.req.base.params l)
    (seen : assoc "seen_carousel_video_ids" q.req.base.rest = .some (.set (ids.map u64))) :
    Wants (queryFields q) q.req.base.params (wanted q k l ids) where
  kind := AttachProof.q_kind q
  eligible := AttachProof.q_eligible q
  hidden := AttachProof.q_hidden q
  bottom := AttachProof.q_bottom q
  seen := by
    show OutcomeProof.fieldOf "seen_carousel_video_ids" q.enc = _
    rw [AttachProof.q_eq]
    simp [AttachProof.Query.full, OutcomeProof.Req.full, OutcomeProof.fieldOf, assoc]
    exact seen
  params := AttachProof.q_params q
  carousel := r.carousel
  moeSource := r'.moeSource
  phoenixMoe := r'.phoenixMoe
  sid := r'.sid
  moeOnly := r'.moeOnly
  popularOnly := r'.popularOnly
  extra := r'.extra

/-- **What is assumed about the outside**, for lists of `n` posts. No line says that a service answers or what it says. -/
structure Fits (X : Outer F) (q : AttachProof.Query F) (k : Dials F) (l : Later F) (ids : List Nat) (carousel : Whole F → F) (n : Nat) : Prop where
  /-- The switches are in the feature table, with their types. -/
  reads : Reads q.req.base.params k
  later : Reads' q.req.base.params l
  seen : assoc "seen_carousel_video_ids" q.req.base.rest = .some (.set (ids.map u64))
  /-- The order of floats, and the documented contracts of the library. -/
  float : FloatLaws X.fm
  total : TopKProof.TotalLaws X.fm
  stable : StableSort X.stable
  unstable : UnstableSort X.unstable
  nth : PageProof.Nth X.nth
  /-- `PostCandidate::default()` has no `page_rl_exploration_prob`. It is an `Option`. -/
  blank : assoc "page_rl_exploration_prob" X.A.empty.rest = .some .none
  /-- Room for the loops, and a list that fits in memory. -/
  fuel : n < X.fuel
  size : n < 2 ^ 64
  /-- A small length is zero as `f64` only if it is zero. `Selector::stat` asks. -/
  count : ∀ m, m ≤ 50 + l.extra → TopKProof.CountLaw X.fm m
  /-- `CarouselScoring::score` gives a number. -/
  carousel : Carousel whole X.top (queryFields q) carousel

theorem blank_page {X : Outer F} (h : assoc "page_rl_exploration_prob" X.A.empty.rest = .some .none) : PageProof.Blank X.page where
  score := by simp [Outer.page, blankFields, AttachProof.post_eq, Services.blank, AttachProof.Post.fields, assoc, OutcomeProof.optV]
  prob := by
    simpa [Outer.page, blankFields, AttachProof.post_eq, Services.blank, AttachProof.Post.fields, AttachProof.Post.extra, assoc] using h
end FiveProof
