import TopKProof.Facts
import Delivery
import FilterComposition

/-!
`pick` and the hand-written model of selection in `Delivery.lean`.

`Delivery` uses exact numbers and has no NaN, infinities or negative zero. So the two agree on requests
where a map to rationals keeps every comparison that selection makes. `Reads` states that.
-/
namespace TopKProof
open Bridge SelectorProof
variable {F : Type}

def origin (n : String) : Delivery.Origin :=
  if n = popular then .popularVideo else if n = moe then .moe else .other

/-- A post in `Delivery`. `R` reads a number. `base` gives the fields that selection does not use. -/
def view (R : F → Rat) (base : List (String × Val F) → Delivery.Cand) (c : Post F) : Delivery.Cand :=
  { base c.rest with
    id := c.tweet_id, score := c.score.map R, sources := c.retrieval_sources.map (origin ·.served)
    carouselOnly := c.carousel_only, carouselExtra := c.video_carousel_extra, hasVideo := c.has_video
    mediaCount := c.media_count.map Int.toNat, inReplyTo := c.in_reply_to_tweet_id
    videoOpen := c.video_open_score.map R, retweetOf := c.retweeted_tweet_id }

/-- A request in `Delivery`. `other` gives the fields that selection does not use, and the carousel
score of a post. -/
def queryView (other : Delivery.PQuery) (q : Request F) : Delivery.PQuery :=
  { other with
    carousel := q.carousel, extras := q.video_carousel_extra_candidates
    moeCarousel := q.enable_video_carousel_moe_source, moeHome := q.enable_phoenix_moe_source
    sid := q.enable_sid_source, moeOnly := q.enable_video_carousel_moe_only
    popularOnly := q.enable_video_carousel_popular_only, seenVideos := q.seen_carousel_video_ids }

/-- The comparisons of selection are the same after the map to rationals. -/
structure Reads (fm : FloatModel F) (R : F → Rat) (score : Post F → F) (other : Delivery.PQuery)
    (base : List (String × Val F) → Delivery.Cand) (q : Request F) (cs : List (Post F)) : Prop where
  /-- Scores of contenders. A missing one counts as negative infinity, below every score present. -/
  scores : ∀ a ∈ contenders q cs, ∀ b ∈ contenders q cs, ∀ x y, a.score = .some x → b.score = .some y →
    fm.le x y = decide (R x ≤ R y)
  low : ∀ a ∈ contenders q cs, ∀ x, a.score = .some x → fm.le fm.negInf x = true ∧ fm.le x fm.negInf = false
  refl : fm.le fm.negInf fm.negInf = true
  /-- `total_cmp` of carousel scores and video-open predictions. -/
  carousel : ∀ a ∈ (leftOver q (ordered fm q cs) cs).filter (eligible q),
    ∀ b ∈ (leftOver q (ordered fm q cs) cs).filter (eligible q),
    (rankOrd fm score a b != .gt) = Delivery.ranksBefore (queryView other q) (view R base a) (view R base b)

variable {fm : FloatModel F} {R : F → Rat} {score : Post F → F} {other : Delivery.PQuery}
  {base : List (String × Val F) → Delivery.Cand} {q : Request F} {cs : List (Post F)}

theorem origin_pop (n : String) : (origin n = .popularVideo) = (n = popular) := by
  unfold origin
  by_cases h : n = popular <;> by_cases h' : n = moe <;> simp [h, h']

theorem origin_moe (n : String) : (origin n = .moe) = (n = moe) := by
  unfold origin
  by_cases h : n = popular <;> by_cases h' : n = moe <;> simp_all [popular, moe]

theorem carouselOnly_view (c : Post F) :
    Delivery.isCarouselOnly (queryView other q) (view R base c) = carouselOnly q c := by
  simp only [Delivery.isCarouselOnly, view, queryView, carouselOnly, List.isEmpty_map, List.all_map,
    Request.moeCarouselOnly]
  congr 3
  funext s
  simp only [Function.comp]
  have h1 := origin_pop s.served
  have h2 := origin_moe s.served
  cases h : origin s.served <;> simp_all [popular, moe]

theorem allowed_view (c : Post F) :
    Delivery.allowedSource (queryView other q) (view R base c) = allowed q c := by
  simp only [Delivery.allowedSource, view, queryView, allowed, List.any_map]
  congr 2
  funext s
  simp only [Function.comp]
  have h1 := origin_pop s.served
  have h2 := origin_moe s.served
  cases h : origin s.served <;> simp_all [popular, moe]

theorem eligible_view (c : Post F) : (Delivery.allowedSource (queryView other q) (view R base c) &&
    (Delivery.isCarouselVideo (view R base c) && !Delivery.wasSeen (queryView other q) (view R base c))) =
      eligible q c := by
  rw [allowed_view]
  have m : ((c.media_count.map Int.toNat).all fun n => decide (n ≤ 1)) = c.media_count.all fun n => decide (n ≤ 1) := by
    cases c.media_count with
    | none => rfl
    | some n => simp only [Option.map_some, Option.all_some, decide_eq_decide]; omega
  simp only [eligible, Delivery.isCarouselVideo, Delivery.wasSeen, Delivery.Cand.origId, view, queryView,
    carouselVideo, seen, m, Option.isSome_map]

theorem clear_view (c : Post F) : view R base c.clear =
    { view R base c with score := .none, carouselOnly := true } := rfl
theorem mark_view (c : Post F) : view R base c.mark = { view R base c with carouselExtra := true } := rfl

/-- **`pick` is `Delivery.selectTopK`.** So every theorem of `Delivery.lean` about its selector is about
what the parsed `select` returns, wherever `Reads` holds. -/
theorem pick_delivery (h : Reads fm R score other base q cs) :
    Delivery.select Delivery.phoenixSelector (queryView other q) (cs.map (view R base)) =
      ((pick fm score q cs).1.map (view R base), (pick fm score q cs).2.map (view R base)) := by
  have e1 : (cs.map (view R base)).filter (Delivery.isCarouselOnly (queryView other q)) =
      (cs.filter (carouselOnly q)).map (view R base) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun c _ => carouselOnly_view c
  have e2 : (cs.map (view R base)).filter (fun c => !Delivery.isCarouselOnly (queryView other q) c) =
      (contenders q cs).map (view R base) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun c _ => by simp [carouselOnly_view]
  have e3 : Delivery.sortDesc Delivery.Cand.key ((contenders q cs).map (view R base)) =
      (ordered fm q cs).map (view R base) := by
    refine (List.map_mergeSort fun a ha b hb => ?_).symm
    simp only [desc, scoreOf, view, Delivery.Cand.key]
    cases ea : a.score with
    | none => cases eb : b.score with
      | none => simp [Delivery.Sc.le, h.refl]
      | some y => simp [Delivery.Sc.le, h.low b hb y eb]
    | some x => cases eb : b.score with
      | none => simp [Delivery.Sc.le, h.low a ha x ea]
      | some y => simp [Delivery.Sc.le, h.scores b hb a ha y x eb ea]
  have e4 : ((ordered fm q cs).drop limit).map (view R base) ++
      ((cs.filter (carouselOnly q)).map (view R base)).map
        (fun c => { c with score := .none, carouselOnly := true }) =
      (leftOver q (ordered fm q cs) cs).map (view R base) := by
    rw [leftOver, List.map_append, List.map_map, List.map_map]; rfl
  simp only [Delivery.select, Delivery.phoenixSelector, ite_true, Delivery.selectTopK, Delivery.takeTop, e1, e2, e3]
  have top : Delivery.topK = limit := rfl
  rw [top, ← List.map_drop, e4]
  simp only [pick, pickFrom, List.map_append, ← List.map_take, Prod.mk.injEq, and_true]
  congr 1
  simp only [extras]
  change (if q.carousel = true then _ else _) = _
  by_cases hc : q.carousel = true
  · rw [ite_eq_left hc, ite_eq_left hc, List.filter_filter]
    have e5 : ((leftOver q (ordered fm q cs) cs).map (view R base)).filter (fun a =>
        (Delivery.isCarouselVideo a && !Delivery.wasSeen (queryView other q) a) &&
          Delivery.allowedSource (queryView other q) a) =
        ((leftOver q (ordered fm q cs) cs).filter (eligible q)).map (view R base) := by
      rw [List.filter_map]
      congr 1
      exact List.filter_congr fun c _ => by rw [Function.comp, Bool.and_comm, eligible_view]
    rw [e5]
    have e6 : (((leftOver q (ordered fm q cs) cs).filter (eligible q)).map (view R base)).mergeSort
        (Delivery.ranksBefore (queryView other q)) =
        (ranking fm score q (leftOver q (ordered fm q cs) cs)).map (view R base) :=
      (List.map_mergeSort h.carousel).symm
    rw [e6, ← List.map_take, List.map_map, List.map_map]
    rfl
  · rw [ite_eq_right hc, ite_eq_right hc]; rfl

/-! ## When `Reads` holds -/

/-- `rank` compares exact carousel scores, then exact video-open predictions, if `total_cmp` does. -/
theorem ranks_view (a b : Post F) (hz : R (fm.lit 0 1) = 0)
    (ha : other.carouselScore (view R base a) = R (score a)) (hb : other.carouselScore (view R base b) = R (score b))
    (h1 : fm.total (score b) (score a) = rat.total (R (score b)) (R (score a)))
    (h2 : fm.total (openScore fm b) (openScore fm a) = rat.total (R (openScore fm b)) (R (openScore fm a))) :
    (rankOrd fm score a b != .gt) = Delivery.ranksBefore (queryView other q) (view R base a) (view R base b) := by
  have o : ∀ c : Post F, (view R base c).videoOpen.getD 0 = R (openScore fm c) := by
    intro c
    cases h : c.video_open_score <;> simp [view, openScore, h, hz]
  have k : (queryView other q).carouselScore = other.carouselScore := rfl
  simp only [rankOrd, h1, h2, Delivery.ranksBefore, k, ha, hb, o, rat]
  generalize R (score a) = x
  generalize R (score b) = y
  generalize R (openScore fm a) = u
  generalize R (openScore fm b) = v
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
  by_cases h3 : y < x <;> by_cases h4 : y = x <;> by_cases h5 : v < u <;> by_cases h6 : v = u <;>
    simp [h3, h4, h5, h6] <;> grind

open ForYou.Numerics (val)

/-- On binary64, `total_cmp` orders finite numbers by value, if equal ones have the same sign bit. -/
theorem total_val (pow : Float → Float → Float) {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h : val x = val y → x = y) : (Machine.f64 pow).total x y = rat.total (val x) (val y) := by
  simp only [Machine.f64, rat]
  by_cases h1 : val x < val y
  · have := ForYou.ScoreBounds.totalKey_lt hx hy h1
    simp [h1, compare, compareOfLessAndEq, this]
  · by_cases h2 : val x = val y
    · rw [← h h2]
      simp [compare, compareOfLessAndEq]
    · have := ForYou.ScoreBounds.totalKey_lt hy hx (by grind)
      simp [h1, h2, compare, compareOfLessAndEq, show ¬ForYou.Scoring.totalKey x < ForYou.Scoring.totalKey y by omega,
        Int.ne_of_gt this]

/-- **`Reads` on binary64.** The scores that are compared are finite, `Delivery` is given the exact
carousel score of each post, and no two carousel scores or video-open predictions are zeros of
different sign, which `total_cmp` tells apart. -/
theorem reads_float (pow : Float → Float → Float) (score : Post Float → Float) (other : Delivery.PQuery)
    (base : List (String × Val Float) → Delivery.Cand) (q : Request Float) (cs : List (Post Float))
    (hs : ∀ a ∈ contenders q cs, ∀ x, a.score = .some x → x.isFinite = true)
    (hc : ∀ a ∈ leftOver q (ordered (Machine.f64 pow) q cs) cs, eligible q a = true →
      (score a).isFinite = true ∧ (openScore (Machine.f64 pow) a).isFinite = true ∧
        other.carouselScore (view val base a) = val (score a))
    (hz : ∀ a ∈ leftOver q (ordered (Machine.f64 pow) q cs) cs,
      ∀ b ∈ leftOver q (ordered (Machine.f64 pow) q cs) cs, eligible q a = true → eligible q b = true →
      (val (score a) = val (score b) → score a = score b) ∧
        (val (openScore (Machine.f64 pow) a) = val (openScore (Machine.f64 pow) b) →
          openScore (Machine.f64 pow) a = openScore (Machine.f64 pow) b)) :
    Reads (Machine.f64 pow) val score other base q cs where
  scores a ha b hb x y ea eb := by
    simp only [Machine.f64, decide_eq_decide]
    exact ForYou.Numerics.le_exact (hs a ha x ea) (hs b hb y eb)
  low a ha x ea := by
    have hx := hs a ha x ea
    have nx := Machine.finite_not_nan hx
    have g : Machine.grade x = 0 := by
      rcases Machine.kinds x with h | h | ⟨s, h⟩
      · rw [nx] at h; cases h
      · exact h.2
      · exfalso
        have := Machine.kinds x
        unfold Float.isFinite Float.Model.isFinite at hx
        rw [h] at hx
        cases hx
    have ni : (-(1 / 0) : Float).isNaN = false ∧ Machine.grade (-(1 / 0)) = -1 := by decide +kernel
    simp only [Machine.f64, decide_eq_true_iff, decide_eq_false_iff_not, (Machine.order_float ni.1 nx).2,
      (Machine.order_float nx ni.1).2, ni.2, g]
    constructor <;> omega
  refl := by simp only [Machine.f64]; decide +kernel
  carousel a ha b hb := by
    have ha := List.mem_filter.mp ha
    have hb := List.mem_filter.mp hb
    obtain ⟨a1, a2, a3⟩ := hc a ha.1 ha.2
    obtain ⟨b1, b2, b3⟩ := hc b hb.1 hb.2
    have z := hz b hb.1 a ha.1 hb.2 ha.2
    exact ranks_view a b (by simp only [Machine.f64]; decide +kernel) a3 b3 (total_val pow b1 a1 z.1)
      (total_val pow b2 a2 z.2)

end TopKProof
