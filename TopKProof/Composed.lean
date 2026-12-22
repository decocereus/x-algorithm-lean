import TopKProof.Facts
import FilterComposition
import MachineBridge

/-!
`pickFrom` and the hand-written selection stage in `FilterComposition.lean`.

`FilterComposition.topKSelect` leaves what it does not model to arbitrary functions in `Services`: which
posts were retrieved for the carousel only, the order of carousel videos, and the order that a NaN score
leaves. Its theorems hold for all of them. So they apply to the parsed code if, for each request, some
choice gives the parsed result. `pick_composed` gives that choice.

One thing cannot be chosen freely. `Cand` has no `carousel_only` field, and `flagged` is a function of
`Cand`. If two posts of a request differ only in fields that `Cand` leaves out, one flagged and one not,
no choice works: `TopKSelection.composition_needs_flags`. Different IDs rule that out.
-/
namespace TopKProof
open Bridge SelectorProof FilterComposition XFilters
variable {F : Type}

/-- How `Filters.lean` reads a post: its numbers, its source names, and the fields that selection does not
use. `base` may look at everything except the three fields that selection writes. -/
structure Reading (fm : FloatModel F) where
  num : F → F64
  nan : ∀ x, fm.nan x = (num x == .nan)
  le : ∀ x y, fm.nan x = false → fm.nan y = false → fm.le x y = !(num y).lt (num x)
  low : num fm.negInf = .ninf
  served : String → Served
  popular : ∀ n, served n = .popularVideo ↔ n = popular
  moe : ∀ n, served n = .moe ↔ n = moe
  base : Post F → Cand
  base_clear : ∀ c, base c.clear = base c
  base_mark : ∀ c, base c.mark = base c

variable {fm : FloatModel F} {score : Post F → F} {q : Request F} {order cs : List (Post F)}

/-- A post in `Filters.lean`. -/
def Reading.view (R : Reading fm) (c : Post F) : Cand :=
  { R.base c with
    id := .ofNat c.tweet_id, retweetOf := c.retweeted_tweet_id.map .ofNat
    replyTo := c.in_reply_to_tweet_id.map .ofNat, score := c.score.map R.num
    sources := c.retrieval_sources.map (R.served ·.served), carouselExtra := c.video_carousel_extra
    hasVideo := c.has_video, mediaCount := c.media_count, openScore := c.video_open_score.map R.num }

def requestType (n : String) : RequestType :=
  if n = "RequestType::ForYou" then .forYou
  else if n = "RequestType::RankedFollowing" then .rankedFollowing
  else if n = "RequestType::Following" then .following
  else if n = "RequestType::PhoenixScores" then .phoenixScores else .scoredPosts

/-- A request in `Filters.lean`. `other` gives the fields that selection does not use. -/
def filterQuery (other : Query) (q : Request F) : Query :=
  { other with
    requestType := requestType q.request_type, isBottom := q.is_bottom_request
    carouselEligible := q.video_carousel_eligible, carouselHidden := q.video_carousel_hidden
    seenVideos := q.seen_carousel_video_ids.map .ofNat
    p := { other.p with
      enableVideoCarousel := q.enable_video_carousel
      enableVideoCarouselMoeOnly := q.enable_video_carousel_moe_only
      enableVideoCarouselPopularOnly := q.enable_video_carousel_popular_only }
    x := { other.x with sidEnabled := q.enable_sid_source } }

/-- The IDs of a post are `u64`. -/
def Post.Ids (c : Post F) : Prop := c.tweet_id < 2 ^ 64 ∧ ∀ r, c.retweeted_tweet_id = .some r → r < 2 ^ 64
/-- Every ID of a call is a `u64`. The published types ensure it. -/
structure Ids (q : Request F) (cs : List (Post F)) : Prop where
  posts : ∀ c ∈ cs, c.Ids
  seen : ∀ i ∈ q.seen_carousel_video_ids, i < 2 ^ 64

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : UInt64.ofNat a = .ofNat b ↔ a = b := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · exact fun h => h ▸ rfl

theorem contains_ids {xs : List Nat} {n : Nat} (h : ∀ i ∈ xs, i < 2 ^ 64) (hn : n < 2 ^ 64) :
    (xs.map UInt64.ofNat).contains (.ofNat n) = xs.contains n := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨i, m, e⟩ => (ofNat_inj (h i m) hn).mp e ▸ m, fun m => ⟨n, m, rfl⟩⟩

/-! ## The published predicates -/

variable (R : Reading fm) (other : Query)

theorem carousel_view : carouselEnabled (filterQuery other q) = q.carousel := by
  have : (requestType q.request_type == .forYou) = (q.request_type == "RequestType::ForYou") := by
    unfold requestType
    by_cases h : q.request_type = "RequestType::ForYou"
    · simp [h]
    · rw [ite_eq_right h, beq_eq_false_iff_ne.mpr h]
      repeat' split
      all_goals rfl
  simp [carouselEnabled, filterQuery, Request.carousel, this]

theorem served_view (c : Post F) (a b : Bool) :
    (R.view c).sources.any (fun s => s == .moe && a || s == .popularVideo && b) =
      c.retrieval_sources.any fun s => s.served == moe && a || s.served == popular && b := by
  simp only [Reading.view, List.any_map]
  congr 1
  funext s
  have h1 : (R.served s.served == .popularVideo) = (s.served == popular) := by
    rw [Bool.eq_iff_iff]; simp [R.popular]
  have h2 : (R.served s.served == .moe) = (s.served == moe) := by rw [Bool.eq_iff_iff]; simp [R.moe]
  simp [h1, h2]

theorem extraOk_view {c : Post F} (hc : c.Ids) (hs : ∀ i ∈ q.seen_carousel_video_ids, i < 2 ^ 64) :
    extraOk (filterQuery other q) (R.view c) = eligible q c := by
  have a : XFilters.allowedSource (filterQuery other q) (R.view c) = allowed q c := by
    simp only [XFilters.allowedSource, allowed, served_view]; rfl
  have e1 : (R.view c).original = .ofNat (c.retweeted_tweet_id.getD c.tweet_id) := by
    simp only [Cand.original, Reading.view]
    cases c.retweeted_tweet_id <;> rfl
  have e2 : c.retweeted_tweet_id.getD c.tweet_id < 2 ^ 64 := by
    cases h : c.retweeted_tweet_id with
    | none => exact hc.1
    | some r => exact hc.2 r h
  have s : ((filterQuery other q).seenVideos.contains (R.view c).id ||
      (filterQuery other q).seenVideos.contains (R.view c).original) = seen q c := by
    rw [e1]
    simp only [filterQuery, Reading.view, seen, contains_ids hs hc.1, contains_ids hs e2]
  simp only [extraOk, a, s, eligible, carouselVideo]
  simp only [Reading.view, Option.isNone_map, Option.isSome_map, Bool.and_assoc]

theorem clear_filters (c : Post F) : R.view c.clear = { R.view c with score := none } := by
  simp only [Reading.view, R.base_clear]; rfl
theorem mark_filters (c : Post F) : R.view c.mark = { R.view c with carouselExtra := true } := by
  simp only [Reading.view, R.base_mark]; rfl
theorem key_view (c : Post F) : rankKey (R.view c) = R.num (scoreOf fm c) := by
  cases h : c.score <;> simp [rankKey, Reading.view, scoreOf, h, R.low]

/-! ## The stable sort -/

/-- NaN read as negative infinity, so that the order below is one on every value. -/
def fixed : F64 → F64
  | .nan => .ninf
  | x => x
def keyLe (a b : Cand) : Bool := !(fixed (rankKey a)).lt (fixed (rankKey b))

theorem keyLe_trans (a b c : Cand) (h1 : keyLe a b = true) (h2 : keyLe b c = true) : keyLe a c = true := by
  simp only [keyLe, Bool.not_eq_true'] at *
  refine F64.not_lt_trans ?_ h1 h2
  cases rankKey b <;> simp [fixed]

theorem keyLe_total (a b : Cand) : (keyLe a b || keyLe b a) = true := by
  simp only [keyLe, Bool.or_eq_true, Bool.not_eq_true']
  cases h : (fixed (rankKey a)).lt (fixed (rankKey b))
  · exact .inl rfl
  · exact .inr (F64.lt_asymm h)

theorem place_at (x : Cand) (as bs : List Cand) (hx : rankKey x ≠ .nan)
    (ha : ∀ a ∈ as, rankKey a ≠ .nan ∧ keyLe x a = false) (hb : ∀ b ∈ bs, rankKey b ≠ .nan ∧ keyLe x b = true) :
    place x (as ++ bs) = as ++ x :: bs := by
  have fix : ∀ {v : F64}, v ≠ .nan → fixed v = v := by intro v h; cases v <;> simp_all [fixed]
  induction as with
  | nil => cases bs with
    | nil => rfl
    | cons b bs =>
      obtain ⟨n, h⟩ := hb b (by simp)
      simp only [keyLe, fix hx, fix n, Bool.not_eq_true'] at h
      simp [FilterComposition.place, h]
  | cons a as ih =>
    obtain ⟨n, h⟩ := ha a (by simp)
    simp only [keyLe, fix hx, fix n, Bool.not_eq_false'] at h
    simp only [List.cons_append, FilterComposition.place, h, ite_true]
    rw [ih fun a m => ha a (by simp [m])]

/-- Without NaN, the insertion sort of `FilterComposition` is the stable descending sort. -/
theorem place_sort (xs : List Cand) (h : ∀ x ∈ xs, rankKey x ≠ .nan) :
    xs.foldr place [] = xs.mergeSort keyLe := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨as, bs, e1, e2, e3⟩ := List.mergeSort_cons keyLe_trans keyLe_total x xs
    have mem : ∀ y ∈ as ++ x :: bs, rankKey y ≠ .nan := fun y m =>
      h y ((List.mergeSort_perm _ _).mem_iff.mp (e1 ▸ m))
    have o := List.pairwise_mergeSort keyLe_trans keyLe_total (x :: xs)
    rw [e1, List.pairwise_append] at o
    rw [List.foldr_cons, ih fun y m => h y (by simp [m]), e2, e1]
    exact place_at x as bs (h x (by simp)) (fun a m => ⟨mem a (by simp [m]), by simpa using e3 a m⟩)
      fun b m => ⟨mem b (by simp [m]), (List.pairwise_cons.mp o.2.1).1 b m⟩

theorem ordered_view (hn : ∀ c ∈ contenders q cs, fm.nan (scoreOf fm c) = false) :
    ((contenders q cs).map R.view).foldr place [] = (ordered fm q cs).map R.view := by
  have nn : ∀ c ∈ contenders q cs, rankKey (R.view c) ≠ .nan := fun c m e => by
    have := hn c m
    rw [R.nan, ← key_view, e] at this
    cases this
  rw [place_sort _ fun x m => by
    obtain ⟨c, m', rfl⟩ := List.mem_map.mp m; exact nn c m']
  refine (List.map_mergeSort fun a ha b hb => ?_).symm
  have fix : ∀ {v : F64}, v ≠ .nan → fixed v = v := by intro v h; cases v <;> simp_all [fixed]
  rw [desc, keyLe, fix (nn a ha), fix (nn b hb), key_view, key_view, R.le _ _ (hn b hb) (hn a ha)]

/-! ## The choice of services -/

/-- The function that answers `b` for `a` and nothing else. -/
def answer (a b xs : List Cand) : List Cand := if xs = a then b else xs
theorem answer_perm {a b : List Cand} (h : b.Perm a) (xs : List Cand) : (answer a b xs).Perm xs := by
  unfold answer
  split
  · next e => exact e ▸ h
  · exact .refl _

/-- `s` with what selection reads for this call: the flags of `cs`, the two switches, the order of the
eligible videos, and the order in which `sort` left the contenders. Scorers and hydrators are those of `s`. -/
def linked (s : Services) (score : Post F → F) (q : Request F) (cs order : List (Post F))
    (h : order.Perm (contenders q cs)) : Services :=
  { s with
    flagged := fun x => cs.any fun c => R.view c == x && c.carousel_only
    moeCarouselOnly := fun _ => q.moeCarouselOnly
    extras := fun _ => q.video_carousel_extra_candidates
    rank := fun _ => answer (((leftOver q order cs).filter (eligible q)).map R.view)
      ((ranking fm score q (leftOver q order cs)).map R.view)
    rank_perm := fun _ => answer_perm ((ranking_perm _).map _)
    unordered := answer ((contenders q cs).map R.view) (order.map R.view)
    unordered_perm := answer_perm (h.map _) }

/-- Posts that `Filters.lean` cannot tell apart have the same flag. -/
def SameFlags (cs : List (Post F)) : Prop :=
  ∀ c ∈ cs, ∀ d ∈ cs, R.view c = R.view d → c.carousel_only = d.carousel_only

/-- Different IDs are enough. `DropDuplicatesFilter` is the first filter and ensures them. -/
theorem flags_of_ids (hi : ∀ c ∈ cs, c.Ids) (h : (cs.map (·.tweet_id)).Nodup) : SameFlags R cs := by
  intro c hc d hd e
  have e : c.tweet_id = d.tweet_id := (ofNat_inj (hi c hc).1 (hi d hd).1).mp (congrArg Cand.id e)
  clear hi
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · exact absurd (List.mem_map.mpr ⟨d, hd, e.symm⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨c, hc', e⟩) h.1
    · exact ih h.2 hc' hd

/-- **`pickFrom` is `FilterComposition.topKSelect`** with the services `linked`, and its second list is
`FilterComposition.unselected`. If no contender has a NaN score, `order` must be the stable sort. -/
theorem pick_composed (s : Services) (hi : Ids q cs) (hf : SameFlags R cs)
    (h : order.Perm (contenders q cs))
    (ho : (∀ c ∈ contenders q cs, fm.nan (scoreOf fm c) = false) → order = ordered fm q cs) :
    topKSelect (linked R s score q cs order h) (filterQuery other q) (cs.map R.view) =
      (pickFrom fm score q order cs).1.map R.view ∧
    unselected (linked R s score q cs order h) (filterQuery other q) (cs.map R.view) =
      (pickFrom fm score q order cs).2.map R.view := by
  let L := linked R s score q cs order h
  have only : ∀ c ∈ cs, FilterComposition.carouselOnly L (filterQuery other q) (R.view c) = carouselOnly q c := by
    intro c m
    have f : L.flagged (R.view c) = c.carousel_only := by
      show (cs.any fun d => R.view d == R.view c && d.carousel_only) = _
      rw [Bool.eq_iff_iff, List.any_eq_true]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨d, hd, e, k⟩ => (hf d hd c m e) ▸ k, fun k => ⟨c, m, rfl, k⟩⟩
    have g : ∀ t : Bridge.Source F, (R.served t.served == .popularVideo || (R.served t.served == .moe && q.moeCarouselOnly)) =
        (t.served == popular || t.served == moe && q.moeCarouselOnly) := by
      intro t
      have h1 : (R.served t.served == .popularVideo) = (t.served == popular) := by
        rw [Bool.eq_iff_iff]; simp [R.popular]
      have h2 : (R.served t.served == .moe) = (t.served == moe) := by rw [Bool.eq_iff_iff]; simp [R.moe]
      rw [h1, h2]
    have k : L.moeCarouselOnly (filterQuery other q) = q.moeCarouselOnly := rfl
    simp only [FilterComposition.carouselOnly, f, k, carouselOnly]
    simp only [Reading.view, List.isEmpty_map, List.all_map, Function.comp_def, g]
  have e1 : (cs.map R.view).filter (FilterComposition.carouselOnly L (filterQuery other q)) =
      (cs.filter (carouselOnly q)).map R.view := by
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr only)
  have e2 : (cs.map R.view).filter (!FilterComposition.carouselOnly L (filterQuery other q) ·) =
      (contenders q cs).map R.view := by
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun c m => by simp [only c m])
  have e3 : pool L (filterQuery other q) (cs.map R.view) = order.map R.view := by
    rw [pool, e2, FilterComposition.ranked]
    split
    · exact ite_eq_left rfl
    · next hn =>
      have hn : ∀ c ∈ contenders q cs, fm.nan (scoreOf fm c) = false := by
        intro c m
        rw [R.nan, ← key_view]
        cases e : rankKey (R.view c) == .nan
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨_, List.mem_map_of_mem m, e⟩) hn
      rw [ho hn]
      exact ordered_view R hn
  have e4 : unselected L (filterQuery other q) (cs.map R.view) = (leftOver q order cs).map R.view := by
    rw [unselected, e3, e1, leftOver, List.map_append, List.map_drop, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun c _ => ?_)
    exact (clear_filters R c).symm
  refine ⟨?_, e4⟩
  have ids : ∀ c ∈ leftOver q order cs, c.Ids := by
    intro c m
    rcases List.mem_append.mp m with m | m
    · exact hi.posts c (List.mem_filter.mp (h.mem_iff.mp (List.mem_of_mem_drop m))).1
    · obtain ⟨d, m', rfl⟩ := List.mem_map.mp m
      exact hi.posts d (List.mem_filter.mp m').1
  have e5 : ((leftOver q order cs).map R.view).filter (extraOk (filterQuery other q)) =
      ((leftOver q order cs).filter (eligible q)).map R.view := by
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun c m => extraOk_view R other (ids c m) hi.seen)
  have e6 : extraVideos L (filterQuery other q) (cs.map R.view) =
      (extras fm score q (leftOver q order cs)).map R.view := by
    rw [extraVideos, carousel_view, e4, e5, extras]
    split
    · have r : L.rank (filterQuery other q) (((leftOver q order cs).filter (eligible q)).map R.view) =
          (ranking fm score q (leftOver q order cs)).map R.view := ite_eq_left rfl
      have x : L.extras (filterQuery other q) = q.video_carousel_extra_candidates := rfl
      rw [r, x, ← List.map_take, List.map_map, List.map_map]
      exact List.map_congr_left fun c _ => (mark_filters R c).symm
    · rfl
  show topKSelect L _ _ = _
  rw [topKSelect, e3, e6, pickFrom, List.map_append, List.map_take]
  rfl

/-- `linked` changes nothing about scoring and hydration. -/
theorem linked_stages (s : Services) (h : order.Perm (contenders q cs)) (k : List Component) (p : Query)
    (xs : List Cand) :
    scoreAll (linked R s score q cs order h) k p xs = scoreAll s k p xs ∧
      hydrateAll (linked R s score q cs order h) k p xs = hydrateAll s k p xs := ⟨rfl, rfl⟩

/-! ## Binary64 -/

/-- The value that `Filters.lean` stores for a float. Both zeros are 0. -/
def num64 (x : Float) : F64 :=
  if x.isNaN then .nan else if Machine.grade x = 0 then .fin (ForYou.Numerics.val x)
  else if Machine.grade x < 0 then .ninf else .pinf

theorem num64_nan (x : Float) : x.isNaN = (num64 x == .nan) := by
  unfold num64
  cases x.isNaN
  · simp only [Bool.false_eq_true, ite_false]; repeat' split
    all_goals rfl
  · rfl

theorem grade_cases (x : Float) : Machine.grade x = -1 ∨ Machine.grade x = 0 ∨ Machine.grade x = 1 := by
  unfold Machine.grade; split <;> simp

theorem val_infinite (x : Float) (h : Machine.grade x ≠ 0) : ForYou.Numerics.val x = 0 := by
  unfold Machine.grade at h
  unfold ForYou.Numerics.val
  cases e : x.toModel.unpack <;> simp_all [ForYou.Numerics.uval]

theorem num64_le (x y : Float) (hx : x.isNaN = false) (hy : y.isNaN = false) :
    decide (x ≤ y) = !(num64 y).lt (num64 x) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, (Machine.order_float hx hy).2]
  simp only [num64, hx, hy, Bool.false_eq_true, ite_false]
  have vx := val_infinite x
  have vy := val_infinite y
  rcases grade_cases x with a | a | a <;> rcases grade_cases y with b | b | b <;>
    simp_all [F64.lt, Rat.not_lt]

/-- The three source names that selection tells apart from the rest, and no other field. -/
def plainServed (n : String) : Served := if n = popular then .popularVideo else if n = moe then .moe else .other 0

/-- A reading of binary64 posts. `base` gives the other fields. -/
def reading64 (pow : Float → Float → Float) (base : Post Float → Cand) (h1 : ∀ c, base c.clear = base c)
    (h2 : ∀ c, base c.mark = base c) : Reading (Machine.f64 pow) where
  num := num64
  nan := num64_nan
  le := num64_le
  low := by simp only [Machine.f64]; decide +kernel
  served := plainServed
  popular n := by unfold plainServed; repeat' split
                  all_goals simp_all [popular, moe]
  moe n := by unfold plainServed; repeat' split
              all_goals simp_all [popular, moe]
  base := base
  base_clear := h1
  base_mark := h2

end TopKProof
