import FilterMissingProof.SourceEngagement
import FilterMissingProof.Common

/-!
# Helpers of `NewUserMinEngagementFilter` and `ZeroFavCodivertFilter`

The `filter` methods of both are **open**. The first counts drops through `iter_mut`, the second fills a map from authors to buckets while it splits the posts, and neither reader
has that. What is proven here is what their helpers do about missing counts.

**`satisfies_condition`.** A post passes a condition whose own count is missing, and one that divides by a missing view or like count. A count of zero is not missing. Dividing by
zero views, or by zero or fewer likes, makes the post fail. So a lookup that failed and one that found zero have opposite results.

**`is_zero_fav_only`.** Without a served type the answer is no. By the text of `filter`, read and not proven, such a post is kept.
-/
namespace FilterMissing
open Bridge
variable {F : Type}

/-! ## `satisfies_condition` -/

/-- `Condition`, with the variants by name. -/
def condV (metric mode : String) (op : Val F) (limit : F) : Val F :=
  .struct "Condition" [("metric", .str metric), ("mode", .str mode), ("op", op), ("threshold", .flt limit)]

/-- `raw_metric_value`, for a post whose count is `n`. It is any function here. `raw_missing` below is about its text. -/
def rawFn (n : Option F) : List (Arg F) → Env F → Res F (Val F) := fun _ s => .ok (optV .flt n) s
/-- `CompareOp::matches`, any function `cmp` that writes nothing. -/
def compareFn (cmp : F → F → Bool) : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [_, .val (.flt a), .val (.flt b)] => .ok (.bool (cmp a b)) s
  | _ => .stuck "matches"
def condFn (fm : FloatModel F) (n : Option F) (cmp : F → F → Bool) :=
  callFn { fm, fns := [("raw_metric_value", rawFn n)], meths := [("matches", false, compareFn cmp)] } "Self" Src.satisfiesCondition

variable (fm : FloatModel F) (cmp : F → F → Bool) (c : Cand F) (op : Val F) (limit : F) (s : Env F)

/-- **The count itself is missing: the condition holds**, for every metric, mode, operator and limit. -/
theorem missing_count_passes (metric mode : String) : condFn fm .none cmp [.val c.enc, .val (condV metric mode op limit)] s = .ok (.bool true) s := by
  simp [condFn, rust, Src.satisfiesCondition, condV, rawFn]

/-- **Per view, and the view count is missing: the condition holds.** -/
theorem missing_views_pass (metric : String) (h : metric ≠ "Metric::View") (n : F) (hv : assoc "view_count" c.rest = .some .none) :
    condFn fm (.some n) cmp [.val c.enc, .val (condV metric "Mode::PerView" op limit)] s = .ok (.bool true) s := by
  simp [condFn, rust, Src.satisfiesCondition, condV, rawFn, h, hv]

/-- **Per view, with zero views: it fails.** -/
theorem zero_views_fail (metric : String) (h : metric ≠ "Metric::View") (n : F) (hv : assoc "view_count" c.rest = .some (.some (u64 0))) :
    condFn fm (.some n) cmp [.val c.enc, .val (condV metric "Mode::PerView" op limit)] s = .ok (.bool false) s := by
  simp [condFn, rust, Src.satisfiesCondition, condV, rawFn, h, hv]

/-- **Per like, and the like count is missing: the condition holds.** -/
theorem missing_favs_pass (metric : String) (h : metric ≠ "Metric::Fav") (n : F) (hv : assoc "fav_count" c.rest = .some .none) :
    condFn fm (.some n) cmp [.val c.enc, .val (condV metric "Mode::PerFav" op limit)] s = .ok (.bool true) s := by
  simp [condFn, rust, Src.satisfiesCondition, condV, rawFn, h, hv]

/-- **Per like, with no likes: it fails.** -/
theorem no_favs_fail (metric : String) (h : metric ≠ "Metric::Fav") (n : F) (k : Int) (hk : k ≤ 0) (hv : assoc "fav_count" c.rest = .some (.some (i64V k))) :
    condFn fm (.some n) cmp [.val c.enc, .val (condV metric "Mode::PerFav" op limit)] s = .ok (.bool false) s := by
  simp [condFn, rust, Src.satisfiesCondition, condV, rawFn, h, hv, i64V, hk]

/-! ## `raw_metric_value` -/

/-- `as_deref` on a missing value. -/
def derefNone : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val .none] => .ok .none s
  | _ => .stuck "as_deref"
def sumFn (fm : FloatModel F) := callFn { fm } "Self" Src.engagementSum
def rawText (fm : FloatModel F) := callFn { fm, fns := [("engagement_sum", sumFn fm)], meths := [("as_deref", false, derefNone)] } "Self" Src.rawMetricValue

/-- The field that a metric cannot do without. The total needs only the like count: the text takes 0 for the other three. -/
def needed : List (String × String) :=
  [("Metric::Fav", "fav_count"), ("Metric::Reply", "reply_count"), ("Metric::Repost", "repost_count"), ("Metric::Quote", "quote_count"),
   ("Metric::Engagement", "fav_count"), ("Metric::View", "view_count"), ("Metric::Report", "post_engagement_counts"), ("Metric::NotInterested", "post_engagement_counts")]

/-- **`engagement_sum`** has no result without a like count. -/
theorem sum_missing (h : assoc "fav_count" c.rest = .some .none) : sumFn fm [.val c.enc] s = .ok .none s := by
  simp [sumFn, rust, Src.engagementSum, h]

/-- **`raw_metric_value`** has no result if that field is missing. With `missing_count_passes`, every condition on the metric then holds. -/
theorem raw_missing : ∀ m ∈ needed, assoc m.2 c.rest = .some .none → rawText fm [.val c.enc, .val (.str m.1)] s = .ok .none s := by
  intro m hm h
  simp only [needed, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rawText, rust, Src.rawMetricValue, h, sum_missing, derefNone]

/-! ## `is_zero_fav_only` -/

def zeroFav : String := "ServedType::ForYouPhoenixRetrievalZeroFav"
def zeroFavFn (fm : FloatModel F) := callFn { fm, consts := [("ServedType::ForYouPhoenixRetrievalZeroFav", ctorV zeroFav)] } "Self" Src.isZeroFavOnly
def zeroFavOnly (c : Cand F) : Bool := c.served_type == .some zeroFav && c.retrieval_sources.all fun x => x.served == zeroFav

/-- **`is_zero_fav_only`**, for all posts. The variant is a name, since the enum is not published. -/
theorem zeroFav_eq : zeroFavFn fm [.val c.enc] s = .ok (.bool (zeroFavOnly c)) s := by
  have eqs : ∀ a b : String, valEq fm (ctorV a) (ctorV b) = .some (a == b) := fun a b => valEq_ctorV fm a b
  have opt : ∀ a : Option String, valEq fm (optV ctorV a) (.some (ctorV zeroFav)) = .some (a == .some zeroFav) := fun a => valEq_optCtor fm a zeroFav
  have r : ∀ (s : Env F) (a : String), rd fm s (ctorV a) = .some (ctorV a) := fun _ _ => rfl
  have ro : ∀ (s : Env F) (a : Val F), rd fm s (.some a) = .some (.some a) := fun _ _ => rfl
  have rs : ∀ (s : Env F) (x : Source F), rd fm s x.enc = .some x.enc := fun _ _ => rfl
  have f : ∀ x : Source F, fieldV "served_type" x.enc = .some (ctorV x.served) := fun x => by simp [Source.enc, rust]
  simp [zeroFavFn, rust, Src.isZeroFavOnly, opt, ro]
  rw [allF_eq _ Source.enc fun x => x.served == zeroFav]
  · simp [rust, zeroFavOnly] <;> grind
  · intro x _
    simp [rust, eqs, r, rs, f]

/-- **Without a served type the answer is no**, whatever the retrieval sources are. -/
theorem no_served_type (h : c.served_type = .none) : zeroFavOnly c = false := by simp [zeroFavOnly, h]

end FilterMissing
