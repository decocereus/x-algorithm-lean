import FieldProof.Names
import NetworkProof.Carry

/-!
The value of each field of a query. `leaves_complete` says that nothing else is in a query.
-/
namespace FieldProof
open Bridge (Rs)
open ServerProof NetworkProof
variable {X : Type}

/-- The value of a field. -/
def get (p : Path) (q : Query X) : V X := (readAt (p.map .field) (queryV q)).getD .unit

/-- The names of the fields before `user_features`, and after it. -/
def before : List String := (leaves.take 23).filterMap List.head?
def after : List String := (leaves.drop 29).filterMap List.head?

set_option maxRecDepth 100000 in
theorem fields_of_leaves (q : Query X) : q.fields = before.map (fun f => (f, get [f] q)) ++
    ("user_features", .struct "UserFeatures" ((["muted_keywords", "blocked_user_ids", "muted_user_ids", "followed_user_ids", "subscribed_user_ids",
      "follower_count"]).map fun f => (f, get ["user_features", f] q))) :: after.map (fun f => (f, get [f] q)) := by computes

/-- **Nothing else is in a query.** -/
theorem leaves_complete {a b : Query X} (h : ∀ p ∈ leaves, get p a = get p b) : a = b := by
  refine queryV_inj (congrArg (V.struct "ScoredPostsQuery") ?_)
  have one : ∀ fs : List String, (∀ f ∈ fs, [f] ∈ leaves) → fs.map (fun f => (f, get [f] a)) = fs.map fun f => (f, get [f] b) :=
    fun fs sub => List.map_congr_left fun f hf => by rw [h _ (sub f hf)]
  have six : (["muted_keywords", "blocked_user_ids", "muted_user_ids", "followed_user_ids", "subscribed_user_ids", "follower_count"].map
      fun f => (f, get ["user_features", f] a)) = ["muted_keywords", "blocked_user_ids", "muted_user_ids", "followed_user_ids", "subscribed_user_ids",
      "follower_count"].map fun f => (f, get ["user_features", f] b) := List.map_congr_left fun f hf => by
    rw [h _ ((by decide +kernel : ∀ f ∈ ["muted_keywords", "blocked_user_ids", "muted_user_ids", "followed_user_ids", "subscribed_user_ids",
      "follower_count"], ["user_features", f] ∈ leaves) f hf)]
  rw [fields_of_leaves a, fields_of_leaves b, one before (by decide +kernel), one after (by decide +kernel), six]

end FieldProof
