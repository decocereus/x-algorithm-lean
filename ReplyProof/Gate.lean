import ReplyProof.Hydrate
import Activation
import HydrationProof.PublishedSource

/-!
When the two components run, and what `update` changes. These texts were already in the repository. Here they run on the
same values as `source` and `hydrate`.
-/
namespace ReplyProof
open HydrationProof.Published (followingRepliedUsersUpdate)

/-- `params.get(EnableFollowingRepliedUsersFacepile)` and the threshold. -/
def gate (switch : Bool) : World where
  param p := if p = "EnableFollowingRepliedUsersFacepile" then some (.bool switch) else none
  const := constant Src.viewerThreshold

/-- **`ThunderSource` is on unless there are cached posts.** -/
theorem thunder_gate (W : World) (self : Val) (q : Asked) (c : Option Val) :
    run W Activation.Src.ThunderSource [self, q.val] c = .gave (.bool !q.cached) c := by
  unfold run Activation.Src.ThunderSource
  crunch [names, Asked.val]

/-- **`FollowingRepliedUsersHydrator` is on** if at least 1000 accounts follow the viewer and the switch is on. An unknown
count is off. The authors of the posts play no part. -/
theorem reader_gate (switch : Bool) (self : Val) (q : Asked) (c : Option Val) :
    run (gate switch) Activation.Src.FollowingRepliedUsersHydrator [self, q.val] c =
      .gave (.bool (q.followers.any (fun n => decide (1000 ≤ n)) && switch)) c := by
  unfold run Activation.Src.FollowingRepliedUsersHydrator
  cases h : q.followers with
  | none => crunch [names, Asked.val, h, optV, Option.any_none, Bool.false_and]
  | some n =>
    by_cases l : (1000 : Int) ≤ n <;>
      crunch [names, Asked.val, h, optV, gate, constant, Src.viewerThreshold, l, Option.any_some, Bool.false_and, Bool.true_and]

/-- **`update` writes one field** and keeps every other one. -/
theorem update_run (W : World) (self : Val) (n m : String) (fs gs : List (String × Val)) (v : Val)
    (h : lookup "following_replied_user_ids" gs = some v) :
    updated W followingRepliedUsersUpdate self (.struct n fs) (.struct m gs) =
      some (.struct n (withField "following_replied_user_ids" v fs)) := by
  unfold updated followingRepliedUsersUpdate
  crunch [h]

theorem lookup_withField (f g : String) (v : Val) (fs : List (String × Val)) :
    lookup g (withField f v fs) = if g = f then some v else lookup g fs := by
  induction fs with
  | nil => simp only [withField, lookup]
  | cons a fs ih =>
    obtain ⟨k, w⟩ := a
    simp only [withField]
    by_cases h : f = k
    · subst h; simp only [ite_true, lookup]; split <;> rfl
    · simp only [h, ite_false, lookup, ih]
      by_cases h' : g = k
      · subst h'; simp [Ne.symm h]
      · simp only [h', ite_false]

end ReplyProof
