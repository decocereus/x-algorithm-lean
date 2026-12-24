import FieldProof.Run
import NetworkProof.Carry
import OutputProof.Marshal
import PathProof.Example

/-!
`MutedUserIdsQueryHydrator`, from its two texts.

`hydrate` asks the social graph for the accounts that `query.user_id` muted, and `update` writes the answer to `user_features.muted_user_ids`. Both texts are parsed in `FieldProof.Src` and
`NetworkProof.Src`. `FieldProof.world` gives one answer whatever the arguments are. Here the service looks at the id that it is asked for, so the answer can depend on the viewer.
-/
namespace ViewerToFeed
open ServerProof (V Query queryV Remote)

variable {X : Type}

/-! ## The service -/

/-- **The social graph.** `muted n` is what it says about the accounts that `n` muted. It may fail. It does not panic, and it always answers. -/
structure Graph where
  muted : Nat → Except String (List Int)
  /-- The hydrator is on. In X it always is, as it has the default `enable`. `false` is for a negative control. -/
  asked : Bool := true

def replied : Except String (List Int) → Remote (V X)
  | .ok ids => .returns 1 false (.ok (.list (ids.map .int)))
  | .error e => .returns 1 false (.err (.str e))

/-- `FieldProof.world` with one method, `get_muted_user_ids`, which reads its argument. `d` is `ScoredPostsQuery::default()`. -/
def service (d : Query X) (muted : Nat → Except String (List Int)) : ServerProof.World X Unit :=
  { FieldProof.world d (fun _ => none) (fun _ => false) (fun _ => .unit) 0 with
    remote := fun c => if c.name = "get_muted_user_ids" then (match c.args with
      | [.nat n] => some (pure (replied (muted n)))
      | _ => none) else none }

/-! ## The two texts, for any query -/

section
set_option maxRecDepth 100000

/-- **`hydrate` asks for the viewer of its query**, and puts the answer into an otherwise default query. -/
theorem hydrate_text (d q : Query X) (f : Nat → List Int) :
    FieldProof.hydrated (service d fun n => .ok (f n)) FieldProof.Src.mutedUserIdsQueryHydrator "socialgraph_client" q =
      .ok (.ok (queryV { d with userFeatures.mutedUserIds := .list ((f q.userId).map .int) }), []) [] := by computes

/-- A failure is an `Err`. -/
theorem hydrate_fails (d q : Query X) (f : Nat → String) :
    FieldProof.hydrated (service d fun n => .error (f n)) FieldProof.Src.mutedUserIdsQueryHydrator "socialgraph_client" q = .ok (.err (.str (f q.userId)), []) [] := by computes
end

/-- **`update` writes this one field.** It is `NetworkProof.update_text` for this hydrator. -/
theorem update_is (q h : Query X) : NetworkProof.applied "MutedUserIdsQueryHydrator" (queryV q) (queryV h) =
    some (queryV { q with userFeatures.mutedUserIds := h.userFeatures.mutedUserIds }) := NetworkProof.update_text _ (by decide +kernel) q h

/-! ## As functions of the viewer and the list -/

/-- A query with nothing in it, for `ScoredPostsQuery::default()` and for the fields that these two texts do not read. -/
def blank : Query Nat := PathProof.Example.base.queryAt {} [] .scoredPosts {} none []

/-- `user_features.muted_user_ids` of a query. -/
def mutedIn (v : V Nat) : Option (List Int) := (ServerProof.readAt [.field "user_features", .field "muted_user_ids"] v).map OutputProof.ints

/-- **What `hydrate` finds for the viewer `n`**, by a run of its text. `none` would be a panic or a wait without end. -/
def looked (muted : Nat → Except String (List Int)) (n : Nat) : Option (Except String (List Int)) :=
  match FieldProof.hydrated (service blank muted) FieldProof.Src.mutedUserIdsQueryHydrator "socialgraph_client" { blank with userId := n } with
  | .ok (.ok v, _) _ => (mutedIn v).map Except.ok
  | .ok (.err (.str e), _) _ => some (.error e)
  | _ => none

def holding (ids : List Int) : Query Nat := { blank with userFeatures.mutedUserIds := .list (ids.map .int) }
/-- **The list after `update`**, by a run of its text on a query with `old` and the hydrated one with `new`. -/
def written (old new : List Int) : Option (List Int) := (NetworkProof.applied "MutedUserIdsQueryHydrator" (queryV (holding old)) (queryV (holding new))).bind mutedIn

theorem ints_are (ids : List Int) : OutputProof.ints (X := X) (.list (ids.map .int)) = ids := (OutputProof.ints_map id ids).trans (List.map_id ids)

section
set_option maxRecDepth 100000

theorem looked_ok (f : Nat → List Int) (n : Nat) : looked (fun n => .ok (f n)) n = some (.ok (f n)) := by
  have e : looked (fun n => .ok (f n)) n = some (.ok (OutputProof.ints (X := Nat) (.list ((f n).map .int)))) := by computes
  rw [e, ints_are]

theorem looked_err (f : Nat → String) (n : Nat) : looked (fun n => .error (f n)) n = some (.error (f n)) := by computes

theorem written_is (old new : List Int) : written old new = some new := by
  have e : written old new = some (OutputProof.ints (X := Nat) (.list (new.map .int))) := by computes
  rw [e, ints_are]
end

end ViewerToFeed
