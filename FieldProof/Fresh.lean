import FieldProof.Own
import HandlerQueries

/-!
What is in the query before any hydrator runs.

`dflt` is `Default::default()` of the type of a field. A query is `Fresh` if every field that some hydrator writes has that value, except
`served_ids`, which the client sends. `received_fresh` proves this of the query that a pipeline receives, for all twelve methods.
-/
namespace FieldProof
open ServerProof HandlerProof NetworkProof WiringProof
open ForYou
variable {X K : Type}

/-- The fields that some hydrator of the release writes. -/
def written : List Path := leaves.filter fun p => (Src.hydrates.map (·.1)).any fun t => (fields t).contains p

theorem written_kinds : (∀ p ∈ written, p ∈ flags ++ collections ++ options) ∧ (∀ p ∈ flags ++ collections ++ options, p ∈ written) ∧
    (flags ++ collections ++ options).Nodup := by decide +kernel

/-- Nothing was hydrated yet, and the client sent `ids`. -/
structure Fresh (q : Query X) (ids : List Nat) : Prop where
  served : get ["served_ids"] q = enc ids
  rest : ∀ p ∈ written, p ≠ ["served_ids"] → get p q = dflt p

/-- The parts of a query that hold these fields. -/
structure Unhydrated (q : Query X) (ids : List Nat) : Prop where
  hidden : q.hidden = Services.emptyHidden
  served : q.servedIds = ids
  features : ∃ keywords followers, q.userFeatures = ⟨keywords, .list [], .list [], .list [], .list [], followers⟩
  setting : q.underTheHoodSettingEnabled = false
  limited : q.underTheHoodTraceLimited = false

set_option maxRecDepth 100000 in
theorem Unhydrated.fresh {q : Query X} {ids : List Nat} (u : Unhydrated q ids) : Fresh q ids := by
  obtain ⟨hidden, served, ⟨k, n, features⟩, setting, limited⟩ := u
  cases q
  subst hidden served features setting limited
  refine ⟨by computes, ?_⟩
  suffices (flags ++ collections.tail ++ options).map (fun p => get p _) = (flags ++ collections.tail ++ options).map (dflt (X := X)) from
    fun p hp n => List.map_inj_left.mp this p ((by decide +kernel : ∀ p ∈ written, p ≠ ["served_ids"] → p ∈ flags ++ collections.tail ++ options) p hp n)
  computes

/-- `ScoredPostsQuery::new` makes such a query, by `new_source` from its text. -/
theorem query_unhydrated (S : Services X K) (p : Entry.ProtoQuery) (os : List (String × String)) (rt : Entry.RequestType) (v : Entry.ViewerData)
    (r : Option Int) (h : History X K) : Unhydrated (S.queryAt p os rt v r h) p.servedIds := ⟨rfl, rfl, ⟨_, _, rfl⟩, rfl, rfl⟩

theorem cursor_unhydrated (S : Services X K) {q : Query X} {ids : List Nat} (u : Unhydrated q ids) (text : String) :
    Unhydrated (S.withCursor text q) ids := by
  unfold Services.withCursor
  split
  · exact ⟨u.1, u.2, u.3, u.4, u.5⟩
  · split <;> exact ⟨u.1, u.2, u.3, u.4, u.5⟩

theorem urt_unhydrated (S : Services X K) {q : Query X} {ids : List Nat} (u : Unhydrated q ids) (s : Entry.StratoContext) (p : Entry.ProtoQuery) :
    Unhydrated (S.adjustUrt s p q) ids := cursor_unhydrated S (q := Services.urtFields s p q) ⟨u.1, u.2, u.3, u.4, u.5⟩ _

/-- **Every query that a server method hands to a pipeline is fresh.** All twelve methods, and any answers of the services. -/
theorem received_fresh (T : Servers X K) {e : Entry.Endpoint} {m : X} {a : Ask} {h : History X K} {q : Query X} (is : T.sent e m a h = some q) :
    ∃ p, asked e a = some p ∧ Fresh q p.servedIds := by
  obtain ⟨p, v, r, ask, -, -, -, -, rfl⟩ := T.sent_iff.mp is
  refine ⟨p, ask, Unhydrated.fresh ?_⟩
  have u := query_unhydrated T.base p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h
  generalize T.base.queryAt p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h = q0 at u ⊢
  cases e with
  | scoredPosts | forYou => exact u
  | debugScoredPosts | debugForYou | debugRankedFollowing | debugFollowing | phoenixScores | debugPhoenixScores => exact ⟨u.1, u.2, u.3, u.4, u.5⟩
  | forYouUrt => exact urt_unhydrated _ u _ _
  | debugForYouUrt => exact urt_unhydrated _ (q := { q0 with returnBackboneScores := true }) ⟨u.1, u.2, u.3, u.4, u.5⟩ _ _
  | rankedFollowingUrt | followingUrt => exact urt_unhydrated _ (q := { q0 with inNetworkOnly := true }) ⟨u.1, u.2, u.3, u.4, u.5⟩ _ _

end FieldProof
