import FollowingProof.Texts
import PipelineWiring

/-!
What the three query hydrators of Following change in the query, from the text of their `update`.
-/
namespace FollowingProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X : Type} (F : Facts X) (fns : Fns X)

/-- `ServedHistoryQueryHydrator::update`. -/
def withHistory (q h : Query X) : Query X := { q with
  servedIds := h.servedIds
  hidden := { q.hidden with
    servedHistory := h.hidden.servedHistory, whoToFollowEligible := h.hidden.whoToFollowEligible
    feedSurveyEligible := h.hidden.feedSurveyEligible, videoCarouselEligible := h.hidden.videoCarouselEligible } }

/-- `PastRequestTimestampsQueryHydrator::update`. -/
def withTimestamps (q h : Query X) : Query X := { q with hidden := { q.hidden with nonPollingTimestamps := h.hidden.nonPollingTimestamps } }

/-- `FollowedUserIdsQueryHydrator::update`. -/
def withFollowed (q h : Query X) : Query X := { q with
  userFeatures := { q.userFeatures with followedUserIds := h.userFeatures.followedUserIds }
  hidden := { q.hidden with followedUserIdsHydrated := h.hidden.followedUserIdsHydrated } }

theorem history_update (me : V X) (q h : Query X) :
    fnRun F fns Src.historyUpdate [me, queryV q, queryV h] = some (.unit, [queryV (withHistory q h)]) := by computes
theorem timestamps_update (me : V X) (q h : Query X) :
    fnRun F fns Src.timestampsUpdate [me, queryV q, queryV h] = some (.unit, [queryV (withTimestamps q h)]) := by computes
theorem followed_update (me : V X) (q h : Query X) :
    fnRun F fns Src.followedUpdate [me, queryV q, queryV h] = some (.unit, [queryV (withFollowed q h)]) := by computes

/-! ## All three together -/

open WiringProof (Built)
open HydrationProof (QueryComp)

/-- The text of `update` of a query hydrator of Following. -/
def updateText (type : String) : Option Rs :=
  if type = "ServedHistoryQueryHydrator" then some Src.historyUpdate
  else if type = "PastRequestTimestampsQueryHydrator" then some Src.timestampsUpdate
  else if type = "FollowedUserIdsQueryHydrator" then some Src.followedUpdate else none

/-- `update` of each query hydrator of Following is what its text gives. Nothing is said about `hydrate`: it may give any query, fail or
panic. -/
def Updates (query : Built → QueryComp (Query X)) : Prop :=
  ∀ k ∈ WiringProof.following.query, ∃ t me, updateText k.type = some t ∧
    ∀ q h, fnRun F fns t [me, queryV q, queryV h] = some (.unit, [queryV ((query k).update q h)])

/-- The query without the eight fields that the hydrators of Following write. -/
def strip (q : Query X) : Query X := { q with
  servedIds := []
  userFeatures := { q.userFeatures with followedUserIds := .unit }
  hidden := { q.hidden with
    servedHistory := .unit, whoToFollowEligible := .unit, feedSurveyEligible := .unit, videoCarouselEligible := .unit
    nonPollingTimestamps := .unit, followedUserIdsHydrated := .unit } }

theorem queryV_inj {p q : Query X} (e : queryV p = queryV q) : p = q := by
  have := congrArg asQuery e
  rw [asQuery_enc, asQuery_enc] at this
  exact Option.some.inj this

variable {F fns}

theorem update_strip {query : Built → QueryComp (Query X)} (u : Updates F fns query) {k : Built} (m : k ∈ WiringProof.following.query)
    (q h : Query X) : strip ((query k).update q h) = strip q := by
  obtain ⟨t, me, is, runs⟩ := u k m
  have runs := runs q h
  have one : ∀ {r : Query X}, some (V.unit (X := X), [queryV r]) = some (.unit, [queryV ((query k).update q h)]) → (query k).update q h = r :=
    fun e => (queryV_inj (by injection e with e; injection e with _ e; injection e)).symm
  simp only [WiringProof.following, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> simp (decide := true) only [updateText, ite_true, ite_false, Option.some.injEq] at is <;> subst is
  · rw [history_update] at runs; rw [one runs]; rfl
  · rw [timestamps_update] at runs; rw [one runs]; rfl
  · rw [followed_update] at runs; rw [one runs]; rfl

theorem foldl_same {α β γ : Type} (g : β → γ) (f : β → α → β) {as : List α} (x : ∀ a ∈ as, ∀ b, g (f b a) = g b) (b : β) :
    g (as.foldl f b) = g b := by
  induction as generalizing b with
  | nil => rfl
  | cons a as ih => exact (ih (fun a m => x a (List.mem_cons_of_mem _ m)) _).trans (x a (List.mem_cons_self ..) b)

/-- **The hydrated query is the old one outside of eight fields**, whichever of the hydrators are on, fail or are missing. -/
theorem hydrated_strip {query : Built → QueryComp (Query X)} (u : Updates F fns query) {ks : List Built}
    (sub : ∀ k ∈ ks, k ∈ WiringProof.following.query) (q : Query X) :
    strip (Delivery.hydrateQuery (ks.map fun k => (query k).toDelivery) q) = strip q := by
  refine foldl_same strip _ (fun h m acc => ?_) q
  obtain ⟨k, mk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
  split
  · exact update_strip u (sub k mk) acc _
  · rfl

/-- `FollowedUserIdsQueryHydrator`, the last query hydrator of Following. -/
def followedHydrator : Built := (WiringProof.following.query.getLast?).getD WiringProof.reversePosts

theorem following_query : ∃ ks, WiringProof.following.query = ks ++ [followedHydrator] ∧ followedHydrator.type = "FollowedUserIdsQueryHydrator" ∧
    ∀ k ∈ ks, k.type = "ServedHistoryQueryHydrator" ∨ k.type = "PastRequestTimestampsQueryHydrator" :=
  ⟨WiringProof.following.query.dropLast, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The followed accounts of the hydrated query.** If `FollowedUserIdsQueryHydrator` is on, they are those that its `hydrate` gave for the query on entry. After an
`Err` they are the old ones. The two other hydrators do not change them, whether they are on or not. -/
theorem hydrated_followed {query : Built → QueryComp (Query X)} (u : Updates F fns query) {on : Built → Query X → Bool} (same : ∀ k, (query k).enable = on k)
    {q : Query X} (is : on followedHydrator q = true) :
    followed (Delivery.hydrateQuery ((WiringProof.following.query.filter (on · q)).map fun k => (query k).toDelivery) q) =
      match (query followedHydrator).toDelivery.run q with | some d => followed d | none => followed q := by
  obtain ⟨ks, list, -, others⟩ := following_query
  have other : ∀ k ∈ ks, ∀ q h, followed ((query k).update q h) = followed q := by
    intro k m q h
    obtain ⟨t, me, is, runs⟩ := u k (list ▸ List.mem_append_left _ m)
    have runs := runs q h
    have one : ∀ {r : Query X}, some (V.unit (X := X), [queryV r]) = some (.unit, [queryV ((query k).update q h)]) → (query k).update q h = r :=
      fun e => (queryV_inj (by injection e with e; injection e with _ e; injection e)).symm
    rcases others k m with e | e <;> simp (decide := true) only [updateText, e, ite_true, ite_false, Option.some.injEq] at is <;> subst is
    · rw [history_update] at runs; rw [one runs]; rfl
    · rw [timestamps_update] at runs; rw [one runs]; rfl
  have own : ∀ q h, followed ((query followedHydrator).update q h) = followed h := by
    intro q h
    obtain ⟨t, me, is, runs⟩ := u followedHydrator (list ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have runs := runs q h
    simp (decide := true) only [updateText, ite_true, ite_false, Option.some.injEq] at is
    subst is
    rw [followed_update] at runs
    injection runs with e; injection e with _ e; injection e with e
    rw [← queryV_inj e]; rfl
  have on' : (query followedHydrator).toDelivery.enable q = true := (congrFun (same followedHydrator) q).trans is
  unfold Delivery.hydrateQuery
  rw [list, List.filter_append, List.map_append, List.filter_append, List.foldl_append]
  simp only [List.filter_cons, List.filter_nil, is, ite_true, List.map_cons, List.map_nil, on', List.foldl_cons, List.foldl_nil]
  generalize (query followedHydrator).toDelivery.run q = o
  cases o with
  | some d => show followed _ = followed d; exact own _ d
  | none =>
    refine foldl_same followed _ (fun h m acc => ?_) q
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    split
    · exact other k (List.mem_filter.mp mk).1 acc _
    · rfl

/-- Each field but the eight, for two queries with the same rest. -/
theorem strip_cell {p q : Query X} (e : strip p = strip q) : p.hidden.followingPaginationMeta = q.hidden.followingPaginationMeta :=
  (congrArg (fun r : Query X => r.hidden.followingPaginationMeta) e : (strip p).hidden.followingPaginationMeta = _)

theorem strip_fields {p q : Query X} (e : strip p = strip q) : p.userId = q.userId ∧ p.params = q.params ∧ p.cursor = q.cursor ∧
    p.inNetworkOnly = q.inNetworkOnly ∧ p.seenIds = q.seenIds ∧ p.requestType = q.requestType ∧ p.requestId = q.requestId ∧
    p.hidden.inNetworkReplies = q.hidden.inNetworkReplies :=
  ⟨congrArg (·.userId) e, congrArg (·.params) e, congrArg (·.cursor) e, congrArg (·.inNetworkOnly) e, congrArg (·.seenIds) e,
    congrArg (·.requestType) e, congrArg (·.requestId) e, (congrArg (fun r : Query X => r.hidden.inNetworkReplies) e : (strip p).hidden.inNetworkReplies = _)⟩

end FollowingProof
