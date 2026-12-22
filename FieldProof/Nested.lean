import FieldProof.Failure

/-!
A pipeline inside a pipeline. For You and Ranked Following hydrate the query, `ScoredPostsSource` clones it, and Phoenix hydrates the clone.

So a failure in Phoenix leaves what the outer pipeline put there, and a failure in the outer one leaves what the client sent. Following does not run
Phoenix: see `chronological_clone`.
-/
namespace FieldProof
open ServerProof HandlerProof NetworkProof WiringProof PathProof PathProof.Site
open ForYou
variable {X C D : Type} {O : Works (Query X) D} {o : Wiring} {W : Works (Query X) C}

/-- What is in a field that nobody hydrated. -/
def unhydrated (ids : List Nat) (p : Path) : V X := if p = ["served_ids"] then enc ids else dflt p

theorem Fresh.at {q : Query X} {ids : List Nat} (fresh : Fresh q ids) {p : Path} (hp : p ∈ written) : get p q = unhydrated ids p := by
  unfold unhydrated
  split
  · next h => rw [h]; exact fresh.served
  · next h => exact fresh.rest p hp h

/-- No hydrator of `w` that writes `p` gave an `Ok` for `q`. -/
def Unanswered (W : Works (Query X) C) (w : Wiring) (p : Path) (q : Query X) : Prop :=
  ∀ k ∈ w.query ++ w.dependent, p ∈ fields k.type → said W w k q = none

/-- Phoenix leaves a field as the outer pipeline had it, if none of its own writers answered. -/
theorem inner_keeps (f : Follows W phoenix) {q : Query X} {p : Path} (hp : p ∈ leaves) (failed : Unanswered W phoenix p q) :
    get p ((W.pipeline phoenix).query q) = get p q := unanswered_stays f (by decide +kernel) hp failed

/-- **Both pipelines failed for this field**, or have no writer for it: it is as `build` made it. -/
theorem nested_leaves (fo : Follows O o) (mo : o ∈ pipelines) (f : Follows W phoenix) {q : Query X} {ids : List Nat} (fresh : Fresh q ids)
    {p : Path} (hp : p ∈ written) (outer : Unanswered O o p q) (inner : Unanswered W phoenix p ((O.pipeline o).query q)) :
    get p ((W.pipeline phoenix).query ((O.pipeline o).query q)) = unhydrated ids p := by
  have leaf := (List.mem_filter.mp hp).1
  rw [inner_keeps f leaf inner, unanswered_stays fo mo leaf outer, fresh.at hp]

set_option synthInstance.maxSize 1000 in
/-- **A field of one Phoenix hydrator**, but for the shared two. The outer pipeline does not write it, so the prior value is the default. -/
theorem phoenix_value (fo : Follows O o) (mo : o = forYou ∨ o = rankedFollowing) (f : Follows W phoenix) {q : Query X} {ids : List Nat} (fresh : Fresh q ids)
    {k : Built} (hk : k ∈ phoenix.query ++ phoenix.dependent) {p : Path} (hp : p ∈ fields k.type) (n₁ : p ≠ ["video_carousel_hidden"])
    (n₂ : p ≠ ["user_demographics"]) : get p ((W.pipeline phoenix).query ((O.pipeline o).query q)) =
      (said W phoenix k ((O.pipeline o).query q)).elim (dflt p) fun r => merged (how k.type p) (dflt p) (get p r) := by
  have m : phoenix ∈ pipelines := by decide +kernel
  have mo' : o ∈ pipelines := by rcases mo with rfl | rfl <;> decide +kernel
  obtain ⟨n₀, n₃, hw⟩ := (by decide +kernel : ∀ k ∈ phoenix.query ++ phoenix.dependent, ∀ p ∈ fields k.type,
    p ≠ ["video_carousel_eligible"] ∧ p ≠ ["served_ids"] ∧ p ∈ written) k hk p hp
  have leaf := (List.mem_filter.mp hw).1
  have none_ : ∀ k' ∈ o.query ++ o.dependent, p ∉ fields k'.type := by
    have a : ∀ o ∈ [forYou, rankedFollowing], ∀ k ∈ phoenix.query ++ phoenix.dependent, ∀ p ∈ fields k.type, p ≠ ["user_demographics"] →
      ∀ k' ∈ o.query ++ o.dependent, p ∉ fields k'.type := by decide +kernel
    exact a o (by rcases mo with rfl | rfl <;> simp) k hk p hp n₂
  rw [alone_value f m leaf (alone_but_two _ m k hk p hp n₀ n₁), unwritten_stays fo mo' q leaf none_, fresh.rest p hw n₃]

/-- **`user_demographics`, the field with a writer on both sides of the clone.** The answer of Phoenix counts, also an `Ok` with `None`. If Phoenix has
none, that of For You stays. -/
theorem demographics_value (fo : Follows O forYou) (f : Follows W phoenix) {q : Query X} {ids : List Nat} (fresh : Fresh q ids) {k₁ k₂ : Built}
    (h₁ : k₁ ∈ forYou.query) (t₁ : k₁.type = "AdsUserStateQueryHydrator") (h₂ : k₂ ∈ phoenix.query) (t₂ : k₂.type = "UserDemographicsQueryHydrator") :
    get ["user_demographics"] ((W.pipeline phoenix).query ((O.pipeline forYou).query q)) =
      (said W phoenix k₂ ((O.pipeline forYou).query q)).elim ((said O forYou k₁ q).elim .none (get ["user_demographics"])) (get ["user_demographics"]) := by
  have m : phoenix ∈ pipelines := by decide +kernel
  have mo : forYou ∈ pipelines := by decide +kernel
  have p₁ : ["user_demographics"] ∈ fields k₁.type := by rw [t₁]; decide +kernel
  have p₂ : ["user_demographics"] ∈ fields k₂.type := by rw [t₂]; decide +kernel
  rw [alone_value f m (by decide +kernel) (alone_but_two _ m k₂ (in_first h₂) _ p₂ (by decide) (by decide)),
    alone_value fo mo (by decide +kernel) (alone_but_two _ mo k₁ (in_first h₁) _ p₁ (by decide) (by decide)), t₁, t₂,
    fresh.rest ["user_demographics"] (by decide +kernel) (by decide),
    show how "AdsUserStateQueryHydrator" ["user_demographics"] = some .copy from by decide +kernel,
    show how "UserDemographicsQueryHydrator" ["user_demographics"] = some .copy from by decide +kernel]
  rfl

/-- **Following has another inner pipeline.** `ReverseChronPostsSource` hands the clone to `ReverseChronPostsPipeline`, which has no query hydrators. So that
pipeline reads what Following left, and nothing can fail there. This holds for any components. -/
theorem chronological_clone (W : Works (Query X) C) (q : Query X) :
    reverseChron.query = [] ∧ reverseChron.dependent = [] ∧ (W.pipeline reverseChron).query q = q := by
  have a : reverseChron.query = [] := by decide +kernel
  have b : reverseChron.dependent = [] := by decide +kernel
  exact ⟨a, b, by rw [pipeline_query, a, b]; rfl⟩

/-! ## From a For You request -/

variable {s : Site X}

/-- What failures leave in a For You request with the query `q`, for the list `ids` of the client. `m` is any way in which Phoenix ran. -/
structure Left (s : Site X) (h : History X Built) (q : Query X) (ids : List Nat) (m : Moment X) : Prop where
  /-- In the query that the sources of For You read, and that `ScoredPostsSource` clones. -/
  outer : ∀ p ∈ written, Unanswered (s.outer h) forYou p q → get p (later s h q) = unhydrated ids p
  /-- In the query that the sources of Phoenix read. -/
  inner : ∀ p ∈ written, Unanswered (s.outer h) forYou p q → Unanswered (NetworkProof.within s h m q) phoenix p (later s h q) →
    get p (deep s h m q) = unhydrated ids p
  /-- What For You has and Phoenix could not renew. -/
  kept : ∀ p ∈ leaves, Unanswered (NetworkProof.within s h m q) phoenix p (later s h q) → get p (deep s h m q) = get p (later s h q)

theorem left (t : Faithful s) (h : History X Built) {q : Query X} {ids : List Nat} (fresh : Fresh q ids) (m : Moment X) : Left s h q ids m where
  outer p hp failed := (unanswered_stays (t.outer h) (by decide +kernel) (List.mem_filter.mp hp).1 failed).trans (fresh.at hp)
  inner p hp a b := nested_leaves (t.outer h) (by decide +kernel) (t.inner _) fresh hp a b
  kept p hp a := inner_keeps (t.inner _) hp a

set_option synthInstance.maxSize 1000 in
/-- **If `ServedHistoryQueryHydrator` fails, the sources of Phoenix read the `served_ids` of the client.** No other hydrator of either pipeline writes
them. -/
theorem Left.served {h : History X Built} {q : Query X} {ids : List Nat} {m : Moment X} (l : Left s h q ids m)
    (failed : ∀ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" → said (s.outer h) forYou k q = none) :
    get ["served_ids"] (later s h q) = enc ids ∧ get ["served_ids"] (deep s h m q) = enc ids := by
  have a : Unanswered (s.outer h) forYou ["served_ids"] q := fun k hk hp => by
    obtain ⟨x, y⟩ := (by decide +kernel : ∀ k ∈ forYou.query ++ forYou.dependent, ["served_ids"] ∈ fields k.type →
      k ∈ forYou.query ∧ k.type = "ServedHistoryQueryHydrator") k hk hp
    exact failed k x y
  have b : Unanswered (NetworkProof.within s h m q) phoenix ["served_ids"] (later s h q) := fun k hk hp =>
    absurd hp ((by decide +kernel : ∀ k ∈ phoenix.query ++ phoenix.dependent, ["served_ids"] ∉ fields k.type) k hk)
  exact ⟨l.outer _ (by decide +kernel) a, l.inner _ (by decide +kernel) a b⟩

/-- `Method.adapt` changes none of these fields. -/
theorem adapt_fresh (e : Method) (S : Services X Built) (o : X) (p : Entry.ProtoQuery) {q : Query X} {ids : List Nat} (u : Unhydrated q ids) :
    Fresh (e.adapt S o p q) ids := by
  refine Unhydrated.fresh ?_
  cases e with
  | plain => exact u
  | debug => exact ⟨u.1, u.2, u.3, u.4, u.5⟩
  | urt => exact urt_unhydrated _ u _ _
  | urtDebug => exact urt_unhydrated _ (q := { q with returnBackboneScores := true }) ⟨u.1, u.2, u.3, u.4, u.5⟩ _ _

/-- **From a request to one of the four For You methods.** If the method comes back, it refused the request, or the feed is that of `Delivers` for a
query `q`, and `Left` holds for `q` and the `served_ids` of the request, however Phoenix ran. -/
theorem request_left (d : s.Sound) (t : Faithful s) (e : Method) (n : Nat) (o : X) (p : Option Entry.ProtoQuery) (os : List (String × String))
    {h tr : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV o p (e.given os)] h = .ok (v, outs) tr) :
    (∃ err, v = .err (statusV err) ∧ Refused p err tr) ∨
    ∃ p' q f t₀ t₁ t₂, p = some p' ∧ tr = t₀ ++ t₁ ++ t₂ ∧ ForYouPath.Delivers s q (h ++ t₀) t₁ f ∧
      e.Shows s.server o q f (h ++ t₀ ++ t₁) v t₂ ∧ ∀ m, Left s (h ++ t₀) q p'.servedIds m := by
  rcases ForYouPath.for_you_path d e n o p os done with a | ⟨p', q, f, t₀, t₁, t₂, message, admitted, delivers, shows_, calls⟩
  · exact .inl a
  · obtain ⟨-, _, _, -, -, rfl, -⟩ := admitted
    exact .inr ⟨p', _, f, t₀, t₁, t₂, message, calls, delivers, shows_, left t _ (adapt_fresh e _ o p' (query_unhydrated _ _ _ _ _ _ _))⟩

end FieldProof
