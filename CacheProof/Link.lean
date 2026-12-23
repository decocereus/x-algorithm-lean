import CacheProof.Handed
import ReplyContext
import NetworkFlag

/-!
The two texts of the cache in the Phoenix pipeline.

`PathProof.Live` is a server whose components may keep state. Here its `CachedPostsQueryHydrator` runs the text of `hydrate`, its
`CachedPostsSource` answers with the field that this one filled, and the side effect gets what the runner dispatched.
-/
namespace CacheProof
open StageProof (Trace sourceCall)
open WiringProof PathProof ServerProof HandlerProof RouteProof
open ForYou
open NetworkProof (cachedPosts source_condition sources_once FaithfulLive effect)
open ReplyProof (Pair Timeline)
variable {X : Type}

/-! ## The conditions, from their texts -/

def flagName : String := "has_cached_posts"

/-- **With the flag, one source runs**: the kernel evaluates all ten conditions. -/
theorem cached_only : ∀ c ∈ wired, decided (knowing [(flagName, true)] []) c = some (RetrievalRoutes.isCache c) := by decide +kernel

/-- **With the flag the cache is not written and `in_network` is not computed again. Without it, it is.** For the writer the rest of the condition is
`is_prod()`, which is not published. -/
theorem flag_conditions :
    decided (knowing [(flagName, true)] []) Activation.Component.InNetworkCandidateHydrator = some false ∧
    decided (knowing [(flagName, false)] []) Activation.Component.InNetworkCandidateHydrator = some true ∧
    decided (knowing [(flagName, true)] []) Activation.Component.RedisPostCandidateCacheSideEffect = some false ∧
    decided (knowing [(flagName, false)] []) Activation.Component.RedisPostCandidateCacheSideEffect = none ∧
    decided (knowing [(flagName, false)] []) Activation.Component.CachedPostsSource = some false := by decide +kernel

/-- **When the reader is on.** `EnableCachedPosts` turns it off, and so does an explicit refresh if `SkipCachedPostsOnExplicitRefresh` is on. With the
published defaults it is always on. -/
theorem reader_conditions :
    decided (knowing [] [("EnableCachedPosts", false)] []) Activation.Component.CachedPostsQueryHydrator = some false ∧
    decided (knowing [] [("EnableCachedPosts", true), ("SkipCachedPostsOnExplicitRefresh", false)] []) Activation.Component.CachedPostsQueryHydrator = some true ∧
    decided (knowing [] [("EnableCachedPosts", true)] []) Activation.Component.CachedPostsQueryHydrator = none ∧
    Activation.published "EnableCachedPosts" = some (.ofBool true) ∧
    Activation.published "SkipCachedPostsOnExplicitRefresh" = some (.ofBool false) := by decide +kernel

/-- Where the components are in the constructor. -/
theorem places : phoenix.dependent = [] ∧ (phoenix.query.filter (·.type == "CachedPostsQueryHydrator")).length = 1 ∧
    (phoenix.hydrators.filter (·.type == "InNetworkCandidateHydrator")).length = 1 ∧ (phoenix.effects.filter (·.type == "RedisPostCandidateCacheSideEffect")).length = 1 ∧
    (phoenix.query ++ phoenix.dependent).all (fun k => (NetworkProof.Src.updates.map (·.1)).contains k.type) = true := by decide +kernel

/-- `enable` of a component that its text decides with the flag known. -/
theorem on_flag {C : Type} {W : Works (Query X) C} (r : NetworkProof.Reads W) {q : Query X} {b : Bool} (hb : q.hidden.hasCachedPosts = .bool b) {k : Built} {c : Activation.Component}
    (e : condition k = some c) {v : Bool} (d : decided (knowing [(flagName, b)] []) c = some v) : W.on k q = v :=
  W.on_text k c q v e (decided_sound d (has_knowing (by simpa [flagName] using r.cached q b hb) (by simp) (by simp)))

theorem sources_on {C : Type} {W : Works (Query X) C} (r : NetworkProof.Reads W) {q : Query X} (hb : q.hidden.hasCachedPosts = .bool true) :
    phoenix.sources.filter (W.on · q) = [cachedPosts] := by
  have : phoenix.sources.filter (W.on · q) = phoenix.sources.filter (· == cachedPosts) := List.filter_congr fun k hk => by
    obtain ⟨c, hc, e⟩ := source_condition hk
    have p := sources_once.2.2.2.2.2 k hk
    rw [e] at p
    exact (on_flag r hb e (cached_only c hc)).trans p
  rw [this, List.filter_beq, sources_once.2.2.1]; rfl

theorem source_off {C : Type} {W : Works (Query X) C} (r : NetworkProof.Reads W) {q : Query X} (hb : q.hidden.hasCachedPosts = .bool false) :
    cachedPosts ∉ phoenix.sources.filter (W.on · q) := fun m => by
  have e : condition cachedPosts = some Activation.Component.CachedPostsSource := by decide +kernel
  have := on_flag r hb e flag_conditions.2.2.2.2
  rw [(List.mem_filter.mp m).2] at this
  cases this

theorem network_on {C : Type} {W : Works (Query X) C} (r : NetworkProof.Reads W) {q : Query X} {b : Bool} (hb : q.hidden.hasCachedPosts = .bool b) {k : Built}
    (hk : k ∈ phoenix.hydrators) (t : k.type = "InNetworkCandidateHydrator") : W.on k q = !b := by
  have e : ∀ k ∈ phoenix.hydrators, k.type = "InNetworkCandidateHydrator" → condition k = some Activation.Component.InNetworkCandidateHydrator := by decide +kernel
  cases b
  · exact on_flag r hb (e k hk t) flag_conditions.2.1
  · exact on_flag r hb (e k hk t) flag_conditions.1

/-! ## The server -/

/-- What ties the values of the texts to those of a server. -/
structure Cache (X : Type) where
  view : View X
  /-- What the texts read of a query -/
  asked : Query X → Asked
  /-- The services, as a request finds them after the history `h` and its own calls -/
  reads : History X Built → Trace (Query X) X Built → Query X → Outside X
  writes : History X Built → Trace (Query X) X Built → Query X → Outside X
  /-- `is_prod()` -/
  prod : Bool := true
  /-- The query that `hydrate` returned -/
  back : Val X → Query X
  /-- The content of the field `cached_posts` -/
  cells : V X → List X

/-- The answer of the text of `hydrate`. -/
def Cache.answer (K : Cache X) (h : History X Built) (past : Trace (Query X) X Built) (q : Query X) : Option (Except String (Query X)) :=
  match run (world K.view (K.reads h past q)) Src.read [self, (K.asked q).val] with
  | .gave (.ok v) _ => some (.ok (K.back v))
  | .gave _ _ => some (.error "Err")
  | _ => none

theorem Cache.answer_eq (K : Cache X) (h : History X Built) (past : Trace (Query X) X Built) (q : Query X) :
    K.answer h past q = match found K.view (K.reads h past q) (K.asked q) with
      | .error _ => some (.error "Err")
      | .ok none => some (.ok (K.back (.struct "ScoredPostsQuery" [])))
      | .ok (some f) => some (.ok (K.back f.val)) := by
  unfold Cache.answer
  rw [read_run]
  cases found K.view (K.reads h past q) (K.asked q) with
  | error e => rfl
  | ok o => cases o <;> rfl

/-- **The cache is in this server.** `faithful` says that the query hydrators have the texts of their `update`, and that the conditions read the
query. Values and queries agree in `key`, `field` and `blank`. `source` is the text of `CachedPostsSource`. -/
structure Cached (K : Cache X) (s : Live X) : Prop where
  faithful : FaithfulLive s
  key : ∀ q, (K.asked q).keyOf = NetworkProof.keyOf q
  field : ∀ f : Found X, (K.back f.val).hidden.hasCachedPosts = .bool f.use ∧ K.cells (K.back f.val).hidden.cachedPosts = f.posts
  blank : (K.back (.struct "ScoredPostsQuery" [])).hidden.hasCachedPosts = .bool false
  hydrate : ∀ h past k q, k.type = "CachedPostsQueryHydrator" → (s.innerQuery h past k).hydrate q = K.answer h past q
  source : ∀ h q past rs t, (s.innerRun h).fetches.join [sourceCall q cachedPosts] past = .ok rs t → rs = [some (K.cells q.hidden.cachedPosts)]

/-- What one run of Phoenix hands to its side effects. -/
abbrev Dispatched (s : Live X) (h : History X Built) (q : Query X) (t : Trace (Query X) X Built) (r : Delivery.Result (Query X) X) : Prop :=
  Hands phoenix (s.inner h).flag (s.innerRun h).leaves (s.innerRun h).fetches (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped q t r

/-- `Timeline` of Phoenix. -/
abbrev Went (s : Live X) (all : List X) (h : History X Built) (q : Query X) (t : Trace (Query X) X Built) (before ran mid : Trace (Query X) X Built)
    (rs : List (Option (List X))) (picked : List X) (r : Delivery.Result (Query X) X) : Prop :=
  Timeline (s.inner h).on (whole phoenix all) (s.innerRun h).leaves (s.innerRun h).fetches (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped q t
    before ran mid rs picked r

/-- Every finished run of Phoenix dispatched one. -/
theorem dispatched_of {s : Live X} (d : s.Sound) {h : History X Built} {q : Query X} {t : Trace (Query X) X Built} {r : Delivery.Result (Query X) X}
    (did : s.PhoenixDid h q t r) : ∃ r', Dispatched s h q t r' ∧ r'.query = r.query ∧ r'.selected = r.selected := by
  obtain ⟨r', e, x⟩ := hands phoenix _ (d.innerSorts h) did.1
  injection e with _ e
  simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at e
  exact ⟨r', x, e.2.2.2.2.symm, e.2.2.1.2.symm⟩

section
variable {K : Cache X} {s : Live X} (k : Cached K s)
include k

/-- One query stage: if the flag is on after it, it was before, or the text of `hydrate` found posts to use and they are in the query. -/
theorem stage_cached (h : History X Built) (past : Trace (Query X) X Built) (on : Built → Bool) (q : Query X) (new : q.hidden.hasCachedPosts = .bool false)
    (hit : (Delivery.hydrateQuery ((phoenix.query.filter on).map fun k => (s.innerQuery h past k).toDelivery) q).hidden.hasCachedPosts = .bool true) :
    ∃ f, found K.view (K.reads h past q) (K.asked q) = .ok (some f) ∧ f.use = true ∧
      K.cells (Delivery.hydrateQuery ((phoenix.query.filter on).map fun k => (s.innerQuery h past k).toDelivery) q).hidden.cachedPosts = f.posts := by
  refine NetworkProof.hydrate_keeps (P := fun q' : Query X => q'.hidden.hasCachedPosts = .bool true → ∃ f, found K.view (K.reads h past q) (K.asked q) = .ok (some f) ∧ f.use = true ∧
    K.cells q'.hidden.cachedPosts = f.posts) (fun x hx r e acc a => ?_) (fun e => by rw [new] at e; cases e) hit
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have hc := (List.mem_filter.mp hc).1
  have up := k.faithful.inner h past c (List.mem_append_left _ hc) acc r
  rw [NetworkProof.update_text c.type (by
    have := List.all_eq_true.mp places.2.2.2.2 c (List.mem_append_left _ hc)
    simpa using this)] at up
  have up := NetworkProof.queryV_inj (Option.some.inj up)
  show ((s.innerQuery h past c).update acc r).hidden.hasCachedPosts = _ → _
  rw [← up, NetworkProof.effect_cached]
  by_cases type : c.type = "CachedPostsQueryHydrator"
  · rw [ite_eq_left type]
    intro on_
    change ((s.innerQuery h past c).hydrate q).bind Except.toOption = some r at e
    rw [k.hydrate h past c q type, K.answer_eq] at e
    cases x : found K.view (K.reads h past q) (K.asked q) with
    | error m => rw [x] at e; cases e
    | ok o => cases o with
      | none =>
        rw [x] at e
        injection e with e
        rw [← e, k.blank] at on_
        cases on_
      | some f =>
        rw [x] at e
        injection e with e
        have b := k.field f
        rw [e] at b
        rw [b.1] at on_
        injection on_ with on_
        refine ⟨f, rfl, on_, ?_⟩
        show K.cells ((s.innerQuery h past c).update acc r).hidden.cachedPosts = _
        rw [← up, type]
        exact b.2
  · rw [ite_eq_right type]
    intro on_
    have same : ((s.innerQuery h past c).update acc r).hidden.cachedPosts = acc.hidden.cachedPosts := by
      rw [← up]; unfold effect; split <;> first | rfl | exact absurd (by assumption) type
    show ∃ f, _ ∧ _ ∧ K.cells ((s.innerQuery h past c).update acc r).hidden.cachedPosts = _
    rw [same]
    exact a on_

/-- **A request that uses the cache**: at some moment of it the text of `hydrate` found an entry with 500 posts or more that are not only for the
carousel, and the sources of Phoenix gave the posts of that entry and nothing else. -/
theorem cached_run {h : History X Built} {q : Query X} {t before ran mid : Trace (Query X) X Built} {rs : List (Option (List X))} {all picked : List X} {r : Delivery.Result (Query X) X}
    (T : Went s all h q t before ran mid rs picked r)
    (new : q.hidden.hasCachedPosts = .bool false) (hit : r.query.hidden.hasCachedPosts = .bool true) :
    ∃ past f, past <+: t ∧ found K.view (K.reads h past q) (K.asked q) = .ok (some f) ∧ f.use = true ∧ rs.flatMap (·.getD []) = f.posts := by
  obtain ⟨q₁, _, _, _, _, _, _, _, _, ⟨m, pm, e1⟩, ⟨_, _, e2⟩, _, join, _, whole_, _⟩ := T
  have e2 : r.query = q₁ := by
    rw [e2]
    show Delivery.hydrateQuery ((phoenix.dependent.filter _).map _) q₁ = q₁
    rw [places.1]; rfl
  have s1 : q₁ = Delivery.hydrateQuery ((phoenix.query.filter ((s.inner h).on · q)).map fun k => (s.innerQuery h m k).toDelivery) q := e1
  have hit' := hit
  rw [e2, s1] at hit'
  obtain ⟨f, a, b, c⟩ := stage_cached k h m _ q new hit'
  refine ⟨m, f, (pm.trans ⟨ran ++ mid, by simp⟩).trans whole_, a, b, ?_⟩
  have join : (s.innerRun h).fetches.join ((phoenix.sources.filter ((s.inner h).on · r.query)).map (sourceCall r.query)) before = .ok rs ran := join
  rw [sources_on (k.faithful.reads h) hit] at join
  rw [k.source _ _ _ _ _ join, e2, s1]
  simpa using c

/-- **What it answers are cached posts.** `φ` may be any property of a post that the components which run on a cached request keep. -/
theorem cached_answer (d : s.Sound) (still : ∀ h, ReplyProof.Still (s.innerRun h).leaves (s.innerRun h).fetches) {I : Type} {φ : X → I} {h : History X Built} {q : Query X}
    {t : Trace (Query X) X Built} {r : Delivery.Result (Query X) X} (x : Dispatched s h q t r) (new : q.hidden.hasCachedPosts = .bool false)
    (hit : r.query.hidden.hasCachedPosts = .bool true) (early : Early (s.inner h).on phoenix (s.innerPart h) φ r.query)
    (keep : Keeps (s.inner h).on phoenix (s.innerRun h).leaves φ r.query) (late : Late (s.inner h).on phoenix (s.innerRun h).leaves (s.innerPart h) φ r.query) :
    ∃ past f, past <+: t ∧ found K.view (K.reads h past q) (K.asked q) = .ok (some f) ∧ f.use = true ∧
      ∀ c ∈ r.selected ++ r.nonSelected, ∃ p ∈ f.posts, φ p = φ c := by
  obtain ⟨before, ran, mid, rs, picked, rest, all, past, lost, sel, non, _, _, T, back_⟩ := handed (still h) (d.inner h) phoenix _ x
  obtain ⟨m, f, a, b, c, e⟩ := cached_run k T new hit
  refine ⟨m, f, a, b, c, fun p mp => ?_⟩
  have go : ∀ p ∈ picked ++ rest, ∃ c ∈ f.posts, φ c = φ p := fun p mp => by
    obtain ⟨g, mg, eg⟩ := back_ φ keep p mp
    obtain ⟨u, mu, eu⟩ := back (early_keeps (d.inner h).partOn early past lost _) mg
    exact ⟨u, e ▸ mu, eu.trans eg⟩
  have from_all : ∀ p ∈ all, ∃ c ∈ f.posts, φ c = φ p := fun p mp => by
    obtain ⟨g, mg, eg⟩ := late_back (w := whole phoenix all) (r := { r with selected := all }) ⟨late.hydrators, late.filters⟩ T p mp
    obtain ⟨u, mu, eu⟩ := go g (List.mem_append_left _ mg)
    exact ⟨u, mu, eu.trans eg⟩
  rcases List.mem_append.mp mp with m | m
  · exact from_all p (List.mem_of_mem_take (sel ▸ m))
  · rw [non] at m
    rcases List.mem_append.mp m with m | m
    · exact go p (List.mem_append_right _ m)
    · exact from_all p (List.mem_of_mem_drop m)
end

end CacheProof
