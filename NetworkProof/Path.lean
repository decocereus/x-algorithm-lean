import NetworkProof.Routes
import ForYouPath
import HandlerQueries

/-!
The flag from a request to one of the four For You methods, through both pipelines of `PathProof.Site`.
-/
namespace NetworkProof
open Bridge (Rs)
open ServerProof HandlerProof WiringProof PathProof PathProof.Site
open ForYou
open RunnerProof (without)
variable {X : Type} {s : Site X}

/-- **What is assumed of the components, beside `Site.Sound`.** `Follows` is about `update` alone. No assumption is made about when a
query hydrator is on, what it returns, or whether it fails. -/
structure Faithful (s : Site X) : Prop where
  outer : ∀ h, Follows (s.outer h) forYou
  inner : ∀ h, Follows (s.inner h) phoenix
  reads : ∀ h, Reads (s.inner h)

/-- The components of Phoenix when the source asks it. -/
def within (s : Site X) (h : History X Built) (m : Moment X) (q : Query X) : Works (Query X) X := s.inner (Site.asked m.start (later s h q))

/-- **The query that the sources of Phoenix read**: after both stages of For You, the clone, and both stages of Phoenix. -/
def deep (s : Site X) (h : History X Built) (m : Moment X) (q : Query X) : Query X :=
  ((within s h m q).pipeline phoenix).query (later s h q)

/-- It is the query of the response of Phoenix, also if hydrators of candidates were lost. -/
theorem deep_query (s : Site X) (h : History X Built) (m : Moment X) (q : Query X) : (ForYouPath.phoenixResult s h m q).query = deep s h m q := rfl

theorem later_same (t : Faithful s) (h : History X Built) (q : Query X) : Same (later s h q) q := query_same (t.outer h) (by decide +kernel) q

theorem deep_same (t : Faithful s) (h : History X Built) (m : Moment X) (q : Query X) : Same (deep s h m q) q :=
  (query_same (t.inner _) (by decide +kernel) _).trans (later_same t h q)

/-! ## `has_cached_posts` is a Boolean -/

/-- `has_cached_posts` of what `CachedPostsQueryHydrator` returns is a Boolean, as in Rust. -/
def CacheTyped (W : Works (Query X) X) : Prop :=
  ∀ k ∈ phoenix.query ++ phoenix.dependent, k.type = "CachedPostsQueryHydrator" → ∀ q r, (W.query k).hydrate q = some (.ok r) →
    ∃ b, r.hidden.hasCachedPosts = .bool b

theorem effect_cached (type : String) (q h : Query X) : (effect type q h).hidden.hasCachedPosts =
    if type = "CachedPostsQueryHydrator" then h.hidden.hasCachedPosts else q.hidden.hasCachedPosts := by
  unfold effect
  split <;> first | rfl | (rw [ite_eq_right (by assumption)])

theorem stage_typed {W : Works (Query X) X} (f : Follows W phoenix) (c : CacheTyped W) {ks : List Built} (sub : ∀ k ∈ ks, k ∈ phoenix.query ++ phoenix.dependent)
    {q : Query X} (start : ∃ b, q.hidden.hasCachedPosts = .bool b) :
    ∃ b, (Delivery.hydrateQuery (ks.map fun k => (W.queryComp k).toDelivery) q).hidden.hasCachedPosts = .bool b := by
  refine hydrate_keeps (P := fun q : Query X => ∃ b, q.hidden.hasCachedPosts = .bool b) (fun x hx r e acc s => ?_) start
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  show ∃ b, ((W.query k).update acc r).hidden.hasCachedPosts = .bool b
  rw [f.effect (by decide +kernel) (sub k hk), effect_cached]
  split
  · next type =>
    change ((W.query k).hydrate q).bind Except.toOption = some r at e
    cases x : (W.query k).hydrate q with
    | none => rw [x] at e; cases e
    | some y => cases y with
      | error m => rw [x] at e; cases e
      | ok y => rw [x] at e; injection e with e; subst e; exact c k (sub k hk) type q _ x
  · exact s

/-- No query hydrator of For You writes `has_cached_posts`. -/
theorem later_cached (t : Faithful s) (h : History X Built) (q : Query X) : (later s h q).hidden.hasCachedPosts = q.hidden.hasCachedPosts := by
  have none_ : ∀ k ∈ forYou.query ++ forYou.dependent, k.type ≠ "CachedPostsQueryHydrator" := by decide +kernel
  have one : ∀ ks : List Built, (∀ k ∈ ks, k ∈ forYou.query ++ forYou.dependent) → ∀ q' : Query X, q'.hidden.hasCachedPosts = q.hidden.hasCachedPosts →
      (Delivery.hydrateQuery (ks.map fun k => ((s.outer h).queryComp k).toDelivery) q').hidden.hasCachedPosts = q.hidden.hasCachedPosts := by
    intro ks sub q' start
    refine hydrate_keeps (P := fun q' : Query X => q'.hidden.hasCachedPosts = q.hidden.hasCachedPosts) (fun x hx r _ acc s' => ?_) start
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    show (((s.outer h).query k).update acc r).hidden.hasCachedPosts = _
    rw [(t.outer h).effect (by decide +kernel) (sub k hk), effect_cached, ite_eq_right (none_ k (sub k hk))]
    exact s'
  exact one forYou.dependent (fun k hk => List.mem_append_right _ hk) _ (one forYou.query (fun k hk => List.mem_append_left _ hk) q rfl)

theorem deep_typed (t : Faithful s) (c : ∀ h, CacheTyped (s.inner h)) (h : History X Built) (m : Moment X) {q : Query X}
    (new : q.hidden.hasCachedPosts = .bool false) : ∃ b, (deep s h m q).hidden.hasCachedPosts = .bool b :=
  stage_typed (W := within s h m q) (t.inner _) (c _) (fun _ hk => List.mem_append_right _ hk)
    (stage_typed (t.inner _) (c _) (fun _ hk => List.mem_append_left _ hk) ⟨false, (later_cached t h q).trans new⟩)

/-! ## What Phoenix returns to For You -/

/-- What the components of Phoenix after the sources must do for a post to be recognised: they may drop posts and change
everything but the key. -/
def KeepsKey {K : Type} (s : Site X) (key : X → K) : Prop := ∀ h, ((s.inner h).pipeline phoenix).Keeps key

theorem without_keeps {Q C K : Type} {p : Delivery.Pipeline Q C} {key : C → K} (k : p.Keeps key) (lost : Nat → Bool) : (without p lost).Keeps key where
  hydrators x hx q cs o := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hx
      exact k.hydrators _ (List.mem_append_left _ (List.getElem_mem _)) q cs o
    · exact k.hydrators x (List.mem_append_right _ hx) q cs o
  scorers := k.scorers
  filters := k.filters
  selector := k.selector
  finalize := k.finalize

/-- **Every post that Phoenix selects for a flagged query was in the answer of `ThunderSource` or of `CachedPostsSource`.** -/
theorem selected_origin {K : Type} (t : Faithful s) {key : X → K} (keeps : KeepsKey s key) (h : History X Built) (m : Moment X) {q : Query X}
    (on : q.inNetworkOnly = true) {c : X} (hc : c ∈ (ForYouPath.phoenixResult s h m q).selected) :
    ∃ k, (k = thunder ∨ k = cachedPosts) ∧ ∃ cs, (within s h m q).source k (deep s h m q) = some cs ∧ ∃ d ∈ cs, key d = key c := by
  obtain ⟨src, hs, runs, cs, e, d, hd, same⟩ := Delivery.provenance _ key (without_keeps (keeps _) m.lost) _ c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
  exact ⟨k, flag_off (t.reads _) ((deep_same t h m q).flag.trans on) hk runs, cs, e, d, hd, same⟩

/-! ## The whole path -/

/-- **What the flag of `q` does to Phoenix**, in a request that did `h` before. `m` is any way in which Phoenix ran. -/
structure Carried (s : Site X) (h : History X Built) (q : Query X) (m : Moment X) : Prop where
  /-- The query that `ScoredPostsSource` clones. -/
  outer : Same (later s h q) q
  /-- The query that the sources of Phoenix read. -/
  inner : Same (deep s h m q) q
  /-- With the flag no other source runs. -/
  closed : q.inNetworkOnly = true → ∀ k ∈ phoenix.sources, (within s h m q).on k (deep s h m q) = true → k = thunder ∨ k = cachedPosts
  /-- With the flag one source runs, and what Phoenix fetches is its answer, or nothing if it fails. -/
  fetched : q.inNetworkOnly = true → ∃ b, (deep s h m q).hidden.hasCachedPosts = .bool b ∧
    (∀ k ∈ phoenix.sources, (within s h m q).on k (deep s h m q) = (k == only b)) ∧
    Delivery.fetchAll ((within s h m q).pipeline phoenix).sources (deep s h m q) = ((within s h m q).source (only b) (deep s h m q)).getD []

theorem carried (t : Faithful s) (c : ∀ h, CacheTyped (s.inner h)) (h : History X Built) {q : Query X} (new : q.hidden.hasCachedPosts = .bool false)
    (m : Moment X) : Carried s h q m where
  outer := later_same t h q
  inner := deep_same t h m q
  closed on _ hk runs := flag_off (t.reads _) ((deep_same t h m q).flag.trans on) hk runs
  fetched on := by
    have on := (deep_same t h m q).flag.trans on
    obtain ⟨b, hb⟩ := deep_typed t c h m new
    exact ⟨b, hb, fun k hk => flag_on (t.reads _) on hb hk, flag_fetches (t.reads _) on hb⟩

/-- `adapt` keeps the flag and the empty cache of `build`. -/
theorem adapt_keeps (e : Method) (S : Services X Built) (meta_ : X) (p : Entry.ProtoQuery) (q : Query X) :
    (e.adapt S meta_ p q).inNetworkOnly = q.inNetworkOnly ∧ (e.adapt S meta_ p q).hidden = q.hidden := by
  have cursor : ∀ text (q : Query X), (S.withCursor text q).inNetworkOnly = q.inNetworkOnly ∧ (S.withCursor text q).hidden = q.hidden := by
    intro text q
    unfold Services.withCursor
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  cases e with
  | plain | debug => exact ⟨rfl, rfl⟩
  | urt | urtDebug => exact cursor p.cursor _

/-- **From the request to the sources of Phoenix.** Any request to one of the four For You methods. If the method comes back, it
refused the request, or the feed is that of `Delivers` for a query `q`. The flag of `q` is set exactly if the request or the
profile in use asks for it, and `Carried` holds for `q` however Phoenix ran. `v` is `none` if the profile did not come in time or
its lookup failed. -/
theorem request_carried (d : s.Sound) (t : Faithful s) (c : ∀ h, CacheTyped (s.inner h)) (e : Method) (n : Nat) (meta_ : X)
    (p : Option Entry.ProtoQuery) (os : List (String × String)) {h tr : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) tr) :
    (∃ err, v = .err (statusV err) ∧ Refused p err tr) ∨
    ∃ p' profile q f t₀ t₁ t₂, p = some p' ∧ tr = t₀ ++ t₁ ++ t₂ ∧ s.server.viewerReply p' h = some profile ∧
      (q.inNetworkOnly = true ↔ p'.inNetworkOnly = true ∨ (profile.getD s.server.viewerDefault).allowForYouRecommendations = some false) ∧
      ForYouPath.Delivers s q (h ++ t₀) t₁ f ∧ e.Shows s.server meta_ q f (h ++ t₀ ++ t₁) v t₂ ∧ ∀ m, Carried s (h ++ t₀) q m := by
  rcases ForYouPath.for_you_path d e n meta_ p os done with a | ⟨p', q, f, t₀, t₁, t₂, message, admitted, delivers, shows_, calls⟩
  · exact .inl a
  · obtain ⟨keeps, hidden⟩ := adapt_keeps e s.server meta_ p' q
    obtain ⟨profile, reply, flag⟩ := s.server.in_network _ _ _ admitted
    have new : q.hidden.hasCachedPosts = .bool false := by obtain ⟨-, _, _, -, -, rfl, -⟩ := admitted; rfl
    exact .inr ⟨p', profile, _, f, t₀, t₁, t₂, message, calls, reply, by rw [keeps]; exact flag, delivers, shows_,
      carried t c _ (by rw [hidden]; exact new)⟩

/-! ## The other methods -/

/-- The components that the constructor of a pipeline gives. -/
def wiringOf : Pipe → Wiring
  | .forYou => forYou | .rankedFollowing => rankedFollowing | .following => following | .phoenix => phoenix | .scores => phoenixScores

/-- **All twelve methods, first pipeline.** The query that the method hands over has the flag of `query_of_request`, and both query
stages of that pipeline keep it, for any components with the published updates. -/
theorem every_method {K C : Type} (T : Servers X K) {n : Nat} {e : Entry.Endpoint} {m : X} {a : Ask} {h : History X K} {q : Query X} {pipe : Pipe}
    {rest : List (Pipe × Query X)} (ends : T.handle n e m a h ≠ .stuck) (got : receptions (eventsOf (T.handle n e m a h)) = (pipe, q) :: rest)
    {W : Works (Query X) C} (f : Follows W (wiringOf pipe)) :
    Same ((W.pipeline (wiringOf pipe)).query q) q ∧ ∃ p profile, asked e a = some p ∧ T.base.viewerReply p h = some profile ∧
      (((W.pipeline (wiringOf pipe)).query q).inNetworkOnly = true ↔ p.inNetworkOnly = true ∨ e.followingOnly = true ∨
        (profile.getD T.base.viewerDefault).allowForYouRecommendations = some false) := by
  have s := query_same f (by cases pipe <;> decide +kernel) q
  obtain ⟨p, profile, ask, reply, flag, -⟩ := T.sent_fields (HandlerQueries.first_is_sent T ends got).2
  exact ⟨s, p, profile, ask, reply, by rw [s.flag]; exact flag⟩

end NetworkProof
