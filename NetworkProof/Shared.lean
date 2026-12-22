import NetworkProof.Path

/-!
The same for components that share state, on `PathProof.Live`.

`FollowingRepliedUsersHydrator` of Phoenix reads a cell that `ThunderSource` fills in the same run, so `Site.Sound` is false for it. The flag
does not need that assumption. Here a component may answer anything, and its answer may depend on all calls before it. Only
the conditions and the `update` texts of the query hydrators are fixed.
-/
namespace NetworkProof
open ServerProof HandlerProof WiringProof PathProof
open ForYou
variable {X C : Type}

/-- `Follows` for query hydrators that see the calls before them. -/
def AlwaysFollows (query : StageProof.Trace (Query X) C Built → Built → HydrationProof.QueryComp (Query X)) (w : Wiring) : Prop :=
  ∀ h, ∀ k ∈ w.query ++ w.dependent, ∀ q r, applied k.type (queryV q) (queryV r) = some (queryV ((query h k).update q r))

/-- **A finished run of a pipeline.** The query of its response, which its sources read, has the flag of the query that it got. -/
theorem did_same {on : Built → Query X → Bool} {w : Wiring} {flag : String → Query X → Bool} {L : StageProof.Leaves (Query X) C Built}
    {F : StageProof.Fetches (Query X) C Built} {query : StageProof.Trace (Query X) C Built → Built → HydrationProof.QueryComp (Query X)}
    {part : StageProof.Trace (Query X) C Built → Built → Hydration.Part (Query X) C} {sched : StageProof.Trace (Query X) C Built → HydrationProof.Sched (Query X) C}
    {dropped : StageProof.Trace (Query X) C Built → Bool} {q : Query X} {h t : StageProof.Trace (Query X) C Built} {r : Delivery.Result (Query X) C}
    (f : AlwaysFollows query w) (m : w ∈ pipelines) (did : Did on w flag L F query part sched dropped q h t (StageProof.ResponseV r)) :
    Same r.query q ∧ ∃ rs, Within h t (F.join ((w.sources.filter (on · r.query)).map (StageProof.sourceCall r.query))) rs := by
  obtain ⟨q₁, q₂, rs, _, _, _, _, _, _, ⟨a, -, rfl⟩, ⟨b, -, late⟩, joined, -, -, -, -, -, -, e, -⟩ := did
  have one : ∀ (h : StageProof.Trace (Query X) C Built) (p : Built → Bool) (ks : List Built), (∀ k ∈ ks, k ∈ w.query ++ w.dependent) → ∀ q,
      Same (Delivery.hydrateQuery ((ks.filter p).map fun k => (query h k).toDelivery) q) q := by
    intro h p ks sub q
    refine hydrate_same (fun x hx q r => ?_) q
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have k_in := sub k (List.mem_filter.mp hk).1
    have a := f h k k_in q r
    rw [update_text k.type (wired_have_text.1 w m k k_in)] at a
    show Same ((query h k).update q r) q
    rw [← queryV_inj (Option.some.inj a)]
    exact effect_same _ _ _
  have query_ : r.query = q₂ := by
    injection e with _ e
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at e
    exact e.2.2.2.2
  rw [query_]
  refine ⟨?_, rs, joined⟩
  rw [late]
  exact (one _ _ w.dependent (fun k hk => List.mem_append_right _ hk) _).trans (one _ _ w.query (fun k hk => List.mem_append_left _ hk) q)

/-- `Faithful` for `Live`. -/
structure FaithfulLive (s : Live X) : Prop where
  outer : ∀ h, AlwaysFollows (s.outerQuery h) forYou
  inner : ∀ h, AlwaysFollows (s.innerQuery h) phoenix
  reads : ∀ h, Reads (s.inner h)

/-- **Phoenix ran on a query `q`.** Its sources read a query with the same flag, and if that is set, only these two were asked. -/
theorem phoenix_did {s : Live X} (t : FaithfulLive s) {h : History X Built} {q : Query X} {u : StageProof.Trace (Query X) X Built}
    {r : Delivery.Result (Query X) X} (did : s.PhoenixDid h q u r) : Same r.query q ∧
    ∃ asked rs, asked = phoenix.sources.filter ((s.inner h).on · r.query) ∧
      Within [] u ((s.innerRun h).fetches.join (asked.map (StageProof.sourceCall r.query))) rs ∧
      (q.inNetworkOnly = true → ∀ k ∈ asked, k = thunder ∨ k = cachedPosts) := by
  obtain ⟨same, rs, joined⟩ := did_same (t.inner h) (by decide +kernel) did.2
  refine ⟨same, _, rs, rfl, joined, fun on k hk => ?_⟩
  obtain ⟨hk, runs⟩ := List.mem_filter.mp hk
  exact flag_off (t.reads h) (same.flag.trans on) hk runs

/-- **From the request to the sources of Phoenix, for components with state.** The result is that of `ForYouPath.shared_path`, the
flag of `q` is as in `request_carried`, and it stays in every run of For You on `q` and of Phoenix on what For You made of it. -/
theorem shared_carried {s : Live X} (d : s.Sound) (t : FaithfulLive s) (e : Method) (n : Nat) (meta_ : X) (p : Option Entry.ProtoQuery)
    (os : List (String × String)) {h tr : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) tr) :
    (∃ err, v = .err (statusV err) ∧ Refused p err tr) ∨
    ∃ p' profile q f t₀ t₁ t₂, p = some p' ∧ tr = t₀ ++ t₁ ++ t₂ ∧ s.server.viewerReply p' h = some profile ∧
      (q.inNetworkOnly = true ↔ p'.inNetworkOnly = true ∨ (profile.getD s.server.viewerDefault).allowForYouRecommendations = some false) ∧
      s.Delivers q (h ++ t₀) t₁ f ∧ e.Shows s.server meta_ q f (h ++ t₀ ++ t₁) v t₂ ∧
      ∀ u r, s.ForYouDid (h ++ t₀) q u r → Same r.query q ∧ ∀ h' u' r', s.PhoenixDid h' r.query u' r' → Same r'.query q ∧
        (q.inNetworkOnly = true → ∀ k ∈ phoenix.sources, (s.inner h').on k r'.query = true → k = thunder ∨ k = cachedPosts) := by
  rcases ForYouPath.shared_path d e n meta_ p os done with a | ⟨p', q, f, t₀, t₁, t₂, message, admitted, delivers, shows_, calls⟩
  · exact .inl a
  · obtain ⟨profile, reply, flag⟩ := s.server.in_network _ _ _ admitted
    refine .inr ⟨p', profile, _, f, t₀, t₁, t₂, message, calls, reply, by rw [(adapt_keeps e s.server meta_ p' q).1]; exact flag, delivers, shows_, ?_⟩
    intro u r did
    have outer := (did_same (t.outer _) (by decide +kernel) did.1).1
    refine ⟨outer, fun h' u' r' did' => ?_⟩
    have inner := (phoenix_did t did').1.trans outer
    exact ⟨inner, fun on k hk runs => flag_off (t.reads h') (inner.flag.trans on) hk runs⟩

/-- **It covers more.** Take the query hydrators of any `Faithful` site. The other hydrators of Phoenix may then do anything. -/
theorem faithful_live {s : Site X} (t : Faithful s) (part : History X Built → StageProof.Trace (Query X) X Built → Built → Hydration.Part (Query X) X) :
    FaithfulLive ({ s.live with innerPart := part } : Live X).joined where
  outer h _ := t.outer h
  inner h _ := t.inner h
  reads := t.reads

end NetworkProof
