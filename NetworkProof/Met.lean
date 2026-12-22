import NetworkProof.Feed
import NetworkProof.Example

/-! The assumptions of `Parsed`, `Feed` and `Cache` can be met, by the components of `NetworkProof.Example`. -/
namespace NetworkProof
open ServerProof HandlerProof WiringProof RouteProof PathProof PathProof.Site
open ForYou

/-- With the ads-only switch off, the text of `ScoredPostsSource` puts it on. -/
theorem parsed_first {X C : Type} {W : Works (Query X) C} {q : Query X} (off : (W.store q).switch "EnableAdsOnlyTimeline" = .ofBool false) :
    W.parsed.on scoredPosts q = true :=
  W.parsed.on_text scoredPosts Activation.Component.ScoredPostsSource q true (by decide +kernel)
    (decided_sound (known := knowing [] [("EnableAdsOnlyTimeline", false)] []) (by decide +kernel) (has_knowing (by simp) (by simpa using (show (W.parsed.store q).switch _ = _ from off)) (by simp)))

namespace Example

/-- The hydrators of the example pass on what they get. -/
theorem same_apply {C : Type} (c : Setting) (src : String → Query X → Option (List C)) (k : Built) (q : Query X) (cs : List C)
    (o : (((works c C src).hydrator k).comp).toDelivery.Out) : (((works c C src).hydrator k).comp).toDelivery.apply q cs o = cs := by
  cases o with
  | none => rfl
  | some o =>
    have := Hydration.Part.Keeps.apply (p := (works c C src).hydrator k) (key := id) (fun _ _ => rfl) q cs o
    exact (List.map_id _).symm.trans (this.trans (List.map_id _))

theorem inner_apply (c : Setting) (k : Built) (q : Query X) (cs : List X) (o : (((Example.inner c).hydrator k).comp).toDelivery.Out) :
    (((Example.inner c).hydrator k).comp).toDelivery.apply q cs o = cs := same_apply c _ k q cs o
theorem outer_apply (c : Setting) (k : Built) (q : Query X) (cs : List (FeedItem X)) (o : (((Example.outer c).hydrator k).comp).toDelivery.Out) :
    (((Example.outer c).hydrator k).comp).toDelivery.apply q cs o = cs := same_apply c _ k q cs o

/-- **The feed.** Phoenix adds 100 to a post on its way to For You, so 100 more is the ID of its candidate. -/
theorem passes (c : Setting) : Passes (site c).running (· + 100) where
  inner h := by
    refine ⟨fun x hx q cs o a ha k i => ?_, fun x hx a r k i => ?_, fun x hx q cs a ha k i => ?_, fun q cs a ha k i => ⟨a, ha, i⟩, fun _ _ a ha _ i => ⟨a, ha, i⟩⟩
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨k', _, rfl⟩ := List.mem_map.mp hx <;>
        exact ⟨a, inner_apply c k' q cs o ▸ ha, i⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact i
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx <;> exact ⟨a, ha, i⟩
  rows w cs x hx := by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact ⟨a, ha, rfl⟩
  own h k _ q cs e i hi p post := by
    change some (if k.type = "PushToHomeSource" then _ else _) = some cs at e
    injection e with e
    subst e
    split at hi
    · obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hi)
      obtain ⟨_, e, _⟩ := post; cases e
    · cases hi
  outer h := by
    refine ⟨fun x hx q cs o a ha k i => ?_, fun x hx a r k i => ?_, fun x hx q cs a ha k i => ?_, fun q cs a ha k i => ⟨a, ha, i⟩, fun _ _ a ha _ i => ⟨a, ha, i⟩⟩
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨k', _, rfl⟩ := List.mem_map.mp hx <;>
        exact ⟨a, outer_apply c k' q cs o ▸ ha, i⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact i
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx <;> exact ⟨a, ha, i⟩

theorem ads_off : (Activation.published "EnableAdsOnlyTimeline").getD (.ofBool false) = .ofBool false := by decide +kernel

/-- **Parsed components meet every assumption of `request_carried`.** -/
theorem parsed_met (c : Setting) : (site c).parsed.Sound ∧ Faithful (site c).parsed ∧ ∀ h, CacheTyped ((site c).parsed.inner h) :=
  ⟨parsed_sound _ fun _ q => (parsed_first (W := Example.outer c) (q := q) ads_off).trans rfl, parsed_faithful _, parsed_typed (typed c)⟩

/-- The example with a Jetfuel that answers with an error, and with parsed components. -/
def answering (c : Setting) : Site X :=
  let s := site c
  ({ s with servers := { s.servers with base := { s.servers.base with jetfuel := fun _ _ _ _ => .returns 3 false none } } } : Site X).parsed

/-- **They are met by a server that answers**, so `request_carried` is about requests that come back. -/
theorem parsed_answers (c : Setting) (timely : c.viewer.within 200 ≠ none) (n meta_ : Nat) (p : Entry.ProtoQuery) (h : History X Built)
    (valid : p.viewerId ≠ 0) : (answering c).Sound ∧ Faithful (answering c) ∧ (∀ h, CacheTyped ((answering c).inner h)) ∧
    ∃ f t, ServerProof.run ((answering c).server.world (n + 5)) ServerProof.Src.forYouHandler [(answering c).server.server, requestV meta_ (some p) none] h =
      .ok (.ok (respondV ((answering c).server.traceHeader ((answering c).server.traceInfo meta_)) (feedMessage f)), []) t := by
  let s : Site X := { site c with servers := { (site c).servers with base := { (site c).servers.base with jetfuel := fun _ _ _ _ => .returns 3 false none } } }
  have calm {C : Type} (src : String → Query X → Option (List C)) (w : Wiring) : Calm (works c C src).parsed w :=
    ⟨fun _ _ _ _ => rfl, fun k _ q cs _ => by
      simp [Works.hydrator, Works.parsed, works, withEnable, Hydration.Part.comp, HydrationProof.Hyd.comp, HydrationProof.Hyd.out]⟩
  have r := ForYouPath.responds (s := { s with outer := fun h => (s.outer h).parsed, inner := fun h => (s.inner h).parsed })
    (fun _ q => (parsed_first (W := Example.outer c) (q := q) ads_off).trans rfl) (fun _ => calm _ _) (fun _ => calm _ _) n meta_ p h valid
    (fun _ => timely) (fun _ => show Remote.within 200 (.returns 3 false (some (some (5 : Int)))) ≠ none by decide) (fun _ => ⟨fun _ _ => by simp [s, Site.running, Site.calmInner, Site.server, Remote.within], fun _ _ => ⟨3, false, none, rfl⟩⟩)
  exact ⟨r.1, parsed_faithful s, parsed_typed (s := s) (typed c), r.2⟩

/-- **The cache**, with the key itself as the key. A flagged request finds 1 and 2 with `ThunderSource` and writes them, and a later one reads them. -/
theorem cache_met : ∃ (ran : Works (Query X) X → Query X → Prop) (c : KeyOf → List X) (W : Works (Query X) X) (q : Query X),
    (∀ W q, ran W q → Reads W) ∧ Written ran id id c ∧ ran W q ∧ q.inNetworkOnly = true ∧
    (∀ ps, W.source cachedPosts q = some ps → ∀ p ∈ ps, ∃ d ∈ c (keyOf q), d = p) ∧ Delivery.fetchAll (W.pipeline phoenix).sources q = [1, 2] := by
  let fresh : Query X := { blank with inNetworkOnly := true }
  let q : Query X := { fresh with hidden.cachedPosts := .list [.nat 1, .nat 2], hidden.hasCachedPosts := .bool true }
  have r : ∀ W q, (fun (W : Works (Query X) X) (_ : Query X) => Reads W) W q → Reads W := fun _ _ r => r
  have x : Reads (Example.inner {}) := reads _ _
  have t : thunder.type = "ThunderSource" ∧ cachedPosts.type = "CachedPostsSource" := by decide +kernel
  have first : Delivery.fetchAll ((Example.inner {}).pipeline phoenix).sources fresh = [1, 2] := by
    rw [flag_fetches (b := false) x rfl rfl]
    show ((Example.inner {}).source thunder fresh).getD [] = _
    simp only [Example.inner, works, t.1]; rfl
  have second : (Example.inner {}).source cachedPosts q = some [1, 2] := by
    show (Example.inner {}).source (cachedPosts) q = _
    simp only [Example.inner, works, t.2]; rfl
  refine ⟨_, fun k => if k = keyOf fresh then [1, 2] else [], Example.inner {}, q, r, .write .empty (Example.inner {}) fresh x rfl (fun p hp => ?_)
    (fun k ne => ite_eq_right ne), x, rfl, fun ps e p hp => ?_, ?_⟩
  · rw [first]; exact ⟨p, by simpa using hp, rfl⟩
  · rw [second] at e; injection e with e; subst e
    exact ⟨p, (show (if keyOf q = keyOf fresh then [1, 2] else []) = [1, 2] from ite_eq_left rfl) ▸ hp, rfl⟩
  · rw [flag_fetches (b := true) x rfl rfl]
    show ((Example.inner {}).source cachedPosts q).getD [] = _
    rw [second]; rfl

end Example
end NetworkProof
