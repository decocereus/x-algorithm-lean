import NetworkProof.Failures
import NetworkProof.Runs
import NetworkProof.Shared
import NetworkProof.Met

/-!
# The flag `in_network_only`, from the request to the sources of Phoenix

`HandlerQueries.query_of_request` says when the query of the first pipeline has the flag. This file carries it on, from the exact text
of X's release:

1. **Hydration.** The `update` of all 35 query hydrators (`update_text`). None assigns the flag, so both query stages keep it.
2. **For You, the clone and Phoenix** (`request_carried`), with `ForYouPath`. `shared_carried` is for components that share a cell.
3. **The sources.** With the flag, eight of the ten sources of Phoenix are off (`flag_off`). `ThunderSource` runs, or
   `CachedPostsSource` if the query has cached posts, and Phoenix fetches the answer of that one alone (`flag_fetches`).
   `parsed_request` says so for components whose `update` and conditions are the texts, so nothing is assumed about those.
4. **The feed.** If no later stage adds a post, each `Item::Post` of a flagged feed is one that those two sources gave (`request_feed`).
5. **The cache.** Both of its texts pass the flag to the function that makes the key (`key_texts`). That function is not published.

Four things are not the same, and only the third is what this file follows: the setting that an account stores, the profile that the
request uses (`ViewerData::default()` if the lookup fails or `timeout` gives up on it), the flag of the query, and the posts that come back. Nothing here
says that `ThunderSource` answers only with followed accounts, and `not_every_item` shows an item that no source of Phoenix found.
-/
namespace NetworkFlag
open Bridge (Rs)
open ServerProof HandlerProof WiringProof RouteProof PathProof PathProof.Site NetworkProof
open ForYou
open Activation (Component)
variable {X C : Type}

/-! ## 1. Hydration -/

/-- **Every `update` of the release.** Its text, run on any two queries, gives `effect`, which is one record update per hydrator. -/
theorem update_text (type : String) (known : type ∈ Src.updates.map (·.1)) (q h : Query X) :
    applied type (queryV q) (queryV h) = some (queryV (effect type q h)) := NetworkProof.update_text type known q h

/-- **None touches the flag**, or any other field that `rest` keeps, such as the viewer, the topics, the switches and
`push_to_home_post_id`. This holds whatever the hydrator returned. -/
theorem update_keeps (type : String) (known : type ∈ Src.updates.map (·.1)) (q h : Query X) {v : V X}
    (is : applied type (queryV q) (queryV h) = some v) : ∃ q', v = queryV q' ∧ Same q' q ∧ q'.inNetworkOnly = q.inNetworkOnly := by
  rw [update_text type known] at is
  exact ⟨_, (Option.some.inj is).symm, effect_same type q h, (effect_same type q h).flag⟩

/-- **The six pipelines are what their texts say.** `pipelines`, `forYou` and `phoenix` below are the lists that the text of each constructor and `impl` gives. -/
theorem wired_text : texts.map wire = pipelines.map some := read_from_text

/-- All 34 query hydrators in the six pipelines are among them. The other one is in no pipeline. -/
theorem all_wired : (∀ w ∈ pipelines, ∀ k ∈ w.query ++ w.dependent, k.type ∈ Src.updates.map (·.1)) ∧ Src.updates.length = 35 ∧
    (Src.updates.map (·.1)).Nodup ∧
    (Src.updates.map (·.1)).filter (fun t => !(pipelines.flatMap fun w => (w.query ++ w.dependent).map (·.type)).contains t) =
      ["ImpressedPostsQueryHydrator"] := ⟨wired_have_text.1, by decide +kernel, by decide +kernel, wired_have_text.2⟩

/-- **Both query stages of each pipeline keep the flag.** Any hydrator may be off, fail, panic or return any query. -/
theorem hydration_keeps {W : Works (Query X) C} {w : Wiring} (f : Follows W w) (m : w ∈ pipelines) (q : Query X) :
    Same ((W.pipeline w).query q) q ∧ ((W.pipeline w).query q).inNetworkOnly = q.inNetworkOnly :=
  ⟨query_same f m q, (query_same f m q).flag⟩

/-- The same for a pipeline that another one runs on its hydrated query, as For You and Ranked Following do with Phoenix. -/
theorem nested_keeps {D : Type} {O : Works (Query X) D} {W : Works (Query X) C} {o w : Wiring} (fo : Follows O o) (mo : o ∈ pipelines)
    (f : Follows W w) (m : w ∈ pipelines) (q : Query X) :
    ((W.pipeline w).query ((O.pipeline o).query q)).inNetworkOnly = q.inNetworkOnly := (nested_same fo mo f m q).flag

/-- **All twelve methods.** The flag after both query stages of the pipeline that the method calls. -/
theorem every_method {K : Type} (T : Servers X K) {n : Nat} {e : Entry.Endpoint} {m : X} {a : HandlerProof.Ask} {h : History X K} {q : Query X} {pipe : Pipe}
    {rest : List (Pipe × Query X)} (ends : T.handle n e m a h ≠ .stuck) (got : receptions (eventsOf (T.handle n e m a h)) = (pipe, q) :: rest)
    {W : Works (Query X) C} (f : Follows W (wiringOf pipe)) :
    Same ((W.pipeline (wiringOf pipe)).query q) q ∧ ∃ p profile, asked e a = some p ∧ T.base.viewerReply p h = some profile ∧
      (((W.pipeline (wiringOf pipe)).query q).inNetworkOnly = true ↔ p.inNetworkOnly = true ∨ e.followingOnly = true ∨
        (profile.getD T.base.viewerDefault).allowForYouRecommendations = some false) := NetworkProof.every_method T ends got f

/-! ## 2. The sources of Phoenix -/

/-- **What each condition says with the flag**, from its text, for every switch, decider and other field. Eight are off. The two
others are not decided by the flag. With `has_cached_posts` known, one of them is on. -/
theorem flag_closes : (∀ c ∈ wired, decided (knowing [(flagName, true)] []) c =
      if isThunder c || RetrievalRoutes.isCache c then none else some false) ∧
    ∀ c ∈ wired, ∀ b, decided (knowing [(flagName, true), ("has_cached_posts", b)] []) c =
      some (if b then RetrievalRoutes.isCache c else isThunder c) := ⟨NetworkProof.flag_closes, flag_decides⟩

/-- **The flag matters for each of the eight.** Each runs on some request without the flag. The same request with it runs `ThunderSource` alone. -/
theorem flag_matters : (∀ c ∈ wired, RetrievalRoutes.isCache c = false → c ∈ RetrievalRoutes.takes.map (·.1)) ∧
    ∀ p ∈ RetrievalRoutes.takes, p.2.inNetworkOnly = false ∧ p.2.on p.1 = some true ∧
      { p.2 with inNetworkOnly := true }.on p.1 = some (isThunder p.1) := NetworkProof.flag_matters

/-- **Where else a condition names the flag.** All these components are in Phoenix. In For You no condition names it, but four reach it through a call. See
`frame_readers`. -/
theorem flag_readers : pipelines.map (fun w => (w.stages.map fun s => s.2.filterMap fun k => (condition k).bind fun c =>
      if (reads c).contains (.field flagName) then some k.type else none).filter (!·.isEmpty)) =
    [[], [["RecentViewsQueryHydrator"],
      ["PopularPostsSource", "TweetMixerSource", "SimclustersSource", "PhoenixSource", "PhoenixTopicsSource", "PhoenixMOESource",
        "PopularVideoSource", "SidSource"],
      ["TopicFeedbackContextHydrator", "AiTrendFeedbackContextHydrator"], ["RetrievalCandidatesKafkaSideEffect"]], [], [], [], []] :=
  NetworkProof.flag_readers

/-- **For You stops for the flag too, for its frames.** These four conditions, two of them of sources, ask the frame catalog. For the home timeline its
`Surface::matches` is false with the flag. The other sources of For You, such as `AdsSource` and `PushToHomeSource`, do not read the flag in `enable`. -/
theorem frame_readers : pipelines.map (fun w => (w.stages.map fun s => s.2.filterMap fun k => (condition k).bind fun c =>
      if [Activation.Src.JetfuelFrameSource, Activation.Src.JetfuelDirectFrameSource, Activation.Src.FrameDismissalQueryHydrator,
        Activation.Src.FrameDismissalSideEffect].contains c.enable then some k.type else none).filter (!·.isEmpty)) =
    [[["FrameDismissalQueryHydrator"], ["JetfuelFrameSource", "JetfuelDirectFrameSource"], ["FrameDismissalSideEffect"]], [], [], [], [], []] ∧
    homeFrames.bind (decided (knowing [(flagName, true)] [])) = some false := NetworkProof.frame_readers

/-- **What Phoenix fetches for a query with the flag**: the answer of `CachedPostsSource` if the query has cached posts, and of `ThunderSource`
if not. If that source fails it is nothing. No other source takes its place. -/
theorem flag_fetches {W : Works (Query X) C} (r : Reads W) {q : Query X} (on : q.inNetworkOnly = true) {b : Bool} (hb : q.hidden.hasCachedPosts = .bool b) :
    (∀ k ∈ phoenix.sources, W.on k q = (k == only b)) ∧
    Delivery.fetchAll (W.pipeline phoenix).sources q = (W.source (only b) q).getD [] :=
  ⟨fun _ hk => flag_on r on hb hk, NetworkProof.flag_fetches r on hb⟩

/-! ## 3. From a For You request to these sources -/

section
variable {s : Site X}

/-- **The whole way.** Any request to one of the four For You methods, run from its text. Components may fail, panic or hang, and hydrators of
candidates may be cancelled. If the method comes back, it refused the request, or there is a query `q` for which:

* its flag is set exactly if the request or the profile in use asks for it. `profile` is `none` if the lookup failed or `timeout` gave up on it, and
  then the default profile counts. An answer after 200 ms that `timeout` still picks up is a `profile`;
* the feed is the one of `ForYouPath.Delivers`;
* the query that `ScoredPostsSource` clones and the one that the sources of Phoenix read have the same flag as `q`, and if it is set, Phoenix fetches from
  `ThunderSource` or `CachedPostsSource` alone (`Carried`), however Phoenix ran. -/
theorem request_carried (d : s.Sound) (t : Faithful s) (c : ∀ h, CacheTyped (s.inner h)) (e : Method) (n : Nat) (meta_ : X)
    (p : Option Entry.ProtoQuery) (os : List (String × String)) {h tr : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) tr) :
    (∃ err, v = .err (statusV err) ∧ Refused p err tr) ∨
    ∃ p' profile q f t₀ t₁ t₂, p = some p' ∧ tr = t₀ ++ t₁ ++ t₂ ∧ s.server.viewerReply p' h = some profile ∧
      (q.inNetworkOnly = true ↔ p'.inNetworkOnly = true ∨ (profile.getD s.server.viewerDefault).allowForYouRecommendations = some false) ∧
      ForYouPath.Delivers s q (h ++ t₀) t₁ f ∧ e.Shows s.server meta_ q f (h ++ t₀ ++ t₁) v t₂ ∧ ∀ m, Carried s (h ++ t₀) q m :=
  NetworkProof.request_carried d t c e n meta_ p os done

/-- **The same without `Faithful`.** Take any components, and let `update` of each query hydrator and each condition be what its text gives
(`Site.parsed`). Then nothing is assumed about them. Two things are left: the switches of `s.ads` are those that the condition of `ScoredPostsSource`
reads, and `CachedPostsQueryHydrator` returns a Boolean. `hydrate`, the other bodies and what conditions read beside fields are those of `s`. -/
theorem parsed_request (ads : ∀ h q, (s.outer h).parsed.on scoredPosts q = !s.ads.only q) (c : ∀ h, CacheTyped (s.inner h)) (e : Method) (n : Nat) (meta_ : X)
    (p : Option Entry.ProtoQuery) (os : List (String × String)) {h tr : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.parsed.server.world (n + 6)) e.text [s.parsed.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) tr) :
    (∃ err, v = .err (statusV err) ∧ Refused p err tr) ∨
    ∃ p' profile q f t₀ t₁ t₂, p = some p' ∧ tr = t₀ ++ t₁ ++ t₂ ∧ s.parsed.server.viewerReply p' h = some profile ∧
      (q.inNetworkOnly = true ↔ p'.inNetworkOnly = true ∨ (profile.getD s.parsed.server.viewerDefault).allowForYouRecommendations = some false) ∧
      ForYouPath.Delivers s.parsed q (h ++ t₀) t₁ f ∧ e.Shows s.parsed.server meta_ q f (h ++ t₀ ++ t₁) v t₂ ∧ ∀ m, Carried s.parsed (h ++ t₀) q m :=
  NetworkProof.request_carried (parsed_sound s ads) (parsed_faithful s) (parsed_typed c) e n meta_ p os done

/-- **The feed, and not only the sources.** As in `request_carried`, and if the flag is set, each `Item::Post` of the feed is a post in the answer that
`ThunderSource` or `CachedPostsSource` gave in the run of Phoenix for this request. `Passes` names what that needs: no later stage and no other source of For You
adds an `Item::Post`. The other items of the feed, such as ads, a carousel and `Item::PushToHome`, are not covered. -/
theorem request_feed (d : s.Sound) (t : Faithful s) {id : X → Nat} (a : Passes s id) (e : Method) (n : Nat) (meta_ : X)
    (p : Option Entry.ProtoQuery) (os : List (String × String)) {h tr : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) tr) :
    (∃ err, v = .err (statusV err) ∧ Refused p err tr) ∨
    ∃ p' profile q f h' t₁ t₂, p = some p' ∧ s.server.viewerReply p' h = some profile ∧ e.Shows s.server meta_ q f (h' ++ t₁) v t₂ ∧
      (p'.inNetworkOnly = true ∨ (profile.getD s.server.viewerDefault).allowForYouRecommendations = some false →
        ∀ i ∈ ServerProof.tweets f.items, ∃ m, Ran s m (later s h' q) ∧ (∃ u, m.start = h' ++ u) ∧
          ∃ k, (k = thunder ∨ k = cachedPosts) ∧ ∃ cs, (within s h' m q).source k (deep s h' m q) = some cs ∧ ∃ c ∈ cs, id c = i) := by
  rcases ForYouPath.for_you_path d e n meta_ p os done with a | ⟨p', q, f, t₀, t₁, t₂, message, admitted, delivers, shows_, -⟩
  · exact .inl a
  · obtain ⟨profile, reply, flag⟩ := s.server.in_network _ _ _ admitted
    exact .inr ⟨p', profile, _, f, h ++ t₀, t₁, t₂, message, reply, shows_, fun on _ hi =>
      feed_origin d t a ((adapt_keeps e s.server meta_ p' q).1.trans (flag.mpr on)) delivers hi⟩

/-- **Every post that Phoenix selects for a flagged query** has the key of a post in the answer of `ThunderSource` or `CachedPostsSource`, if the
hydrators, filters and scorers of Phoenix keep that key and add no post. -/
theorem selected_origin {K : Type} (t : Faithful s) {key : X → K} (keeps : KeepsKey s key) (h : History X Built) (m : Moment X) {q : Query X}
    (on : q.inNetworkOnly = true) {c : X} (hc : c ∈ (ForYouPath.phoenixResult s h m q).selected) :
    ∃ k, (k = thunder ∨ k = cachedPosts) ∧ ∃ cs, (within s h m q).source k (deep s h m q) = some cs ∧ ∃ d ∈ cs, key d = key c :=
  NetworkProof.selected_origin t keeps h m on hc

/-- **The same way for components that share state.** `FollowingRepliedUsersHydrator` reads a cell that `ThunderSource` fills in the same run, so
`Site.Sound` is false for it. Here a component may answer anything and its answer may depend on all calls before it. Only the conditions and the
`update` texts are fixed. Whenever For You ran on `q` and Phoenix on what For You made of it, the flag is that of `q`, and if it is set, no source of
Phoenix but these two was on. It says less than `request_carried`: which sources were asked, not what Phoenix fetched. Its last part is about every run
that For You and Phoenix could have made. `shared_reached` is about the ones that made this feed. -/
theorem shared_carried {s : Live X} (d : s.Sound) (t : FaithfulLive s) (e : Method) (n : Nat) (meta_ : X) (p : Option Entry.ProtoQuery)
    (os : List (String × String)) {h tr : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) tr) :
    (∃ err, v = .err (statusV err) ∧ Refused p err tr) ∨
    ∃ p' profile q f t₀ t₁ t₂, p = some p' ∧ tr = t₀ ++ t₁ ++ t₂ ∧ s.server.viewerReply p' h = some profile ∧
      (q.inNetworkOnly = true ↔ p'.inNetworkOnly = true ∨ (profile.getD s.server.viewerDefault).allowForYouRecommendations = some false) ∧
      s.Delivers q (h ++ t₀) t₁ f ∧ e.Shows s.server meta_ q f (h ++ t₀ ++ t₁) v t₂ ∧
      ∀ u r, s.ForYouDid (h ++ t₀) q u r → Same r.query q ∧ ∀ h' u' r', s.PhoenixDid h' r.query u' r' → Same r'.query q ∧
        (q.inNetworkOnly = true → ∀ k ∈ phoenix.sources, (s.inner h').on k r'.query = true → k = thunder ∨ k = cachedPosts) :=
  NetworkProof.shared_carried d t e n meta_ p os done

/-- **The runs that made the feed**, for components that share state. The feed of `s.Delivers`, which `shared_carried` gives, came from a run of For You. If it is
not an ads-only feed, the first source answered with what one run of Phoenix selected, and that run asked no source but these two. -/
theorem shared_reached {s : Live X} (t : FaithfulLive s) {q : Query X} {h u : History X Built} {f : Feed X} (on : q.inNetworkOnly = true)
    (feed : s.Delivers q h u f) : (q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨
    ∃ v r, s.ForYouDid h q v r ∧ r.query.inNetworkOnly = true ∧ ServerProof.tweets f.items = ServerProof.tweets r.selected ∧
      (s.ads.only r.query = true ∨ ∃ items rest h' v' r',
        Within [] v ((s.outerRun h).fetches.join ((forYou.sources.filter ((s.outer h).on · r.query)).map (StageProof.sourceCall r.query))) (some items :: rest) ∧
        s.PhoenixDid h' r.query v' r' ∧ items = s.items (s.cells h' r.query v') (returned r') ∧ r'.query.inNetworkOnly = true ∧
        ∃ asked rs, asked = phoenix.sources.filter ((s.inner h').on · r'.query) ∧
          Within [] v' ((s.innerRun h').fetches.join (asked.map (StageProof.sourceCall r'.query))) rs ∧ ∀ k ∈ asked, k = thunder ∨ k = cachedPosts) :=
  NetworkProof.shared_reached t on feed

/-! ## 4. The cache -/

/-- **Reading and writing pass the same four values to `cached_posts_key`**: viewer, topics, flag and `exclude_videos`. The first two parts run
the texts of the arguments. The last says that the values are those of the query of the request, at both places. -/
theorem same_key (t : Faithful s) (h : History X Built) (m : Moment X) (q q' : Query X) :
    keyArgs [("query", queryV q')] Src.readKey = some (keyOf q').args ∧
    (let input : Env X := [("input", .struct "SideEffectInput" [("query", queryV q')])];
      ((parseExpr Src.writeUser).bind (value input)).bind (fun u => keyArgs (("user_id", u) :: input) Src.writeKey) = some (keyOf q').args) ∧
    keyOf (later s h q) = keyOf q ∧ keyOf (deep s h m q) = keyOf q :=
  ⟨(key_texts q').1, (key_texts q').2, key_kept t h m q⟩
end

/-- **If no request without the flag can have the key of one with it, a flagged request gets only posts that `ThunderSource` found**, for it or for another
flagged request with the same key. `Written` says which caches are meant: nobody else writes, and an entry holds posts of the request that wrote it.
Nothing else is asked of the function. So whose request it was depends on what else the key shows. -/
theorem posts_by_flag {K I : Type} {ran : Works (Query X) X → Query X → Prop} (reads : ∀ W q, ran W q → Reads W) {key : KeyOf → K}
    (tells : ∀ a b, key a = key b → a.flag = b.flag) {id : X → I} {c : K → List X} (w : Written ran key id c) {W : Works (Query X) X} {q : Query X}
    (now : ran W q) (on : q.inNetworkOnly = true)
    (cached : ∀ ps, W.source cachedPosts q = some ps → ∀ p ∈ ps, ∃ d ∈ c (key (keyOf q)), id d = id p) :
    ∀ p ∈ Delivery.fetchAll (W.pipeline phoenix).sources q, ∃ k, key k = key (keyOf q) ∧ k.flag = true ∧ FromThunder ran id k p :=
  NetworkProof.posts_by_flag reads tells w now on cached

/-- **If the function tells all four values apart**, that other request was one of the same viewer, with the same topics and video setting. -/
theorem flagged_posts {K I : Type} {ran : Works (Query X) X → Query X → Prop} (reads : ∀ W q, ran W q → Reads W) {key : KeyOf → K}
    (tells : ∀ a b, key a = key b → a = b) {id : X → I} {c : K → List X} (w : Written ran key id c) {W : Works (Query X) X} {q : Query X}
    (now : ran W q) (on : q.inNetworkOnly = true)
    (cached : ∀ ps, W.source cachedPosts q = some ps → ∀ p ∈ ps, ∃ d ∈ c (key (keyOf q)), id d = id p) :
    ∀ p ∈ Delivery.fetchAll (W.pipeline phoenix).sources q, FromThunder ran id (keyOf q) p := NetworkProof.flagged_posts reads tells w now on cached

/-- **If the key does not show the flag, this fails.** Then the entry that a flagged request reads can hold what any source found for the viewer without the flag. -/
theorem key_must_tell {K I : Type} {ran : Works (Query X) X → Query X → Prop} {key : KeyOf → K}
    (blind : ∀ k : KeyOf, key { k with flag := true } = key { k with flag := false }) (id : X → I)
    {W : Works (Query X) X} {q : Query X} (happened : ran W q) (off : q.inNetworkOnly = false) (fresh : q.hidden.hasCachedPosts = .bool false) {p : X}
    (hp : p ∈ Delivery.fetchAll (W.pipeline phoenix).sources q) :
    ∃ c, Written ran key id c ∧ p ∈ c (key (keyOf { q with inNetworkOnly := true })) := NetworkProof.key_must_tell blind id happened off fresh hp

/-! ## 5. Requests, run by the kernel

`NetworkProof.Example` has every component of both constructors under its published condition. `ThunderSource` finds 101 and 102, the out-of-network
sources `PopularPostsSource` and `PhoenixSource` 140 and 150. Every query hydrator returns a query with the flag off. -/

section
open NetworkProof.Example

/-- **The opt-out.** Without one, all three sources run. With one in time, only `ThunderSource`. If `timeout` gives up on the profile, the example goes on with a
default profile that does not opt out. Then the stored opt-out is lost, and posts from outside come back. What `ViewerData::default()` says at X is not
published. In the third request the answer comes at 200 ms and is not used. `late_but_used` has the same answer picked up, and then it counts. A request that
asks for the flag itself keeps it. -/
theorem opt_out : ask {} five = .posts [101, 102, 140, 150] ∧ ask (out 199) five = .posts [101, 102] ∧
    ask (out 200) five = .posts [101, 102, 140, 150] ∧ ask { viewer := .hangs } five = .posts [101, 102, 140, 150] ∧
    ask { viewer := .hangs } { five with inNetworkOnly := true } = .posts [101, 102] := ⟨no_opt_out, in_time, too_late, silent, asked_for⟩

/-- **Late is not lost.** `tokio::time::timeout` polls the call before its timer, so an answer at 200 ms or later may still be used. Then the opt-out holds. And an answer
that equals the default profile is an answer, `some {}`, where a lookup that gave none is `none`. `HandlerQueries.fallback_flag` has the default profile. -/
theorem late_but_used : ask { viewer := .returns 200 true (some optedOut) } five = .posts [101, 102] ∧
    (site {}).server.viewerReply five [] = some (some {}) ∧ (site { viewer := .hangs }).server.viewerReply five [] = some none := ⟨late, rfl, rfl⟩

/-- **Failures do not open another source.** First all query hydrators fail, then `ThunderSource` does. The second response has no post at all. -/
theorem failures : ask { out 10 with fails := fun _ => true } five = .posts [101, 102] ∧ ask { out 10 with thunderFails := true } five = .posts [] :=
  ⟨hydrators_fail, thunder_fails⟩

/-- **Cached posts** come instead of those of `ThunderSource`, whatever they are. If their hydrator fails, `ThunderSource` runs. -/
theorem cache : ask { out 10 with stored := some [50] } five = .posts [150] ∧
    ask { out 10 with stored := some [50], fails := (· == "CachedPostsQueryHydrator") } five = .posts [101, 102] := ⟨from_cache, cache_fails⟩

/-- **Not every item is from these sources.** `PushToHomeSource` of For You does not read the flag. It adds the post of the notification, whoever wrote it, as an
`Item::PushToHome`. So `request_feed`, which is about `Item::Post`, does not contradict this. -/
theorem not_every_item : ask (out 10) { five with pushToHomePostId := 90 } = .posts [101, 102, 90] := pushed

/-- **Another text loses the flag.** `Edited.losesFlag` is `BlockedUserIdsQueryHydrator` with one more line, which copies the flag as other lines copy
their fields. The same opt-out in time then brings back posts from outside. -/
theorem edited_update : (∀ q h : Query Nat, NetworkProof.run (fun _ _ => none) Edited.losesFlag (queryV q) (queryV h) =
      some (queryV { effect "BlockedUserIdsQueryHydrator" q h with inNetworkOnly := h.inNetworkOnly })) ∧
    ask { out 10 with edited := true } five = .posts [101, 102, 140, 150] := ⟨edited_text, edited_run⟩

/-- **The example meets every assumption above**, except with the edited text. -/
theorem example_applies (c : Setting) (e : c.edited = false) : (site c).running.Sound ∧ Faithful (site c).running ∧
    (∀ h, CacheTyped ((site c).running.inner h)) ∧ KeepsKey (site c).running (id : Nat → Nat) := ⟨sound c, faithful c e, typed c, keeps c⟩

/-- **It meets those of `request_feed` and `parsed_request` too.** Phoenix adds 100 to a post on its way to For You, so that is the ID here. With parsed components
and a Jetfuel that answers, each valid request comes back with a feed. -/
theorem feed_applies (c : Setting) : Passes (site c).running (· + 100) ∧
    ((site c).parsed.Sound ∧ Faithful (site c).parsed ∧ ∀ h, CacheTyped ((site c).parsed.inner h)) ∧
    ∀ (_ : c.viewer.within 200 ≠ none) (n meta_ : Nat) (p : Entry.ProtoQuery) (h : History Nat Built) (_ : p.viewerId ≠ 0),
      (answering c).Sound ∧ Faithful (answering c) ∧ (∀ h, CacheTyped ((answering c).inner h)) ∧
      ∃ f t, ServerProof.run ((answering c).server.world (n + 5)) ServerProof.Src.forYouHandler [(answering c).server.server, requestV meta_ (some p) none] h =
        .ok (.ok (respondV ((answering c).server.traceHeader ((answering c).server.traceInfo meta_)) (feedMessage f)), []) t :=
  ⟨passes c, parsed_met c, parsed_answers c⟩

/-- **A cache that meets the assumptions of `flagged_posts`**, with a flagged request that reads two posts from it. -/
theorem cache_applies : ∃ (ran : Works (Query Nat) Nat → Query Nat → Prop) (c : KeyOf → List Nat) (W : Works (Query Nat) Nat) (q : Query Nat),
    (∀ W q, ran W q → Reads W) ∧ Written ran id id c ∧ ran W q ∧ q.inNetworkOnly = true ∧
    (∀ ps, W.source cachedPosts q = some ps → ∀ p ∈ ps, ∃ d ∈ c (keyOf q), d = p) ∧ Delivery.fetchAll (W.pipeline phoenix).sources q = [1, 2] := cache_met

/-- **So does the example with other hydrators in Phoenix**, which may read anything that happened before, for `shared_carried`. -/
theorem shared_applies (c : Setting) (e : c.edited = false)
    (part : History Nat Built → StageProof.Trace (Query Nat) Nat Built → Built → Hydration.Part (Query Nat) Nat)
    (on : ∀ h t k, (part h t k).comp.enable = (inner c).on k) :
    let s : Live Nat := ({ (site c).live with innerPart := part } : Live Nat).joined
    s.Sound ∧ FaithfulLive s := by
  refine ⟨Live.joined_sound (fun h q => ?_) (fun h => ?_) (fun _ _ => RunnerComposition.sortKeys_sorts), ?_⟩
  · show isOn q.inNetworkOnly (isCached q) q.pushToHomePostId.isSome scoredPosts.type = true
    generalize q.inNetworkOnly = a
    generalize isCached q = b
    generalize q.pushToHomePostId.isSome = c
    revert a b c
    decide +kernel
  · have o := works_obeyed_gives (inner c) false
    exact ⟨o.filterOn, o.scorerOn, o.selectorOn, o.sourceOn, fun _ _ => rfl, on h⟩
  · exact faithful_live (s := site c)
      ⟨(faithful c e).outer, (faithful c e).inner, (faithful c e).reads⟩ part

/-- With the edited text `Faithful` fails, so the theorems do not speak about it. -/
theorem edited_fails (c : Setting) (e : c.edited = true) : ¬ Faithful (site c).running := by
  intro t
  have m : ∃ k ∈ phoenix.query ++ phoenix.dependent, k.type = "BlockedUserIdsQueryHydrator" := by decide +kernel
  obtain ⟨k, hk, type⟩ := m
  have u := (t.inner []).effect (by decide +kernel) hk { blank with inNetworkOnly := true } { blank with inNetworkOnly := false }
  change NetworkProof.Example.update c k.type _ _ = _ at u
  rw [type, NetworkProof.Example.update, e] at u
  have := congrArg (·.inNetworkOnly) u
  cases this
end

end NetworkFlag
