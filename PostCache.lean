import CacheProof.Order
import CacheProof.Changed
import CacheProof.Runs
import CacheProof.Short
import CacheProof.Default
import CacheProof.Level
import CacheProof.Fragment

/-!
# The posts that one request saves and a later one reads

`RedisPostCandidateCacheSideEffect` stores posts for 180 seconds, and `CachedPostsQueryHydrator` gives them to a later request. `ReplyContext.cached_requests` starts
with a cached post that somebody assumed. Here an earlier run of Phoenix writes it:

1. what the bodies of the writer, the reader and `InNetworkCandidateHydrator` do, from their texts and for all inputs;
2. when they run, from the texts of `enable`;
3. where the content of an entry comes from, when it is used, when it is gone, and what the order of the writes and the key decide;
4. what a cached request shows: which `following_replied_user_ids` and which `in_network` its posts have, and which earlier request put them there;
5. which visibility rules an old `in_network` picks;
6. pairs of requests that the kernel runs.

User ids come back only if `FollowingRepliedUsersHydrator` was on in the earlier request and is off in the later one. Its published default is off, so then none come
back (`usual_ids`). `in_network` comes back at the published defaults (`marker`).

Redis, serde_json, zstd, `cached_posts_key` and `is_prod` are not in the release. They are inputs here, and `notes/PostCache.md` lists what is assumed of them. These
are fields of an answer. Nothing here says what a client displays or what X runs.
-/
namespace PostCache
open CacheProof
open ForYou.SideEffects (Reach State ttlMs positive)
open NetworkProof (KeyOf)
variable {C : Type}

/-! ## 1. The bodies -/

/-- **What is stored.** `get_candidates_to_cache` takes the selected posts and then the others, and keeps those with a weighted score above 0. Those that are not only
for the carousel are sorted by score, and the first `MaxPostsToCache` stay. Then come up to `VideoCarouselExtraCandidates` that are only for the carousel. -/
theorem choice (V : View C) (o : Outside C) (q : Asked) (selected others : List C) :
    run (world V o) Src.toCache [q.val, cands selected, cands others] = .gave (cands (kept V o q selected others)) [] ∧
      (∀ c ∈ kept V o q selected others, c ∈ selected ++ others ∧ positive (V.score c) = true) ∧
      (kept V o q selected others).countP (!V.only ·) = min q.cap ((selected ++ others).countP fun c => positive (V.score c) && !V.only c) :=
  ⟨toCache_run (V := V) (o := o) rfl rfl rfl q selected others, fun _ m => ForYou.SideEffects.toCache_mem m, ForYou.SideEffects.toCache_count (writer V o q) _⟩

/-- **`side_effect`.** It sends one `SET` with the packed posts and 180 seconds. If they cannot be packed it sends nothing. With `EnableCachedCritic` a second command
for another key goes with it. What Redis says about the posts is the result. -/
theorem writer_body (V : View C) (o : Outside C) (q : Asked) (selected others : List C) :
    run (world V o) Src.write [self, input q selected others] = written V o q selected others := write_run V o q selected others

/-- **`hydrate`.** It asks for one key. If it gets bytes in time and can read them, the query gets the posts, and `has_cached_posts` if 500 or more are not only for the
carousel. No bytes give an empty query. Everything else is an error. -/
theorem reader_body (V : View C) (o : Outside C) (q : Asked) :
    run (world V o) Src.read [self, q.val] = .gave (foundV (found V o q)) (criticRead o q).1 := read_run V o q

/-- **`InNetworkCandidateHydrator`.** `in_network` is whether the viewer wrote the post or has the author in the list of followed accounts. `zs` pairs the candidates
with the answers. -/
theorem marker_body (V : View C) (o : Outside C) (q : Asked) (cs : List C) (zs : List (C × Bool)) :
    run (world V o) Src.mark [self, q.val, .list (cs.map .cand)] = .gave (.ok (.list (cs.map fun c => .bool (follows V q c)))) [] ∧
    left (world V o) Src.put [self, q.val, .list (zs.map fun z => .cand z.1), .list (zs.map fun z => .bool z.2)] "candidates" =
      some (.list ((zs.map fun z => V.mark z.1 z.2).map .cand)) := ⟨mark_run rfl q cs, put_run rfl _ _ zs⟩

/-! ## 2. When they run -/

/-- **The flag `has_cached_posts` decides.** With it `CachedPostsSource` is the only source, the entry is not written again and `in_network` is not computed again. Without
it that source is off and `in_network` is computed. Whether the entry is written then depends on `is_prod()`, which is not published. -/
theorem flag_decides :
    (∀ c ∈ RouteProof.wired, RouteProof.decided (RouteProof.knowing [(flagName, true)] []) c = some (RetrievalRoutes.isCache c)) ∧
    RouteProof.decided (RouteProof.knowing [(flagName, true)] []) Activation.Component.InNetworkCandidateHydrator = some false ∧
    RouteProof.decided (RouteProof.knowing [(flagName, false)] []) Activation.Component.InNetworkCandidateHydrator = some true ∧
    RouteProof.decided (RouteProof.knowing [(flagName, true)] []) Activation.Component.RedisPostCandidateCacheSideEffect = some false ∧
    RouteProof.decided (RouteProof.knowing [(flagName, false)] []) Activation.Component.RedisPostCandidateCacheSideEffect = none ∧
    RouteProof.decided (RouteProof.knowing [(flagName, false)] []) Activation.Component.CachedPostsSource = some false := ⟨cached_only, flag_conditions⟩

/-- **The reader is on at the published defaults.** `EnableCachedPosts` can turn it off, and `SkipCachedPostsOnExplicitRefresh` can for an explicit refresh. -/
theorem reader_on :
    RouteProof.decided (RouteProof.knowing [] [("EnableCachedPosts", false)] []) Activation.Component.CachedPostsQueryHydrator = some false ∧
    RouteProof.decided (RouteProof.knowing [] [("EnableCachedPosts", true), ("SkipCachedPostsOnExplicitRefresh", false)] []) Activation.Component.CachedPostsQueryHydrator = some true ∧
    RouteProof.decided (RouteProof.knowing [] [("EnableCachedPosts", true)] []) Activation.Component.CachedPostsQueryHydrator = none ∧
    Activation.published "EnableCachedPosts" = some (.ofBool true) ∧ Activation.published "SkipCachedPostsOnExplicitRefresh" = some (.ofBool false) := reader_conditions

/-- **One writer of the marker.** Of all published `update`, `merge` and `apply` functions only those of `InNetworkCandidateHydrator` write `in_network`, and it is not
among the hydrators after the selection. For the user ids see `ReplyContext.one_of_each`. -/
theorem one_marker :
    (HydrationProof.Published.updates ++ HydrationProof.Published.merges).filter (fun f => !Hydration.spares ["in_network"] (HydrationProof.Fields.updateWrites f)) =
      [HydrationProof.Published.inNetworkMerge] ∧
    (HydrationProof.Published.applies ++ HydrationProof.Published.otherApplies).filter (fun f => !Hydration.spares ["in_network"] (HydrationProof.Fields.applyWrites f)) =
      [HydrationProof.Published.inNetworkApply] ∧
    ∀ k ∈ WiringProof.phoenix.post, k.type ≠ "InNetworkCandidateHydrator" := CacheProof.one_marker

/-! ## 3. An entry -/

/-- **Where cached posts come from.** Redis went through any history of writes that landed late, landed in another order or were lost. If the text of `hydrate` gives
posts, then one earlier request `j` with the same key sent them. It was in production and did not use the cache. Its write landed less than 180 seconds before.
Each post is one that it handed over with a weighted score above 0, among the selected or the others. `id` is any property that JSON and zstd keep. -/
theorem origin {V : View C} {key : KeyOf → String} {ran : Nat → Job C → Prop} (shared : Shared key ran) {usable : Bytes → Bool}
    {S : State String Nat} (past : Reach usable (fun t k b => ∃ j, ran t j ∧ j.Sets V k b) S) {o : Outside C} (now : Honest S o) (same : o.key = key)
    {I : Type} {id : C → I} (carries : ∀ t j, ran t j → Carries id j.out o) (u : ∀ c, id (V.unscored c) = id c)
    {q : Asked} {f : Found C} (h : found V o q = .ok (some f)) :
    ∃ t j landed, ran t j ∧ j.prod = true ∧ j.cached = false ∧ key j.q.keyOf = key q.keyOf ∧ t ≤ landed ∧ landed ≤ S.now ∧ S.now < landed + ttlMs ∧
      f.posts.map id = (j.kept V).map id ∧ ∀ p ∈ f.posts, ∃ c ∈ j.selected ++ j.others, id c = id p ∧ positive (V.score c) = true :=
  post_origin shared past now same carries u h

/-- **When an entry is used.** `f` is what `hydrate` gives, with the posts that `j` stored (`origin`), and `f.use` is its `has_cached_posts`. With a limit `MaxPostsToCache` of
500 or more it is set exactly if `j` handed over at least 500 posts with a score above 0 that are not only for the carousel. With a smaller limit no entry is ever used. The
published default is 750. `only` says that JSON keeps `carousel_only`. -/
theorem used_iff {V : View C} {j : Job C} {I : Type} {id : C → I} (only : I → Bool) (eo : ∀ c, V.only c = only (id c)) {o : Outside C} {q : Asked} {f : Found C}
    (h : found V o q = .ok (some f)) (e : f.posts.map id = (j.kept V).map id) :
    (500 ≤ j.q.cap → (f.use = true ↔ 500 ≤ (j.selected ++ j.others).countP fun c => positive (V.score c) && !V.only c)) ∧ (j.q.cap < 500 → f.use = false) := by
  rw [found_use h]
  exact ⟨fun cap => use_iff cap only eo e, fun cap => small_cap cap only eo e⟩

/-- **180 seconds after the last write that landed nothing is left**, however often it was read. At 179,999 ms it is still there. -/
theorem expiry {V : View C} {usable : Bytes → Bool} {make : Nat → String → Bytes → Prop} {S T : State String Nat} (past : Reach usable make S) (same : T.log = S.log)
    (late : S.now + ttlMs ≤ T.now) {o : Outside C} (now : Honest T o) (q : Asked) (k : String) (b : Bytes) (landed : Nat) :
    (∀ f, found V o q ≠ .ok (some f)) ∧
    ForYou.SideEffects.get [(landed, ⟨k, 0, b⟩)] k (landed + 179999) = some (⟨k, 0, b⟩ : ForYou.SideEffects.Slot String Nat) ∧
    ForYou.SideEffects.get [(landed, (⟨k, 0, b⟩ : ForYou.SideEffects.Slot String Nat))] k (landed + 180000) = none :=
  ⟨expired past same late now q, last_moment k b landed⟩

/-- **180 seconds is not a limit for the age of the lists.** The clock starts when the write lands. If a request read its lists at 0 ms and its write lands `delay` ms later,
the entry is still there 179,999 ms after that. No text here limits `delay`. -/
theorem list_age {usable : Bytes → Bool} {make : Nat → String → Bytes → Prop} {k : String} {b : Bytes} (m : make 0 k b) (delay : Nat) :
    ∃ S : State String Nat, Reach usable make S ∧ S.now = delay + 179999 ∧ ForYou.SideEffects.get S.log k S.now = some ⟨k, 0, b⟩ := CacheProof.list_age m delay

/-- **Failures.** If Redis fails or needs 300 ms, or if the bytes cannot be read, `hydrate` gives an error and no posts. No entry gives no posts. And a write that
cannot be packed sends nothing, so an older entry stays. -/
theorem failures {V : View C} {o : Outside C} {q : Asked} {j : Job C} {e : String} :
    (o.reads [] (o.key q.keyOf) = .silent → ∃ e, found V o q = .error e) ∧ (∀ e, o.reads [] (o.key q.keyOf) = .failed e → found V o q = .error e) ∧
    (o.reads [] (o.key q.keyOf) = .gave [] → found V o q = .ok none) ∧
    (∀ b e, b ≠ [] → o.reads [] (o.key q.keyOf) = .gave b → o.unzip b = .error e → found V o q = .error e) ∧
    (∀ b json e, b ≠ [] → o.reads [] (o.key q.keyOf) = .gave b → o.unzip b = .ok json → o.decode json = .error e → found V o q = .error e) ∧
    (payload j.out (j.kept V) = .error e → run (world V j.out) Src.write [self, input j.q j.selected j.others] = .gave (.err (.str e)) []) :=
  let f := CacheProof.failures (V := V) (o := o) (q := q)
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2, unpacked_sends_nothing⟩

/-- **The older request can win.** Two requests with one key run at once and the write of the older one lands last. Then its bytes are read for 180 seconds from there. -/
theorem older_wins {usable : Bytes → Bool} {make : Nat → String → Bytes → Prop} {k : String} {old new : Bytes} (m : make 0 k old) (n : make 20 k new) :
    ∃ S : State String Nat, Reach usable make S ∧ S.now = 40 ∧ S.log = [(40, ⟨k, 0, old⟩), (30, ⟨k, 20, new⟩)] ∧
      ∀ now, now < 40 + ttlMs → ForYou.SideEffects.get S.log k now = some ⟨k, 0, old⟩ := CacheProof.older_wins m n

/-- **The reader cannot tell whose entry it is.** Two queries for which the function gives one key get the same posts. That function is not published, so it is not shown
that this cannot happen for two viewers. -/
theorem same_key {V : View C} {o : Outside C} {q r : Asked} (k : o.key q.keyOf = o.key r.keyOf) (c : q.critic = r.critic) (s : q.rescore = r.rescore) :
    found V o q = found V o r := CacheProof.same_key k c s

/-! ## 4. In the pipeline -/

section
open PathProof WiringProof ServerProof HandlerProof
open ReplyProof (Pair)
open RunnerProof (Cancelled)
open ForYou
open StageProof (sourceCall)
variable {X : Type} {K : Cache X} {s : Live X} {P : ServerProof.History X Built → Pair (Query X) X} {runs : Nat → Run X → Prop} {key : KeyOf → String}

/-- **Whose request put the ids there.** `x` is a run of Phoenix that used the cache, with `FollowingRepliedUsersHydrator` off. A post of its answer has the user id `u`.
Then an earlier run `y` with the same key did not use the cache and had the hydrator on, and its write landed less than 180 seconds before `x` asked. In `y` Thunder gave the source
a reply of `u` to this post, and by the lists of `y` the viewer had not blocked or muted `u`. `y` handed the post over with a weighted score above 0. -/
theorem ids (U : Setup K s P runs key) {usable : Bytes → Bool} {F : X → List (String × ReplyProof.Val)} (one : ∀ h, (P h).fields = F)
    (plain : ∀ t y, runs t y → Plain s P y) {x : Run X} (ended : x.Ended s) (hit : x.r.query.hidden.hasCachedPosts = .bool true) (off : (P x.h).reads x.r.query = false)
    (early : Early (s.inner x.h).on phoenix (s.innerPart x.h) (facesOf F) x.r.query) (keep : Keeps (s.inner x.h).on phoenix (s.innerRun x.h).leaves (facesOf F) x.r.query)
    (carries : ∀ t y past, runs t y → Carries (facesOf F) (K.writes y.h y.t y.r.query) (K.reads x.h past x.q)) (unscored : ∀ c, facesOf F (K.view.unscored c) = facesOf F c)
    (redis : ∀ past, past <+: x.t → ∃ S, K.Past runs usable S ∧ Honest S (K.reads x.h past x.q)) {c : X} (m : c ∈ x.r.selected) {u : Int} (mu : u ∈ (P x.h).shown c) :
    ∃ t y landed now, runs t y ∧ CameFrom K key x y t landed now ∧ (P y.h).reads y.r.query = true ∧
      u ∉ ((P y.h).asked y.r.query).excluded ∧ u ≠ ((P x.h).seen c).author ∧ ((P x.h).seen c).replyTo = none ∧
      (∃ o ∈ y.r.selected ++ y.r.nonSelected, facesOf F o = facesOf F c ∧ positive (K.view.score o) = true) ∧
      ∃ past ps, past <+: y.t ∧ (P y.h).got past y.r.query = some ps ∧
        ∃ p ∈ ps, ∃ target, p.replyTo = some target ∧ ReplyProof.u64 target = ((P x.h).seen c).tweet ∧ ReplyProof.u64 p.author = u :=
  ids_from U one plain ended hit off early keep carries unscored redis m mu

/-- **With the hydrator on, a cached request shows no ids**, whatever the entry has: it has no replies of its own. -/
theorem ids_cleared (d : s.Sound) (J : Pair.InPhoenix P s) (new : Pair.Fresh P s) {x : Run X} (ended : x.Ended s) (hit : ((P x.h).asked x.r.query).cached = true)
    (on : (P x.h).reads x.r.query = true) : ∀ c ∈ x.r.selected, (P x.h).shown c = [] := on_clears d J new ended hit on

/-- **At the published default no ids come back.** `never` says that the hydrator was off in all requests before. Its switch is off by default
(`ReplyContext.off_by_default`). -/
theorem usual_ids (U : Setup K s P runs key) {usable : Bytes → Bool} {F : X → List (String × ReplyProof.Val)} (one : ∀ h, (P h).fields = F)
    (plain : ∀ t y, runs t y → Plain s P y) (never : ∀ t y, runs t y → (P y.h).reads y.r.query = false)
    {x : Run X} (ended : x.Ended s) (hit : x.r.query.hidden.hasCachedPosts = .bool true) (agree : ((P x.h).asked x.r.query).cached = true)
    (early : Early (s.inner x.h).on phoenix (s.innerPart x.h) (facesOf F) x.r.query) (keep : Keeps (s.inner x.h).on phoenix (s.innerRun x.h).leaves (facesOf F) x.r.query)
    (carries : ∀ t y past, runs t y → Carries (facesOf F) (K.writes y.h y.t y.r.query) (K.reads x.h past x.q)) (unscored : ∀ c, facesOf F (K.view.unscored c) = facesOf F c)
    (redis : ∀ past, past <+: x.t → ∃ S, K.Past runs usable S ∧ Honest S (K.reads x.h past x.q)) : ∀ c ∈ x.r.selected, (P x.h).shown c = [] :=
  off_leaves_none U one plain never ended hit agree early keep carries unscored redis

/-- **Which ids a request hands to the cache.** Only the posts that its selector picked have any, in the answer or over its size limit. The posts that the selector left have none. -/
theorem ids_handed {y : Run X} (d : s.Sound) (J : Pair.InPhoenix P s) (new : Pair.Fresh P s) (reads : NetworkProof.Reads (s.inner y.h)) (ended : y.Ended s)
    (miss : y.r.query.hidden.hasCachedPosts = .bool false) (L : Plain s P y) :
    ∃ rest over, y.r.nonSelected = rest ++ over ∧ (∀ c ∈ rest, (P y.h).shown c = []) ∧ ∀ c ∈ y.r.selected ++ over, ∀ u ∈ (P y.h).shown c, (P y.h).reads y.r.query = true :=
  let ⟨rest, over, a, b, h⟩ := handed_ids d J new reads ended miss L
  ⟨rest, over, a, b, fun c m u mu => (h c m u mu).1⟩

/-- **Whose list `in_network` follows.** In a cached request each post has the `in_network` that the earlier request `y` gave it: whether the viewer of `y` wrote it or followed
its author, by the list that `y` had. `x` does not compute it again, so it can contradict the list of `x`. If the runtime had cancelled the task of the hydrator in `y`
(`lost`), it is what the source of `y` gave. This does not depend on a switch that is off by default. -/
theorem marker (U : Setup K s P runs key) {usable : Bytes → Bool} {I : Type} {net : X → Option Bool} {id : X → I} (marks : ∀ t y, runs t y → Marks K s net id y)
    {x : Run X} (ended : x.Ended s) (hit : x.r.query.hidden.hasCachedPosts = .bool true)
    (early : Early (s.inner x.h).on phoenix (s.innerPart x.h) (fun c => (id c, net c)) x.r.query)
    (keep : Keeps (s.inner x.h).on phoenix (s.innerRun x.h).leaves (fun c => (id c, net c)) x.r.query)
    (late : Late (s.inner x.h).on phoenix (s.innerRun x.h).leaves (s.innerPart x.h) (fun c => (id c, net c)) x.r.query)
    (carries : ∀ t y past, runs t y → Carries (fun c => (id c, net c)) (K.writes y.h y.t y.r.query) (K.reads x.h past x.q))
    (unscored : ∀ c, (id (K.view.unscored c), net (K.view.unscored c)) = (id c, net c))
    (redis : ∀ past, past <+: x.t → ∃ S, K.Past runs usable S ∧ Honest S (K.reads x.h past x.q)) :
    ∃ t y landed now, runs t y ∧ CameFrom K key x y t landed now ∧ ∃ past fetched, ∃ lost : Bool,
      (lost = true ↔ Cancelled ((s.innerRun y.h).sched past)
        ((phoenix.crew (s.innerQuery y.h) (s.innerPart y.h) (s.innerRun y.h).sched (s.innerRun y.h).dropped).team past) y.r.query seat) ∧
      (∃ rs, Within [] y.t ((s.innerRun y.h).fetches.join ((phoenix.sources.filter ((s.inner y.h).on · y.r.query)).map (sourceCall y.r.query))) rs ∧ fetched = rs.flatMap (·.getD [])) ∧
      ∀ c ∈ x.r.selected, ∃ o ∈ fetched, id o = id c ∧ net c = if lost then net o else some (follows K.view (K.asked y.r.query) o) :=
  mark_from U marks ended hit early keep late carries unscored redis
end

/-! ## 5. What an old marker decides -/

section
open TimelineProof (Cand homeAsks otherAsks asyncOf hydrateCtx selfV queryV home recommendations)
variable {X : Type}

/-- **An old `in_network` picks the visibility rules.** `VFCandidateHydrator` also runs in a request that uses the cache. Its text asks for the posts `homeAsks` at `TimelineHome` and for
`otherAsks` at the longer list `TimelineHomeRecommendations`. By `marker` a cached post `c` has the `in_network` that the list of an earlier request `q` gave to it. If the viewer
followed the author then, its text asks about `c` at `TimelineHome`, whatever the list says now. If not, it asks at the other level, and not at `TimelineHome` unless another post
has or reposts that id. Which posts only the longer list drops is in `TimelineRules`. -/
theorem old_level (W : TimelineProof.World) (strato rust : TimelineProof.Val) (u : Nat) (xai : Bool) (ps os : List (String × TimelineProof.Val)) {V : View C} {q : Asked} {o : C}
    {net : X → Option Bool} {row : X → Cand} (reads : ∀ c, (row c).inNetwork = net c) {cs : List X} {c : X} (m : c ∈ cs) (mark : net c = some (follows V q o)) :
    RouteProof.decided (RouteProof.knowing [(flagName, true)] []) Activation.Component.VFCandidateHydrator = some true ∧
    (∃ v, asyncOf (hydrateCtx W) TimelineProof.Src.hydrate [selfV strato rust, queryV u xai ps os, .list ((cs.map row).map Cand.enc)] =
      some (.fut v ((if homeAsks (cs.map row) = [] then [] else [TimelineProof.call (if xai then rust else strato) (homeAsks (cs.map row)) home u (W.viewer (queryV u xai ps os))]) ++
        if otherAsks (cs.map row) = [] then [] else [TimelineProof.call (if xai then rust else strato) (otherAsks (cs.map row)) recommendations u (W.viewer (queryV u xai ps os))]))) ∧
    (follows V q o = true → (row c).id ∈ homeAsks (cs.map row)) ∧
    (follows V q o = false → (row c).id ∈ otherAsks (cs.map row) ∧
      ((∀ d ∈ cs, (row d).retweeted ≠ some (row c).id ∧ ((row d).id = (row c).id → net d = net c)) → (row c).id ∉ homeAsks (cs.map row))) :=
  ⟨level_on, (TimelineRules.for_you_requests W strato rust u xai ps os (cs.map row)).1, level_of_mark reads m mark⟩
end

/-! ## 6. Pairs of requests that the kernel runs -/

section
open CacheProof.Example

/-- **Ids that an earlier request wrote come back.** This has a switch on that is off by default. The first request stores 500 posts, among them post 1 with the id 20 and post 38
with 21. In the later one the viewer has fewer than 1000 followers, so the hydrator is off and both ids are in the answer. It also says that the author of post 1 is followed, which was so
only in the first request. Redis is in a state that the first request can lead to, at any time until 180 seconds after the write. The assumptions of `ids` hold, so each id comes
from a reply in what Thunder gave to the first request. -/
theorem example_back : ∃ x y, Story {} (book 497 true) x y ∧ x.r.selected.map Item.seen = [(1, [20], some true), (2, [], some false), (38, [21], some false), (45, [], some false)] ∧
    Setup (cache (book 497 true)) (server {} (book 497 true)) (pair {}) (only y) Example.key ∧
    ∀ landed now, landed ≤ now → now < landed + ttlMs →
      ((cache (book 497 true)).Past (only y) (fun _ => true) (redisAt landed now (book 497 true)) ∧
        ∀ past, Honest (redisAt landed now (book 497 true)) ((cache (book 497 true)).reads x.h past x.q)) ∧
      ∀ p ∈ x.r.selected, ∀ u ∈ (pair {} x.h).shown p, (pair {} y.h).reads y.r.query = true ∧
        ∃ q ∈ network, ∃ target, q.replyTo = some target ∧ ReplyProof.u64 target = (p.post.tweet.toNat : Int) ∧ ReplyProof.u64 q.author = u := by
  obtain ⟨x, y, S, hit, shown⟩ := story written_first read_later
  have off : (pair {} x.h).reads x.r.query = false := by rw [(began S.later).1]; rfl
  exact ⟨x, y, S, shown, setup S, fun landed now l a => ⟨⟨past S _ l, honest S a⟩, fun p m u mu =>
    let r := ids_back S hit off l a m mu; ⟨r.1, r.2.2.2⟩⟩⟩

/-- **The same entry, with the hydrator on in the later request: no ids.** -/
theorem example_cleared : first { later := some 1000 } = first {} ∧
    later { later := some 1000 } (book 497 true) = some (true, [(1, [], some true), (2, [], some false), (38, [], some false), (45, [], some false)]) := ⟨first_same {} _, read_on⟩

/-- **The published defaults: no ids, but the old `in_network`.** The later request says that the author of post 1 is followed and the others are not. By its own list it is the other
way round. -/
theorem example_usual : first usual = some (false, viewer5, book 497 false) ∧
    later usual (book 497 false) = some (true, [(1, [], some true), (2, [], some false), (38, [], some false), (45, [], some false)]) := ⟨usual_first, usual_later⟩

/-- **The same viewer and posts at the published defaults of this path, other visibility rules.** With the cache, post 1 is asked for at `TimelineHome` and the others at `TimelineHomeRecommendations`.
If the same later request finds no entry it is the other way round, as the present list says. So it is with `shortUsual`, whose first request stored one post too few. The switch of the hydrator is
off in all of them. `rowOf` has the ids and `in_network` of the answer, and none of the posts quotes or reposts. -/
theorem example_level : first shortUsual = some (false, viewer5, book 496 false) ∧ ∃ cached fresh, later usual (book 497 false) = some (true, cached) ∧
    later usual [] = some (false, fresh) ∧ later shortUsual (book 496 false) = some (false, fresh) ∧
    (TimelineProof.homeAsks (cached.map rowOf), TimelineProof.otherAsks (cached.map rowOf)) = ([1], [2, 38, 45]) ∧
    (TimelineProof.homeAsks (fresh.map rowOf), TimelineProof.otherAsks (fresh.map rowOf)) = ([2, 38, 45], [1]) := ⟨short_usual_first, levels⟩

/-- **499 posts are not enough**, here with the switch on. The later request has the entry and asks all sources again. It has no ids, and `in_network` is by its own list. -/
theorem example_short : first { roots := 496 } = some (false, viewer5, book 496 true) ∧
    later { roots := 496 } (book 496 true) = some (false, [(1, [], some false), (2, [], some true), (38, [], some true), (45, [], some true)]) := ⟨short_first, short_later⟩

/-- **A weighted score of 0 is not enough.** Post 1 was selected and had an id, but it is not in the entry and not in the later answer. -/
theorem example_zero : first zero = some (false, viewer5, book 498 true [1]) ∧
    later zero (book 498 true [1]) = some (true, [(2, [], some false), (38, [21], some false), (45, [], some false)]) := ⟨zero_first, zero_later⟩

/-- **What is outside the reading of Rust has no value.** The parser gives no tree for two forms that `CacheProof.eval` would read wrongly: an `else` after an `if let`, and an `async`
block that changes a variable around it. The same functions without these forms have one. At a pattern that `bindPat` does not know, `match` is stuck and does not try the next arm. -/
theorem no_guess {W : World C} {v : Val C} {p g b r : Bridge.Rs} : (parseItem Fragment.elseText = none ∧ (parseItem Fragment.noElseText).isSome ∧
    parseItem Fragment.asyncText = none ∧ (parseItem Fragment.noAsyncText).isSome) ∧ (bindPat p v = none → arms W v (.cons (.arm p g b) r) = stuck) :=
  ⟨Fragment.not_read, Fragment.unknown_pattern⟩

/-- **The theorems depend on the texts.** `CacheProof.Edited` has nine texts with one change each. These are six of them, on a few posts: any score counts, only selected posts
are stored, the lowest scores come first, posts for the carousel count for the 500, the entry is kept for an hour, and followed authors do not count as in network. -/
theorem changed_texts :
    (Changed.stored Src.toCache 750 = some [4, 1, 6, 3] ∧ Changed.stored Edited.anyScore 750 = some [4, 1, 6, 2, 7, 3]) ∧
    (Changed.stored Src.toCache = some [4, 1, 3] ∧ Changed.stored Edited.pickedOnly = some [1, 3] ∧ Changed.stored Edited.lowest = some [6, 1, 3]) ∧
    (Changed.flag (Changed.answer Src.read 499) = some false ∧ Changed.flag (Changed.answer Edited.carouselToo 499) = some true) ∧
    (Changed.seconds Src.write = [180] ∧ Changed.seconds Edited.lateWrite = [3600]) ∧
    (Changed.marks Src.mark Src.put = some [some true, some false, some true] ∧ Changed.marks Edited.ownOnly Src.put = some [some false, some false, some true]) :=
  ⟨Changed.zero_matters, ⟨Changed.published, Changed.other_choice.1, Changed.other_choice.2.1⟩, ⟨Changed.other_count.1, Changed.other_count.2.2⟩, Changed.other_time,
    ⟨Changed.other_mark.1, Changed.other_mark.2.1⟩⟩
end

end PostCache
