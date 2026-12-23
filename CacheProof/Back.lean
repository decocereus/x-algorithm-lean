import CacheProof.Network

/-!
What comes back: the user ids and `in_network` on a post of a cached request, traced to the request that put them there.
-/
namespace CacheProof
open StageProof (Trace sourceCall)
open WiringProof PathProof ServerProof HandlerProof RouteProof
open ForYou
open ForYou.SideEffects (ttlMs positive)
open RunnerProof (Cancelled)
open NetworkProof (cachedPosts KeyOf)
open ReplyProof (Pair)
variable {X : Type} {K : Cache X} {s : Live X} {P : History X Built → Pair (Query X) X} {runs : Nat → Run X → Prop} {key : KeyOf → String}

/-- What `ReplyContext` follows of a post: its user ids, and its id, author and parent. All requests read them in the same way, by `F`. -/
def facesOf (F : X → List (String × ReplyProof.Val)) (c : X) : List Int × ReplyProof.Seen := (ReplyProof.shownIn (F c), ReplyProof.seenIn (F c))

theorem facesOf_eq {F : X → List (String × ReplyProof.Val)} {p : Pair (Query X) X} (e : p.fields = F) (c : X) : facesOf F c = (p.shown c, p.seen c) := by
  subst e; rfl

/-- With `FollowingRepliedUsersHydrator` off, no late component touches these. -/
theorem late_off {h : History X Built} {q : Query X} (J : (P h).Joined phoenix (s.inner h).on (s.innerRun h).leaves (s.innerRun h).fetches (s.innerPart h))
    (d : s.Sound) {F : X → List (String × ReplyProof.Val)} (e : (P h).fields = F) (off : (P h).reads q = false) :
    Late (s.inner h).on phoenix (s.innerRun h).leaves (s.innerPart h) (facesOf F) q where
  hydrators past k m on_ cs o := by
    have n : k.type ≠ "FollowingRepliedUsersHydrator" := fun t => by
      have a := congrFun ((d.inner h).partOn past k) q
      rw [J.reader past k t, on_] at a
      have b := (P h).reader_on past q
      rw [off] at b
      exact Bool.false_ne_true (b.symm.trans a)
    rw [show facesOf F = fun c => ((P h).shown c, (P h).seen c) from funext (facesOf_eq e)]
    exact J.others past k m n q cs o
  filters := J.filters

/-- **When the hydrator is on, a cached request shows no ids**, whatever the entry has. -/
theorem on_clears (d : s.Sound) (J : Pair.InPhoenix P s) (new : Pair.Fresh P s) {x : Run X} (ended : x.Ended s) (hit : ((P x.h).asked x.r.query).cached = true)
    (on : (P x.h).reads x.r.query = true) : ∀ c ∈ x.r.selected, (P x.h).shown c = [] := by
  obtain ⟨before, ran, mid, rs, picked, rest, all, past, lost, sel, _, _, _, T, _⟩ := handed (J x.h).still (d.inner x.h) phoenix _ ended.dispatched
  have start := started_empty new ended.blank T
  have J' : (P x.h).Joined (whole phoenix all) (s.inner x.h).on (s.innerRun x.h).leaves (s.innerRun x.h).fetches (s.innerPart x.h) :=
    let j := J x.h; ⟨j.faithful, j.still, j.thunder, j.asks, j.reader, j.others, j.filters⟩
  let pl := ReplyProof.phoenixPlaces
  obtain ⟨got, told⟩ := Pair.told (w := whole phoenix all) J' ⟨pl.thunder, pl.sources, pl.sources_eq, pl.thunder_is, pl.no_other, pl.before, pl.reader, pl.after, pl.post_eq,
    pl.reader_is, pl.others⟩ (d.inner x.h) T
  have src := told.source
  change if ((P x.h).asked x.r.query).cached = true then _ else _ at src
  rw [ite_eq_left hit] at src
  obtain ⟨rfl, _⟩ := src
  exact fun c m => ReplyContext.no_faces_without_posts told start on c (List.mem_of_mem_take (sel ▸ m))

/-- **The request that an id comes from.** `y` is an earlier run and `t` the moment that `runs` gives it, `landed` when its write landed and `now` when `x`
asked. `now` is less than 180 seconds after `landed`. How long after `t` it is has no limit. -/
structure CameFrom (K : Cache X) (key : KeyOf → String) (x y : Run X) (t landed now : Nat) : Prop where
  prod : K.prod = true
  fresh : y.r.query.hidden.hasCachedPosts = .bool false
  key : key (NetworkProof.keyOf y.r.query) = key (NetworkProof.keyOf x.q)
  order : t ≤ landed ∧ landed ≤ now
  alive : now < landed + ttlMs

/-- **Where the ids on a post of a cached request come from.** `x` used the cache and did not run the hydrator. `c` is one of its posts and `u` a user id on it. Then
an earlier request `y` had the hydrator on, and Thunder gave it a reply of `u` to this post. `u` was not blocked or muted by the viewer of `y`, by the lists that `y`
had. `y` handed the post over with a positive weighted score, in its response or over its limit. -/
theorem ids_from (U : Setup K s P runs key) {usable : Bytes → Bool} {F : X → List (String × ReplyProof.Val)} (one : ∀ h, (P h).fields = F)
    (plain : ∀ t y, runs t y → Plain s P y) {x : Run X} (ended : x.Ended s) (hit : x.r.query.hidden.hasCachedPosts = .bool true) (off : (P x.h).reads x.r.query = false)
    (early : Early (s.inner x.h).on phoenix (s.innerPart x.h) (facesOf F) x.r.query) (keep : Keeps (s.inner x.h).on phoenix (s.innerRun x.h).leaves (facesOf F) x.r.query)
    (carries : ∀ t y past, runs t y → Carries (facesOf F) (K.writes y.h y.t y.r.query) (K.reads x.h past x.q)) (unscored : ∀ c, facesOf F (K.view.unscored c) = facesOf F c)
    (redis : ∀ past, past <+: x.t → ∃ S, K.Past runs usable S ∧ Honest S (K.reads x.h past x.q)) {c : X} (m : c ∈ x.r.selected) {u : Int} (mu : u ∈ (P x.h).shown c) :
    ∃ t y landed now, runs t y ∧ CameFrom K key x y t landed now ∧ (P y.h).reads y.r.query = true ∧
      u ∉ ((P y.h).asked y.r.query).excluded ∧ u ≠ ((P x.h).seen c).author ∧ ((P x.h).seen c).replyTo = none ∧
      (∃ o ∈ y.r.selected ++ y.r.nonSelected, facesOf F o = facesOf F c ∧ positive (K.view.score o) = true) ∧
      ∃ past ps, past <+: y.t ∧ (P y.h).got past y.r.query = some ps ∧
        ∃ p ∈ ps, ∃ target, p.replyTo = some target ∧ ReplyProof.u64 target = ((P x.h).seen c).tweet ∧ ReplyProof.u64 p.author = u := by
  obtain ⟨past, S, t, y, landed, _, _, _, ry, prod, fresh, k, l1, l2, l3, posts⟩ :=
    from_earlier U ended hit early keep (late_off (U.joined x.h) U.sound (one _) off) carries unscored redis
  obtain ⟨o, mo, eo, pos⟩ := posts c (List.mem_append_left _ m)
  have eo' := eo
  rw [facesOf_eq (one y.h), facesOf_eq (one x.h)] at eo'
  injection eo' with e1 e2
  obtain ⟨rest, over, non, none_, ids⟩ := handed_ids U.sound U.joined U.fresh (U.cached.faithful.reads y.h) (U.ended t y ry) fresh (plain t y ry)
  have mo' : o ∈ y.r.selected ++ over := by
    rcases List.mem_append.mp mo with m | m
    · exact List.mem_append_left _ m
    · rw [non] at m
      rcases List.mem_append.mp m with m | m
      · rw [← e1, none_ o m] at mu; cases mu
      · exact List.mem_append_right _ m
  obtain ⟨a, b, c', d, e⟩ := ids o mo' u (e1 ▸ mu)
  rw [e2] at c' d e
  exact ⟨t, y, landed, S.now, ry, ⟨prod, fresh, k, ⟨l1, l2⟩, l3⟩, a, b, c', d, ⟨o, mo, eo, pos⟩, e⟩

/-- **`in_network` of a cached request.** It is the one that the earlier request `y` handed over: whether the viewer of `y` wrote the post or followed its author, by the list
that `y` had. `x` does not compute it again, so it can disagree with the list of `x`. The author is the one that the source of `y` gave. -/
theorem mark_from (U : Setup K s P runs key) {usable : Bytes → Bool} {I : Type} {net : X → Option Bool} {id : X → I} (marks : ∀ t y, runs t y → Marks K s net id y)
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
      ∀ c ∈ x.r.selected, ∃ o ∈ fetched, id o = id c ∧ net c = if lost then net o else some (follows K.view (K.asked y.r.query) o) := by
  obtain ⟨past, S, t, y, landed, _, _, _, ry, prod, fresh, k, l1, l2, l3, posts⟩ := from_earlier U ended hit early keep late carries unscored redis
  obtain ⟨past', fetched, lost, a, b, all⟩ := handed_mark U.sound (fun h => (U.joined h).still) (U.cached.faithful.reads y.h) (U.ended t y ry) fresh (marks t y ry)
  refine ⟨t, y, landed, S.now, ry, ⟨prod, fresh, k, ⟨l1, l2⟩, l3⟩, past', fetched, lost, a, b, fun c m => ?_⟩
  obtain ⟨o, mo, eo, _⟩ := posts c (List.mem_append_left _ m)
  injection eo with e1 e2
  obtain ⟨p, mp, e3, e4⟩ := all o mo
  exact ⟨p, mp, e3.trans e1, e2 ▸ e4⟩

/-- **With the published switches no id comes back.** `FollowingRepliedUsersHydrator` was off in every request before. Whether it is on now does not matter. -/
theorem off_leaves_none (U : Setup K s P runs key) {usable : Bytes → Bool} {F : X → List (String × ReplyProof.Val)} (one : ∀ h, (P h).fields = F)
    (plain : ∀ t y, runs t y → Plain s P y) (never : ∀ t y, runs t y → (P y.h).reads y.r.query = false)
    {x : Run X} (ended : x.Ended s) (hit : x.r.query.hidden.hasCachedPosts = .bool true) (agree : ((P x.h).asked x.r.query).cached = true)
    (early : Early (s.inner x.h).on phoenix (s.innerPart x.h) (facesOf F) x.r.query) (keep : Keeps (s.inner x.h).on phoenix (s.innerRun x.h).leaves (facesOf F) x.r.query)
    (carries : ∀ t y past, runs t y → Carries (facesOf F) (K.writes y.h y.t y.r.query) (K.reads x.h past x.q)) (unscored : ∀ c, facesOf F (K.view.unscored c) = facesOf F c)
    (redis : ∀ past, past <+: x.t → ∃ S, K.Past runs usable S ∧ Honest S (K.reads x.h past x.q)) : ∀ c ∈ x.r.selected, (P x.h).shown c = [] := by
  intro c m
  cases on : (P x.h).reads x.r.query with
  | true => exact on_clears U.sound U.joined U.fresh ended agree on c m
  | false =>
    refine List.eq_nil_iff_forall_not_mem.mpr fun u mu => ?_
    obtain ⟨t, y, _, _, ry, _, on', _⟩ := ids_from U one plain ended hit on early keep carries unscored redis m mu
    rw [never t y ry] at on'
    cases on'

end CacheProof
