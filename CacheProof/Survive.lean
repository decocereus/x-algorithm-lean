import CacheProof.Link

/-!
What a cached post still carries.

`entry_origin` leads from the posts of `hydrate` to one earlier request. `cached_answer` leads from the answer of a later one to the posts of
`hydrate`. Here both ends are runs of Phoenix, and the question is what a post has at the end: the user ids of
`FollowingRepliedUsersHydrator`, and `in_network`.
-/
namespace CacheProof
open StageProof (Trace sourceCall)
open WiringProof PathProof ServerProof HandlerProof RouteProof
open ForYou
open ForYou.SideEffects (Reach State ttlMs positive)
open RunnerProof (Cancelled disable)
open NetworkProof (cachedPosts KeyOf)
open ReplyProof (Pair Timeline Blank)
variable {X : Type}

/-- One run of Phoenix: the history before it, its query, its calls and what it dispatched. -/
structure Run (X : Type) where
  h : History X Built
  q : Query X
  t : Trace (Query X) X Built
  r : Delivery.Result (Query X) X

/-- The query began as `ScoredPostsQuery::new` makes it, and the run came to its end. -/
structure Run.Ended (s : Live X) (x : Run X) : Prop where
  new : x.q.hidden.hasCachedPosts = .bool false
  blank : Blank x.q
  dispatched : Dispatched s x.h x.q x.t x.r

def usesCache (q : Query X) : Bool := match q.hidden.hasCachedPosts with | .bool b => b | _ => false

/-- The side effect that writes, for this run. -/
def Cache.job (K : Cache X) (x : Run X) : Job X where
  out := K.writes x.h x.t x.r.query
  q := K.asked x.r.query
  selected := x.r.selected
  others := x.r.nonSelected
  cached := usesCache x.r.query
  prod := K.prod

/-- **Redis after some requests.** `runs t x`: the run `x` ended, and `t` is a moment before it sent its writes, such as the one when it read its lists. Which moment that is
is up to `runs`. Nothing else writes. -/
def Cache.Past (K : Cache X) (runs : Nat → Run X → Prop) (usable : Bytes → Bool) (S : State String Nat) : Prop :=
  Reach usable (fun t k b => ∃ x, runs t x ∧ (K.job x).Sets K.view k b) S

section
variable {K : Cache X} {s : Live X} {P : History X Built → Pair (Query X) X}

/-- **What is assumed of the runs**, beside `Cached`. -/
structure Setup (K : Cache X) (s : Live X) (P : History X Built → Pair (Query X) X) (runs : Nat → Run X → Prop) (key : KeyOf → String) : Prop where
  sound : s.Sound
  cached : Cached K s
  joined : Pair.InPhoenix P s
  fresh : Pair.Fresh P s
  ended : ∀ t x, runs t x → x.Ended s
  /-- `has_cached_posts` is a Boolean. -/
  typed : ∀ t x, runs t x → ∃ b, x.r.query.hidden.hasCachedPosts = .bool b
  /-- One function makes the key in every process, and keys for the critic are not keys for posts. -/
  writes_key : ∀ t x, runs t x → (K.writes x.h x.t x.r.query).key = key
  reads_key : ∀ h past q, (K.reads h past q).key = key
  apart : ∀ t x, runs t x → (K.asked x.r.query).critic = true → ∀ k, key k ≠ criticKey (key (NetworkProof.keyOf x.r.query))

variable {runs : Nat → Run X → Prop} {key : KeyOf → String}

/-- **From the later request to the earlier one.** `x` is a run that used the cache, and `S` is Redis when `x` asked. `φ` is any property of posts
that JSON and zstd keep, that `weighted_score = None` keeps, and that the components keep which run on `x`. Then there is one earlier run `y`:
its query has the same key, it did not use the cache, it is from production, its write landed less than 180 seconds before the read. Each post
that `x` answers with or leaves is one that `y` handed over with a positive weighted score, with the same `φ`. -/
theorem from_earlier (U : Setup K s P runs key) {usable : Bytes → Bool} {x : Run X} (ended : x.Ended s) (hit : x.r.query.hidden.hasCachedPosts = .bool true)
    {I : Type} {φ : X → I} (early : Early (s.inner x.h).on phoenix (s.innerPart x.h) φ x.r.query)
    (keep : Keeps (s.inner x.h).on phoenix (s.innerRun x.h).leaves φ x.r.query)
    (late : Late (s.inner x.h).on phoenix (s.innerRun x.h).leaves (s.innerPart x.h) φ x.r.query)
    (carries : ∀ t y past, runs t y → Carries φ (K.writes y.h y.t y.r.query) (K.reads x.h past x.q)) (unscored : ∀ c, φ (K.view.unscored c) = φ c)
    (redis : ∀ past, past <+: x.t → ∃ S, K.Past runs usable S ∧ Honest S (K.reads x.h past x.q)) :
    ∃ past S t y landed, past <+: x.t ∧ K.Past runs usable S ∧ Honest S (K.reads x.h past x.q) ∧ runs t y ∧ K.prod = true ∧
      y.r.query.hidden.hasCachedPosts = .bool false ∧ key (NetworkProof.keyOf y.r.query) = key (NetworkProof.keyOf x.q) ∧
      t ≤ landed ∧ landed ≤ S.now ∧ S.now < landed + ttlMs ∧
      ∀ c ∈ x.r.selected ++ x.r.nonSelected, ∃ o ∈ y.r.selected ++ y.r.nonSelected, φ o = φ c ∧ positive (K.view.score o) = true := by
  obtain ⟨past, f, a, b, -, e⟩ := cached_answer U.cached U.sound (fun h => (U.joined h).still) ended.dispatched ended.new hit early keep late
  obtain ⟨S, R, honest⟩ := redis past a
  have shared : Shared key (fun t j => ∃ y, runs t y ∧ j = K.job y) :=
    ⟨fun t j ⟨y, ry, e⟩ => e ▸ U.writes_key t y ry, fun t j ⟨y, ry, e⟩ on k => by
      subst e; exact (U.cached.key y.r.query).symm ▸ U.apart t y ry on k⟩
  have R' : Reach usable (fun t k b => ∃ j, (∃ y, runs t y ∧ j = K.job y) ∧ j.Sets K.view k b) S := by
    have : (fun t k b => ∃ j, (∃ y, runs t y ∧ j = K.job y) ∧ j.Sets K.view k b) = fun t k b => ∃ x, runs t x ∧ (K.job x).Sets K.view k b := by
      funext t k b
      exact propext ⟨fun ⟨_, ⟨y, r, e⟩, z⟩ => ⟨y, r, e ▸ z⟩, fun ⟨y, r, z⟩ => ⟨_, ⟨y, r, rfl⟩, z⟩⟩
    rw [this]; exact R
  obtain ⟨t, j, landed, ⟨y, ry, rfl⟩, p, fresh, ke, l1, l2, l3, -, posts⟩ := post_origin shared R' honest (U.reads_key _ _ _)
    (id := φ) (fun t j ⟨y, r, e⟩ => e ▸ carries t y past r) unscored b
  obtain ⟨w, hw⟩ := U.typed t y ry
  have fresh : y.r.query.hidden.hasCachedPosts = .bool false := by
    have : usesCache y.r.query = false := fresh
    unfold usesCache at this
    rw [hw] at this ⊢
    exact congrArg _ this
  refine ⟨past, S, t, y, landed, a, R, honest, ry, p, fresh, ?_, l1, l2, l3, fun c m => ?_⟩
  · rw [← U.cached.key, ← U.cached.key]; exact ke
  · obtain ⟨p, mp, ep⟩ := e c m
    obtain ⟨o, mo, eo, pos⟩ := posts p mp
    exact ⟨o, mo, eo.trans ep, pos⟩

/-! ## User ids of repliers -/

/-- The cell of the query that Phoenix used was empty when its sources began. -/
theorem started_empty (new : Pair.Fresh P s) {all : List X} {h : History X Built} {q : Query X} {t before ran mid : Trace (Query X) X Built}
    {rs : List (Option (List X))} {picked : List X} {r : Delivery.Result (Query X) X} (b : Blank q) (T : Went s all h q t before ran mid rs picked r) :
    (P h).start r.query = none := by
  obtain ⟨q₁, _, _, _, _, _, _, _, _, ⟨m, -, e1⟩, ⟨m', -, e2⟩, -⟩ := T
  refine new.start _ _ ?_
  rw [e2]
  refine ReplyProof.hydrate_blank (fun x mem => ?_) (e1 ▸ ReplyProof.hydrate_blank (fun x mem => ?_) b) <;>
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
    exact new.inner h _ c

/-- **What the other components of a fresh run do to the user ids**, for the run `y`: nothing. `sources` says that no source but the cache makes a post
with ids. No text of the release does (`checks/PostCache.py` looks where the field is named). -/
structure Plain (s : Live X) (P : History X Built → Pair (Query X) X) (y : Run X) : Prop where
  sources : ∀ (ks : List Built) past rs t, (∀ k ∈ ks, k ∈ phoenix.sources) → cachedPosts ∉ ks → (s.innerRun y.h).fetches.join (ks.map (sourceCall y.r.query)) past = .ok rs t →
    ∀ c ∈ rs.flatMap (·.getD []), (P y.h).shown c = []
  early : Early (s.inner y.h).on phoenix (s.innerPart y.h) (P y.h).shown y.r.query
  keep : Keeps (s.inner y.h).on phoenix (s.innerRun y.h).leaves (P y.h).shown y.r.query

/-- **The ids that a fresh request hands to the cache.** A post has any only if the hydrator was on in that request, and it is one that the selector picked. Each
of these ids is then the author of a reply that Thunder gave to the source in that request, as `ReplyContext.face_from_this_request` says. This holds for
the posts of the response and for those over its size limit. A post that the selector left has none. -/
theorem handed_ids {y : Run X} (d : s.Sound) (J : Pair.InPhoenix P s) (new : Pair.Fresh P s) (reads : NetworkProof.Reads (s.inner y.h)) (ended : y.Ended s)
    (miss : y.r.query.hidden.hasCachedPosts = .bool false) (L : Plain s P y) :
    ∃ rest over, y.r.nonSelected = rest ++ over ∧ (∀ c ∈ rest, (P y.h).shown c = []) ∧
      ∀ c ∈ y.r.selected ++ over, ∀ u ∈ (P y.h).shown c, (P y.h).reads y.r.query = true ∧
        u ∉ ((P y.h).asked y.r.query).excluded ∧ u ≠ ((P y.h).seen c).author ∧ ((P y.h).seen c).replyTo = none ∧
        ∃ past ps, past <+: y.t ∧ (P y.h).got past y.r.query = some ps ∧
          ∃ p ∈ ps, ∃ target, p.replyTo = some target ∧ ReplyProof.u64 target = ((P y.h).seen c).tweet ∧ ReplyProof.u64 p.author = u := by
  obtain ⟨before, ran, mid, rs, picked, rest, all, past, lost, sel, non, ⟨b, i, _, _, join⟩, _, T, back_⟩ := handed (J y.h).still (d.inner y.h) phoenix _ ended.dispatched
  have start := started_empty new ended.blank T
  have none_ : ∀ c ∈ picked ++ rest, (P y.h).shown c = [] := fun c m => by
    obtain ⟨g, mg, eg⟩ := back_ _ L.keep c m
    obtain ⟨u, mu, eu⟩ := back (early_keeps (d.inner y.h).partOn L.early past lost _) mg
    rw [← eg, ← eu]
    exact L.sources _ _ _ _ (fun k m => (List.mem_filter.mp m).1) (source_off reads miss) join u mu
  refine ⟨rest, all.drop phoenix.size, non, fun c m => none_ c (List.mem_append_right _ m), fun c m u mu => ?_⟩
  have m : c ∈ all := (List.mem_append.mp m).elim (fun m => List.mem_of_mem_take (sel ▸ m)) List.mem_of_mem_drop
  have J' : (P y.h).Joined (whole phoenix all) (s.inner y.h).on (s.innerRun y.h).leaves (s.innerRun y.h).fetches (s.innerPart y.h) :=
    let j := J y.h; ⟨j.faithful, j.still, j.thunder, j.asks, j.reader, j.others, j.filters⟩
  let pl := ReplyProof.phoenixPlaces
  obtain ⟨got, told⟩ := Pair.told (w := whole phoenix all) J' ⟨pl.thunder, pl.sources, pl.sources_eq, pl.thunder_is, pl.no_other, pl.before, pl.reader, pl.after, pl.post_eq,
    pl.reader_is, pl.others⟩ (d.inner y.h) T
  cases on_ : (P y.h).reads y.r.query with
  | false =>
    obtain ⟨c₀, m₀, -, e⟩ := ReplyContext.off_changes_nothing told on_ c m
    rw [e, none_ c₀ (List.mem_append_left _ m₀)] at mu
    cases mu
  | true =>
    obtain ⟨a, b, c', ps, _, hg, _, p, mp, tg, e1, e2, e3, _⟩ := (ReplyContext.face_from_this_request (J y.h).faithful told start on_ m).2.2 u mu
    refine ⟨rfl, a, b, c', ?_⟩
    have src := told.source
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, whole_, _⟩ := T
    split at src
    · rw [src.1] at hg; cases hg
    · obtain ⟨past, _, p2, p3, _⟩ := src
      exact ⟨past, ps, (p2.trans ⟨mid, rfl⟩).trans whole_, p3 ▸ hg, p, mp, tg, e1, e2, e3⟩
end

end CacheProof
