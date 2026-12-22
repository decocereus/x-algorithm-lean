import NetworkProof.Path

/-!
The cache of selected posts and the flag.

`CachedPostsQueryHydrator` reads an entry and `RedisPostCandidateCacheSideEffect` writes one. Both ask
`redis_client::cached_posts_key` for the key. That function is not in the release. Its arguments are: they are evaluated here
from the two texts. What follows for the posts of an entry needs an assumption on the function, which is named below.
-/
namespace NetworkProof
open Bridge (Rs)
open ServerProof WiringProof RouteProof
variable {X K I : Type}

/-! ## The key -/

def parseExpr (s : String) : Option Rs :=
  match Bridge.lex (4 * Bridge.fuel) false s.toList with
  | none => none
  | some ts => match parse Bridge.fuel (.expr 1 false) ts with
    | .ok e [] => some e
    | _ => none

/-- The arguments of a call of `cached_posts_key`. -/
def keyArgs (env : Env X) (text : String) : Option (List (V X)) :=
  match parseExpr text with
  | some (.call (.var "redis_client::cached_posts_key") es) => all es
  | _ => none
where all : Rs → Option (List (V X))
  | .nil => some []
  | .cons e es => (value env e).bind fun v => (all es).map (v :: ·)
  | _ => none

/-- What the key depends on. -/
structure KeyOf where
  user : Nat
  topics : List Int
  flag : Bool
  noVideos : Bool
  deriving DecidableEq

def keyOf (q : Query X) : KeyOf := ⟨q.userId, q.topicIds, q.inNetworkOnly, q.excludeVideos⟩
theorem Same.key {a b : Query X} (x : Same a b) : keyOf a = keyOf b :=
  show keyOf (rest a) = keyOf (rest b) from congrArg keyOf (show rest a = rest b from x)
def KeyOf.args (k : KeyOf) : List (V X) := [enc k.user, enc k.topics, enc k.flag, enc k.noVideos]

set_option maxRecDepth 100000 in
/-- **Both texts pass the flag.** The hydrator passes the fields of the query it was given, the side effect those of the query of the
response, and they are the same four. -/
theorem key_texts (q : Query X) :
    keyArgs [("query", queryV q)] Src.readKey = some (keyOf q).args ∧
    let input : Env X := [("input", .struct "SideEffectInput" [("query", queryV q)])]
    ((parseExpr Src.writeUser).bind (value input)).bind (fun u => keyArgs (("user_id", u) :: input) Src.writeKey) = some (keyOf q).args := by
  refine ⟨?_, ?_⟩
  · computes
  · intro input; computes

/-- **One request reads and writes under one key.** Every query hydrator of Phoenix is given the query as it entered that stage,
and the side effect is given the query of the response. -/
theorem key_kept {s : PathProof.Site X} (t : Faithful s) (h : ServerProof.History X Built) (m : PathProof.Site.Moment X) (q : Query X) :
    keyOf (PathProof.Site.later s h q) = keyOf q ∧ keyOf (deep s h m q) = keyOf q :=
  ⟨(later_same t h q).key, (deep_same t h m q).key⟩

/-! ## What an entry holds

`key` stands for `cached_posts_key`, and `id` for what survives the round trip through JSON and zstd. -/

/-- **The caches that the release can make** if `ran W q` says that Phoenix ran with the components `W` and its sources read the query
`q`. An entry may vanish at any time. A request may write one if `has_cached_posts` is false for it: the side effect is off
otherwise (`RetrievalRoutes.cache_not_rewritten`). It writes posts that this request had fetched. Nobody else writes. -/
inductive Written (ran : Works (Query X) X → Query X → Prop) (key : KeyOf → K) (id : X → I) : (K → List X) → Prop
  | empty : Written ran key id fun _ => []
  | gone {c c'} (w : Written ran key id c) (fewer : ∀ k, c' k = c k ∨ c' k = []) : Written ran key id c'
  | write {c c'} (w : Written ran key id c) (W : Works (Query X) X) (q : Query X) (happened : ran W q)
      (fresh : q.hidden.hasCachedPosts = .bool false)
      (posts : ∀ p ∈ c' (key (keyOf q)), ∃ d ∈ Delivery.fetchAll (W.pipeline phoenix).sources q, id d = id p)
      (others : ∀ k, k ≠ key (keyOf q) → c' k = c k) : Written ran key id c'

/-- `ThunderSource` answered with this post in a request that ran, with the key `k`. It does not say when: `ran` has no order in time. -/
def FromThunder (ran : Works (Query X) X → Query X → Prop) (id : X → I) (k : KeyOf) (p : X) : Prop :=
  ∃ W q, ran W q ∧ keyOf q = k ∧ ∃ ps, W.source thunder q = some ps ∧ ∃ d ∈ ps, id d = id p

variable {ran : Works (Query X) X → Query X → Prop}

/-- **A flagged entry holds only posts of `ThunderSource`**, if no request without the flag can have its key. That is assumed: the function is not in
the release. Nothing more is asked of it, so the writing request may differ in the rest of `KeyOf`, if the key does not show that. -/
theorem entry_by_flag (reads : ∀ W q, ran W q → Reads W) {key : KeyOf → K} (tells : ∀ a b, key a = key b → a.flag = b.flag) {id : X → I} {c : K → List X}
    (w : Written ran key id c) {k : KeyOf} (on : k.flag = true) : ∀ p ∈ c (key k), ∃ k', key k' = key k ∧ k'.flag = true ∧ FromThunder ran id k' p := by
  induction w with
  | empty => intro p hp; cases hp
  | gone _ fewer ih =>
    intro p hp
    rcases fewer (key k) with e | e <;> rw [e] at hp
    · exact ih p hp
    · cases hp
  | write _ W q happened fresh posts others ih =>
    intro p hp
    by_cases same : key k = key (keyOf q)
    · rw [same] at hp
      have flagged : (keyOf q).flag = true := (tells _ _ same).symm.trans on
      obtain ⟨d, hd, e⟩ := posts p hp
      rw [flag_fetches (b := false) (reads W q happened) flagged fresh] at hd
      cases x : W.source (only false) q with
      | none => rw [x] at hd; cases hd
      | some ps => rw [x] at hd; exact ⟨keyOf q, same.symm, flagged, W, q, happened, rfl, ps, x, d, hd, e⟩
    · rw [others _ same] at hp; exact ih p hp

/-- The same if two requests share a key only when all four values agree. Then the writing request was one of the same viewer, topics and video setting. -/
theorem flagged_entry (reads : ∀ W q, ran W q → Reads W) {key : KeyOf → K} (tells : ∀ a b, key a = key b → a = b) {id : X → I} {c : K → List X}
    (w : Written ran key id c) {k : KeyOf} (on : k.flag = true) : ∀ p ∈ c (key k), FromThunder ran id k p := fun p hp =>
  let ⟨_, same, _, from_⟩ := entry_by_flag reads (fun a b e => congrArg KeyOf.flag (tells a b e)) w on p hp
  tells _ _ same ▸ from_

/-- **Then both routes of a flagged request end at `ThunderSource`**, if `CachedPostsSource` answers with posts of the entry. -/
theorem posts_by_flag (reads : ∀ W q, ran W q → Reads W) {key : KeyOf → K} (tells : ∀ a b, key a = key b → a.flag = b.flag) {id : X → I} {c : K → List X}
    (w : Written ran key id c) {W : Works (Query X) X} {q : Query X} (now : ran W q) (on : q.inNetworkOnly = true)
    (cached : ∀ ps, W.source cachedPosts q = some ps → ∀ p ∈ ps, ∃ d ∈ c (key (keyOf q)), id d = id p) :
    ∀ p ∈ Delivery.fetchAll (W.pipeline phoenix).sources q, ∃ k, key k = key (keyOf q) ∧ k.flag = true ∧ FromThunder ran id k p := by
  intro p hp
  obtain ⟨k, which, ps, e, hp⟩ := flag_origin (reads W q now) on hp
  rcases which with rfl | rfl
  · exact ⟨_, rfl, on, W, q, now, rfl, ps, e, p, hp, rfl⟩
  · obtain ⟨d, hd, same⟩ := cached ps e p hp
    obtain ⟨k, sk, fk, W', q', r, kq, ps', e', d', hd', same'⟩ := entry_by_flag reads tells w (k := keyOf q) on d hd
    exact ⟨k, sk, fk, W', q', r, kq, ps', e', d', hd', same'.trans same⟩

/-- The same if the key shows all four values. -/
theorem flagged_posts (reads : ∀ W q, ran W q → Reads W) {key : KeyOf → K} (tells : ∀ a b, key a = key b → a = b) {id : X → I} {c : K → List X}
    (w : Written ran key id c) {W : Works (Query X) X} {q : Query X} (now : ran W q) (on : q.inNetworkOnly = true)
    (cached : ∀ ps, W.source cachedPosts q = some ps → ∀ p ∈ ps, ∃ d ∈ c (key (keyOf q)), id d = id p) :
    ∀ p ∈ Delivery.fetchAll (W.pipeline phoenix).sources q, FromThunder ran id (keyOf q) p := fun p hp =>
  let ⟨_, same, _, from_⟩ := posts_by_flag reads (fun a b e => congrArg KeyOf.flag (tells a b e)) w now on cached p hp
  tells _ _ same ▸ from_

/-- **The assumption on the key is needed.** If the key does not show the flag, one request without the flag is enough: what any source
found for it is then in the entry that a request with the flag reads. -/
theorem key_must_tell {key : KeyOf → K} (blind : ∀ k : KeyOf, key { k with flag := true } = key { k with flag := false }) (id : X → I)
    {W : Works (Query X) X} {q : Query X} (happened : ran W q) (off : q.inNetworkOnly = false) (fresh : q.hidden.hasCachedPosts = .bool false) {p : X}
    (hp : p ∈ Delivery.fetchAll (W.pipeline phoenix).sources q) :
    ∃ c, Written ran key id c ∧ p ∈ c (key (keyOf { q with inNetworkOnly := true })) := by
  classical
  refine ⟨fun k => if k = key (keyOf q) then [p] else [], .write .empty W q happened fresh (fun x hx => ?_) (fun k ne => ite_eq_right ne), ?_⟩
  · rw [ite_eq_left rfl] at hx
    exact ⟨p, hp, by rw [List.mem_singleton.mp hx]⟩
  · have : key (keyOf { q with inNetworkOnly := true }) = key (keyOf q) := by
      have := blind (keyOf q)
      simpa [keyOf, off] using this
    rw [this]
    show p ∈ if key (keyOf q) = key (keyOf q) then [p] else []
    rw [ite_eq_left rfl]
    exact List.mem_singleton.mpr rfl

end NetworkProof
