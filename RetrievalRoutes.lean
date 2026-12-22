import RouteProof.Wiring
import RunnerComposition

/-!
# Cached posts and fresh retrieval never run in the same request

`PhoenixCandidatePipeline` has ten sources. `CachedPostsSource` returns the posts that were scored for an earlier
request. The other nine retrieve posts for this one. This file proves that a request starts either the first or some
of the others, never both, on the path that is wired:

* the ten sources and their order are read from the text that builds the pipeline (`RouteProof.wired`);
* each `enable` is the exact text, evaluated on the query that `fetch_candidates` was given;
* `fetch_candidates`, the query stages before it and `execute_stages` run from their text, as in
  `RunnerComposition.lean`.

Nothing is assumed about switches, overrides, deciders, the clock, the cache or the services.

* `routes_split`: on one query, `CachedPostsSource` is on exactly if none of the other nine is.
* `routes_never_mixed`: the runner never hands `join_all` anything else, in any request, also one that panics.
* `started_once`: a request starts sources at most once, so no failure leads from one route to the other.
* `request_route`: which route a finished request took, and that its candidates came from there.
* `cache_decides`: when the query stage chooses the cache. Every failure of the cache gives fresh retrieval.
* `request_cache`: the same for a whole request: what the cache answered decides which sources are started.

`notes/RetrievalRoutes.md` says what is assumed and what is not covered.
-/
namespace RetrievalRoutes
open Activation RouteProof
open StageProof StageRunner RunnerProof RunnerComposition
variable {Q C K : Type}

/-! ## One query -/

/-- The field that decides the route. -/
abbrev flag : String := "has_cached_posts"

def isCache (c : Component) : Bool := c.name == "CachedPostsSource"

/-- The sources that retrieve posts for this request. -/
def fresh : List Component := wired.filter (!isCache ·)

/-- The kernel evaluates all ten texts with only the flag known. -/
theorem decided_cached : ∀ c ∈ wired, decided (knowing [(flag, true)] []) c = some (isCache c) := by decide +kernel

theorem decided_fresh : ∀ c ∈ wired, (isCache c = true → decided (knowing [(flag, false)] []) c = some false) ∧
    (c = .ThunderSource → decided (knowing [(flag, false)] []) c = some true) := by decide +kernel

theorem fresh_names : wired.filter isCache = [.CachedPostsSource] ∧ fresh.length = 9 ∧ .ThunderSource ∈ fresh ∧
    .CachedPostsSource ∉ fresh := by decide +kernel

theorem knows_flag {s : Store} {b : Bool} (h : s.field flag = .ofBool b) (other : List Nat → V) :
    s.Has other (knowing [(flag, b)] []) :=
  has_knowing (by simpa using h) (by simp) (by simp)

/-- With cached posts, `CachedPostsSource` is on and the other nine are off. -/
theorem on_cached {s : Store} (h : s.field flag = .ofBool true) (other : List Nat → V) :
    ∀ c ∈ wired, s.enabled other c = some (isCache c) :=
  fun c m => decided_sound (decided_cached c m) (knows_flag h other)

/-- Without, `CachedPostsSource` is off and `ThunderSource` is on. -/
theorem on_fresh {s : Store} (h : s.field flag = .ofBool false) (other : List Nat → V) :
    s.enabled other .CachedPostsSource = some false ∧ s.enabled other .ThunderSource = some true :=
  ⟨decided_sound ((decided_fresh _ (by decide +kernel)).1 (by decide +kernel)) (knows_flag h other),
   decided_sound ((decided_fresh _ (by decide +kernel)).2 rfl) (knows_flag h other)⟩

/-- **Mutual exclusion on one query.** `other` may answer differently for each source. Exactly one of the two routes
is open: `CachedPostsSource` is on if and only if all nine others are off. -/
theorem routes_split {s : Store} {b : Bool} (h : s.field flag = .ofBool b) (other : Component → List Nat → V) :
    s.enabled (other .CachedPostsSource) .CachedPostsSource = some b ∧
    ((∃ c ∈ fresh, s.enabled (other c) c = some true) ↔ b = false) := by
  cases b
  · exact ⟨(on_fresh h _).1, fun _ => rfl, fun _ => ⟨_, fresh_names.2.2.1, (on_fresh h _).2⟩⟩
  · refine ⟨on_cached h _ _ (by decide +kernel), fun ⟨c, m, e⟩ => ?_, fun e => by cases e⟩
    obtain ⟨m, n⟩ := List.mem_filter.mp m
    rw [on_cached h _ c m] at e
    simp_all

/-! ## Asking a list of sources -/

/-- `on` is what is left of `as` if each member was asked once and `P` holds for its answer. -/
inductive Kept {α : Type} (P : α → Bool → Prop) : List α → List α → Prop
  | nil : Kept P [] []
  | cons {a : α} {b : Bool} {as on : List α} (p : P a b) (r : Kept P as on) : Kept P (a :: as) (if b then a :: on else on)

/-- If the answers are fixed, `on` is a filter. -/
theorem Kept.filter {α : Type} {P : α → Bool → Prop} {f : α → Bool} {as on : List α} (k : Kept P as on)
    (h : ∀ a ∈ as, ∀ b, P a b → b = f a) : on = as.filter f := by
  induction k with
  | nil => rfl
  | @cons a b as on p r ih =>
    rw [h a (.head _) b p, ih fun x m => h x (.tail _ m)]
    cases e : f a <;> simp [e]

theorem Kept.sublist {α : Type} {P : α → Bool → Prop} {as on : List α} (k : Kept P as on) : on.Sublist as := by
  induction k with
  | nil => exact .slnil
  | @cons a b as on p r ih => cases b <;> simp [ih]

theorem Kept.mem {α : Type} {P : α → Bool → Prop} {as on : List α} (k : Kept P as on) {a : α} (m : a ∈ on) : P a true := by
  induction k with
  | nil => cases m
  | @cons x b as on p r ih =>
    cases b
    · exact ih m
    · rcases List.mem_cons.mp m with rfl | m
      · exact p
      · exact ih m

theorem Kept.keeps {α : Type} {P : α → Bool → Prop} {as on : List α} (k : Kept P as on) {a : α} (m : a ∈ as)
    (h : ∀ b, P a b → b = true) : a ∈ on := by
  induction k with
  | nil => cases m
  | @cons x b as on p r ih =>
    rcases List.mem_cons.mp m with rfl | m
    · rw [h b p]; exact .head _
    · cases b
      · exact ih m
      · exact .tail _ (ih m)

/-- A sequence that came back: its first step did, and then the rest. -/
theorem bind_ok {α β : Type} {m : M Q C K α} {f : α → M Q C K β} {h t : Trace Q C K} {b : β}
    (x : (m >>= f) h = .ok b t) : ∃ a t₁ t₂, m h = .ok a t₁ ∧ f a (h ++ t₁) = .ok b t₂ ∧ t = t₁ ++ t₂ := by
  rw [bind_def, M.bind] at x
  cases e : m h with
  | ok a t₁ =>
    simp only [e] at x
    cases d : f a (h ++ t₁) with
    | ok b' t₂ => rw [d] at x; injection x with x y; subst x; exact ⟨a, t₁, t₂, rfl, d, y.symm⟩
    | _ => rw [d] at x; cases x
  | _ => rw [e] at x; cases x

theorem call_ok {α : Type} {e : Event Q C K} {m : M Q C K α} {h t : Trace Q C K} {a : α} (x : call e m h = .ok a t) :
    ∃ t', m (h ++ [e]) = .ok a t' ∧ t = e :: t' := by
  rw [call] at x
  cases d : m (h ++ [e]) with
  | ok b t' => rw [d] at x; injection x with x y; subst x; exact ⟨t', rfl, y.symm⟩
  | _ => rw [d] at x; cases x

theorem keep_kept {α : Type} (mk : α → K) (f : K → M Q C K Bool) (P : α → Bool → Prop) :
    ∀ (as : List α) (h t : Trace Q C K) (ks : List K), (∀ a ∈ as, ∀ h b t, f (mk a) h = .ok b t → P a b) →
      keep f (as.map mk) h = .ok ks t → ∃ on, Kept P as on ∧ ks = on.map mk
  | [], h, t, ks, _, x => by injection x with x _; exact ⟨[], .nil, x.symm⟩
  | a :: as, h, t, ks, p, x => by
    simp only [List.map_cons, keep] at x
    obtain ⟨b, _, _, y, x, -⟩ := bind_ok x
    obtain ⟨r, _, _, z, x, -⟩ := bind_ok x
    obtain ⟨on, k, rfl⟩ := keep_kept mk f P as _ _ r (fun a m => p a (.tail _ m)) z
    injection x with x _
    refine ⟨_, .cons (p a (.head _) _ _ _ y) k, ?_⟩
    cases b <;> simp_all

/-! ## The stage -/

/-- How the texts read a query of type `Q`. `cached` is the field `has_cached_posts`. `rest` answers all that is not
a field or a switch of the query. It may depend on the source, the query and the calls made before. -/
structure Reader (Q C K : Type) where
  cached : Q → Bool
  store : Q → Store
  flag : ∀ q, (store q).field flag = .ofBool (cached q)
  rest : Component → Q → Trace Q C K → List Nat → V

/-- What the text of `c.enable` returns on `q`, if it is asked after the calls `h`. -/
def Reader.enabled (R : Reader Q C K) (c : Component) (q : Q) (h : Trace Q C K) : Option Bool :=
  (R.store q).enabled (R.rest c q h) c

/-- `F` has the wired sources, and when `enable` of one comes back, its answer is that of the text on the query that it
was given. `mk` gives the component that stands for a source. An `enable` that panics is allowed. -/
structure Wired (F : Fetches Q C K) (R : Reader Q C K) (mk : Component → K) : Prop where
  sources : ∀ h ks t, F.sources h = .ok ks t → ks = wired.map mk
  enable : ∀ c ∈ wired, ∀ q h b t, F.sourceOn (mk c) q h = .ok b t → R.enabled c q h = some b

/-- The sources `on` belong to one route: the cache alone, or `ThunderSource` with others of the nine. -/
def Route (R : Reader Q C K) (q : Q) (on : List Component) : Prop :=
  (R.cached q = true ∧ on = [.CachedPostsSource]) ∨
  (R.cached q = false ∧ .ThunderSource ∈ on ∧ on.Sublist fresh ∧ ∀ c ∈ on, ∃ h, R.enabled c q h = some true)

theorem Route.exclusive {R : Reader Q C K} {q : Q} {on : List Component} (r : Route R q on) :
    ¬ (.CachedPostsSource ∈ on ∧ ∃ c ∈ fresh, c ∈ on) := by
  rintro ⟨a, c, m, n⟩
  rcases r with ⟨-, rfl⟩ | ⟨-, -, s, -⟩
  · rw [List.mem_singleton] at n; exact fresh_names.2.2.2 (n ▸ m)
  · exact fresh_names.2.2.2 (s.subset a)

theorem kept_route {R : Reader Q C K} {q : Q} {on : List Component}
    (k : Kept (fun c b => ∃ h, R.enabled c q h = some b) wired on) : Route R q on := by
  cases b : R.cached q with
  | true =>
    refine .inl ⟨b, ?_⟩
    rw [← fresh_names.1]
    refine k.filter fun c m x ⟨h, e⟩ => ?_
    have := on_cached (b ▸ R.flag q) (R.rest c q h) c m
    exact Option.some.inj (e.symm.trans this)
  | false =>
    have f := fun c h => on_fresh (b ▸ R.flag q) (R.rest c q h)
    refine .inr ⟨b, ?_, ?_, fun c m => k.mem m⟩
    · refine k.keeps (by decide +kernel) fun x ⟨h, e⟩ => ?_
      exact Option.some.inj (e.symm.trans (f _ h).2)
    · have s := k.sublist.filter (!isCache ·)
      rwa [List.filter_eq_self.mpr] at s
      intro c m
      cases i : isCache c
      · rfl
      · have : c ∈ wired.filter isCache := List.mem_filter.mpr ⟨k.sublist.subset m, i⟩
        rw [fresh_names.1, List.mem_singleton] at this
        subst this
        obtain ⟨h, e⟩ := k.mem m
        rw [show R.enabled _ q h = some false from (f _ h).1] at e
        cases e

/-- The futures of the sources `on`, as `fetch_candidates` hands them to `join_all`. -/
abbrev calls (mk : Component → K) (q : Q) (on : List Component) : List (Val Q C K) := (on.map mk).map (sourceCall q)

open Classical in
/-- `F` with a `join_all` that has no meaning, `stuck`, unless its futures belong to one route of one query. -/
noncomputable def oneRoute (F : Fetches Q C K) (R : Reader Q C K) (mk : Component → K) : Fetches Q C K :=
  { F with join := fun vs => if ∃ q on, Route R q on ∧ vs = calls mk q on then F.join vs else stuck }

/-- What the two first steps of `fetch_candidates` give. -/
theorem asked_route {F : Fetches Q C K} {R : Reader Q C K} {mk : Component → K} (w : Wired F R mk) {q : Q}
    {ks on : List K} {h t : Trace Q C K} (e : ks = wired.map mk)
    (x : keep (fun k => call (enable .source k q) (F.sourceOn k q)) ks h = .ok on t) :
    ∃ cs, Route R q cs ∧ on = cs.map mk := by
  rw [e] at x
  obtain ⟨cs, k, e⟩ := keep_kept mk _ (fun c b => ∃ h, R.enabled c q h = some b) _ _ _ _ (fun c m h b t y => by
    obtain ⟨t', y, -⟩ := call_ok y
    exact ⟨_, w.enable c m q _ b t' y⟩) x
  exact ⟨cs, kept_route k, e⟩

/-- Two sequences agree after `h` if their rests agree whenever the first step comes back. -/
theorem same_rest {α β : Type} {m : M Q C K α} {f g : α → M Q C K β} {h : Trace Q C K}
    (e : ∀ a t, m h = .ok a t → f a (h ++ t) = g a (h ++ t)) : (m >>= f) h = (m >>= g) h := by
  rw [bind_def, bind_def, M.bind, M.bind]
  cases x : m h with
  | ok a t => simp only [e a t x]
  | _ => rfl

/-- **The stage never mixes the routes.** `fetch_candidates` gives the same result, panics and hangs alike, if
`join_all` is stuck on everything but one route. -/
theorem fetch_one_route {F : Fetches Q C K} {R : Reader Q C K} {mk : Component → K} (w : Wired F R mk)
    (tell : Event Q C K → M Q C K Unit) : (oneRoute F R mk).fetch tell = F.fetch tell := by
  funext q h
  unfold Fetches.fetch
  refine same_rest fun _ _ _ => same_rest fun ks t x => same_rest fun on t' y => same_rest fun _ _ _ => ?_
  obtain ⟨_, x, -⟩ := call_ok x
  obtain ⟨cs, r, rfl⟩ := asked_route w (w.sources _ _ _ x) y
  have : (oneRoute F R mk).join ((cs.map mk).map (sourceCall q)) = F.join ((cs.map mk).map (sourceCall q)) :=
    ite_eq_left ⟨q, cs, r, rfl⟩
  rw [this]

/-- **No request mixes the routes.** The whole of `execute_stages`, with every stage from its text, does the same with
a `join_all` that is stuck on a mixed list of sources. This holds for each request, whatever the other components do,
and also if it panics or never returns. So a mixed list is never started. -/
theorem routes_never_mixed (L : Leaves Q C K) {F : Fetches Q C K} (H : Crew Q C K) (sorts : H.Sorts)
    {R : Reader Q C K} {mk : Component → K} (w : Wired F R mk) (q : Q) :
    run (composed L (oneRoute F R mk) H) Src.executeStages [.self, .query q] =
      run (composed L F H) Src.executeStages [.self, .query q] := by
  rw [composed_source L _ H sorts, composed_source L F H sorts]
  have : L.sourced (oneRoute F R mk) = L.sourced F := by unfold Leaves.sourced; rw [fetch_one_route w]
  rw [this]

/-- What a stage that came back did: it started the sources of one route in one `join_all`, and its candidates are the
lists that `join_all` answered. -/
theorem fetch_route {F : Fetches Q C K} {R : Reader Q C K} {mk : Component → K} (w : Wired F R mk)
    {tell : Event Q C K → M Q C K Unit} {q : Q} {h t : Trace Q C K} {cs : List C} (x : F.fetch tell q h = .ok cs t) :
    ∃ on rs, Route R q on ∧ Made h t ⟨.unit, "join_all", [.list (calls mk q on)]⟩ (F.join (calls mk q on)) rs ∧
      cs = rs.flatMap (·.getD []) := by
  unfold Fetches.fetch at x
  obtain ⟨_, t₁, _, -, x₁, e₁⟩ := bind_ok x
  obtain ⟨ks, t₂, _, y, x₂, e₂⟩ := bind_ok x₁
  obtain ⟨on, t₃, _, z, x₃, e₃⟩ := bind_ok x₂
  obtain ⟨_, t₄, _, -, x₄, e₄⟩ := bind_ok x₃
  obtain ⟨rs, t₅, t₆, u, x₅, e₅⟩ := bind_ok x₄
  obtain ⟨_, _, _, -, x₆, -⟩ := bind_ok x₅
  obtain ⟨_, _, _, -, x₇, -⟩ := bind_ok x₆
  obtain ⟨_, _, _, -, x₈, -⟩ := bind_ok x₇
  injection x₈ with x₈ _
  obtain ⟨_, y, -⟩ := call_ok y
  obtain ⟨as, r, rfl⟩ := asked_route w (w.sources _ _ _ y) z
  obtain ⟨inner, u, e₆⟩ := call_ok u
  refine ⟨as, rs, r, ⟨t₁ ++ t₂ ++ t₃ ++ t₄, inner, t₆, ?_, by simpa using u⟩, x₈.symm⟩
  simp [e₁, e₂, e₃, e₄, e₅, e₆]

/-! ## The request -/

/-- **The route of a finished request.** `r.query` is the query that the query stages left, which is also the one in
the response. Its flag names the route. The stage started the sources of that route and no other, and the
candidates that went on to the filters are the answers of these. -/
theorem request_route (L : Leaves Q C K) {F : Fetches Q C K} (H : Crew Q C K) (sorts : H.Sorts) {R : Reader Q C K}
    {mk : Component → K} (w : Wired F R mk) (q : Q) {h t : Trace Q C K} {v : Val Q C K} {outs : List (Val Q C K)}
    (done : run (composed L F H) Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ r on rs h' t' fetched, v = ResponseV r ∧ Route R r.query on ∧
      Made h t (onSelf "fetch_candidates" [.query r.query]) (F.fetch L.telemetry r.query) fetched ∧
      Made h' t' ⟨.unit, "join_all", [.list (calls mk r.query on)]⟩ (F.join (calls mk r.query on)) rs ∧
      fetched = rs.flatMap (·.getD []) := by
  obtain ⟨q₁, q₂, fetched, hydrated, retain, f, scored, s, post, g, n, final, -, -, m, -, -, -, -, -, -, -, -, -, e⟩ :=
    composed_flow L F H sorts q done
  obtain ⟨before, inner, rest, -, x⟩ := id m
  obtain ⟨on, rs, r, j, c⟩ := fetch_route w x
  exact ⟨_, on, rs, _, _, fetched, e, r, m, j, c⟩

/-! ### One start for each request -/

/-- The call hands `join_all` the futures of sources. -/
def starts : Event Q C K → Bool
  | ⟨_, n, [.list vs]⟩ => n == "join_all" && vs.any fun
    | .fut (.comp .source _) _ _ => true
    | _ => false
  | _ => false

theorem starts_name {e : Event Q C K} (h : starts e = true) : e.name = "join_all" := by
  unfold starts at h
  split at h
  · simp_all
  · cases h

/-- No call starts sources. -/
abbrev Idle : Trace Q C K → Prop := All fun e => starts e = false

theorem Idle.filter {t : Trace Q C K} (i : Idle t) : t.filter starts = [] :=
  List.filter_eq_nil_iff.mpr fun e m => by simp [i e m]

/-- The call that starts the sources `on`. -/
abbrev startOf (mk : Component → K) (q : Q) (on : List Component) : Event Q C K :=
  ⟨.unit, "join_all", [.list (calls mk q on)]⟩

theorem idle_nest {α : Type} {e : Event Q C K} {m : M Q C K α} (n : starts e = false) (x : Within Idle m) :
    Within Idle (call e m) := .nest e n x

theorem idle_call {α : Type} {e : Event Q C K} {m : M Q C K α} (n : starts e = false) (x : Within (· = []) m) :
    Within Idle (call e m) := .call e n x

/-- At most one call starts sources, and those are of one route. -/
def Once (R : Reader Q C K) (mk : Component → K) (t : Trace Q C K) : Prop :=
  Idle t ∨ ∃ q on, Route R q on ∧ t.filter starts = [startOf mk q on]

/-- What is asked of the parts of `fetch_candidates`: they do not start sources of this pipeline themselves. `join_all`
may record any other call, such as those that a source makes. -/
structure Plain (F : Fetches Q C K) : Prop where
  sources : Within Idle F.sources
  sourceOn : ∀ k q, Within Idle (F.sourceOn k q)
  join : ∀ vs, Within Idle (F.join vs)

theorem idle_then {R : Reader Q C K} {mk : Component → K} {α β : Type} {m : M Q C K α} {f : α → M Q C K β}
    (x : Within Idle m) (y : ∀ a, Within (Once R mk) (f a)) : Within (Once R mk) (m >>= f) := by
  intro h
  have x := x h
  rw [bind_def, M.bind]
  cases d : m h with
  | ok a t =>
    rw [d] at x
    have y := y a (h ++ t)
    have both : ∀ u, Once R mk u → Once R mk (t ++ u) := fun u o => by
      rcases o with o | ⟨q, on, r, e⟩
      · exact .inl fun e m => (List.mem_append.mp m).elim (x e) (o e)
      · exact .inr ⟨q, on, r, by rw [List.filter_append, Idle.filter x, e]; rfl⟩
    simp only
    cases c : f a (h ++ t) <;> rw [c] at y
    case stuck => exact y
    all_goals exact both _ y
  | stuck => rw [d] at x; exact x
  | _ => rw [d] at x; exact .inl x

theorem once_then {R : Reader Q C K} {mk : Component → K} {α β : Type} {m : M Q C K α} {f : α → M Q C K β}
    (x : Within (Once R mk) m) (y : ∀ a, Within Idle (f a)) : Within (Once R mk) (m >>= f) := by
  intro h
  have x := x h
  rw [bind_def, M.bind]
  cases d : m h with
  | ok a t =>
    rw [d] at x
    have y := y a (h ++ t)
    have both : ∀ u, Idle u → Once R mk (t ++ u) := fun u o => by
      rcases x with x | ⟨q, on, r, e⟩
      · exact .inl fun e m => (List.mem_append.mp m).elim (x e) (o e)
      · exact .inr ⟨q, on, r, by rw [List.filter_append, Idle.filter o, e]; rfl⟩
    simp only
    cases c : f a (h ++ t) <;> rw [c] at y
    case stuck => exact y
    all_goals exact both _ y
  | _ => rw [d] at x; exact x

/-- One call of a function that starts sources at most once. -/
theorem once_call {R : Reader Q C K} {mk : Component → K} {α : Type} {e : Event Q C K} {m : M Q C K α} (n : starts e = false)
    (x : Within (Once R mk) m) : Within (Once R mk) (call e m) := by
  intro h
  have x := x (h ++ [e])
  have more : ∀ u, Once R mk u → Once R mk ([e] ++ u) := fun u o => by
    rcases o with o | ⟨q, on, r, s⟩
    · exact .inl fun d m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact n
        · exact o d m
    · exact .inr ⟨q, on, r, by simp [n, s]⟩
  unfold StageProof.call
  cases c : m (h ++ [e]) <;> rw [c] at x
  case stuck => exact x
  all_goals exact more _ x

theorem starts_route {R : Reader Q C K} {mk : Component → K} {q : Q} {on : List Component} (r : Route R q on) :
    starts (startOf mk q on : Event Q C K) = true := by
  have : on ≠ [] := by
    rcases r with ⟨-, rfl⟩ | ⟨-, m, -⟩
    · simp
    · exact List.ne_nil_of_mem m
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil this
  simp [starts, calls]

/-- `Once` is not empty talk: two starts break it, also two of the same route. -/
theorem twice_not_once {R : Reader Q C K} {mk : Component → K} {q q' : Q} {on on' : List Component} (r : Route R q on)
    (r' : Route R q' on') : ¬ Once R mk [startOf mk q on, startOf mk q' on'] := by
  have s := starts_route (mk := mk) r
  have s' := starts_route (mk := mk) r'
  rintro (i | ⟨_, _, _, e⟩)
  · rw [i _ (.head _)] at s; cases s
  · simp [s, s'] at e

/-- The start itself. -/
theorem once_start {R : Reader Q C K} {mk : Component → K} {α : Type} {m : M Q C K α} {q : Q} {on : List Component}
    (r : Route R q on) (x : Within Idle m) : Within (Once R mk) (call (startOf mk q on) m) := by
  have s := starts_route (mk := mk) r
  intro h
  have x := x (h ++ [startOf mk q on])
  have more : ∀ u : Trace Q C K, Idle u → Once R mk ([startOf mk q on] ++ u) := fun u o =>
    .inr ⟨q, on, r, by rw [List.filter_append, Idle.filter o]; simp [s]⟩
  unfold StageProof.call
  cases c : m (h ++ [startOf mk q on]) <;> rw [c] at x
  case stuck => exact x
  all_goals exact more _ x

/-- `same_rest` for `Within`: the rest is needed only for answers that can come. -/
theorem within_step {I : Trace Q C K → Prop} {α β : Type} {m : M Q C K α} {f g : α → M Q C K β}
    (e : ∀ h a t, m h = .ok a t → f a (h ++ t) = g a (h ++ t)) (x : Within I (m >>= g)) : Within I (m >>= f) := by
  intro h
  rw [same_rest (e h)]
  exact x h

open Classical in
/-- `fetch_candidates` starts sources at most once, all of one route. -/
theorem fetch_once {F : Fetches Q C K} {R : Reader Q C K} {mk : Component → K} (w : Wired F R mk) (plain : Plain F)
    {tell : Event Q C K → M Q C K Unit} (told : ∀ e, Within (· = []) (tell e)) (q : Q) :
    Within (Once R mk) (F.fetch tell q) := by
  have t : ∀ e : Event Q C K, starts e = false → Within Idle (call e (tell e)) := fun e n => idle_call n (told e)
  -- The rest after the sources were asked, with nothing done if they were not of one route.
  let rest (n : Nat) (on : List K) : M Q C K (List C) := do
    call (stats "record_components" [.nat n, .nat on.length]) (tell (stats "record_components" [.nat n, .nat on.length]))
    let rs ← call ⟨.unit, "join_all", [.list (on.map (sourceCall q))]⟩ (F.join (on.map (sourceCall q)))
    let cs := rs.flatMap (·.getD [])
    call ⟨.unit, "Span::current", []⟩ (tell ⟨.unit, "Span::current", []⟩)
    call ⟨.handle "Span::current", "record", [.str "candidate_count", .nat cs.length]⟩
      (tell ⟨.handle "Span::current", "record", [.str "candidate_count", .nat cs.length]⟩)
    call (stats "finish_with_size" [.nat cs.length]) (tell (stats "finish_with_size" [.nat cs.length]))
    return cs
  have after : ∀ n on, (∃ cs, Route R q cs ∧ on = cs.map mk) → Within (Once R mk) (rest n on) := by
    rintro n _ ⟨cs, r, rfl⟩
    refine idle_then (t _ rfl) fun _ => once_then (once_start r (plain.join _)) fun _ => ?_
    exact (t _ rfl).bind fun _ => (t _ rfl).bind fun _ => (t _ rfl).bind fun _ => .pure _ _
  refine idle_then (t _ rfl) fun _ => ?_
  refine within_step (g := fun ks => keep (fun k => call (enable .source k q) (F.sourceOn k q)) ks >>= fun on =>
      if ∃ cs, Route R q cs ∧ on = cs.map mk then rest ks.length on else pure []) (fun h ks t' x => ?_)
    (idle_then (idle_nest rfl plain.sources) fun ks => idle_then (.keep (fun k => idle_nest rfl (plain.sourceOn k q)) _)
      fun on => ?_)
  · obtain ⟨_, x, -⟩ := call_ok x
    refine same_rest fun on t'' y => ?_
    rw [ite_eq_left (asked_route w (w.sources _ _ _ x) y)]
  · split
    · rename_i r; exact after _ _ r
    · exact fun _ => .inl fun _ m => by cases m

/-- **A request starts sources at most once, and then those of one route.** This is about all calls of the request
together, also if it panics or never returns, and also if sources or hydrators fail. So the published runner has no
second attempt, neither on the same route nor on the other one: a fresh route that finds nothing does not fall back to
the cached posts. `l` is what `composed_failed` asks of the other components, and `plain` that the parts of
`fetch_candidates` do not start sources behind its back. -/
theorem started_once (L : Leaves Q C K) {F : Fetches Q C K} (H : Crew Q C K) (sorts : H.Sorts) {R : Reader Q C K}
    {mk : Component → K} (w : Wired F R mk) (plain : Plain F) (l : QuietLeaves (bare (L.sourced F))) (q : Q) :
    Within (Once R mk) (run (composed L F H) Src.executeStages [.self, .query q]) := by
  have crew := crew_within (I := Idle) (fun _ k => by cases k) H
  obtain ⟨filter, score, select, dispatch⟩ := linked_within l
  have named : ∀ {ns : List String} {α : Type} {m : M Q C K α}, "join_all" ∉ ns → Within (Names ns) m → Within Idle m :=
    fun n x => x.mono fun t a e k => by
      cases s : starts e with
      | false => exact s
      | true => exact absurd (starts_name s ▸ a e k) n
  have inner : "join_all" ∉ innerNames := by decide
  have tell : ∀ e : Event Q C K, starts e = false → Within Idle (call e (L.telemetry e)) := fun e n => idle_call n (l.telemetry e)
  have whole : Within (Once R mk) (((L.sourced F).hydrated H).stages.execute q) := by
    refine once_then (m := ((L.sourced F).hydrated H).stages.prepare q) ?_ fun r =>
      (idle_nest rfl (named (by decide) (dispatch _ _ _))).bind fun _ => .pure _ _
    refine idle_then (tell _ rfl) fun _ => idle_then (idle_nest rfl (crew.1 _ _)) fun _ =>
      idle_then (idle_nest rfl (crew.1 _ _)) fun q₂ => once_then (once_call rfl (fetch_once w plain l.telemetry q₂)) fun _ => ?_
    exact (idle_nest rfl (crew.2.1 _ _)).bind fun _ => (idle_call rfl (l.retain _)).bind fun _ =>
      (idle_nest rfl (named inner (filter _ _ _ _ _ (by simp [innerNames]) l.filters))).bind fun _ =>
      (idle_nest rfl (named inner (score _ _))).bind fun _ => (idle_nest rfl (named inner (select _ _))).bind fun _ =>
      (idle_nest rfl (crew.2.2 _ _)).bind fun _ =>
      (idle_nest rfl (named inner (filter _ _ _ _ _ (by simp [innerNames]) l.postFilters))).bind fun _ =>
      (idle_call rfl (l.resultSize _)).bind fun _ => (idle_call rfl (l.finalize _ _)).bind fun _ =>
      (tell _ rfl).bind fun _ => (tell _ rfl).bind fun _ => (tell _ rfl).bind fun _ => .pure _ _
  rw [composed_source L F H sorts]
  rw [gives, ← bind_pure_comp]
  exact once_then (f := fun r => pure (ResponseV r, [])) whole fun _ => .pure _ _

/-- **Sources that fail add nothing.** If none of the started sources gives a list, there are no candidates, whatever
the query still holds. -/
theorem none_answered {F : Fetches Q C K} {R : Reader Q C K} {mk : Component → K} (w : Wired F R mk)
    {q : Q} (fails : ∀ on h rs t, F.join (calls mk q on) h = .ok rs t → ∀ r ∈ rs, r = none)
    {tell : Event Q C K → M Q C K Unit} {h t : Trace Q C K} {cs : List C} (x : F.fetch tell q h = .ok cs t) : cs = [] := by
  obtain ⟨on, rs, -, ⟨_, _, _, -, j⟩, rfl⟩ := fetch_route w x
  exact List.flatMap_eq_nil_iff.mpr fun r m => by rw [fails _ _ _ _ j r m]; rfl

/-- With the cache route, the candidates are the cached posts and nothing else. `posts` is the field `cached_posts`,
which is what `CachedPostsSource` answers (`RouteProof.cached_source_text`). -/
theorem cached_candidates {F : Fetches Q C K} {R : Reader Q C K} {mk : Component → K} (w : Wired F R mk) (posts : Q → List C)
    (answers : ∀ q h rs t, F.join (calls mk q [.CachedPostsSource]) h = .ok rs t → rs = [some (posts q)])
    {tell : Event Q C K → M Q C K Unit} {q : Q} {h t : Trace Q C K} {cs : List C} (cached : R.cached q = true)
    (x : F.fetch tell q h = .ok cs t) : cs = posts q := by
  obtain ⟨on, rs, r, ⟨_, _, _, -, j⟩, rfl⟩ := fetch_route w x
  rcases r with ⟨-, rfl⟩ | ⟨e, -⟩
  · rw [answers _ _ _ _ j]; simp
  · rw [cached] at e; cases e

/-- What moves the cached posts, read from the text: `CachedPostsSource` returns `Ok` of the field `cached_posts`, and
`update` of the cache hydrator copies that field and the flag from what `hydrate` returned. -/
theorem cached_texts : answersField RouteProof.Src.cachedSource = some "cached_posts" ∧
    ∃ l, copies RouteProof.Src.cachedUpdate = some l ∧ ("cached_posts", "cached_posts") ∈ l ∧ (flag, flag) ∈ l :=
  ⟨cached_source_text, _, cached_update_text, by decide, by decide⟩

/-! ## The query stage and the cache -/

/-- What `CachedPostsQueryHydrator::hydrate` got from Redis. -/
inductive CacheRead (P : Type)
  /-- The read failed or took over 300 ms, or the bytes do not decode. -/
  | failed
  /-- No such key, or an empty value. -/
  | empty
  | posts (ps : List P)

/-- `MIN_CACHED_POSTS_THRESHOLD` -/
def threshold : Nat := 500

/-- `cached_posts` and `has_cached_posts` of the result of `hydrate`. `none` is an `Err`. -/
def CacheRead.result {P : Type} (carouselOnly : P → Bool) : CacheRead P → Option (List P × Bool)
  | .failed => none
  | .empty => some ([], false)
  | .posts ps => some (ps, decide (threshold ≤ ps.countP (!carouselOnly ·)))

def CacheRead.used {P : Type} (carouselOnly : P → Bool) (r : CacheRead P) : Bool :=
  (r.result carouselOnly).any (·.2)

/-- The cache is used exactly if 500 posts came back that are not only for the carousel. -/
theorem used_iff {P : Type} (carouselOnly : P → Bool) (r : CacheRead P) :
    r.used carouselOnly = true ↔ ∃ ps, r = .posts ps ∧ 500 ≤ ps.countP (!carouselOnly ·) := by
  cases r <;> simp [CacheRead.used, CacheRead.result, threshold]
  exact decide_eq_true_iff

/-- `hs` are the query hydrators of the pipeline, and `x` is `CachedPostsQueryHydrator`. The others leave the flag as
it is. `x` answers as `read` says, and its `update` copies the flag (`RouteProof.cached_update_text`). It may panic. -/
structure Caches {P : Type} (cached : Q → Bool) (carouselOnly : P → Bool) (read : Q → CacheRead P)
    (hs : List (HydrationProof.QueryComp Q)) (x : HydrationProof.QueryComp Q) : Prop where
  split : ∃ a b, hs = a ++ x :: b ∧ ∀ y ∈ a ++ b, ∀ q r, cached (y.update q r) = cached q
  copies : ∀ q r, cached (x.update q r) = cached r
  answers : ∀ q r, x.hydrate q = some (.ok r) → ∃ ps, (read q).result carouselOnly = some (ps, cached r)
  fails : ∀ q, x.enable q = true → (∀ r, x.hydrate q ≠ some (.ok r)) → (x.hydrate q).isSome = true →
    (read q).result carouselOnly = none

/-- **When the cache is chosen.** A new query has the flag off. After the query stage it is on exactly if the hydrator
was on and 500 usable posts came back. A Redis error, a timeout, bad bytes, a missing key and a short list all leave it
off, which opens the fresh route. -/
theorem cache_decides {P : Type} {cached : Q → Bool} {carouselOnly : P → Bool} {read : Q → CacheRead P}
    {hs : List (HydrationProof.QueryComp Q)} {x : HydrationProof.QueryComp Q} (c : Caches cached carouselOnly read hs x)
    {q : Q} (new : cached q = false) (calm : answered hs q = true) :
    cached (asked hs q) = (x.enable q && (read q).used carouselOnly) := by
  obtain ⟨a, b, rfl, keeps⟩ := c.split
  have fold : ∀ (l : List (HydrationProof.QueryComp Q)), (∀ y ∈ l, y ∈ a ++ b) → ∀ acc : Q,
      cached (((l.map HydrationProof.QueryComp.toDelivery).filter (·.enable q)).foldl (fun acc h => match h.run q with
        | some r => h.update acc r
        | none => acc) acc) = cached acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons y l ih =>
      intro m acc
      have ih := ih fun z hz => m z (.tail _ hz)
      rw [List.map_cons, List.filter_cons]
      split
      · rw [List.foldl_cons, ih]
        split
        · exact keeps y (m y (.head _)) _ _
        · rfl
      · exact ih acc
  unfold asked Delivery.hydrateQuery
  rw [List.map_append, List.map_cons, List.filter_append, List.foldl_append, List.filter_cons]
  have fa := fold a (fun y m => List.mem_append_left _ m) q
  have fb := fold b fun y m => List.mem_append_right _ m
  cases on : x.enable q with
  | false =>
    rw [ite_eq_right (by simpa [HydrationProof.QueryComp.toDelivery] using on)]
    exact (fb _).trans (fa.trans (by simp [new]))
  | true =>
    rw [ite_eq_left (by simpa [HydrationProof.QueryComp.toDelivery] using on), List.foldl_cons]
    refine (fb _).trans ?_
    have some' : (x.hydrate q).isSome = true := by
      simp only [answered, List.all_eq_true, List.mem_filter] at calm
      exact calm x ⟨by simp, on⟩
    show cached (match (HydrationProof.QueryComp.toDelivery x).run q with
      | some r => x.update _ r
      | none => _) = _
    rcases e : x.hydrate q with _ | m | r
    · rw [e] at some'; cases some'
    · have n := c.fails q on (fun r => by rw [e]; simp) some'
      rw [show (HydrationProof.QueryComp.toDelivery x).run q = none by
        simp [HydrationProof.QueryComp.toDelivery, e, Except.toOption]]
      refine fa.trans ?_
      simp [new, CacheRead.used, n]
    · obtain ⟨ps, n⟩ := c.answers q r e
      rw [show (HydrationProof.QueryComp.toDelivery x).run q = some r by
        simp [HydrationProof.QueryComp.toDelivery, e, Except.toOption]]
      simp only [c.copies, CacheRead.used, n]
      rfl

/-- **From the cache to the sources.** A request that finished began with the flag off. The runner asked the query
hydrators `team` that it had at `g`, among them the cache hydrator `x g`, and there are no dependent ones, as in the
Phoenix pipeline. Then the sources that it started are `CachedPostsSource` alone if `x g` was on and got 500 usable
posts, and are of the nine others if not. A query hydrator that panics ends the request, so it is not in question. -/
theorem request_cache {P : Type} (L : Leaves Q C K) {F : Fetches Q C K} (H : Crew Q C K) (sorts : H.Sorts)
    {R : Reader Q C K} {mk : Component → K} (w : Wired F R mk) {carouselOnly : P → Bool}
    {read : Trace Q C K → Q → CacheRead P} {x : Trace Q C K → HydrationProof.QueryComp Q}
    (caches : ∀ g, Caches R.cached carouselOnly (read g) (H.team g).query (x g)) (last : ∀ g, (H.team g).dependent = [])
    {q : Q} (new : R.cached q = false) {h t : Trace Q C K} {v : Val Q C K} {outs : List (Val Q C K)}
    (done : run (composed L F H) Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ r on rs h' t' g, v = ResponseV r ∧
      Made h' t' ⟨.unit, "join_all", [.list (calls mk r.query on)]⟩ (F.join (calls mk r.query on)) rs ∧
      R.cached r.query = ((x g).enable q && (read g q).used carouselOnly) ∧
      if (x g).enable q && (read g q).used carouselOnly then on = [.CachedPostsSource]
      else .ThunderSource ∈ on ∧ on.Sublist fresh := by
  obtain ⟨q₁, q₂, fetched, hydrated, retain, f, scored, s, post, g, n, final, m₁, m₂, m, -, -, -, -, -, -, -, -, -, e⟩ :=
    composed_flow L F H sorts q done
  obtain ⟨_, _, _, -, y⟩ := id m
  obtain ⟨on, rs, r, j, -⟩ := fetch_route w y
  obtain ⟨_, _, _, -, y₁⟩ := m₁
  obtain ⟨_, _, _, -, y₂⟩ := m₂
  obtain ⟨-, calm, e₁, -⟩ := ask_ok.mp y₁
  obtain ⟨-, -, e₂, -⟩ := ask_ok.mp y₂
  rw [last] at e₂
  obtain rfl : q₂ = q₁ := e₂
  have d := cache_decides (caches _) new calm
  rw [← e₁] at d
  refine ⟨_, on, rs, _, _, _, e, j, d, ?_⟩
  rw [← d]
  rcases r with ⟨b, r⟩ | ⟨b, a, r, -⟩
  · rw [ite_eq_left b]; exact r
  · rw [ite_eq_right (by simp [b])]; exact ⟨a, r⟩

/-- Where the `enable` of `CachedPostsQueryHydrator` asks whether the request is an explicit refresh: the `matches!` of
`is_explicit_refresh`. -/
def refreshPlace : List Nat := [0, 0, 1, 1, 0, 1, 0, 0]

/-- **The switches of the cache**, on every query and at every setting of the others. `EnableCachedPosts` turns the
hydrator off, and so the cache route. `SkipCachedPostsOnExplicitRefresh` turns it off only for a request that
`is_explicit_refresh` accepts. -/
theorem cache_switches (s : Store) (other : List Nat → V) :
    (s.switch "EnableCachedPosts" = .ofBool false → s.enabled other .CachedPostsQueryHydrator = some false) ∧
    (s.switch "EnableCachedPosts" = .ofBool true → s.switch "SkipCachedPostsOnExplicitRefresh" = .ofBool false →
      s.enabled other .CachedPostsQueryHydrator = some true) ∧
    (s.switch "EnableCachedPosts" = .ofBool true → s.switch "SkipCachedPostsOnExplicitRefresh" = .ofBool true →
      ∀ refresh, other refreshPlace = .ofBool refresh → s.enabled other .CachedPostsQueryHydrator = some !refresh) := by
  refine ⟨fun a => ?_, fun a b => ?_, fun a b r c => ?_⟩
  · exact decided_sound (known := knowing [] [("EnableCachedPosts", false)]) (by decide +kernel)
      (has_knowing (by simp) (by simpa using a) (by simp))
  · exact decided_sound (known := knowing [] [("EnableCachedPosts", true), ("SkipCachedPostsOnExplicitRefresh", false)])
      (by decide +kernel) (has_knowing (by simp) (by simp [a, b]) (by simp))
  · exact decided_sound
      (known := knowing [] [("EnableCachedPosts", true), ("SkipCachedPostsOnExplicitRefresh", true)] [(refreshPlace, r)])
      (by cases r <;> decide +kernel) (has_knowing (by simp) (by simp [a, b]) (by simpa using c))

/-- At the published defaults the hydrator is always on. -/
theorem cache_defaults : published "EnableCachedPosts" = some (.ofBool true) ∧
    published "SkipCachedPostsOnExplicitRefresh" = some (.ofBool false) := by decide +kernel

/-- **A cached request does not write the cache.** The side effect that stores posts is off on it, for every setting.
So its posts are not stored again, and what a cache holds was selected in a request that retrieved. -/
theorem cache_not_rewritten {s : Store} (h : s.field flag = .ofBool true) (other : List Nat → V) :
    s.enabled other .RedisPostCandidateCacheSideEffect = some false :=
  decided_sound (known := knowing [(flag, true)] []) (by decide +kernel) (knows_flag h other)

/-! ## Requests that take each route

`Req` is a small query. Its cache holds numbers. A number from 1000 on stands for a post that is only for the
carousel. Switches have their published defaults, except for those in `flipped`. -/

structure Req where
  read : CacheRead Nat := .empty
  posts : List Nat := []
  cached : Bool := false
  inNetworkOnly : Bool := false
  topics : Bool := false
  eligible : Bool := false
  /-- The answer to all that is neither a field nor a switch: signals, request type, deciders, `is_bulk_topic_request`. -/
  facts : Bool := false
  refresh : Bool := false
  flipped : List String := []

def Req.store (q : Req) : Store where
  field f :=
    if f = flag then .ofBool q.cached
    else if f = "in_network_only" then .ofBool q.inNetworkOnly
    else if f = "video_carousel_eligible" then .ofBool q.eligible
    else if f = "topic_ids" then (if q.topics then .lit (.arr (.cons (.int 7 "") .nil)) else .empty)
    else .ofBool false
  switch p := match published p with
    | some v => if q.flipped.contains p then .ofBool !v.truth else v
    | none => .other

def reader : Reader Req C K where
  cached := Req.cached
  store := Req.store
  flag _ := rfl
  rest c q _ _ := .ofBool (if c.name = "CachedPostsQueryHydrator" then q.refresh else q.facts)

def Req.on (q : Req) (c : Component) : Option Bool := (reader (C := Nat) (K := Nat)).enabled c q []

/-- A request for each of the nine fresh sources. The first five need no switch. -/
def takes : List (Component × Req) := [
  (.ThunderSource, {}), (.PopularPostsSource, {}), (.SimclustersSource, { facts := true }), (.PhoenixSource, {}),
  (.PhoenixTopicsSource, { topics := true }),
  (.TweetMixerSource, { flipped := ["EnableTweetMixerSource"] }), (.PhoenixMOESource, { flipped := ["EnablePhoenixMOESource"] }),
  (.PopularVideoSource, { facts := true, eligible := true, flipped := ["EnableVideoCarousel", "EnableVideoCarouselPopularVideoSource"] }),
  (.SidSource, { facts := true, flipped := ["EnableSidSource"] })]

/-- **No source is ruled out in general.** Each of the nine is on for some request without cached posts, the first five
at the published defaults. The same request with cached posts turns it off and turns `CachedPostsSource` on. -/
theorem each_route_is_taken :
    (∀ c ∈ fresh, c ∈ takes.map (·.1)) ∧ takes.length = 9 ∧ (∀ p ∈ takes.take 5, p.2.flipped = []) ∧
    ∀ p ∈ takes, p.2.on p.1 = some true ∧ p.2.on .CachedPostsSource = some false ∧
      { p.2 with cached := true }.on p.1 = some false ∧ { p.2 with cached := true }.on .CachedPostsSource = some true := by
  decide +kernel

/-- **Why the oracle must be a query.** `Activation.enabled` with one oracle for both texts has `ThunderSource` and
`CachedPostsSource` on at once, because the two places are not known to be the same field. -/
theorem one_query_is_needed : ∃ ρ, enabled ctx ρ .ThunderSource = some true ∧ enabled ctx ρ .CachedPostsSource = some true :=
  ⟨trueAt [[0, 0]], by decide +kernel⟩

/-- A query with cached posts, on which all else is true except that it is no preview. -/
def busy : Store := ⟨fun f => .ofBool (f != "is_preview"), fun _ => .ofBool true⟩

/-- **Other feed items are not part of this.** The For You pipeline has its own sources for ads, Who to Follow, prompts,
pushed posts and surveys. They do not read the flag: on a query with cached posts they can all be on. -/
theorem other_items_can_run : busy.field flag = .ofBool true ∧
    busy.enabled (fun _ => .ofBool true) .CachedPostsSource = some true ∧
    (∀ c ∈ fresh, busy.enabled (fun _ => .ofBool true) c = some false) ∧
    ∀ c ∈ [Component.AdsSource, .WhoToFollowSource, .PromptsSource, .PushToHomeSource, .FeedSurveySource],
      busy.enabled (fun _ => .ofBool true) c = some true := by
  decide +kernel

/-! ## The same requests in the runner -/

/-- The wired sources for the runner. Each `enable` is the text on the query, and panics where the text has no meaning
here. `answers` says what a source returns. `none` is an `Err`. -/
def texts (R : Reader Q C Component) (answers : Component → Q → Option (List C)) (reversed : Bool) : Fetches Q C Component where
  sources := pure wired
  sourceOn c q := fun h => match R.enabled c q h with | some b => .ok b [] | none => .panic []
  join := inTurn (fun v => match v with
    | .fut (.comp .source c) n [.query q, t] =>
      if n = "run" then call ⟨.comp .source c, n, [.query q, t]⟩ (pure (answers c q)) else panic
    | _ => panic) reversed

/-- **The assumptions can be met**, for every way to read a query. -/
theorem texts_wired (R : Reader Q C Component) (answers : Component → Q → Option (List C)) (reversed : Bool) :
    Wired (texts R answers reversed) R id where
  sources h l t e := by
    have : (pure wired : M Q C Component (List Component)) h = .ok l t := e
    generalize wired = w at this ⊢
    injection this with this _
    rw [List.map_id, this]
  enable c _ q h b t e := by
    show R.enabled c q h = some b
    simp only [texts] at e
    split at e
    · rename_i x; injection e with e _; exact x.trans (congrArg some e)
    · cases e

/-- Other components that do nothing. -/
def quiet : Leaves Q C Component where
  hydrateQuery := pure
  hydrateDependentQuery := pure
  fetchCandidates _ := pure []
  hydrate _ := pure
  hydratePost _ := pure
  retain _ := pure true
  resultSize _ := pure 35
  finalize _ := pure
  filters := pure []
  postFilters := pure []
  scorers := pure []
  selector := pure .TopKScoreSelector
  effects := pure []
  filterOn _ _ := pure false
  filterRun _ _ cs _ := pure (cs, [])
  scorerOn _ _ := pure false
  scorerRun _ _ cs := pure (cs.map fun _ => none)
  scorerApply _ cs _ := pure cs
  selectorOn _ _ := pure false
  selectorRun _ _ cs := pure (cs, [])
  effectOn _ _ := pure false
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := pure ()

def carouselOnly (p : Nat) : Bool := 1000 ≤ p

/-- `CachedPostsQueryHydrator` on `Req`. `enable` is its text. -/
def cacheHydrator : HydrationProof.QueryComp Req where
  enable q := q.on .CachedPostsQueryHydrator == some true
  hydrate q := some (match q.read.result carouselOnly with
    | some (ps, b) => .ok { posts := ps, cached := b }
    | none => .error "redis")
  update q r := { q with posts := r.posts, cached := r.cached }

/-- `cache_decides` applies to it. -/
theorem cacheHydrator_caches : Caches Req.cached carouselOnly Req.read [cacheHydrator] cacheHydrator where
  split := ⟨[], [], rfl, by simp⟩
  copies _ _ := rfl
  answers q r e := by
    simp only [cacheHydrator, Option.some.injEq] at e
    split at e
    · rename_i ps b x; injection e with e; exact ⟨ps, by rw [x, ← e]⟩
    · cases e
  fails q _ no _ := by
    cases x : q.read.result carouselOnly with
    | none => rfl
    | some p => exact absurd (by simp only [cacheHydrator, x]) (no { posts := p.1, cached := p.2 })

def crew : Crew Req Nat Component where
  team _ := { query := [cacheHydrator] }
  sched _ := { unstable := sortKeys }

theorem crew_sorts : crew.Sorts := fun _ => sortKeys_sorts

/-- Each source answers with one post, except `CachedPostsSource`, which has the text's answer, and `TweetMixerSource`,
which fails. -/
def answers (c : Component) (q : Req) : Option (List Nat) :=
  if c.name = "CachedPostsSource" then some q.posts
  else if c.name = "TweetMixerSource" then none else some [2000 + wired.findIdx (·.name = c.name)]

/-- What a finished request shows. -/
structure Seen where
  flag : Bool
  /-- How many cached posts the query of the response still holds. -/
  held : Nat
  started : List String
  retrieved : List Nat
  deriving DecidableEq

def seen (q : Req) (reversed : Bool := false) (answers : Component → Req → Option (List Nat) := answers) : Option Seen :=
  match run (composed quiet (texts reader answers reversed) crew) Src.executeStages [.self, .query q] [] with
  | .ok (.struct "PipelineResult" [(_, .cands r), _, _, (_, .arc (.query q))], []) t =>
    some ⟨q.cached, q.posts.length, t.flatMap started, r⟩
  | _ => none
where
  started (e : Event Req Nat Component) : List String := match e with
    | ⟨.unit, "join_all", [.list vs]⟩ => vs.filterMap fun
      | .fut (.comp .source c) "run" _ => some c.name
      | _ => none
    | _ => []

def usable : List Nat := List.range 500

/-- **The two routes, run by the kernel** at the published defaults. 500 usable posts take the cache, and the ten
sources yield those posts alone. One less takes the fresh route, although 30 more posts are only for the carousel. The
query then still holds all 529 cached posts, but no candidate comes from them. The last request reads the same cache
with `EnableCachedPosts` off. -/
theorem example_routes :
    seen { read := .posts usable } = some ⟨true, 500, ["CachedPostsSource"], usable⟩ ∧
    seen { read := .posts (usable.tail ++ (List.range 30).map (1000 + ·)) } =
      some ⟨false, 529, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [2000, 2001, 2004]⟩ ∧
    seen { read := .posts usable, flipped := ["EnableCachedPosts"] } =
      some ⟨false, 0, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [2000, 2001, 2004]⟩ := by decide +kernel

/-- **A cache that fails or is empty** takes the fresh route. So does an explicit refresh if the switch for that is on,
and only then. -/
theorem example_misses :
    (∀ read ∈ [CacheRead.failed, .empty, .posts []],
      seen { read := read } = some ⟨false, 0, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [2000, 2001, 2004]⟩) ∧
    seen { read := .posts usable, refresh := true } = some ⟨true, 500, ["CachedPostsSource"], usable⟩ ∧
    seen { read := .posts usable, refresh := true, flipped := ["SkipCachedPostsOnExplicitRefresh"] } =
      some ⟨false, 0, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [2000, 2001, 2004]⟩ := by decide +kernel

/-- Every switch of a source turned on. -/
def everything : List String :=
  ["EnableTweetMixerSource", "EnablePhoenixMOESource", "EnableVideoCarousel", "EnableVideoCarouselMoeSource",
    "EnableVideoCarouselPopularVideoSource"]

/-- **With all sources switched on** the fresh route starts up to seven of the nine, in the order of the list, also if
`join_all` works from last to first. A failed source adds nothing. The same request with a full cache starts only
`CachedPostsSource`. A topic request and an in-network request start their own part of the fresh route. -/
theorem example_overrides :
    (∀ reversed, seen { facts := true, eligible := true, flipped := "EnableSidSource" :: everything } reversed =
      some ⟨false, 0, ["ThunderSource", "PopularPostsSource", "TweetMixerSource", "SimclustersSource", "PhoenixSource",
        "PopularVideoSource", "SidSource"], [2000, 2001, 2003, 2004, 2007, 2008]⟩) ∧
    seen { read := .posts usable, facts := true, eligible := true, flipped := "EnableSidSource" :: everything } =
      some ⟨true, 500, ["CachedPostsSource"], usable⟩ ∧
    seen { topics := true, flipped := everything } =
      some ⟨false, 0, ["ThunderSource", "PopularPostsSource", "TweetMixerSource", "PhoenixTopicsSource"], [2000, 2001, 2005]⟩ ∧
    seen { inNetworkOnly := true, flipped := everything } = some ⟨false, 0, ["ThunderSource"], [2000]⟩ ∧
    seen { read := .posts usable, inNetworkOnly := true } = some ⟨true, 500, ["CachedPostsSource"], usable⟩ := by
  decide +kernel

/-- **Partial answers.** Redis has one usable post less than the limit, so the request retrieves. If then every source
fails, or all but one, the response has what came back and none of the 499 cached posts, and nothing is started again.
With a full cache it does not matter that the others would fail. -/
theorem example_partial :
    let only (names : List String) (c : Component) (q : Req) :=
      if names.contains c.name || c.name = "CachedPostsSource" then answers c q else none
    let short : Req := { read := .posts usable.tail }
    seen short (answers := only []) = some ⟨false, 499, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], []⟩ ∧
    seen short (answers := only ["PhoenixSource"]) =
      some ⟨false, 499, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [2004]⟩ ∧
    seen { read := .posts usable } (answers := only []) = some ⟨true, 500, ["CachedPostsSource"], usable⟩ := by decide +kernel

/-- `request_route` and `routes_never_mixed` apply to every request of the example. -/
theorem example_applies (q : Req) (reversed : Bool) :
    run (composed quiet (oneRoute (texts reader answers reversed) reader id) crew) Src.executeStages [.self, .query q] =
      run (composed quiet (texts reader answers reversed) crew) Src.executeStages [.self, .query q] :=
  routes_never_mixed _ _ crew_sorts (texts_wired _ _ _) q

/-- So does `request_cache`: a new request that finishes starts the cache route exactly if its cache was read and has
500 usable posts. -/
theorem example_decided (q : Req) (reversed : Bool) (new : q.cached = false) {h t : Trace Req Nat Component}
    {v : Val Req Nat Component} {outs : List (Val Req Nat Component)}
    (done : run (composed quiet (texts reader answers reversed) crew) Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ r, v = ResponseV r ∧
      r.query.cached = (cacheHydrator.enable q && q.read.used carouselOnly) := by
  obtain ⟨r, _, _, _, _, _, e, -, d, -⟩ := request_cache quiet crew crew_sorts (texts_wired reader answers reversed)
    (read := fun _ => Req.read) (x := fun _ => cacheHydrator) (fun _ => cacheHydrator_caches) (fun _ => rfl) new done
  exact ⟨r, e, d⟩

/-- The parts of `texts` start nothing themselves, whatever the sources answer. -/
theorem texts_plain (R : Reader Q C Component) (answers : Component → Q → Option (List C)) (reversed : Bool) :
    Plain (texts R answers reversed) where
  sources := .pure _ _
  sourceOn c q h := by
    simp only [texts]
    cases R.enabled c q h <;> exact fun _ m => by cases m
  join vs := by
    have one : ∀ v : Val Q C Component, Within Idle (match v with
        | .fut (.comp .source c) n [.query q, t] =>
          if n = "run" then call ⟨.comp .source c, n, [.query q, t]⟩ (pure (answers c q)) else panic
        | _ => (panic : M Q C Component (Option (List C)))) := by
      intro v
      split
      · split
        · exact idle_call rfl fun _ => rfl
        · exact Within.quiet fun _ => rfl
      · exact Within.quiet fun _ => rfl
    cases reversed with
    | false => exact .each one vs
    | true =>
      show Within Idle (List.reverse <$> _)
      rw [← bind_pure_comp]
      exact (Within.each one vs.reverse).bind fun _ => .pure _ _

theorem silent_pure {α : Type} (a : α) : Within (· = []) (pure a : M Q C K α) := fun _ => rfl

theorem quiet_leaves (R : Reader Q C Component) (answers : Component → Q → Option (List C)) (reversed : Bool) :
    QuietLeaves (bare (quiet.sourced (texts R answers reversed))) := by
  have sources : Within (· = []) (texts R answers reversed).sources := by
    show Within (· = []) (pure wired : M Q C Component (List Component))
    generalize wired = w
    exact silent_pure w
  have on : ∀ c q, Within (· = []) ((texts R answers reversed).sourceOn c q) := fun c q h => by
    simp only [texts]
    cases R.enabled c q h <;> rfl
  have join : ∀ vs, Within Clear ((texts R answers reversed).join vs) := fun vs => by
    have one : ∀ v : Val Q C Component, Within Clear (match v with
        | .fut (.comp .source c) n [.query q, t] =>
          if n = "run" then call ⟨.comp .source c, n, [.query q, t]⟩ (pure (answers c q)) else panic
        | _ => (panic : M Q C Component (Option (List C)))) := by
      intro v
      split
      · split
        · rename_i e; subst e; exact .call _ (by simp) fun _ => rfl
        · exact Within.quiet fun _ => rfl
      · exact Within.quiet fun _ => rfl
    cases reversed with
    | false => exact .each one vs
    | true =>
      show Within Clear (List.reverse <$> _)
      rw [← bind_pure_comp]
      exact (Within.each one vs.reverse).bind fun _ => .pure _ _
  generalize texts R answers reversed = F at sources on join
  constructor
  case fetchCandidates => exact fetch_clear (fun _ => silent_pure ()) sources on join
  all_goals intros; first | exact .pure _ _ | exact silent_pure _

/-- **`started_once` applies**, whatever the sources answer and whatever Redis holds. -/
theorem example_once (answers : Component → Req → Option (List Nat)) (q : Req) (reversed : Bool) :
    Within (Once reader id) (run (composed quiet (texts reader answers reversed) crew) Src.executeStages [.self, .query q]) :=
  started_once _ crew crew_sorts (texts_wired _ _ _) (texts_plain _ _ _) (quiet_leaves _ _ _) q

end RetrievalRoutes
