import NetworkProof.Carry
import RetrievalRoutes

/-!
Which sources of Phoenix run on a query with the flag, from the text of each `enable`.
-/
namespace NetworkProof
open ServerProof WiringProof RouteProof
open Activation (Component)
variable {X C : Type}

/-- The Rust name of the field. -/
def flagName : String := "in_network_only"

/-! ## The texts -/

/-- **Which components have a condition that names the flag**, of all in the six pipelines. All are in Phoenix. `reads_all`
says that a condition depends on nothing else than what is in `reads`. A call that this reading does not open is `other` there, and the
function behind it may read the flag. `frame_readers` has the four conditions for which one does. Texts other than `enable` are not in this list. -/
theorem flag_readers : pipelines.map (fun w => (w.stages.map fun s => s.2.filterMap fun k => (condition k).bind fun c =>
      if (reads c).contains (.field flagName) then some k.type else none).filter (!·.isEmpty)) =
    [[], [["RecentViewsQueryHydrator"],
      ["PopularPostsSource", "TweetMixerSource", "SimclustersSource", "PhoenixSource", "PhoenixTopicsSource", "PhoenixMOESource",
        "PopularVideoSource", "SidSource"],
      ["TopicFeedbackContextHydrator", "AiTrendFeedbackContextHydrator"], ["RetrievalCandidatesKafkaSideEffect"]], [], [], [], []] := by
  decide +kernel

/-- What `Surface::matches` of home-mixer/frames/catalog.rs says for the home timeline, as a condition. -/
def homeFrames : Option Component := match Activation.Src.catalog_matches with
  | .fn _ _ _ (.blk (.cons (.mtch _ (.cons _ (.cons (.arm (.path "Surface::ForYouHome") .nil e) .nil))) .nil)) =>
    some ⟨"Surface::ForYouHome", .request, "catalog", .fn "enable" .nil .nil (.blk (.cons e .nil)), [], []⟩
  | _ => none

/-- **Four conditions of For You reach the flag through the frame catalog.** Two are sources. They ask `frames::eligible` or `frames::fatigue_keys`,
which are built on `Surface::matches`, and with the flag that is false for the home timeline. So For You drops its home frames too. That the two
functions are built so is read off the text by checks/NetworkFlag.py and not proved. -/
theorem frame_readers : pipelines.map (fun w => (w.stages.map fun s => s.2.filterMap fun k => (condition k).bind fun c =>
      if [Activation.Src.JetfuelFrameSource, Activation.Src.JetfuelDirectFrameSource, Activation.Src.FrameDismissalQueryHydrator,
        Activation.Src.FrameDismissalSideEffect].contains c.enable then some k.type else none).filter (!·.isEmpty)) =
    [[["FrameDismissalQueryHydrator"], ["JetfuelFrameSource", "JetfuelDirectFrameSource"], ["FrameDismissalSideEffect"]], [], [], [], [], []] ∧
    homeFrames.bind (decided (knowing [(flagName, true)] [])) = some false := by decide +kernel

def isThunder (c : Component) : Bool := c.name == "ThunderSource"

/-- The kernel evaluates all ten texts with only the flag known: eight are off, and the two others are not decided by it. -/
theorem flag_closes : ∀ c ∈ wired, decided (knowing [(flagName, true)] []) c =
    if isThunder c || RetrievalRoutes.isCache c then none else some false := by decide +kernel

/-- The two others read only `has_cached_posts`. -/
theorem open_reads : (wired.filter fun c => isThunder c || RetrievalRoutes.isCache c).map (fun c => (c.name, reads c)) =
    [("ThunderSource", [.field "has_cached_posts"]), ("CachedPostsSource", [.field "has_cached_posts"])] := by decide +kernel

/-- With `has_cached_posts` known too, all ten are decided, and one is on. -/
theorem flag_decides : ∀ c ∈ wired, ∀ b, decided (knowing [(flagName, true), ("has_cached_posts", b)] []) c =
    some (if b then RetrievalRoutes.isCache c else isThunder c) := by decide +kernel

/-- **Each of the eight can run without the flag.** For each source there is a request without the flag and without cached
posts on which it runs. With the flag, the same request runs only `ThunderSource`. -/
theorem flag_matters : (∀ c ∈ wired, RetrievalRoutes.isCache c = false → c ∈ RetrievalRoutes.takes.map (·.1)) ∧
    ∀ p ∈ RetrievalRoutes.takes, p.2.inNetworkOnly = false ∧ p.2.on p.1 = some true ∧
      { p.2 with inNetworkOnly := true }.on p.1 = some (isThunder p.1) := by decide +kernel

/-! ## In the pipeline -/

/-- The conditions of `W` read the query they are given. -/
structure Reads (W : Works (Query X) C) : Prop where
  flag : ∀ q, (W.store q).field flagName = .ofBool q.inNetworkOnly
  /-- `has_cached_posts` is a Boolean in Rust. -/
  cached : ∀ q b, q.hidden.hasCachedPosts = .bool b → (W.store q).field "has_cached_posts" = .ofBool b

/-- The two sources of Phoenix that the flag leaves open, as its constructor makes them. -/
def thunder : Built := (phoenix.sources.find? (·.type == "ThunderSource")).getD .none
def cachedPosts : Built := (phoenix.sources.find? (·.type == "CachedPostsSource")).getD .none

theorem sources_once : phoenix.sources.map (fun k => (condition k).isSome && ((condition k).elim false (wired.contains ·))) = List.replicate 10 true ∧
    phoenix.sources.count thunder = 1 ∧ phoenix.sources.count cachedPosts = 1 ∧ thunder ≠ cachedPosts ∧
    (∀ k ∈ phoenix.sources, (condition k).elim false isThunder = (k == thunder)) ∧
    ∀ k ∈ phoenix.sources, (condition k).elim false RetrievalRoutes.isCache = (k == cachedPosts) := by decide +kernel

theorem source_condition {k : Built} (hk : k ∈ phoenix.sources) : ∃ c ∈ wired, condition k = some c := by
  have := List.all_eq_true.mp (show phoenix.sources.all (fun k => (condition k).elim false (wired.contains ·)) = true by decide +kernel) k hk
  cases e : condition k with
  | none => rw [e] at this; cases this
  | some c => rw [e] at this; exact ⟨c, by simpa using this, rfl⟩

variable {W : Works (Query X) C}

/-- **Eight sources are off**, whatever the switches, the cache and everything else say. -/
theorem flag_off (r : Reads W) {q : Query X} (on : q.inNetworkOnly = true) {k : Built} (hk : k ∈ phoenix.sources) (runs : W.on k q = true) :
    k = thunder ∨ k = cachedPosts := by
  obtain ⟨c, hc, e⟩ := source_condition hk
  have t := sources_once.2.2.2.2.1 k hk
  have p := sources_once.2.2.2.2.2 k hk
  rw [e] at t p
  have d := flag_closes c hc
  cases a : isThunder c with
  | true => exact .inl (eq_of_beq (t.symm.trans a))
  | false => cases b : RetrievalRoutes.isCache c with
    | true => exact .inr (eq_of_beq (p.symm.trans b))
    | false =>
      rw [a, b] at d
      have := W.on_text k c q false e (decided_sound d (has_knowing (by simpa [on] using r.flag q) (by simp) (by simp)))
      rw [this] at runs; cases runs

/-- **One source is on.** It is `CachedPostsSource` if the query has cached posts and `ThunderSource` if not. -/
theorem flag_on (r : Reads W) {q : Query X} (on : q.inNetworkOnly = true) {b : Bool} (hb : q.hidden.hasCachedPosts = .bool b) {k : Built}
    (hk : k ∈ phoenix.sources) : W.on k q = (k == if b then cachedPosts else thunder) := by
  obtain ⟨c, hc, e⟩ := source_condition hk
  have t := sources_once.2.2.2.2.1 k hk
  have p := sources_once.2.2.2.2.2 k hk
  rw [e] at t p
  have := W.on_text k c q _ e (decided_sound (flag_decides c hc b)
    (has_knowing (by simpa using ⟨on ▸ r.flag q, r.cached q b hb⟩) (by simp) (by simp)))
  rw [this]
  cases b
  · exact t
  · exact p

/-- The source for a flagged query. -/
def only (b : Bool) : Built := if b then cachedPosts else thunder

/-- **What Phoenix fetches for a flagged query** is the answer of that one source, and nothing if it fails. -/
theorem flag_fetches (r : Reads W) {q : Query X} (on : q.inNetworkOnly = true) {b : Bool} (hb : q.hidden.hasCachedPosts = .bool b) :
    Delivery.fetchAll (W.pipeline phoenix).sources q = (W.source (only b) q).getD [] := by
  show List.flatMap _ (List.filter _ (phoenix.sources.map W.sourceOf)) = _
  rw [List.filter_map, List.flatMap_map]
  have : phoenix.sources.filter ((·.enable q) ∘ W.sourceOf) = [only b] := by
    refine (List.filter_congr (q := (· == only b)) fun k hk => flag_on r on hb hk).trans ?_
    rw [List.filter_beq]
    cases b
    · show List.replicate (phoenix.sources.count thunder) _ = _; rw [sources_once.2.1]; rfl
    · show List.replicate (phoenix.sources.count cachedPosts) _ = _; rw [sources_once.2.2.1]; rfl
  rw [this]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- Without a word about the type of `has_cached_posts`: every fetched post was in the answer of one of the two. -/
theorem flag_origin (r : Reads W) {q : Query X} (on : q.inNetworkOnly = true) {c : C} (hc : c ∈ Delivery.fetchAll (W.pipeline phoenix).sources q) :
    ∃ k, (k = thunder ∨ k = cachedPosts) ∧ ∃ cs, W.source k q = some cs ∧ c ∈ cs := by
  obtain ⟨s, hs, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hs, runs⟩ := List.mem_filter.mp hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
  cases e : W.source k q with
  | none => rw [show (W.sourceOf k).run q = none from e] at hc; cases hc
  | some cs => rw [show (W.sourceOf k).run q = some cs from e] at hc; exact ⟨k, flag_off r on hk runs, cs, e, hc⟩

end NetworkProof
