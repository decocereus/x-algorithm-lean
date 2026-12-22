import WiringProof.LeftOut
import WiringProof.Nested

/-!
Runs that the kernel can do, and models that are wrong.

In `marks` each component writes its type down. So a response shows which components ran, and in which order. All
switches have their published defaults.
-/
namespace WiringProof.Example
open Delivery RouteProof StageProof StageRunner RunnerProof RunnerComposition

/-- `trail`: the query hydrators that ran. The rest are Boolean fields that `enable` reads. -/
structure Q where
  trail : List String := []
  cached : Bool := false
  deriving DecidableEq

/-- The source of a candidate, and the hydrators and scorers it met. -/
abbrev C := String × List String

deriving instance DecidableEq for Result

def store (q : Q) : Store where
  field f := .ofBool (f == "has_cached_posts" && q.cached)
  switch p := (Activation.published p).getD (.ofBool false)

def on (k : Built) (q : Q) : Bool := (((condition k).bind ((store q).enabled fun _ => .ofBool false))).getD false

/-- Every component writes its type down. `CachedPostsQueryHydrator` also says that there are cached posts, if `found`. -/
def marks (found : Bool) : Works Q C where
  store := store
  other _ _ _ := .ofBool false
  on := on
  on_text k c q b h e := by simp only [on, h, Option.bind_some, e, Option.getD_some]
  flag f q := f == "has_cached_posts" && q.cached
  flag_store f q b h := by injection h with h; injection h
  query k := { hydrate := fun q => some (.ok q), update := fun acc _ =>
    { trail := acc.trail ++ [k.type], cached := acc.cached || (found && k.type == "CachedPostsQueryHydrator") } }
  part k := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => (c.1, c.2 ++ [k.type]) }
  source k _ := some [(k.type, [])]
  filter k _ cs := (cs, [(k.type, [])])
  score k _ cs := cs.map fun _ => some ("", [k.type])
  update _ c s := (c.1, c.2 ++ s.2)
  select _ _ cs := (cs, [])

/-- No component of `marks` panics. -/
theorem marks_calm (found : Bool) (w : Wiring) : Calm (marks found) w := by
  refine ⟨fun _ _ _ _ => rfl, fun k _ q cs _ => ?_⟩
  simp [Works.hydrator, marks, withEnable, Hydration.Part.comp, HydrationProof.Hyd.comp, HydrationProof.Hyd.out]

def ran (w : Wiring) (found : Bool) : Result Q C := ((marks found).pipeline w).execute {}

/-- **The order shows.** At the defaults For You runs these query hydrators, then these sources, in the order of the
constructor. -/
theorem for_you_order : ran forYou false = {
    query := { trail := ["ServedHistoryQueryHydrator", "PastRequestTimestampsQueryHydrator", "FrameDismissalQueryHydrator"] }
    retrieved := [("ScoredPostsSource", []), ("AdsSource", []), ("PromptsSource", [])]
    filtered := [("OrganicSameAuthorAdFilter", [])]
    selected := [("ScoredPostsSource", []), ("AdsSource", []), ("PromptsSource", [])]
    nonSelected := [] } := by decide +kernel

/-- **The text itself gives these responses.** `run` follows the published `execute_stages` with all its stages. -/
theorem text_runs (w : Wiring) (found reversed : Bool) : ∃ before, run
    (composed (w.leaves (marks found).flag (marks found).leaves) (w.fetches ((marks found).fetches reversed))
      ((marks found).crew w (fun _ => { pick := fun _ => 0 }) fun _ => false)) StageProof.Src.executeStages
        [.self, .query ({} : Q)] [] =
    .ok (ResponseV (ran w found), []) (before ++ [⟨.unit, "tokio::spawn", [taskOf w.effects (ran w found)]⟩]) :=
  wired_runs (marks found) w (marks_calm found w) reversed (fun _ _ => 0) {} []

/-! ## A query that changes between the stages, and wrong models -/

/-- A wrong model: it asks every source condition on the request. -/
def frozen (p : Pipeline Q C) (q : Q) : Pipeline Q C :=
  { p with sources := p.sources.map fun s => { s with enable := fun _ => s.enable q } }

/-- Phoenix, if `CachedPostsQueryHydrator` finds posts. It is on by default and writes `has_cached_posts`, which the
sources read. So the conditions of the sources must be asked on the query after the query stages.

1. The only candidate is the cached one, and these are the hydrators and scorers that it met.
2. The sources that are on for the request are others.
3. A model that asks the conditions on the request is wrong.
4. A model without `VMRanker`, which is on, is wrong. So `pruned` needs its condition.
5. A model with the scorers in another order is wrong. -/
theorem phoenix_cached :
    let p := (marks true).pipeline phoenix
    let r := (p.execute {}).selected
    r = [("CachedPostsSource", ["FilteredTopicsHydrator",
      "EngagementCountsHydrator", "AuthorEngagementCountsHydrator", "VMRanker", "VFCandidateHydrator",
      "AdsBrandSafetyVfHydrator", "TweetTypeMetricsHydrator", "ImmersiveAuthorEngagementCountsHydrator",
      "ImmersivePostEngagementCountsHydrator"])] ∧
    (fetchAll p.sources {}).map (·.1) = ["ThunderSource", "PopularPostsSource", "PhoenixTopicsSource"] ∧
    ((frozen p {}).execute {}).selected ≠ r ∧
    (((marks true).pipeline (phoenix.prune (·.type != "VMRanker"))).execute {}).selected ≠ r ∧
    (runScorers p.scorers {} [("", [])] ≠ runScorers p.scorers.reverse {} [("", [])]) := by decide +kernel

/-- 20 candidates from each source. -/
def wide : Works Q C := { marks false with source := fun k _ => some (List.replicate 20 (k.type, [])) }

/-- The limit of the text cuts: 60 were retrieved, 48 are delivered. -/
theorem limit_cuts : let r := (wide.pipeline forYou).execute {}
    (r.retrieved.length, r.selected.length, r.nonSelected.length) = (60, 48, 12) := by decide +kernel

/-! ## A model of one part

Which sources do the posts of Phoenix come from? Say that no filter removes anything. Then query hydrators, hydrators,
filters and scorers do not change the answer, and a model may leave out all of them. -/

def quiet : Works Q C := { marks false with filter := fun _ _ cs => (cs, []) }

def origin (k : Built) : Delivery.Source Bool String := { enable := fun c => on k { cached := c }, run := fun _ => some [k.type] }

/-- Ten sources, and nothing else of the 112 components. -/
def origins : Pipeline Bool String where
  sources := phoenix.sources.map origin
  selector := { run := fun _ cs => (cs, []) }
  resultSize _ := 35
  retain _ := false

theorem settle_first (k : Built) (cs : List C) (rs : List (HydrationProof.Answer C)) :
    (HydrationProof.settle (fun c _ => (c.1, c.2 ++ [k.type])) cs rs).map Prod.fst = cs.map Prod.fst :=
  updateAll_map Prod.fst (fun c _ => (c.1, c.2 ++ [k.type])) (fun _ _ => rfl) _ _

theorem hydrator_first (k : Built) (q : Q) (cs acc : List C) :
    (hydratorStep (quiet.hydrator k).comp.toDelivery q cs acc).map Prod.fst = acc.map Prod.fst := by
  unfold hydratorStep HydrationProof.Comp.toDelivery
  simp only []
  split
  · simp only [Works.hydrator, quiet, marks, withEnable, HydrationProof.Hyd.comp, Hydration.Part.comp]
    repeat' split
    all_goals first | rfl | exact settle_first k _ _
  · rfl

theorem origins_model : Models Q.cached Prod.fst (quiet.pipeline phoenix) origins where
  query := .none fun h m q _ acc => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    show (acc.cached || (false && _)) = acc.cached
    rw [Bool.false_and, Bool.or_false]
  dependent := .none fun h m => nomatch m
  sources := .all quiet.sourceOf origin (fun _ _ => ⟨rfl, fun _ => rfl⟩) phoenix.sources
  hydrators := .none fun h m q _ cs acc => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact hydrator_first k q cs acc
  filters := .none fun h m q _ cs => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact ⟨rfl, rfl⟩
  scorers := .none fun h m q _ cs => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact updateAll_map Prod.fst (fun c s : C => (c.1, c.2 ++ s.2)) (fun _ _ => rfl) _ _
  selector q cs := by unfold select; split <;> split <;> rfl
  post := .none fun h m q _ cs acc => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact hydrator_first k q cs acc
  postFilters := .none fun h m q _ cs => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact ⟨rfl, rfl⟩
  size _ := rfl
  finalize _ _ := rfl
  retain q := rfl

theorem part_selected {A B A' B' : Type} (a : A → A') (b : B → B') (r : Result A B) : (part a b r).selected = r.selected.map b := rfl

/-- For every request. -/
theorem origins_response (q : Q) : ((quiet.pipeline phoenix).execute q).selected.map Prod.fst = (origins.execute q.cached).selected := by
  rw [← part_selected Q.cached, models_response origins_model q]

theorem without_filters {p : Pipeline Q C} (M : Models id id p { p with filters := [], postFilters := [] }) (q : Q) :
    (p.execute q).filtered = [] := by
  have e := congrArg Result.filtered (models_response M q)
  rw [← List.map_id (p.execute q).filtered]
  exact e

theorem ran_def (w : Wiring) (found : Bool) : ((marks found).pipeline w).execute {} = ran w found := rfl

/-- A model may not leave out a filter that removes something. `marks` reports what each filter removed, and one is on. -/
theorem filters_matter : ¬ Models id id ((marks false).pipeline forYou)
    { (marks false).pipeline forYou with filters := [], postFilters := [] } := by
  intro M
  have e := without_filters M {}
  rw [ran_def, for_you_order] at e
  cases e

end WiringProof.Example
