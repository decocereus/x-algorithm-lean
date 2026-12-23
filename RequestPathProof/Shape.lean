import RequestPathProof.Model

/-! `RequestShape::from_query` and what it asks about a query, run from their texts. -/
namespace RequestPathProof
open Bridge
open ForYou.Scoring (Arith Post')
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {α : Type} (fm : FloatModel α)

/-- The only variant that these texts compare with. -/
def kinds : List (String × Val α) := [("RequestType::ForYou", .ctor "RequestType::ForYou" [])]
def reusesFn := callFn { fm } "ScoredPostsQuery" Src.reuses
def topicFn := callFn { fm } "ScoredPostsQuery" Src.isTopic
def eligibleFn := callFn { fm, consts := kinds } "Self" Src.eligible
def showsFn := callFn { fm, fns := [("eligible", eligibleFn fm)] } "Self" Src.shows
def exactFn := callFn { fm, fns := [("shows", showsFn fm)] } "Self" Src.showsExact
def topHeadsFn := callFn { fm, fns := [("heads_card::shows", showsFn fm)] } "Self" Src.topHeads
/-- The parsed `from_query`, linked to the parsed functions above. -/
def shapeCtx : Ctx α where
  fm := fm
  consts := kinds
  fns := [("under_the_hood::includes_top_heads", topHeadsFn fm)]
  meths := [("reuses_cached_scores", false, reusesFn fm)]
def shapeFn := callFn (shapeCtx fm) "RequestShape" Src.fromQuery

variable {t fq : List (String × Val α)} {f : Flags} {a : Ask α}

theorem reuses_run (A : a.In t fq) (n : String) (s : Env α) : reusesFn fm [.val (.struct n fq)] s = .ok (.bool a.reuses) s := by
  have h1 := A.cached; have h2 := A.rescore
  cases h : a.cached <;> simp [reusesFn, rust, Src.reuses, h1, h2, h, Ask.reuses]
theorem topic_run (A : a.In t fq) (n : String) (s : Env α) : topicFn fm [.val (.struct n fq)] s = .ok (.bool !a.topicIds.isEmpty) s := by
  simp [topicFn, rust, Src.isTopic, A.topicIds]
theorem eligible_run (T : f.In t) (A : a.In t fq) (n : String) (s : Env α) : eligibleFn fm [.val (.struct n fq)] s = .ok (.bool (eligible f a)) s := by
  have h1 := A.kind; have h2 := A.hoodRequest; have h3 := A.user; have h4 := A.params
  have t1 := T.hood; have t2 := T.frame; have t3 := T.card; have t4 := T.ranking
  by_cases k : a.kind = "RequestType::ForYou"
  · cases r : a.hoodRequest
    · by_cases u : a.user = 0
      · simp [eligibleFn, kinds, rust, Src.eligible, h1, h2, h3, h4, k, r, u, eligible, Ask.forYou, u64]
      · simp [eligibleFn, kinds, rust, Src.eligible, h1, h2, h3, h4, t1, t2, t3, t4, k, r, u, eligible, Ask.forYou, u64]
    · simp [eligibleFn, kinds, rust, Src.eligible, h1, h2, h3, h4, k, r, eligible, Ask.forYou, u64]
  · simp [eligibleFn, kinds, rust, Src.eligible, h1, h2, h3, h4, k, eligible, Ask.forYou, u64]
theorem shows_run (T : f.In t) (A : a.In t fq) (n : String) (s : Env α) : showsFn fm [.val (.struct n fq)] s = .ok (.bool (shows f a)) s := by
  have h1 := A.hoodSetting; have h4 := A.params; have t1 := T.setting
  have e := eligible_run fm T A n
  cases k : eligible f a <;> cases r : f.setting <;> simp [showsFn, rust, Src.shows, e, h1, h4, t1, k, r, shows]
theorem exact_run (T : f.In t) (A : a.In t fq) (n : String) (s : Env α) : exactFn fm [.val (.struct n fq)] s = .ok (.bool (exact f a)) s := by
  have h4 := A.params; have t1 := T.exact
  have e := shows_run fm T A n
  cases k : shows f a <;> simp [exactFn, rust, Src.showsExact, e, h4, t1, k, exact]
theorem top_run (T : f.In t) (A : a.In t fq) (n : String) (s : Env α) : topHeadsFn fm [.val (.struct n fq)] s = .ok (.bool (topHeads f a)) s := by
  have h1 := A.hoodRequest
  have e := shows_run fm T A n
  cases k : a.hoodRequest <;> simp [topHeadsFn, rust, Src.topHeads, e, h1, k, topHeads]

/-- **The parsed `RequestShape::from_query`.** -/
theorem shape_run (T : f.In t) (A : a.In t fq) (n : String) (s : Env α) : shapeFn fm [.val (.struct n fq)] s = .ok (shapeOf f a).enc s := by
  have r := reuses_run fm A n
  have h := top_run fm T A n
  have m := T.mode
  have k := A.kind
  have p := A.params
  have c : a.forYou = decide (a.kind = "RequestType::ForYou") := rfl
  have g : readsHeads f a = (!a.reuses || topHeads f a || decide (f.mode = "multiplicative")) := rfl
  have b : ∀ x : Bool, (a.forYou && x) = if a.kind = "RequestType::ForYou" then x else false := by intro x; rw [c]; by_cases h : a.kind = "RequestType::ForYou" <;> simp [h]
  generalize hx : shapeOf f a = x
  have hx := hx.symm
  simp only [shapeOf, g, b, multiplicative] at hx
  subst hx
  by_cases e3 : f.mode = "multiplicative" <;> by_cases e6 : a.kind = "RequestType::ForYou" <;> cases e1 : a.reuses <;> cases e2 : topHeads f a <;>
    simp [shapeFn, shapeCtx, kinds, rust, Src.fromQuery, Shape.enc, r, h, m, k, p, e1, e2, e3, e6, T.debias, T.pacing, T.dppHistory, T.ineligible, T.counts,
      T.dedup, T.historyTopics, T.postTopics, A.historyTopics, A.recentViews, isSome_optV]

end RequestPathProof
