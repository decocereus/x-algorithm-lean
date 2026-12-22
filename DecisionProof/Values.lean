import DecisionProof.Run

/-!
# Truth values, contexts and conditions as the engine sees them
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc put unit enumOf decodeUser decodePost decodeCond decodeConds plainCtor)
open Visibility (Hydrators Hydrator Truth Leaf Cond nodes)
set_option autoImplicit false

/-! ### Sets of nodes -/

section
variable (W : World) (n : Nat)

@[runs] theorem run_empty : call W (n+1) "Hydrators::empty" [] = .ok (hyd 0) [] := rfl
@[runs] theorem run_union (a b : Hydrators) :
    call W (n+1) "Hydrators::union" [hyd a, hyd b] = .ok (hyd (a ||| b)) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.hydratorsUnion, word_or]
@[runs] theorem run_intersection (a b : Hydrators) :
    call W (n+1) "Hydrators::intersection" [hyd a, hyd b] = .ok (hyd (a &&& b)) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.hydratorsIntersection, word_and]
@[runs] theorem run_isEmpty (a : Hydrators) :
    call W (n+1) "Hydrators::is_empty" [hyd a] = .ok (.bool (decide (a = 0))) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.hydratorsIsEmpty, word_zero]
@[runs] theorem run_mustHave (a : Hydrators) :
    call W (n+2) "Hydrators::must_have" [hyd a] = .ok (hyd (a &&& Visibility.MUST_HAVE)) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.mustHave]
@[runs] theorem run_hasMustHave (a : Hydrators) :
    call W (n+3) "Hydrators::has_must_have" [hyd a] = .ok (.bool (Visibility.hasMustHave a)) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.hasMustHave, Visibility.hasMustHave]
  simp [bne, BEq.beq]
end

/-! ### Truth values -/

def truthVal : Truth → Val
  | .yes => .ctor "Truth::True" []
  | .no => .ctor "Truth::False" []
  | .unknown d f => .struct "Truth::Unknown" [("default", .bool d), ("failed", hyd f)]

@[de] theorem asRef_truth (t : Truth) : asRef (truthVal t) = none := by cases t <;> rfl
@[de] theorem bool_truth (t : Truth) : bool? (truthVal t) = none := by cases t <;> rfl
@[de] theorem typeOf_truth (t : Truth) : typeOf (truthVal t) = "Truth" := by
  cases t <;> simp only [de, truthVal]

section
variable (W : World) (n : Nat)

@[runs] theorem run_and (a b : Truth) :
    call W (n+2) "Truth::and" [truthVal a, truthVal b] = .ok (truthVal (a.and b)) [] := by
  rw [call_eq _ rfl]
  cases a <;> cases b <;> simp only [de, runs, Src.truthAnd, truthVal, Truth.and]
  next a _ b _ => cases a <;> cases b <;> simp only [de, runs]
@[runs] theorem run_or (a b : Truth) :
    call W (n+2) "Truth::or" [truthVal a, truthVal b] = .ok (truthVal (a.or b)) [] := by
  rw [call_eq _ rfl]
  cases a <;> cases b <;> simp only [de, runs, Src.truthOr, truthVal, Truth.or]
  next a _ b _ => cases a <;> cases b <;> simp only [de, runs]
@[runs] theorem run_not (a : Truth) : call W (n+2) "Truth::not" [truthVal a] = .ok (truthVal a.not) [] := by
  rw [call_eq _ rfl]; cases a <;> simp only [de, runs, Src.truthNot, truthVal, Truth.not]
@[runs] theorem run_resolves (a : Truth) :
    call W (n+1) "Truth::resolves_true" [truthVal a] = .ok (.bool a.resolves) [] := by
  rw [call_eq _ rfl]
  cases a <;> simp only [de, Src.resolvesTrue, truthVal, Truth.resolves]
  next a _ => cases a <;> simp only [de]
end

theorem val_yes : truthVal .yes = .ctor "Truth::True" [] := rfl
theorem val_no : truthVal .no = .ctor "Truth::False" [] := rfl
/-- The derived `==` on truth values is equality. -/
@[de] theorem beq_truth (t u : Truth) : beq (truthVal t) (truthVal u) = decide (t = u) := by
  cases t <;> cases u <;> rw [Bool.eq_iff_iff] <;> simp [truthVal, beq, beqs, beqf, BitVec.toNat_eq]
/-- `==` against one of the two decided values. -/
@[de] theorem beq_yes (t : Truth) : beq (truthVal t) (.ctor "Truth::True" []) = decide (t = .yes) := beq_truth t .yes
@[de] theorem beq_no (t : Truth) : beq (truthVal t) (.ctor "Truth::False" []) = decide (t = .no) := beq_truth t .no

/-! ### Contexts -/

/-- What `fold_post` is asked about, apart from the lookups that failed. The fields of a structure that
the engine does not read itself are arbitrary. -/
structure Req where
  /-- The data of `Viewer::LoggedIn`, or `none` for `Viewer::LoggedOut`. -/
  viewer : Option (List (String × Val))
  /-- `ViewerFeatures::facts`. -/
  facts : Val
  author : List (String × Val)
  edges : Hydrators
  post : List (String × Val)
  placement : Visibility.Placement
  countries : List (String × Val)

def Req.viewerVal (q : Req) : Val :=
  match q.viewer with
  | none => .ctor "Viewer::LoggedOut" []
  | some fs => .struct "Viewer::LoggedIn" fs
def Req.features (q : Req) : Val := .struct "ViewerFeatures" [("viewer", q.viewerVal), ("facts", q.facts)]
def Req.authorVal (q : Req) : Val := .struct "UserEntity" q.author
def Req.edgesVal (q : Req) : Val := .ctor "EdgeSet" [hyd q.edges]
def Req.postVal (q : Req) : Val := .struct "PostEntity" q.post
def Req.placeVal (q : Req) : Val :=
  match q.placement with
  | .Standalone => .ctor "Placement::Standalone" []
  | .InnerQuoted i => .struct "Placement::InnerQuoted" [("outer", .ctor "TweetId" [.nat i])]
  | .RetweetSource => .ctor "Placement::RetweetSource" []
def Req.countriesVal (q : Req) : Val := .struct "ViewerCountryMatch" q.countries
def Req.candidate (q : Req) (failed : Hydrators) : Val := .struct "PostCandidate"
  [("author", q.authorVal), ("edges", q.edgesVal), ("post", q.postVal), ("failed", hyd failed)]

/-- `RuleContext::post`. -/
def Req.postOpt (q : Req) (post : Bool) : Val := if post then .ctor "Some" [q.postVal] else .ctor "None" []
/-- A `RuleContext`, with or without the post. `for_post` and `for_post_author` build these. -/
def Req.ctx (q : Req) (post : Bool) (failed : Hydrators) : Val := .struct "RuleContext"
  [("viewer", q.features), ("author", q.authorVal), ("edges", q.edgesVal), ("quote", .ctor "None" []),
   ("post", q.postOpt post), ("failed", hyd failed),
   ("placement", q.placeVal), ("countries", q.countriesVal)]

@[de] theorem asRef_viewer (q : Req) : asRef q.viewerVal = none := by unfold Req.viewerVal; split <;> rfl
@[de] theorem typeOf_viewer (q : Req) : typeOf q.viewerVal = "Viewer" := by
  unfold Req.viewerVal; split <;> simp only [de]
@[de] theorem asRef_features (q : Req) : asRef q.features = none := rfl
@[de] theorem asRef_author (q : Req) : asRef q.authorVal = none := rfl
@[de] theorem asRef_edges (q : Req) : asRef q.edgesVal = none := rfl
@[de] theorem asRef_post (q : Req) : asRef q.postVal = none := rfl
@[de] theorem asRef_postOpt (q : Req) (b : Bool) : asRef (q.postOpt b) = none := by cases b <;> rfl
@[de] theorem asRef_place (q : Req) : asRef q.placeVal = none := by unfold Req.placeVal; split <;> rfl
@[de] theorem asRef_countries (q : Req) : asRef q.countriesVal = none := rfl
@[de] theorem asRef_ctx (q : Req) (b f) : asRef (q.ctx b f) = none := rfl
@[de] theorem typeOf_ctx (q : Req) (b f) : typeOf (q.ctx b f) = "RuleContext" := by simp only [de, Req.ctx]
@[de] theorem asRef_optNat (o : Option Nat) : asRef (optVal (o.map .nat)) = none := by cases o <;> rfl

section
variable (W : World) (n : Nat) (q : Req) (b : Bool) (f : Hydrators)

@[runs] theorem run_failed : call W (n+1) "RuleContext::failed" [q.ctx b f] = .ok (hyd f) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.ctxFailed, Req.ctx]
@[runs] theorem run_authorRaw : call W (n+1) "RuleContext::author_raw" [q.ctx b f] = .ok q.authorVal [] := by
  rw [call_eq _ rfl]; simp only [de, Src.authorRaw, Req.ctx]
@[runs] theorem run_postRaw : call W (n+1) "RuleContext::post_raw" [q.ctx b f] = .ok (q.postOpt b) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.postRaw, Req.ctx]
@[runs] theorem run_edgesRaw : call W (n+1) "RuleContext::edges_raw" [q.ctx b f] = .ok q.edgesVal [] := by
  rw [call_eq _ rfl]; simp only [de, Src.edgesRaw, Req.ctx]
@[runs] theorem run_placement : call W (n+1) "RuleContext::placement" [q.ctx b f] = .ok q.placeVal [] := by
  rw [call_eq _ rfl]; simp only [de, Src.placement, Req.ctx]
@[runs] theorem run_userId (v : Val) : call W (n+1) "Viewer::user_id" [v] = .ok (optVal ((W.viewerId v).map .nat)) [] :=
  rfl
@[runs] theorem run_viewerId : call W (n+2) "RuleContext::viewer_id" [q.ctx b f] =
    .ok (optVal ((W.viewerId q.viewerVal).map .nat)) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.viewerId, Req.ctx, Req.features]
/-- In the production build `narrow` copies the context. -/
@[runs] theorem run_narrow (r : Hydrators) :
    call W (n+1) "RuleContext::narrow" [q.ctx b f, hyd r] = .ok (q.ctx b f) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.narrow, Req.ctx]
end

/-! ### Leaves -/

/-- What a leaf reads is the set of `Visibility.lean`. -/
structure Reads (W : World) : Prop where
  user {v l} : decodeUser v = some l → W.userReads v = nodes l.requirements
  post {v l} : decodePost v = some l → W.postReads v = nodes l.requirements
/-- On the engine's context `cv`, each leaf holds when it holds on `c`. -/
structure Sees (W : World) (cv : Val) (c : Visibility.Ctx) : Prop where
  user {v l} : decodeUser v = some l → W.userHolds v cv = l.holds c
  post {v l} : decodePost v = some l → W.postHolds v cv = l.holds c

theorem all_assoc {α} {l : List (String × α)} {p : String → Bool} (h : l.all (fun e => p e.1) = true)
    {n : String} {x : α} (e : assoc n l = some x) : p n = true :=
  List.all_eq_true.1 h _ (assoc_mem e)

theorem user_val {v : Val} {l} (h : decodeUser v = some l) : asRef v = none ∧ typeOf v = "UserLeaf" := by
  have base : ∀ n x, plainCtor TimelineProof.userLeaves (.ctor n []) = some x →
      (typeOf (.ctor n []) == "UserLeaf") = true := fun n x e =>
    all_assoc (p := fun n => typeOf (.ctor n []) == "UserLeaf") (by decide +kernel) e
  unfold decodeUser at h
  split at h
  · next n a =>
    refine ⟨rfl, ?_⟩
    repeat' split at h
    all_goals first
      | (next e => subst e; simp only [de])
      | (next e _ _ => subst e; simp only [de])
      | cases h
  · unfold plainCtor at h
    split at h
    · exact ⟨rfl, by simpa using base _ _ h⟩
    · cases h
theorem post_val {v : Val} {l} (h : decodePost v = some l) : asRef v = none ∧ typeOf v = "PostLeaf" := by
  have base : ∀ n x, plainCtor TimelineProof.postLeaves (.ctor n []) = some x →
      (typeOf (.ctor n []) == "PostLeaf") = true := fun n x e =>
    all_assoc (p := fun n => typeOf (.ctor n []) == "PostLeaf") (by decide +kernel) e
  unfold decodePost at h
  split at h
  · next n a =>
    refine ⟨rfl, ?_⟩
    repeat' split at h
    all_goals first
      | (next e => subst e; simp only [de])
      | (next e _ _ => subst e; simp only [de])
      | cases h
  · unfold plainCtor at h
    split at h
    · exact ⟨rfl, by simpa using base _ _ h⟩
    · cases h

/-- A `Predicate` and the leaf it is. -/
inductive LeafV : Val → Leaf → Prop
  | user {v l} (h : decodeUser v = some l) : LeafV (.ctor "Predicate::User" [v]) (.user l)
  | post {v l} (h : decodePost v = some l) : LeafV (.ctor "Predicate::Post" [v]) (.post l)

theorem asRef_leaf {v : Val} {l : Leaf} (h : LeafV v l) : asRef v = none := by cases h <;> rfl

section
variable {W : World} (n : Nat)
@[runs] theorem run_userReads (v : Val) : call W (n+1) "UserLeaf::requirements" [v] = .ok (hyd (W.userReads v)) [] := rfl
@[runs] theorem run_postReads (v : Val) : call W (n+1) "PostLeaf::requirements" [v] = .ok (hyd (W.postReads v)) [] := rfl
@[runs] theorem run_userHolds (v c : Val) : call W (n+1) "UserLeaf::holds" [v, c] = .ok (.bool (W.userHolds v c)) [] := rfl
@[runs] theorem run_postHolds (v c : Val) : call W (n+1) "PostLeaf::holds" [v, c] = .ok (.bool (W.postHolds v c)) [] := rfl

theorem run_requirements (R : Reads W) {v : Val} {l : Leaf} (h : LeafV v l) :
    call W (n+2) "Predicate::requirements" [v] = .ok (hyd l.requirements) [] := by
  rw [call_eq _ rfl]
  cases h with
  | user h => simp only [de, runs, Src.predicateRequirements, (user_val h).1, (user_val h).2, R.user h, Leaf.requirements]
  | post h => simp only [de, runs, Src.predicateRequirements, (post_val h).1, (post_val h).2, R.post h, Leaf.requirements]

end
end DecisionProof
