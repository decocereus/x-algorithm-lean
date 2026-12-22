import WiringProof.Published

/-!
Is a component on? The text says so.

`Works.on` is the answer of the text where the text gives a Boolean. Here is why that is every query. `RouteProof` gives
a query values of any kind, so a field that Rust declares as `bool` could hold a list, and then `enable` gives no
Boolean. `Works.Typed` rules that out for the reads in `needs`, which the kernel finds: with Booleans there, each of
the texts gives a Boolean, whatever everything else is (`typed_decides`). So `on` is not free at all
(`Works.Typed.exact`), and two components that read one field or switch see one value.

`tyAt` is `RouteProof.possAt` with one more set of values, the Booleans.
-/
namespace EnableProof
open Bridge (Rs)
open RouteProof Activation

/-- A set of values: none, one, the Booleans or all. -/
inductive Ty
  | bot
  | one (v : V)
  | bool
  | top
  deriving DecidableEq

def isBool : V → Bool
  | .lit (.bool _) => true
  | _ => false

theorem isBool_iff {v : V} : isBool v = true ↔ ∃ b, v = .ofBool b := by
  constructor
  · intro h
    unfold isBool at h
    split at h
    · exact ⟨_, rfl⟩
    · cases h
  · rintro ⟨b, rfl⟩; rfl

def Ty.has : Ty → V → Prop
  | .bot, _ => False
  | .one w, v => v = w
  | .bool, v => isBool v = true
  | .top, _ => True

/-- Nothing but Booleans. -/
def Ty.isBool : Ty → Bool
  | .bot | .bool => true
  | .one v => EnableProof.isBool v
  | .top => false

theorem Ty.isBool_has {a : Ty} {v : V} (h : a.isBool = true) (x : a.has v) : EnableProof.isBool v = true := by
  cases a with
  | bot => cases x
  | one w => cases x; exact h
  | bool => exact x
  | top => cases h

def Ty.join (a b : Ty) : Ty :=
  if a = .bot then b else if b = .bot then a else if a = b then a else if a.isBool && b.isBool then .bool else .top

theorem Ty.join_has {a b : Ty} {v : V} (h : a.has v ∨ b.has v) : (a.join b).has v := by
  unfold Ty.join
  split
  · rename_i e; subst e; exact h.resolve_left id
  · split
    · rename_i e; subst e; exact h.resolve_right id
    · split
      · rename_i e; subst e; exact h.elim id id
      · split
        · rename_i e
          rw [Bool.and_eq_true] at e
          exact h.elim (Ty.isBool_has e.1) (Ty.isBool_has e.2)
        · trivial

/-- What an expression may give, what it may `return`, and whether it may leave the fragment. -/
structure TO where
  val : Ty
  ret : Ty
  stuck : Bool
  deriving DecidableEq

def TO.has (a : TO) : O → Prop
  | .val v => a.val.has v
  | .ret v => a.ret.has v
  | .stuck => a.stuck = true

abbrev TO.pure (a : Ty) : TO := ⟨a, .bot, false⟩
def TO.join (a b : TO) : TO := ⟨a.val.join b.val, a.ret.join b.ret, a.stuck || b.stuck⟩
def TO.bind (a : TO) (f : Ty → TO) : TO :=
  if a.val = .bot then a else ⟨(f a.val).val, a.ret.join (f a.val).ret, a.stuck || (f a.val).stuck⟩
def TO.finish (a : TO) : TO := ⟨a.val.join a.ret, .bot, a.stuck⟩

/-- Follow the branches that `p` allows. -/
def Ty.branch (a : Ty) (p : V → Bool) (x y : TO) : TO :=
  match a with
  | .one v => if p v then x else y
  | _ => x.join y

theorem TO.join_has {a b : TO} {o : O} (h : a.has o ∨ b.has o) : (a.join b).has o := by
  cases o with
  | val v => exact Ty.join_has h
  | ret v => exact Ty.join_has h
  | stuck => simpa [TO.join, TO.has] using h

theorem TO.bind_has {a : TO} {o : O} {f : Ty → TO} {g : V → O} (h : a.has o) (k : ∀ v, a.val.has v → (f a.val).has (g v)) :
    (a.bind f).has (o.bind g) := by
  unfold TO.bind
  split
  · rename_i e
    cases o with
    | val v => rw [TO.has, e] at h; cases h
    | ret v => exact h
    | stuck => exact h
  · cases o with
    | val v =>
      have := k v h
      show TO.has _ (g v)
      cases e : g v <;> rw [e] at this
      · exact this
      · exact Ty.join_has (.inr this)
      · simp only [TO.has] at this ⊢; rw [this, Bool.or_true]
    | ret v => exact Ty.join_has (.inl h)
    | stuck => simp only [O.bind, TO.has] at h ⊢; rw [h, Bool.true_or]

theorem TO.finish_has {a : TO} {o : O} (h : a.has o) : a.finish.has o.finish := by
  cases o with
  | val v => exact Ty.join_has (.inl h)
  | ret v => exact Ty.join_has (.inr h)
  | stuck => exact h

theorem Ty.branch_has {a : Ty} {v : V} {p : V → Bool} {x y : TO} {s t : O} (h : a.has v) (hx : p v = true → x.has s)
    (hy : p v = false → y.has t) : (a.branch p x y).has (if p v then s else t) := by
  have both : (x.join y).has (if p v then s else t) := by
    cases e : p v
    · exact TO.join_has (.inr (hy e))
    · exact TO.join_has (.inl (hx e))
  cases a with
  | bot => cases h
  | one w =>
    cases h
    unfold Ty.branch
    cases e : p v
    · simpa [e] using hy e
    · simpa [e] using hx e
  | bool => exact both
  | top => exact both

abbrev TEnv := List (String × Ty)

def findT (x : String) : TEnv → Ty
  | [] => .top
  | (y, v) :: s => if y = x then v else findT x s

def Fits : TEnv → Env → Prop
  | [], [] => True
  | (x, a) :: s, (y, v) :: t => x = y ∧ a.has v ∧ Fits s t
  | _, _ => False

theorem Fits.find {x : String} (d : V) : ∀ {s : TEnv} {t : Env}, Fits s t → (findT x s).has ((Activation.find x t).getD d)
  | [], [], _ => trivial
  | (y, a) :: s, (_, v) :: t, ⟨rfl, h, r⟩ => by
    simp only [findT, Activation.find]
    split
    · exact h
    · exact Fits.find d r

/-- `f` in `View.via f a` gives Booleans only: `is_empty`, `> 0`, `contains`, `any`, and the read of a switch, which
always leaves the value open here. -/
def tests : Rs → Bool
  | .bin ">" _ (.int 0 _) => true
  | .mcall _ m .nil .nil => m = "is_empty"
  | .mcall _ "get" .nil (.cons (.path _) .nil) => true
  | .mcall _ m .nil (.cons _ .nil) => m = "contains" || m = "any"
  | _ => false

theorem tests_bool {e a : Rs} {f : V → Option V} (h : tests e = true) (k : view program.defaults e = .via f a) (v w : V)
    (x : f v = some w) : isBool w = true := by
  unfold tests at h
  split at h
  · simp only [view] at k
    cases k
    unfold positiveV at x
    split at x <;> cases x <;> rfl
  · rename_i m
    have m := of_decide_eq_true h
    subst m
    simp only [view, ite_true] at k
    cases k
    unfold isEmptyV at x
    split at x <;> cases x <;> rfl
  · simp only [view] at k
    cases k
    simp only [program] at x
    split at x <;> cases x
  · rename_i a' m b no
    have m' : m = "contains" ∨ m = "any" := by simpa using h
    have key : f = onEmpty (.ofBool false) := by
      rcases m' with rfl | rfl <;> unfold view at k <;> split at k <;> simp_all
      all_goals (split at k <;> simp_all)
    subst key
    unfold onEmpty at x
    split at x <;> cases x <;> rfl
  · cases h

/-- What `eval` may give at the place `π`, if the oracle answers as `A` says. -/
def tyAt (A : List Nat → Ty) : Nat → String → List Nat → TEnv → Rs → TO
  | 0, _, _, _, _ => ⟨.bot, .bot, true⟩
  | n+1, φ, π, σ, e =>
    let yes : TO := .pure (.one (.ofBool true))
    let no : TO := .pure (.one (.ofBool false))
    match view program.defaults e with
    | .known v => .pure (.one v)
    | .var x => .pure (findT x σ)
    | .and a b => (tyAt A n φ (0 :: π) σ a).bind fun v => v.branch V.truth (tyAt A n φ (1 :: π) σ b) no
    | .or a b => (tyAt A n φ (0 :: π) σ a).bind fun v => v.branch V.truth yes (tyAt A n φ (1 :: π) σ b)
    | .not a => (tyAt A n φ (0 :: π) σ a).bind fun v => v.branch V.truth no yes
    | .ite c t f => (tyAt A n φ (0 :: π) σ c).bind fun v =>
        v.branch V.truth (tyAt A n φ (1 :: π) σ t) (tyAt A n φ (2 :: π) σ f)
    | .same a => tyAt A n φ (0 :: π) σ a
    | .ret a => (tyAt A n φ (0 :: π) σ a).bind fun v => ⟨.bot, v, false⟩
    | .letS x a r => (tyAt A n φ (0 :: π) σ a).bind fun v => tyAt A n φ (1 :: π) ((x, v) :: σ) r
    | .seq a r => (tyAt A n φ (0 :: π) σ a).bind fun _ => tyAt A n φ (1 :: π) σ r
    | .touch x _ r => tyAt A n φ (1 :: π) ((x, .top) :: σ) r
    | .via f a => (tyAt A n φ (0 :: π) σ a).bind fun v => .pure (match v with
        | .one w => match f w with | some u => .one u | none => A π
        | _ => if tests e && (A π).isBool then .bool else .top)
    | .filter a x b => (tyAt A n φ (0 :: π) σ a).bind fun _ =>
        -- The closure is skipped if there is nothing to filter.
        (TO.pure .top).join ((tyAt A n φ (1 :: π) ((x, .top) :: σ) b).bind fun _ => .pure .top)
    | .call f a => (tyAt A n φ (0 :: π) σ a).bind fun v =>
        match program.helper φ f with
        | none => .pure (A π)
        | some (ψ, b) => v.branch (· = .query) (tyAt A n ψ (1 :: π) [("query", .one .query)] b).finish (.pure (A π))
    | .method a m => (tyAt A n φ (0 :: π) σ a).bind fun v =>
        match program.method m with
        | none => .pure (A π)
        | some b => v.branch (· = .query) (tyAt A n "query" (1 :: π) [("self", .one .query)] b).finish (.pure (A π))
    | .free => .pure (A π)
    | .stuck => ⟨.bot, .bot, true⟩

/-- `eval` ends in an outcome that `tyAt` allows. -/
theorem tyAt_sound {A : List Nat → Ty} {ρ : List Nat → V} (fits : ∀ π, (A π).has (ρ π)) :
    ∀ (n : Nat) (φ : String) (π : List Nat) (s : TEnv) (σ : Env) (e : Rs), Fits s σ →
      (tyAt A n φ π s e).has (eval program ρ n φ π σ e) := by
  intro n
  induction n with
  | zero => intros; simp [tyAt, eval, TO.has]
  | succ n ih =>
    intro φ π s σ e hs
    simp only [tyAt, eval]
    cases w : view program.defaults e with
    | known v => rfl
    | var x => exact hs.find _
    | and a b =>
      exact TO.bind_has (ih φ _ s σ a hs) fun v hv =>
        Ty.branch_has hv (fun _ => ih φ _ s σ b hs) fun _ => rfl
    | or a b =>
      exact TO.bind_has (ih φ _ s σ a hs) fun v hv =>
        Ty.branch_has hv (fun _ => rfl) fun _ => ih φ _ s σ b hs
    | not a =>
      refine TO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      have := Ty.branch_has (p := V.truth) (s := .val (.ofBool false)) (t := .val (.ofBool true))
        (x := .pure (.one (.ofBool false))) (y := .pure (.one (.ofBool true))) hv (fun _ => rfl) (fun _ => rfl)
      cases h : v.truth <;> simpa [h] using this
    | ite c t f =>
      exact TO.bind_has (ih φ _ s σ c hs) fun v hv =>
        Ty.branch_has hv (fun _ => ih φ _ s σ t hs) fun _ => ih φ _ s σ f hs
    | same a => exact ih φ _ s σ a hs
    | ret a => exact TO.bind_has (ih φ _ s σ a hs) fun v hv => hv
    | letS x a r => exact TO.bind_has (ih φ _ s σ a hs) fun v hv => ih φ _ _ _ r ⟨rfl, hv, hs⟩
    | seq a r => exact TO.bind_has (ih φ _ s σ a hs) fun v _ => ih φ _ s σ r hs
    | touch x m r => exact ih φ _ _ _ r ⟨rfl, trivial, hs⟩
    | via f a =>
      refine TO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      have rest : (if tests e && (A π).isBool then Ty.bool else .top).has ((f v).getD (ρ π)) := by
        split
        · rename_i t
          rw [Bool.and_eq_true] at t
          cases x : f v with
          | none => exact Ty.isBool_has t.2 (fits π)
          | some u => exact tests_bool t.1 w v u x
        · trivial
      revert hv
      cases (tyAt A n φ (0 :: π) s a).val with
      | bot => exact False.elim
      | one u =>
        intro hv
        cases hv
        cases x : f v with
        | none => simp only [x]; exact fits π
        | some u => simp only [x]; rfl
      | bool => intro _; exact rest
      | top => intro _; exact rest
    | filter a x b =>
      refine TO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      split
      · exact TO.join_has (.inl trivial)
      · refine TO.join_has (.inr (TO.bind_has (ih φ _ _ _ b ⟨rfl, trivial, hs⟩) fun k _ => ?_))
        split <;> trivial
    | call f a =>
      refine TO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      rw [ite_eq_right (show ¬program.given f = true from Bool.false_ne_true)]
      cases program.helper φ f with
      | none => exact fits π
      | some r =>
        obtain ⟨ψ, b⟩ := r
        simp only
        rw [ite_decide]
        exact Ty.branch_has (p := fun v => decide (v = .query)) hv
          (fun _ => TO.finish_has (ih ψ _ _ _ b ⟨rfl, rfl, trivial⟩)) fun _ => fits π
    | method a m =>
      refine TO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      cases program.method m with
      | none => exact fits π
      | some b =>
        simp only
        rw [ite_decide]
        exact Ty.branch_has (p := fun v => decide (v = .query)) hv
          (fun _ => TO.finish_has (ih "query" _ _ _ b ⟨rfl, rfl, trivial⟩)) fun _ => fits π
    | free => exact fits π
    | stuck => rfl

/-- With Booleans for the reads `ks`, the text of `c` gives a Boolean, whatever the other reads give. -/
def booleanFrom (ks : List Ask) (c : Component) : Bool :=
  let o := (tyAt (fun π => if asks c π ∈ ks then .bool else .top) depth c.file [] [("query", .one .query)]
    (bodyOf c.enable)).finish
  !o.stuck && o.val.isBool

theorem booleanFrom_sound {ks : List Ask} {c : Component} (h : booleanFrom ks c = true) {s : Store} {other : List Nat → V}
    (typed : ∀ a ∈ ks, isBool (s.answer other a) = true) : ∃ b, s.enabled other c = some b := by
  have fits : ∀ π, (if asks c π ∈ ks then Ty.bool else .top).has (s.oracle other c π) := by
    intro π
    split
    · rename_i m
      have := typed _ m
      unfold Store.oracle
      unfold Store.answer at this
      cases x : asks c π <;> rw [x] at this <;> exact this
    · trivial
  have key := TO.finish_has (tyAt_sound fits depth c.file [] [("query", .one .query)] [("query", .query)] (bodyOf c.enable)
    ⟨rfl, rfl, trivial⟩)
  simp only [booleanFrom, Bool.and_eq_true, Bool.not_eq_true'] at h
  unfold Store.enabled Activation.enabled
  generalize eval program (s.oracle other c) depth c.file [] [("query", .query)] (bodyOf c.enable) = o at key ⊢
  cases o with
  | stuck => exact absurd (h.1.symm.trans key) Bool.false_ne_true
  | val v => obtain ⟨b, rfl⟩ := isBool_iff.mp (Ty.isBool_has h.2 key); exact ⟨b, rfl⟩
  | ret v => obtain ⟨b, rfl⟩ := isBool_iff.mp (Ty.isBool_has h.2 key); exact ⟨b, rfl⟩

/-- Those of all reads that have to be Boolean: each is dropped if the text gives a Boolean without it. -/
def needs (c : Component) : List Ask :=
  (reads c).foldl (fun ks a => let less := ks.filter (· ≠ a); if booleanFrom less c then less else ks) (reads c).eraseDups

/-- **Every text decides.** With Booleans for `needs c`, the `enable` of `c` gives a Boolean on every query. -/
theorem typed_decides : components.all (fun c => booleanFrom (needs c) c) = true := by decide +kernel

/-- The fields and switches that have to be Boolean, over all components. `checks/PipelineWiring.py` finds each declared
as `bool`. -/
def needed : List String × List String :=
  let all := (components.flatMap needs).eraseDups
  (all.filterMap fun | .field f => some f | _ => none, all.filterMap fun | .switch p => some p | _ => none)

theorem needed_names : needed = (["who_to_follow_eligible", "feed_survey_eligible", "is_shadow_traffic", "has_cached_posts",
      "exclude_videos", "video_carousel_eligible"],
    ["EnableUrtMigrationComponents", "EnableRanking", "EnablePrompts", "EnableOrganicSameAuthorAdFilter",
      "EnableAdsInjectionLogging", "EnableAdsFunnelTrace", "EnablePublishSeenIdsToKafka",
      "EnableVideoCarouselCandidatesLogging", "EnablePageLogging", "EnableScoringSequenceHydration",
      "EnableRetrievalSequenceHydration", "EnableMutualFollowJaccardHydration", "EnableViewerColdStart",
      "EnableVideoCarouselCtrModel", "EnableExplicitEngagementSignals", "EnableImplicitEngagementSignals",
      "EnableVideoCarouselSeeLessOften", "EnableVideoCarouselSeenFilter", "EnablePopularPostsSource",
      "EnablePhoenixOonReplies", "EnableAuthorEngagementCountsHydration", "ViewerZeroFavCodivertIsTreatment",
      "EnableSimclustersSource", "EnableFavHoldout", "EnablePageDecodeRerank", "EnablePageRlExploration",
      "EnableFollowingRepliedUsersFacepile", "EnableImmersiveEngagementCounts",
      "EnablePhoenixRequestCacheSideEffect"]) := by decide +kernel

end EnableProof

namespace WiringProof
open RouteProof Activation EnableProof
variable {Q C : Type}

/-- The values of a query have the types that Rust gives them, where it matters: the reads in `needs` and the hook
`is_debug_request` are Booleans. Nothing is said about which Booleans. -/
structure Works.Typed (W : Works Q C) : Prop where
  reads : ∀ k c q, condition k = some c → ∀ a ∈ needs c, isBool ((W.store q).answer (W.other k q) a) = true
  debug : ∀ q, isBool ((W.store q).field "is_debug_request") = true

/-- **`on` is not free.** On every query it is what the text of `enable` gives. -/
theorem Works.Typed.exact {W : Works Q C} (T : W.Typed) {k : Built} {c : Component} (h : condition k = some c) (q : Q) :
    (W.store q).enabled (W.other k q) c = some (W.on k q) := by
  obtain ⟨b, e⟩ := booleanFrom_sound (List.all_eq_true.mp typed_decides c (condition_mem h)) (T.reads k c q h)
  rw [e, W.on_text k c q b h e]

/-- No choice is left: two `Works` for the same queries, with the same answers outside of them, have the same conditions. -/
theorem Works.Typed.unique {W W' : Works Q C} (T : W.Typed) (store : W'.store = W.store) (other : W'.other = W.other)
    {k : Built} {c : Component} (h : condition k = some c) (q : Q) : W'.on k q = W.on k q :=
  W'.on_text k c q _ h (by rw [store, other]; exact T.exact h q)

/-- The hook of Phoenix gives the field of the query. -/
theorem Works.Typed.flag_exact {W : Works Q C} (T : W.Typed) (q : Q) :
    (W.store q).field "is_debug_request" = .ofBool (W.flag "is_debug_request" q) := by
  obtain ⟨b, e⟩ := isBool_iff.mp (T.debug q)
  rw [e, W.flag_store _ q b e]

/-- `Typed` is needed: if the field `has_cached_posts` held something else than a Boolean, `CachedPostsSource` would be open.
By `exact` a condition can be open only in this way. -/
theorem untyped_is_open :
    Store.enabled ⟨fun _ => .other, fun _ => .other⟩ (fun _ => .other) Component.CachedPostsSource = none := by
  decide +kernel

/-- **No component is there twice.** So what `Works` says of a component is about one place in the pipeline. -/
theorem components_distinct : pipelines.all (fun w => decide ((w.stages.flatMap (·.2)).map (·.type)).Nodup) = true := by
  decide +kernel

end WiringProof
