import OuterCompositionProof.World

/-!
When the outer filters, the push source and the selector are on.

A `Works` decides this from the text of each `enable`, on a store of fields and switches of the query (`Works.on_text`). The evaluator of the filters reads the same texts from the query itself. `Agrees`
says that the store holds what the query and the world of the texts hold. Then the two give the same Boolean, and `FromText.on` is no assumption of its own.
-/
namespace OuterComposition
open ServerProof (FeedItem Query History)
open WiringProof PathProof
open RouteProof (Store Ask decided decided_sound)
open ForYou

variable {X : Type}

/-- **The store of `W` says what the world `R` of the filters says**, about two switches, one field and three other reads. -/
structure Agrees (R : OuterFilter.Reads X) (W : Works (Query X) (FeedItem X)) : Prop where
  organic : ∀ q, (W.store q).switch "EnableOrganicSameAuthorAdFilter" = .ofBool (R.flag q "EnableOrganicSameAuthorAdFilter")
  adjacent : ∀ q, (W.store q).switch "EnableAdAdjacentServedFilter" = .ofBool (R.flag q "EnableAdAdjacentServedFilter")
  bottom : ∀ q, (W.store q).field "is_bottom_request" = .ofBool q.isBottomRequest
  /-- `query.push_to_home_post_id.is_some()`, which the push source and the push filter ask. -/
  pushed : ∀ k q π, k.type = "PushToHomeSource" ∨ k.type = "PushToHomeDedupFilter" → W.other k q π = .ofBool q.pushToHomePostId.isSome
  /-- Whether the context of the request is one of the five that `AdAdjacentServedFilter` leaves alone. -/
  quiet : ∀ k q π, k.type = "AdAdjacentServedFilter" → W.other k q π = .ofBool (OuterFilter.quiet.contains (R.context q.requestContext))

/-- What is known of a query: the named switches and fields, and one answer for all else. -/
def known (organic adjacent bottom : Option Bool) (other : Option Bool) : Ask → Activation.Abs
  | .switch p => if p = "EnableOrganicSameAuthorAdFilter" then abs organic else if p = "EnableAdAdjacentServedFilter" then abs adjacent else .top
  | .field f => if f = "is_bottom_request" then abs bottom else .top
  | .other _ => abs other
where abs : Option Bool → Activation.Abs | some b => .one (.ofBool b) | none => .top

/-- The conditions for all values of these. -/
theorem decide_filters : ∀ a b c d : Bool,
    decided (known (some a) none none none) Activation.Component.OrganicSameAuthorAdFilter = some a ∧
    decided (known none none none (some a)) Activation.Component.PushToHomeDedupFilter = some a ∧
    decided (known none none none (some a)) Activation.Component.PushToHomeSource = some a ∧
    decided (known none (some b) (some c) (some d)) Activation.Component.AdAdjacentServedFilter = some (b && !c && !d) := by decide +kernel

/-- **The selector is always on**, whatever the query is and whatever else `enable` reads. -/
theorem decide_selector : (condition forYou.selector).bind (decided fun _ => .top) = some true := by decide +kernel

theorem component_of {k : Built} {type : String} (e : k.type = type) {c : Activation.Component} (h : (RouteProof.components.find? (·.name == type)) = some c) : condition k = some c := by
  unfold condition
  rw [e]
  exact h

theorem on_of {W : Works (Query X) (FeedItem X)} {q : Query X} {k : Built} {K : Ask → Activation.Abs} {b : Bool} (e : (condition k).bind (decided K) = some b)
    (has : (W.store q).Has (W.other k q) K) : W.on k q = b := by
  cases h : condition k with
  | none => rw [h] at e; cases e
  | some c => rw [h] at e; exact W.on_text k c q b h (decided_sound e has)

theorem selector_on (W : Works (Query X) (FeedItem X)) (q : Query X) : W.on forYou.selector q = true :=
  on_of decide_selector ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

section
variable {R : OuterFilter.Reads X} {W : Works (Query X) (FeedItem X)} (A : Agrees R W)
include A

theorem organic_on {k : Built} (e : k.type = "OrganicSameAuthorAdFilter") (q : Query X) : W.on k q = OuterFilter.organicOn R q := by
  refine W.on_text k _ q _ (component_of e (by decide +kernel)) (decided_sound (decide_filters _ false false false).1 ⟨fun f => ?_, fun p => ?_, fun _ => trivial⟩)
  · unfold known; dsimp only; split <;> trivial
  · unfold known; dsimp only
    split
    · next h => subst h; exact A.organic q
    · split <;> trivial

theorem pushed_on {k : Built} (e : k.type = "PushToHomeSource" ∨ k.type = "PushToHomeDedupFilter") (q : Query X) : W.on k q = q.pushToHomePostId.isSome := by
  have has : (W.store q).Has (W.other k q) (known none none none (some q.pushToHomePostId.isSome)) := by
    refine ⟨fun f => ?_, fun p => ?_, fun π => A.pushed k q π e⟩
    · unfold known; dsimp only; split <;> trivial
    · unfold known; dsimp only; split <;> first | trivial | (split <;> trivial)
  rcases e with e | e
  · exact W.on_text k _ q _ (component_of e (by decide +kernel)) (decided_sound (decide_filters _ false false false).2.2.1 has)
  · exact W.on_text k _ q _ (component_of e (by decide +kernel)) (decided_sound (decide_filters _ false false false).2.1 has)

theorem adjacent_on {k : Built} (e : k.type = "AdAdjacentServedFilter") (q : Query X) : W.on k q = OuterFilter.adjacentOn R q := by
  refine W.on_text k _ q _ (component_of e (by decide +kernel)) (decided_sound (decide_filters false _ _ _).2.2.2 ⟨fun f => ?_, fun p => ?_, fun π => A.quiet k q π e⟩)
  · unfold known; dsimp only
    split
    · next h => subst h; exact A.bottom q
    · trivial
  · unfold known; dsimp only
    split
    · trivial
    · split
      · next h => subst h; exact A.adjacent q
      · trivial

/-- **Each of the three filters is on when the text of its `enable` says so.** -/
theorem on_texts (k : Built) (f e : Bridge.Rs) (known : OuterFilter.textOf k.type = some (f, e)) (q : Query X) : OuterFilter.runEnable R e q = .gives (W.on k q) := by
  unfold OuterFilter.textOf at known
  split at known
  · next t => cases known; rw [OuterFilter.organic_on, organic_on A t]
  split at known
  · next t => cases known; rw [OuterFilter.push_on, pushed_on A (.inr t)]; rfl
  split at known
  · next t => cases known; rw [OuterFilter.adjacent_on, adjacent_on A t]
  · cases known

/-- **The push source too.** -/
theorem push_source_on (k : Built) (e : k.type = "PushToHomeSource") (q : Query X) : OuterFilter.runEnable R Activation.Src.PushToHomeSource q = .gives (W.on k q) := by
  rw [OuterSource.same_enable, OuterFilter.push_on, pushed_on A (.inl e)]; rfl
end

/-- **Any sound server becomes one with all the texts**, if the store of its For You components says what the world says. -/
theorem assembled_meets {D : OuterSource.Reads X} {W : History X Built → World D} {C : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → OuterSource.Clients} {n : Nat} {s : Live X}
    (d : s.Sound) (A : ∀ h, Agrees (W h).filters (s.outer h)) : (assembled W C n s).Sound ∧ FromTexts D W (assembled W C n s) :=
  ⟨assembled_sound d, assembled_texts fun h => on_texts (A h)⟩

end OuterComposition
