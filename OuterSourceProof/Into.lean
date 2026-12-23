import OuterSourceProof.Scope

/-!
Any server, with the seven texts in its join.

So `FromText` can be met whatever the other components do. The clients may look at the whole history and at each call before theirs.
-/
namespace OuterSource
open Bridge (Rs)
open ServerProof (FeedItem Query History)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open StageRunner (KeepsOrder Ensures inTurn inTurn_contract)
open ForYou

variable {X : Type}

/-- One future on its own, as the join of `s` runs it. -/
def alone (s : Live X) (h : History X Built) (v : StageProof.Val (Query X) (FeedItem X) Built) : Answers X := fun h' =>
  match (s.outerRun h).fetches.join [v] h' with
  | .ok [r] t => .ok r t
  | .ok _ _ => .stuck
  | .panic t => .panic t
  | .never t => .never t
  | .stuck => .stuck

/-- The future of one of the seven runs its text from the table `T`. Its call is recorded. Any other future does what it did in `s`. -/
def oneOf (T : Kind → Rs) (D : Reads X) (C : History X Built → Trace (Query X) (FeedItem X) Built → Clients) (s : Live X) (h : History X Built) :
    StageProof.Val (Query X) (FeedItem X) Built → Answers X
  | .fut (.comp .source k) n [.query q, t] => match kindOf k.type with
    | some d => StageProof.call ⟨.comp .source k, n, [.query q, t]⟩ fun h' => D.runOf (C h h') (T d) q h'
    | none => alone s h (.fut (.comp .source k) n [.query q, t])
  | v => alone s h v

/-- **Any server, with these texts in its join.** The futures run one after another, forwards or backwards. The answers stay in the order of the futures. -/
def withTexts (T : Kind → Rs) (D : Reads X) (C : History X Built → Trace (Query X) (FeedItem X) Built → Clients) (reversed : Bool) (s : Live X) : Live X := { s with
  outerRun := fun h => { s.outerRun h with fetches := { (s.outerRun h).fetches with join := inTurn (oneOf T D C s h) reversed } } }

variable {T : Kind → Rs} {D : Reads X} {C : History X Built → Trace (Query X) (FeedItem X) Built → Clients} {b : Bool} {s : Live X}

/-- **Its answers come from its own clients**, asked during this request. `FromText` only says that some clients explain an answer. -/
theorem texts_from (h : History X Built) : KeepsOrder ((withTexts T D C b s).outerRun h).fetches.join fun v r =>
    ∀ q k d, v = sourceCall q k → kindOf k.type = some d → ∃ h' t, D.runOf (C h h') (T d) q h' = .ok r t := by
  refine inTurn_contract _ _ (fun v h' r t e => ?_) b
  rintro q k d rfl known
  simp only [oneOf, known] at e
  exact StageRunner.Ensures.call (P := fun r => ∃ h' t, D.runOf (C h h') (T d) q h' = .ok r t) _ (fun h' r t e => ⟨h', t, e⟩) h' r t e

theorem texts_in : FromText T D (withTexts T D C b s) := fun h vs h' rs t e =>
  have a := texts_from h vs h' rs t e
  ⟨a.1, fun i v r hv hr q k _ d is known => let ⟨h', t, e⟩ := a.2 i v r hv hr q k d is known; ⟨C h h', h', t, e⟩⟩

/-- The change keeps `Live.Sound`. -/
theorem texts_sound (d : s.Sound) : (withTexts T D C b s).Sound where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, (d.outer h).queryOn, (d.outer h).partOn⟩
  inner := d.inner
  join h := by
    refine inTurn_contract _ _ (fun v h' r t e => ?_) b
    rintro q rfl
    simp only [oneOf, not_first] at e
    unfold alone at e
    split at e
    · next ran => injection e with e _; subst e; exact (d.join h _ _ _ _ ran).2 0 _ _ rfl rfl q rfl
    all_goals cases e
  enable := d.enable
  outerSorts := d.outerSorts
  innerSorts := d.innerSorts

/-- **So every server can have them, and then its sources pass**: `Passes` holds for the server that `withTexts` makes, seen with its wired sources. -/
theorem texts_passes (A : After s) : SharedTimeline.Passes (onlyWired (withTexts Kind.text D C b s)) := only_passes texts_in ⟨A.filters, A.selector⟩

end OuterSource
