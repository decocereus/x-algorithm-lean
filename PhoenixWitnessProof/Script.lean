import PhoenixWitnessProof.Player

/-!
The script of a run on full posts, and a check of it.

`script c` calls the components of `c` one after another on one request, and writes down the note of each post after each call. `walk c p` makes the same calls again. It is `true` if every call comes back and
`p` says what it left. Both are plain functions, so the kernel can evaluate them.

Neither runs `execute_stages`. That the calls are those of the runner, in its order, is what `PhoenixToFeedProof.runs` derives from `Matches`.
-/
namespace PhoenixWitnessProof
open StageProof
open StageRunner (Returns)
open WiringProof (Built phoenix)
open LateSelectionProof.Examples (V)
open PhoenixToFeedProof

/-! ## Calls that do not look back -/

section
variable {Q C α : Type}

/-- The call does the same whatever was called before it. -/
def Steady (m : M Q C Built α) : Prop := ∀ h, m h = m []

/-- What a call gives at the start of a run, if it comes back. -/
def valueOf (m : M Q C Built α) : Option α := match m [] with
  | .ok a _ => some a
  | _ => none

/-- **A call that does not look back, and comes back once, always comes back with that answer.** -/
theorem Steady.returns {m : M Q C Built α} {a : α} (s : Steady m) (e : valueOf m = some a) : Returns m a := by
  intro h
  unfold valueOf at e
  cases x : m [] with
  | ok b t =>
    rw [x] at e
    have e : b = a := Option.some.inj e
    subst e
    exact ⟨t, (s h).trans x⟩
  | _ => rw [x] at e; cases e
end

/-- Go on with an answer, if there is one. -/
def onward {α : Type} (o : Option α) (f : α → Bool) : Bool := match o with
  | some a => f a
  | none => false

theorem onward_ok {α : Type} {o : Option α} {f : α → Bool} (h : onward o f = true) : ∃ a, o = some a ∧ f a = true := by
  cases o with
  | some a => exact ⟨a, rfl, h⟩
  | none => exact absurd (show false = true from h) Bool.false_ne_true

/-! ## The calls of one request -/

/-- A Phoenix on full posts, with X's texts for the filters, the scorers and the selector. -/
abbrev FullSide := Full Float

section
variable (c : FullSide)

abbrev filtersOn : List Built := phoenix.filters.filter isOn
abbrev scorersOn : List Built := phoenix.scorers.filter isOn
abbrev lateOn : List Built := phoenix.postFilters.filter isOn

def filterCall (k : Built) (stage : String) (cs : List V) : Option (List V) := (valueOf (c.parts.filterRun k c.q₀ cs stage)).map Prod.fst
/-- `run`, and then `update_all` with its answer. -/
def scorerCall (k : Built) (cs : List V) : Option (List V) := (valueOf (c.parts.scorerRun k c.q₀ cs)).bind fun rs => valueOf (c.parts.scorerApply k cs rs)
def selectorCall (cs : List V) : Option (List V) := (valueOf (c.parts.selectorRun phoenix.selector c.q₀ cs)).map Prod.fst
def hydrateCall (cs : List V) : Option (List V) := valueOf (c.crew.hydrate c.q₀ cs)
def postCall (cs : List V) : Option (List V) := valueOf (c.crew.hydratePost c.q₀ cs)
/-- What the sources gave, joined. -/
def fetchCall : Option (List V) := (valueOf (c.G.join ((phoenix.sources.filter isOn).map (sourceCall c.q₀)))).map fun rs => rs.flatMap (·.getD [])

/-! ## The script -/

abbrev Turns := List (String × List Note)

/-- Call the components `ks` one after another, and write down the notes after each. -/
def turnsOf (call : Built → List V → Option (List V)) (rest : List V → Turns) : List Built → List V → Turns
  | [], cs => rest cs
  | k :: ks, cs => match call k cs with
    | some next => (k.type, next.map look) :: turnsOf call rest ks next
    | none => []

def lateTurns (cs : List V) : Turns := turnsOf (fun k => filterCall c k afterwards) (fun _ => []) lateOn cs
def choiceTurns (cs : List V) : Turns := match selectorCall c cs with
  | some next => (phoenix.selector.type, next.map look) :: (match postCall c next with | some post => lateTurns c post | none => [])
  | none => []
def allTurns (cs : List V) : Turns := turnsOf (fun k => filterCall c k early) (fun cs => turnsOf (scorerCall c) (choiceTurns c) scorersOn cs) filtersOn cs

/-- The posts after the hydrators. -/
def hydratedPosts : List V := ((fetchCall c).bind (hydrateCall c)).getD []

/-- **What the calls of `c` leave**, by the type of the component. -/
def script : Script where
  arrived := (hydratedPosts c).map look
  turn k := (((allTurns c (hydratedPosts c)).find? fun t => t.1 == k.type).map Prod.snd).getD []

/-! ## The check -/

variable (p : Script)

/-- The posts after a filter or the selector are those that `want` names, and each of them was there before. **They may be fewer, and in another order.** -/
def chosenAs (want : List Note) (cs next : List V) : Bool := decide (want = next.map look) && want.all fun n => (cs.map look).contains n
/-- The posts after a scorer are those before it, in the same order, with the scores of `want`. -/
def scoredAs (want : List Note) (cs next : List V) : Bool := decide (want.length = cs.length) && decide (Delivery.updateAll Note.rescore (cs.map look) (want.map some) = next.map look)
/-- The notes are as before. -/
def unchanged (cs next : List V) : Bool := decide (next.map look = cs.map look)

/-- The late filters. In the end the id of a note is the `u64` in `tweet_id`. -/
def lateWalk : List Built → List V → Bool
  | [], cs => cs.all fun v => decide (tweetOf v = some (look v).id)
  | k :: ks, cs => onward (filterCall c k afterwards cs) fun next => chosenAs (p.turn k) cs next && lateWalk ks next
/-- The late hydrators, and what follows. -/
def postWalk (cs : List V) : Bool := onward (postCall c cs) fun next => unchanged cs next && lateWalk c p lateOn next
/-- The scorers, the selector, and what follows. -/
def scoreWalk : List Built → List V → Bool
  | [], cs => onward (selectorCall c cs) fun next => chosenAs (p.turn phoenix.selector) cs next && postWalk c p next
  | k :: ks, cs => onward (scorerCall c k cs) fun next => scoredAs (p.turn k) cs next && scoreWalk ks next
/-- The filters before the scorers, and what follows. -/
def filterWalk : List Built → List V → Bool
  | [], cs => scoreWalk c p scorersOn cs
  | k :: ks, cs => onward (filterCall c k early cs) fun next => chosenAs (p.turn k) cs next && filterWalk ks next
/-- The hydrators, and what follows. -/
def fetchWalk (cs : List V) : Bool := onward (hydrateCall c cs) fun next => decide (next.map look = p.arrived) && filterWalk c p filtersOn next
/-- **All calls of one request come back, and `p` says what each left.** -/
def walk : Bool := onward (fetchCall c) (fetchWalk c p)
end

/-! ## What the check says -/

section
variable {want : List Note} {cs next : List V}

theorem chosen_ok (h : chosenAs want cs next = true) : want = next.map look ∧ ∀ n ∈ want, n ∈ cs.map look := by
  obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨of_decide_eq_true a, fun n m => List.contains_iff_mem.mp (List.all_eq_true.mp b n m)⟩

theorem scored_ok (h : scoredAs want cs next = true) : want.length = cs.length ∧ Delivery.updateAll Note.rescore (cs.map look) (want.map some) = next.map look := by
  obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨of_decide_eq_true a, of_decide_eq_true b⟩
end
end PhoenixWitnessProof
