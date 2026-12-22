import ReplyProof.Feed

/-!
The assumptions can be met, whatever the other components do.

`Pair.living` puts the two texts into a server. The join asks its sources one after the other and runs the text of `source`
for `ThunderSource`. The late hydrator runs the texts of its three functions. Every other component is any function of its
arguments under its own condition.
-/
namespace ReplyProof
open StageProof (Trace Event Leaves Fetches sourceCall)
open StageRunner (inTurn)
open WiringProof
open HydrationProof (Hyd)
variable {Q C : Type}

namespace Pair
variable (P : Pair Q C) (W : Works Q C)

/-- The text of `source`, as a future. Its history has its own call at the end. -/
def fetching (q : Q) : StageProof.M Q C Built (Option (List C)) := fun h => match P.source h q none with
  | .gave (.ok (.list vs)) _ => .ok (some (vs.map P.read)) []
  | .gave (.err _) _ => .ok none []
  | .panicked _ => .panic []
  | .never _ => .never []
  | _ => .stuck

/-- One future of the join. -/
def ask : StageProof.Val Q C Built → StageProof.M Q C Built (Option (List C))
  | .fut (.comp .source k) _ [.query q, t] => StageProof.call ⟨.comp .source k, "run", [.query q, t]⟩ <|
    if k.type = "ThunderSource" then P.fetching q
    else pure (W.source k q)
  | _ => StageProof.panic

def fetches : Fetches Q C Built := { W.fetches false with join := inTurn (P.ask W) false }

/-- The late hydrators. -/
def part (past : Trace Q C Built) (k : Built) : Hydration.Part Q C :=
  if k.type = "FollowingRepliedUsersHydrator" then .one (P.reader past) else W.hydrator k

theorem ask_quiet {k : Built} (h : k.type ≠ "ThunderSource") (q : Q) : Keeps (P.ask W (sourceCall q k)) := by
  show Keeps (StageProof.call _ (if k.type = "ThunderSource" then _ else _))
  rw [ite_eq_right h]
  exact calls _ (by simp [asksThunder, h]) (gives _)

theorem each_quiet {ks : List Built} (h : ∀ k ∈ ks, k.type ≠ "ThunderSource") (q : Q) : Keeps (StageProof.each (P.ask W) (ks.map (sourceCall q))) := by
  induction ks with
  | nil => exact gives _
  | cons k ks ih => exact (P.ask_quiet W (h k (by simp)) q).bind fun _ => (ih fun k m => h k (by simp [m])).bind fun _ => gives _

/-- **This join keeps the contract.** -/
theorem asks : P.Asks (P.fetches W) where
  quiet ks q h rs ran none_ j := (P.each_quiet W none_ q).quiet j
  once k ks q h rs ran hk none_ j := by
    obtain ⟨r, t1, _, x1, y1, e1⟩ := split (show ((P.ask W (sourceCall q k)) >>= fun v => StageProof.each (P.ask W) (ks.map (sourceCall q)) >>= fun r => pure (v :: r)) h = _ from j)
    obtain ⟨rest, t2, _, x2, y2, e2⟩ := split y1
    obtain ⟨rfl, e3⟩ := made y2
    obtain ⟨u, z, e4⟩ := called (show StageProof.call _ (if k.type = "ThunderSource" then _ else _) h = _ from x1)
    rw [ite_eq_left hk] at z
    have ⟨a, b⟩ : u = [] ∧ P.reply (P.source (h ++ [⟨.comp .source k, "run", [.query q, .tag "PipelineStage::Source"]⟩]) q none) = some r := by
      unfold fetching at z
      split at z
      · next e => injection z with z z'; exact ⟨z'.symm, by rw [e, ← z]; rfl⟩
      · next e => injection z with z z'; exact ⟨z'.symm, by rw [e, ← z]; rfl⟩
      all_goals cases z
    subst a e3 e2 e4 e1
    exact ⟨[], ⟨.comp .source k, "run", [.query q, .tag "PipelineStage::Source"]⟩, t2, r, rest, by simp, fun _ m => by simp at m, (P.each_quiet W none_ q).quiet x2, by simp [asksThunder, hk], rfl, by simpa using b⟩

theorem still : Still W.leaves (P.fetches W) := by
  constructor <;> intros <;> exact gives _

end Pair

section
open PathProof ServerProof
variable {X : Type} (P : History X Built → Pair (Query X) X) (s : Site X)

/-- `s` with the two texts in its Phoenix, and with the joined For You of `Live.joined`. -/
def Pair.living : Live X :=
  { ({ s with innerRun := fun h => { calmRun (s.inner h) with fetches := (P h).fetches (s.inner h) } } : Site X).live with
    innerPart := fun h => (P h).part (s.inner h) }.joined

variable {P s}

/-- **`Live.Sound` and `InPhoenix` hold for it.** Asked are only the conditions of the texts, that the other late components
leave the faces alone, and a type of candidates that has the fields. -/
theorem Pair.living_sound (f : ∀ h, (P h).Faithful) (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q)
    (thunder : ∀ h k q, k.type = "ThunderSource" → (s.inner h).on k q = !((P h).asked q).cached)
    (reader : ∀ h k q, k.type = "FollowingRepliedUsersHydrator" → (s.inner h).on k q = (P h).reads q)
    (others : ∀ h, ∀ k ∈ phoenix.post, k.type ≠ "FollowingRepliedUsersHydrator" → ∀ q cs o,
      ((((s.inner h).hydrator k).comp.apply q cs o).map fun c => ((P h).shown c, (P h).seen c)) = cs.map fun c => ((P h).shown c, (P h).seen c))
    (filters : ∀ h, ∀ k ∈ phoenix.postFilters, ∀ q cs, ∀ c ∈ ((s.inner h).filter k q cs).1, c ∈ cs) :
    (living P s).Sound ∧ InPhoenix P (living P s) := by
  constructor
  · refine Live.joined_sound enable (fun h => ?_) fun _ _ => RunnerComposition.sortKeys_sorts
    have o := works_obeyed_gives (s.inner h) false
    refine ⟨o.filterOn, o.scorerOn, o.selectorOn, o.sourceOn, fun _ _ => rfl, fun past k => ?_⟩
    show ((P h).part (s.inner h) past k).comp.enable = _
    unfold Pair.part
    split
    · next e => exact funext fun q => ((P h).reader_on past q).trans (reader h k q e).symm
    · exact withEnable_on _ _
  · intro h
    refine ⟨f h, (P h).still _, fun k q e => ?_, (P h).asks _, fun past k e => ?_, fun past k m e q cs o => ?_, fun k m q cs st h' r t e c hc => ?_⟩
    · rw [thunder_gate]; exact congrArg (fun b => Done.gave (.bool b) none) (thunder h k q e).symm
    · show (P h).part (s.inner h) past k = _
      exact ite_eq_left e
    · show (((P h).part (s.inner h) past k).comp.apply q cs o).map _ = _
      unfold Pair.part
      rw [ite_eq_right e]
      exact others h k m e q cs o
    · injection e with e _
      rw [← e] at hc
      exact filters h k m q cs c hc
end

end ReplyProof
