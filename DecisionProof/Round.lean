import DecisionProof.GuardDrop
import DecisionProof.GuardBlur
import DecisionProof.TailDrop
import DecisionProof.TailBlur

/-!
# One round of `fold_from`

`round_step`: on a rule that decodes, one round does to the engine's state what `Folded.step` of
`Visibility.lean` does to the state it reads as, if the compiled guard is right about the rule.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit plainCtor decodeRule decodeAction decodeCond)
open Visibility (Hydrators Truth Folded Rule Decided Withholding Media Verdict)
set_option autoImplicit false

/-! ### Reading the engine's state -/

def readReason (v : Val) : Option Visibility.DropAs :=
  (TimelineProof.dropReasons.map (·.2)).find? fun d => beq v (reasonVal d)
theorem read_reason (d : Visibility.DropAs) : readReason (reasonVal d) = some d := by cases d <;> decide +kernel

def readWithholding : Val → Option Withholding
  | .ctor "Withholding::Drop" [v] => (readReason v).map .drop
  | _ => none
/-- A blur without an age prompt. -/
def readBlur : Val → Option Media
  | .ctor "MediaRestriction::MediaInterstitial"
      [.struct "MediaInterstitial" [("reason", .ctor r [.bool true]), ("prompt", .ctor "None" [])]] =>
    (assoc r TimelineProof.blurReasons).map fun r => .blur r false
  | _ => none
/-- `Decided`, without the metric name `by`. -/
def readDecided {α} (f : Val → Option α) : Val → Option (Decided α)
  | .struct "Decided" [("value", v), ("id", i), ("by", .str _)] =>
    match f v, plainCtor TimelineProof.ruleIds i with
    | some a, some i => some ⟨a, i⟩
    | _, _ => none
  | _ => none
def readWithheld : Val → Option Verdict
  | .ctor "Verdict::Withheld" [v] => (readDecided readWithholding v).map .Withheld
  | _ => none

/-- The engine's media slot and terminal verdict read as those of `s`, and the other slots are empty. -/
structure StateV (s : Folded) (media term : Option Val) : Prop where
  label : s.label = none
  engagement : s.engagement = none
  media : media.map (readDecided readBlur) = s.media.map some
  term : term.map readWithheld = s.terminal.map some

/-- The state as a value, with the defaults of `s`. -/
abbrev stateVal (s : Folded) (media term : Option Val) : Val :=
  foldedVal media term s.onWithholding s.onMedia s.onEngagement

theorem StateV.isSome {s : Folded} {media term} (h : StateV s media term) : media.isSome = s.media.isSome := by
  have := congrArg Option.isSome h.media; simpa using this
theorem StateV.none {s : Folded} {media term} (h : StateV s media term) (t : s.terminal = none) : term = none := by
  have := h.term; rw [t] at this; simpa using this

/-! ### Rules -/

/-- What `decodeRule` reads. -/
theorem ruleV {v : Val} {r : Rule} (h : decodeRule v = some r) : ∃ i a w x, v = ruleVal i a w x ∧
    plainCtor TimelineProof.ruleIds (.ctor i []) = some r.id ∧
    plainCtor TimelineProof.audiences (.ctor a []) = some r.audience ∧ decodeCond w = some r.cond ∧
    decodeAction x = some r.action := by
  unfold decodeRule at h
  split at h
  · next i a w x =>
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨i', hi, a', ha, w', hw, x', hx, e⟩ := h
    cases e
    have name : ∀ {α} {t : List (String × α)} {v : Val} {y : α}, plainCtor t v = some y → ∃ n, v = .ctor n [] := by
      intro α t v y e; unfold plainCtor at e; split at e
      · exact ⟨_, rfl⟩
      · cases e
    obtain ⟨i, rfl⟩ := name hi
    obtain ⟨a, rfl⟩ := name ha
    exact ⟨i, a, w, x, rfl, hi, ha, hw, hx⟩
  · cases h

def kindVal : Visibility.ActionKind → Val
  | .Appealable => .ctor "ActionKind::Appealable" [] | .Drop => .ctor "ActionKind::Drop" []
  | .Tombstone => .ctor "ActionKind::Tombstone" [] | .LabelInterstitial => .ctor "ActionKind::LabelInterstitial" []
  | .MediaRestriction => .ctor "ActionKind::MediaRestriction" []
  | .SoftIntervention => .ctor "ActionKind::SoftIntervention" []
  | .LimitedEngagement => .ctor "ActionKind::LimitedEngagement" []

/-- The compiled guard is right about a rule, on these facts. When every node that the rule reads was
read, the guard blocks no rule that holds, and an exact guard that lets the rule through is right that
it holds. Nothing is asked of a guard when a node that the rule reads failed. -/
structure GuardOK (W : World) (q : Req) (b : Bool) (c : Visibility.Ctx) (facts : BitVec 64) (v : Val) (r : Rule) :
    Prop where
  requirements : (W.compile v).requirements = r.requirements
  kind : (W.compile v).kind = kindVal r.action.kind
  keeps : c.failed &&& r.requirements = 0 → r.fires c = true → (W.compile v).blocks W q b facts = false
  exact : c.failed &&& r.requirements = 0 → (W.compile v).exact = true → (W.compile v).blocks W q b facts = false →
    r.fires c = true

/-- The guard of `Visibility.lean`, tested on `c`, is right about every rule. So it is enough that the
compiled guard tests the same. -/
theorem GuardOK.of_guard {W : World} {q : Req} {b : Bool} {c : Visibility.Ctx} {facts : BitVec 64} {v : Val} {r : Rule}
    (hr : (W.compile v).requirements = r.requirements) (hk : (W.compile v).kind = kindVal r.action.kind)
    (he : (W.compile v).exact = r.guard.exact) (hb : (W.compile v).blocks W q b facts = !r.guard.passes c) :
    GuardOK W q b c facts v r where
  requirements := hr
  kind := hk
  keeps _ f := by rw [hb, (Visibility.guard_sound r c).1 f]; rfl
  exact _ e p := by rw [hb] at p; exact (Visibility.guard_sound r c).2 (he ▸ e) (by simpa using p)

/-- A skipped rule would have changed nothing. -/
theorem skip_step {W : World} {q : Req} {b : Bool} {c : Visibility.Ctx} {facts : BitVec 64} {v : Val} {r : Rule}
    (G : GuardOK W q b c facts v r) (s : Folded) {sup : Bool} (hs : sup = s.suppresses r.action.kind)
    (h : skips W (W.compile v) q b facts c.failed sup = true) : s.step c r (r.truth c) = s := by
  have blocked : c.failed &&& r.requirements = 0 → (W.compile v).blocks W q b facts = true →
      s.step c r (r.truth c) = s := by
    intro z k
    have : r.fires c = false := by
      cases f : r.fires c
      · rfl
      · rw [G.keeps z f] at k; cases k
    rw [Visibility.truth_settled z, this]; exact Visibility.step_no ..
  unfold skips at h
  split at h
  · next z =>
    have z' : c.failed &&& r.requirements = 0 := by rw [z]; simp
    rcases Bool.or_eq_true .. ▸ h with k | k
    · exact blocked z' k
    · refine Visibility.step_suppressed (fun d f => ?_) (hs ▸ k)
      rw [Visibility.truth_settled z']; split <;> simp
  · rw [G.requirements] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact blocked h.1 h.2
end DecisionProof
