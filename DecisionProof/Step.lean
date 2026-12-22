import DecisionProof.Values

/-!
# `Decision::step`

The two kinds of action that the ranking levels use: a drop, and a blur.
-/
namespace DecisionProof
open TimelineProof (Val Env assoc unit)
open Visibility (Hydrators Truth)
set_option autoImplicit false
set_option maxHeartbeats 1000000

@[de] theorem asRef_opt (o : Option Val) : asRef (optVal o) = none := by cases o <;> rfl

/-- `Decision`, with no label interstitial and no engagement limit. -/
abbrev decisionVal (media : Option Val) (w m e : Hydrators) : Val := .struct "Decision"
  [("label_interstitial", .ctor "None" []), ("media", optVal media), ("engagement", .ctor "None" []),
   ("defaults", .struct "Defaults" [("withholding", hyd w), ("media", hyd m), ("engagement", hyd e)])]
abbrev filledVal (media : Bool) : Val := .struct "Filled"
  [("label_interstitial", .bool false), ("media", .bool media), ("engagement", .bool false)]
abbrev outcomeVal (t : Option Val) (changed : Bool) : Val := .struct "StepOutcome"
  [("terminal", optVal t), ("changed", .bool changed)]
abbrev decidedVal (v : Val) (i by_ : String) : Val := .struct "Decided"
  [("value", v), ("id", .ctor i []), ("by", .str by_)]
def dropKind : Val := .ctor "ActionKind::Drop" []
def blurKind : Val := .ctor "ActionKind::MediaRestriction" []

section
variable (W : World) (n : Nat)

@[runs] theorem run_filled (o : Option Val) (w m e : Hydrators) :
    call W (n+2) "Decision::filled" [decisionVal o w m e] = .ok (filledVal o.isSome) [] := by
  rw [call_eq _ rfl]; cases o <;> simp only [de, Src.filled]
@[runs] theorem run_filled_none (w m e : Hydrators) :
    call W (n+2) "Decision::filled" [decisionVal none w m e] = .ok (filledVal false) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.filled]
@[runs] theorem run_filled_some (v : Val) (w m e : Hydrators) :
    call W (n+2) "Decision::filled" [decisionVal (some v) w m e] = .ok (filledVal true) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.filled]
@[runs] theorem run_suppressed_drop (b : Bool) :
    call W (n+1) "ActionKind::suppressed_by" [.ctor "ActionKind::Drop" [], filledVal b] = .ok (.bool false) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.suppressedBy]
@[runs] theorem run_suppressed_blur (b : Bool) :
    call W (n+1) "ActionKind::suppressed_by" [.ctor "ActionKind::MediaRestriction" [], filledVal b] = .ok (.bool b) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.suppressedBy]
@[runs] theorem run_admits_drop (b : Bool) :
    call W (n+2) "ActionKind::admits_defaults" [.ctor "ActionKind::Drop" [], filledVal b] = .ok (.bool true) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.admitsDefaults]
@[runs] theorem run_admits_blur (b : Bool) :
    call W (n+2) "ActionKind::admits_defaults" [.ctor "ActionKind::MediaRestriction" [], filledVal b] =
      .ok (.bool !b) [] := by
  have h : ∀ x, project "media" (filledVal x) = some (.bool x) := fun _ => rfl
  rw [call_eq _ rfl]
  cases b <;> simp only [de, runs, Src.admitsDefaults] <;> simp only [de]
@[runs] theorem run_bucket_drop : call W (n+1) "ActionKind::bucket" [.ctor "ActionKind::Drop" []] =
    .ok (.ctor "Bucket::Withholding" []) [] := by rw [call_eq _ rfl]; simp only [de, Src.bucket]
@[runs] theorem run_bucket_blur : call W (n+1) "ActionKind::bucket" [.ctor "ActionKind::MediaRestriction" []] =
    .ok (.ctor "Bucket::Media" []) [] := by rw [call_eq _ rfl]; simp only [de, Src.bucket]
@[runs] theorem run_admit_drop (w m e f : Hydrators) : call W (n+2) "Defaults::admit"
    [.struct "Defaults" [("withholding", hyd w), ("media", hyd m), ("engagement", hyd e)],
     .ctor "Bucket::Withholding" [], hyd f] =
    .ok unit [.struct "Defaults" [("withholding", hyd (w ||| f)), ("media", hyd m), ("engagement", hyd e)]] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.admit, unit]
@[runs] theorem run_admit_blur (w m e f : Hydrators) : call W (n+2) "Defaults::admit"
    [.struct "Defaults" [("withholding", hyd w), ("media", hyd m), ("engagement", hyd e)],
     .ctor "Bucket::Media" [], hyd f] =
    .ok unit [.struct "Defaults" [("withholding", hyd w), ("media", hyd (m ||| f)), ("engagement", hyd e)]] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.admit, unit]

/-! ### `step` -/

/-- What a rule contributes when it resolves to true. -/
abbrev withholdingVal (v : Val) : Val := .ctor "Contribution::Withholding" [v]
abbrev blurVal (v : Val) : Val := .ctor "Contribution::Media" [v]

/-- A drop that is not certain is recorded among the defaults. -/
def dropped (t : Truth) (w : Hydrators) : Hydrators := match t with | .unknown _ f => w ||| f | _ => w
/-- `Defaults` admits a blur only while no blur is chosen. -/
def blurred (t : Truth) (o : Option Val) (m : Hydrators) : Hydrators :=
  match t, o with | .unknown _ f, none => m ||| f | _, _ => m
/-- Whether `step` says that it changed anything. -/
def changedBy (t : Truth) : Bool := match t with | .yes => true | .no => false | .unknown d f => d || !decide (f = 0)

/-- `run_resolves`, on each form of a truth value. -/
@[runs] theorem run_resolves_yes : call W (n+1) "Truth::resolves_true" [.ctor "Truth::True" []] = .ok (.bool true) [] :=
  run_resolves W n .yes
@[runs] theorem run_resolves_no : call W (n+1) "Truth::resolves_true" [.ctor "Truth::False" []] = .ok (.bool false) [] :=
  run_resolves W n .no
@[runs] theorem run_resolves_unknown (d : Bool) (f : Hydrators) : call W (n+1) "Truth::resolves_true"
    [.struct "Truth::Unknown" [("default", .bool d), ("failed", hyd f)]] = .ok (.bool d) [] :=
  run_resolves W n (.unknown d f)
end
end DecisionProof
