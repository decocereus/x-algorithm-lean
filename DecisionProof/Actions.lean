import DecisionProof.Step
import TimelineProof.Rules

/-!
# Actions

`complete` and `kind` on the two actions that `TimelineProof.decodeAction` reads.
-/
namespace DecisionProof
open TimelineProof (Val plainCtor decodeAction assoc)
open Visibility (Hydrators DropAs BlurReason)
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The `DropReason` of a `DropAs`. The parser keeps the last two segments of a path. -/
def reasonVal : DropAs → Val
  | .UnspecifiedReason => legacy (.ctor "FilteredReason::UnspecifiedReason" [])
  | .PossiblyUndesirable => legacy (.ctor "FilteredReason::PossiblyUndesirable" [])
  | .ContainNsfwMedia => legacy (.ctor "FilteredReason::ContainNsfwMedia" [])
  | .AuthorAccountIsInactive => legacy (.ctor "FilteredReason::AuthorAccountIsInactive" [])
  | .AuthorIsSuspended => legacy (.ctor "FilteredReason::AuthorIsSuspended" [])
  | .AuthorIsDeactivated => legacy (.ctor "FilteredReason::AuthorIsDeactivated" [])
  | .AuthorIsProtected => legacy (.ctor "FilteredReason::AuthorIsProtected" [])
  | .AuthorBlockViewer => legacy (.ctor "FilteredReason::AuthorBlockViewer" [])
  | .ViewerBlocksAuthor => legacy (.ctor "FilteredReason::ViewerBlocksAuthor" [])
  | .ViewerMutesAuthor => legacy (.ctor "FilteredReason::ViewerMutesAuthor" [])
  | .TweetIsBounced => legacy (.ctor "FilteredReason::TweetIsBounced" [])
  | .TweetIsNullcast => legacy (.ctor "FilteredReason::TweetIsNullcast" [])
  | .ExclusiveTweet => legacy (.ctor "FilteredReason::ExclusiveTweet" [])
  | .NsfwHighPrecisionSafetyResult => legacy (.ctor "FilteredReason::SafetyResult" [.struct "SafetyResult"
      [("reason", .ctor "Some" [.ctor "SafetyResultReason::NsfwHighPrecision" []]),
       ("action", .ctor "Action::Drop" [.struct "models::DropReason" []])]])
  | .NsfwViewerLoggedOut => .ctor "DropReason::NsfwViewer" [.ctor "NsfwViewerDropReason::LoggedOut" []]
  | .NsfwViewerIsUnderage => .ctor "DropReason::NsfwViewer" [.ctor "NsfwViewerDropReason::IsUnderage" []]
  | .NsfwViewerHasNoStatedAge => .ctor "DropReason::NsfwViewer" [.ctor "NsfwViewerDropReason::HasNoStatedAge" []]
  | .LocalLawsWithheld => .ctor "DropReason::LocalLawsWithheld" []
  | .TrustedFriendsTweet => .ctor "DropReason::TrustedFriendsTweet" []
where legacy (v : Val) : Val := .ctor "DropReason::Legacy" [v]

theorem asRef_reason (d : DropAs) : asRef (reasonVal d) = none := by cases d <;> rfl

theorem run_reason (W : World) (n : Nat) {a : String} {d : DropAs} (h : assoc a TimelineProof.dropReasons = some d) :
    call W (n+1) "DropAs::reason" [.ctor a []] = .ok (reasonVal d) [] := by
  have key : ∀ e ∈ TimelineProof.dropReasons, call W (n+1) "DropAs::reason" [.ctor e.1 []] = .ok (reasonVal e.2) [] := by
    simp only [TimelineProof.dropReasons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [call_eq _ rfl]; simp only [de, Src.reason, reasonVal, reasonVal.legacy])
  exact key _ (assoc_mem h)

/-- The value of a blur without an age prompt. -/
abbrev restrictionVal (r : String) : Val := .ctor "MediaRestriction::MediaInterstitial"
  [.struct "MediaInterstitial" [("reason", .ctor r [.bool true]), ("prompt", .ctor "None" [])]]

/-- The two forms of an action that `decodeAction` reads. -/
inductive ActionV : Val → Visibility.Action → Prop
  | drop {a d} (h : assoc a TimelineProof.dropReasons = some d) : ActionV (.ctor "ActionSpec::Drop" [.ctor a []]) (.drop d)
  | blur {r b} (h : assoc r TimelineProof.blurReasons = some b) :
      ActionV (.ctor "ActionSpec::MediaRestriction" [restrictionVal r]) (.media (.blur b false))
theorem actionV {v : Val} {x : Visibility.Action} (h : decodeAction v = some x) : ActionV v x := by
  unfold decodeAction at h
  split at h
  · unfold plainCtor at h; split at h
    · obtain ⟨d, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact .drop e
    · cases h
  · obtain ⟨d, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact .blur e
  · cases h

section
variable (W : World) (n : Nat) (cv : Val)
theorem run_kind_drop (v : Val) : call W (n+1) "ActionSpec::kind" [.ctor "ActionSpec::Drop" [v]] =
    .ok (.ctor "ActionKind::Drop" []) [] := by rw [call_eq _ rfl]; simp only [de, Src.actionKind]
theorem run_kind_blur (v : Val) : call W (n+1) "ActionSpec::kind" [.ctor "ActionSpec::MediaRestriction" [v]] =
    .ok (.ctor "ActionKind::MediaRestriction" []) [] := by rw [call_eq _ rfl]; simp only [de, Src.actionKind]
theorem run_severity_drop : call W (n+1) "ActionKind::severity" [.ctor "ActionKind::Drop" []] = .ok (.nat 17) [] := rfl
theorem run_severity_blur : call W (n+1) "ActionKind::severity" [.ctor "ActionKind::MediaRestriction" []] =
    .ok (.nat 10) [] := rfl
@[runs] theorem run_noReads_drop (v : Val) : call W (n+2) "ActionSpec::requirements" [.ctor "ActionSpec::Drop" [v]] =
    .ok (hyd 0) [] := by rw [call_eq _ rfl]; simp only [de, runs, Src.actionRequirements]
@[runs] theorem run_noReads_blur (v : Val) :
    call W (n+2) "ActionSpec::requirements" [.ctor "ActionSpec::MediaRestriction" [v]] =
    .ok (hyd 0) [] := by rw [call_eq _ rfl]; simp only [de, runs, Src.actionRequirements]
/-- `complete` reads no post for these actions, so it always contributes. -/
theorem run_complete_drop (q : Req) (b f) {a : String} {d : DropAs} (h : assoc a TimelineProof.dropReasons = some d) :
    call W (n+3) "ActionSpec::complete" [.ctor "ActionSpec::Drop" [.ctor a []], q.ctx b f] =
      .ok (.ctor "Some" [.ctor "Contribution::Withholding" [.ctor "Withholding::Drop" [reasonVal d]]]) [] := by
  have t : typeOf (.ctor a []) = "DropAs" := by
    have := all_assoc (p := fun n => typeOf (.ctor n []) == "DropAs") (by decide +kernel) h
    simpa using this
  rw [call_eq _ rfl]
  simp only [de, runs, Src.complete] at t ⊢
  simp only [de, runs, t, run_reason W (n+1) h, asRef_reason]
theorem run_complete_blur (q : Req) (b f) (r : String) :
    call W (n+3) "ActionSpec::complete" [.ctor "ActionSpec::MediaRestriction" [restrictionVal r], q.ctx b f] =
      .ok (.ctor "Some" [.ctor "Contribution::Media" [restrictionVal r]]) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.complete]
end
end DecisionProof
