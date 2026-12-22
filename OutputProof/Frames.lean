import OutputProof.Marshal

/-! The entries of frames and surveys, from the text of their marshallers. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}
namespace Outside
variable (O : Outside X)

def frameFile : World X := O.file
  [("ENTRY_NAMESPACE_FRAME", Src.frameNamespace)]
  ([("frame_entry_id", Src.frameEntryId, O.file [("ENTRY_NAMESPACE_FRAME", Src.frameNamespace)] [])])

theorem frame_checks : O.frameFile.checks = O.checks := rfl
theorem frame_const (p : String) : O.frameFile.const p =
    match lookup p [("ENTRY_NAMESPACE_FRAME", (.str "frame" : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "ENTRY_NAMESPACE_FRAME" = p
  · subst h0; rfl
  simp only [frameFile, file, lookup, h0, ite_false]
theorem frame_call (f : String) (as : List (V X)) : O.frameFile.call f as =
    match lookup f ([("frame_entry_id", Src.frameEntryId, O.file [("ENTRY_NAMESPACE_FRAME", Src.frameNamespace)] [])]) with | .some (r, W) => run W r as | .none => O.reach f as := rfl

/-- `marshal_frame`. A frame is named after `post`, or else after the page and its own number. -/
theorem frame_makes (f : Entry.Frame) (sort page : Int) (post : Option String) :
    Makes (run O.frameFile Src.marshalFrame [ServerProof.frameV f, .int sort, .int page, optV .str post])
      (match post with
        | some p => s!"frame-{Entry.slug f.route}-{p}"
        | none => s!"frame-{Entry.slug f.route}-{page}-{f.occurrence}") sort { frame := some f.payload } := by
  have slug : swapChar '/' '-' (trimStart '/' f.route) = Entry.slug f.route := by simp [swapChar, trimStart, Entry.slug]
  cases post <;> refine makes_of rfl ?_ rfl <;> rw [← slug] <;> glue <;> rfl

def surveyFile : World X := O.file [("ENTRY_ID", Src.surveyId)] []

theorem survey_makes (sort : Int) (language : String) (served : Nat) :
    Makes (run O.surveyFile Src.marshalSurvey [.int sort, .str language, .nat served]) "relevanceprompt-feed-survey-prompt" sort {} :=
  makes_of rfl rfl rfl


end Outside
end OutputProof
