import TimelineProof.Rules

/-! The published text of both levels is the tables of `Visibility.lean`. The kernel evaluates it. -/
namespace TimelineProof

kernel_eq home_level : level "SafetyLevel::TimelineHome" = some Visibility.TIMELINE_HOME

kernel_eq recommendations_level :
  level "SafetyLevel::TimelineHomeRecommendations" = some Visibility.TIMELINE_HOME_RECOMMENDATIONS

/-- `Audience::condition`. Its arms write the enum as `Self`. -/
def audienceCond (name : String) : Option Visibility.Cond := do
  let G ← link ruleCtx [Src.nonAuthors, Src.nonFollowers]
  decodeCond (← fnOf G Src.condition [.ctor ("Self::" ++ name) []])

theorem audience_source :
    audienceCond "Everyone" = some (Visibility.Audience.cond .Everyone) ∧
    audienceCond "NonAuthors" = some (Visibility.Audience.cond .NonAuthors) ∧
    audienceCond "NonFollowers" = some (Visibility.Audience.cond .NonFollowers) ∧
    audienceCond "OnlyAuthor" = some (Visibility.Audience.cond .OnlyAuthor) :=
  ⟨rfl, rfl, rfl, rfl⟩

end TimelineProof
