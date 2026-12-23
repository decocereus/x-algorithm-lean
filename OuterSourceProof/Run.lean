import OuterSourceProof.Texts
import OuterSourceProof.PushText
import OuterSourceProof.FrameText
import PathProof.Source

/-!
All seven sources in one table, and the default method `Source::run` around them.
-/
namespace OuterSource
open ForYou
open Bridge (Rs)
set_option maxRecDepth 100000

/-- The types of the seven sources. -/
inductive Kind | ads | who | prompts | push | strato | direct | survey
  deriving DecidableEq, Repr

def Kind.type : Kind → String
  | .ads => "AdsSource" | .who => "WhoToFollowSource" | .prompts => "PromptsSource" | .push => "PushToHomeSource"
  | .strato => "JetfuelFrameSource" | .direct => "JetfuelDirectFrameSource" | .survey => "FeedSurveySource"

def Kind.text : Kind → Rs
  | .ads => Src.adsSource | .who => Src.whoSource | .prompts => Src.promptsSource | .push => Src.pushSource
  | .strato => Src.frameSource | .direct => Src.directSource | .survey => Src.surveySource

def Kind.reply : Kind → Clients → Asked → Reply
  | .ads => OuterSource.ads | .who => OuterSource.who | .prompts => OuterSource.prompts | .push => pushed | .strato => OuterSource.strato | .direct => OuterSource.direct
  | .survey => OuterSource.survey

/-- **Each text does what the model says.** The model is a function of the query and of the answers of the clients, so this covers all of them. -/
theorem source_text (k : Kind) (C : Clients) (a : Asked) : sourceOf C a k.text = (k.reply C a).done itemsV := by
  cases k
  · exact ads_text C a
  · exact who_text C a
  · exact prompts_text C a
  · exact push_text C a
  · exact strato_text C a
  · exact direct_text C a
  · exact survey_text C a

/-- **`Source::run` changes nothing.** An error is logged and stays an error. The caller, `fetch_candidates`, drops it. -/
theorem run_text (k : Kind) (C : Clients) (a : Asked) : around C a k.text PathProof.Src.sourceRun = (k.reply C a).done itemsV := by
  have e := source_text k C a
  unfold sourceOf at e
  cases h : k.reply C a with
  | gave r =>
    rw [h] at e
    cases r <;> repeat resume e
    all_goals by_kernel
  | _ => rw [h] at e; repeat resume e
         by_kernel

end OuterSource
