import OuterFilterProof.Laws
import Activation

/-!
When the three filters are on, from the texts of their `enable`. The texts are those of `Activation.Src`, which X's own files are compared with.
-/
namespace OuterFilter
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type} (R : Reads X) (q : Query X)

/-- The requests that the viewer started, or that begin a feed. `AdAdjacentServedFilter` leaves them alone. -/
def quiet : List String :=
  ["RequestContext::PullToRefresh", "RequestContext::Launch", "RequestContext::Signup", "RequestContext::ForegroundTruncate", "RequestContext::Gap"]

def organicOn : Bool := R.flag q "EnableOrganicSameAuthorAdFilter"
def pushOn : Bool := q.pushToHomePostId.isSome
def adjacentOn : Bool := R.flag q "EnableAdAdjacentServedFilter" && !q.isBottomRequest && !quiet.contains (R.context q.requestContext)

theorem organic_on : runEnable R Activation.Src.OrganicSameAuthorAdFilter q = .gives (organicOn R q) := by
  unfold runEnable Activation.Src.OrganicSameAuthorAdFilter
  crunch []
  rfl

theorem push_on : runEnable R Activation.Src.PushToHomeDedupFilter q = .gives (pushOn q) := by
  unfold runEnable Activation.Src.PushToHomeDedupFilter pushOn
  crunch []
  cases q.pushToHomePostId <;> crunch [optInt, Option.isSome_some, Option.isSome_none]

theorem f_context (W : World X) (s : String) : function W "RequestContext::parse" [.str s] = pure (.context (W.reads.context s)) := rfl
/-- The five names are variants, so another context fails each of them. -/
theorem quiet_names : isContext "RequestContext::PullToRefresh" = true ∧ isContext "RequestContext::Launch" = true ∧ isContext "RequestContext::Signup" = true ∧
    isContext "RequestContext::ForegroundTruncate" = true ∧ isContext "RequestContext::Gap" = true := by decide +kernel

/-- **`AdAdjacentServedFilter` is on** if its switch is, the request is not for older posts at the bottom, and its context is none of `quiet`. -/
theorem adjacent_on : runEnable R Activation.Src.AdAdjacentServedFilter q = .gives (adjacentOn R q) := by
  unfold runEnable Activation.Src.AdAdjacentServedFilter adjacentOn
  cases f : R.flag q "EnableAdAdjacentServedFilter"
  · crunch [quiet_names, f, f_context]
  · cases b : q.isBottomRequest
    · crunch [quiet_names, f, b, f_context]
      generalize R.context q.requestContext = c
      by_cases h1 : "RequestContext::PullToRefresh" = c
      · subst h1; crunch [quiet_names]; rfl
      by_cases h2 : "RequestContext::Launch" = c
      · subst h2; crunch [quiet_names]; rfl
      by_cases h3 : "RequestContext::Signup" = c
      · subst h3; crunch [quiet_names]; rfl
      by_cases h4 : "RequestContext::ForegroundTruncate" = c
      · subst h4; crunch [quiet_names]; rfl
      by_cases h5 : "RequestContext::Gap" = c
      · subst h5; crunch [quiet_names]; rfl
      have none_ : quiet.contains c = false := by
        rw [Bool.eq_false_iff]; intro h
        have h := List.contains_iff_mem.1 h
        simp only [quiet, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h
        · exact h1 h.symm
        · exact h2 h.symm
        · exact h3 h.symm
        · exact h4 h.symm
        · exact h5 h.symm
      crunch [quiet_names, h1, h2, h3, h4, h5, none_]
    · crunch [quiet_names, f, b, f_context]

/-- **The published defaults.** The switch of `OrganicSameAuthorAdFilter` is on, and that of `AdAdjacentServedFilter` is off. X can set both for each request. -/
theorem published : Activation.published "EnableOrganicSameAuthorAdFilter" = some (.ofBool true) ∧
    Activation.published "EnableAdAdjacentServedFilter" = some (.ofBool false) := by decide +kernel

/-! ## The two stages of For You -/

/-- A filter that is off does nothing. -/
def when (b : Bool) (r : List (FeedItem X) × List (FeedItem X)) (cs : List (FeedItem X)) : List (FeedItem X) × List (FeedItem X) := if b then r else (cs, [])

/-- What the filters before the selector make of the items `cs` from the sources. -/
def early (R : Reads X) (q : Query X) (cs : List (FeedItem X)) : List (FeedItem X) × List (FeedItem X) :=
  let a := when (organicOn R q) (organic R cs) cs
  let b := when (pushOn q) (push_ q a.1) a.1
  (b.1, a.2 ++ b.2)

/-- What the filter after the selector makes of its choice. -/
def late (R : Reads X) (q : Query X) (cs : List (FeedItem X)) : List (FeedItem X) × List (FeedItem X) := when (adjacentOn R q) (adjacent R q cs) cs

end OuterFilter
