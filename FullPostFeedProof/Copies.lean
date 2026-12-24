import FullPostFeedProof.Example
import PhoenixSelectionProof.Copies
import PhoenixSelectionProof.Counts

/-! Seven full posts with copies, from the hydrators to the response of `get_for_you_feed`, in one computation. -/
namespace FullPostFeed.Example
open PhoenixSelectionProof.Examples (copies copies_through ran_ through_is)
open LateSelectionProof.Examples (idOf)

/-- **The feed has the ordinary posts 1 and 2.** The kernel runs the handler, For You and, inside its first source, Phoenix on the seven full posts. -/
theorem copies_feed : posts (full copies).stages 0 = some [1, 2] := by decide +kernel

/-- **One request with posts, from the hydrated posts to the response.** The run that this request waited for selected 1 and 2 and removed 1, 5, 30, 6 and 4. That it is the run behind the feed is
from `shown_from_run`, and what it selected from `copies_through`. -/
theorem copies_shown : ∃ v outs t f, answer (full copies).stages 0 = .ok (v, outs) t ∧
    v = .ok (ServerProof.respondV (PathProof.Method.plain.header (server (full copies).stages).server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧
    ServerProof.tweets f.items = [1, 2] ∧ ∃ h t₁ q r₀, FromRun OuterComposition.Example.U (full copies) (server (full copies).stages) h t₁ f q r₀ ∧ Traced copies r₀ ∧
      r₀.selected.map idOf = [1, 2] ∧ r₀.filtered.map idOf = [1, 5, 30, 6, 4] := by
  obtain ⟨v, outs, t, f, done, shows, ids, h, t₁, q, r₀, R, traced, -, -⟩ := shown_from_run copies PhoenixSelectionProof.Examples.small.1 (by decide) copies_feed
  obtain ⟨t₀, ran⟩ := traced.1
  have both := Option.some.inj ((through_is copies ran rfl).symm.trans copies_through)
  exact ⟨v, outs, t, f, done, shows, ids, h, t₁, q, r₀, R, traced, congrArg Prod.fst both, congrArg Prod.snd both⟩

end FullPostFeed.Example
