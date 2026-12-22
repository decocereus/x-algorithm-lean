import GuardProof.Evaluate

/-! # `RuleContext::for_post` and `RuleContext::for_post_author` -/
namespace GuardProof
open Visibility
set_option maxRecDepth 20000
variable (w : World)

/-- The context of the post rules. -/
theorem for_post (c : Ctx) (p : Post) (n : Nat) :
    (G (n + 2)).call "RuleContext::for_post"
      [viewerFeaturesV w c.facts, candidateV w c p, placementV c.placement, countriesV c.facts] =
      some (ctxV w { c with quote := none, post := some p }) := by krfl
/-- The context of the author rules. It has no post, and only the failures that those rules read. -/
theorem for_post_author (c : Ctx) (p : Post) (us : List Rule) (n : Nat) :
    (G (n + 3)).call "RuleContext::for_post_author"
      [viewerFeaturesV w c.facts, candidateV w c p, hydratorsV (reads us), placementV c.placement, countriesV c.facts] =
      some (ctxV w (c.authorView us)) := by
  have h : hydratorsV (c.failed &&& reads us) = wrap "Hydrators" (.int (c.failed.toNat &&& (reads us).toNat)) := by
    rw [hydratorsV, BitVec.toNat_and]
  simp only [ctxV, Ctx.authorView, h]
  krfl
end GuardProof
