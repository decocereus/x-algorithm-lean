import Bridge.Stateful
import Bridge.Select
import Bridge.Scores

/-!
# From published Rust to the `ForYou` model

`Bridge/` holds verbatim Rust from the pinned release, a parser and an evaluator
for it, and proofs that the parsed code computes separately written Lean
definitions. `Bridge/README.md` lists what is covered and what is assumed.

This file joins the parts into one statement about the scores of a pool.
-/
namespace Bridge
open Src

/-- The scores the model assigns before the multipliers, one per post. -/
def bases (xs : List (ForYou.Context × Inputs Rat)) : List Rat :=
  xs.map fun p => ForYou.base p.1 p.2.heads p.2.weighted_score

/-- How many posts by the same author come before post `i` when the pool is
sorted by score. Ties keep the input order. -/
def authorRank (xs : List (ForYou.Context × Inputs Rat)) (i : Nat) : Nat :=
  rankIn (xs.map (·.2.author_id)) (scoreOrder rat (bases xs)) i

/-- **From source text to final scores, in exact arithmetic.** Evaluating the
parsed parameter table gives the weights. Evaluating the parsed
`compute_value_scores` with them gives each post `ForYou.adjusted` of its
`ForYou.base`, at its rank within its author.

`mult` is any meaning of the branch that the default mode never takes. The
network weight 0.75 is an input, because upstream passes it in with the query.
`hn` is a limit of the evaluator, not of upstream: see `litV`. -/
theorem final_scores (mult : List (Arg Rat) → Env Rat → Res Rat (Val Rat)) (viewer : Nat)
    (xs : List (ForYou.Context × Inputs Rat)) (hx : ∀ p ∈ xs, Matches p.1 p.2)
    (hn : ∀ a, (xs.map (·.2.author_id)).count a < 128) :
    ∃ weights,
      run (paramCtx rat) weightsFromParams
        [.struct "Params" (featureTable rat vmParams), u64 viewer] = .some weights ∧
      run (scoresFnCtx rat mult) computeValueScores
        [weights, plainCtx 0.75, .list (xs.map (·.2.enc))] =
      .some (.struct "ValueScores"
        [("weighted", .list ((bases xs).map .flt)),
         ("scores", .list (xs.zipIdx.map fun p => .flt
           (ForYou.adjusted p.1.1 (ForYou.base p.1.1 p.1.2.heads p.1.2.weighted_score)
             (authorRank xs p.2))))]) := by
  refine ⟨_, defaults_source rat (by decide +kernel) rfl viewer, ?_⟩
  have h := scores_eq rat rat_unit rat_sortable mult (defaults rat) 0.75 (xs.map (·.2)) rfl rfl rfl
    (by intro c hc; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc; exact (hx p hp).noLift)
    (by rw [List.map_map]; exact hn)
  have hb : (xs.map (·.2)).map (baseF rat (defaults rat)) = bases xs := by
    rw [List.map_map, bases]
    exact List.map_congr_left fun p hp => base_matches _ _ (hx p hp)
  have hw : (xs.map (·.2)).map (weightedF rat (defaults rat)) = bases xs := by
    rw [List.map_map, bases]
    exact List.map_congr_left fun p hp => weighted_matches _ _ (hx p hp)
  rw [hb, hw] at h
  rw [show xs.map (·.2.enc) = (xs.map (·.2)).map Inputs.enc by rw [List.map_map]; rfl, h,
    List.zipIdx_map, List.map_map]
  congr 5
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  have hm := hx p.1 (List.fst_mem_of_mem_zipIdx hp)
  simp only [Function.comp, Prod.map, id, base_matches _ _ hm, final_matches _ _ hm, List.map_map]
  rfl

end Bridge
