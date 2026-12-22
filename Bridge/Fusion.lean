import Bridge.Exact

/-! `fuse_heads` and the multipliers applied after it, run from their source. -/
namespace Bridge
open Src
variable {F : Type}

/-! ### The additive score -/

def fuseCtx (fm : FloatModel F) (mult : List (Arg F) → Env F → Res F (Val F)) : Ctx F :=
  { fm, fns := [("compute_weighted_score", weightedScoreFn fm), ("offset_score", offsetFn fm),
      ("multiplicative_score", mult)] }

/-- With the default additive mode the multiplicative branch is never entered,
so the theorem holds for any meaning `mult` of that branch. -/
theorem fuse_eq (fm : FloatModel F) (h01 : UnitOrdered fm) (mult) (w : Weights F) (c : Inputs F)
    (hw : w.multiplicative = false) (s : Env F) :
    callFn (fuseCtx fm mult) "Self" fuseHeads [.val w.enc, .val c.enc] s =
      .ok (.flt (offsetSpec fm w (weightedSum fm w c))) s := by
  simp [fuseCtx, rust, fuseHeads, hw, boolV, weightedScore_eq fm h01]

/-- From source to `ForYou.base`, in exact arithmetic. The parsed parameter table
gives the weights and the parsed scoring code then gives the score. -/
theorem base_source (mult) (viewer : Nat) (x : ForYou.Context) (c : Inputs Rat)
    (h : Describes x c) :
    ∃ w, run (paramCtx rat) weightsFromParams
        [.struct "Params" (featureTable rat vmParams), u64 viewer] = .some w ∧
      run (fuseCtx rat mult) fuseHeads [w, c.enc] =
        .some (.flt (ForYou.base x c.heads none)) := by
  refine ⟨_, defaults_source rat (by decide +kernel) rfl viewer, ?_⟩
  rw [run, List.map_cons, List.map_cons, List.map_nil, fuse_eq rat rat_unit mult _ c rfl,
    raw_exact x c h, offset_exact]
  rfl

/-! ### Diversity and out-of-network multipliers -/

theorem diversity_eq (fm : FloatModel F) (d f e : F) (s : Env F) :
    callFn { fm } "Self" diversityMultiplier [.val (.flt d), .val (.flt f), .val (.flt e)] s =
      .ok (.flt (fm.add (fm.mul (fm.sub (fm.lit 10 1) f) (fm.powf d e)) f)) s := by
  simp [rust, diversityMultiplier]

/-- The `k`th further post by one author, with the parsed decay and floor. -/
theorem diversity_source (k : Nat) :
    run { fm := rat } diversityMultiplier
      [.flt (defaults rat).author_diversity_decay, .flt (defaults rat).author_diversity_floor,
        .flt (rat.ofInt k)] = .some (.flt (ForYou.diversity k)) := by
  rw [run, List.map_cons, List.map_cons, List.map_cons, List.map_nil, diversity_eq]
  have h1 : rat.lit 10 1 = 1 := by decide +kernel
  have h2 : (defaults rat).author_diversity_decay = 0.5 := by decide +kernel
  have h3 : (defaults rat).author_diversity_floor = 0.25 := by decide +kernel
  have h4 : rat.powf 0.5 (rat.ofInt k) = (0.5 : Rat) ^ k := by
    simp [rat]
    exact fun h => absurd (Rat.intCast_nonneg.mpr (Int.natCast_nonneg k)) h
  simp only [h1, h2, h3, h4]
  rfl

/-- Whether the out-of-network weight applies. Unknown membership means no. -/
def oonSpec (w : Weights F) (c : Inputs F) : Bool :=
  match c.in_network with
  | .some true => w.oon_rescore_in_network_replies_retweets && (c.is_reply || c.is_retweet)
  | .some false => true
  | .none => false

theorem oon_eq (fm : FloatModel F) (w : Weights F) (c : Inputs F) (s : Env F) :
    callFn { fm } "Self" oonApplies [.val w.enc, .val c.enc] s =
      .ok (.bool (oonSpec w c)) s := by
  cases h : c.in_network with
  | none => simp [rust, oonApplies, oonSpec, h]
  | some b => cases b <;> cases h2 : w.oon_rescore_in_network_replies_retweets <;>
      cases h3 : c.is_reply <;> cases h4 : c.is_retweet <;>
      simp [rust, oonApplies, oonSpec, h, h2, h3, h4, boolV]

/-- `ForYou.network` when membership is known and equals following the author. -/
theorem network_exact (x : ForYou.Context) (c : Inputs Rat) (hr : x.reply = c.is_reply)
    (hp : x.repost = c.is_retweet) (hn : c.in_network = .some x.follows) :
    (if oonSpec (defaults rat) c then (0.75 : Rat) else 1) = ForYou.network x := by
  have h : (defaults rat).oon_rescore_in_network_replies_retweets = true := rfl
  simp only [oonSpec, hn, h, ForYou.network, hr, hp]
  cases x.follows <;> simp

/-- `PostFusionMultiplier::apply`. -/
theorem multiplier_eq (fm : FloatModel F) (d o x : F) (s : Env F) :
    callFn { fm } "PostFusionMultiplier" multiplierApply
      [.val (.struct "PostFusionMultiplier" [("author_diversity", .flt d), ("oon", .flt o)]),
        .val (.flt x)] s = .ok (.flt (fm.mul (fm.mul x d) o)) s := by
  simp [rust, multiplierApply]

/-- Diversity, then the network weight: `ForYou.adjusted`. -/
theorem adjusted_source (x : ForYou.Context) (v : Rat) (k : Nat) :
    run { fm := rat } multiplierApply
      [.struct "PostFusionMultiplier" [("author_diversity", .flt (ForYou.diversity k)),
        ("oon", .flt (ForYou.network x))], .flt v] = .some (.flt (ForYou.adjusted x v k)) := by
  have h := multiplier_eq rat (ForYou.diversity k) (ForYou.network x) v []
  rw [run, List.map_cons, List.map_cons, List.map_nil]
  simp only [callFn] at h ⊢
  exact h ▸ rfl

end Bridge
