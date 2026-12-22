import Bridge.Pool

/-! `compute_value_scores`: the final scores of one pool, run from their source. -/
namespace Bridge
open Src
variable {F : Type}

/-! ### Parts -/

def fuseFn (fm : FloatModel F) (mult : List (Arg F) → Env F → Res F (Val F)) := callFn (fuseCtx fm mult) "Self" fuseHeads
def scaleFn (fm : FloatModel F) := callFn { fm } "PostFusionMultiplier" multiplierApply

/-- `mult` is any meaning of the branch that additive mode never takes. -/
theorem fuseFn_eq (fm : FloatModel F) (h01 : UnitOrdered fm) (mult : List (Arg F) → Env F → Res F (Val F)) (w : Weights F) (c : Inputs F)
    (hw : w.multiplicative = false) (s : Env F) :
    fuseFn fm mult [.val w.enc, .val c.enc] s =
      .ok (.flt (offsetSpec fm w (weightedSum fm w c))) s := fuse_eq fm h01 mult w c hw s

def bonusFn (fm : FloatModel F) := callFn { fm, fns := [("offset_score", offsetFn fm),
  ("unoffset_score", unoffsetFn fm)] } "Self" addExplorationBonus

def withBonus (fm : FloatModel F) (w : Weights F) (x b : F) : F :=
  if fm.eq b (fm.lit 0 1) then x else offsetSpec fm w (fm.add (unoffsetSpec fm w x) b)

theorem bonus_eq (fm : FloatModel F) (w : Weights F) (x b : F) (s : Env F) :
    bonusFn fm [.val (.flt x), .val (.flt b), .val w.enc] s = .ok (.flt (withBonus fm w x b)) s := by
  cases h : fm.eq b (fm.lit 0 1) <;> simp [bonusFn, rust, addExplorationBonus, withBonus, h]

def classFn (fm : FloatModel F) := callFn { fm, consts := vmConsts fm, fns :=
  [("oon_applies", oonFn fm), ("apply", applyFn fm)] } "Self" classFactorScore

/-- Without class factors in the query there is no class score. -/
theorem class_eq (fm : FloatModel F) (w : Weights F) (o : F) (c : Inputs F) (x : F)
    (hw : w.multiplicative = false) (s : Env F) :
    classFn fm [.val w.enc, .val (ctxV o .none .none), .val c.enc, .val (.flt x)] s =
      .ok .none s := by
  have ho : ∀ s, oonFn fm [.val w.enc, .val c.enc] s = .ok (.bool (oonSpec w c)) s :=
    oon_eq fm w c
  cases h : c.in_network with
  | none => simp [classFn, rust, classFactorScore, ctxV, hw, boolV, h]
  | some b => cases b <;> cases h2 : oonSpec w c <;>
      simp [classFn, rust, classFactorScore, ctxV, hw, boolV, h, ho, h2]

def coldFn (fm : FloatModel F) := callFn { fm } "Self" applyColdStart

theorem findMap_none {α} (f : Fun F) (e : α → Val F) (s : Env F) (xs : List α)
    (h : ∀ x ∈ xs, f [e x] s = .ok .none s) : findMapF f (xs.map e) s = .ok .none s := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [findMapF, h x (by simp), ih fun y hy => h y (by simp [hy])]

/-- `apply_cold_start_decisions` changes nothing when no post is to be lifted. -/
theorem cold_eq (fm : FloatModel F) (xs : List F) (cs : List (Inputs F))
    (hc : ∀ c ∈ cs, c.cold_start_lift_to_rank = .none) (s : Env F) :
    coldFn fm [.val (.list (xs.map .flt)), .val (.list (cs.map Inputs.enc))] s =
      .ok (.list (xs.map .flt)) s := by
  have he : (cs.map Inputs.enc).zipIdx.map (fun x => Val.tup [usz x.2, x.1]) =
      cs.zipIdx.map fun x => .tup [usz x.2, x.1.enc] := by
    rw [List.zipIdx_map, List.map_map]; rfl
  simp [coldFn, rust, applyColdStart]
  rw [he, findMap_none]
  · simp [rust]
  · intro x hx
    simp [rust, hc x.1 (List.fst_mem_of_mem_zipIdx hx)]

/-! ### The whole function -/

/-- `QueryScoringContext` without class factors, its published default. -/
def plainCtx (o : F) : Val F := ctxV o .none .none
section
variable (fm : FloatModel F) (s : Env F) (f : String) (t : Rs) (o : F)
@[rust] theorem fieldV_ctx : fieldV f (plainCtx o) = assoc f
  [("effective_oon_weight", .flt o), ("oon_factors", .none), ("in_network_factors", .none)] := rfl
@[rust] theorem rd_ctx : rd fm s (plainCtx o) = .some (plainCtx o) := rfl
@[rust] theorem isRef_ctx : isRef (plainCtx o) = false := rfl
@[rust] theorem coerce_ctx : coerce t (plainCtx o) = plainCtx o := by
  induction t with | addr t ih => exact ih | _ => rfl
end

/-- A multiplier as a pair: author diversity, then the network weight. -/
def pairM (p : F × F) : Val F := mulV p.1 p.2
section
variable (fm : FloatModel F) (s : Env F) (f : String) (p : F × F)
@[rust] theorem fieldV_pairM : fieldV f (pairM p) =
  assoc f [("author_diversity", .flt p.1), ("oon", .flt p.2)] := rfl
@[rust] theorem rd_pairM : rd fm s (pairM p) = .some (pairM p) := rfl
@[rust] theorem isRef_pairM : isRef (pairM p) = false := rfl
@[rust] theorem scale_eq (x : F) : scaleFn fm [.val (pairM p), .val (.flt x)] s =
    .ok (.flt (fm.mul (fm.mul x p.1) p.2)) s := multiplier_eq fm p.1 p.2 x s
end

def pairsM (fm : FloatModel F) (w : Weights F) (o : F) (cs : List (Inputs F)) (adj : List F) :
    List (F × F) :=
  cs.zipIdx.map fun x =>
    (diversityF fm w (rankIn (cs.map (·.author_id)) (scoreOrder fm adj) x.2),
      if oonSpec w x.1 then o else fm.lit 10 1)

/-- The score before the multipliers: the cached one if there is one. -/
def weightedF (fm : FloatModel F) (w : Weights F) (c : Inputs F) : F :=
  c.weighted_score.getD (offsetSpec fm w (weightedSum fm w c))

def baseF (fm : FloatModel F) (w : Weights F) (c : Inputs F) : F :=
  withBonus fm w (weightedF fm w c) c.author_exploration_bonus

/-- Everything it calls is a parsed function, except `mult`. -/
def scoresCtx (fm : FloatModel F) (mult : List (Arg F) → Env F → Res F (Val F)) : Ctx F :=
  { fm
    fns := [("fuse_heads", fuseFn fm mult), ("post_fusion_multipliers", multipliersFn fm),
      ("add_exploration_bonus", bonusFn fm), ("class_factor_score", classFn fm),
      ("unoffset_score", unoffsetFn fm), ("offset_score", offsetFn fm)]
    meths := [("apply", false, scaleFn fm)] }

/-- Final score of post `i` with score `x` after the adjustment. -/
def finalF (fm : FloatModel F) (w : Weights F) (o : F) (cs : List (Inputs F)) (adj : List F)
    (i : Nat) (c : Inputs F) (x : F) : F :=
  fm.mul (fm.mul x (diversityF fm w (rankIn (cs.map (·.author_id)) (scoreOrder fm adj) i)))
    (if oonSpec w c then o else fm.lit 10 1)

theorem adjusted_eq (fm : FloatModel F) (h01 : UnitOrdered fm) (hs : Sortable fm) (mult : List (Arg F) → Env F → Res F (Val F))
    (w : Weights F) (o : F) (cs : List (Inputs F)) (f : Fun F) (b : Bool) (adj : List F)
    (s : Env F) (hw : w.multiplicative = false) (hp : w.multiplier_pre_offset = false)
    (he : w.enable_author_diversity = true)
    (hf : f [.list ((cs.map (baseF fm w)).map .flt)] s = .ok (.list (adj.map .flt)) s)
    (hl : adj.length = cs.length) (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    callFn (scoresCtx fm mult) "Self" scoresWithAdjustment
      [.val w.enc, .val (plainCtx o), .val (.list (cs.map Inputs.enc)), .fn b f] s =
    .ok (.struct "ValueScores"
      [("weighted", .list ((cs.map (weightedF fm w)).map .flt)),
       ("scores", .list ((adj.zip cs).zipIdx.map fun x =>
         .flt (finalF fm w o cs adj x.2 x.1.2 x.1.1)))]) s := by
  simp [scoresCtx, rust, scoresWithAdjustment]
  rw [mapF_eq _ Inputs.enc (weightedF fm w) .flt]
  · simp only [Res.lazy, bind_ok]
    rw [ite_eq_right (by simp [Weights.enc, plainCtx, ctxV])]
    simp [rust, hp, -List.map_map]
    rw [zip_enc, mapF_eq _ (fun x : F × Inputs F => Val.tup [.flt x.1, x.2.enc])
      (fun x => withBonus fm w x.1 x.2.author_exploration_bonus) .flt]
    · simp only [Res.lazy, bind_ok]
      have hz : ((cs.map (weightedF fm w)).zip cs).map
          (fun x => withBonus fm w x.1 x.2.author_exploration_bonus) = cs.map (baseF fm w) := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp [baseF]
      rw [hz]
      have hm := fun s => multipliers_eq fm hs w o .none .none cs adj hl hn he s
      have hd : (cs.zipIdx.map fun x =>
          mulV (diversityF fm w (rankIn (cs.map (·.author_id)) (scoreOrder fm adj) x.2))
            (if oonSpec w x.1 then o else fm.lit 10 1)) = (pairsM fm w o cs adj).map pairM := by
        simp [pairsM, pairM]
      simp only [hd, show ctxV o .none .none = plainCtx o from rfl] at hm
      simp [rust, hf, hm, -List.map_map]
      rw [zip_enc Val.flt pairM, List.zipWith_map, zip_enc (fun p : F × (F × F) => Val.tup [.flt p.1, pairM p.2]) Inputs.enc,
        mapF_eq _ (fun x : (F × (F × F)) × Inputs F => Val.tup [.tup [.flt x.1.1, pairM x.1.2], x.2.enc])
        (fun x => fm.mul (fm.mul x.1.1 x.1.2.1) x.1.2.2) .flt]
      · simp only [Res.lazy, bind_ok]
        simp [rust, -List.map_map]
        refine ⟨by simp, ?_⟩
        apply List.ext_getElem (by simp [pairsM])
        intro i h1 h2
        simp [pairsM, finalF]
      · intro x _
        have hc := fun s => class_eq fm w o x.2 x.1.1 hw s
        simp only [show ctxV o .none .none = plainCtx o from rfl] at hc
        simp [rust, hc]
    · intro x _
      simp [rust, bonus_eq]
  · intro c _
    cases h : c.weighted_score <;>
      simp [rust, h, hw, boolV, fuseFn_eq fm h01 mult w c hw, weightedF]

def adjustedFn (fm : FloatModel F) (mult : List (Arg F) → Env F → Res F (Val F)) :=
  callFn (scoresCtx fm mult) "Self" scoresWithAdjustment

/-- `mult` is the only thing here that is not a parsed function. -/
def scoresFnCtx (fm : FloatModel F) (mult : List (Arg F) → Env F → Res F (Val F)) : Ctx F :=
  { fm, fns := [("compute_value_scores_with_adjustment", adjustedFn fm mult),
      ("apply_cold_start_decisions", coldFn fm)] }

/-- `compute_value_scores`, for a pool where no post is lifted by cold start. -/
theorem scores_eq (fm : FloatModel F) (h01 : UnitOrdered fm) (hs : Sortable fm)
    (mult : List (Arg F) → Env F → Res F (Val F))
    (w : Weights F) (o : F) (cs : List (Inputs F))
    (hw : w.multiplicative = false) (hp : w.multiplier_pre_offset = false)
    (he : w.enable_author_diversity = true)
    (hc : ∀ c ∈ cs, c.cold_start_lift_to_rank = .none)
    (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    run (scoresFnCtx fm mult) computeValueScores
      [w.enc, plainCtx o, .list (cs.map Inputs.enc)] =
    .some (.struct "ValueScores"
      [("weighted", .list ((cs.map (weightedF fm w)).map .flt)),
       ("scores", .list (cs.zipIdx.map fun x =>
         .flt (finalF fm w o cs (cs.map (baseF fm w)) x.2 x.1 (baseF fm w x.1))))]) := by
  have hz : ((cs.map (baseF fm w)).zip cs).zipIdx.map (fun x =>
      (Val.flt (finalF fm w o cs (cs.map (baseF fm w)) x.2 x.1.2 x.1.1) : Val F)) =
      cs.zipIdx.map fun x =>
        .flt (finalF fm w o cs (cs.map (baseF fm w)) x.2 x.1 (baseF fm w x.1)) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [← hz]
  simp [run, scoresFnCtx, rust, computeValueScores]
  have ha := fun f b s hf => adjusted_eq fm h01 hs mult w o cs f b (cs.map (baseF fm w)) s hw hp he
    hf (by simp) hn
  rw [adjustedFn, ha]
  · simp [rust]
  · have hr := fun s => cold_eq fm (cs.map (baseF fm w)) cs hc s
    simp [rust, hr, -List.map_map]

/-! ### Exact arithmetic with the published parameters -/

/-- What ties a post's `ForYou` context to the record upstream scores. -/
structure Matches (x : ForYou.Context) (c : Inputs Rat) : Prop where
  describes : Describes x c
  network : c.in_network = .some x.follows
  noBonus : c.author_exploration_bonus = 0
  noLift : c.cold_start_lift_to_rank = .none

theorem base_matches (x : ForYou.Context) (c : Inputs Rat) (h : Matches x c) :
    baseF rat (defaults rat) c = ForYou.base x c.heads c.weighted_score := by
  have h0 : rat.eq 0 (rat.lit 0 1) = true := by decide +kernel
  rw [baseF, withBonus, h.noBonus, h0, weightedF, raw_exact x c h.describes, offset_exact]
  rfl

theorem weighted_matches (x : ForYou.Context) (c : Inputs Rat) (h : Matches x c) :
    weightedF rat (defaults rat) c = ForYou.base x c.heads c.weighted_score := by
  rw [weightedF, raw_exact x c h.describes, offset_exact]
  rfl

theorem final_matches (x : ForYou.Context) (c : Inputs Rat) (h : Matches x c)
    (cs : List (Inputs Rat)) (adj : List Rat) (i : Nat) (v : Rat) :
    finalF rat (defaults rat) 0.75 cs adj i c v =
      ForYou.adjusted x v (rankIn (cs.map (·.author_id)) (scoreOrder rat adj) i) := by
  have h1 : rat.lit 10 1 = 1 := by decide +kernel
  rw [finalF, h1, network_exact x c h.describes.1 h.describes.2.1 h.network, diversityF_rat]
  rfl

end Bridge
