import ScoringInputProof.Lists

/-! `set_future_time_5m_centered_secs` and `set_user_video_continuation`, run from source. -/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

def futureFn (fm : FloatModel α) : Fn α := callFn { fm := fm } "Self" setFuture

/-- What the parsed fold keeps: a sum and a `u32` count. -/
def tally (a : α × Nat) : Val α := .tup [.flt a.1, .int .u32 (a.2 : Int)]

/-- The body of the last loop of a function. -/
def lastBody : Bridge.Rs → Bridge.Rs
  | .fn _ _ _ b => go b
  | _ => .nil
where go : Bridge.Rs → Bridge.Rs
  | .blk b => go b
  | .cons a .nil => go a
  | .cons _ t => go t
  | .forE _ _ b => b
  | _ => .nil

/-- The body of the loop that writes the centred value. -/
def futureBody : Bridge.Rs := lastBody setFuture

theorem future_eq (h : Reads fm m) (cs : List (Cand α)) (hl : cs.length < 2 ^ 32) :
    futureFn fm [.list (cs.map candV)] =
      .ok (unit, [some (.list ((ForYou.Scoring.setFutureCentered cs).map candV))]) := by
  simp [futureFn, sir, setFuture]
  generalize hf : enclose _ _ = f
  rw [filterMapF_pure (f := f) (k := Val.flt) (g := fun c : Cand α => c.phoenix_scores.home_future_time_5m_secs)
    (by intro c; subst hf; simp [enclose, sir, candV, ofC, ofS, Bridge.Inputs.enc, Bridge.Inputs.fields, Bridge.Scores.enc, Bridge.Scores.fields])]
  simp [sir]
  generalize hf : enclose _ _ = f
  rw [filterF_pure (f := f) (e := Val.flt) (p := (Arith.fin : α → Bool)) (by intro c; subst hf; simp [enclose, sir, h.finite])]
  simp [sir, h.lit, h.zero]
  generalize hf : enclose _ _ = f
  obtain ⟨q, b⟩ := foldF_inv (f := f) (e := Val.flt) (k := tally) (g := fun (a : α × Nat) x => (Arith.add a.1 x, a.2 + 1))
    (P := fun n b => b.2 + n < 2 ^ 32) (s := [("candidates", Ent.val (Val.list (cs.map candV)))])
    (by
      intro n b x hb
      have k := fits (α := α) .u32 ((b.2 : Int) + 1) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
      refine ⟨?_, by simp only; omega⟩
      subst hf; simp [enclose, sir, tally, h.add, k])
    ((cs.filterMap fun c : Cand α => c.phoenix_scores.home_future_time_5m_secs).filter Arith.fin) 0 (ForYou.Scoring.zero, 0)
    (by
      have a := List.length_filter_le (Arith.fin : α → Bool) (cs.filterMap fun c : Cand α => c.phoenix_scores.home_future_time_5m_secs)
      have b := List.length_filterMap_le (fun c : Cand α => c.phoenix_scores.home_future_time_5m_secs) cs
      simp only; omega)
  have z : (Val.tup [Val.flt ForYou.Scoring.zero, Val.int .u32 0] : Val α) = tally (ForYou.Scoring.zero, 0) := rfl
  rw [z, q]
  have e : (cs.filterMap fun c : Cand α => c.phoenix_scores.home_future_time_5m_secs).filter Arith.fin =
      cs.filterMap ForYou.Scoring.futureSecs := by
    rw [List.filter_filterMap]; rfl
  rw [e]
  have mean : ForYou.Scoring.futureMean cs = if ((cs.filterMap ForYou.Scoring.futureSecs).foldl
      (fun (a : α × Nat) x => (Arith.add a.1 x, a.2 + 1)) (ForYou.Scoring.zero, 0)).2 > 0 then
      some (Arith.div ((cs.filterMap ForYou.Scoring.futureSecs).foldl
      (fun (a : α × Nat) x => (Arith.add a.1 x, a.2 + 1)) (ForYou.Scoring.zero, 0)).1 (Arith.ofInt ((cs.filterMap ForYou.Scoring.futureSecs).foldl
      (fun (a : α × Nat) x => (Arith.add a.1 x, a.2 + 1)) (ForYou.Scoring.zero, 0)).2)) else none := rfl
  generalize (cs.filterMap ForYou.Scoring.futureSecs).foldl _ _ = r at mean ⊢
  obtain ⟨sum, count⟩ := r
  have last : ∀ M : Option α, ForYou.Scoring.futureMean cs = M → (cs.map fun c : Cand α => candV { c with
      future_time_5m_centered_secs := match ForYou.Scoring.futureSecs c, M with
        | some x, some mean => some (Arith.sub x mean)
        | _, _ => none }) = (ForYou.Scoring.setFutureCentered cs).map candV := by
    intro M hM; subst hM; simp only [ForYou.Scoring.setFutureCentered, List.map_map]
    apply List.map_congr_left; intro a _; simp only [Function.comp]
    cases ForYou.Scoring.futureSecs a <;> cases ForYou.Scoring.futureMean cs <;> rfl
  have step : ∀ (M : Option α) (rest : Env α) (c : Cand α), roundW (.var "c") (eval { fm := fm } futureBody) (candV c)
      (("mean", Ent.val (optV .flt M)) :: rest) = .ok (candV { c with
        future_time_5m_centered_secs := match ForYou.Scoring.futureSecs c, M with
          | some x, some mean => some (Arith.sub x mean)
          | _, _ => none }) (("mean", Ent.val (optV .flt M)) :: rest) := by
    intro M rest c
    unfold ForYou.Scoring.futureSecs
    cases hx : c.phoenix_scores.home_future_time_5m_secs with
    | none => cases M <;> simp [roundW, futureBody, lastBody, lastBody.go, setFuture, sir, enclose, candV, ofC, ofS, Bridge.Inputs.enc, Bridge.Inputs.fields,
        Bridge.Scores.enc, Bridge.Scores.fields, hx, optV]
    | some x =>
      have ff : Option.filter Arith.fin (some x) = if Arith.fin x then some x else none := rfl
      cases M <;> cases hf : Arith.fin x <;> simp only [hf, ite_true, ite_false, Bool.false_eq_true] at ff <;> simp [ff, roundW, futureBody, lastBody, lastBody.go, setFuture, sir, enclose, candV, ofC, ofS,
        Bridge.Inputs.enc, Bridge.Inputs.fields, Bridge.Scores.enc, Bridge.Scores.fields, hx, hf, optV, h.finite, h.sub]
  by_cases c0 : 0 < count
  · simp only [gt_iff_lt, c0, ite_true] at mean
    have w := loopW_pure (step (some (Arith.div sum (Arith.ofInt count))) [("count", Ent.val (Val.int .u32 (count : Int))), ("sum", Ent.val (Val.flt sum)), ("candidates", Ent.val (Val.list (cs.map candV)))]) cs
    rw [last _ mean] at w
    simp only [optV, futureBody, lastBody, lastBody.go, setFuture, h.lit] at w
    simp [sir, tally, c0, h.div, h.ofInt, enclose, w]
    simp [ForYou.Scoring.setFutureCentered]
  · simp only [gt_iff_lt, c0, ite_false] at mean
    have w := loopW_pure (step none [("count", Ent.val (Val.int .u32 (count : Int))), ("sum", Ent.val (Val.flt sum)), ("candidates", Ent.val (Val.list (cs.map candV)))]) cs
    rw [last _ mean] at w
    simp only [optV, futureBody, lastBody, lastBody.go, setFuture, h.lit] at w
    simp [sir, tally, c0, h.div, h.ofInt, enclose, w]
    simp [ForYou.Scoring.setFutureCentered]

def videoFn (fm : FloatModel α) : Fn α := callFn { fm := fm } "Self" setUserVideo

theorem video_eq (h : Reads fm m) (cs : List (Cand α)) :
    videoFn fm [.list (cs.map candV)] =
      .ok (unit, [some (.list ((ForYou.Scoring.setUserVideoContinuation cs).map candV))]) := by
  simp [videoFn, sir, setUserVideo]
  generalize hf : enclose _ _ = f
  rw [filterMapF_pure (f := f) (k := fun p : α × α => .tup [.flt p.1, .flt p.2]) (g := fun c : Cand α =>
      match c.phoenix_scores.video_open_score, c.phoenix_scores.home_video_continuation_secs with
      | some o, some k => some (o, k)
      | _, _ => none)
    (by intro c; subst hf; cases ha : c.phoenix_scores.video_open_score <;>
          cases hb : c.phoenix_scores.home_video_continuation_secs <;>
          simp [enclose, sir, candV, ofC, ofS, Bridge.Inputs.enc, Bridge.Inputs.fields, Bridge.Scores.enc, Bridge.Scores.fields,
            ha, hb, optV])]
  simp [sir, h.lit, h.zero]
  generalize hf : enclose _ _ = f
  obtain ⟨q, -⟩ := foldF_inv (f := f) (e := fun p : α × α => .tup [.flt p.1, .flt p.2])
    (k := fun p : α × α => .tup [.flt p.1, .flt p.2])
    (g := fun (a : α × α) p => (Arith.add a.1 (Arith.mul p.1 p.2), Arith.add a.2 p.1))
    (P := fun _ _ => True) (s := [("candidates", Ent.val (Val.list (cs.map candV)))])
    (by intro n b x _; refine ⟨?_, trivial⟩; subst hf; simp [enclose, sir, h.add, h.mul])
    (cs.filterMap fun c : Cand α =>
      match c.phoenix_scores.video_open_score, c.phoenix_scores.home_video_continuation_secs with
      | some o, some k => some (o, k)
      | _, _ => none) 0 (ForYou.Scoring.zero, ForYou.Scoring.zero) trivial
  rw [q]
  have secs : ForYou.Scoring.userSecs cs = (fun r : α × α => if Arith.lt ForYou.Scoring.zero r.2 then
      some (Arith.div r.1 r.2) else none) ((cs.filterMap fun c : Cand α =>
      match c.phoenix_scores.video_open_score, c.phoenix_scores.home_video_continuation_secs with
      | some o, some k => some (o, k)
      | _, _ => none).foldl (fun (a : α × α) p => (Arith.add a.1 (Arith.mul p.1 p.2), Arith.add a.2 p.1))
        (ForYou.Scoring.zero, ForYou.Scoring.zero)) := rfl
  generalize List.foldl _ _ _ = r at secs ⊢
  obtain ⟨sum, opens⟩ := r
  simp only at secs
  have step : ∀ (M : Option α) (rest : Env α) (c : Cand α), roundW (.var "c") (eval { fm := fm } (lastBody setUserVideo)) (candV c)
      (("user_secs", Ent.val (optV .flt M)) :: rest) = .ok (candV { c with user_video_continuation_secs := M })
        (("user_secs", Ent.val (optV .flt M)) :: rest) := by
    intro M rest c
    simp [roundW, lastBody, lastBody.go, setUserVideo, sir, candV, ofC, Bridge.Inputs.enc, Bridge.Inputs.fields]
  have w := loopW_pure (step (ForYou.Scoring.userSecs cs) [("opens", Ent.val (Val.flt opens)), ("open_weighted_secs", Ent.val (Val.flt sum)), ("candidates", Ent.val (Val.list (cs.map candV)))]) cs
  cases c0 : Arith.lt ForYou.Scoring.zero opens <;> simp only [c0, ite_true, ite_false, Bool.false_eq_true] at secs <;>
    simp only [secs, optV, lastBody, lastBody.go, setUserVideo, h.lit] at w <;>
    simp [sir, c0, h.lt, h.div, h.lit, h.zero, enclose, w]
    <;> rw [List.drop_eq_nil_of_le (by simp), List.append_nil, ← secs] <;>
    simp only [ForYou.Scoring.setUserVideoContinuation, List.map_map] <;> rfl

end ScoringInputs
