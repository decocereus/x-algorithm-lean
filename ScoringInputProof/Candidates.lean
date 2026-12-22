import ScoringInputProof.Lists

/-! `PhoenixScores::from`, `from_rank_candidate`, `exclude_ineligible_heads` and `candidate_inputs`,
run from source. -/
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


def phoenixFn (fm : FloatModel α) : Fn α := callFn { fm } "PhoenixScores" phoenixFrom

theorem phoenix_eq (fm : FloatModel α) (p : ForYou.Scoring.Scores α) :
    phoenixFn fm [wireScoresV p] = .ok ((ofS p).enc, [none]) := by
  simp [phoenixFn, sir, phoenixFrom, wireScoresV, Bridge.Scores.fields, Bridge.Scores.enc]

/-- `CandidateScoringInputs::from_rank_candidate`. The default is that of `PhoenixScores`: every head `None`. -/
def fromRankFn (fm : FloatModel α) : Fn α := callFn {
    fm := fm
    fns := [("PhoenixScores::from", phoenixFn fm)]
    dflt := some (ofS ({} : ForYou.Scoring.Scores α)).enc }
  "CandidateScoringInputs" fromRankCandidate

theorem from_eq (h : Reads fm m) (W : Bridge.Weights α) (c : Sent α) :
    fromRankFn fm [sentV c, i32V W.min_video_duration_ms] =
      .ok (candV (ForYou.Scoring.candInput (toW W) false c.2), [none, none]) := by
  obtain ⟨b, c⟩ := c
  cases hp : c.phoenix_scores <;> cases hd : c.min_video_duration_ms <;>
    simp [fromRankFn, sir, enclose, fromRankCandidate, sentV, phoenix_eq, hp, hd, optV, i32V, boolV, candV, ofC,
      Bridge.Inputs.enc, Bridge.Inputs.fields, ForYou.Scoring.candInput, toW, h.lit, h.zero]

/-! ### `exclude_ineligible_heads` -/

/-- `CandidatePayload::decode` is generated code. It returns what `bytesV` says. -/
def decodeFn : Fn α
  | [.ctor "Bytes" [_, d]] => .ok (d, [none])
  | _ => .stuck "decode"

def excludeFn (fm : FloatModel α) : Fn α :=
  callFn { fm := fm, fns := [("CandidatePayload::decode", decodeFn)] } "Self" excludeHeads

/-- The three flags that `exclude_ineligible_heads` returns. -/
def flags : Option (Payload α) → List Bool
  | none => [false, false, false]
  | some p => [p.reply_ineligible, p.share_ineligible, p.click_ineligible]

theorem exclude_eq (fm : FloatModel α) (c : Sent α) (s : ForYou.Scoring.Scores α) :
    excludeFn fm [sentV c, (ofS s).enc] = .ok (.list ((flags c.2.payload).map .bool),
      [none, some (ofS (ForYou.Scoring.excludeHeads c.2.payload s)).enc]) := by
  obtain ⟨b, c⟩ := c
  cases hp : c.payload with
  | none => cases b <;> simp [excludeFn, sir, Bridge.Scores.fields, Bridge.Scores.enc, Src.excludeHeads, sentV, hp, bytesV, decodeFn, flags, ForYou.Scoring.excludeHeads]
  | some p =>
    obtain ⟨r, s, k, _⟩ := p
    cases r <;> cases s <;> cases k <;> simp [excludeFn, sir, Bridge.Scores.fields, Bridge.Scores.enc, Src.excludeHeads, sentV, hp, bytesV, decodeFn, flags,
      ForYou.Scoring.excludeHeads, payloadV, boolV, ofS]

/-! ### `candidate_inputs` -/

def candidateFn (fm : FloatModel α) : Fn α := callFn {
    fm := fm
    consts := features
    fns := [("CandidateScoringInputs::from_rank_candidate", fromRankFn fm), ("exclude_ineligible_heads", excludeFn fm)] }
  "Self" candidateInputs

theorem candidates_eq (h : Reads fm m) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Req α) (W : Bridge.Weights α) (hl : r.candidates.length < 2 ^ 64) :
    candidateFn fm [reqV r, paramsV t, W.enc] = .ok (.list ((r.candidates.map fun c =>
      ForYou.Scoring.candInput (toW W) x c.2).map candV), [none, none, none]) := by
  simp [candidateFn, sir, candidateInputs, reqV, paramsV, ht.exclude]
  generalize hf : enclose _ _ = f
  generalize hr : ("exclude_ineligible", Ent.val (Val.bool x)) :: _ = rest
  obtain ⟨s, q, a, b, d, rfl, -⟩ := mapF_inv (f := f) (e := sentV) (g := fun c => candV (ForYou.Scoring.candInput (toW W) x c.2))
    (P := fun n s => ∃ a b d : Nat, s = ("excluded", Ent.val (Val.list
      [Val.int .u64 (a : Int), Val.int .u64 (b : Int), Val.int .u64 (d : Int)])) :: rest ∧
      a + n < 2 ^ 64 ∧ b + n < 2 ^ 64 ∧ d + n < 2 ^ 64)
    (by
      rintro n s c ⟨a, b, d, rfl, ha, hb, hd⟩
      have w : W.enc = .struct "ValueModelWeights" W.fields := rfl
      have ms : Bridge.assoc "min_video_duration_ms" W.fields = some (i32V W.min_video_duration_ms) := by
        simp [Bridge.Weights.fields, sir]
      have e := from_eq h W c
      cases x with
      | false =>
        refine ⟨_, ?_, a, b, d, rfl, by omega, by omega, by omega⟩
        subst hf hr
        simp [enclose, sir, w, ms, e]
      | true =>
        have g := exclude_eq fm c (c.2.phoenix_scores.getD {})
        have ks : ∃ p q r, flags c.2.payload = [p, q, r] := by cases c.2.payload <;> exact ⟨_, _, _, rfl⟩
        obtain ⟨p, q, r, k⟩ := ks
        have one : ∀ (a : Nat) (p : Bool), a + (n + 1) < 2 ^ 64 → (Bridge.mkInt .u64 ((a : Int) + if p then 1 else 0) : Option (Val α)) =
            some (.int .u64 ((a + if p then 1 else 0 : Nat) : Int)) := by
          intro a p h; rw [fits]
          · cases p <;> simp
          · cases p <;> simp [Bridge.IntTy.lo, Bridge.IntTy.hi] <;> omega
        refine ⟨_, ?_, a + (if p then 1 else 0), b + (if q then 1 else 0), d + (if r then 1 else 0), rfl,
          by split <;> omega, by split <;> omega, by split <;> omega⟩
        subst hf hr
        rw [k] at g
        simp [enclose, sir, w, ms, e, candV, ofC, Bridge.Inputs.enc, Bridge.Inputs.fields, ForYou.Scoring.candInput, g, roundW, one, ha, hb, hd])
    r.candidates 0 _ ⟨0, 0, 0, rfl, by simpa using hl, by simpa using hl, by simpa using hl⟩
  rw [show ((0 : Nat) : Int) = 0 from rfl] at q
  rw [q]
  subst hr
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> by_cases hd : 0 < d <;>
    simp [sir, round, ha, hb, hd]

end ScoringInputs
