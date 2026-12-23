import ReplyPathProof.Rows

/-!
How many scores DPP returns.

What `dpp_model::rank_with_memo` computes is a parameter everywhere else. Its closing expression is read here, because `ranked_candidates`
cuts the reply to the length of that list. The rest of the function is outside the fragment of the parser.
-/
namespace ReplyPathProof
open Bridge (Rs Val FloatModel assoc u64 u32V i64V usz optV boolV)
open ScoringInputs (Ans Fn Req Sent sentV reqV)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {α : Type} [Arith α]

-- An excerpt. The body is the closing expression of `rank_with_memo` in vm-ranker/scoring/dpp_model.rs, byte for byte. The signature
-- is not upstream: it names the two variables that the expression reads. `checks/RankReplyPath.py` confirms the place and that no
-- `return` or `?` comes before it.
reply_item Src.dppClosing r##"fn closing(req: &RankRequest, served: HashMap<u64, f64>) -> Vec<f64> {
    req.candidates
        .iter()
        .map(|c| served.get(&c.tweet_id).copied().unwrap_or(0.0))
        .collect()
}"##

def closingFn (fm : FloatModel α) : Fn α := callFn { fm } "Self" Src.dppClosing

/-- A `HashMap<u64, f64>`. -/
def scoreMap (l : List (Nat × α)) : List (Val α × Val α) := l.map fun p => (u64 p.1, .flt p.2)

/-- The scores of the posts: what the map has for the id, or 0.0. -/
def closed (fm : FloatModel α) (l : List (Nat × α)) (cs : List (Sent α)) : List α :=
  cs.map fun c => ((l.find? (·.1 = c.2.tweet_id)).map (·.2)).getD (fm.lit 0 1)

omit [Arith α] in
theorem lookup_map (l : List (Nat × α)) (n : Nat) : lookup (scoreMap l) (n : Int) = (l.find? (·.1 = n)).map fun p => .flt p.2 := by
  induction l with
  | nil => rfl
  | cons p l h =>
    simp only [lookup, scoreMap, List.map_cons, List.find?_cons, u64] at h ⊢
    by_cases e : p.1 = n
    · simp [e]
    · have e' : ¬ (p.1 : Int) = (n : Int) := by omega
      simp only [e, e', decide_false]; exact h

/-- **The parsed closing expression**, for any map. -/
theorem closing_run (fm : FloatModel α) (q : Call α) (l : List (Nat × α)) :
    closingFn fm [q.enc, .map (scoreMap l)] = .ok (.list ((closed fm l q.core.candidates).map .flt), [none, none]) := by
  obtain ⟨⟨id, viewer, f, tp, a, b, cs⟩, mid, comp, dpp⟩ := q
  simp [closingFn, sir, Src.dppClosing, Call.enc, coreFields, reqV]
  generalize hf : ScoringInputs.enclose _ _ = f
  rw [ScoringInputs.mapF_pure (f := f) (g := fun c : Sent α => .flt (((l.find? (·.1 = c.2.tweet_id)).map (·.2)).getD (fm.lit 0 1)))]
  · simp [sir, closed]
  · intro c; subst hf
    have := lookup_map l c.2.tweet_id
    cases h : l.find? (·.1 = c.2.tweet_id) <;> rw [h] at this <;> simp [ScoringInputs.enclose, sir, sentV, u64, this, h, optV]

omit [Arith α] in
theorem closed_length (fm : FloatModel α) (l : List (Nat × α)) (cs : List (Sent α)) : (closed fm l cs).length = cs.length := by simp [closed]

end ReplyPathProof
