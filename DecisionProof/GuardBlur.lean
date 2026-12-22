import DecisionProof.Fold

/-! # The guard phase of a round: a blur -/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val)
open Visibility (Hydrators Truth)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable (W : World) (n : Nat) (q : Req) (b : Bool)

set_option maxHeartbeats 8000000 in
/-- The rule is skipped, or the rest of the body runs. -/
theorem guard_blur {f w m e : Hydrators} {facts used : BitVec 64} {h : Hydrators} {rows masks : List Val} {i : Nat}
    {nm : String} {rule : Val} {k : Compiled} (media : Option Val) (hi : rows[i]? = some (rowVal nm rule k))
    (hk : k.kind = .ctor "ActionKind::MediaRestriction" []) {T : Rs} (hT : T ≠ .nil) :
    Res.pop 9 (stmts (ctxOf (program W (n+3)) "") (graft 6 foldBody T)
        ([("expected", word k.expected), ("mask", word k.mask), ("index", .nat i)] ++
          foldEnv q b f (policyVal rows masks used h) facts (foldedVal media none w m e))) =
      if skips W k q b facts f media.isSome then .next (foldEnv q b f (policyVal rows masks used h) facts (foldedVal media none w m e))
      else Res.pop 9 (stmts (ctxOf (program W (n+3)) "") T
        (roundEnv i k nm rule f ++ foldEnv q b f (policyVal rows masks used h) facts (foldedVal media none w m e))) := by
  have g : k.guard = .struct "RuleGuard" [("requirements", hyd k.requirements), ("required_tweet_label", k.tweet),
      ("required_author_label", k.author), ("kind", .ctor "ActionKind::MediaRestriction" []), ("exact", .bool k.exact)] := by
    rw [Compiled.guard, hk]
  simp only [skips, Compiled.blocks, roundEnv, foldEnv, rowVal, g] at hi ⊢
  generalize j : W.rejects _ _ _ = r
  by_cases z : f = 0
  · subst z
    by_cases v : (facts ^^^ k.expected) &&& k.mask = 0
    · cases o : media.isSome <;> cases r <;>
        simp only [de, runs, graft, foldBody, Src.foldFrom, hi, hT, v, j, o, word_xor, word_and, word_zero,
          decide_true, decide_false]
    · simp only [de, graft, foldBody, Src.foldFrom, v, word_xor, word_and, word_zero, decide_true, decide_false]
  · by_cases y : f &&& k.requirements = 0
    · by_cases v : (facts ^^^ k.expected) &&& k.mask = 0
      · cases r <;>
          simp only [de, runs, graft, foldBody, Src.foldFrom, hi, hT, z, y, v, j, word_xor, word_and, word_zero,
            decide_true, decide_false]
      · simp only [de, runs, graft, foldBody, Src.foldFrom, hi, hT, z, y, v, word_xor, word_and, word_zero,
          decide_true, decide_false]
    · simp only [de, runs, graft, foldBody, Src.foldFrom, hi, hT, z, y, word_xor, word_and, word_zero,
        decide_true, decide_false]
end DecisionProof
