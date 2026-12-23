import ContentProof.Rule
import ReplyPathProof.Parts

/-! The calls of the text with the rule in place of the loop, and the place of the text in `ReplyPathProof`. -/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand)
open ReplyPathProof (slotsV)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α] {fm : FloatModel α} (t : List (String × Val α)) {Q : Val α} {cs : List (RankCand α)}

/-- **The text gives the scores of the rule.** `posts`: each finite score has a post. -/
theorem rule_run (F : fm.finite = Arith.fin) (T : Machine.Totals fm) (M : Message Q cs) (md5 : Bool) (l : List (Option α))
    (on : assoc "ContentDedupEnabled" t = some (.bool true)) (h5 : assoc "ContentDedupUseMd5" t = some (.bool md5)) (few : l.length < 2 ^ 64)
    (posts : ∀ i x, l[i]? = some (some x) → Arith.fin x = true → i < cs.length) :
    applyFn fm [Q, .some (.struct "Params" t), slotsV l] = .ok (.unit, [none, none, some (slotsV (cleared md5 cs l))]) := by
  rw [apply_on t F T M md5 l on h5 few fun p m => posts p.1 p.2 (ranked_mem m).1 (ranked_mem m).2, passes_cleared]

/-- **A finite score without a post is an index out of range.** -/
theorem range_run (F : fm.finite = Arith.fin) (T : Machine.Totals fm) (M : Message Q cs) (md5 : Bool) (l : List (Option α))
    (on : assoc "ContentDedupEnabled" t = some (.bool true)) (h5 : assoc "ContentDedupUseMd5" t = some (.bool md5)) (few : l.length < 2 ^ 64)
    {i : Nat} {x : α} (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (out : cs.length ≤ i) :
    applyFn fm [Q, .some (.struct "Params" t), slotsV l] = .panic :=
  apply_out t F T M md5 l on h5 few ⟨(i, x), (ranked_perm l).mem_iff.mpr ((mem_present l i x).mpr ⟨hi, fx⟩), out⟩

/-- In `ReplyPathProof` the body of content dedup is a parameter, `O.dedup`. **If it is the rule, that function is the text.** -/
theorem entry_is (F : fm.finite = Arith.fin) (T : Machine.Totals fm) (M : Message Q cs) (O : ReplyPathProof.Outside α) {k : ReplyPathProof.Switches α}
    (H : ReplyPathProof.Has t k) (on : k.dedup = true) (l : List (Option α)) (rule : O.dedup l = .ok (cleared k.md5 cs l)) (few : l.length < 2 ^ 64)
    (posts : ∀ i x, l[i]? = some (some x) → Arith.fin x = true → i < cs.length) :
    ReplyPathProof.dedupFn fm O [Q, .some (.struct "Params" t), slotsV l] = applyFn fm [Q, .some (.struct "Params" t), slotsV l] := by
  refine (ReplyPathProof.dedup_run fm O Q (t := some t) (k := some k) H l).trans ?_
  have e : ReplyPathProof.deduped O (some k) l = .ok (cleared k.md5 cs l) := by
    show (if k.dedup then O.dedup l else .ok l) = _
    rw [on, rule] <;> rfl
  have on' : assoc "ContentDedupEnabled" t = some (.bool true) := by rw [H.dedup, on]
  rw [ReplyPathProof.on_slots, e]
  exact (rule_run t F T M k.md5 l on' H.md5 few posts).symm

end ContentProof
