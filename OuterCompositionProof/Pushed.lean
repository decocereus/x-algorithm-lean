import OuterCompositionProof.Conditions
import OuterCompositionProof.Flow

/-!
A pushed post in a whole request, with the texts of the source, of the filters and of the selector.
-/
namespace OuterComposition
open ServerProof (FeedItem Query History)
open WiringProof PathProof
open StageProof (Trace sourceCall)
open OuterSource (Copy Clients lookup)
open ForYou

variable {X : Type} {D : OuterSource.Reads X} {W : History X Built → World D} {s : Live X} {h : History X Built} {q : Query X} {t : Trace (Query X) (FeedItem X) Built}
  {r : Delivery.Result (Query X) (FeedItem X)}

/-- **A finished request with a pushed post `id`.** `Copy id` is an ordinary post with that ID, or a plain repost of it.

1. The source of the notification was on, and it asked for `id`. If the service knew the post, the source gave one push item for it. **If not, it gave nothing.**
2. No other one of the seven sources gave a push item.
3. **In both cases, each copy from Phoenix was filtered out, and the answer has no copy.**

So a missing post has no ordinary copy in the answer, and no source gave it as a push item.
`PushOrigin.push_from_source` separately covers the selector under the assumptions in `notes/PushOrigin.md`. -/
theorem pushed (T : FromTexts D W s) (A : ∀ h, Agrees (W h).filters (s.outer h)) (did : s.ForYouDid h q t r) {id : Nat} (asks : r.query.pushToHomePostId = some id) :
    ∃ rs, Within [] t ((s.outerRun h).fetches.join ((asked s h r.query).map (sourceCall r.query))) rs ∧
      (∃ (i : Nat) (k : Built) (o : Option (List (FeedItem X))) (C : Clients), (asked s h r.query)[i]? = some k ∧ k.type = "PushToHomeSource" ∧ rs[i]? = some o ∧
        ((∃ p, p.post = id ∧ o = some [D.feed { piece := .push p }] ∧ ∃ m c, C.core [id] = .gave m ∧ lookup id m = some (.ok (some c))) ∨
          ((o = none ∨ o = some []) ∧ ∃ m, C.core [id] = .gave m ∧ ∀ c, lookup id m ≠ some (.ok (some c))))) ∧
      (∀ (i : Nat) (k : Built) (items : List (FeedItem X)), (asked s h r.query)[i]? = some k → k ≠ scoredPosts → k.type ≠ "PushToHomeSource" → rs[i]? = some (some items) →
        ∀ x ∈ items, ∃ m, x = D.feed m ∧ ∀ p, m.piece ≠ .push p) ∧
      (∀ y ∈ merged rs, Copy id y → y ∈ r.filtered) ∧ ∀ x ∈ r.selected, ¬ Copy id x :=
  OuterSource.pushed_request (T.filters h) T.sources (by intros; exact push_source_on (A h) _ (by assumption) _) (T.after.selector h) did asks

end OuterComposition
