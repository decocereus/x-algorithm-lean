import QuotePipelineProof.Posts
import FreshQuotesProof.Route
import EarlySelectionProof.Wired
import Bridge.Quota

/-!
From the ids that the sources return to the values that the scorer gets.

`handoff` starts with the list that the parsed `execute_stages` of `RetrievalRoutes.lean` retrieves. That model has ids only, so the fields of a post are attached here by id. `sieve` runs twelve parsed filters, each
on what the one before it kept. `before` attaches the made-up predictions to what is left. The kernel runs all of it, and **the values at the end are those that the scorer is run on**, field by field.
-/
namespace QuotePipelineProof
open Bridge (Val Arg Env Res pctx callFn relatedFn ageCtx fieldV)
open Bridge.Machine (f64)
open SelectorProof (me)
open ForYou.Scoring (Post')
open RequestPathProof (Extras)
open LocalValueProof.Witness (pow)
open OutcomeProof (Cand)
open EarlySelectionProof (pairOf dropFn retweetFn oonFn)
open FreshQuotesProof (near far quoting)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. The candidates -/

abbrev Row := Post' Float × Extras Float × Side

/-- **What the hydrators leave of a post, made up**: every field but the predictions, which come later. -/
def arrived (r : Row) : Val Float := (seated { r.1 with phoenix_scores := {} } r.2.1 r.2.2).enc
def lookup (found : Bool) (id : Nat) : Option Row := (given found).find? fun r => r.1.tweet_id == id

/-- **The candidates of the request**: the ids that the parsed run retrieves, in its order, each with the fields of its post. No list of posts is given. -/
def handoff (found : Bool) : Option (List (Val Float)) :=
  (RetrievalRoutes.seen {} (answers := FreshQuotesProof.fetched)).bind fun r => r.retrieved.mapM fun id => (lookup found id).map arrived

theorem handoff_is (found : Bool) : handoff found = some ((given found).map arrived) := by
  unfold handoff
  rw [FreshQuotesProof.fresh_route.1]
  cases found <;> same_run

/-! ## 2. The filters -/

/-- A filter: its name, the value of `self`, and its parsed `filter`. -/
structure Gate where
  name : String
  self : Val Float
  run : List (Arg Float) → Env Float → Res Float (Val Float)

/-- An hour in nanoseconds. -/
def hour : Nat := 3600 * 10 ^ 9
/-- The clock of `AgeFilter`, and the time in an id. **Both are made up**: post `n` is `n` hours old. A real id has another time in it. -/
def now : Nat := 10 ^ 18
def created (id : Nat) : Option Nat := some (now - id * hour)

/-- **The filters that are run here**, in the order of the constructor: eleven that are on in every request, and `FairShareRankingFilter`, which is on in a fresh request with an action sequence unless a decider stops it.
Their `enable` is not run. If the last one is off it keeps every post, as it does here. -/
def gates : List Gate := [
  ⟨"DropDuplicatesFilter", me, dropFn (f64 pow)⟩,
  ⟨"CoreDataHydrationFilter", me, callFn (pctx (f64 pow)) "Self" Bridge.Src.coreDataFilter⟩,
  ⟨"AgeFilter", .struct "AgeFilter" [("max_age", .int .u128 ((48 * hour : Nat) : Int))], callFn (ageCtx (f64 pow) now created) "Self" Bridge.Src.ageFilter⟩,
  ⟨"SelfTweetFilter", me, callFn (pctx (f64 pow)) "Self" Bridge.Src.selfTweetFilter⟩,
  ⟨"OONRetweetReplyFilter", me, oonFn (f64 pow)⟩,
  ⟨"OONNsfwSimclustersFilter", me, callFn (pctx (f64 pow)) "Self" Bridge.Src.oonNsfwFilter⟩,
  ⟨"RetweetDeduplicationFilter", me, retweetFn (f64 pow)⟩,
  ⟨"IneligibleSubscriptionFilter", me, callFn (pctx (f64 pow)) "Self" Bridge.Src.subscriptionFilter⟩,
  ⟨"PreviouslySeenPostsBackupFilter", me, callFn (pctx (f64 pow) [("related_post_ids_iter", relatedFn (f64 pow))]) "Self" Bridge.Src.seenBackupFilter⟩,
  ⟨"PreviouslyServedPostsFilter", me, callFn (pctx (f64 pow) [("related_post_ids_iter", relatedFn (f64 pow))]) "Self" Bridge.Src.servedFilter⟩,
  ⟨"AuthorSocialgraphFilter", me, callFn (pctx (f64 pow)) "Self" Bridge.Src.socialgraphFilter⟩,
  ⟨"FairShareRankingFilter", me, callFn (pctx (f64 pow) [("selection_mask", Bridge.maskFn (f64 pow))]) "Self" Bridge.Src.fairShareFilter⟩]

/-- The two filters that are on in every request and are not run: their texts call a Bloom filter and a tokenizer. -/
def notRun : List String := ["PreviouslySeenPostsFilter", "ViewerMutedKeywordFilter"]
/-- **At the published defaults the constructor has thirteen filters that are always on and three that depend on the request.** Eleven of the thirteen and one of the three run here, in its order. -/
theorem gates_listed : gates.map (·.name) = ((Activation.phoenix "filters").map (·.name)).filter (fun n => (Activation.named .on (Activation.phoenix "filters") ++ ["FairShareRankingFilter"]).contains n && !notRun.contains n) ∧
    (Activation.named .on (Activation.phoenix "filters")).length = 13 ∧ notRun.all (Activation.named .on (Activation.phoenix "filters")).contains = true ∧
    Activation.named .request (Activation.phoenix "filters") = ["VideoFilter", "TopicIdsFilter", "FairShareRankingFilter"] ∧ gates.length = 12 := by decide +kernel

/-- One filter on what is left. The second list has all that was removed so far. -/
def Gate.step (q : Val Float) (t : Option (List (Val Float) × List (Val Float))) (g : Gate) : Option (List (Val Float) × List (Val Float)) := do
  let t ← t
  match g.run [.val g.self, .val q, .val (.list t.1)] [] with
  | .ok v _ => (pairOf v).map fun r => (r.1, t.2 ++ r.2)
  | _ => none
/-- The filters, one after the other. It is `none` if one of them panics or cannot be run. -/
def sieve (gs : List Gate) (q : Val Float) (vs : List (Val Float)) : Option (List (Val Float) × List (Val Float)) := gs.foldl (Gate.step q) (some (vs, []))

/-- **Both quotes pass all twelve, unchanged in every field**, whether or not the quote was found, and for all values of the two switches. -/
theorem quotes_pass (found dedup debias : Bool) : sieve gates (query dedup debias).enc ((given found).map arrived) = some ((given found).map arrived, []) := by
  cases found <;> cases dedup <;> cases debias <;> same_run

/-! ## 3. The predictions -/

def idOf (v : Val Float) : Nat := match fieldV "tweet_id" v with
  | some (.int _ n) => n.toNat
  | _ => 0
/-- `PhoenixScores` with these predictions and no continuous values. -/
def scoresV (s : ForYou.Scoring.Scores Float) : Val Float := LocalValueProof.homeScoresV s [("continuous_values", .list [])]
/-- **The predictions, made up**: 0.45 for post 1 and 0.5 for post 2. The step writes the field `phoenix_scores` and no other. It stands for `PhoenixScorer`, which is not run here. -/
def predict (v : Val Float) : Option (Val Float) := (lookup true (idOf v)).bind fun r => OutcomeProof.setField "phoenix_scores" (scoresV r.1.phoenix_scores) v

/-- With the predictions the values are the candidates of the scorer. -/
theorem predicted (found : Bool) : ((given found).map arrived).mapM predict = some ((cands found).map Cand.enc) := by cases found <;> same_run

/-- **All that happens before the ranker**, on one list of values. -/
def before (found : Bool) (q : Val Float) : Option (List (Val Float)) := (handoff found).bind fun vs => (sieve gates q vs).bind fun r => r.1.mapM predict

/-- **The scorer gets these candidates.** They are the result of the run and not an assumption. -/
theorem before_is (found dedup debias : Bool) : before found (query dedup debias).enc = some ((cands found).map Cand.enc) := by
  unfold before
  rw [handoff_is]
  show (sieve gates (query dedup debias).enc ((given found).map arrived)).bind (fun r => r.1.mapM predict) = _
  rw [quotes_pass]
  exact predicted found

/-! ## 4. Other inputs -/

/-- The ids that are kept and removed by all twelve, for these posts. -/
def ends (rows : List Row) (h : Habits := {}) (gs : List Gate := gates) : Option (List Nat × List Nat) := (sieve gs (query true true h).enc (rows.map arrived)).map fun r => (r.1.map idOf, r.2.map idOf)

/-- Posts 1 and 2 by the two authors, both in the network. They differ from each other in the id and the author only. -/
def both (retweeted : Option Nat) (x : Extras Float) (author : Option Nat) : List Row :=
  let side : Side := { from_ inside false with quotedAuthor := if x.quoted.isSome then author else none, repostedAuthor := if retweeted.isSome then author else none }
  [({ near (f64 pow) with retweeted := retweeted }, x, side), ({ near (f64 pow) with tweet_id := 2, author_id := 12, retweeted := retweeted }, x, side)]
def twoQuotes : List Row := both none quoting (some 13)
def twoReposts : List Row := both (some 99) {} (some 13)
/-- All filters but `RetweetDeduplicationFilter`. -/
def withoutRetweet : List Gate := gates.filter fun g => g.name != "RetweetDeduplicationFilter"

/-- **Two quotes of post 99 both stay. Of two reposts of it one stays**, although all four posts are from followed authors. It is `RetweetDeduplicationFilter` that takes the second: without it both stay. -/
theorem quotes_or_reposts : ends twoQuotes = some ([1, 2], []) ∧ ends twoReposts = some ([1], [2]) ∧ ends twoReposts {} withoutRetweet = some ([1, 2], []) := by decide +kernel

/-- **A quote does not count as the post it quotes.** If the viewer was served post 99, or saw it, both reposts go and both quotes stay. A quote that was served itself goes. -/
theorem served_before : ends twoQuotes { served := [99] } = some ([1, 2], []) ∧ ends twoReposts { served := [99] } = some ([], [2, 1]) ∧
    ends twoQuotes { impressed := [99] } = some ([1, 2], []) ∧ ends twoReposts { impressed := [99] } = some ([], [2, 1]) ∧ ends twoQuotes { served := [1] } = some ([2], [1]) := by decide +kernel

/-- **The filters can remove the two quotes.** Blocking the quoted author 13 removes both, and muting that author removes none. Blocking or muting author 11 removes post 1. -/
theorem blocked_or_muted : ends twoQuotes { blocked := [13] } = some ([], [1, 2]) ∧ ends twoQuotes { muted := [13] } = some ([1, 2], []) ∧
    ends twoQuotes { blocked := [11] } = some ([2], [1]) ∧ ends twoQuotes { muted := [11] } = some ([2], [1]) := by decide +kernel

/-- One post twice, a post of 49 hours, a post of the viewer, and a post without an author, each beside post 2. -/
def beside (p : Post' Float) : List Row := [(p, quoting, from_ inside true), (far (f64 pow), quoting, from_ retrieval true)]
theorem others_removed : ends (beside (far (f64 pow))) = some ([2], [2]) ∧ ends (beside { near (f64 pow) with tweet_id := 49 }) = some ([2], [49]) ∧ ends (beside { near (f64 pow) with tweet_id := 48 }) = some ([48, 2], []) ∧
    ends (beside { near (f64 pow) with author_id := 9 }) = some ([2], [1]) ∧ ends (beside { near (f64 pow) with author_id := 0 }) = some ([2], [1]) := by decide +kernel

end QuotePipelineProof
