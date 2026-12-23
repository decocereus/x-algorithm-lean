import AttachProof.Ids
import AttachProof.Parts

/-! The ids that Home Mixer sends, and those that the published ranker answers with. The texts are in `AttachProof/Ids.lean`. -/
namespace AttachProof
open Bridge (Rs Val assoc)
open OutcomeProof (M Fn Env u64 usz optV fieldOf mapF_pure)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
variable {F : Type} (A : Services F)

/-! ## What is sent -/

/-- **Phoenix gets the original id** as the `tweet_id` of a post, for both requests: `as_tweet_info` is behind each. -/
theorem phoenix_gets (p : Post F) : sentAs A Src.tweetInfo "tweet_id" [("self", p.enc)] = pure (u64 p.original) := by
  unfold sentAs
  rw [show built "tweet_id" Src.tweetInfo = some (.mcall (.var "self") "get_original_tweet_id" .nil .nil) from rfl]
  runs [original_run]

/-- It is also told the id of the repost, in another field. So Phoenix could use either id when it asks the ranker. -/
theorem phoenix_told (p : Post F) : sentAs A Src.tweetInfo "retweeting_tweet_id" [("self", p.enc)] =
    pure (orZero (p.post.retweeted_tweet_id.map fun _ => p.id)) := by
  unfold sentAs
  rw [show built "retweeting_tweet_id" Src.tweetInfo = some (.ite (.mcall (.field (.var "self") "retweeted_tweet_id") "is_some" .nil .nil)
    (.blk (.cons (.field (.var "self") "tweet_id") .nil)) (.blk (.cons (.int 0 "") .nil))) from rfl]
  cases h : p.post.retweeted_tweet_id <;> runs [h, orZero]

/-- **The ranker gets the own id** as the `tweet_id` of a candidate. -/
theorem ranker_gets (p : Post F) : sentAs A Src.rankCandidate "tweet_id" [("c", p.enc)] = pure (u64 p.id) := by
  unfold sentAs
  rw [show built "tweet_id" Src.rankCandidate = some (.field (.var "c") "tweet_id") from rfl]
  runs []

/-- It is told the original in another field. -/
theorem ranker_told (p : Post F) : sentAs A Src.rankCandidate "retweeted_tweet_id" [("c", p.enc)] = pure (orZero p.post.retweeted_tweet_id) := by
  unfold sentAs
  rw [show built "retweeted_tweet_id" Src.rankCandidate = some (.mcall (.field (.var "c") "retweeted_tweet_id") "unwrap_or" .nil (.cons (.int 0 "") .nil)) from rfl]
  cases h : p.post.retweeted_tweet_id <;> runs [h, orZero]

/-! ## What the published ranker answers -/

/-- **Row `i` of the answer has the id of candidate `i`.** So the published ranker answers no other ids, and if there is a score for each
candidate it leaves none out. `wide`: the value model has an entry for each candidate, otherwise Rust panics. -/
theorem answered (ws : List (Wanted F)) (xs : List F) (v : Option (Valued F))
    (wide : ∀ y, v = some y → ws.length ≤ y.weighted.length ∧ ∀ h, y.heads = some h → ws.length ≤ h.length) :
    answeredFn A [rankRequest ws, .list (xs.map .flt), optV Valued.enc v] =
      pure (.list (((ws.zip xs).mapIdx Prod.mk).map fun x => rowOf v x.1 x.2.1.id x.2.2)) := by
  have h : ((ws.map Wanted.enc).zip (xs.map Val.flt)).map (fun x => Val.tup [x.1, x.2]) = (ws.zip xs).map fun x => Val.tup [x.1.enc, Val.flt x.2] := by
    rw [List.zip_map, List.map_map]; rfl
  have f (w : Wanted F) : fieldOf "tweet_id" w.enc = some (u64 w.id) := by simp [Wanted.enc, fieldOf, assoc]
  have small : ∀ x ∈ (ws.zip xs).mapIdx Prod.mk, x.1 < ws.length := by
    intro x m
    obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.mp m
    simp only [List.length_zip] at lt
    show i < _; omega
  unfold answeredFn Src.rankedCandidates
  cases v with
  | none =>
    runs [rankRequest, zipFn, h, fieldOf]
    rw [mapF_pure _ (fun x : Nat × Wanted F × F => .tup [usz x.1, .tup [x.2.1.enc, .flt x.2.2]]) (fun x => rowOf none x.1 x.2.1.id x.2.2) _ (fun x _ => by
      refine quiet_pure _ _ ?_
      runs [f, orEmptyFn, rowOf])]
    runs []
  | some y =>
    obtain ⟨w, hd⟩ := wide y rfl
    runs [rankRequest, zipFn, h, fieldOf]
    rw [mapF_pure _ (fun x : Nat × Wanted F × F => .tup [usz x.1, .tup [x.2.1.enc, .flt x.2.2]]) (fun x => rowOf (some y) x.1 x.2.1.id x.2.2) _ (fun x m => by
      refine quiet_pure _ _ ?_
      have a : x.1 < y.weighted.length := Nat.lt_of_lt_of_le (small x m) w
      have g1 : fieldOf "weighted" y.enc = some (.list (y.weighted.map .flt)) := by simp [Valued.enc, fieldOf, assoc]
      have g2 : fieldOf "top_heads" y.enc = some (optV .list y.heads) := by simp [Valued.enc, fieldOf, assoc]
      cases e : y.heads with
      | none => runs [f, g1, g2, e, orEmptyFn, rowOf, OutcomeProof.index, usz, a]
      | some h =>
        have b : x.1 < h.length := Nat.lt_of_lt_of_le (small x m) (hd h e)
        runs [f, g1, g2, e, orEmptyFn, rowOf, OutcomeProof.index, usz, a, b])]
    runs []
end AttachProof
