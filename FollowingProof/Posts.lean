import FollowingProof.Texts

/-!
`post_candidate_to_scored_post`, run from its text, and how its posts differ from those of the other feeds.
-/
namespace FollowingProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X : Type} (F : Facts X) (post : Rs)

/-- The post of the Following feed for a candidate. The fields that are not listed have their default. -/
def followingPost (c : Entry.Candidate) : Entry.Post where
  tweetId := c.tweetId
  authorId := c.authorId
  retweetedTweetId := c.retweetedTweetId.getD 0
  retweetedUserId := c.retweetedUserId.getD 0
  inReplyToTweetId := c.inReplyToTweetId.getD 0
  score := Entry.narrow (c.score.getD 0)
  inNetwork := c.inNetwork.getD false
  servedType := c.servedType.getD 0
  lastScoredMs := c.lastScoredAtMs.getD 0
  predictionRequestId := c.predictionRequestId.getD 0
  ancestors := c.ancestors
  tombstoneAncestorIds := c.tombstoneAncestorIds
  ancestorUsers := c.ancestorUsers
  quotedUserId := c.quotedUserId.getD 0
  screenNames := Entry.screenNames c
  visibilityReason := c.visibilityReason.map F.reason
  tweetTypeMetrics := c.tweetTypeMetrics.getD []
  followingRepliedUserIds := c.followingRepliedUserIds
  brandSafetyVerdict := c.brandSafetyVerdict.getD 3
  sfaScore := c.sfaScore
  safetyLabelTypes := c.safetyLabels.filterMap F.label
  tweetText := c.tweetText

/-- The fields `fs` of a struct expression make `p'` out of `p`. -/
def Builds (fns : Fns X) (env : Env X) (fs : Rs) (p p' : Entry.Post) : Prop :=
  ∃ vs, inits F fns fs env = some (vs, env) ∧ buildPost p vs = some p'

variable {F} in
theorem Builds.cons {fns : Fns X} {env : Env X} {f : String} {e r : Rs} {p p₁ p' : Entry.Post} (v : V X) (value : ev F fns e env = some (v, env))
    (set : setPost p f (signed f v) = some p₁) (rest : Builds F fns env r p₁ p') : Builds F fns env (.cons (.init f e) r) p p' := by
  obtain ⟨vs, a, b⟩ := rest
  exact ⟨(f, signed f v) :: vs, by simp only [inits, value, Option.bind_some, a, Option.map_some], by simp only [buildPost, set, Option.bind_some, b]⟩

variable {F} in
theorem Builds.nil {fns : Fns X} {env : Env X} {p : Entry.Post} : Builds F fns env .nil p p := ⟨[], rfl, rfl⟩

/-! The fields that hold a list. -/
section
variable (p : Entry.Post)
theorem set_ancestors (v : List Nat) : setPost p "ancestors" (signed "ancestors" (natsV (X := X) v)) = some { p with ancestors := v } := by
  simp (decide := true) only [setPost, signed, ite_true, ite_false, asNats_enc, Option.map_some]
theorem set_tombstone_ancestor_ids (v : List Nat) : setPost p "tombstone_ancestor_ids" (signed "tombstone_ancestor_ids" (natsV (X := X) v)) = some { p with tombstoneAncestorIds := v } := by
  simp (decide := true) only [setPost, signed, ite_true, ite_false, asNats_enc, Option.map_some]
theorem set_ancestor_users (v : List Nat) : setPost p "ancestor_users" (signed "ancestor_users" (natsV (X := X) v)) = some { p with ancestorUsers := v } := by
  simp (decide := true) only [setPost, signed, ite_true, ite_false, asNats_enc, Option.map_some]
theorem set_screen_names (v : List (Nat × String)) : setPost p "screen_names" (signed "screen_names" (mapV (X := X) v)) = some { p with screenNames := v } := by
  simp (decide := true) only [setPost, signed, ite_true, ite_false, asMap_enc, Option.map_some]
theorem set_tweet_type_metrics (v : List Nat) : setPost p "tweet_type_metrics" (signed "tweet_type_metrics" (natsV (X := X) v)) = some { p with tweetTypeMetrics := v } := by
  simp (decide := true) only [setPost, signed, ite_true, ite_false, asNats_enc, Option.map_some]
theorem set_following_replied_user_ids (v : List Nat) : setPost p "following_replied_user_ids" (signed "following_replied_user_ids" (natsV (X := X) v)) = some { p with followingRepliedUserIds := v } := by
  simp (decide := true) only [setPost, signed, ite_true, ite_false, asNats_enc, Option.map_some]
theorem set_safety_label_types (v : List Int) : setPost p "safety_label_types" (signed "safety_label_types" (.list (v.map .int) : V X)) = some { p with safetyLabelTypes := v } := by
  simp (decide := true) only [setPost, signed, ite_true, ite_false, asInts_enc, Option.map_some]
theorem set_visibility_reason (v : Option Nat) (g : Nat → Nat) : setPost p "visibility_reason"
    (signed "visibility_reason" (optV (fun r => .con "FilteredReason" (.nat (g r))) v : V X)) = some { p with visibilityReason := v.map g } := by
  cases v <;> rfl
theorem set_sfa_score (v : Option Nat) : setPost p "sfa_score" (signed "sfa_score" (optV f64V v : V X)) = some { p with sfaScore := v } := by
  cases v <;> rfl
end

/-- **The text gives this post**, for every candidate. -/
theorem post_text (n : Nat) (c : Entry.Candidate) :
    fnRun F (level F post (n + 1)) Src.toScoredPost [candV c] = some (.post (followingPost F c), []) := by
  have names := level_call F post (f := "get_screen_names") rfl (names_text F (level F post n) c)
  obtain ⟨fs, h⟩ := candRead (X := X) c
  rw [h.eq] at names ⊢
  generalize level F post (n + 1) = fns at names ⊢
  have b : ∀ fields : Rs, Builds F fns [("candidate", .struct "PostCandidate" fs)] fields {} (followingPost F c) →
      fnRun F fns (.fn "post_candidate_to_scored_post" (.cons (.param (.var "candidate") (.addr (.ty "PostCandidate" .nil))) .nil) (.ty "ScoredPost" .nil)
        (.blk (.cons (.struct "ScoredPost" fields (.call (.var "Default::default") .nil)) .nil))) [.struct "PostCandidate" fs] =
          some (.post (followingPost F c), []) := by
    rintro fields ⟨vs, x, y⟩
    evals [x, y]
  refine b _ ?_
  refine .cons (.nat c.tweetId) (by evals [h.tweet]) rfl ?_
  refine .cons (.nat c.authorId) (by evals [h.author]) rfl ?_
  refine .cons (.nat (c.retweetedTweetId.getD 0)) (by have x := h.retweeted; cases e : c.retweetedTweetId <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (.nat (c.retweetedUserId.getD 0)) (by have x := h.retweetedUser; cases e : c.retweetedUserId <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (.nat (c.inReplyToTweetId.getD 0)) (by have x := h.reply; cases e : c.inReplyToTweetId <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (f32V (Entry.narrow (c.score.getD 0))) (by have x := h.score; cases e : c.score <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (.bool (c.inNetwork.getD false)) (by have x := h.network; cases e : c.inNetwork <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (.int (c.servedType.getD 0)) (by have x := h.served; cases e : c.servedType <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (.nat (c.lastScoredAtMs.getD 0)) (by have x := h.scored; cases e : c.lastScoredAtMs <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (.nat (c.predictionRequestId.getD 0)) (by have x := h.prediction; cases e : c.predictionRequestId <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (natsV c.ancestors) (by evals [h.ancestors]) (set_ancestors _ _) ?_
  refine .cons (natsV c.tombstoneAncestorIds) (by evals [h.tombstones]) (set_tombstone_ancestor_ids _ _) ?_
  refine .cons (natsV c.ancestorUsers) (by evals [h.ancestorUsers]) (set_ancestor_users _ _) ?_
  refine .cons (.nat (c.quotedUserId.getD 0)) (by have x := h.quoted; cases e : c.quotedUserId <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (mapV (Entry.screenNames c)) (by evals [names]) (set_screen_names _ _) ?_
  refine .cons (optV (fun r => .con "FilteredReason" (.nat (F.reason r))) c.visibilityReason)
    (by have x := h.reason; cases e : c.visibilityReason <;> rw [e] at x <;> evals [x] <;> rfl)
    (set_visibility_reason ..) ?_
  refine .cons (natsV (c.tweetTypeMetrics.getD [])) (by have x := h.metrics; cases e : c.tweetTypeMetrics <;> rw [e] at x <;> evals [x] <;> rfl)
    (set_tweet_type_metrics _ _) ?_
  refine .cons (natsV c.followingRepliedUserIds) (by evals [h.replied]) (set_following_replied_user_ids _ _) ?_
  refine .cons (.int (c.brandSafetyVerdict.getD 3)) (by have x := h.verdict; cases e : c.brandSafetyVerdict <;> rw [e] at x <;> evals [x] <;> rfl) rfl ?_
  refine .cons (optV f64V c.sfaScore) (by evals [h.sfa])
    (set_sfa_score _ _) ?_
  refine .cons (.list ((c.safetyLabels.filterMap F.label).map .int)) ?_ (set_safety_label_types _ _) ?_
  · have list : (c.safetyLabels.filterMap F.label).map (V.int (X := X)) = c.safetyLabels.filterMap fun l => (F.label l).map .int := by
      rw [List.map_filterMap]
    rw [list]
    refine same_text (by simp) (filter_map_text (g := fun l => .struct "SafetyLabelInfo" [("label_type", .int l)]) (same_text (by simp) (by evals [h.labels])) fun l => ?_)
    cases e : F.label l <;> evals [applied, e] <;> rfl
  refine .cons (.str c.tweetText) (by evals [h.text]) rfl ?_
  exact .nil

/-! ## Compared with the other feeds -/

/-- **What Following leaves out.** `Entry.toPost` is the conversion of the other feeds. A post of Following is the same but for seven fields: these
keep their default, whatever the candidate holds. The visibility reason goes through one more library call. -/
theorem following_differs (q : Entry.Query) (c : Entry.Candidate) : followingPost F c = { Entry.toPost q F.label c with
    visibilityReason := c.visibilityReason.map F.reason
    predictedDwellSec := none, topicFeedbackTopic := none, topicFeedbackTopicId := none, aiTrendName := none, aiTrendId := none
    underTheHood := none, nsfwAuthorAds := false } := rfl

/-- The score is `f64` in the candidate and `f32` in the post. Narrowing keeps the order of the selected posts, but two different scores may
become equal. A missing score becomes 0. -/
theorem scores_narrowed {cs : List Entry.Candidate} (scored : ∀ c ∈ cs, ∃ s, c.score = some s ∧ Entry.Ordered s)
    (h : cs.Pairwise fun a b => Entry.order 63 (b.score.getD 0) ≤ Entry.order 63 (a.score.getD 0)) :
    (cs.map (followingPost F)).Pairwise fun a b => Entry.order 31 b.score ≤ Entry.order 31 a.score := by
  rw [List.pairwise_map]
  refine h.imp_of_mem fun ha hb hab => ?_
  obtain ⟨_, ea, oa⟩ := scored _ ha
  obtain ⟨_, eb, ob⟩ := scored _ hb
  simp only [ea, eb, Option.getD_some] at hab
  simpa [followingPost, ea, eb] using Entry.narrow_mono ob oa hab

end FollowingProof
