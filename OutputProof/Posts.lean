import OutputProof.Laws
import OutputProof.SourcePosts

/-!
`candidates_to_scored_posts`, from its text.

`candidates_become_posts` says that running the text on any candidates gives `Entry.toPosts` of them: one post for each
candidate, in the same order, with every one of the 30 fields. So the facts that `Entry.lean` proves about the written
model hold for the text.
-/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}

def headV (t : Entry.Head) : V X := .struct "pb::HeadContribution"
  [("head", .str t.name), ("contribution", f64V t.contribution), ("share", f64V t.share)]

/-- `PostCandidate`: the fields that the text reads, and the two that `post_scores` reads. -/
def candFields (c : Entry.Candidate) : List (String × V X) :=
  [("tweet_id", .nat c.tweetId), ("author_id", .nat c.authorId), ("retweeted_tweet_id", optV .nat c.retweetedTweetId),
   ("retweeted_user_id", optV .nat c.retweetedUserId), ("in_reply_to_tweet_id", optV .nat c.inReplyToTweetId),
   ("score", optV f64V c.score), ("in_network", optV .bool c.inNetwork), ("served_type", optV (enumV "ServedType") c.servedType),
   ("last_scored_at_ms", optV .nat c.lastScoredAtMs), ("prediction_request_id", optV .nat c.predictionRequestId),
   ("ancestors", natsV c.ancestors), ("tombstone_ancestor_ids", natsV c.tombstoneAncestorIds), ("ancestor_users", natsV c.ancestorUsers),
   ("quoted_user_id", optV .nat c.quotedUserId), ("author_screen_name", optV .str c.authorScreenName),
   ("retweeted_screen_name", optV .str c.retweetedScreenName), ("visibility_reason", optV .nat c.visibilityReason),
   ("tweet_type_metrics", optV natsV c.tweetTypeMetrics), ("following_replied_user_ids", natsV c.followingRepliedUserIds),
   ("brand_safety_verdict", optV (enumV "BrandSafetyVerdict") c.brandSafetyVerdict), ("sfa_score", optV f64V c.sfaScore),
   ("safety_labels", .list (c.safetyLabels.map fun l => .struct "SafetyLabel" [("label_type", .int l)])), ("tweet_text", .str c.tweetText),
   ("phoenix_scores", .struct "PhoenixScores" [("dwell_time", optV f64V c.dwellTime)]),
   ("topic_feedback_topic", optV .str c.topicFeedbackTopic), ("topic_feedback_topic_id", optV .str c.topicFeedbackTopicId),
   ("ai_trend_name", optV .str c.aiTrendName), ("ai_trend_id", optV .str c.aiTrendId), ("nsfw_author_ads", optV .bool c.nsfwAuthorAds),
   ("weighted_score", optV f64V c.weightedScore), ("top_heads", .list (c.topHeads.map headV))]

def candV (c : Entry.Candidate) : V X := .struct "PostCandidate" (candFields c)

theorem fieldOf_cand (f : String) (c : Entry.Candidate) : fieldOf (X := X) f (candV c) = lookup f (candFields c) := rfl

/-- What the text calls. `label` is `safety_label_to_proto`. `shown` and `model` stand for the two functions of
`under_the_hood`, whose values are only used in the field of that name. -/
structure PostNeeds where
  label : Int → Option Int
  shown : Bool
  model : String

def PostNeeds.world (N : PostNeeds) (names : List (V X) → Ans X) : World X where
  checks := true
  const p := if p = "BrandSafetyVerdict::MediumRisk" then .some (enumV "BrandSafetyVerdict" 3) else .none
  call f as :=
    if f = "get_screen_names" then names as
    else if f = "safety_label_to_proto" then (match as with | [.int l] => .ok (optV .int (N.label l)) | _ => .stuck)
    else if f = "under_the_hood::includes_top_heads" then .ok (.bool N.shown)
    else if f = "under_the_hood::post_scores" then (match as with
      | [_, c] => (match fieldOf "weighted_score" c, fieldOf "top_heads" c with
        | .some w, .some t => .ok (.struct "pb::UnderTheHoodScores" [("weighted_score", w), ("value_model", .str N.model), ("top_heads", t)])
        | _, _ => .stuck)
      | _ => .stuck)
    else .stuck

/-- The world of `candidates_to_scored_posts`: `get_screen_names` is its text too. -/
def PostNeeds.full (N : PostNeeds) : World X := N.world (run (N.world fun _ => .stuck) Src.getScreenNames)

section
variable (N : PostNeeds) (g : List (V X) → Ans X)
theorem world_names (as : List (V X)) : (N.world g).call "get_screen_names" as = g as := rfl
theorem world_label (l : Int) : (N.world g).call "safety_label_to_proto" [.int l] = .ok (optV .int (N.label l)) := rfl
theorem world_shown (q : V X) : (N.world g).call "under_the_hood::includes_top_heads" [q] = .ok (.bool N.shown) := rfl
theorem world_scores (q : V X) (c : Entry.Candidate) : (N.world g).call "under_the_hood::post_scores" [q, candV c] =
    .ok (headsV ⟨c.weightedScore, N.model, c.topHeads⟩) := rfl
theorem world_medium : (N.world g).const "BrandSafetyVerdict::MediumRisk" = .some (enumV "BrandSafetyVerdict" 3) := rfl
theorem world_none : (N.world g).const "None" = .none := rfl
end

theorem bytes_or (o : Option (List Nat)) (env : Env X) (s : Res X (V X)) :
    elim (optV natsV o) (.ok (.list []) env) (fun w => .ok w env) s = .ok (natsV (o.getD [])) env := by cases o <;> rfl

theorem finite_positive (a : Nat) : (finite64 a && above a 0) = Entry.finitePositive a := by
  have i : Entry.infinity64 < 2 ^ 63 := by decide
  have : above a 0 = decide (0 < a ∧ a ≤ Entry.infinity64) := by
    simp only [above, Entry.order, Entry.Ordered]
    apply decide_eq_decide.2
    by_cases h : a < 2 ^ 63 <;> simp only [h, ite_true, ite_false] <;> simp <;> omega
  rw [this, Bool.eq_iff_iff]
  simp only [finite64, Entry.finitePositive, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, h0, h1⟩
    rw [Nat.mod_eq_of_lt (by omega)] at h
    exact ⟨h0, h⟩
  · rintro ⟨h0, h⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨h, h0, by omega⟩

/-- `d.is_finite() && *d > 0.0`, as the evaluator reaches it. -/
theorem dwell_test (a : Nat) : (if finite64 a = true then above a 0 else false) = Entry.finitePositive a := by
  rw [← finite_positive]
  cases finite64 a <;> rfl

theorem optV_map {α β : Type} (f : α → β) (g : β → V X) (o : Option α) : optV g (o.map f) = optV (fun a => g (f a)) o := by
  cases o <;> rfl

theorem names_run (N : PostNeeds) (c : Entry.Candidate) : run (N.world (X := X) fun _ => .stuck) Src.getScreenNames [candV c] =
    .ok (mapV ((Entry.screenNames c).map fun s => (.nat s.1, .str s.2))) := by
  unfold Src.getScreenNames
  steps [fieldOf_cand, candFields]
  cases h1 : c.authorScreenName <;> cases h2 : c.retweetedScreenName <;> cases h3 : c.retweetedUserId <;>
    steps [fieldOf_cand, candFields, h1, h2, h3, optV, mapV, List.map_nil] <;>
    simp [insertKey, Entry.screenNames, h1, h2, h3, same, number, List.filter]
  rename_i a b d
  by_cases h : d = c.authorId
  · simp [h, bne]
  · have h' : (c.authorId == d) = false := by simp; omega
    have h'' : ((d : Int) == (c.authorId : Int)) = false := by simp; omega
    simp [bne, h', h'']

theorem post_run (N : PostNeeds) (q : V X) (cs : List Entry.Candidate) (query : Entry.Query)
    (shown : N.shown = (query.isUnderTheHoodRequest || Entry.headsShown query))
    (model : N.model = if query.switches.ranking then "vm_ranker" else "weighted") :
    run N.full Src.candidatesToScoredPosts [q, .list (cs.map candV)] = .ok (.list ((Entry.toPosts query N.label cs).map postV)) := by
  unfold Src.candidatesToScoredPosts
  steps []
  rw [each_map _ candV (fun c => postV (Entry.toPost query N.label c))]
  · simp [Entry.toPosts, Function.comp_def]
  · intro c _
    unfold PostNeeds.full
    steps [fieldOf_cand, candFields, world_names, world_label, world_shown, world_scores, world_medium, world_none, names_run, bytes_or, greater, dwell_test]
    rw [eachSome_map _ _ V.int N.label _ c.safetyLabels (fun l _ => by steps [world_label])]
    steps [fieldOf_cand, candFields, world_names, world_label, world_shown, world_scores, world_medium, world_none, names_run, bytes_or, greater, dwell_test]
    have heads : (if N.shown = true then V.some (headsV ⟨c.weightedScore, N.model, c.topHeads⟩) else (V.none : V X)) =
        optV headsV (Entry.toPost query N.label c).underTheHood := by
      simp only [Entry.toPost, shown, model]
      split <;> rfl
    rw [heads]
    simp only [postV, Entry.toPost, optV_map]
    rfl

end OutputProof
