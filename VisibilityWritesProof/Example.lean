import VisibilityStageProof.Example
import VisibilityWritesProof.Defined

/-!
# The seven texts do write

`Follows` is also true of a hydrator that writes nothing, and `VisibilityStage` used such hydrators in its example. The results here exclude that reading:

* the seven `.._run` theorems have what each text computes for a few posts. The kernel evaluates them. Posts change, old values are overwritten or cleared, and posts without an answer
  stay as they were;
* `following_writes_visibility` is the control. It runs an eighth published `apply`, of `VFFollowingCandidateHydrator`, which is **not** among the eleven. That text does write the
  action, the reason and the flag, the evaluator does so too, and `Fits` holds of it as well. So neither the evaluator nor `Fits` protects these fields. The seven texts leave them alone;
* `eleven_write` runs all eleven one after another on a post that has their 18 fields. Each field changes, and the post keeps its `Drop`;
* `stage_example` is the whole stage with the eleven of `written`, two failed lookups, and both filters.

All values are made up. They say nothing about X's services.
-/
namespace VisibilityWrites
open TimelineProof (Val Cand)
open HydrationProof.Published
set_option autoImplicit false

/-- Post `i` with these fields. -/
def post (i : Nat) (fs : List (String × Val)) : Val := .struct "PostCandidate" (("tweet_id", .nat i) :: fs)

/-! ## Five with `zip` -/

-- The first post gets a value. The second has the answer `None`, and the third has none, so both keep the old value.
kernel_eq mutualFollowJaccard_run : runApply mutualFollowJaccardApply .none .none (.list [.some (.some (.str "0.5")), .none])
    [post 1 [("mutual_follow_jaccard", .none)], post 2 [("mutual_follow_jaccard", .some (.str "0.1"))], post 3 [("mutual_follow_jaccard", .some (.str "0.2"))]] =
  some [post 1 [("mutual_follow_jaccard", .some (.str "0.5"))], post 2 [("mutual_follow_jaccard", .some (.str "0.1"))], post 3 [("mutual_follow_jaccard", .some (.str "0.2"))]]

-- `Some(None)` is an answer and clears the old value.
kernel_eq immersiveAuthor_run : runApply immersiveAuthorEngagementCountsApply .none .none (.list [.some .none, .some (.some (.str "new"))])
    [post 1 [("immersive_author_engagement_counts", .some (.str "old"))], post 2 [("immersive_author_engagement_counts", .none)]] =
  some [post 1 [("immersive_author_engagement_counts", .none)], post 2 [("immersive_author_engagement_counts", .some (.str "new"))]]

kernel_eq immersivePost_run : runApply immersivePostEngagementCountsApply .none .none (.list [.some .none, .some (.some (.str "new"))])
    [post 1 [("immersive_post_counts", .some (.str "old"))], post 2 [("immersive_post_counts", .none)]] =
  some [post 1 [("immersive_post_counts", .none)], post 2 [("immersive_post_counts", .some (.str "new"))]]

-- This text has no `if let`, so an answer `None` clears the old value. The third answer has no post.
kernel_eq videoEmbedding_run : runApply videoEmbeddingApply .none .none (.list [.none, .some (.list [.str "1.0"]), .none])
    [post 1 [("video_embedding", .some (.list []))], post 2 [("video_embedding", .none)]] =
  some [post 1 [("video_embedding", .none)], post 2 [("video_embedding", .some (.list [.str "1.0"]))]]

-- Three fields at once.
kernel_eq videoMedia_run : runApply videoMediaApply .none .none
    (.list [.none, .some (.struct "VideoMedia" [("aspect_ratio", .some (.str "1.5")), ("media_id", .some (.nat 9)), ("md5_hashes", .none)])])
    [post 1 [("video_aspect_ratio", .none), ("video_media_id", .some (.nat 7)), ("video_md5_hashes", .none)],
     post 2 [("video_aspect_ratio", .none), ("video_media_id", .some (.nat 7)), ("video_md5_hashes", .some (.list []))]] =
  some [post 1 [("video_aspect_ratio", .none), ("video_media_id", .some (.nat 7)), ("video_md5_hashes", .none)],
    post 2 [("video_aspect_ratio", .some (.str "1.5")), ("video_media_id", .some (.nat 9)), ("video_md5_hashes", .none)]]

/-! ## Two with `enumerate` and `remove` -/

-- The entry for position 1 goes to the second post. The first has no entry and loses its old value.
kernel_eq aiTrendFeedbackContext_run : runApply aiTrendFeedbackContextApply .none .none (.map [(1, .tup [.str "Trend", .str "42"])])
    [post 1 [("ai_trend_name", .some (.str "Old")), ("ai_trend_id", .some (.str "7"))], post 2 [("ai_trend_name", .none), ("ai_trend_id", .none)]] =
  some [post 1 [("ai_trend_name", .none), ("ai_trend_id", .none)], post 2 [("ai_trend_name", .some (.str "Trend")), ("ai_trend_id", .some (.str "42"))]]

-- Two maps, which need not have the same keys.
kernel_eq topicFeedbackContext_run : runApply topicFeedbackContextApply .none .none
    (context "TopicFeedbackContext" [(0, .tup [.str "Chess", .str "3"])] [(1, .list [.str "Go"])])
    [post 1 [("topic_feedback_topic", .none), ("topic_feedback_topic_id", .none), ("grok_topics", .some (.list []))],
     post 2 [("topic_feedback_topic", .some (.str "Old")), ("topic_feedback_topic_id", .none), ("grok_topics", .none)]] =
  some [post 1 [("topic_feedback_topic", .some (.str "Chess")), ("topic_feedback_topic_id", .some (.str "3")), ("grok_topics", .none)],
    post 2 [("topic_feedback_topic", .none), ("topic_feedback_topic_id", .none), ("grok_topics", .some (.list [.str "Go"]))]]

/-! ## The control -/

-- The `apply` of `VFFollowingCandidateHydrator`. It is not in the stage of For You.
kernel_eq vfFollowing_run : runApply vfFollowingApply .none .none
    (.list [.some (.struct "Visibility" [("action", .some (.ctor "Action::Allow" [])), ("reason", .none), ("drop_ancillary_posts", .bool true)])])
    [post 1 [("visibility_action", .none), ("visibility_reason", .some (.str "old")), ("drop_ancillary_posts", .none)]] =
  some [post 1 [("visibility_action", .some (.ctor "Action::Allow" [])), ("visibility_reason", .none), ("drop_ancillary_posts", .some (.bool true))]]

theorem vfFollowing_fits : Fits vfFollowingApply :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, "candidate", .var "visibility", some (.var "visibility"), rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The control.** This text fits as well, `Fields` reads off that it may write the three visibility fields, and the evaluator does write them (`vfFollowing_run`). -/
theorem following_writes_visibility : Fits vfFollowingApply ∧ (VisibilityStage.Text.two vfFollowingApply).writes = some VisibilityStage.held ∧
    Hydration.spares VisibilityStage.held (VisibilityStage.Text.two vfFollowingApply).writes = false :=
  ⟨vfFollowing_fits, by decide +kernel, by decide +kernel⟩

/-! ## The eleven one after another -/

/-- What the four plain ones hydrate for every post. -/
def hydrated : Val := .struct "PostCandidate" [("brand_safety_verdict", .some (.str "Safe")), ("sfa_score", .some (.str "0.1")), ("safety_labels", .list [.str "Label"]),
  ("tweet_type_metrics", .some (.list [.nat 1])), ("following_replied_user_ids", .list [.nat 7]), ("ancestor_has_video", .some (.bool true))]

/-- What each of the seven fetches. There is an answer for the first post only. -/
def fetched : List (String × Val) := [
  ("MutualFollowJaccardHydrator", .list [.some (.some (.str "0.5"))]),
  ("TopicFeedbackContextHydrator", context "TopicFeedbackContext" [(0, .tup [.str "Chess", .str "3"])] [(0, .list [.str "Go"])]),
  ("AiTrendFeedbackContextHydrator", .map [(0, .tup [.str "Trend", .str "42"])]),
  ("VideoMediaHydrator", .list [.some (.struct "VideoMedia" [("aspect_ratio", .some (.str "1.5")), ("media_id", .some (.nat 9)), ("md5_hashes", .some (.list [.str "ab"]))])]),
  ("VideoEmbeddingHydrator", .list [.some (.list [.str "1.0"])]),
  ("ImmersiveAuthorEngagementCountsHydrator", .list [.some (.some (.str "author counts"))]),
  ("ImmersivePostEngagementCountsHydrator", .list [.some (.some (.str "post counts"))])]

/-- The free part of the hydrator with this name. It is on and does not panic. A fetched value of the stage is read as the value inside it. -/
def supply (name : String) : Free Val where
  ctx := {}
  self := .none
  enable := fun _ => true
  hydrate := fun _ cs => some (cs.map fun _ => .ok hydrated)
  fetch := fun _ _ => some (.ok (.cand ((TimelineProof.assoc name fetched).getD .none)))
  query := fun q => q
  read := fun v => match v with
    | .cand c => c
    | _ => .none

theorem supply_returns (name : String) (t : VisibilityStage.Text) (q : Val) (cs : List Val) : (supply name).Returns t q cs := by
  cases t with
  | one _ => exact fun h => Option.some_ne_none _ (show some _ = none from h)
  | two _ => exact fun h => Option.some_ne_none _ (show some _ = none from h)

/-- Post `i`, which holds `p` and the fields `fs`. -/
def shown (i : Nat) (p : VisibilityTransfer.Shown) (fs : List (String × Val)) : Cand :=
  { id := i, inNetwork := some true,
    rest := [("visibility_action", TimelineProof.optAct p.1), ("visibility_reason", .none), ("drop_ancillary_posts", TimelineProof.optBool p.2)] ++ fs }

/-- The fields that the eleven write, before them. -/
def blank : List (String × Val) := [
  ("brand_safety_verdict", .none), ("sfa_score", .none), ("safety_labels", .list []), ("tweet_type_metrics", .none), ("following_replied_user_ids", .list []),
  ("mutual_follow_jaccard", .none), ("topic_feedback_topic", .none), ("topic_feedback_topic_id", .none), ("grok_topics", .none), ("ai_trend_name", .none), ("ai_trend_id", .none),
  ("video_aspect_ratio", .none), ("video_media_id", .none), ("video_md5_hashes", .none), ("video_embedding", .none), ("ancestor_has_video", .none),
  ("immersive_author_engagement_counts", .none), ("immersive_post_counts", .none)]

/-- And after them. -/
def filled : List (String × Val) := [
  ("brand_safety_verdict", .some (.str "Safe")), ("sfa_score", .some (.str "0.1")), ("safety_labels", .list [.str "Label"]), ("tweet_type_metrics", .some (.list [.nat 1])),
  ("following_replied_user_ids", .list [.nat 7]), ("mutual_follow_jaccard", .some (.str "0.5")), ("topic_feedback_topic", .some (.str "Chess")),
  ("topic_feedback_topic_id", .some (.str "3")), ("grok_topics", .some (.list [.str "Go"])), ("ai_trend_name", .some (.str "Trend")), ("ai_trend_id", .some (.str "42")),
  ("video_aspect_ratio", .some (.str "1.5")), ("video_media_id", .some (.nat 9)), ("video_md5_hashes", .some (.list [.str "ab"])), ("video_embedding", .some (.list [.str "1.0"])),
  ("ancestor_has_video", .some (.bool true)), ("immersive_author_engagement_counts", .some (.str "author counts")), ("immersive_post_counts", .some (.str "post counts"))]

-- **All eleven write**, fetched and applied as the stage does it. The `Drop` that the post held stays.
kernel_eq eleven_write : Hydration.inOrder (.none : Val) [(shown 1 (some .Drop, none) blank).enc] (written supply) [(shown 1 (some .Drop, none) blank).enc] =
  some [(shown 1 (some .Drop, none) filled).enc]

/-! ## The whole stage -/

def page : List Cand := [shown 1 (none, none) blank, shown 2 (some .Drop, none) blank, shown 3 (some .Drop, none) blank]

theorem shown_look (i : Nat) (p : VisibilityTransfer.Shown) (fs : List (String × Val)) : VisibilityTransfer.look (shown i p fs).enc = some p :=
  VisibilityTransfer.look_iff.mpr ⟨(shown i p fs).fields, rfl, ⟨rfl, ⟨.none, rfl⟩, rfl⟩⟩

theorem page_looks : (page.map Cand.enc).map VisibilityTransfer.look = VisibilityStage.before.map some := by
  show [VisibilityTransfer.look (shown 1 (none, none) blank).enc, VisibilityTransfer.look (shown 2 (some .Drop, none) blank).enc,
    VisibilityTransfer.look (shown 3 (some .Drop, none) blank).enc] = _
  rw [shown_look, shown_look, shown_look]
  rfl

theorem page_after : VisibilityStage.afterStage VisibilityStage.mixed .none .none (fun _ => true) 0 false [] [] page VisibilityStage.before = VisibilityStage.afterwards := rfl

section
variable {F : Type} (base : Val → Bridge.Cand F) (fm : Bridge.FloatModel F) (fq : Bridge.Query F) (S : HydrationProof.Sched Val Val) (s : HydrationProof.St Val Val)

/-- **The example of `VisibilityStage`, with all eleven hydrators run from their texts** and posts that have the fields they write. Two lookups fail. Post 1 held nothing and stays,
post 2 still held a `Drop` and goes, and post 3 held one but its lookup was answered with `Allow`. -/
theorem stage_example : ∃ v₁ v₂ v₃,
    Hydration.hydratePost S (VisibilityStage.hydrators VisibilityStage.mixed (fun _ => "") .none .none (fun _ => true) (written supply)) VisibilityStage.query
      (page.map Cand.enc) s = .ok (.fut (HydrationProof.cands [v₁, v₂, v₃])) s ∧
    [v₁, v₂, v₃].map VisibilityTransfer.look = VisibilityStage.afterwards.map some ∧
    VisibilityStage.toFilters base fm fq (Hydration.hydratePost S
        (VisibilityStage.hydrators VisibilityStage.mixed (fun _ => "") .none .none (fun _ => true) (written supply)) VisibilityStage.query (page.map Cand.enc) s) =
      .filtered [(VisibilityTransfer.carried base v₁ none none).enc, (VisibilityTransfer.carried base v₃ (some .Allow) (some false)).enc]
        [(VisibilityTransfer.carried base v₂ (some .Drop) none).enc] := by
  obtain ⟨out, run, l, f⟩ := stage_returns VisibilityStage.mixed (fun _ => "") .none .none (fun _ => true) 0 false [] [] base fm fq supply S s page
    VisibilityStage.before page_looks fun t _ _ => supply_returns t.1 t.2 _ _
  rw [page_after] at l f
  obtain ⟨v₁, v₂, v₃, e⟩ := VisibilityStage.three (show out.length = 3 from VisibilityTransfer.looks_length l)
  subst e
  exact ⟨v₁, v₂, v₃, run, l, f⟩
end

end VisibilityWrites
