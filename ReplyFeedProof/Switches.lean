import ReplyFeedProof.Cases

/-! What the published `enable` texts say to the one query of a run. -/
namespace ReplyFeedProof
open RouteProof (Ask Store decided decided_sound)
open Activation (Abs)
open WiringProof (Built phoenix condition)
open LateSelectionProof (lateFilter)
open LateSelectionProof.Examples (V)
open SelectorProof (me)

/-! ## The two video filters -/

/-- What is known of a query whose `exclude_videos` is `b`: that, and nothing else. -/
def excludes (b : Bool) : Ask → Abs
  | .field f => if f = "exclude_videos" then .one (.ofBool b) else .top
  | _ => .top
theorem excludes_has {s : Store} {b : Bool} (h : s.field "exclude_videos" = .ofBool b) (other : List Nat → Activation.V) : s.Has other (excludes b) where
  field f := by
    unfold excludes
    by_cases e : f = "exclude_videos"
    · subst e; simpa [Abs.has] using h
    · simp [e, Abs.has]
  switch _ := trivial
  other _ := trivial
/-- `ReplyFeed.one_field_decides_both` explains the statement. -/
theorem both_video {s : Store} {b : Bool} (h : s.field "exclude_videos" = .ofBool b) (other : List Nat → Activation.V) :
    s.enabled other Activation.Component.VideoFilter = some b ∧ s.enabled other Activation.Component.AncestorVideoFilter = some b := by
  have has := excludes_has h other
  have known : decided (excludes b) Activation.Component.VideoFilter = some b ∧ decided (excludes b) Activation.Component.AncestorVideoFilter = some b := by
    cases b <;> decide +kernel
  exact ⟨decided_sound known.1 has, decided_sound known.2 has⟩
/-- The query of a case has the `exclude_videos` of the case. -/
theorem noVideos_field (c : Case) : (store c.query).field "exclude_videos" = .ofBool c.noVideos := rfl

/-- The two filters in the lists of the parsed constructor, and whether each is on. -/
def videoFilters (q : AttachProof.Query Float) : List (String × Bool) :=
  ((phoenix.filters ++ phoenix.postFilters).filter fun k => ["VideoFilter", "AncestorVideoFilter"].contains k.type).map fun k => (k.type, on k q)
theorem video_filters : videoFilters parentAhead.query = [("VideoFilter", false), ("AncestorVideoFilter", false)] ∧
    videoFilters withoutVideos.query = [("VideoFilter", true), ("AncestorVideoFilter", true)] := by decide +kernel

/-! ## All filters and scorers -/

def onIn (ks : List Built) (q : AttachProof.Query Float) : List String := (ks.filter (on · q)).map (·.type)

theorem early_on : onIn phoenix.filters parentAhead.query = ["DropDuplicatesFilter", "CoreDataHydrationFilter", "AgeFilter", "SelfTweetFilter", "OONRetweetReplyFilter", "OONNsfwSimclustersFilter",
      "RetweetDeduplicationFilter", "IneligibleSubscriptionFilter", "PreviouslySeenPostsFilter", "PreviouslySeenPostsBackupFilter", "PreviouslyServedPostsFilter", "ViewerMutedKeywordFilter",
      "AuthorSocialgraphFilter", "FairShareRankingFilter"] ∧
    (phoenix.filters.filter fun k => !on k parentAhead.query).map (·.type) = ["ZeroFavCodivertFilter", "NewUserSoftNsfwFilter", "NonNsfwConsumerSoftNsfwFilter", "VideoFilter", "TopicIdsFilter",
      "NewUserMinEngagementFilter", "InventoryHoldoutFilter", "FavHoldoutFilter"] := by decide +kernel
theorem scorers_on : onIn phoenix.scorers parentAhead.query = ["PhoenixScorer", "VMRanker"] := by decide +kernel
theorem late_on : onIn phoenix.postFilters parentAhead.query = ["VFFilter", "AncillaryVFFilter", "DedupConversationFilter"] := by decide +kernel
/-- The two sources that have posts in these requests are on. -/
theorem sources_on : ["ThunderSource", "PhoenixSource"].all (onIn phoenix.sources parentAhead.query).contains = true := by decide +kernel

/-! ## The other reading of `enable`

In the run the five scorers and the five late filters are asked with the evaluators of `FiveProof` and `LateSelectionProof`, on the encoded query. That gives the same. -/

/-- What those evaluators say, or `none` for another component. -/
def asked (c : Case) (k : Built) (q : AttachProof.Query Float) : Option Bool := match c.outer.part ⟨false, false⟩ k.type with
  | some (v, s) => (match s.enable [v, q.enc] {} with | .ok (.bool b) _ => some b | _ => none)
  | none => match lateFilter c.outer.fm c.late.picker k.type with
    | some f => (match f.on [.val me, .val q.enc] [] with | .ok (.bool b) _ => some b | _ => none)
    | none => none
def agrees (c : Case) : Bool := (phoenix.scorers ++ phoenix.postFilters).all fun k => decide (asked c k c.query = some (on k c.query))
theorem both_readings : agrees parentAhead = true ∧ agrees withoutVideos = true := by decide +kernel

/-! ## The published defaults -/

/-- The switches that the `enable` texts of these components read. -/
def switchesRead (ks : List Built) : List String := (ks.flatMap fun k => match condition k with
  | some c => (RouteProof.reads c).filterMap fun a => (match a with | .switch p => some (plain p) | _ => none)
  | none => []).eraseDups
/-- Those that have another value in the query than the published default. -/
def changed (q : AttachProof.Query Float) (ks : List Built) : List String :=
  (switchesRead ks).filter fun p => !decide (some ((store q).switch p) = Activation.published p)

/-- **No filter and no scorer is on or off because of a switch that differs from its published default.** -/
theorem defaults_kept : changed parentAhead.query (phoenix.filters ++ phoenix.scorers ++ phoenix.postFilters) = [] := by decide +kernel
/-- Of all switches that some `enable` of the pipeline reads, one differs. A query hydrator reads it, which does nothing here. -/
theorem one_changed : changed parentAhead.query (phoenix.query ++ phoenix.dependent ++ phoenix.sources ++ phoenix.hydrators ++ phoenix.filters ++ phoenix.scorers ++ [phoenix.selector] ++
    phoenix.post ++ phoenix.postFilters) = ["EnableViewerColdStart"] := by decide +kernel
end ReplyFeedProof
