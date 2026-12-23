import FiveProof.Select
import AttachProof.Ranked

/-!
The posts that the first three scorers leave, with the fields that the last two scorers and `select` read as well. `whole` proves the laws of `Lens`
for them, from the encoding of `AttachProof`. So all five scorers and the selector run on one and the same value.
-/
namespace FiveProof
open Bridge (Val assoc setAssoc overlay Source)
open PageProof (oflt u32)
variable {F : Type}
set_option linter.unusedSimpArgs false

/-- The four fields that the first three scorers do not read or write. -/
structure More (F : Type) where
  /-- `page_rl_exploration_prob` -/
  prob : Option F := none
  /-- `carousel_only` -/
  only : Bool := false
  /-- `video_carousel_extra` -/
  extra : Bool := false
  /-- `retrieval_sources` -/
  sources : List (Source F) := []

def More.fields (m : More F) : List (String × Val F) := [("page_rl_exploration_prob", oflt m.prob), ("carousel_only", .bool m.only),
  ("video_carousel_extra", .bool m.extra), ("retrieval_sources", .list (m.sources.map Source.enc))]

/-- **A `PostCandidate` with every field that any of the five scorers or `select` reads or writes.** All others are in `post.post.rest`, with any
values. -/
structure Whole (F : Type) where
  post : AttachProof.Post F
  more : More F := {}
  /-- A structure has one field of each name. These are the three that `select` writes. -/
  rest_ok : ∀ p ∈ post.post.rest, p.1 ≠ "score" ∧ p.1 ≠ "carousel_only" ∧ p.1 ≠ "video_carousel_extra" := by simp

/-- The post in the terms of `AttachProof`, which has these four fields in `rest`. -/
def Whole.full (w : Whole F) : AttachProof.Post F := { w.post with post := { w.post.post with rest := w.more.fields ++ w.post.post.rest } }
abbrev Whole.enc (w : Whole F) : Val F := w.full.enc
abbrev Whole.id (w : Whole F) : Nat := w.post.id
/-- `get_original_tweet_id` -/
abbrev Whole.original (w : Whole F) : Nat := w.post.original

def Whole.fields (w : Whole F) : List (String × Val F) := [
  ("tweet_id", OutcomeProof.u64 w.post.post.tweet_id), ("author_id", ColdProof.u64 w.post.post.author_id),
  ("in_reply_to_tweet_id", ColdProof.optV ColdProof.u64 w.post.post.in_reply_to_tweet_id),
  ("retweeted_tweet_id", ColdProof.optV ColdProof.u64 w.post.post.retweeted_tweet_id),
  ("author_followers_count", ColdProof.optV (.int .i32) w.post.post.author_followers_count),
  ("view_count_on_home", ColdProof.optV ColdProof.u64 w.post.post.view_count_on_home),
  ("fav_count", ColdProof.optV (.int .i64) w.post.post.fav_count),
  ("language_code", ColdProof.optV .str w.post.post.language_code)] ++ (w.post.fields ++ (w.post.extra ++ (w.more.fields ++ w.post.post.rest)))
theorem whole_enc (w : Whole F) : w.enc = .struct "PostCandidate" w.fields := rfl

/-- What the last two scorers and `select` read of it. -/
def Whole.view (w : Whole F) : PageProof.Cand F where
  post := { tweet_id := w.post.post.tweet_id, retweeted_tweet_id := w.post.post.retweeted_tweet_id, in_reply_to_tweet_id := w.post.post.in_reply_to_tweet_id
            score := w.post.score, has_video := w.post.hasVideo, media_count := w.post.media, carousel_only := w.more.only
            video_carousel_extra := w.more.extra, retrieval_sources := w.more.sources, video_open_score := w.post.marks.scores.videoOpen }
  slot := w.post.marks.slot
  prob := w.more.prob

def Whole.page (w : Whole F) (x y : Option F) : Whole F := { w with post := { w.post with score := x }, more := { w.more with prob := y } }
def Whole.clear (w : Whole F) : Whole F := { w with post := { w.post with score := none }, more := { w.more with only := true } }
def Whole.mark (w : Whole F) : Whole F := { w with more := { w.more with extra := true } }

theorem overlay_append (fs a b : List (String × Val F)) : overlay fs (a ++ b) = overlay fs a ++ overlay fs b := by
  induction a with
  | nil => rfl
  | cons p a ih => obtain ⟨f, v⟩ := p; simp [overlay, ih]

theorem optV_same {α : Type} (e : α → Val F) (x : Option α) : OutcomeProof.optV e x = Bridge.optV e x := by cases x <;> rfl
theorem cold_same {α : Type} (e : α → Val F) (x : Option α) : ColdProof.optV e x = Bridge.optV e x := by cases x <;> rfl

section
local macro "field" : tactic => `(tactic| (intro w; simp [Whole.fields, Whole.view, AttachProof.Post.fields, AttachProof.Post.extra, More.fields, assoc,
  AttachProof.fltV, optV_same, cold_same]; try rfl))
/-- **The laws of `Lens` hold for these posts.** Each is a read or a write of one field of the encoded post. -/
def whole : Lens F (Whole F) where
  fields := Whole.fields
  view := Whole.view
  id_ := by field
  repost_ := by field
  reply_ := by field
  score_ := by field
  slot_ := by field
  video_ := by field
  media_ := by field
  only_ := by field
  sources_ := by field
  predictions w := [("video_open_score", AttachProof.fltV w.post.marks.scores.videoOpen), ("completion_score", AttachProof.fltV w.post.marks.scores.completion),
    ("continuous_values", .map w.post.marks.scores.values), ("home_video_continuation_secs", AttachProof.fltV w.post.marks.scores.videoSecs),
    ("home_profile_visit_secs", AttachProof.fltV w.post.marks.scores.profileSecs), ("home_future_time_5m_secs", AttachProof.fltV w.post.marks.scores.futureSecs)] ++
    w.post.marks.scores.rest
  predictions_ := by field
  open_ := by field
  page := Whole.page
  page_score := by
    intro w x
    simp [Whole.fields, Whole.view, Whole.page, AttachProof.Post.fields, AttachProof.Post.extra, setAssoc, oflt, optV_same]
  page_prob := by
    intro w x
    simp [Whole.fields, Whole.view, Whole.page, AttachProof.Post.fields, AttachProof.Post.extra, More.fields, setAssoc]
  page_view _ _ _ := rfl
  page_page _ _ _ _ _ := rfl
  page_self _ := rfl
  clear := Whole.clear
  clear_ := by
    intro w
    have h := TopKProof.overlay_rest [("score", .none), ("carousel_only", .bool true)] w.post.post.rest fun p hp => by
      simp [assoc, (w.rest_ok p hp).1.symm, (w.rest_ok p hp).2.1.symm]
    simp [Whole.fields, Whole.clear, AttachProof.Post.fields, AttachProof.Post.extra, More.fields, overlay_append, overlay, assoc, h, OutcomeProof.optV]
  clear_view _ := rfl
  mark := Whole.mark
  mark_ := by
    intro w
    have h := TopKProof.overlay_rest [("video_carousel_extra", .bool true)] w.post.post.rest fun p hp => by
      simp [assoc, (w.rest_ok p hp).2.2.symm]
    simp [Whole.fields, Whole.mark, AttachProof.Post.fields, AttachProof.Post.extra, More.fields, overlay_append, overlay, assoc, h]
  mark_view _ := rfl
end

theorem whole_same (w : Whole F) : (whole (F := F)).enc w = w.enc := rfl

/-- What the first three scorers leave of whole posts are whole posts. They do not touch what `more` has. -/
theorem regain : ∀ (ws : List (Whole F)) (out : List (AttachProof.Post F)), out.map (·.post) = (ws.map Whole.full).map (·.post) →
    ∃ ws' : List (Whole F), out = ws'.map Whole.full ∧ ws'.map (·.more) = ws.map (·.more) ∧ ws'.map (·.post.post) = ws.map (·.post.post)
  | [], [], _ => ⟨[], rfl, rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, p :: out, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨ws', e, m, i⟩ := regain ws out h.2
    refine ⟨{ post := { p with post := w.post.post }, more := w.more, rest_ok := w.rest_ok } :: ws', ?_, by simp [m], by simp [i]⟩
    rw [e, List.map_cons]
    congr 1
    show p = { p with post := w.full.post }
    rw [← h.1]
end FiveProof
