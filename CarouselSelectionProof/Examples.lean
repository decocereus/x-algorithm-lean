import CarouselSelectionProof.Wired
import LateSelectionProof.Examples
import MachineBridge

/-!
Posts on which the kernel runs the parsed `select_videos`, on binary64. All values are made up. They show what can happen, and not how often it does.

The carousel score is the video-open prediction. The square root is the identity here. `cosine_similarity` takes it only of the squared norm of an embedding, and every
embedding below has norm 1, where it is right. `checks/CarouselSelection.py` compares the parsed text with `f64::sqrt` in compiled Rust, on other embeddings too.
-/
namespace CarouselSelectionProof.Examples
open Bridge SelectorProof
open LateSelectionProof (Facts Late carouselFn carouselCtx carouselBody queryAfter)
open LateSelectionProof.Examples (V idOf plainV plain_stable)
open TopKProof (TotalLaws)

/-! ## The posts -/

/-- A vertical video of its own author, if nothing else is said. -/
structure Row where
  id : Nat
  /-- `video_open_score` -/
  opening : Option Float
  author : Nat := id
  /-- `retweeted_user_id` -/
  via : Option Nat := none
  replyTo : Option Nat := none
  quoted : Option Nat := none
  count : Option Int := none
  aspect : Option Float := some 0.5625
  codes : Option (List Int) := none
  vector : Option (List Float) := none
  media : Option Nat := none
  hashes : Option (List String) := none
  verdict : String := "BrandSafetyVerdict::Safe"
  labels : List Int := []

def Row.facts (r : Row) : Facts Float where
  tweet_id := r.id
  verdict := some r.verdict
  labels := r.labels.map fun k => ⟨k, []⟩
  media := r.media
  hashes := r.hashes
def Row.details (r : Row) : Details Float where
  author := r.author
  via := r.via
  replyTo := r.replyTo
  quoted := r.quoted
  hasVideo := some true
  mediaCount := r.count
  aspect := r.aspect
  opening := r.opening
  codes := r.codes
  vector := r.vector
def Row.fields (r : Row) : List (String × V) := [
  ("tweet_id", u64 r.id), ("author_id", u64 r.author), ("retweeted_tweet_id", .none), ("retweeted_user_id", optV u64 r.via), ("in_reply_to_tweet_id", optV u64 r.replyTo),
  ("quoted_tweet_id", optV u64 r.quoted), ("ancestors", .list []), ("score", .none), ("has_video", .some (.bool true)), ("media_count", optV i32V r.count),
  ("video_aspect_ratio", optV .flt r.aspect), ("phoenix_scores", .struct "PhoenixScores" [("video_open_score", optV .flt r.opening)]), ("semantic_ids", optV codesV r.codes),
  ("video_embedding", optV vectorV r.vector), ("video_media_id", optV u64 r.media), ("video_md5_hashes", optV (fun l => .list (l.map .str)) r.hashes),
  ("visibility_action", .none), ("drop_ancillary_posts", .none), ("ancestor_has_video", .none), ("video_carousel_extra", .bool false), ("retrieval_sources", .list []),
  ("brand_safety_verdict", .some (ctorV r.verdict)), ("safety_labels", .list (r.facts.labels.map LateSelectionProof.Label.enc))]
def Row.late (r : Row) : Late Float where
  fields := r.fields
  facts := r.facts
  has := {
    id := by kernel_rfl
    repost := by kernel_rfl
    ancestors := by kernel_rfl
    score := by kernel_rfl
    action := by kernel_rfl
    ancillary := by kernel_rfl
    video := by kernel_rfl
    extra := by kernel_rfl
    sources := by kernel_rfl
    verdict := by kernel_rfl
    labels := by kernel_rfl
    media := by kernel_rfl
    hashes := by kernel_rfl
    known := fun a h => by have h : (none : Option (String × List V)) = some a := h; cases h }
def Row.clip (r : Row) : Clip Float where
  post := r.late
  more := r.details
  has := {
    author := by kernel_rfl
    via := by kernel_rfl
    replyTo := by kernel_rfl
    quoted := by kernel_rfl
    hasVideo := by kernel_rfl
    mediaCount := by kernel_rfl
    aspect := by kernel_rfl
    opening := ⟨[("video_open_score", optV .flt r.opening)], by kernel_rfl, by kernel_rfl⟩
    codes := by kernel_rfl
    vector := by kernel_rfl }

/-! ## The call -/

/-- The prediction, 0 if it is missing. -/
def openOf (v : V) : Float := match fieldV "phoenix_scores" v with
  | some p => match fieldV "video_open_score" p with
    | some (.some (.flt x)) => x
    | _ => 0
  | none => 0
def parts : Parts Float where
  fm := Machine.f64 fun a _ => a
  root x := x
  stable := plainV
  score as s := match as with
    | [_, .val v] => .ok (.flt (openOf v)) s
    | _ => .stuck "score"
theorem laws : TotalLaws parts.fm := ⟨(Machine.totals_float fun a _ => a).swap, (Machine.totals_float fun a _ => a).trans⟩
/-- The assumptions of `select_run` hold here. -/
theorem scores : Scores parts .unit fun p => openOf p.enc := ⟨rfl, fun _ _ => rfl⟩

structure Case where
  pool : List Row
  /-- The feed above the carousel. -/
  above : List Row := []
  byAuthor : Bool := true
  levels : Nat := 0
  threshold : Option Float := none
def Case.rule (c : Case) : Rule Float := ⟨c.byAuthor, c.levels, c.threshold⟩
def idsIn : Res Float V → Option (List Nat)
  | .ok (.list vs) _ => some (vs.map idOf)
  | _ => none
/-- The ids that the parsed `select_videos` returns. -/
def Case.run (c : Case) : Option (List Nat) :=
  idsIn (parts.select [.val (.list (c.pool.map fun r => r.clip.enc)), .val (.list (c.above.map fun r => r.late.enc)), .val .unit, .val (.bool c.byAuthor), .val (usz c.levels),
    .val (optV .flt c.threshold)] [])

/-- **The rule says the same**, for every case here. This is `select_run`, so its assumptions can be met. -/
theorem run_choose (c : Case) : c.run =
    some (((choose parts.fm parts.root c.rule (c.above.map Row.late) (fun p => openOf p.enc) (c.pool.map Row.clip)).map Clip.enc).map idOf) := by
  have run := select_run scores plain_stable laws c.rule (c.above.map Row.late) (c.pool.map Row.clip) []
  have e1 : (c.pool.map Row.clip).map Clip.enc = c.pool.map fun r => r.clip.enc := List.map_map
  have e2 : LateSelectionProof.encs (c.above.map Row.late) = .list (c.above.map fun r => r.late.enc) := congrArg Val.list List.map_map
  rw [e1, e2] at run
  exact congrArg idsIn run

/-! ## Results -/

/-- Three videos of three authors. -/
def three : Case := { pool := [{ id := 1, opening := some 0.9 }, { id := 2, opening := some 0.8 }, { id := 3, opening := some 0.7 }] }
/-- The same, but 2 is by the author of 1, or reposts them, or has the media id or a hash of 1. -/
def sameAuthor : Case := { pool := [{ id := 1, opening := some 0.9, author := 10 }, { id := 2, opening := some 0.8, author := 10 }, { id := 3, opening := some 0.7 }] }
def sameOriginal : Case := { pool := [{ id := 1, opening := some 0.9, author := 10 }, { id := 2, opening := some 0.8, via := some 10 }, { id := 3, opening := some 0.7 }] }
def sameMedia : Case := { pool := [{ id := 1, opening := some 0.9, media := some 77 }, { id := 2, opening := some 0.8, media := some 77 }, { id := 3, opening := some 0.7 }] }
def sameHash : Case := { pool := [{ id := 1, opening := some 0.9, hashes := some ["a", "b"] }, { id := 2, opening := some 0.8, hashes := some ["c", "b"] }, { id := 3, opening := some 0.7 }] }
/-- The media of 1 is in the feed above, in a post that the carousel could not show. -/
def seenAbove : Case := {
  pool := [{ id := 1, opening := some 0.9, media := some 77 }, { id := 2, opening := some 0.8 }, { id := 3, opening := some 0.7 }],
  above := [{ id := 90, opening := none, aspect := some 1.5, media := some 77 }] }

/-- **One duplicate takes the whole carousel away.** Three videos that differ make a carousel of three. If one of them has the author, the original author, the media id or a hash
of another, or the media id of a post in the feed above, two are left, and the result is empty. -/
theorem duplicate_empties : three.run = some [1, 2, 3] ∧ sameAuthor.run = some [] ∧ sameOriginal.run = some [] ∧ sameMedia.run = some [] ∧ sameHash.run = some [] ∧
    seenAbove.run = some [] := by decide +kernel
/-- The two duplicates by author are the switch's doing. Those by media have no switch. -/
theorem author_switch : ({ sameAuthor with byAuthor := false } : Case).run = some [1, 2, 3] ∧ ({ sameOriginal with byAuthor := false } : Case).run = some [1, 2, 3] ∧
    ({ sameMedia with byAuthor := false } : Case).run = some [] := by decide +kernel
/-- A fourth video fills the place. -/
theorem next_fills : ({ sameAuthor with pool := sameAuthor.pool.concat { id := 4, opening := some 0.6 } } : Case).run = some [1, 3, 4] := by decide +kernel

/-- 1 has the author of 2 and the media id of 3. -/
def greedy (first : Bool) : Case := {
  pool := List.append (cond first [{ id := 1, opening := some 0.9, author := 20, media := some 77 }] [])
    [{ id := 2, opening := some 0.8, author := 20 }, { id := 3, opening := some 0.7, media := some 77 }, { id := 4, opening := some 0.6 }] }
/-- **One video more can empty the carousel.** 2, 3 and 4 differ from each other and are shown. With a better video that is like 2 and like 3, only 1 and 4 are left, so nothing is
shown. The function goes from the best down and does not look for the largest choice. -/
theorem better_video_empties : (greedy false).run = some [2, 3, 4] ∧ (greedy true).run = some [] := by decide +kernel

/-- **Five at most**, best first. 1, 2 and 3 have one author. -/
def eight : Case := { pool := [{ id := 8, opening := some 0.2 }, { id := 3, opening := some 0.7, author := 10 }, { id := 5, opening := some 0.5 }, { id := 1, opening := some 0.9, author := 10 },
  { id := 7, opening := some 0.3 }, { id := 2, opening := some 0.8, author := 10 }, { id := 6, opening := some 0.4 }, { id := 4, opening := some 0.6 }] }
theorem five_at_most : eight.run = some [1, 4, 5, 6, 7] ∧ ({ eight with byAuthor := false } : Case).run = some [1, 2, 3, 4, 5] := by decide +kernel

/-- **Who is not eligible.** 2 has aspect ratio 1, 3 has none, 4 is a reply, 5 has two media, and 6 has no prediction. -/
def mixed : Case := { pool := [{ id := 1, opening := some 0.1 }, { id := 2, opening := some 0.9, aspect := some 1 }, { id := 3, opening := some 0.9, aspect := none },
  { id := 4, opening := some 0.9, replyTo := some 9 }, { id := 5, opening := some 0.9, count := some 2 }, { id := 6, opening := none }, { id := 7, opening := some 0.2, count := some 1 },
  { id := 8, opening := some 0.3, count := some 0 }] }
theorem only_eligible : mixed.run = some [8, 7, 1] := by decide +kernel

/-- Codes. 1 and 2 begin with the same two. 4 has none, and 5 has too few. -/
def coded5 (levels : Nat) : Case := { levels, pool := [{ id := 1, opening := some 0.9, codes := some [1, 2, 3] }, { id := 2, opening := some 0.8, codes := some [1, 2, 9] },
  { id := 3, opening := some 0.7, codes := some [1, 5, 3] }, { id := 4, opening := some 0.6 }, { id := 5, opening := some 0.5, codes := some [1] }] }
/-- **Only whole prefixes count**, and the number of levels says how long they are. With one level 1 is like 2, 3 and 5. With three or none all differ. -/
theorem prefixes : (coded5 2).run = some [1, 3, 4, 5] ∧ (coded5 1).run = some [] ∧ (coded5 3).run = some [1, 2, 3, 4, 5] ∧ (coded5 0).run = some [1, 2, 3, 4, 5] := by decide +kernel

/-- Embeddings. 1 to 4 have the same one. 3 and 4 quote a post. -/
def embedded (threshold : Option Float) : Case := { threshold, pool := [{ id := 1, opening := some 0.9, vector := some [1, 0] }, { id := 2, opening := some 0.8, vector := some [1, 0] },
  { id := 3, opening := some 0.7, vector := some [1, 0], quoted := some 9 }, { id := 4, opening := some 0.6, vector := some [1, 0], quoted := some 9 },
  { id := 5, opening := some 0.5, vector := some [0, 1] }] }
/-- **A quoting post is not compared by its embedding**, neither with others nor others with it. A similarity equal to the threshold is enough. Without a threshold nothing is
compared. -/
theorem quotes_pass : (embedded (some 0.75)).run = some [1, 3, 4, 5] ∧ (embedded (some 1)).run = some [1, 3, 4, 5] ∧ (embedded none).run = some [1, 2, 3, 4, 5] := by decide +kernel

/-! ## In the filter -/

/-- The request of `LateSelectionProof.Examples.feed`: the carousel takes its videos from the feed, from the second place on. -/
def query : V := (LateSelectionProof.Examples.Case.query { rows := [], carousel := true, takeFromFeed := true, position := 2 }).enc
def picker := parts.picker (fun _ => [2]) fun _ => .unit
def filterArgs (posts : List Row) : List (Arg Float) := [.val me, .val query, .val (.list (posts.map fun r => r.late.enc))]
/-- The ids that the parsed filter keeps, those that it removes, and those of the carousel in the request afterwards. -/
def filtered (posts : List Row) : Option (List Nat × List Nat × List Nat) :=
  match carouselFn parts.fm picker (filterArgs posts) [], queryAfter (carouselCtx parts.fm picker) carouselBody (filterArgs posts) [] with
  | .ok v _, some q => match LateSelectionProof.pairOf v, fieldV "video_carousel" q with
    | some (a, b), some (.some (.list vs)) => some (a.map idOf, b.map idOf, vs.map idOf)
    | _, _ => none
  | _, _ => none
/-- Seven videos. 4 is a high risk, 5 has an excluded label, and 3 and 7 have one media id. `author` is the author of 6. -/
def feed (author : Nat) : List Row := [{ id := 1, opening := some 0.9 }, { id := 2, opening := some 0.8 }, { id := 3, opening := some 0.7, media := some 77 },
  { id := 4, opening := some 0.6, verdict := "BrandSafetyVerdict::HighRisk" }, { id := 5, opening := some 0.5, labels := [2] }, { id := 6, opening := some 0.4, author },
  { id := 7, opening := some 0.3, media := some 77 }]
/-- **The parsed filter around the parsed `select_videos`.** 2, 3 and 6 are shown and leave the feed, and so does 7, which shows the video of 3. If 6 has the author of 2, only two
videos are left. The carousel is empty and all seven posts stay in the feed. -/
theorem filter_example : filtered (feed 6) = some ([1, 4, 5], [2, 3, 6, 7], [2, 3, 6]) ∧ filtered (feed 2) = some ([1, 2, 3, 4, 5, 6, 7], [], []) := by decide +kernel

end CarouselSelectionProof.Examples
