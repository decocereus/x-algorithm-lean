import CarouselSelectionProof.Examples

/-!
# From a pool of posts to the videos of the carousel

`select_videos` is the function that picks the videos of the video carousel. `VideoCarouselFilter` calls it. `LateSelection.lean` proves what that filter does with any answer of
`select_videos`. This file proves what the answer is. The texts are those of xai-org/x-algorithm at commit 706805eb64838b32149655d53aad106794f71122: `select_videos`, `take_distinct`,
`cosine_similarity`, `is_vertical`, `is_carousel_video`, `rank`, `video_open_score`, `md5_hashes`, `get_original_author_id`, `semantic_id_prefix` and three constants. The kernel parses
and evaluates them. No list of picks and no order is assumed.

* `select_videos`: the parsed function returns `choose`, for every pool, feed above and switch. `take_distinct`: the parsed loop keeps `distinct`.
* `eligible`, `sorted`, `count`: who can be shown, in which order, and that it is none or three to five.
* `apart`, `not_above`: what no two videos share, and what none shares with the feed above.
* `left_out_for_a_reason`: for a video that may be shown and is not kept, five are kept, or it is too like the feed above or a video kept.
* `below_minimum`: two videos or fewer are none. `duplicate_empties`, `better_video_empties`: so one duplicate, or one better video, can empty the carousel.
* `author_rule`, `prefix_rule`, `embedding_rule`: what the three switches compare. A post that quotes another is outside the embedding rule.
* `filter_with_picker`: `VideoCarouselFilter` with the parsed `select_videos` inside. `late_stage_picks`: the assumption `Picks` of `LateSelection.lean` for this picker.

**What is assumed.** `CarouselScoring::score` gives a number for each post, with no side effect. It is a parameter here, and so is `f64::sqrt`. `sort_by` keeps its contract. The order
also needs that `total_cmp` is a total preorder, which holds for binary64 (`binary64`). A post has the fields of `PostCandidate`, with any values.
A media id and a hash are only compared for equality. Nothing here says that a real request has such posts, or what the carousel service does with the videos.
-/
namespace CarouselSelection
open CarouselSelectionProof
open Bridge hiding Scores
open SelectorProof hiding ranked
open LateSelectionProof (Late Asks Picks Picker Tuning encs carouselFn carouselCtx carouselBody carouselStep queryAfter filterV stored pool)
open PageProof (queryV)
open TopKProof (Request TotalLaws)
variable {F : Type}

/-! ## 1. The two functions -/

/-- **`select_videos`.** `choose` takes the posts of the pool that may be shown, sorts them by `rank`, and goes from the best down. It keeps each video that is not too like the feed
above or a video kept before, five at most. If fewer than three are left it returns none. -/
theorem select_videos {P : Parts F} {scoring : Val F} {score : Late F → F} (h : Scores P scoring score) (sort : StableSort P.stable) (total : TotalLaws P.fm) (g : Rule F)
    (above : List (Late F)) (pool : List (Clip F)) (s : Env F) :
    P.select [.val (.list (pool.map Clip.enc)), .val (encs above), .val scoring, .val (.bool g.byAuthor), .val (usz g.levels), .val (optV .flt g.threshold)] s =
      .ok (.list ((choose P.fm P.root g above score pool).map Clip.enc)) s := select_run h sort total g above pool s

section
variable (fm : FloatModel F) (root : F → F) (g : Rule F) (above : List (Late F))
/-- **`take_distinct`**, for any list, sorted or not. Nothing is assumed of the numbers. -/
theorem take_distinct (videos : List (Clip F)) (s : Env F) :
    takeFn fm root [.val (.list (videos.map Clip.enc)), .val (encs above), .val (.bool g.byAuthor), .val (usz g.levels), .val (optV .flt g.threshold)] s =
      .ok (.list ((distinct fm root g above videos).map Clip.enc)) s := take_run fm root g above videos s
/-- **`cosine_similarity`**, on embeddings of any lengths. -/
theorem cosine_similarity (a b : List F) (s : Env F) : cosineFn fm root [.val (vectorV a), .val (vectorV b)] s = .ok (.flt (cosine fm root a b)) s := cosine_run fm root a b s

/-! ## 2. The result

`choose` is the result of the parsed function, by `select_videos`. -/

variable (score : Late F → F) (pool : List (Clip F))

/-- **Who can be shown**: a post of the pool with a video, one media at most, no reply, with a video-open prediction, and with an aspect ratio below 1. -/
theorem eligible {c : Clip F} (h : c ∈ choose fm root g above score pool) : c ∈ pool ∧ c.more.hasVideo = some true ∧ (∀ n, c.more.mediaCount = some n → n ≤ 1) ∧ c.more.replyTo = none ∧
    c.more.opening.isSome = true ∧ ∃ r, c.more.aspect = some r ∧ fm.lt r (fm.lit 10 1) = true := by
  obtain ⟨h1, h2, h3⟩ := choose_shown fm root g above score pool h
  unfold Clip.eligible at h2
  obtain ⟨h2, o⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨h2, q⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨v, m⟩ := Bool.and_eq_true_iff.mp h2
  refine ⟨h1, eq_of_beq v, ?_, ?_, o, ?_⟩
  · intro n e
    rw [e] at m
    exact of_decide_eq_true m
  · cases e : c.more.replyTo with
    | none => rfl
    | some _ => rw [e] at q; cases q
  · unfold Clip.vertical at h3
    cases e : c.more.aspect with
    | none => rw [e] at h3; cases h3
    | some r => rw [e] at h3; exact ⟨r, rfl, h3⟩

/-- **The order.** The result is the ranked list with some videos left out. So no video has one after it with a higher carousel score, or with the same one and a higher prediction. -/
theorem sorted (total : TotalLaws fm) : (choose fm root g above score pool).Sublist (ranked fm score pool) ∧
    (choose fm root g above score pool).Pairwise fun a b => (order fm score a b != .gt) = true :=
  ⟨choose_sublist fm root g above score pool, choose_sorted fm root g above score pool total⟩

/-- **None, or three to five.** -/
theorem count : choose fm root g above score pool = [] ∨ (3 ≤ (choose fm root g above score pool).length ∧ (choose fm root g above score pool).length ≤ 5) :=
  choose_count fm root g above score pool
/-- **Fewer than three after the comparison are none.** -/
theorem below_minimum (h : (distinct fm root g above (ranked fm score pool)).length < 3) : choose fm root g above score pool = [] := choose_none fm root g above score pool h

/-- **No two videos of the result are alike.** They have no media id and no hash in common. With the author switch they have different original authors, with levels no common prefix
of codes, and with a threshold a similarity that is not at least the threshold, if both are compared. -/
theorem apart : (choose fm root g above score pool).Pairwise (Apart fm root g) := choose_apart fm root g above score pool
/-- **None has the media id or a hash of a post in the feed above.** Authors, codes and embeddings of the feed are not compared. -/
theorem not_above {c : Clip F} (h : c ∈ choose fm root g above score pool) {p : Late F} (hp : p ∈ above) : Fresh p c := choose_fresh fm root g above score pool h hp

/-- **Nothing is left out without a reason.** A post that may be shown is kept, or five are kept, or it clashes with the feed above and `a`, a first part of
the videos kept. That the five rank before it is not stated. -/
theorem left_out_for_a_reason {c : Clip F} (hc : c ∈ pool) (may : shown fm c = true) : let kept := distinct fm root g above (ranked fm score pool)
    c ∈ kept ∨ kept.length = 5 ∨ ∃ a b, kept = a ++ b ∧ clash fm root g above a c = true :=
  left_out fm root g above (ranked fm score pool) [] c (List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨hc, may⟩))
end

/-! ## 3. The switches -/

section
variable (c : Clip F)
/-- **The author of a repost is the author of the reposted post.** -/
theorem author_rule : (∀ a, c.more.via = some a → c.author = a) ∧ (c.more.via = none → c.author = c.more.author) := ⟨fun _ h => author_repost c h, author_own c⟩
/-- **Codes**: the first `n`, if there are so many. A post with fewer codes is never like another one, and with `n = 0` none is. -/
theorem prefix_rule (n : Nat) : c.code 0 = none ∧ (c.more.codes = none → c.code n = none) ∧ (∀ l, c.more.codes = some l → l.length < n → c.code n = none) ∧
    (∀ l, c.more.codes = some l → n ≤ l.length → 0 < n → c.code n = some (l.take n)) :=
  ⟨code_off c, code_missing c n, fun _ => code_short c n, fun _ => code_prefix c n⟩
/-- **Embeddings** are compared if there is a threshold and the post quotes none. What is not compared never clashes. -/
theorem embedding_rule (fm : FloatModel F) (root : F → F) : c.vector none = none ∧ (∀ t q, c.more.quoted = some q → c.vector t = none) ∧
    (∀ t, c.more.quoted = none → c.vector (some t) = c.more.vector) ∧ ∀ t es, close fm root t es none = false :=
  ⟨vector_off c, fun t _ h => vector_quoting c t h, fun t h => vector_plain c t h, close_none fm root⟩
end

/-! ## 4. In `VideoCarouselFilter` -/

section
variable {fs ps : List (String × Val F)} {r : Request F} {noVideos : Bool} {k : Tuning F} {cell : Option (Val F)}

/-- **The filter with the parsed `select_videos` inside.** `clips` are the posts that the filter offers, and `carousel` are the ones that `select_videos` picks of them. The filter
removes the extras, and with `EnableVideoCarouselTakeFromFeed` the posts that show a video of `carousel`. It stores `carousel` in the request if nothing is stored there. -/
theorem filter_with_picker (a : Asks fs ps r noVideos k cell) {P : Parts F} (sort : StableSort P.stable) (total : TotalLaws P.fm) (excluded : Val F → List Int)
    (scoring : Val F → Val F) {score : Late F → F} (h : Scores P (scoring (queryV fs)) score) (cs : List (Late F)) (clips : List (Clip F))
    (all : posts clips = pool r k (excluded (queryV fs)) (feedOf cs) (extrasOf cs)) (s : Env F) :
    let carousel := posts (choose P.fm P.root (rule k) ((feedOf cs).take k.start) score clips)
    carouselFn P.fm (P.picker excluded scoring) [.val me, .val (queryV fs), .val (encs cs)] s =
        .ok (filterV (carouselStep r k (excluded (queryV fs)) (fun _ _ => carousel) cs).1) s ∧
      queryAfter (carouselCtx P.fm (P.picker excluded scoring)) carouselBody [.val me, .val (queryV fs), .val (encs cs)] s = some (queryV (stored fs cell carousel)) :=
  filter_source a sort total excluded scoring h cs clips all s

/-- **`Picks` for this picker**, so that the theorems of `LateSelection.lean` about whole requests hold for it. `Parts.guarded` is the parsed `select_videos` on every pool of posts with
the fields that it reads, and `Parts.pick` is `choose` there. On other pools it returns no video. Upstream has no such test, so there it says nothing about upstream. -/
theorem late_stage_picks {P : Parts F} (sort : StableSort P.stable) (total : TotalLaws P.fm) (excluded : Val F → List Int) (scoring : Val F → Val F) {score : Late F → F}
    (h : Scores P (scoring (queryV fs)) score) : Picks { excluded, scoring, select := P.guarded } fs k (P.pick k score) ∧
      (∀ (clips : List (Clip F)) rest s, P.guarded (.val (.list (clips.map Clip.enc)) :: rest) s = P.select (.val (.list (clips.map Clip.enc)) :: rest) s) ∧
      ∀ (clips : List (Clip F)) above, encs (P.pick k score (posts clips) above) = encs (posts (choose P.fm P.root (rule k) above score clips)) :=
  ⟨guarded_picks sort total excluded scoring h, guarded_eq P, fun clips above => pick_posts sort total h clips above⟩
end

/-! ## 5. Made-up posts

The kernel runs the parsed text on binary64. `run` has the ids of the result. The scores fall with the id. -/

section
open CarouselSelectionProof.Examples

/-- `total_cmp` on binary64 is a total preorder, and the made-up scoring and sort are what `select_videos` asks for. So its assumptions can be met. -/
theorem binary64 : TotalLaws parts.fm ∧ StableSort parts.stable ∧ Scores parts .unit fun p => openOf p.enc := ⟨laws, LateSelectionProof.Examples.plain_stable, scores⟩
/-- **One duplicate empties the carousel.** Three different videos are shown. If the second has the author or the original author of the first, its media id or one of its hashes, or if
the media of the first is in the feed above, two are left and none is shown. -/
theorem duplicate_empties : three.run = some [1, 2, 3] ∧ sameAuthor.run = some [] ∧ sameOriginal.run = some [] ∧ sameMedia.run = some [] ∧ sameHash.run = some [] ∧
    seenAbove.run = some [] := CarouselSelectionProof.Examples.duplicate_empties
/-- **So can one better video.** 2, 3 and 4 are shown. With 1, which has the author of 2 and the media id of 3 and is better than both, only 1 and 4 are left, and none is shown. -/
theorem better_video_empties : (greedy false).run = some [2, 3, 4] ∧ (greedy true).run = some [] := CarouselSelectionProof.Examples.better_video_empties
/-- **Five at most, and lower ranks fill the places of duplicates.** 1, 2 and 3 have one author. -/
theorem five_at_most : eight.run = some [1, 4, 5, 6, 7] ∧ ({ eight with byAuthor := false } : Case).run = some [1, 2, 3, 4, 5] := CarouselSelectionProof.Examples.five_at_most
/-- **Quoting posts pass the embedding rule.** 1 to 4 have the same embedding, and 3 and 4 quote a post. -/
theorem quotes_pass : (embedded (some 0.75)).run = some [1, 3, 4, 5] ∧ (embedded (some 1)).run = some [1, 3, 4, 5] ∧ (embedded none).run = some [1, 2, 3, 4, 5] := CarouselSelectionProof.Examples.quotes_pass
/-- **In the filter.** Seven videos of which the filter offers 2, 3, 6 and 7. The three lists are the kept and the removed posts and the carousel. If 6 has the author of 2, the carousel is
empty and all seven stay in the feed. -/
theorem filter_example : filtered (feed 6) = some ([1, 4, 5], [2, 3, 6, 7], [2, 3, 6]) ∧ filtered (feed 2) = some ([1, 2, 3, 4, 5, 6, 7], [], []) := CarouselSelectionProof.Examples.filter_example
end
end CarouselSelection
