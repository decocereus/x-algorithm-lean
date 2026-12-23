import FiveScorers
import TopKSelection
import LateSelectionProof.Holds
import LateSelectionProof.Witness
import LateSelectionProof.Unscored
import LateSelectionProof.Distinct

/-!
# From the top-K selection to the Phoenix result of 35 posts

`FiveScorers.lean` follows one request through the five scorers and `TopKScoreSelector::select`, which returns the posts at the first 50 places and
perhaps some copies for the video carousel. The Phoenix pipeline then runs twelve hydrators and five filters on them, and cuts to 35. Here the same request goes
through that part too. The kernel parses the exact text of the five filters, of what they call, and of `Filter::run`, and the theorems are about running those texts.

* `late_order`: the parsed constructor lists the five filters in this order, and 35.
* `visibility_filter`, `ancillary_filter`, `ancestor_filter`, `conversation_filter`, `carousel_filter`: what each parsed `filter` keeps and removes, for any posts.
  `carousel_cell`: what the last one writes to the request. `filters_that_run`: which of them run.
* `who_is_kept`: the exact condition for a post to be kept. `one_per_conversation`. `nothing_lost`: every selected post is kept once or removed once.
* `no_refill`: the result has the first 35 of the kept posts. If fewer are kept, it has fewer.
* `only_the_first_fifty`, `never_comes_back`: a post after the 50th place is not in the result, however many posts the filters remove.
* `carousel_only_stays_out`: a post for the carousel only is not in the result either.
* `carousel_off`, `carousel_changes_nothing`: what the last filter and the copies for the carousel can change.
* `order_kept`: when the result is in the order of the selection.
* `hydrators_spare_the_selection`: which hydrators run in between, and that none of them can write a field that the selection or the conversation filter goes by.
* `selection_to_result`: all of this for one list.
* `in_request`: the same inside every finished run of the parsed `execute_stages`, on one query. `conditions_hold` shows that its conditions can all hold.
* `no_refill_distinct`: 51 posts with different ids and originals and the published switches. The late filters remove 19, the result has 31 posts, and post 51 is not in it. With
  51 places it would be. `distinct_posts_pass_dedup`: the filters that remove copies before the scorers keep all 51. `fifty_places_published`: 50 places are the published ones.
* `fifty_one_posts`, `fifty_one_through_the_pipeline`: two requests for the late stage only, because two of their 51 posts repost one post. All late filters but the last remove 19
  and leave 31. With the visibility hydrator alone they remove 16 and leave 34.
* `missing_score_wins`, `copy_removes_conversation`, `flag_from_before`, `two_requests_differ`, `feed_gets_shorter`, `order_of_filters`: what else can happen.

What a hydrator writes comes from a service. So the visibility action, the ancillary flag, the video above, the safety verdict and labels, and the media of a post are
arbitrary here, and the theorems say what the filters do with each value. `select_videos`, `CarouselScoring::from_query` and `excluded_safety_labels` are parameters. The
result is that of the Phoenix pipeline. What other code does with it, and what a person then sees, is not part of this file.

`checks/LateSelection.py` compares the texts with upstream and runs these definitions next to compiled Rust on samples. That is not a proof about Rust.
`notes/LateSelection.md` has the limits.
-/
namespace LateSelection
open LateSelectionProof
open Bridge hiding scoreOf dedupFn
open SelectorProof
open PageProof (queryV)
open TopKProof (Request)
open FiveProof (Whole Outer Fits Passed Selected Arrives Components History wanted whole chosen rivals queryFields)
open WiringProof (Built phoenix)
variable {F : Type}

/-! ## 1. The five filters -/

/-- **The order is upstream's.** The kernel reads the five types and the 35 from the text of the constructor. -/
theorem late_order : WiringProof.wire WiringProof.phoenixText = some phoenix ∧
    phoenix.postFilters.map (·.type) = ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"] ∧ phoenix.size = 35 :=
  ⟨PageRerank.published_place.1, by decide +kernel, PageRerank.published_place.2.2.2⟩

section
variable (fm : FloatModel F) (fs : List (String × Val F)) (cs : List (Late F)) (s : Env F)

/-- **`VFFilter`** removes a post if its visibility action is `Drop`, `Tombstone` or `NotEvaluated`. It keeps one without an action. -/
theorem visibility_filter : vfFn fm [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (cs.filter Late.visible, cs.filter fun c => !c.visible)) s :=
  vf_run fm fs cs s
/-- **`AncillaryVFFilter`** removes a post if `drop_ancillary_posts` is `Some(true)`. -/
theorem ancillary_filter : ancillaryFn fm [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (cs.filter Late.wanted, cs.filter fun c => !c.wanted)) s :=
  ancillary_run fm fs cs s
/-- **`AncestorVideoFilter`** removes a post if `ancestor_has_video` is `Some(true)`. -/
theorem ancestor_filter :
    ancestorFn fm [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (cs.filter Late.noVideoAbove, cs.filter fun c => !c.noVideoAbove)) s :=
  ancestor_run fm fs cs s
/-- **`DedupConversationFilter`** keeps one post for each conversation, at the place of the first one. `best` says which: the first that no later post beats, going
from left to right. A missing score counts as 0 here. This holds for any scores, NaN included. -/
theorem conversation_filter : dedupFn fm [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (dedup fm cs)) s ∧
    (dedup fm cs).1.map some = (convos cs).map (fun k => best fm k cs) ∧ ((dedup fm cs).1 ++ (dedup fm cs).2).Perm cs :=
  ⟨dedup_run fm fs cs s, dedup_kept fm cs, dedup_perm fm cs⟩
end

section
variable {fs ps : List (String × Val F)} {r : Request F} {noVideos : Bool} {k : Tuning F} {cell : Option (Val F)} {P : Picker F} {pick : List (Late F) → List (Late F) → List (Late F)}

/-- **`VideoCarouselFilter`**, for any answer of `select_videos`. It removes every post with `video_carousel_extra`. If the request takes from the feed, it also
removes the posts that show a video of the carousel, and puts nothing in their place. -/
theorem carousel_filter (fm : FloatModel F) (a : Asks fs ps r noVideos k cell) (h : Picks P fs k pick) (cs : List (Late F)) (s : Env F) :
    let kept := cs.filter fun c => !c.facts.extra
    let extras := cs.filter (·.facts.extra)
    let videos := pick (pool r k (P.excluded (queryV fs)) kept extras) (kept.take k.start)
    carouselFn fm P [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV
      (if k.takeFromFeed then (kept.filter fun p => !shows videos p, extras ++ kept.filter (shows videos)) else (kept, extras))) s :=
  carousel_run a h cs s
/-- **What it writes.** `query.video_carousel` is a `OnceLock`. It gets the videos if it is empty, and keeps its value if not. The filter writes nothing else, and to no post. -/
theorem carousel_cell (fm : FloatModel F) (a : Asks fs ps r noVideos k cell) (h : Picks P fs k pick) (cs : List (Late F)) (s : Env F) :
    queryAfter (carouselCtx fm P) carouselBody [.val me, .val (queryV fs), .val (encs cs)] s =
      some (queryV (stored fs cell (carouselStep r k (P.excluded (queryV fs)) pick cs).2)) := carousel_writes a h cs s
/-- **Which of them run.** Three always. `AncestorVideoFilter` runs if the request excludes videos. `VideoCarouselFilter` runs if `is_enabled` says yes, which
`select` asked before it. -/
theorem filters_that_run (fm : FloatModel F) (a : Asks fs ps r noVideos k cell) (s : Env F) :
    alwaysFn fm [.val me, .val (queryV fs)] s = .ok (.bool true) s ∧ ancestorOnFn fm [.val me, .val (queryV fs)] s = .ok (.bool noVideos) s ∧
      carouselOnFn fm [.val me, .val (queryV fs)] s = .ok (.bool r.carousel) s := ⟨always_run fm s, ancestorOn_run fm a s, carouselOn_run fm a s⟩
/-- `Filter::run`, which the pipeline calls, returns what `filter` returned, or a call for statistics or tracing panics. -/
theorem run_around (M : Meters F) (fm : FloatModel F) (filter : List (Arg F) → Env F → Res F (Val F)) (stage : String) (cs : List (Late F)) (r : List (Late F) × List (Late F))
    (small : r.1.length + r.2.length < 2 ^ 64) (h : ∀ s, filter [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV r) s) (s : Env F) :
    M.run fm filter [.val me, .val (queryV fs), .val (encs cs), .val (ctorV stage)] s = .ok (filterV r) s ∨
      M.run fm filter [.val me, .val (queryV fs), .val (encs cs), .val (ctorV stage)] s = .panic := run_ends M fm filter fs stage cs r small h s
end

/-! ## 2. Who is kept -/

section
variable (R : Rules F) (fm : FloatModel F) (hs : List (Late F))

/-- **A post is kept if and only if** the first three filters let it through (`Rules.own`), it is the one that is left of its conversation among the posts that they let
through, and the carousel filter lets it through (`Rules.stays`). -/
theorem who_is_kept (p : Late F) : p ∈ (R.after fm hs).1 ↔ best fm p.convo (hs.filter R.own) = some p ∧ R.stays fm hs p = true := who_stays R fm hs p
theorem one_per_conversation : ((R.after fm hs).1.map (·.convo)).Nodup := one_per_convo R fm hs
/-- Each post that goes in is in one of the two lists, as often as it came. -/
theorem nothing_lost : ((R.after fm hs).1 ++ (R.after fm hs).2).Perm hs := after_perm R fm hs
/-- **Nothing fills an empty place.** The result has the first 35 of the kept posts. There are as many kept posts as selected ones less the removed ones. If that is
35 or less, the result has all of them and no more. Every post of the result is one that was selected. -/
theorem no_refill : (R.result fm hs).length = min 35 (R.after fm hs).1.length ∧ (R.after fm hs).1.length = hs.length - (R.after fm hs).2.length ∧
    ((R.after fm hs).1.length ≤ 35 → R.result fm hs = (R.after fm hs).1) ∧ ∀ p ∈ R.result fm hs, p ∈ hs := LateSelectionProof.no_refill R fm hs
/-- **The published default.** With the carousel off the fifth filter does not run, and the first four decide. -/
theorem carousel_off (off : R.request.carousel = false) : R.after fm hs = R.four fm hs ∧ (R.after fm hs).1 = (dedup fm (hs.filter R.own)).1 := by
  have h := LateSelectionProof.carousel_off off fm hs
  exact ⟨h, by rw [h, four_kept]⟩
end

/-! ## 3. The 50 places and the 35 -/

section
variable {R : Rules F} {fm : FloatModel F} {final order : List (Whole F)} {carousel : Whole F → F} {hs : List (Late F)}
/-- `hs` are the selected posts, after the hydrators, at the same places. The hydrators left the ids, scores and flags as they were. -/
abbrev Hydrated (R : Rules F) (fm : FloatModel F) (carousel : Whole F → F) (order final : List (Whole F)) (hs : List (Late F)) : Prop :=
  hs.map Late.brief = (chosen whole R.request fm carousel order final).1.map Whole.brief
variable (h : Hydrated R fm carousel order final hs)
include h

/-- **Every post of the result had one of the first 50 places.** `select` may append copies of others for the carousel, but if it does, the last filter runs and removes them all. -/
theorem only_the_first_fifty {p : Late F} (m : p ∈ R.result fm hs) : ∃ w ∈ order.take 50, Whole.brief w = p.brief := from_first_fifty h (List.mem_of_mem_take m)
/-- **A post after the 50th place never comes back.** `order` is the order that `select` made. Whatever the filters remove, and however few are left, the id of that post is
on no post of the result. The posts must have different ids. -/
theorem never_comes_back (distinct : (order.map Whole.id).Nodup) {i : Nat} (hi : 50 ≤ i) {w : Whole F} (place : order[i]? = some w) {p : Late F} (m : p ∈ R.result fm hs) :
    p.id ≠ w.id := fifty_first_out h distinct hi place m
/-- **A post for the carousel only is never in the result**, whether by its flag or because all its sources are for the carousel, and also with the carousel off. `Selected`
gives `same` in a request. The posts that come to `select` must have different ids. -/
theorem carousel_only_stays_out (same : order.Perm (rivals whole R.request final)) (distinct : (final.map Whole.id).Nodup) {w : Whole F} (mw : w ∈ final)
    (alone : TopKProof.carouselOnly R.request (whole.post w) = true) {p : Late F} (m : p ∈ R.result fm hs) : p.id ≠ w.id := carousel_only_out h same distinct mw alone m

/-- **When the order stays.** If no selected score is negative, the kept posts are in the order of the selection, and each conversation keeps its first post that the first
three filters let through. The copies for the carousel change nothing: the kept posts are those that the first four filters keep of the 50 alone (`S`), less those that the
last filter takes from the feed. With the carousel off it is enough that every selected post has a score. `missing_score_wins` and
`copy_removes_conversation` show that without this it can be otherwise. -/
theorem order_kept (H : FloatLaws fm) (L : Lower fm) (o : Ranked fm R.request final order)
    (ok : (∀ w ∈ order.take 50, Floor fm w.post.score) ∨ (R.request.carousel = false ∧ ∀ w ∈ order.take 50, w.post.score.isSome = true)) :
    let S := hs.take (order.take 50).length
    S.map Late.brief = (order.take 50).map Whole.brief ∧ Falling fm S ∧
      (R.after fm hs).1 = (R.four fm S).1.filter (R.stays fm hs) ∧ (R.after fm hs).1.Sublist S ∧
      ∀ p, p ∈ (R.after fm hs).1 ↔ (S.filter R.own).find? (·.convo == p.convo) = some p ∧ R.stays fm hs p = true := in_order h H L o ok

/-- **From the selection to the result, for one list.** -/
theorem selection_to_result (distinct : (order.map Whole.id).Nodup) :
    (R.result fm hs).length = min 35 (hs.length - (R.after fm hs).2.length) ∧ ((R.after fm hs).1 ++ (R.after fm hs).2).Perm hs ∧
      (∀ p ∈ R.result fm hs, R.own p = true ∧ best fm p.convo (hs.filter R.own) = some p ∧ R.stays fm hs p = true ∧ ∃ w ∈ order.take 50, Whole.brief w = p.brief) ∧
      ∀ i w, 50 ≤ i → order[i]? = some w → w.id ∉ (R.result fm hs).map Late.id := by
  have n := LateSelectionProof.no_refill R fm hs
  refine ⟨by rw [n.1, n.2.1], after_perm R fm hs, fun p m => ?_, fun i w hi place m => ?_⟩
  · have k := List.mem_of_mem_take m
    have y := (who_stays R fm hs p).mp k
    exact ⟨(stays_own k).2, y.1, y.2, from_first_fifty h k⟩
  · obtain ⟨p, mp, e⟩ := List.mem_map.mp m
    exact fifty_first_out h distinct hi place mp e
end

/-- **Copies that beat nobody change nothing.** `S` are the selected posts and `E` the copies, no score of `E` counts as higher than one of `S`, and the carousel is on. -/
theorem carousel_changes_nothing {R : Rules F} (on : R.request.carousel = true) (fm : FloatModel F) (S E : List (Late F))
    (hE : ∀ e ∈ E, e.facts.extra = true) (low : ∀ p ∈ S, ∀ e ∈ E, fm.lt (p.scoreIn fm) (e.scoreIn fm) = false) :
    (R.after fm (S ++ E)).1 = (R.four fm S).1.filter (R.stays fm (S ++ E)) := extras_harmless on fm S E hE low
/-- The two conditions on numbers hold for binary64. -/
theorem binary64 (pow : Float → Float → Float) : FloatLaws (Machine.f64 pow) ∧ Lower (Machine.f64 pow) := ⟨SelectorOrder.f64_laws pow, f64_lower pow⟩

/-! ## 4. One request -/

/-- **The hydrators in between.** The constructor lists twelve, these. None of their texts writes the id, the reposted id, the score, the ancestors, the carousel flags or
the sources of a post. -/
theorem hydrators_spare_the_selection : lateWriters.map (·.1) = phoenix.post.map (·.type) ∧ lateWriters.all (fun x => Hydration.spares selectionFields x.2.2) = true :=
  late_writers_spare

/-- **One request, from its query to the 35 posts.** `done` is a finished run of the parsed `execute_stages` with the components that the parsed constructor lists. The five
scorers, the selector and the five late filters are their parsed texts. All other components are arbitrary, but a late hydrator writes only the fields that its text may
write (`Published`).

There is one query `q₂`, which the query hydrators made. The scorers, `select` and the five filters all read it. The list `kept` came from the first filters. If `kept` are posts
`ws` and the switches are in `q₂`, then `final` are the scored posts and `order` is their order in `select`. `post` is the selection after the late hydrators. If its
posts have fields of the declared types, then they are the selected posts at the same places (`Hydrated`), and the response `v` has `Rules.result` of them as its
`selected_candidates`. So parts 2 and 3 are about this response. What they need besides, such as different ids or no negative score, is not shown here. -/
theorem in_request {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {P : Picker F} {meters : History F → Meters F} {L : Components F}
    {on : Built → AttachProof.Query F → Bool} {G : StageProof.Fetches (AttachProof.Query F) (Val F) Built}
    {query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)} {part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F)}
    {sched : History F → HydrationProof.Sched (AttachProof.Query F) (Val F)} {dropped : History F → Bool} {flag : String → AttachProof.Query F → Bool}
    {q₀ : AttachProof.Query F} {h t : History F} {v : StageProof.Val (AttachProof.Query F) (Val F) Built} {outs : List (StageProof.Val (AttachProof.Query F) (Val F) Built)}
    (o : WiringProof.Conditioned on (X.live b past (lateLeaves X.fm P meters L)) G query part) (selects : ∀ q, on phoenix.selector q = true)
    (sorts : (phoenix.crew query part sched dropped).Sorts) (texts : ∀ h q, Published (on · q) (part h))
    (done : StageProof.run (RunnerProof.composed (phoenix.leaves flag (X.live b past (lateLeaves X.fm P meters L))) (phoenix.fetches G) (phoenix.crew query part sched dropped))
      StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t) :
    ∃ q₂ kept, Arrives on (X.live b past (lateLeaves X.fm P meters L)) G query part q₀ h t q₂ kept ∧
      ∀ (ws : List (Whole F)) k l ids carousel s kn sw, kept = ws.map Whole.enc → Fits X q₂ k l ids carousel ws.length → AttachProof.RankSetting X.A q₂ (ws.map Whole.full) s kn →
        assoc "EnableRanking" q₂.req.base.params = some (.bool sw) → (∀ w ∈ ws, w.post.marks.attached = none) →
        ∃ first second third final order, Passed X q₂ k l s sw ws first second third final ∧ Selected X (wanted q₂ k l ids) final order ∧
          let sel := chosen whole (wanted q₂ k l ids) X.fm carousel order final
          ∃ m post, m <+: t ∧ post = Delivery.runHydrators ((phoenix.post.filter (on · q₂)).map fun k => (part (h ++ m) k).comp.toDelivery) q₂ (sel.1.map Whole.enc) ∧
            ∀ (hs : List (Late F)) noVideos tune cell pick, post = hs.map Late.enc →
              Asks (queryFields q₂) q₂.req.base.params (wanted q₂ k l ids) noVideos tune cell → Picks P (queryFields q₂) tune pick →
              let R := rules P (queryFields q₂) (wanted q₂ k l ids) noVideos tune pick
              Hydrated R X.fm carousel order final hs ∧ ∃ retrieved filtered, v = StageProof.ResponseV {
                query := q₂, retrieved, filtered, selected := (R.result X.fm hs).map Late.enc,
                nonSelected := sel.2.map Whole.enc ++ ((R.after X.fm hs).1.drop 35).map Late.enc } :=
  LateSelectionProof.in_request o selects sorts texts done

/-- **The conditions can all hold.** For any made-up request `c` of this shape whose run finishes, all conditions of `in_request` hold, so that its conclusion does, with posts
`hs`. The second part names four that finish. -/
theorem conditions_hold :
    (∀ c : Examples.Case, c.rows.length < 999 → c.extras < 2 ^ 32 → c.position < 2 ^ 32 → (∀ r ∈ c.rows, ∀ a, r.action = some a → a ∈ actions) → ∀ v outs t, Examples.ran_ c = .ok (v, outs) t →
      ∃ (final order : List (Whole Float)) (hs : List (Late Float)), Selected c.outer (wanted c.query (Examples.dials c) (Examples.later c) c.seen) final order ∧
        let r := wanted c.query (Examples.dials c) (Examples.later c) c.seen
        let R := rules c.picker (queryFields c.query) r c.noVideos c.tuning fun ps _ => ps.filter fun p => c.picks.contains p.id
        final.map Whole.id = c.rows.map Examples.Row.id ∧ Hydrated R c.outer.fm (fun _ => 0) order final hs ∧ ∃ retrieved filtered, v = StageProof.ResponseV {
          query := c.query, retrieved, filtered, selected := (R.result c.outer.fm hs).map Late.enc,
          nonSelected := (chosen whole r c.outer.fm (fun _ => 0) order final).2.map Whole.enc ++ ((R.after c.outer.fm hs).1.drop 35).map Late.enc }) ∧
    ∀ c ∈ [Examples.silent, Examples.reply, Examples.shadow true, Examples.shadow false], ∃ v outs t, Examples.ran_ c = .ok (v, outs) t :=
  ⟨fun c n x pos ok _ _ _ done => Examples.holds c n x pos ok done, fun c m => (Examples.runs_to_the_end c m).1⟩

/-! ## 5. Made-up requests

The kernel runs the parsed texts on binary64. A `Shown` has the ids after each step. `response` are the posts of the result. -/
section
open Examples

/-- **51 different posts, 50 places, 19 late removals.** No two posts have the same id, original or score, and the switches have their published values, so three late filters run.
* With the published 50 places, 51 has the lowest score and is not selected. The visibility filter removes 19 of the 50. The result has 31 posts, four fewer than it could, and 51
  is not among them. Through the parsed `execute_stages` it is the same.
* With 51 places, which upstream does not have, the same posts and filters give 32 posts, and 51 is one of them. -/
theorem no_refill_distinct : distinct51.running = ["VFFilter", "AncillaryVFFilter", "DedupConversationFilter"] ∧
    distinct51.run = some { selected := upTo 1 50, left := [51], kept := upTo 1 50 hidden, removed := hidden, response := upTo 1 50 hidden } ∧
    hidden.length = 19 ∧ (upTo 1 50 hidden).length = 31 ∧ 51 ∉ upTo 1 50 hidden ∧ through distinct51 = some (upTo 1 50 hidden, hidden) ∧
    distinct51.places 51 = some { selected := upTo 1 51, left := [], kept := upTo 1 51 hidden, removed := hidden, response := upTo 1 51 hidden } ∧
    (upTo 1 51 hidden).length = 32 ∧ 51 ∈ upTo 1 51 hidden :=
  ⟨distinct_gates.1, distinct_run.1, distinct_run.2.1, distinct_run.2.2.1, distinct_run.2.2.2, distinct_through, distinct_places.1, distinct_places.2.1, distinct_places.2.2⟩
/-- **`places 50` is the published selection**, for every made-up request. So in `no_refill_distinct` only the number of places differs. -/
theorem fifty_places_published (c : Case) : c.places 50 = c.run := places_fifty c
/-- **The filters that remove copies before the scorers keep all 51 of these posts.** The kernel runs the parsed `DropDuplicatesFilter` and `RetweetDeduplicationFilter` on them. The
posts of `fifty_one_posts` do not pass: 2 and 30 repost one post, and the second filter removes 30. The other filters and the sources before the scorers do not run here, so this does
not say that a request brings these 51 posts to the selection. -/
theorem distinct_posts_pass_dedup : distinct51.rows.length = 51 ∧ (distinct51.rows.map Row.id).Nodup ∧ (distinct51.rows.map Row.original).Nodup ∧
    distinct51.copies Bridge.Src.dropDuplicatesFilter = some (distinct51.rows.map Row.id, []) ∧
    distinct51.copies Bridge.Src.retweetDedupFilter = some (distinct51.rows.map Row.id, []) ∧
    fifty.copies Bridge.Src.dropDuplicatesFilter = some (fifty.rows.map Row.id, []) ∧
    fifty.copies Bridge.Src.retweetDedupFilter = some ((fifty.rows.map Row.id).filter (· != 30), [30]) := distinct_copies

/-- **A test of the late stage: 51 posts, 50 places, 19 late removals for four reasons.** It starts at the selection. 2 and 30 repost one post, which the pipeline does not let
through to the scorers. Posts 50 and 51 have the same score, and 50 is earlier in memory, so 51 is not selected. Four filters run and remove 19 of the 50. The result has 31 posts,
and 51 is not among them. -/
theorem fifty_one_posts : fifty.run = some { selected := upTo 1 50, left := [51], kept := upTo 1 50 gone, removed := gone, response := upTo 1 50 gone } ∧
    gone.length = 19 ∧ (upTo 1 50 gone).length = 31 := fifty_run
/-- **Another test of the late stage, through the parsed `execute_stages`.** The posts are those of `fifty_one_posts`, but 49, 50 and 51 have no score, and only the visibility hydrator
runs, so that no post is known to have a video above it. 49 and 50 get the last two places. 16 posts are removed, not 19, and the result has 34 posts, not 31. 51 is neither in it nor
among the removed ones. -/
theorem fifty_one_through_the_pipeline : through unscored = some (upTo 1 50 gone', gone') ∧ (upTo 1 50 gone').length = 34 := unscored_run

/-- **A post without a score can take the place of one with a negative score.** 1 and 2 are one conversation, with the scores -1 and none. `select` reads the missing score as minus
infinity and puts 2 last. The conversation filter reads it as 0 and keeps 2 instead of 1. -/
theorem missing_score_wins : silent.run = some { selected := [1, 3, 2], left := [], kept := [2, 3], removed := [1], response := [2, 3] } := silent_run
/-- **A copy for the carousel can take a whole conversation out of the result.** 2 is a video for the carousel only. Its copy has no score, so it beats 1, which has a negative one.
Then the last filter removes the copy. With the carousel off, 1 is in the result. -/
theorem copy_removes_conversation : (shadow true).run = some { selected := [1, 3, 2], left := [2], kept := [3], removed := [1, 2], response := [3] } ∧
    (shadow false).run = some { selected := [1, 3], left := [2], kept := [1, 3], removed := [], response := [1, 3] } := shadow_run
/-- **The last filter goes by the flag alone.** A post that comes to the selection with `video_carousel_extra` set is removed, although it is selected first. -/
theorem flag_from_before : (early true).run.map (·.response) = some [2] ∧ (early false).run.map (·.response) = some [1, 2] := early_run
/-- **One query for both halves is needed.** If the filters saw a query with the carousel off after `select` saw it on, a copy would be in the result. -/
theorem two_requests_differ : ((shadow true).runWith names (shadow false).query).map (·.response) = some [2, 3] := two_requests
/-- **Taking from the feed makes the result shorter.** Seven videos are selected and four leave the feed: three that the carousel shows, and one with the same media as one of
them. -/
theorem feed_gets_shorter : feed.run = some { selected := [1, 2, 3, 4, 5, 6, 7], left := [], kept := [1, 4, 5], removed := [2, 3, 6, 7], response := [1, 4, 5] } ∧
    ({ feed with takeFromFeed := false } : Case).run.map (·.response) = some [1, 2, 3, 4, 5, 6, 7] := feed_run
/-- **The order of the filters matters.** 1 is dropped for its visibility, and 2 is in the same conversation. 2 stays, because the visibility filter is first. The other way round none would. -/
theorem order_of_filters : names = ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"] ∧ reply.run.map (·.response) = some [2] ∧
    (reply.runWith ["DedupConversationFilter", "VFFilter"] reply.query).map (·.response) = some [] := reply_run
/-- Four of these through the whole parsed `execute_stages`: the ids of the response and of the removed posts. -/
theorem small_requests_through_the_pipeline : through silent = some ([2, 3], [1]) ∧ through reply = some ([2], [1]) ∧ through (shadow true) = some ([3], [1, 2]) ∧
    through (shadow false) = some ([1, 3], []) := small_requests
end
end LateSelection
