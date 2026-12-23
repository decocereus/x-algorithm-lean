import Bridge.Dedup
import FiveProof.Examples
import LateSelectionProof.Response

/-!
Posts and requests on which the kernel runs the parsed `Selector::run` and then the five parsed late filters, on binary64. All values are made up. They show what
can happen, and not how often it does.
-/
namespace LateSelectionProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer Components History queryFields)
open WiringProof (Built phoenix)
open AttachProof.Examples (bits)

abbrev V := Val Float

/-! ## A sort that is cheap to run -/

/-- An insertion sort that does not first look whether the comparator is an order. It keeps the contract of `sort_by`. -/
def plainV (c : V → V → Option Ordering) (l : List V) : Option (List V) := some (PageProof.isort (fun a b => c a b != some .gt) l)

theorem isort_perm {A : Type} (le : A → A → Bool) (l : List A) : (PageProof.isort le l).Perm l := by
  have ins : ∀ a (l : List A), (PageProof.insert le a l).Perm (a :: l) := by
    intro a l
    induction l with
    | nil => exact .refl _
    | cons b l ih =>
      unfold PageProof.insert
      split
      · exact .refl _
      · exact (List.Perm.cons b ih).trans (.swap a b l)
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (ins a _).trans (ih.cons a)
theorem plain_stable : StableSort plainV where
  sorts c l t := by
    have h := PageProof.kernel_contracts (F := Float).1.sorts c l t
    unfold PageProof.isortV at h
    rw [ite_eq_left t] at h
    exact h
  keeps c l l' h := by injection h with h; subst h; exact isort_perm _ l

/-! ## The posts -/

/-- A post before the selection, and what the late hydrators will write to it. -/
structure Row where
  id : Nat
  score : Option Float := none
  repost : Option Nat := none
  ancestors : List Nat := []
  only : Bool := false
  /-- `video_carousel_extra`, before the selection. -/
  extra : Bool := false
  /-- A video that the carousel may show. -/
  video : Bool := false
  /-- `visibility_action`. `Action::Drop` has a reason with it. -/
  action : Option String := none
  ancillary : Option Bool := none
  above : Option Bool := none
  verdict : Option String := some "BrandSafetyVerdict::Safe"
  labels : List Int := []
  media : Option Nat := none
  hashes : Option (List String) := none

/-- The fields that the late hydrators write to, empty. -/
def blank : List (String × V) := [("visibility_action", .none), ("drop_ancillary_posts", .none), ("ancestor_has_video", .none), ("brand_safety_verdict", .none),
  ("safety_labels", .list []), ("video_media_id", .none), ("video_md5_hashes", .none)]

def Row.whole (r : Row) : Whole Float where
  post := { post := { tweet_id := r.id, author_id := 1, retweeted_tweet_id := r.repost, rest := ("ancestors", .list (r.ancestors.map u64)) :: blank }
            score := r.score, hasVideo := if r.video then some true else none, media := if r.video then some 1 else none
            marks := { scores := { videoOpen := if r.video then some 0.5 else none } } }
  more := { only := r.only, extra := r.extra }
  rest_ok := by simp [blank]

/-- What the hydrators found out about a post. -/
def Row.found (r : Row) : List (String × V) := [("visibility_action", optV (fun a => .ctor a (if a = "Action::Drop" then [.str "reason"] else [])) r.action), ("drop_ancillary_posts", optV boolV r.ancillary),
  ("ancestor_has_video", optV boolV r.above), ("brand_safety_verdict", optV ctorV r.verdict), ("safety_labels", .list (r.labels.map fun k => Label.enc ⟨k, []⟩)),
  ("video_media_id", optV u64 r.media), ("video_md5_hashes", optV (fun l => .list (l.map .str)) r.hashes)]

/-! ## The request -/

structure Case where
  rows : List Row
  /-- `EnableVideoCarousel`. All else that `is_enabled` asks for is there. -/
  carousel : Bool := false
  extras : Nat := 0
  noVideos : Bool := false
  takeFromFeed : Bool := false
  position : Nat := 6
  highRisk : Bool := true
  mediumRisk : Bool := true
  /-- `excluded_safety_labels` -/
  excluded : List Int := []
  /-- The ids that `select_videos` picks, if they are in the pool. -/
  picks : List Nat := []
  seen : List Nat := []

/-- The requests of `FiveProof.Examples` with none of the five scorers on. -/
def Case.base (_ : Case) : FiveProof.Examples.Case := { first := { posts := [], killed := true }, ranking := false }
def Case.outer (c : Case) : Outer Float := { c.base.outer with stable := plainV, fuel := 999 }
def Case.tuning (c : Case) : Tuning Float where
  takeFromFeed := c.takeFromFeed
  position := c.position
  highRisk := c.highRisk
  mediumRisk := c.mediumRisk
  threshold := 0.75
def Case.query (c : Case) : AttachProof.Query Float :=
  let q := c.base.query
  { q with req := { q.req with base := { q.req.base with
    params := [("EnableVideoCarousel", .bool c.carousel), ("VideoCarouselExtraCandidates", usz c.extras), ("EnableVideoCarouselTakeFromFeed", .bool c.takeFromFeed),
      ("VideoCarouselPosition", .int .u32 c.position), ("EnableVideoCarouselHighRiskFilter", .bool c.highRisk), ("EnableVideoCarouselMediumRiskFilter", .bool c.mediumRisk),
      ("EnableVideoCarouselAuthorDedupe", .bool true), ("VideoCarouselSemanticIdDedupeLevels", .int .u32 3), ("EnableVideoCarouselEmbeddingDedupe", .bool true),
      ("VideoCarouselEmbeddingDedupeThreshold", .flt 0.75)] ++ q.req.base.params
    rest := [("seen_carousel_video_ids", .set (c.seen.map u64)), ("exclude_videos", .bool c.noVideos), ("video_carousel", .none)] } } }

def idOf (v : V) : Nat := match fieldV "tweet_id" v with | some (.int _ n) => n.toNat | _ => 0
/-- `select_videos` picks these ids from the pool that the filter gives it, in the order of the pool. -/
def Case.picker (c : Case) : Picker Float where
  excluded _ := c.excluded
  scoring _ := .unit
  select
    | .val (.list ps) :: _, s => .ok (.list (ps.filter fun p => c.picks.contains (idOf p))) s
    | _, _ => .stuck "select_videos"

/-- Statistics that never panic. -/
def meters : Meters Float := ⟨fun _ => some "filter", fun _ => some "filter", fun _ => some [], fun _ => some (), fun _ => some [], fun _ => some (), fun _ => "0",
  fun _ => some none, fun _ => some [], fun _ => some ()⟩

/-! ## A run -/

/-- The two lists that `run` returns for the posts of the case. -/
def Case.selectBy (c : Case) (run : OutcomeProof.Fn Float) : Option (List V × List V) :=
  match run [me, c.query.enc, .list (c.rows.map fun r => r.whole.enc), ctorV FiveProof.selectorStage] {} with
  | .ok v _ => PageProof.halves v
  | _ => none
/-- The same of the parsed `Selector::run` around the parsed `select`. -/
def Case.select (c : Case) : Option (List V × List V) := c.selectBy c.outer.selectorRun
/-- What the hydrators write to a post, by id. -/
def Case.hydrate (c : Case) (v : V) : V := match c.rows.find? (·.id = idOf v), v with
  | some r, .struct n fs => .struct n (overlay r.found fs)
  | _, v => v

/-- One late filter: ask its `enable`, and if it is on, run `Filter::run` around it. -/
def stepOf (fm : FloatModel Float) (P : Picker Float) (q : V) (t : Option (List V × List V)) (name : String) : Option (List V × List V) := do
  let t ← t
  let f ← lateFilter fm P name
  match f.on [.val me, .val q] [] with
  | .ok (.bool false) _ => some t
  | .ok (.bool true) _ => match meters.run fm f.filter [.val me, .val q, .val (.list t.1), .val (ctorV lateStage)] [] with
    | .ok v _ => (pairOf v).map fun r => (r.1, t.2 ++ r.2)
    | _ => none
  | _ => none
/-- The five filters in the order of the constructor. -/
def names : List String := phoenix.postFilters.map (·.type)

/-- The ids after each step: `selected`, `non_selected`, kept and removed by the filters, and the posts of the response. -/
structure Shown where
  selected : List Nat
  left : List Nat
  kept : List Nat
  removed : List Nat
  response : List Nat
  deriving DecidableEq, Repr
/-- From the two lists of the selection to the response. `late` is the request that the filters see. In the pipeline it is the one that `select` saw. -/
def Case.after (c : Case) (names : List String) (late : AttachProof.Query Float) (selection : Option (List V × List V)) : Option Shown := do
  let sel ← selection
  let g ← names.foldl (stepOf c.outer.fm c.picker late.enc) (some (sel.1.map c.hydrate, []))
  return ⟨sel.1.map idOf, sel.2.map idOf, g.1.map idOf, g.2.map idOf, (g.1.take 35).map idOf⟩
def Case.runWith (c : Case) (names : List String) (late : AttachProof.Query Float) : Option Shown := c.after names late c.select
def Case.run (c : Case) : Option Shown := c.runWith names c.query
/-- The late filters that are on for this request: what their parsed `enable` says. -/
def Case.running (c : Case) : List String := names.filter fun n => match lateFilter c.outer.fm c.picker n with
  | some f => (match f.on [.val me, .val c.query.enc] [] with | .ok (.bool b) _ => b | _ => false)
  | none => false

/-! ## Another number of places

Upstream has no such setting. This is a control: what would `select` do if its constant were another number? -/

/-- The parsed `TopKScoreSelector::select` with all that `TopKProof.World.select` gives it, but `n` as `TOP_K_CANDIDATES_TO_SELECT`. -/
def placesFn (W : TopKProof.World Float) (n : Nat) := callFn
  { fm := W.sel.fm, consts := [("params::TOP_K_CANDIDATES_TO_SELECT", usz n)]
    fns := [("video_carousel::moe_source_is_carousel_only", TopKProof.moeFn W.sel.fm),
            ("video_carousel::is_carousel_only", TopKProof.isCarouselOnlyFn W.sel.fm),
            ("video_carousel::is_enabled", TopKProof.isEnabledFn W.sel.fm),
            (TopKProof.allowedName, TopKProof.allowedFn W.sel.fm), ("allowed_source", TopKProof.allowedCall W.sel.fm),
            ("video_carousel::top_videos_by_carousel_score", W.top),
            ("CarouselScoring::from_query", TopKProof.fromQueryFn W)]
    meths := [("sort", false, W.sel.sort)] }
  "Self" TopKProof.Src.select
/-- `Selector::run` around it. -/
def placesRun (x : Outer Float) (n : Nat) := PageProof.asScore (x.probes.run x.fm (placesFn x.top n))
def Case.places (c : Case) (n : Nat) : Option Shown := c.after names c.query (c.selectBy (placesRun c.outer n))
/-- **With 50 it is the published selection**, for any request here. So the number is all that differs. -/
theorem places_fifty (c : Case) : c.places 50 = c.run := by
  have same : placesFn c.outer.top 50 = c.outer.top.select := rfl
  unfold Case.places Case.run Case.runWith Case.select placesRun FiveProof.Outer.selectorRun
  rw [same]

/-! ## The two filters before the scorers that remove copies -/

/-- The parsed `filter` of `DropDuplicatesFilter` or `RetweetDeduplicationFilter`, with the parsed `deduplicate`, on the posts that `select` gets here: the ids that it keeps
and those that it removes. -/
def Case.copies (c : Case) (filter : Rs) : Option (List Nat × List Nat) :=
  match callFn (pctx c.outer.fm [("deduplicate", Bridge.dedupFn c.outer.fm)]) "Self" filter [.val me, .val c.query.enc, .val (.list (c.rows.map fun r => r.whole.enc))] [] with
  | .ok v _ => (pairOf v).map fun r => (r.1.map idOf, r.2.map idOf)
  | _ => none
/-- The post itself, or the one that it reposts. -/
def Row.original (r : Row) : Nat := r.repost.getD r.id

/-! ## 51 posts for the late stage

These start at the selection. In the pipeline 30 would not get there: `RetweetDeduplicationFilter` runs before the scorers and leaves one post of each original. `distinct51`
below has no such pair. -/

/-- Two neighbours change places. -/
def swapped : List Row → List Row
  | a :: b :: l => b :: a :: swapped l
  | l => l
/-- **51 posts, of which two are reposts of one post.** Post 1 has the best score, and so on, and 50 and 51 have the same score. 1 to 48 are not in that order in memory. 50 is before 51.
* The visibility filter drops 3, 7, 12, 20, 33 and 41. Post 5 has an action that does not drop it, and most posts have none.
* 8, 9, 22 and 34 are dropped as ancillary. Below a video are 15, 25 and 35, and the request excludes videos.
* 1, 11, 21 and 31 are one conversation, 40, 42 and 44 another. 2 and 30 are reposts of the same post. 17 replies to 7, which is dropped. -/
def rows51 (score : Nat → Option Float) : List Row :=
  let l : List Row := (List.range 51).map fun n =>
    let i := n + 1
    { id := i, score := score i
      ancestors := if [11, 21, 31].contains i then [i - 10, 1] else if [42, 44].contains i then [40] else if i = 17 then [7] else []
      repost := if [2, 30].contains i then some 900 else none
      action := if [3, 7].contains i then some "Action::Drop" else if [12, 20].contains i then some "Action::Tombstone" else if [33, 41].contains i then some "Action::NotEvaluated"
        else if i = 5 then some "Action::Allow" else none
      ancillary := if [8, 9, 22, 34].contains i then some true else if i = 6 then some false else none
      above := if [15, 25, 35].contains i then some true else if i = 16 then some false else none }
  swapped (l.take 48) ++ l.drop 48
def fifty : Case := { noVideos := true, rows := rows51 fun i => some (if i = 51 then 50 else 100 - i.toFloat) }

/-- The posts from `a` to `b`, less `out`. -/
def upTo (a b : Nat) (out : List Nat := []) : List Nat := ((List.range (b + 1)).drop a).filter fun i => !out.contains i
def gone : List Nat := [3, 7, 12, 20, 33, 41, 8, 9, 22, 34, 15, 25, 35, 11, 21, 30, 31, 42, 44]

/-- The same posts, also for the late stage only, of which 49, 50 and 51 have no score. -/
def unscored : Case := { fifty with rows := rows51 fun i => if i < 49 then some (100 - i.toFloat) else none }

/-! ## 51 different posts -/

/-- 2, 4, …, 38. -/
def hidden : List Nat := (List.range 19).map fun n => 2 * (n + 1)
/-- **51 posts with 51 ids and 51 originals.** None is a repost or a reply. Post 1 has the best score, then 2, and so on, and no two are the same. In memory they are not in that
order. The visibility service drops the 19 in `hidden`, and nothing else is a reason to remove one. The switches have their published values, and the request does not exclude
videos. -/
def distinct51 : Case where
  extras := 30
  rows := swapped ((List.range 51).map fun n =>
    ({ id := n + 1, score := some (100 - (n + 1).toFloat), action := if hidden.contains (n + 1) then some "Action::Drop" else none } : Row))

/-! ## Small requests -/

/-- 1 has a score below zero. 2 is in the same conversation and has no score. -/
def silent : Case := { rows := [{ id := 1, score := some (-1) }, { id := 2, ancestors := [1] }, { id := 3, score := some (-2) }] }
/-- **A post without a score takes the place of one with a negative score.** `select` puts 2 last, because it reads the missing score as minus infinity. The
conversation filter reads it as 0, so 2 is better than 1 there, and it gets the place of 1, before 3. -/
theorem silent_run : silent.run = some { selected := [1, 3, 2], left := [], kept := [2, 3], removed := [1], response := [2, 3] } := by decide +kernel

/-- 1 has a score below zero. 2 is a video of the same conversation, for the carousel only. -/
def shadow (carousel : Bool) : Case where
  rows := [{ id := 1, score := some (-1) }, { id := 2, ancestors := [1], only := true, video := true, score := some 9 }, { id := 3, score := some (-2) }]
  carousel := carousel
  extras := 3
/-- **An extra can take a conversation out of the response.** `select` clears the score of 2 and appends it for the carousel. The conversation filter prefers it to
1, whose score is negative, and removes 1. Then the carousel filter removes 2. With the carousel off there is no copy, and 1 is in the response. -/
theorem shadow_run : (shadow true).run = some { selected := [1, 3, 2], left := [2], kept := [3], removed := [1, 2], response := [3] } ∧
    (shadow false).run = some { selected := [1, 3], left := [2], kept := [1, 3], removed := [], response := [1, 3] } := by decide +kernel
/-- **It matters that both halves see one request.** If the filters saw a request with the carousel off after `select` saw it on, the extra 2 would be
in the response. -/
theorem two_requests : ((shadow true).runWith names (shadow false).query).map (·.response) = some [2, 3] := by decide +kernel

/-- 1 comes with `video_carousel_extra` set, before the selection. -/
def early (carousel : Bool) : Case := { rows := [{ id := 1, score := some 5, extra := true }, { id := 2, score := some 4 }], carousel }
/-- **The carousel filter goes by the flag alone.** A post that has it from before is removed too, although it is selected first. -/
theorem early_run : (early true).run.map (·.response) = some [2] ∧ (early false).run.map (·.response) = some [1, 2] := by decide +kernel

/-- Seven videos. The carousel takes from the feed, from the second place on. 4 is a high risk, 5 has an excluded label, and 3 and 7 have one media id. `picks` has what upstream's
`select_videos` picks of these posts if each has its own author, and 4 and 5, which the filter does not offer. checks/LateSelection.py looks at that. -/
def feed : Case where
  rows := [{ id := 1, score := some 9, video := true }, { id := 2, score := some 8, video := true }, { id := 3, score := some 7, video := true, media := some 77 },
    { id := 4, score := some 6, video := true, verdict := some "BrandSafetyVerdict::HighRisk" }, { id := 5, score := some 5, video := true, labels := [2] },
    { id := 6, score := some 4, video := true }, { id := 7, score := some 3, video := true, media := some 77 }]
  carousel := true
  takeFromFeed := true
  position := 2
  excluded := [2]
  picks := [2, 3, 4, 5, 6]
/-- **Taking from the feed makes the response shorter.** 4 and 5 are not in the pool. 2, 3 and 6 are taken, and so is 7, because it shows the video of 3. Nothing fills
the places. Without `EnableVideoCarouselTakeFromFeed` all seven stay. -/
theorem feed_run : feed.run = some { selected := [1, 2, 3, 4, 5, 6, 7], left := [], kept := [1, 4, 5], removed := [2, 3, 6, 7], response := [1, 4, 5] } ∧
    ({ feed with takeFromFeed := false } : Case).run.map (·.response) = some [1, 2, 3, 4, 5, 6, 7] := by decide +kernel

/-- 1 is dropped by the visibility filter. 2 is in its conversation. -/
def reply : Case := { rows := [{ id := 1, score := some 5, action := some "Action::Drop" }, { id := 2, score := some 4, ancestors := [1] }] }
/-- **The order of the filters matters.** The next post of the conversation stays, because the visibility filter runs before the conversation filter. The other way round
nothing would stay. A post without an action is kept. -/
theorem reply_run : names = ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"] ∧ reply.run.map (·.response) = some [2] ∧
    (reply.runWith ["DedupConversationFilter", "VFFilter"] reply.query).map (·.response) = some [] := by decide +kernel
end LateSelectionProof.Examples
