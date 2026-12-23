import BlenderProof.Eval

/-!
**Where the published texts copy a value, build a post or write to a field.** `runSelector_weighs` holds for any text, since the evaluator refuses
to follow a run that builds or edits a post. So it cannot say whether this text ever tries. In Rust `ScoredPost` is `Clone`, and ownership alone would
not stop a text from copying one. Here the kernel reads all texts and lists each such place.
-/
namespace BlenderProof
open Bridge (Rs)

/-- Every text. -/
def allTexts : List Rs :=
  [Src.selectorRun, Src.newBlender, Src.select, Src.insertPrompts, Src.insertWhoToFollow, Src.insertVideoCarousel, Src.dropCarouselIfWhoToFollowPresent,
   Src.pinPushToHome, Src.insertFrames, Src.insertPlannedFrames, Src.insertFeedSurvey, Src.partitionFeedItems, Src.buildNonSelected, Src.selectAdsOnly, Src.blendInner,
   Src.blendInnerWithDrops, Src.blendAds, Src.resultSize, Src.promptsPosition, Src.whoToFollowPosition, Src.feedSurveyPosition, Src.hasAvoid, Src.isHighRisk,
   Src.isMediumRisk, Src.findSafeGaps, Src.computeSpacing, Src.isBsrLowAd, Src.isBsrHighAd, Src.isBsrIasAd, Src.lowRiskBlock, Src.handleBlock, Src.keywordBlock,
   Src.shouldDropBsrLow, Src.shouldDropHandle, Src.postsToFeedItems, Src.interleaveAndFinalize, Src.minPostsForAds, Src.minRequestedGap, Src.defaultSpacing,
   Src.truncateRecordingDrops, Src.newRules, Src.newChecker, Src.fit, Src.compatible, Src.classOf, Src.tweetId, Src.postClass, Src.classCounts, Src.assemble,
   Src.pageCapacity, Src.unplaceableDrop, Src.safeSlotEstimate, Src.slotSpread, Src.blendWithLoad, Src.blend, Src.spreadSlots, Src.assign, Src.pick, Src.nearest,
   Src.unpairedDrop, Src.lowRiskShortageDrop, Src.tier, Src.forPage, Src.keptCount, Src.thin, Src.minKeepPct, Src.pageTiers, Src.partitionOrganic, Src.partitionBlend,
   Src.newSafeGap, Src.safeGap, Src.safeGapBlend, Src.assignAdsToGaps, Src.findBestGap, Src.multiRisk, Src.multiRiskBlend, Src.normalizedDwell, Src.needSec, Src.timeGap,
   Src.timeGapBlend, Src.pushPost, Src.pushAd, Src.assembleTimeGap, Src.leastMovement, Src.leastBlendWithDrops, Src.leastBlend, Src.leastSelect, Src.newLayout,
   Src.matchPairs, Src.augment, Src.isStrictSubset, Src.run, Src.membership, Src.placeTight, Src.bestChoice, Src.choices, Src.choice, Src.movement, Src.candidatePairs,
   Src.nearestTo, Src.slackWeight, Src.firstAdSlackWeight]

/-- Methods of the standard library that copy what they are called on, or their argument. -/
def copying : List String := ["clone", "cloned", "copied", "to_vec", "to_owned", "clone_from", "extend_from_slice", "extend_from_within", "resize", "repeat", "repeat_n", "cycle", "make_mut", "unwrap_or_clone", "concat", "into_owned"]

/-- A place in a text. -/
inductive Place
  /-- A copying method, and the variable at the start of what it is called on. -/
  | copy (method on : String)
  /-- `vec![e; n]` -/
  | fill (e : Rs)
  /-- `ScoredPost { .. }` or a function of the type `ScoredPost` -/
  | post (how : String)
  /-- An assignment to a field. -/
  | write (field : String)
  deriving DecidableEq

/-- The variable at the start of a chain of calls. -/
def root : Rs → String
  | .var x | .path x => x
  | .mcall e _ _ _ | .field e _ | .index e _ | .addr e | .addrMut e | .deref e | .tryE e | .call e _ => root e
  | _ => ""

def places : Rs → List Place
  | .cons a b | .and a b | .or a b | .index a b | .call (.path _) (.cons a b) | .clos a b | .cast a b | .letc a b | .mtch a b | .range a b | .alt a b | .param a b | .bin _ a b => places a ++ places b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a | .semi a | .ret a | .init _ a | .tup a | .arr a => places a
  | .call f a => (match f with | .var g => if g.startsWith "ScoredPost" ∨ g ∈ ["mem::replace", "ptr::read", "iter::repeat", "iter::repeat_n"] then [.post g] else [] | _ => []) ++ places f ++ places a
  | .mcall r m _ a => (if m ∈ copying then [.copy m (root r)] else []) ++ places r ++ places a
  | .ite a b c | .arm a b c => places a ++ places b ++ places c
  | .letS a _ b c | .forE a b c => places a ++ places b ++ places c
  | .assign a b | .opAssign _ a b => (match a with | .field _ f => [.write f] | _ => []) ++ places a ++ places b
  | .struct n a b => (if n = "ScoredPost" then [.post n] else []) ++ places a ++ places b
  | .rep a b => .fill a :: (places a ++ places b)
  | .fn _ _ _ b | .const _ _ b => places b
  | _ => []

/-- The places of all texts, each with the name of its function. -/
def allPlaces : List (String × Place) := allTexts.flatMap fun t => match t with | .fn n _ _ _ | .const n _ _ => (places t).map (n, ·) | _ => []

/-- **No published text copies a post, builds one, or writes to a field of one**, but for the blank posts of `build_non_selected`. This is the whole list of such places.
* `select` clones the ads.
* `match_pairs`, `best_choice`, `choice` and `nearest_to` belong to `least_movement`. They copy lists of places in the feed. The posts are not in their reach: `Layout` gets their number.
* `vec![e; n]` repeats `None`, `0`, `true` or `false`.
* The fields that are written are `position` of a `FeedItem` and fields of counters and of `Layout`. A `ScoredPost` has none of these names.

What a value is, is read off by a person. The list itself is checked by the kernel. -/
theorem all_places : allPlaces.filter (fun p => match p.2 with | .copy .. | .post .. => true | _ => false) =
      [("select", .copy "clone" "ads"), ("build_non_selected", .post "ScoredPost::default"), ("match_pairs", .copy "to_vec" "assigned"), ("best_choice", .copy "copied" "rest_sets"),
       ("best_choice", .copy "copied" "compatible"), ("choice", .copy "copied" "rest"), ("choice", .copy "clone" "fill"), ("choice", .copy "copied" "rest"), ("choice", .copy "copied" "beyond"),
       ("choice", .copy "to_vec" "rest"), ("choice", .copy "extend_from_slice" "sequence"), ("choice", .copy "to_vec" "beyond"), ("nearest_to", .copy "copied" "positions")] ∧
    (∀ p ∈ allPlaces, ∀ e, p.2 = .fill e → e ∈ [.path "None", .int 0 "", .bool true, .bool false]) ∧
    (∀ p ∈ allPlaces, ∀ f, p.2 = .write f → f ∈ ["position", "safe", "low", "medium", "bsr_low", "handle", "keyword", "pool"]) := by
  have fill : ∀ p ∈ allPlaces, (match p.2 with | .fill e => decide (e ∈ [.path "None", .int 0 "", .bool true, .bool false]) | _ => true) = true := by decide +kernel
  have write : ∀ p ∈ allPlaces, (match p.2 with | .write f => decide (f ∈ ["position", "safe", "low", "medium", "bsr_low", "handle", "keyword", "pool"]) | _ => true) = true := by decide +kernel
  refine ⟨by decide +kernel, fun p m e h => ?_, fun p m f h => ?_⟩
  · have := fill p m; rw [h] at this; simpa using this
  · have := write p m; rw [h] at this; simpa using this

/-- **The tables of the evaluator hand out no other text.** -/
theorem table_texts : (∀ file f r, published.function file f = some r → r.2 ∈ allTexts) ∧ (∀ type m r, published.method type m = some r → r.2 ∈ allTexts) ∧
    (∀ c r, published.constant c = some r → r ∈ allTexts) ∧ Src.newBlender ∈ allTexts ∧ Src.selectorRun ∈ allTexts := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro file f r h
    show r.2 ∈ allTexts
    unfold published functions at h; dsimp only at h
    split at h <;> (repeat' split at h) <;> first | cases h | skip
    all_goals (simp only [allTexts, List.mem_cons, true_or, or_true])
  · intro type m r h
    unfold published methods at h; dsimp only at h
    split at h <;> (repeat' split at h) <;> first | cases h | skip
    all_goals (simp only [allTexts, List.mem_cons, true_or, or_true])
  · intro c r h
    unfold published constants at h; dsimp only at h
    split at h <;> first | cases h | skip
    all_goals (simp only [allTexts, List.mem_cons, true_or, or_true])
  all_goals (simp only [allTexts, List.mem_cons, true_or, or_true])
end BlenderProof
