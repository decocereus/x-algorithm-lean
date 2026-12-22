import Filters

/-!
What happens between the two filter stages, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122.

`Filters.lean` assumes a hypothesis `Selects view mid` about scoring, selection
and late hydration. This file writes those stages out and proves it, for the
three Home Mixer pipelines that rank or list posts. The feeds built around them
are not covered. Every remote or learned answer is an arbitrary function in
`Services`, so the results hold for all of them.

`scored_posts` and `phoenix_scores` are `XFilters.scored_posts_contract` and
`phoenix_scores_contract` with that hypothesis discharged. PhoenixScorer replaces
the video-open prediction, so `XFilters.settled` has to hide it.
`settled_view_fails` shows that the hypothesis is false for a view that does not.
See notes/FilterComposition.md. checks/FilterComposition.py runs both languages.
-/
namespace FilterComposition
open XFilters

/-! ## What each stage writes -/

-- One kind of write to a candidate, by the modelled fields it sets.
inductive Slot where
  | openScore | score | visibility | brand | media | ancestorVideo | blocksViewer | outside
  deriving DecidableEq, Repr

-- The payload of one `Ok` answer. `outside` writes only fields no filter reads.
abbrev Patch : Slot → Type
  | .openScore | .score => Option F64
  | .visibility => Option Action × Option Bool
  | .brand => Option Verdict × List Nat
  | .media => Option F64 × Option UInt64 × Option (List String)
  | .ancestorVideo => Option Bool
  | .blocksViewer => Bool × Option Bool
  | .outside => Unit

-- The `update` or `apply` body of the component.
def put : (k : Slot) → Patch k → Cand → Cand
  | .openScore, v, c => {c with openScore := v}
  | .score, v, c => {c with score := v}
  | .visibility, (a, d), c => {c with visibility := a, dropAncillary := d}
  | .brand, (v, ls), c => {c with brand := v, labels := ls}
  | .media, (a, i, h), c => {c with aspect := a, mediaId := i, md5 := h}
  | .ancestorVideo, v, c => {c with ancestorVideo := v}
  | .blocksViewer, (a, b), c =>
    {c with authorBlocksViewer := some a, quotedBlocksViewer := b.or c.quotedBlocksViewer}
  | .outside, _, c => c

-- `strict` components discard all answers when their number is wrong.
-- The others apply answers to a prefix.
structure Component where
  name : String
  slot : Slot
  strict : Bool := true
  deriving Repr

-- update_all: `none` is an `Err`, or a missing answer, and changes nothing.
def write (k : Slot) : List (Option (Patch k)) → List Cand → List Cand
  | some p :: ps, c :: cs => put k p c :: write k ps cs
  | none :: ps, c :: cs => c :: write k ps cs
  | [], cs => cs
  | _, [] => []

-- Everything the published source leaves to configuration, models and services.
structure Services where
  on : String → Query → Bool := fun _ _ => true
  reply : String → (k : Slot) → Query → List Cand → List (Option (Patch k)) := fun _ _ _ _ => []
  -- PostCandidate::carousel_only as retrieved, and moe_source_is_carousel_only
  flagged : Cand → Bool := fun _ => false
  moeCarouselOnly : Query → Bool := fun _ => false
  -- VideoCarouselExtraCandidates
  extras : Query → Nat := fun _ => 30
  -- CarouselScoring::rank, which orders by scores this model does not keep
  rank : Query → List Cand → List Cand := fun _ => id
  rank_perm : ∀ q xs, (rank q xs).Perm xs := by exact fun _ xs => .refl xs
  -- The order `sort_by` leaves when some score is NaN
  unordered : List Cand → List Cand := id
  unordered_perm : ∀ xs, (unordered xs).Perm xs := by exact fun xs => .refl xs

-- Answers computed from `seen` and applied to `xs`.
def step (s : Services) (q : Query) (seen xs : List Cand) (c : Component) : List Cand :=
  let r := s.reply c.name c.slot q seen
  if s.on c.name q && !(c.strict && r.length != seen.length) then write c.slot r xs else xs

/-! ## The three middle stages: candidate-pipeline/candidate_pipeline.rs -/

-- CandidatePipeline::score. Each scorer sees what the one before it wrote.
def scoreAll (s : Services) (cs : List Component) (q : Query) (xs : List Cand) : List Cand :=
  cs.foldl (fun ys c => step s q ys ys c) xs

-- CandidatePipeline::run_hydrators. All fetch from one snapshot, then write in order.
def hydrateAll (s : Services) (cs : List Component) (q : Query) (xs : List Cand) : List Cand :=
  cs.foldl (fun ys c => step s q xs ys c) xs

-- Selector::score in both selectors
def rankKey (c : Cand) : F64 := c.score.getD .ninf

def place (x : Cand) : List Cand → List Cand
  | [] => [x]
  | y :: ys => if (rankKey x).lt (rankKey y) then y :: place x ys else x :: y :: ys

-- Selector::sort: descending, ties in input order.
def ranked (s : Services) (xs : List Cand) : List Cand :=
  if xs.any (rankKey · == .nan) then s.unordered xs else xs.foldr place []

-- video_carousel::is_carousel_only
def carouselOnly (s : Services) (q : Query) (c : Cand) : Bool :=
  s.flagged c || (!c.sources.isEmpty && c.sources.all fun t =>
    t == .popularVideo || (t == .moe && s.moeCarouselOnly q))

-- What top_videos_by_carousel_score accepts: is_carousel_video and !was_seen,
-- after allowed_source.
def extraOk (q : Query) (c : Cand) : Bool :=
  allowedSource q c && c.hasVideo == some true && c.mediaCount.all (· ≤ 1) && c.replyTo.isNone &&
    c.openScore.isSome && !(q.seenVideos.contains c.id || q.seenVideos.contains c.original)

def topK : Nat := 50

def pool (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  ranked s (xs.filter (!carouselOnly s q ·))

def unselected (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  (pool s q xs).drop topK ++ (xs.filter (carouselOnly s q)).map ({· with score := none})

-- video_carousel::top_videos_by_carousel_score, when the carousel is on
def extraVideos (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  if carouselEnabled q then
    ((s.rank q ((unselected s q xs).filter (extraOk q))).take (s.extras q)).map
      ({· with carouselExtra := true})
  else []

-- TopKScoreSelector::select, the selected half
def topKSelect (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  (pool s q xs).take topK ++ extraVideos s q xs

/-! ## Published component lists. The check compares them with the pipeline files. -/

def phoenixScorers : List Component := [
  {name := "PhoenixScorer", slot := .openScore}, {name := "ImmersiveVideoScorer", slot := .outside},
  {name := "VMRanker", slot := .score}, {name := "PageDecodeRerankScorer", slot := .score},
  {name := "PageRlExplorationScorer", slot := .score}]

def phoenixLate : List Component := [
  {name := "VFCandidateHydrator", slot := .visibility},
  {name := "AdsBrandSafetyVfHydrator", slot := .brand},
  {name := "TweetTypeMetricsHydrator", slot := .outside},
  {name := "FollowingRepliedUsersHydrator", slot := .outside},
  {name := "MutualFollowJaccardHydrator", slot := .outside, strict := false},
  {name := "TopicFeedbackContextHydrator", slot := .outside, strict := false},
  {name := "AiTrendFeedbackContextHydrator", slot := .outside, strict := false},
  {name := "VideoMediaHydrator", slot := .media, strict := false},
  {name := "VideoEmbeddingHydrator", slot := .outside, strict := false},
  {name := "AncestorVideoHydrator", slot := .ancestorVideo},
  {name := "ImmersiveAuthorEngagementCountsHydrator", slot := .outside, strict := false},
  {name := "ImmersivePostEngagementCountsHydrator", slot := .outside, strict := false}]

def reverseChronLate : List Component := [
  {name := "FollowingBlockedByHydrator", slot := .blocksViewer, strict := false},
  {name := "VFFollowingCandidateHydrator", slot := .visibility, strict := false},
  {name := "AdsBrandSafetyVfHydrator", slot := .brand},
  {name := "TweetTypeMetricsHydrator", slot := .outside}]

def phoenixScoresScorers : List Component := [
  {name := "PhoenixScorer", slot := .openScore}, {name := "PhoenixScoresRankingScorer", slot := .score}]

def phoenixMid (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  hydrateAll s phoenixLate q (topKSelect s q (scoreAll s phoenixScorers q xs))

-- PassthroughSelector sorts and drops nothing. There are no scorers here.
def followingMid (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  hydrateAll s reverseChronLate q (ranked s xs)

def phoenixScoresMid (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  ranked s (scoreAll s phoenixScoresScorers q xs)

/-! ## Whole pipelines, from hydrated candidates to the response -/

-- phoenix_candidate_pipeline.rs. Scored Posts returns this list. For You and
-- Ranked Following read their posts from it.
def scoredPosts (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  execute phoenixPre phoenixPost resultSize (phoenixMid s q) q xs

-- FOLLOWING_POST_FETCH_SIZE
def followingFetchSize : Nat := 101

-- The Following pipelines register no hydrator for the viewer's own mute and
-- block lists, so both are empty when these filters run.
def followingQuery (q : Query) : Query := {q with muted := [], blocked := []}

-- reverse_chron_posts_pipeline.rs
def followingPosts (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  execute reverseChronPre reverseChronPost followingFetchSize (followingMid s (followingQuery q))
    (followingQuery q) xs

-- phoenix_scores_pipeline.rs has its own RESULT_SIZE.
def phoenixScoresSize : Nat := 2800

def phoenixScoresPosts (s : Services) (q : Query) (xs : List Cand) : List Cand :=
  execute phoenixScoresPre phoenixScoresPost phoenixScoresSize (phoenixScoresMid s q) q xs

/-! ## Writes keep every field the earlier filters judged -/

-- The earlier name of this view, for modules that still use it.
abbrev judged : Cand → Cand := settled

theorem write_length (k : Slot) (ps : List (Option (Patch k))) (cs : List Cand) :
    (write k ps cs).length = cs.length := by
  induction cs generalizing ps with
  | nil => cases ps with
    | nil => rfl
    | cons p _ => cases p <;> rfl
  | cons c cs ih => cases ps with
    | nil => rfl
    | cons p _ => cases p <;> simp [write, ih]

theorem write_view {view : Cand → α} (k : Slot) (h : ∀ p c, view (put k p c) = view c)
    (ps : List (Option (Patch k))) (cs : List Cand) :
    (write k ps cs).map view = cs.map view := by
  induction cs generalizing ps with
  | nil => cases ps with
    | nil => rfl
    | cons p _ => cases p <;> rfl
  | cons c cs ih => cases ps with
    | nil => rfl
    | cons p _ => cases p <;> simp [write, ih, h]

def Keeps (view : Cand → α) (cs : List Component) : Prop :=
  ∀ c ∈ cs, ∀ p x, view (put c.slot p x) = view x

theorem step_view {view : Cand → α} (s : Services) (q : Query) (seen xs : List Cand) (c : Component)
    (h : ∀ p x, view (put c.slot p x) = view x) :
    (step s q seen xs c).map view = xs.map view := by
  simp only [step]
  split
  · exact write_view _ h _ _
  · rfl

theorem score_view {view : Cand → α} (s : Services) (cs : List Component) (h : Keeps view cs)
    (q : Query) (xs : List Cand) : (scoreAll s cs q xs).map view = xs.map view := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    show (scoreAll s cs q (step s q xs xs c)).map view = _
    rw [ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    exact step_view s q xs xs c (h c List.mem_cons_self)

theorem hydrate_view {view : Cand → α} (s : Services) (cs : List Component) (h : Keeps view cs)
    (q : Query) (xs : List Cand) : (hydrateAll s cs q xs).map view = xs.map view := by
  suffices ∀ ys, (cs.foldl (fun ys c => step s q xs ys c) ys).map view = ys.map view from this xs
  induction cs with
  | nil => intro; rfl
  | cons c cs ih =>
    intro ys
    rw [List.foldl_cons, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    exact step_view s q xs ys c (h c List.mem_cons_self)

theorem put_settled (k : Slot) (hk : k ≠ .blocksViewer) (p : Patch k) (c : Cand) :
    settled (put k p c) = settled c := by
  cases k <;> first | rfl | exact absurd rfl hk

theorem phoenix_scorers_keep : Keeps settled phoenixScorers := fun c hc =>
  put_settled _ (by revert c; decide)
theorem phoenix_late_keep : Keeps settled phoenixLate := fun c hc =>
  put_settled _ (by revert c; decide)
theorem phoenix_scores_scorers_keep : Keeps settled phoenixScoresScorers := fun c hc =>
  put_settled _ (by revert c; decide)

theorem following_late_keep : Keeps followingView reverseChronLate := by
  intro c hc
  simp only [reverseChronLate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact fun _ _ => rfl

-- Late hydration on the Phoenix path never touches what ranking decided.
theorem phoenix_late_ranking : Keeps (fun c => (c.score, c.sources, c.carouselExtra)) phoenixLate := by
  intro c hc
  simp only [phoenixLate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ _ => rfl

/-! ## Sorting and the cut -/

theorem place_perm (x : Cand) (ys : List Cand) : (place x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold place
    split
    · exact (ih.cons y).trans (.swap x y ys)
    · exact .refl _

theorem sorted_perm (xs : List Cand) : (xs.foldr place []).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (place_perm x _).trans (ih.cons x)

theorem ranked_perm (s : Services) (xs : List Cand) : (ranked s xs).Perm xs := by
  unfold ranked
  split
  · exact s.unordered_perm xs
  · exact sorted_perm xs

theorem F64.not_lt_trans {a b c : F64} (hb : b ≠ .nan) (h : a.lt b = false) (k : b.lt c = false) :
    a.lt c = false := by
  cases a <;> cases b <;> cases c <;> simp_all [F64.lt] <;> grind

theorem F64.lt_asymm {a b : F64} (h : a.lt b = true) : b.lt a = false := by
  cases a <;> cases b <;> simp_all [F64.lt] <;> grind

def Descending (key : Cand → F64) (xs : List Cand) : Prop :=
  xs.Pairwise fun a b => (key a).lt (key b) = false

theorem place_descending (x : Cand) (ys : List Cand) (hy : ∀ y ∈ ys, rankKey y ≠ .nan)
    (h : Descending rankKey ys) : Descending rankKey (place x ys) := by
  induction ys with
  | nil => simp [place, Descending]
  | cons y ys ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.mp h
    unfold place
    split
    · next lt =>
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h2⟩
      rcases List.mem_cons.mp ((place_perm x ys).mem_iff.mp hz) with rfl | hz
      · exact F64.lt_asymm lt
      · exact h1 z hz
    · next lt =>
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · simpa using lt
      · exact F64.not_lt_trans (hy y List.mem_cons_self) (by simpa using lt) (h1 z hz)

-- Without NaN the pool is in score order.
theorem ranked_descending (s : Services) (xs : List Cand) (h : ∀ x ∈ xs, rankKey x ≠ .nan) :
    Descending rankKey (ranked s xs) := by
  unfold ranked
  rw [ite_eq_right (by simpa using h)]
  clear s
  induction xs with
  | nil => simp [Descending]
  | cons x xs ih =>
    refine place_descending x _ (fun y hy => h y ?_) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact List.mem_cons_of_mem _ ((sorted_perm xs).mem_iff.mp hy)

/-! ## `Selects`, proved for each pipeline -/

theorem selects_of_map {view : Cand → α} {f : List Cand → List Cand}
    (h : ∀ xs, (f xs).map view = xs.map view) : Selects view f :=
  fun xs => ⟨[], by simp [h xs]⟩

theorem selects_comp {view : Cand → α} {f g : List Cand → List Cand}
    (hf : Selects view f) (hg : Selects view g) : Selects view (f ∘ g) := fun xs => by
  obtain ⟨r, p⟩ := hf (g xs)
  obtain ⟨t, k⟩ := hg xs
  refine ⟨r ++ t, ?_⟩
  simp only [Function.comp, ← List.append_assoc, List.map_append] at p k ⊢
  exact (p.append_right _).trans k

theorem ranked_selects (view : Cand → α) (s : Services) : Selects view (ranked s) :=
  fun xs => ⟨[], by simpa using (ranked_perm s xs).map view⟩

-- The extras are copies of unselected posts, so nothing is invented or doubled.
theorem top_k_selects (s : Services) (q : Query) : Selects settled (topKSelect s q) := fun xs => by
  have split : ((pool s q xs).take topK ++ unselected s q xs).map settled |>.Perm (xs.map settled) := by
    have e : (unselected s q xs).map settled =
        ((pool s q xs).drop topK ++ xs.filter (carouselOnly s q)).map settled := by
      simp [unselected, settled]
    rw [List.map_append, e, ← List.map_append, ← List.append_assoc, List.take_append_drop]
    refine (((ranked_perm s _).append_right _).trans ?_).map settled
    exact List.perm_append_comm.trans (partition_perm (carouselOnly s q) xs)
  have extra : ∃ rest, ((extraVideos s q xs ++ rest).map settled).Perm ((unselected s q xs).map settled) := by
    unfold extraVideos
    split
    · let keep := extraOk q
      let us := unselected s q xs
      refine ⟨(s.rank q (us.filter keep)).drop (s.extras q) ++ us.filter (!keep ·), ?_⟩
      have e : (((s.rank q (us.filter keep)).take (s.extras q)).map
          ({· with carouselExtra := true} : Cand → Cand)).map settled =
          ((s.rank q (us.filter keep)).take (s.extras q)).map settled := by rw [List.map_map]; rfl
      rw [List.map_append]
      show ((((s.rank q (us.filter keep)).take (s.extras q)).map _).map settled ++ _).Perm _
      rw [e, ← List.map_append, ← List.append_assoc, List.take_append_drop]
      exact (((s.rank_perm q _).append_right _).trans (partition_perm keep us)).map settled
    · exact ⟨unselected s q xs, .refl _⟩
  obtain ⟨rest, p⟩ := extra
  refine ⟨rest, ?_⟩
  rw [topKSelect, List.append_assoc, List.map_append]
  exact (p.append_left _).trans (by rw [← List.map_append]; exact split)

theorem phoenix_mid_selects (s : Services) (q : Query) : Selects settled (phoenixMid s q) :=
  selects_comp (selects_of_map (hydrate_view s _ phoenix_late_keep q))
    (selects_comp (top_k_selects s q) (selects_of_map (score_view s _ phoenix_scorers_keep q)))

theorem following_mid_selects (s : Services) (q : Query) : Selects followingView (followingMid s q) :=
  selects_comp (selects_of_map (hydrate_view s _ following_late_keep q)) (ranked_selects _ s)

theorem phoenix_scores_mid_selects (s : Services) (q : Query) :
    Selects settled (phoenixScoresMid s q) :=
  selects_comp (ranked_selects _ s) (selects_of_map (score_view s _ phoenix_scores_scorers_keep q))

/-! ## Regression: `settled` must hide the video-open prediction -/

-- No visibility, brand or score answers. Every late field keeps its input value.
def silent : Services := {}

-- PhoenixScorer answers with one video-open prediction.
def predicts : Services := {
  reply := fun _ k _ xs => match k with
    | .openScore => xs.map fun _ => some (some (.fin 1))
    | _ => [] }

-- `settled` as it was first written. It kept the prediction, so the contracts
-- in Filters.lean asked for something that both published paths break.
def settledKeepingPrediction (c : Cand) : Cand := {settled c with openScore := c.openScore}

theorem settled_view_fails :
    ¬ Selects settledKeepingPrediction (phoenixMid predicts demo) ∧
    ¬ Selects settledKeepingPrediction (phoenixScoresMid predicts demo) ∧
    (scoredPosts predicts demo [followedOriginal]).map (·.id) = [100] ∧
    ∀ y ∈ scoredPosts predicts demo [followedOriginal],
      settledKeepingPrediction y ≠ settledKeepingPrediction followedOriginal ∧
      settled y = settled followedOriginal := by
  have no {mid : List Cand → List Cand}
      (hy : {followedOriginal with openScore := some (.fin 1)} ∈ mid [followedOriginal]) :
      ¬ Selects settledKeepingPrediction mid := fun h => by
    obtain ⟨x, hx, e⟩ := h.mem hy
    simp only [List.mem_singleton] at hx
    subst hx
    revert e
    decide +kernel
  exact ⟨no (by decide +kernel), no (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-! ## End to end, with no hypothesis about the middle -/

-- For You, Ranked Following and Scored Posts. `Eligible` is judged on the
-- returned post itself, after scoring and hydration have edited it.
theorem scored_posts (s : Services) (q : Query) (xs : List Cand) :
    let out := scoredPosts s q xs
    out.length ≤ 35 ∧ (out.map Cand.id).Nodup ∧ (out.map Cand.original).Nodup ∧
    (out.map conversationId).Nodup ∧
    ∀ y ∈ out, Eligible q y ∧ Shown q y ∧ ∃ x ∈ xs, settled x = settled y :=
  scored_posts_contract q xs resultSize _ (phoenix_mid_selects s q)

-- Following. AuthorSocialgraphFilter has no mute or block list here, so it removes
-- only accounts that block the viewer. The viewer's own mutes and blocks count
-- only through the visibility answer.
theorem following_posts (s : Services) (q : Query) (xs : List Cand) :
    let out := followingPosts s q xs
    out.length ≤ 101 ∧
    (∀ y ∈ out, replyChainOk q y = true ∧ y.authorBlocksViewer ≠ some true ∧
      y.quotedBlocksViewer ≠ some true ∧ visible y = true ∧ y.dropAncillary ≠ some true ∧
      (q.mutedKeywords ≠ [] → ∀ t ∈ y.text :: (y.quotedText.toList ++ y.ancestorTexts),
        t ≠ "" → mutedText q t = false) ∧
      ∃ x ∈ xs, followingView x = followingView y) ∧
    ((xs.map Cand.id).Nodup → (out.map Cand.id).Nodup ∧ (out.map Cand.original).Nodup) := by
  have h := following_posts_contract (followingQuery q) xs followingFetchSize _
    (following_mid_selects s (followingQuery q))
  refine ⟨h.1, fun y hy => ?_, h.2.2⟩
  obtain ⟨a, b, c, d, e⟩ := h.2.1 y hy
  obtain ⟨x, hx, k⟩ := (following_mid_selects s (followingQuery q)).mem
    (execute_mem reverse_post_conserves hy).2
  obtain ⟨w, hw, rfl⟩ := survivor_mem id reverse_pre_conserves hx
  refine ⟨a, ?_, ?_, c, d, e, w, hw, k⟩ <;> intro n <;> simp [socialOk, followingQuery, n] at b

theorem phoenix_scores (s : Services) (q : Query) (xs : List Cand) :
    let out := phoenixScoresPosts s q xs
    out.length ≤ min 2800 q.p.phoenixScoresResultSize ∧
    ∀ y ∈ out, y.author ≠ 0 ∧ ∃ x ∈ xs, settled x = settled y := by
  have hm := phoenix_scores_mid_selects s q
  have h := phoenix_scores_contract q xs phoenixScoresSize _ hm
  exact ⟨h.1, fun y hy => ⟨h.2 y hy, execute_source phoenix_scores_pre_conserves
    phoenix_scores_post_conserves hm hy⟩⟩

/-! ## What the cut decides -/

theorem hydrate_mem {α : Type} {view : Cand → α} (s : Services) (cs : List Component) (h : Keeps view cs)
    {q xs y} (hy : y ∈ hydrateAll s cs q xs) : ∃ x ∈ xs, view x = view y := by
  have := List.mem_map_of_mem (f := view) hy
  rw [hydrate_view s cs h] at this
  simpa using this

-- Every post in the response was among the 50 best-ranked posts outside the
-- carousel pool. Nothing below the cut fills a gap the late filters leave.
theorem only_the_top_fifty (s : Services) (q : Query) (xs : List Cand) :
    ∀ y ∈ scoredPosts s q xs, ∃ x ∈ (pool s q (scoreAll s phoenixScorers q
      (survivors phoenixPre q xs))).take 50, settled x = settled y ∧ x.score = y.score := by
  intro y hy
  obtain ⟨h1, h2⟩ := execute_mem phoenix_post_conserves hy
  obtain ⟨x, hx, e⟩ := hydrate_mem (view := fun c => (settled c, c.score, c.sources, c.carouselExtra))
    s phoenixLate (fun c hc p x => Prod.ext (phoenix_late_keep c hc p x) (phoenix_late_ranking c hc p x)) h2
  simp only [Prod.mk.injEq] at e
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨x, hx, e.1, e.2.1⟩
  · -- An extra is removed again by VideoCarouselFilter.
    exfalso
    unfold extraVideos at hx
    split at hx
    · next on =>
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      have := ((phoenix_post_contract q _).1 y h1).extra on
      rw [← e.2.2.2] at this
      cases this
    · cases hx

theorem carousel_only_stays_out (s : Services) (q : Query) (xs : List Cand) :
    ∀ y ∈ scoredPosts s q xs, ∃ x ∈ scoreAll s phoenixScorers q (survivors phoenixPre q xs),
      carouselOnly s q x = false ∧ settled x = settled y := by
  intro y hy
  obtain ⟨x, hx, e, _⟩ := only_the_top_fifty s q xs y hy
  have := (ranked_perm s _).mem_iff.mp (List.mem_of_mem_take hx)
  rw [List.mem_filter] at this
  exact ⟨x, this.1, by simpa using this.2, e⟩

-- With the carousel off and a real score on every post, the response is in
-- score order and each conversation is shown by its first ranked post.
theorem response_in_score_order (s : Services) (q : Query) (xs : List Cand)
    (off : carouselEnabled q = false)
    (scored : ∀ x ∈ scoreAll s phoenixScorers q (survivors phoenixPre q xs),
      ∃ v, x.score = some v ∧ v ≠ .nan) :
    Descending rankKey (scoredPosts s q xs) := by
  let ps := scoreAll s phoenixScorers q (survivors phoenixPre q xs)
  let top := (pool s q ps).take topK
  have mem {x} (hx : x ∈ top) : x ∈ ps :=
    (List.mem_filter.mp ((ranked_perm s _).mem_iff.mp (List.mem_of_mem_take hx))).1
  have sorted : Descending rankKey top := by
    refine List.Pairwise.sublist (List.take_sublist ..) (ranked_descending s _ fun x hx => ?_)
    obtain ⟨v, e, hv⟩ := scored x (List.mem_filter.mp hx).1
    simpa [rankKey, e] using hv
  let ys := hydrateAll s phoenixLate q top
  have keep : Keeps Cand.score phoenixLate := fun c hc p x =>
    congrArg Prod.fst (phoenix_late_ranking c hc p x)
  have has {y} (hy : y ∈ ys) : ∃ v, y.score = some v := by
    obtain ⟨x, hx, e⟩ := hydrate_mem s phoenixLate keep hy
    obtain ⟨v, h, _⟩ := scored x (mem hx)
    exact ⟨v, e ▸ h⟩
  have ordered : Descending rankKey ys := by
    have h : (top.map Cand.score).Pairwise fun a b => (a.getD .ninf).lt (b.getD .ninf) = false :=
      List.pairwise_map.mpr sorted
    rw [← hydrate_view s phoenixLate keep q] at h
    exact List.pairwise_map.mp h
  have eq : phoenixMid s q (survivors phoenixPre q xs) = ys := by
    simp [phoenixMid, topKSelect, extraVideos, off, ys, top, ps]
  have sub : (survivors phoenixPost q ys).Sublist ys := by
    have gates (zs : List Cand) (f : PostFilter) (hf : ∀ a, ((f.run q a).1).Sublist a) :
        (if f.enable q then (f.run q zs).1 else zs).Sublist zs := by
      split
      · exact hf _
      · exact .refl _
    simp only [phoenixPost, survivors_cons, survivors_nil]
    rw [ite_eq_right (by simp [videoCarouselFilter, off] : ¬ videoCarouselFilter.enable q = true)]
    let a := if vfFilter.enable q then (vfFilter.run q ys).1 else ys
    let b := if ancillaryVFFilter.enable q then (ancillaryVFFilter.run q a).1 else a
    let c := if ancestorVideoFilter.enable q then (ancestorVideoFilter.run q b).1 else b
    have ha : a.Sublist ys := gates _ _ fun _ => List.filter_sublist
    have hb : b.Sublist a := gates _ _ fun _ => List.filter_sublist
    have hc : c.Sublist b := gates _ _ fun _ => List.filter_sublist
    have hs := (hc.trans hb).trans ha
    have conv : c.Pairwise fun a b => (convoScore a).lt (convoScore b) = false := by
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) (ordered.sublist hs)
      obtain ⟨v, e⟩ := has (hs.subset ha)
      obtain ⟨w, k⟩ := has (hs.subset hb)
      simpa [convoScore, rankKey, e, k] using h
    show (if dedupConversationFilter.enable q then (dedupConversationFilter.run q c).1 else c).Sublist ys
    split
    · rw [conversation_sorted q c conv]
      exact (firsts_sublist ..).trans hs
    · exact hs
  unfold scoredPosts execute
  rw [eq]
  exact ordered.sublist ((List.take_sublist ..).trans sub)

/-! ## Counterexamples through the whole path -/

-- On all three Phoenix surfaces, no score or service answer brings the original
-- back once a muted repost has stood for it.
theorem muted_repost_lost_everywhere (s : Services) (t : RequestType) :
    scoredPosts s {demo with requestType := t} [mutedRepost, followedOriginal] = [] := by
  have : survivors phoenixPre {demo with requestType := t} [mutedRepost, followedOriginal] = [] := by
    cases t <;> decide +kernel
  have h := (scored_posts s {demo with requestType := t} [mutedRepost, followedOriginal]).2.2.2.2
  refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
  obtain ⟨x, hx, -⟩ := (phoenix_mid_selects s {demo with requestType := t}).mem
    (execute_mem phoenix_post_conserves hy).2
  rw [this] at hx
  cases hx

-- The other order, with `silent` services only. This is not a claim about every
-- service answer: `original_first_can_be_dropped` has one that removes the post.
theorem original_first_survives (t : RequestType) :
    (scoredPosts silent {demo with requestType := t} [followedOriginal, mutedRepost]).map (·.id) =
      [100] := by cases t <;> decide +kernel

-- The visibility rules at both timeline levels drop posts by authors the viewer
-- muted, and a repost also gets the verdict on the post it repeats. These
-- services answer by that rule alone.
def checksMutes (muted : List UInt64) : Services := {
  reply := fun _ k _ xs => match k with
    | .visibility => xs.map fun c => some (some (if muted.contains c.author then .drop else .allow),
        some (c.retweetUser.any muted.contains))
    | _ => [] }

-- Following keeps the original in either order. It hides the muted account only
-- through visibility, because no Home Mixer filter has the mute list there.
def mutedPost : Cand := {id := 300, author := 2, inNetwork := some true}
theorem following_mutes_rest_on_visibility :
    (followingPosts (checksMutes [2]) demo [mutedRepost, followedOriginal]).map (·.id) = [100] ∧
    (followingPosts (checksMutes [2]) demo [mutedPost, mutedRepost]).map (·.id) = [] ∧
    (followingPosts silent demo [mutedPost, mutedRepost]).map (·.id) = [300, 200] ∧
    (scoredPosts silent demo [mutedPost]).map (·.id) = [] := by decide +kernel

-- The loss does reach Following when the original is not in the list. Of two
-- reposts, newest first as the source sorts them, the duplicate filter keeps the
-- newer. If its author is muted, visibility drops it and both are gone.
def olderRepost : Cand := {mutedRepost with id := 150, author := 3}
theorem following_loses_repost :
    (followingPosts (checksMutes [2]) demo [mutedRepost, olderRepost]).map (·.id) = [] ∧
    (followingPosts (checksMutes [2]) demo [olderRepost]).map (·.id) = [150] := by decide +kernel

-- AuthorSocialgraphFilter lets a repost of a muted author through. Visibility
-- stops it, when it answers.
def repostOfMuted : Cand :=
  {id := 400, author := 1, inNetwork := some true, retweetOf := some 300, retweetUser := some 2}
theorem muted_author_reposted :
    (scoredPosts silent demo [repostOfMuted]).map (·.id) = [400] ∧
    (scoredPosts (checksMutes [2]) demo [repostOfMuted]).map (·.id) = [] := by decide +kernel

-- Visibility is checked on answers, so a failed lookup shows the post.
def answers (a : Option (Option Action × Option Bool)) : Services := {
  reply := fun _ k _ xs => match k with | .visibility => xs.map fun _ => a | _ => [] }
theorem visibility_fails_open :
    (scoredPosts (answers (some (some .drop, some false))) demo [followedOriginal]).map (·.id) = [] ∧
    (scoredPosts (answers none) demo [followedOriginal]).map (·.id) = [100] ∧
    (scoredPosts (answers (some (none, some false))) demo [followedOriginal]).map (·.id) = [100] := by
  decide +kernel

-- With the original first, it reaches scoring, and later answers can still drop it.
theorem original_first_can_be_dropped (t : RequestType) :
    (survivors phoenixPre {demo with requestType := t} [followedOriginal, mutedRepost]).map (·.id) =
      [100] ∧
    scoredPosts (answers (some (some .drop, some false))) {demo with requestType := t}
      [followedOriginal, mutedRepost] = [] := by cases t <;> decide +kernel

-- Fifty replies in one conversation fill the cut and collapse to one. The post
-- ranked 51st is in another conversation and is not brought back.
def thread (n : Nat) : List Cand := (List.range n).map fun i =>
  {id := .ofNat (1000 + i), author := 1, inNetwork := some true, score := some (.fin 1), ancestors := [7]}
def runnerUp : Cand := {followedOriginal with score := some (.fin 0)}
theorem one_conversation_fills_the_cut :
    (scoredPosts silent demo (thread 50 ++ [runnerUp])).map (·.id) = [1000] ∧
    (scoredPosts silent demo (thread 49 ++ [runnerUp])).map (·.id) = [1000, 100] := by decide +kernel

-- With the carousel on, a carousel-only root video enters with no score. The
-- conversation filter reads that as 0, so it beats a reply scored below 0. The
-- carousel filter then removes the video and the conversation is gone.
def rootVideo : Cand :=
  {id := 7, author := 1, inNetwork := some true, sources := [.popularVideo],
   hasVideo := some true, openScore := some (.fin 1), score := some (.fin 5)}
def lowReply : Cand :=
  {id := 1000, author := 3, inNetwork := some true, score := some (.fin (-1)),
   ancestors := [7]}
def withCarousel : Query := {demo with carouselEligible := true, p := {enableVideoCarousel := true}}
theorem carousel_extra_erases_conversation :
    (scoredPosts silent withCarousel [lowReply, rootVideo]).map (·.id) = [] ∧
    (scoredPosts silent demo [lowReply, rootVideo]).map (·.id) = [1000] ∧
    (scoredPosts silent withCarousel [{lowReply with score := some (.fin 1)}, rootVideo]).map (·.id) =
      [1000] := by decide +kernel

end FilterComposition
