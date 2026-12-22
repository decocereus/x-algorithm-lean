import FollowingProof.Stages

/-!
What the page says about the inner pipeline, when that is the parsed runner with the parsed lists of `ReverseChronPostsPipeline`.
-/
namespace FollowingProof
open StageProof StageRunner RunnerProof RunnerComposition WiringProof
open HydrationProof (QueryComp Comp Sched)
variable {X K : Type}

/-- Its only source. -/
def nightOwl : Built := (reverseChron.sources.head?).getD reversePosts

theorem reverse_chron_lists : reverseChron.sources = [nightOwl] ∧ nightOwl.type = "FollowingNightOwlSource" ∧ reverseChron.query = [] ∧
    reverseChron.dependent = [] ∧ reverseChron.retain = .always ∧ reverseChron.size = 101 := by decide +kernel

/-- The inner pipeline with components that do what `P` says. The last two fields are not used here. -/
abbrev chronOf (P : Works (ServerProof.Query X) ForYou.Entry.Candidate) : Inner (ServerProof.Query X) ForYou.Entry.Candidate (ServerProof.FeedItem X) :=
  ⟨P, reverseChron, fun _ => false, fun _ _ => []⟩

/-- Every finished run of `A.chron` is a finished run of the text of `execute_stages` with the lists of `ReverseChronPostsPipeline`. Its components may panic,
hang or be cancelled. -/
def Around.Runs (A : Around X K) (P : Works (ServerProof.Query X) ForYou.Entry.Candidate) : Prop :=
  ∀ q g c u, A.chron q g = .ok c u → (chronOf P).Ran q c

/-- What `FollowingNightOwlSource` gave on `q`. An `Err` and a source that is off both give nothing. -/
def nightOwlPosts (P : Works (ServerProof.Query X) ForYou.Entry.Candidate) (q : ServerProof.Query X) : List ForYou.Entry.Candidate :=
  if P.on nightOwl q then (P.source nightOwl q).getD [] else []

/-- **The page of a finished run of the inner pipeline.** Its query is the one it received. `response_truncated` says whether Night Owl gave at least 101
posts, before any filter. The cursor ID is the smallest ID above 0 of the posts that are left at the end, so of what all filters kept. There are at
most 101 of these. -/
theorem inner_page {P : Works (ServerProof.Query X) ForYou.Entry.Candidate} {q : ServerProof.Query X} {c : Chron X} (ran : (chronOf P).Ran q c) :
    c.query = q ∧ c.retrieved.length = (nightOwlPosts P q).length ∧ c.selected.length ≤ 101 ∧
    pageOf c = ⟨decide ((nightOwlPosts P q).length ≥ 101), Delivery.bottomId (c.selected.map (·.tweetId))⟩ := by
  obtain ⟨L, F, sched, dropped, h, t, outs, o, sorts, done⟩ := ran
  obtain ⟨lost, _, _, v, _⟩ := wired_finished o sorts q done
  have e := returned_eq v
  have len : c.retrieved.length = (nightOwlPosts P q).length := by
    have r : c.retrieved = _ := (congrArg (fun r : Delivery.Result _ _ => r.retrieved) e : (returned c).retrieved = _)
    rw [r]
    show (Delivery.runHydrators _ q (Delivery.fetchAll [P.sourceOf nightOwl] q)).length = _
    rw [Delivery.runHydrators_length]
    unfold Delivery.fetchAll nightOwlPosts
    simp only [List.filter_cons, List.filter_nil, Works.sourceOf]
    split <;> simp
  have q_eq : c.query = q := (congrArg (fun r : Delivery.Result _ _ => r.query) e : (returned c).query = _)
  refine ⟨q_eq, len, ?_, ?_⟩
  · have r : c.selected = _ := (congrArg (fun r : Delivery.Result _ _ => r.selected) e : (returned c).selected = _)
    rw [r]
    exact List.length_take_le _ _
  · unfold pageOf
    rw [len]; rfl

/-- The cursor ID, spelled out: it is the ID of a selected post, above 0, and no selected post with an ID above 0 is below it. There is none exactly if no
selected post has an ID above 0. -/
theorem page_bottom (c : Chron X) :
    (∀ b, (pageOf c).bottomTweetId = some b → 0 < b ∧ (∃ p ∈ c.selected, p.tweetId = b) ∧ ∀ p ∈ c.selected, 0 < p.tweetId → b ≤ p.tweetId) ∧
    ((pageOf c).bottomTweetId = none ↔ ∀ p ∈ c.selected, p.tweetId = 0) := by
  constructor
  · intro b e
    obtain ⟨m, l⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨m, pos⟩ := List.mem_filter.mp m
    obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m
    exact ⟨by simpa using pos, ⟨p, mp, rfl⟩, fun p' mp' pos' => l _ (List.mem_filter.mpr ⟨List.mem_map_of_mem mp', by simpa using pos'⟩)⟩
  · unfold pageOf
    simp only [List.min?_eq_none_iff, List.filter_eq_nil_iff, List.mem_map, decide_eq_true_eq]
    exact ⟨fun h p m => by have := h _ ⟨p, m, rfl⟩; omega, fun h i ⟨p, m, e⟩ => by have := h p m; omega⟩

/-! ## When the source is on -/

/-- `on` for a source with a parsed `enable`: on each query whose followed accounts are a list, `on` is the Boolean that the text gives. -/
def Reads (F : Facts X) (k : Built) (text : Bridge.Rs) (on : Built → ServerProof.Query X → Bool) : Prop :=
  ∀ q ids b, followed q = .list ids → fnRun F (level F Src.toScoredPost 1) text [.unit, ServerProof.queryV q] = some (.bool b, []) → on k q = b

/-- **`ReverseChronPostsSource` is on** exactly if the viewer follows someone and does not have an ads-only timeline. -/
theorem source_on {F : Facts X} {on : Built → ServerProof.Query X → Bool} (reads : Reads F reversePosts Src.enable on) {q : ServerProof.Query X}
    {ids : List (ServerProof.V X)} (list : followed q = .list ids) : on reversePosts q = (!ids.isEmpty && !F.only q) :=
  reads q ids _ list (enable_text F Src.toScoredPost 0 .unit q list)

/-- Night Owl is on if the viewer follows someone. So it is on whenever `ReverseChronPostsSource` is. -/
theorem night_owl_on {F : Facts X} {on : Built → ServerProof.Query X → Bool} (reads : Reads F nightOwl Src.nightOwlEnable on) {q : ServerProof.Query X}
    {ids : List (ServerProof.V X)} (list : followed q = .list ids) : on nightOwl q = !ids.isEmpty :=
  reads q ids _ list (night_owl_text F _ .unit q list)

end FollowingProof
