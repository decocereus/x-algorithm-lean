import FiveProof.Level
import PageRerank

/-!
# One request through all five Phoenix scorers and into the top-K selection

The Phoenix pipeline of Home Mixer has five scorers: `PhoenixScorer`, `ImmersiveVideoScorer`, `VMRanker`, `PageDecodeRerankScorer` and
`PageRlExplorationScorer`. After them `Selector::run` calls `TopKScoreSelector::select`. `PredictionAttach.lean` runs the first three on one request and
stops. `PageRerank.lean` starts at the fourth with any list that the first three may have left. Here one request goes through all of it: one query, one
list of posts, one outside. The kernel parses the exact text of every function on the way, and the theorems are about running those texts.

**No handoff is assumed.** Each stage gets the very value that the stage before it returned. The posts have one encoding, in which every text finds its
fields (`FiveProof.Whole`, `FiveProof.whole`). The numbers and `PostCandidate::default()` are the same for all, by definition (`FiveProof.Outer`).

* `constructor_order`: the parsed constructor lists these five scorers in this order, then this selector, and keeps 35 posts.
* `one_request`: for every answer from outside, the request may panic or wait forever, and has no other end without a result. If it returns, the
  `SelectResult` was made from the posts step by step, as `Passed` and `Selected` say. `comes_back` says when it returns.
* `who_runs`: the constructor lists five scorers, and a request runs those whose parsed `enable` says yes. A scorer that is off leaves the list alone.
* `what_reaches_the_selection`: the same posts at the same places. The predictions with `video_open_score`, the slot and the attached ranking
  are those that Phoenix's scorer left. The scores are those that `VMRanker` left, dealt again by the page scorers.
* `who_is_selected`: the order that the page scorers choose decides, except that equal scores go by the place in memory. `level_page`: if all
  scores are equal, the page scorers do not matter for the 50 places. `first_pick_left_out`: on such a page of 51 posts, the first pick of Phoenix gets none.
* `every_post_counted`: the selection loses no post and invents none.
* `request_to_selection`: all of this in one statement about running the texts.
* `in_request`: the same inside every finished run of the parsed `execute_stages`, with the scorers that the parsed constructor lists, if the list after the
  filters is in this encoding. No theorem says that the published sources, hydrators and filters give such a list.
* `all_five_run`, `all_five_and_a_draw`, `each_scorer_matters`: made-up requests in which all five `score`s run, computed by the kernel.
* `repost_selected_first`, `edits_and_order`, `equal_scores`, `explored`, `carousel_only`, `only_popular_source`, `other_ends`: more of them, with some scorers off.
  `through_the_pipeline` runs three of them through the whole parsed `execute_stages`.
* `assumptions_hold`: two of them meet all assumptions of `one_request` and `comes_back`, and `pipeline_assumptions_hold` those of `in_request`.

What is assumed is in `FiveProof.Fits` and `AttachProof.RankSetting`, and in these theorems: the switches are in the feature table with their types, the
library sorts keep their documented contracts, floats have the order of IEEE 754, no post comes with an attached ranking, and lists fit in
memory. Nothing is assumed about what Phoenix, the ranker or any other service answers, or about how a switch is set in production.
`CarouselScoring::from_query` and `score` are parameters. They matter only for the copies after the 50 places.

"Selected" is the list that `select` returns, not the feed. `checks/FiveScorers.py` compares the same definitions with compiled Rust on samples. That
is not a proof about Rust. `notes/FiveScorers.md` has the limits.
-/
namespace FiveScorers
open FiveProof SelectorProof
open Bridge hiding scoreOf
open OutcomeProof (Past Ensures)
open AttachProof (Dials PhoenixLeaves ImmersiveLeaves RankLeaves RankSetting)
open PageProof (Clean scoreAt)
variable {F : Type} {X : Outer F} {q : AttachProof.Query F} {k : Dials F} {l : Later F} {ids : List Nat} {carousel : Whole F → F} {s : ColdProof.Switches F}
  {kn : OutcomeProof.Knobs F} {on : Bool} {ws : List (Whole F)} {first second : List (AttachProof.Post F)} {third final order : List (Whole F)}

/-! ## 1. One request -/

/-- **The order is upstream's.** The kernel reads it from the text of the constructor. The names after the first two are those of `Outer.lastThree`, in
which `Outer.stage5` runs them. -/
theorem constructor_order (X : Outer F) : WiringProof.wire WiringProof.phoenixText = some WiringProof.phoenix ∧
    WiringProof.phoenix.scorers.map (·.type) = "PhoenixScorer" :: "ImmersiveVideoScorer" :: X.lastThree.map (·.1) ∧
    WiringProof.phoenix.selector.type = "TopKScoreSelector" ∧ WiringProof.phoenix.size = 35 := PageRerank.published_place

/-- **Five scorers and the selection, for every answer from outside.** `ws` are the posts that the filters left and `q` is the query. The parsed loop runs
the scorers that are switched on, and the parsed `Selector::run` gets the value that the loop returned.

The request may panic or wait forever. It is never outside the fragment of Rust that the evaluator knows. If it returns, there are `first`, `second` and
`third`, the posts that the first three scorers left, and `final`, those that the last two left, and each came from the one before as the text of that scorer
says (`Passed`). `v` is the `SelectResult` of `final` for the switches of the same query. -/
theorem one_request (b : OutcomeProof.Built) (S : Fits X q k l ids carousel ws.length) (R : RankSetting X.A q (ws.map Whole.full) s kn)
    (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (new : ∀ w ∈ ws, w.post.marks.attached = none) :
    Ensures (X.request b q ws) fun v => ∃ first second third final order, Passed X q k l s on ws first second third final ∧
      Selected X (wanted q k l ids) final order ∧ v = resultOf whole (chosen whole (wanted q k l ids) X.fm carousel order final) :=
  FiveProof.one_request b S R sw new

/-- **Which scorers run.** `X.five` are the five entries of the constructor, each with a switch `on`. The parsed `enable` of each gives that switch, and the parsed loop
is `run` and `update_all` of the entries that are on, in the same order. So one that is off leaves the list alone. `one_request` holds for every setting. By the
published defaults only `PhoenixScorer` and `VMRanker` can be on. -/
theorem who_runs (b : OutcomeProof.Built) (S : Fits X q k l ids carousel ws.length) (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) :
    (∀ e ∈ X.five b q k l on, e.scorer.enable [e.value, q.enc] = pure (.bool e.on)) ∧ (X.five b q k l on).map (·.name) = WiringProof.phoenix.scorers.map (·.type) ∧
    X.stage5 b q ws = (do
      let c ← AttachProof.rounds q.enc ((X.five b q k l on).filter (·.on)) (.list (ws.map Whole.enc))
      let _ ← AttachProof.Lib.len c []
      pure c) :=
  have h := five_turns X b S.reads S.later sw ws
  ⟨h.1, (constructor_order X).2.1.symm, h.2⟩

/-- **When it returns.** Everyone who is asked answers, which may be with an error, and no metric panics. Then the first three scorers leave a list
`third`, and if no score in it is a NaN, the request returns, with a `SelectResult` that was made from this `third`. Nothing here says that `third` has no NaN:
Phoenix can send one, and `other_ends` shows that the request can then stop at a sort. -/
theorem comes_back (b : OutcomeProof.Built) (S : Fits X q k l ids carousel ws.length) (R : RankSetting X.A q (ws.map Whole.full) s kn)
    (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (new : ∀ w ∈ ws, w.post.marks.attached = none)
    (A : X.A.Answers) (A' : X.A.core.Answers) (quiet : X.page.Quiet) (records : ∀ n a b, X.records n a b = some ()) (t : Past F) :
    ∃ (third : List (Whole F)) (t' : Past F), AttachProof.threeM X.A b q k on (ws.map Whole.full) t = .ok (.list (third.map Whole.enc)) t' ∧
      (Clean X.fm (third.map (·.post.score)) → ∃ v t' first second final order, X.request b q ws t = .ok v t' ∧ Passed X q k l s on ws first second third final ∧
        Selected X (wanted q k l ids) final order ∧ v = resultOf whole (chosen whole (wanted q k l ids) X.fm carousel order final)) :=
  FiveProof.comes_back b S R sw new A A' quiet records t

/-! ## 2. What reaches the selection -/

/-- **Identity, shared fields and scores.**
1. The posts are the same, at the same places: the ids, the ids of the originals and all fields that no scorer writes.
2. `phoenix_scores`, `page_decode_slot`, `ranker_vm_rank` and the six other fields that Phoenix's scorer wrote are as it left them. So the page decode
   deals by the slots, and `select` reads the `video_open_score`, that Phoenix's scorer left for that post.
3. The immersive scores are as the second scorer left them.
4. The last two scorers change `score` and `page_rl_exploration_prob` only, and the scores are those of `VMRanker`, bit for bit, in another order. -/
theorem what_reaches_the_selection (h : Passed X q k l s on ws first second third final) :
    (final.map Whole.id = ws.map Whole.id ∧ final.map Whole.original = ws.map Whole.original ∧ final.map (·.post.post) = ws.map (·.post.post)) ∧
      (final.map (·.post.marks) = first.map (·.marks) ∧ PageProof.slots (whole.views third) = first.map (·.marks.slot) ∧
        final.map (fun w => (whole.post w).video_open_score) = first.map (·.marks.scores.videoOpen)) ∧
      final.map (·.post.immersive) = second.map (·.immersive) ∧
      final.map Whole.bare = third.map Whole.bare ∧ (final.map (·.post.score)).Perm (third.map (·.post.score)) :=
  ⟨⟨h.posts_stay.2.1, h.posts_stay.2.2.1, h.posts_stay.1⟩, ⟨h.marks_stay.1, h.slots_first, h.opens_first⟩, h.marks_stay.2, h.scores_dealt⟩

/-! ## 3. Who is selected -/

/-- **Who takes the 50 places.** No score that `VMRanker` left is a NaN. `chosen` is the order that the page scorers choose on those posts, less the posts for
the carousel only. `PageRerank.decode_order` and `PageRerank.explore_order` say what it is. `l'` is the order by the scores that were dealt, equal ones as in memory.
1. `selected` starts with the posts at the first 50 places of `l'`.
2. If a post is among the first 50 of `chosen` and does not get a place, one with an equal score that is earlier in memory has it.
3. If no two scores are equal, `selected` starts with the first 50 of `chosen`, in that order. -/
theorem who_is_selected (h : Passed X q k l s on ws first second third final) (S : Fits X q k l ids carousel ws.length)
    (o : Selected X (wanted q k l ids) final order) (hc : Clean X.fm (third.map (·.post.score))) :
    let r := wanted q k l ids
    let chosen := (X.page.pageOrder (knobs q k l) (whole.views third)).filter (PageProof.contends r (whole.views third))
    let l' := (PageProof.ranks X.fm (final.map (·.post.score))).filter (PageProof.contends r (whole.views third))
    order.take 50 = at_ final (l'.take 50) ∧
      (∀ i ∈ chosen.take 50, i ∉ l'.take 50 → ∃ j ∈ l'.take 50, j ∉ chosen.take 50 ∧
        PageProof.Tie X.fm (scoreAt (final.map (·.post.score)) j) (scoreAt (final.map (·.post.score)) i) ∧ j < i) ∧
      (PageProof.Distinct X.fm (third.map (·.post.score)) → l' = chosen) := h.places S o hc

/-- **On a page of equal scores the page scorers do not matter for the 50 places.** Every two scores that `VMRanker` left are equal, as `0.0` and `-0.0` are, and none is
a NaN. Then the places go in the order of memory, whatever the slots and the draws are. -/
theorem level_page (h : Passed X q k l s on ws first second third final) (o : Selected X (wanted q k l ids) final order) (hc : Clean X.fm (third.map (·.post.score)))
    (all : ∀ x ∈ third.map (·.post.score), ∀ y ∈ third.map (·.post.score), PageProof.Tie X.fm x y) : order = rivals whole (wanted q k l ids) final := h.level o hc all

/-- **The first pick of Phoenix can get no place.** `level` is a made-up page of 51 posts with one score, and Phoenix picks post 51 first. The request returns, selects the
posts 1 to 50 in this order, and leaves 51 with its slot 0. The kernel runs the parsed first three scorers on it. The rest follows from `comes_back` and
`level_page`. `checks/FiveScorers.py` runs the same page in compiled Rust. -/
theorem first_pick_left_out : ∃ v t sel left, Examples.level.outer.request ⟨false, false⟩ Examples.level.query Examples.level.posts {} = .ok v t ∧ v = resultOf whole (sel, left) ∧
    sel.map Whole.id = List.range' 1 50 ∧ left.map (fun w => (w.id, w.post.marks.slot)) = [(51, some 0)] := Examples.level_run

/-- **Every post is counted once.** The posts at the 50 places and all of `non_selected` are the posts that the scorers left, and `select` clears the score of
those for the carousel only. The copies for the carousel come on top. -/
theorem every_post_counted {r : TopKProof.Request F} (o : Selected X r final order) (score : Whole F → F) :
    let p := chosen whole r X.fm score order final
    (p.1.take (order.take 50).length ++ p.2).Perm (rivals whole r final ++ (final.filter fun w => TopKProof.carouselOnly r (whole.post w)).map whole.clear) :=
  o.conserves score

/-- **Sections 1 to 3 in one statement, about running the texts.** `X.request b q ws` is the parsed loop over the five scorers and then the parsed `Selector::run`, for one query and one
list of posts. If it returns, then with the posts that the stages left:
1. Each stage worked on what the one before it left, and `v` is the `SelectResult`.
2. The selection gets the same posts at the same places, with the fields and the slots that Phoenix's scorer left, and with the scores that `VMRanker` left, in another order.
3. The 50 places and `non_selected` have every post once.
4. If no score that `VMRanker` left is a NaN, the places go by the chosen order, except for equal scores, as `who_is_selected` says. If all of them are equal, they go by the place in memory. -/
theorem request_to_selection (b : OutcomeProof.Built) (S : Fits X q k l ids carousel ws.length) (R : RankSetting X.A q (ws.map Whole.full) s kn)
    (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (new : ∀ w ∈ ws, w.post.marks.attached = none) :
    Ensures (X.request b q ws) fun v => ∃ first second third final order,
      let r := wanted q k l ids
      let p := chosen whole r X.fm carousel order final
      (Passed X q k l s on ws first second third final ∧ Selected X r final order ∧ v = resultOf whole p) ∧
      (final.map Whole.id = ws.map Whole.id ∧ final.map (·.post.post) = ws.map (·.post.post) ∧ final.map (·.post.marks) = first.map (·.marks) ∧
        PageProof.slots (whole.views third) = first.map (·.marks.slot) ∧ (final.map (·.post.score)).Perm (third.map (·.post.score))) ∧
      (p.1.take (order.take 50).length ++ p.2).Perm (rivals whole r final ++ (final.filter fun w => TopKProof.carouselOnly r (whole.post w)).map whole.clear) ∧
      (Clean X.fm (third.map (·.post.score)) →
        let chosen := (X.page.pageOrder (knobs q k l) (whole.views third)).filter (PageProof.contends r (whole.views third))
        let l' := (PageProof.ranks X.fm (final.map (·.post.score))).filter (PageProof.contends r (whole.views third))
        order.take 50 = at_ final (l'.take 50) ∧
        (∀ i ∈ chosen.take 50, i ∉ l'.take 50 → ∃ j ∈ l'.take 50, j ∉ chosen.take 50 ∧
          PageProof.Tie X.fm (scoreAt (final.map (·.post.score)) j) (scoreAt (final.map (·.post.score)) i) ∧ j < i) ∧
        (PageProof.Distinct X.fm (third.map (·.post.score)) → l' = chosen) ∧
        ((∀ x ∈ third.map (·.post.score), ∀ y ∈ third.map (·.post.score), PageProof.Tie X.fm x y) → order = rivals whole r final)) := by
  refine (one_request b S R sw new).mono fun v ⟨first, second, third, final, order, P, o, e⟩ => ⟨first, second, third, final, order, ⟨P, o, e⟩, ?_, o.conserves carousel, fun hc => ?_⟩
  · have w := what_reaches_the_selection P
    exact ⟨w.1.1, w.1.2.2, w.2.1.1, w.2.1.2.1, w.2.2.2.2⟩
  · have w := who_is_selected P S o hc
    exact ⟨w.1, w.2.1, w.2.2, level_page P o hc⟩

/-! ## 4. Inside the pipeline -/

/-- **Inside a whole request.** `done` is a finished run of the parsed `execute_stages`, with the components that the parsed constructor of
`PhoenixCandidatePipeline` lists. The five scorers and the selector answer the runner with their own parsed texts. That is the definition of `Outer.live` and
not an assumption. All other components are arbitrary.

The hydrators made a query `q₂`, and the sources, hydrators and filters left a list `kept` (`Arrives`). The loop made `scored` of it, and the selector made `sel` of that. The
response has the first 35 posts that the stages after the selection leave of `sel`. All this holds for every finished run.

The part in the middle has a condition: if `kept` are posts `ws` in the encoding of `Whole`, and `q₂` has the switches, then `scored` and `sel` are as in `one_request`.
No theorem says that the published sources, hydrators and filters leave such a list. `pipeline_assumptions_hold` has a run in which they do, with a made-up source. -/
theorem in_request {b : OutcomeProof.Built} {past : History F → Past F} {L : Components F} {on : WiringProof.Built → AttachProof.Query F → Bool}
    {G : StageProof.Fetches (AttachProof.Query F) (Val F) WiringProof.Built} {query : History F → WiringProof.Built → HydrationProof.QueryComp (AttachProof.Query F)}
    {part : History F → WiringProof.Built → Hydration.Part (AttachProof.Query F) (Val F)} {sched : History F → HydrationProof.Sched (AttachProof.Query F) (Val F)}
    {dropped : History F → Bool} {flag : String → AttachProof.Query F → Bool} {q₀ : AttachProof.Query F} {h t : History F}
    {v : StageProof.Val (AttachProof.Query F) (Val F) WiringProof.Built} {outs : List (StageProof.Val (AttachProof.Query F) (Val F) WiringProof.Built)}
    (o : WiringProof.Conditioned on (X.live b past L) G query part) (selects : ∀ q, on WiringProof.phoenix.selector q = true)
    (sorts : (WiringProof.phoenix.crew query part sched dropped).Sorts)
    (done : StageProof.run (RunnerProof.composed (WiringProof.phoenix.leaves flag (X.live b past L)) (WiringProof.phoenix.fetches G)
      (WiringProof.phoenix.crew query part sched dropped)) StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t) :
    ∃ q₂ kept scored sel, Arrives on (X.live b past L) G query part q₀ h t q₂ kept ∧
      WiringProof.Within h t ((WiringProof.phoenix.scorers.filter (on · q₂)).foldlM ((X.live b past L).scoreStep q₂) kept) scored ∧
      WiringProof.Within h t ((X.live b past L).selectorRun WiringProof.phoenix.selector q₂ scored) sel ∧
      (∀ (ws : List (Whole F)) k l ids carousel s kn sw, kept = ws.map Whole.enc → Fits X q₂ k l ids carousel ws.length → RankSetting X.A q₂ (ws.map Whole.full) s kn →
        assoc "EnableRanking" q₂.req.base.params = some (.bool sw) → (∀ w ∈ ws, w.post.marks.attached = none) →
        ∃ first second third final order, Passed X q₂ k l s sw ws first second third final ∧ scored = final.map Whole.enc ∧
          Selected X (wanted q₂ k l ids) final order ∧
          let r := chosen whole (wanted q₂ k l ids) X.fm carousel order final
          sel = (r.1.map Whole.enc, r.2.map Whole.enc)) ∧
      ∃ m post g filtered retrieved, m <+: t ∧
        post = Delivery.runHydrators ((WiringProof.phoenix.post.filter (on · q₂)).map fun k => (part (h ++ m) k).comp.toDelivery) q₂ sel.1 ∧
        WiringProof.Within h t ((WiringProof.phoenix.postFilters.filter (on · q₂)).foldlM ((X.live b past L).filterStep q₂ "PipelineStage::PostSelectionFilter") (post, [])) g ∧
        v = StageProof.ResponseV { query := q₂, retrieved, filtered, selected := g.1.take 35, nonSelected := sel.2 ++ g.1.drop 35 } :=
  FiveProof.in_request o selects sorts done

/-! ## 5. Requests that the kernel runs -/

section
open FiveProof.Examples OutcomeProof
open AttachProof.Examples (bits)

/-- **All five `score`s run in one request, and each leaves a trace.** All five parsed `enable`s say yes, so the loop is `run` and `update_all` of all five. Post 9 is a repost
of 1. It has the prediction and the first slot of post 1, 3 has an immersive score, the ranker was asked for the scores 4, 1 and 2, the page decode gave the best to 9, and the
exploration wrote its empty probability over the 0.5 that each post came with. It drew nothing, because the page has a slot. 9 is selected first. -/
theorem all_five_run : everyone.switches = [some true, some true, some true, some true, some true] ∧
    everyone.run = ⟨.returned, [⟨2, bits 0.25, none, bits 1, none⟩, ⟨9, bits 0.5, some 0, bits 4, none⟩, ⟨3, bits 0.125, some 1, bits 2, none⟩], [9, 3, 2], [], [.home, .videos [3], .ranker]⟩ ∧
    everyone.immersed = [none, none, bits 0.875] ∧
    everyone.outer.stage5 ⟨false, false⟩ everyone.query everyone.posts = (do
      let c ← AttachProof.rounds everyone.query.enc (everyone.outer.five ⟨false, false⟩ everyone.query everyoneDials everyoneLater true) (.list (everyone.posts.map Whole.enc))
      let _ ← AttachProof.Lib.len c []
      pure c) := ⟨everyone_run.1, everyone_run.2.1, everyone_run.2.2, everyone_turns⟩

/-- **All five run and the exploration draws.** Phoenix picks nothing for the page, so the page decode changes no score. 3 is drawn first. -/
theorem all_five_and_a_draw : unpicked.switches = [some true, some true, some true, some true, some true] ∧
    unpicked.run = ⟨.returned, [⟨2, bits 0.25, none, bits 2, bits 1⟩, ⟨9, bits 0.5, none, bits 1, none⟩, ⟨3, bits 0.125, none, bits 4, bits 0.5⟩], [3, 2, 9], [], [.home, .videos [3], .ranker]⟩ := unpicked_run

/-- **None of the five is idle in `all_five_run`.** With one of them off, the request ends with another selection, other scores or another probability. -/
theorem each_scorer_matters :
    (noPhoenix.switches = [some false, some true, some true, some true, some true] ∧ noPhoenix.run.selected = [3, 2, 9] ∧ noPhoenix.run.asked = [.ranker]) ∧
    (noImmersive.switches = [some true, some false, some true, some true, some true] ∧ noImmersive.immersed = [none, none, none] ∧ noImmersive.run.asked = [.home, .ranker]) ∧
    (noRanker.switches = [some true, some true, some false, some true, some true] ∧ noRanker.run.memory.map (·.score) = [none, none, none] ∧ noRanker.run.selected = [2, 9, 3]) ∧
    (noDecode.switches = [some true, some true, some true, some false, some true] ∧ noDecode.run.selected = [3, 2, 9]) ∧
    (noExplore.switches = [some true, some true, some true, some true, some false] ∧ noExplore.run.memory.map (·.prob) = [bits 0.5, bits 0.5, bits 0.5] ∧ noExplore.run.selected = [9, 3, 2]) :=
  each_matters

/-- **One repost that is selected first**, with the immersive scorer and the exploration off. Post 9 is a repost of 1 and has the lowest score in the ranking. It gets the predictions
and the first slot of post 1, then the best score of the page, and is selected first. Without the page decode it is last. -/
theorem repost_selected_first : journey.run = ⟨.returned, [⟨2, bits 0.25, none, bits 1, none⟩, ⟨9, bits 0.5, some 0, bits 4, none⟩, ⟨3, bits 0.125, some 1, bits 2, none⟩],
      [9, 3, 2], [], [.home]⟩ ∧
    ({ journey with decode := false } : Case).run.selected = [2, 3, 9] := journey_run

/-- `Case.run` is the request of the theorems above. -/
theorem runs_are_requests (c : Case) : c.request AttachProof.published inOrder = c.outer.request ⟨false, false⟩ c.query c.posts := same_request c

/-- **The text and the order matter.** One edit of Phoenix's scorer, or `VMRanker` after the page decode, gives another selection. -/
theorem edits_and_order :
    (journey.with (AttachProof.published.swap "phoenixScore" AttachProof.Edited.ownId) inOrder).selected = [3, 2, 9] ∧
    (journey.with AttachProof.published [PageProof.decoder, Built.enc ⟨false, false⟩, PageProof.explorer]).selected = [2, 3, 9] := journey_changed

/-- **A tie.** The page puts 2 first. 9 has the same score and is earlier in memory, so 9 is selected first. -/
theorem equal_scores : tied.run = ⟨.returned, [⟨9, bits 0.5, some 1, bits 3, none⟩, ⟨2, bits 0.25, some 0, bits 3, none⟩, ⟨3, bits 0.125, none, bits 1, none⟩],
    [9, 2, 3], [], [.home]⟩ := tied_run

/-- **An exploration.** 3 is drawn first and takes the score of 2. With a page decode as well, the exploration does nothing. -/
theorem explored : drawn.run = ⟨.returned, [⟨2, bits 0.25, none, bits 2, bits 1⟩, ⟨9, bits 0.5, some 0, bits 1, none⟩, ⟨3, bits 0.125, some 1, bits 4, bits 0.5⟩],
      [3, 2, 9], [], [.home]⟩ ∧
    ({ drawn with decode := true } : Case).run = journey.run := drawn_run

/-- **A post for the carousel only can take the best score out of the page.** It is dealt the score and then not selected. -/
theorem carousel_only : ({ journey with only := (· == 9) } : Case).run.selected = [3, 2] ∧ ({ journey with only := (· == 9) } : Case).run.left = [9] := only_run

/-- **A post whose only source is the popular videos gets none of the 50 places, also with the carousel off.** With a second source it is selected first. -/
theorem only_popular_source :
    let popular : Bridge.Source Float := { served := TopKProof.popular }
    let own : Bridge.Source Float := { served := "ServedType::ForYouInNetwork" }
    ({ journey with sources := fun i => if i = 9 then [popular] else [] } : Case).run.selected = [3, 2] ∧
    ({ journey with sources := fun i => if i = 9 then [popular] else [] } : Case).run.left = [9] ∧
    ({ journey with sources := fun i => if i = 9 then [popular, own] else [] } : Case).run.selected = [9, 3, 2] := source_run

/-- **Other ends.** If Phoenix fails, the ranker is asked and decides. If Phoenix never answers, nothing is selected. A NaN in the ranking of Phoenix passes
all five scorers and stops the request in the selector. The library may also give any order there, so this is one of the ends that it allows. -/
theorem other_ends : ({ journey with first := { journey.first with phoenix := AttachProof.Examples.down, dns := [⟨9, 9, none, []⟩] } } : Case).run =
      ⟨.returned, [⟨2, none, none, bits 7, none⟩, ⟨9, none, none, bits 9, none⟩, ⟨3, none, none, bits 7, none⟩], [9, 2, 3], [], [.home, .ranker]⟩ ∧
    ({ journey with first := { journey.first with phoenix := .silent } } : Case).run = { how := .silent, asked := [.home] } ∧
    ({ journey with first := { journey.first with decoded := some [⟨2, 4, none, []⟩, ⟨9, 0/0, none, []⟩, ⟨3, 2, none, []⟩] } } : Case).run =
      { how := .panicked, asked := [.home] } ∧ broken.scored = [bits 2, bits 4, bits (0/0)] := ⟨failed_run.1, failed_run.2, nan_run⟩

/-- A run that is shown to return is a request that returns. -/
theorem returned {c : Case} {m : List Seen} {sel left : List Nat} {who : List AttachProof.Examples.Ask} (h : c.run = ⟨.returned, m, sel, left, who⟩) :
    ∃ v t, c.outer.request ⟨false, false⟩ c.query c.posts {} = .ok v t ∧ idsOf "selected" v = sel := by
  unfold Case.run Case.with at h
  rw [same_request] at h
  split at h
  · rename_i v t e; exact ⟨v, t, e, congrArg Shown.selected h⟩
  all_goals exact nomatch (congrArg Shown.how h)

/-- What `one_request` and `comes_back` ask of a request. -/
def Asked (c : Case) (k : Dials Float) (l : Later Float) (s : ColdProof.Switches Float) (kn : Knobs Float) : Prop :=
  Fits c.outer c.query k l [] (fun _ => 0) c.posts.length ∧ RankSetting c.outer.A c.query (c.posts.map Whole.full) s kn ∧
    assoc "EnableRanking" c.query.req.base.params = some (.bool true) ∧ (∀ w ∈ c.posts, w.post.marks.attached = none) ∧
    c.outer.A.Answers ∧ c.outer.A.core.Answers ∧ c.outer.page.Quiet ∧ ∀ n a b, c.outer.records n a b = some ()

/-- **The assumptions of `one_request` and `comes_back` hold for the request of `repost_selected_first` and for the one of `all_five_run`, and both return.** -/
theorem assumptions_hold :
    (Asked journey journeyDials journeyLater journeySwitches journeyKnobs ∧ ∃ v t, journey.outer.request ⟨false, false⟩ journey.query journey.posts {} = .ok v t ∧ idsOf "selected" v = [9, 3, 2]) ∧
    (Asked everyone everyoneDials everyoneLater everyoneSwitches everyoneKnobs ∧ ∃ v t, everyone.outer.request ⟨false, false⟩ everyone.query everyone.posts {} = .ok v t ∧ idsOf "selected" v = [9, 3, 2]) :=
  ⟨⟨⟨journey_fits, journey_ranks, rfl, journey_new, journey_answers⟩, returned journey_run.1⟩,
    ⟨everyone_fits, everyone_ranks, rfl, everyone_new, everyone_answers⟩, returned everyone_run.2.1⟩

/-- **The same requests through the parsed `execute_stages`.** One made-up source gives the posts, and all components but the five scorers and the selector are
off. These are the ids of the posts in the response, for `repost_selected_first`, `all_five_run` and `all_five_and_a_draw`. -/
theorem through_the_pipeline : through journey = some [9, 3, 2] ∧ through everyone = some [9, 3, 2] ∧ through unpicked = some [3, 2, 9] := through_run

/-- **The assumptions of `in_request` hold for the run in which all five are on, it finishes, and so do the conditions of its middle part.** Whatever query and list arrive at the scorers
in this run, they are the query and the posts of the case, and those meet the conditions. -/
theorem pipeline_assumptions_hold :
    (WiringProof.Conditioned (Examples.on everyone) (live everyone) (fetches everyone) (query everyone) (part everyone) ∧
      (∀ q, Examples.on everyone WiringProof.phoenix.selector q = true) ∧ (crew everyone).Sorts ∧
      ∃ v outs t, StageProof.run (RunnerProof.composed (WiringProof.phoenix.leaves (fun _ _ => true) (live everyone)) (WiringProof.phoenix.fetches (fetches everyone)) (crew everyone))
        StageProof.Src.executeStages [.self, .query everyone.query] [] = .ok (v, outs) t) ∧
    ∀ t q₂ kept, Arrives (Examples.on everyone) (live everyone) (fetches everyone) (query everyone) (part everyone) everyone.query [] t q₂ kept →
      kept = everyone.posts.map Whole.enc ∧ Fits everyone.outer q₂ everyoneDials everyoneLater [] (fun _ => 0) everyone.posts.length ∧
        RankSetting everyone.outer.A q₂ (everyone.posts.map Whole.full) everyoneSwitches everyoneKnobs ∧ assoc "EnableRanking" q₂.req.base.params = some (.bool true) ∧
        ∀ w ∈ everyone.posts, w.post.marks.attached = none := by
  refine ⟨⟨conditioned _, selector_on _, fun _ => RunnerComposition.sortKeys_sorts, through_ok _ through_run.2.1⟩, fun t q₂ kept a => ?_⟩
  obtain ⟨rfl, e⟩ := arrives _ a
  exact ⟨e, everyone_fits, everyone_ranks, rfl, everyone_new⟩
end
end FiveScorers
