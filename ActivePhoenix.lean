import ActivePhoenixProof.Asked
import ActivePhoenixProof.Controls
import ActivePhoenixProof.Met
import ActivePhoenixProof.Run

/-!
# A request that Phoenix and the ranker score, in one run

`PhoenixSelection.request_to_response` is about one finished run of the parsed `execute_stages`, from the hydrated posts to the response. Its two made-up requests have all five scorers off, and their
posts come with scores. So they do not show that its conditions can hold while something is scored. Here they do.

* `scorers_are_on`: the parsed `enable` of `PhoenixScorer` and of `VMRanker` says yes to this query, and that of the other three says no.
* `scored_in_one_run`: **seven posts without a score, two scorers, and a response of two posts, in another order than they came in.** One run gives the calls to both
  scorers, the posts before and after each, and the response.
* `one_input_changed`: another prediction, another row of the ranker, no answer of the ranker, or `EnableRanking` off, and the response has other posts or another order.
* `services_asked`: the parsed scorer stage asks Phoenix once and the ranker once.
* `conditions_hold`, `this_request`: every condition of `request_to_response` holds for these requests, and its conclusion is about the run that is shown.

**What is supplied:** the posts, what Phoenix predicts, the rows of the ranker, the value model, the verdict of the visibility service, and the answers of 19 early filters. So the scores of 3, 4 and 2
are numbers of the request, the score of 1 is its prediction, and the visibility filter removes 4 because the request says `Drop`. The reply of the ranker has no row for 1. That is artificial, because
the published ranker gives a row for each post that it gets. The cold start of authors is off, and upstream's published value is on.

**What is computed:** which prediction and which row each post gets, what is written to it and when, what the three other early filters and the late filters remove, the order, and the response. The ids
that `active` gives are the same with the lowest score first, so that request alone does not test the direction of the sort. The rest is in `notes/ActivePhoenix.md`.

Nothing here says that a request on X looks like this, or what the real services answer.

The texts are those of xai-org/x-algorithm (Apache-2.0) at 706805eb64838b32149655d53aad106794f71122. This file and its folder add none.
-/
namespace ActivePhoenix
open ActivePhoenixProof.Examples
open FiveProof (Whole Passed Selected)
open EarlySelectionProof (Settled)
open LateSelectionProof (Late)
open PhoenixSelectionProof (Steps Answered)
open WiringProof (phoenix)

/-! ## 1. One run -/

/-- **Two of the five scorers are on**, and three of the five late filters. This is what their parsed `enable` says to the query of `active`. The five are those of the parsed constructor, in its order. -/
theorem scorers_are_on : (phoenix.scorers.filter (on active · active.query)).map (·.type) = ["PhoenixScorer", "VMRanker"] ∧
    (phoenix.postFilters.filter (on active · active.query)).map (·.type) = ["VFFilter", "AncillaryVFFilter", "DedupConversationFilter"] ∧
    phoenix.scorers.map (·.type) = ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"] := active_on

/-- **Seven posts arrive, and none has a score.** 2 and 30 repost one post, 1 is there twice, 5 is a repost from outside the network, 3 is a reply to 1, and the visibility service drops 4. -/
theorem seven_unscored_posts : active.rows.map Row.id = [2, 1, 30, 1, 5, 3, 4] ∧
    ∀ w ∈ active.rows.map Row.whole, w.post.score = none ∧ w.post.weighted = none ∧ w.post.marks.scores.videoOpen = none ∧ w.post.marks.request = none := ⟨by decide, unscored active⟩

/-- **What one run of the parsed `execute_stages` shows.** `report active` runs it once. `calls` are the calls to `run` and `update_all` of a scorer and to the selector in the history of that run,
in their order, and `response` and `removed` are from the value that it returned.
1. `PhoenixScorer` runs on 2, 1, 3, 4, which have neither a prediction nor a score. The early filters removed the second 1, then 5 and 30. All four results are `Ok`.
2. `VMRanker` runs on the same posts, which now have the predictions of request 77. **2 has the prediction for 900, the post that it reposts.** All four results are `Ok`.
3. The selector gets them **with scores**: 3, 4 and 2 have those of their rows, and 1, for which the ranker has no row, has its local score.
4. By score the order is 3, 4, 2, 1. The visibility filter removes 4, and the conversation filter removes 1, because 3 is in its conversation and has the better score.

**The response is 3, 2.** With both scorers off it is 2, 1 (`one_input_changed`). -/
theorem scored_in_one_run : report active = some {
    calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)]) ++
      choice (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.875), (4, 0.5, 0.75)])
    response := scores [(3, 0.0625, 0.875), (2, 0.125, 0.5)]
    removed := [1, 5, 30, 4, 1] } := active_report

/-- **The scorer stage asks Phoenix once and the ranker once.** This runs the parsed loop over the five scorers alone, on the four posts that are left, because the history of a whole run does not keep the
calls that a scorer makes. It gives the posts that the selector got in `scored_in_one_run`. With `EnableRanking` off the ranker is not asked, and with Phoenix off too nobody is. -/
theorem services_asked : active.asked = some (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.875), (4, 0.5, 0.75)], [.home, .ranker]) ∧
    rankingOff.asked = some (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)], [.home]) ∧ bothOff.asked = some (bare [2, 1, 3, 4], []) := active_asked

/-! ## 2. One input changed -/

/-- **The answers of both services reach the response.** Each line is a run of the whole parsed pipeline: the ids of the response, and the removed ones. The posts and the filters are the same each time.
1. The request.
2. Phoenix predicts 0.9375 for 1 instead of 0.25. 1 has no row, so its local score goes up, and it is first. Now 3 is the worse one of the conversation.
3. The ranker gives 3 the score 0.125 instead of 0.875.
4. The ranker does not answer, and the local scores decide.
5. `EnableRanking` is off, and no post has a score.
6. No scorer is on. -/
theorem one_input_changed : through active = some ([3, 2], [1, 5, 30, 4, 1]) ∧ through predictedMore = some ([1, 2], [1, 5, 30, 4, 3]) ∧
    through rankedLess = some ([2, 1], [1, 5, 30, 4, 3]) ∧ through rankerDown = some ([1, 2], [1, 5, 30, 4, 3]) ∧
    through rankingOff = some ([2, 1], [1, 5, 30, 4, 3]) ∧ through bothOff = some ([2, 1], [1, 5, 30, 4, 3]) := by
  unfold through
  rw [active_report, more_report, less_report, down_report, off_report, quiet_report]
  decide +kernel

/-- **What changes inside, for the two services.** With the other prediction Phoenix is called with the same posts, and `VMRanker` gets another number for 1 and gives another score to 1 alone. With the
other row `VMRanker` gets the same posts, and the score of 3 alone is another one. -/
theorem changed_inside : (report predictedMore = some {
      calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.9375), (3, 0.0625), (4, 0.5)]) ++
        choice (scores [(2, 0.125, 0.5), (1, 0.9375, 0.9375), (3, 0.0625, 0.875), (4, 0.5, 0.75)])
      response := scores [(1, 0.9375, 0.9375), (2, 0.125, 0.5)]
      removed := [1, 5, 30, 4, 3] }) ∧
    report rankedLess = some {
      calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)]) ++
        choice (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.125), (4, 0.5, 0.75)])
      response := scores [(2, 0.125, 0.5), (1, 0.25, 0.25)]
      removed := [1, 5, 30, 4, 3] } := ⟨more_report, less_report⟩
/-- **A scorer that is off is not called.** With `EnableRanking` off there are the calls to `PhoenixScorer` and no score. With both off the only call is the one to the selector. -/
theorem off_is_not_called : (report rankingOff = some {
      calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ choice (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)])
      response := predictions [(2, 0.125), (1, 0.25)]
      removed := [1, 5, 30, 4, 3] }) ∧
    report bothOff = some { calls := choice (bare [2, 1, 3, 4]), response := bare [2, 1], removed := [1, 5, 30, 4, 3] } := ⟨off_report, quiet_report⟩

/-! ## 3. The theorem about this run -/

/-- **The conditions of `PhoenixSelection.request_to_response` hold with scorers on**, for each request of this shape whose run finishes. `run` says what the run showed, and the conclusion is about
the same run: `ran_ c` gave `v` with the history `t`, and the calls of the report are those in `t`. In that run
* `Steps` has the list of each stage,
* `kept` are posts `ws`, some of those that arrived, with no id and no original twice (`Settled`),
* `scored` are `final`, and `Passed` says how each scorer made them of `ws`. `c.rankerOn` is what `EnableRanking` is,
* `Selected` and `Answered` say what `request_to_response` says about the places and the response,
* **the posts of `R.result` are those that the run returned**, with their predictions and scores, and so are the ids in their order.

`room` is there because the loops of the example have room for fewer than 999 posts. No other assumption is made, and none about a score, an order or a filter. But the requests supply such things: `c` has
the rows of the ranker and the visibility verdicts, and `world` has the answers of 19 early filters. -/
theorem conditions_hold (c : Case) (room : c.rows.length < 999) {r : Report} (run : report c = some r) :
    ∃ v outs t, ran_ c = .ok (v, outs) t ∧ turns t = r.calls ∧
      ∃ (hydrated kept removed scored : List (Bridge.Val Float)) (sel : List (Bridge.Val Float) × List (Bridge.Val Float)) (post : List (Bridge.Val Float))
          (gone : List (Bridge.Val Float) × List (Bridge.Val Float)),
        Steps (live c) (on c) (fetches c) (query c) (part c) c.query [] t c.query hydrated kept removed scored sel post gone ∧
        ∃ (ws : List (Whole Float)) (first second : List (AttachProof.Post Float)) (third final order : List (Whole Float)) (hs : List (Late Float)),
          hydrated = (c.rows.map Row.whole).map Whole.enc ∧ kept = ws.map Whole.enc ∧ scored = final.map Whole.enc ∧
          Settled (c.rows.map Row.whole) ws ∧ Passed c.outer c.query (dials c) (later c) (switches c) c.rankerOn ws first second third final ∧
          Selected c.outer c.rules.request final order ∧ Answered c.outer.fm c.rules (fun _ => 0) (c.rows.map Row.whole) ws final order hs ∧
          (c.rules.result c.outer.fm hs).map (fun p => see p.enc) = r.response ∧ (c.rules.result c.outer.fm hs).map Late.id = r.ids.1 := holds c room run

/-- **The theorem is not empty while something is scored.** For `active` there is one finished run whose history has the calls to both scorers, and whose response is 3, 2 with the scores that `VMRanker` wrote.
For that run `Passed` holds with `EnableRanking` on, and so do `Settled`, `Selected` and `Answered`. -/
theorem this_request : ∃ v outs t, ran_ active = .ok (v, outs) t ∧
    turns t = turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)]) ++
      choice (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.875), (4, 0.5, 0.75)]) ∧
    ∃ (ws : List (Whole Float)) (first second : List (AttachProof.Post Float)) (third final order : List (Whole Float)) (hs : List (Late Float)),
      Settled (active.rows.map Row.whole) ws ∧ Passed active.outer active.query (dials active) (later active) (switches active) true ws first second third final ∧
      Selected active.outer active.rules.request final order ∧ Answered active.outer.fm active.rules (fun _ => 0) (active.rows.map Row.whole) ws final order hs ∧
      (active.rules.result active.outer.fm hs).map (fun p => see p.enc) = scores [(3, 0.0625, 0.875), (2, 0.125, 0.5)] ∧
      (active.rules.result active.outer.fm hs).map Late.id = [3, 2] := by
  obtain ⟨v, outs, t, done, calls, _, _, _, _, _, _, _, -, ws, first, second, third, final, order, hs, -, -, -, settled, passed, selected, answered, posts, ids⟩ :=
    holds active (by decide) active_report
  exact ⟨v, outs, t, done, calls, ws, first, second, third, final, order, hs, settled, passed, selected, answered, posts, ids⟩
end ActivePhoenix
