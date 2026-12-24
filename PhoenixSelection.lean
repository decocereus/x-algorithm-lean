import PhoenixSelectionProof.Copies
import PhoenixSelectionProof.Counts
import PhoenixSelectionProof.Fifty
import PhoenixSelectionProof.Met

/-!
# From the hydrated posts to the Phoenix result, in one run

`EarlySelection` and `PartitionFilters` follow the posts from the hydrators to the selection. `LateSelection` follows them from there to the result of 35 posts, but it starts with a list that it takes
as given, and needs different ids as an assumption for some of what it says. Here both are about **one finished run** of the parsed `execute_stages`, with one set of components, one query and
one list for each stage. What the first half proves is what the second half needed.

* `filters_apart`, `one_set_of_components`: the parsed constructor lists 22 filters before the scorers and five after the selection. No two have one name, so the tables that answer for them by type name
  can be used together.
* `request_to_response`: **from the hydrated posts through 22 filters, those of the five scorers that are on, the 50 places, the late hydrators, five filters and the cut to 35.**
* `conditions_hold`: its conditions can all hold.
* `fifty_one_posts`: 51 different posts, 50 places, 19 late removals, 31 posts in the response. `copies_stay_out`: a request with copies.

What is given and what is not. The posts that the hydrators left are given, in the encoding of `FiveProof.Whole`. So are the answers of all services, and the decisions of each `enable`
as one function `on`. That `kept`, the scored posts and the selection have this encoding, that no id and no original is there twice, and that one query reaches all stages are conclusions.

The examples are made up, and **all five scorers are off in them**. The posts come with their scores, the answers to the early filters are written down, and so is what the visibility service says.
So they show that the conditions can hold without scoring, and nothing about active scoring or about reach on X. Nothing here says that a request reaches this state on X, or how often posts are removed. `notes/PhoenixSelection.md` has the limits.

The texts are those of xai-org/x-algorithm (Apache-2.0) at 706805eb64838b32149655d53aad106794f71122. This file and its folder add none.
-/
namespace PhoenixSelection
open PhoenixSelectionProof
open Bridge (Val FloatModel assoc)
open FiveProof (Whole Outer Components History Fits Passed Selected queryFields wanted whole chosen)
open AttachProof (RankSetting)
open EarlySelectionProof (Wrap Settled Typed Replies)
open PartitionFilterProof (Worlds)
open LateSelectionProof (Late Picker Meters Published Asks Picks rules both)
open WiringProof (Built phoenix)
variable {F : Type}

/-! ## 1. One set of components -/

/-- **27 filters with 27 names**, read from the parsed constructor in its order. `VideoFilter` is one of the first 22. `AncestorVideoFilter` and `VideoCarouselFilter` are two of the last five. -/
theorem filters_apart : phoenix.filters.map (·.type) = earlyNames ∧ phoenix.postFilters.map (·.type) = lateNames ∧ earlyNames.length = 22 ∧ lateNames.length = 5 ∧
    (earlyNames ++ lateNames).Nodup := ⟨names_listed.1, names_listed.2, rfl, rfl, names_apart.1⟩
/-- **The tables do not get in each other's way.** `stack` has the late table innermost and `lateLeaves` of `base` has it outermost, and these are the same components. This is an equation, so a
theorem about one is about the other, in the same run. -/
theorem one_set_of_components (fm : FloatModel F) (wrap inner : Built → History F → Wrap) (w : Worlds F) (P : Picker F) (meters : History F → Meters F) (L : Components F) :
    stack fm wrap inner w P meters L = LateSelectionProof.lateLeaves fm P meters (base fm wrap inner w L) := stack_late fm wrap inner w P meters L

/-! ## 2. One request -/

/-- **From the hydrated posts to the response.** `done` is a finished run of the parsed `execute_stages` with the components that the parsed constructor lists. It is the only run in the statement.

The components. `Outer.live` answers for the five scorers and the selector with their parsed texts, and `stack` for the 27 filters. For 19 of these that is a reading of the flow of posts, in which
`w` gives all other answers. `L` has every other component and is arbitrary. `on` says which components are on, and `o` that each `enable` answers so. For the scorers, for three early filters and for
the late ones `enable` is their parsed text. `texts` lets a late hydrator write only where its text writes.

The lists. `Steps` has the query `q₂` and what each stage handed to the next: `hydrated`, `kept` and `removed`, `scored`, `sel`, `post` and `gone`. All are from the run.

The conclusion. If `hydrated` are well-formed posts `ws₀`, copies allowed, and the switches are in `q₂` with their types, then there are posts `ws`, `final` and `order` such that
* `kept` are `ws`, which are some of `ws₀` in their order, equal to them except in `retrieval_sources`, with no id and no original twice (`Settled`),
* the scorers made `final` of them (`Passed`), and `select` ordered these, by score if none is NaN, and took the first 50 (`Selected`).
If the selected posts have fields of the declared types after the late hydrators, `hs`, then the response has the posts `R.result` and `Answered` says about them: no refill, no id, original or
conversation twice, and each has one of the first 50 places and comes from `ws₀` by way of `ws`. What has a later place does not come back. An id or an
original of which the early filters kept no post is not there either. That of a removed copy can be, by the copy that they kept.

`retrieved` and `filtered` are other fields of the response. The statement says nothing about them. Nor does it say that the calls of one stage come after those of the stage before it. -/
theorem request_to_response {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {wrap inner : Built → History F → Wrap} {w : Worlds F}
    {P : Picker F} {meters : History F → Meters F} {L : Components F}
    {on : Built → AttachProof.Query F → Bool} {G : StageProof.Fetches (AttachProof.Query F) (Val F) Built}
    {query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)} {part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F)}
    {sched : History F → HydrationProof.Sched (AttachProof.Query F) (Val F)} {dropped : History F → Bool} {flag : String → AttachProof.Query F → Bool}
    {q₀ : AttachProof.Query F} {h t : History F} {v : StageProof.Val (AttachProof.Query F) (Val F) Built} {outs : List (StageProof.Val (AttachProof.Query F) (Val F) Built)}
    (o : WiringProof.Conditioned on (X.live b past (stack X.fm wrap inner w P meters L)) G query part) (selects : ∀ q, on phoenix.selector q = true)
    (sorts : (phoenix.crew query part sched dropped).Sorts) (texts : ∀ h q, Published (on · q) (part h))
    (done : StageProof.run (RunnerProof.composed (phoenix.leaves flag (X.live b past (stack X.fm wrap inner w P meters L))) (phoenix.fetches G) (phoenix.crew query part sched dropped))
      StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t) :
    ∃ q₂ hydrated kept removed scored sel post gone retrieved filtered,
      Steps (X.live b past (stack X.fm wrap inner w P meters L)) on G query part q₀ h t q₂ hydrated kept removed scored sel post gone ∧
      v = StageProof.ResponseV { query := q₂, retrieved, filtered, selected := gone.1.take 35, nonSelected := sel.2 ++ gone.1.drop 35 } ∧
      ∀ (ws₀ : List (Whole F)) (allow rootOnly : Bool) k l ids carousel s kn sw, hydrated = ws₀.map Whole.enc → (∀ w ∈ ws₀, Typed w) → Replies q₂.req.base.params allow rootOnly →
        Fits X q₂ k l ids carousel ws₀.length → RankSetting X.A q₂ (ws₀.map Whole.full) s kn → assoc "EnableRanking" q₂.req.base.params = some (.bool sw) →
        (∀ w ∈ ws₀, w.post.marks.attached = none) →
        ∃ ws first second third final order, kept = ws.map Whole.enc ∧ Settled ws₀ ws ∧ Passed X q₂ k l s sw ws first second third final ∧ scored = final.map Whole.enc ∧
          Selected X (wanted q₂ k l ids) final order ∧
          sel = ((chosen whole (wanted q₂ k l ids) X.fm carousel order final).1.map Whole.enc, (chosen whole (wanted q₂ k l ids) X.fm carousel order final).2.map Whole.enc) ∧
          ∀ (hs : List (Late F)) noVideos tune cell pick R, post = hs.map Late.enc → Asks (queryFields q₂) q₂.req.base.params (wanted q₂ k l ids) noVideos tune cell →
            Picks P (queryFields q₂) tune pick → R = rules P (queryFields q₂) (wanted q₂ k l ids) noVideos tune pick →
            Answered X.fm R carousel ws₀ ws final order hs ∧ gone = both (R.after X.fm hs) ∧
              v = StageProof.ResponseV {
                query := q₂, retrieved, filtered, selected := (R.result X.fm hs).map Late.enc,
                nonSelected := sel.2 ++ ((R.after X.fm hs).1.drop 35).map Late.enc } := PhoenixSelectionProof.in_request o selects sorts texts done

/-! ## 3. Made-up requests

In both, all five scorers are off, the answers to the early filters are supplied, and visibility is simulated. They are no examples of active scoring or of live reach. -/
section
open PhoenixSelectionProof.Examples
open LateSelectionProof.Examples (upTo hidden)

/-- **The conditions can all hold.** For each made-up request of this shape whose run finishes, every condition of `request_to_response` holds, with posts `hs` and late rules `c.rules`. So its
conclusion does, and the ids of `R.result` are those that the run gave. `fifty_one_posts` and `copies_stay_out` finish. -/
theorem conditions_hold (c : Case) (room : c.rows.length < 999) {r : List Nat × List Nat} (run : through c = some r) :
    ∃ (ws final order : List (Whole Float)) (hs : List (Late Float)), Settled (c.rows.map Row.whole) ws ∧ Selected c.outer c.rules.request final order ∧
      Answered c.outer.fm c.rules (fun _ => 0) (c.rows.map Row.whole) ws final order hs ∧ (c.rules.result c.outer.fm hs).map Late.id = r.1 := holds c room run

/-- **51 different posts, and an empty place stays empty.** All 51 have their own id and original. The 22 early filters are on and keep all of them. `select` has 50 places, and 51 has the lowest score.
The visibility filter removes 19 of the 50. **The response has 31 posts.** 51 is neither in it nor among the removed ones, though there was room for four more. The posts, the scores, the 19 answers of the
visibility service and those that the early filters got are made up. -/
theorem fifty_one_posts : through distinct = some (upTo 1 50 hidden, hidden) ∧ distinct.rows.length = 51 ∧ (distinct.rows.map Row.id).Nodup ∧
    (distinct.rows.map fun r => r.repost.getD r.id).Nodup ∧ hidden.length = 19 ∧ (upTo 1 50 hidden).length = 31 ∧ 51 ∈ distinct.rows.map Row.id ∧ 51 ∉ upTo 1 50 hidden ∧ 51 ∉ hidden :=
  ⟨distinct_through, distinct_counts⟩
/-- **A second repost of one post does not come back.** Seven posts, of which two have one id and two repost one post. 30 has the best score of all, but 2 reposts the same post and is earlier in
memory, so `RetweetDeduplicationFilter` removes 30. The early filters also remove the second 1, then 5, a repost from outside the network, and 6, whose author is muted. The visibility filter removes 4. **1 and
2 are left**, and the 33 other places stay empty. -/
theorem copies_stay_out : through copies = some ([1, 2], [1, 5, 30, 6, 4]) ∧ copies.rows.length = 7 ∧ ¬(copies.rows.map Row.id).Nodup ∧
    ¬(copies.rows.map fun r => r.repost.getD r.id).Nodup := ⟨copies_through, copies_counts⟩
/-- **The theorem on these two runs**: posts and an order as it says, with the ids that the kernel computed. -/
theorem both_requests : ∀ c ∈ [distinct, copies], ∃ (r : List Nat × List Nat) (ws final order : List (Whole Float)) (hs : List (Late Float)), through c = some r ∧
    Settled (c.rows.map Row.whole) ws ∧ Selected c.outer c.rules.request final order ∧ Answered c.outer.fm c.rules (fun _ => 0) (c.rows.map Row.whole) ws final order hs ∧
    (c.rules.result c.outer.fm hs).map Late.id = r.1 := by
  intro c m
  rcases List.mem_cons.mp m with e | m
  · subst e
    obtain ⟨ws, final, order, hs, all⟩ := holds distinct small.2 distinct_through
    exact ⟨_, ws, final, order, hs, distinct_through, all⟩
  · have e := List.mem_singleton.mp m
    subst e
    obtain ⟨ws, final, order, hs, all⟩ := holds copies small.1 copies_through
    exact ⟨_, ws, final, order, hs, copies_through, all⟩
end
end PhoenixSelection
