import PhoenixSelectionProof.Places
import PhoenixSelectionProof.Tail

/-!
One finished run of the parsed `execute_stages`, from the hydrated posts to the response.

There is one premise about the run, `done`. `EarlySelectionProof.in_request` is applied to it once and gives one query, one list for each stage and one response. The theorems about the scorers and
the selection are inside it. The late theorem is then applied to the lists of that same run, not to the run again, because a second application would bring a second query and a second list of
kept posts that nothing ties to the first ones.
-/
namespace PhoenixSelectionProof
open Bridge (Val assoc)
open FiveProof (Whole Outer Components History Fits Passed Selected queryFields wanted whole chosen)
open AttachProof (RankSetting)
open EarlySelectionProof (Wrap Settled Typed Replies filterStage)
open PartitionFilterProof (Worlds partitionLeaves)
open LateSelectionProof
open WiringProof (Built Within phoenix)
variable {F : Type}

/-- **What the stages of one run handed on.** `C` are the components, `h` the history before the request and `t` the calls of the request. Each loop is a part of `t`, and starts with the list that the
stage before it left. -/
structure Steps (C : Components F) (on : Built → AttachProof.Query F → Bool) (G : StageProof.Fetches (AttachProof.Query F) (Val F) Built)
    (query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)) (part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F))
    (q₀ : AttachProof.Query F) (h t : History F) (q₂ : AttachProof.Query F) (hydrated kept removed scored : List (Val F)) (sel : List (Val F) × List (Val F))
    (post : List (Val F)) (gone : List (Val F) × List (Val F)) : Prop where
  /-- The query hydrators made `q₂`, and the sources and hydrators made `hydrated`. -/
  arrived : EarlySelectionProof.Hydrated on G query part q₀ h t q₂ hydrated
  early : Within h t ((phoenix.filters.filter (on · q₂)).foldlM (C.filterStep q₂ filterStage) (hydrated, [])) (kept, removed)
  scorers : Within h t ((phoenix.scorers.filter (on · q₂)).foldlM (C.scoreStep q₂) kept) scored
  selector : Within h t (C.selectorRun phoenix.selector q₂ scored) sel
  /-- The late hydrators, as they were at one moment of the request, wrote to the selected posts. -/
  hydrators : ∃ m, m <+: t ∧ post = Delivery.runHydrators ((phoenix.post.filter (on · q₂)).map fun k => (part (h ++ m) k).comp.toDelivery) q₂ sel.1
  late : Within h t ((phoenix.postFilters.filter (on · q₂)).foldlM (C.filterStep q₂ lateStage) (post, [])) gone

/-- The cut to 35, on values and on posts. -/
theorem both_front (R : Rules F) (fm : Bridge.FloatModel F) (hs : List (Late F)) : (both (R.after fm hs)).1.take 35 = (R.result fm hs).map Late.enc := by
  simp only [both, Rules.result, List.map_take]
theorem both_back (R : Rules F) (fm : Bridge.FloatModel F) (hs : List (Late F)) : (both (R.after fm hs)).1.drop 35 = ((R.after fm hs).1.drop 35).map Late.enc := by
  simp only [both, List.map_drop]

/-- **From the hydrated posts to the response, in one run.** `PhoenixSelection.request_to_response` explains the statement. -/
theorem in_request {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {wrap inner : Built → History F → Wrap} {w : Worlds F}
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
                nonSelected := sel.2 ++ ((R.after X.fm hs).1.drop 35).map Late.enc } := by
  obtain ⟨q₂, hydrated, kept, removed, scored, sel, arrived, early, scorers, select, inside, m, post, gone, filtered, retrieved, m1, wrote, late, e⟩ :=
    EarlySelectionProof.in_request (X := X) (b := b) (past := past) (wrap := wrap) (L := partitionLeaves inner w (lateLeaves X.fm P meters L)) o
      (PartitionFilterProof.leaves_thin X.fm inner w (lateLeaves X.fm P meters L)) selects sorts done
  refine ⟨q₂, hydrated, kept, removed, scored, sel, post, gone, retrieved, filtered, ⟨arrived, early, scorers, select, ⟨m, m1, wrote⟩, late⟩, e, ?_⟩
  intro ws₀ allow rootOnly k l ids carousel s kn sw posts typed oon S R ranking new
  obtain ⟨ws, left, settled, more⟩ := inside ws₀ allow rootOnly posts typed oon
  obtain ⟨first, second, third, final, order, pass, out, chose, eq, fi, fo, oi, oo⟩ := more k l ids carousel s kn sw S R ranking new
  have eq : sel = ((chosen whole (wanted q₂ k l ids) X.fm carousel order final).1.map Whole.enc, (chosen whole (wanted q₂ k l ids) X.fm carousel order final).2.map Whole.enc) := eq
  refine ⟨ws, first, second, third, final, order, left, settled, pass, out, chose, eq, ?_⟩
  intro hs noVideos tune cell pick T read asks picks rule
  subst rule
  have small : final.length < 2 ^ 64 := by
    have n := congrArg List.length pass.posts_stay.1
    simp only [List.length_map] at n
    have fewer := settled.fewer
    have size := S.size
    omega
  have one := stack_late X.fm wrap inner w P meters L
  have asked : ∀ k q, RunnerProof.Gives ((X.live b past (lateLeaves X.fm P meters (base X.fm wrap inner w L))).filterOn k q) (on k q) := by
    rw [← one]; exact o.filterOn
  have loop : Within h t ((phoenix.postFilters.filter (on · q₂)).foldlM ((X.live b past (lateLeaves X.fm P meters (base X.fm wrap inner w L))).filterStep q₂ lateStage) (post, [])) gone := by
    rw [← one]; exact late
  obtain ⟨places, turned⟩ := late_half (X := X) (b := b) (past := past) (M := base X.fm wrap inner w L) (part := part (h ++ m)) (carousel := carousel) asked (texts (h ++ m) q₂)
    chose.rivals small (by rw [wrote, eq]) loop read asks picks
  have front : gone.1.take 35 = ((rules P (queryFields q₂) (wanted q₂ k l ids) noVideos tune pick).result X.fm hs).map Late.enc := by
    rw [turned, both_front]
  have back : gone.1.drop 35 = (((rules P (queryFields q₂) (wanted q₂ k l ids) noVideos tune pick).after X.fm hs).1.drop 35).map Late.enc := by
    rw [turned, both_back]
  exact ⟨answered settled pass.posts_stay.1 chose.rivals fi fo oi oo places, turned, by rw [e, front, back]⟩
end PhoenixSelectionProof
