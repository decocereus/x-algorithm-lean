import FiveProof.World

/-! The five scorers in the parsed loop, and the parsed `Selector::run` on what they leave. -/
namespace FiveProof
open Bridge SelectorProof
open OutcomeProof (Fn M Past Built Ensures Returns)
open AttachProof (Services Scorer Entry Dials Reads PhoenixLeaves ImmersiveLeaves RankLeaves RankSetting Kept postsV stageV rounds)
open PageProof (asScore Clean scores)
variable {F : Type}

/-! ## The loop -/

/-- The three later scorers as entries of the loop, each with its switch. -/
def Outer.entries (X : Outer F) (b : Built) (on : Bool) (k : Dials F) (l : Later F) : List (Entry F) := [
  ⟨"VMRanker", [("client", OutcomeProof.client "dns"), ("xds_client", if b.xds then .some (OutcomeProof.client "xds") else .none),
    ("phoenix_dispatch", if b.phoenix then .some (OutcomeProof.client "phoenix") else .none), ("author_cold_start", ColdProof.scorer)], AttachProof.ranker X.A, on⟩,
  ⟨"PageDecodeRerankScorer", [], X.decoder, k.decode⟩, ⟨"PageRlExplorationScorer", [], X.explorer, l.explore⟩]

theorem page_on {X : Outer F} {q : AttachProof.Query F} {k : Dials F} {l : Later F} (r : Reads q.req.base.params k) (r' : Reads' q.req.base.params l) :
    X.decoder.enable [PageProof.decoder, q.enc] = pure (.bool k.decode) ∧ X.explorer.enable [PageProof.explorer, q.enc] = pure (.bool l.explore) := by
  constructor
  · funext h
    show asScore _ _ h = _
    unfold asScore
    simp only [List.map_cons, List.map_nil, query_enc q, PageProof.decodeEnable_run X.fm (asks r r')]; rfl
  · funext h
    show asScore _ _ h = _
    unfold asScore
    simp only [List.map_cons, List.map_nil, query_enc q, PageProof.exploreEnable_run X.fm (asks r r')]; rfl

/-- One turn of the loop for a scorer that may be off. -/
def turn (on : Bool) (e : Entry F) (q c : Val F) : M F (Val F) :=
  if on then e.scorer.run [e.value, q, c, stageV] >>= fun rs => e.scorer.updateAll [e.value, c, rs] else pure c

theorem rounds_cons (q : Val F) (e : Entry F) (es : List (Entry F)) (c : Val F) :
    rounds q ((e :: es).filter (·.on)) c = turn e.on e q c >>= rounds q (es.filter (·.on)) := by
  unfold turn
  cases h : e.on
  · simp [h]
  · simp only [List.filter_cons, h, ite_true, rounds, bind_assoc]

/-- `VMRanker` in the loop. `on` is the switch `EnableRanking`. -/
def ranked (A : Services F) (b : Built) (q : AttachProof.Query F) (on : Bool) (c : Val F) : M F (Val F) :=
  if on then AttachProof.rankRound A b q c else pure c

/-- **The parsed loop with all five scorers**: the first two, then each later one that is on, on what the one before it left. -/
theorem loop_five (X : Outer F) (b : Built) {q : AttachProof.Query F} {k : Dials F} {l : Later F} {on : Bool} (r : Reads q.req.base.params k)
    (r' : Reads' q.req.base.params l) (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (ws : List (Whole F)) :
    X.stage5 b q ws = (do
      let ps ← AttachProof.pairM X.A q k (ws.map Whole.full)
      let c ← ranked X.A b q on (postsV ps)
      let c ← turn k.decode ⟨"PageDecodeRerankScorer", [], X.decoder, k.decode⟩ q.enc c
      let c ← turn l.explore ⟨"PageRlExplorationScorer", [], X.explorer, l.explore⟩ q.enc c
      let _ ← AttachProof.Lib.len c []
      pure c) := by
  have e := AttachProof.pipeline_run X.A r (ws.map Whole.full) X.lastThree (X.entries b on k l) (by
    intro e he
    simp only [Outer.entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨rfl, OutcomeProof.enable_run X.A.out b q.full sw⟩
    · exact ⟨rfl, (page_on r r').1⟩
    · exact ⟨rfl, (page_on r r').2⟩)
  have v : ws.map Whole.enc = (ws.map Whole.full).map AttachProof.Post.enc := by rw [List.map_map]; rfl
  unfold Outer.stage5
  rw [v]
  refine e.trans ?_
  refine OutcomeProof.after _ fun ps => ?_
  unfold Outer.entries
  rw [rounds_cons, bind_assoc]
  refine OutcomeProof.after _ fun c => ?_
  rw [rounds_cons, bind_assoc]
  refine OutcomeProof.after _ fun c => ?_
  rw [rounds_cons, bind_assoc]
  refine OutcomeProof.after _ fun c => ?_
  rfl

/-- All five scorers as entries of the loop, in the order of the constructor, each with its switch. -/
def Outer.five (X : Outer F) (b : Built) (q : AttachProof.Query F) (k : Dials F) (l : Later F) (on : Bool) : List (Entry F) :=
  AttachProof.firstTwo X.A q k ++ X.entries b on k l

/-- **Which of the five run.** Each parsed `enable` gives the switch of its entry. The parsed loop is `run` and `update_all` of those that are on, in
this order, and nothing of the others. `run` calls `score`. -/
theorem five_turns (X : Outer F) (b : Built) {q : AttachProof.Query F} {k : Dials F} {l : Later F} {on : Bool} (r : Reads q.req.base.params k)
    (r' : Reads' q.req.base.params l) (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (ws : List (Whole F)) :
    (∀ e ∈ X.five b q k l on, e.scorer.enable [e.value, q.enc] = pure (.bool e.on)) ∧
    X.stage5 b q ws = (do
      let c ← rounds q.enc ((X.five b q k l on).filter (·.on)) (.list (ws.map Whole.enc))
      let _ ← AttachProof.Lib.len c []
      pure c) := by
  have known : ∀ e ∈ X.five b q k l on, e.Known (("PhoenixScorer", AttachProof.phoenix X.A) :: ("ImmersiveVideoScorer", AttachProof.immersive X.A) :: X.lastThree) q.enc := by
    intro e he
    simp only [Outer.five, AttachProof.firstTwo, Outer.entries, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, AttachProof.phoenix_on X.A _ q⟩
    · exact ⟨rfl, AttachProof.immersive_on X.A _ r⟩
    · exact ⟨rfl, OutcomeProof.enable_run X.A.out b q.full sw⟩
    · exact ⟨rfl, (page_on r r').1⟩
    · exact ⟨rfl, (page_on r r').2⟩
  exact ⟨fun e he => (known e he).2, AttachProof.loop_run X.A _ "PhoenixCandidatePipeline" (X.five b q k l on) q.enc (.list (ws.map Whole.enc)) known⟩

/-! ## The last two scorers in the loop -/

section
variable {X : Outer F} {q : AttachProof.Query F} {k : Dials F} {l : Later F} {ids : List Nat} {carousel : Whole F → F}

theorem turn_decode (S : Fits X q k l ids carousel n) (cs : List (Whole F)) (hn : cs.length = n) (t : Past F) :
    (¬ (Clean X.fm (scores (whole.views cs)) ∧ X.page.Quiet) ∧
      turn k.decode ⟨"PageDecodeRerankScorer", [], X.decoder, k.decode⟩ q.enc (.list (cs.map Whole.enc)) t = .panic t) ∨
    ∃ mid, turn k.decode ⟨"PageDecodeRerankScorer", [], X.decoder, k.decode⟩ q.enc (.list (cs.map Whole.enc)) t = .ok (.list (mid.map Whole.enc)) t ∧
      (if k.decode then whole.Same cs mid ∧ (whole.views mid).map (·.prob) = (whole.views cs).map (·.prob) ∧
        ∃ by_, PageProof.Dealt X.fm (whole.views cs) (whole.views mid) by_ (PageProof.decodeOrder by_ (PageProof.slots (whole.views cs))) else mid = cs) := by
  cases k.decode
  · exact .inr ⟨cs, rfl, rfl⟩
  · rcases decode_run whole (W := X.page) S.unstable S.float (blank_page S.blank) X.A.out (asks S.reads S.later) stageV cs (by rw [hn]; exact S.size) t with ⟨h, e⟩ | ⟨by_, mid, e, s, d, p⟩
    · exact .inl ⟨h, e⟩
    · exact .inr ⟨mid, e, s, p, by_, d⟩

theorem turn_explore (S : Fits X q k l ids carousel n) (cs : List (Whole F)) (hn : cs.length = n) (t : Past F) :
    (¬ (Clean X.fm (scores (whole.views cs)) ∧ X.page.Quiet) ∧
      turn l.explore ⟨"PageRlExplorationScorer", [], X.explorer, l.explore⟩ q.enc (.list (cs.map Whole.enc)) t = .panic t) ∨
    ∃ out, turn l.explore ⟨"PageRlExplorationScorer", [], X.explorer, l.explore⟩ q.enc (.list (cs.map Whole.enc)) t = .ok (.list (out.map Whole.enc)) t ∧
      (if l.explore then whole.Same cs out ∧
        ∃ by_, PageProof.Dealt X.fm (whole.views cs) (whole.views out) by_ (X.page.exploredOrder (knobs q k l) (whole.views cs) by_) ∧
          (whole.views out).map (·.prob) = X.page.exploredProbs (knobs q k l) (whole.views cs) by_ else out = cs) := by
  cases l.explore
  · exact .inr ⟨cs, rfl, rfl⟩
  · rcases explore_run whole (W := X.page) S.unstable S.nth S.float (blank_page S.blank) X.A.out (asks S.reads S.later) stageV cs (by rw [hn]; exact S.fuel)
      (by rw [hn]; exact S.size) t with ⟨h, e⟩ | ⟨by_, mid, e, s, d, p⟩
    · exact .inl ⟨h, e⟩
    · exact .inr ⟨mid, e, s, by_, d, p⟩

/-! ## `Selector::run` -/

/-- The calls of `Selector::run` around `select` that can panic. -/
def Outer.records (X : Outer F) (n a b : Nat) : Option Unit := do
  let st ← X.probes.before selectorStage
  X.probes.after X.fm selectorStage st n a b

theorem copies_length (V : Lens F C) (q : TopKProof.Request F) (fm : FloatModel F) (score : C → F) (left : List C) :
    (copies V q fm score left).length ≤ q.video_carousel_extra_candidates := by
  unfold copies; split
  · simp only [List.length_map, List.length_take]; omega
  · simp

/-- **The parsed `Selector::run` and `select` on whole posts.** It panics only if a rival has a NaN score or a statistic does. Otherwise it takes
the rivals in some order, which is that of the scores if no rival has a NaN. -/
theorem selector_run (S : Fits X q k l ids carousel n) (cs : List (Whole F)) (hn : cs.length = n) (t : Past F) :
    ∃ order, order.Perm (rivals whole (wanted q k l ids) cs) ∧
      ((∀ c ∈ rivals whole (wanted q k l ids) cs, X.fm.nan (TopKProof.scoreOf X.fm (whole.post c)) = false) → order = byScore whole X.fm (wanted q k l ids) cs) ∧
      let r := chosen whole (wanted q k l ids) X.fm carousel order cs
      ((∃ c ∈ rivals whole (wanted q k l ids) cs, X.fm.nan (TopKProof.scoreOf X.fm (whole.post c)) = true) ∨ X.records cs.length r.1.length r.2.length = none) ∧
          X.selectorRun [me, q.enc, .list (cs.map Whole.enc), ctorV selectorStage] t = .panic t ∨
        X.records cs.length r.1.length r.2.length = some () ∧
          X.selectorRun [me, q.enc, .list (cs.map Whole.enc), ctorV selectorStage] t = .ok (resultOf whole r) t := by
  have W := wants S.reads S.later S.seen
  have sc := lens_scored whole X.top.sel rfl
  have small : (rivals whole (wanted q k l ids) cs).length < X.top.sel.fuel :=
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [hn]; exact S.fuel)
  have go : ∀ order : List (Whole F), (∀ s, X.top.sel.sort [.val me, .val (.list ((rivals whole (wanted q k l ids) cs).map whole.enc))] s = .ok (.list (order.map whole.enc)) s) →
      let r := chosen whole (wanted q k l ids) X.fm carousel order cs
      X.records cs.length r.1.length r.2.length = none ∧ X.selectorRun [me, q.enc, .list (cs.map Whole.enc), ctorV selectorStage] t = .panic t ∨
        X.records cs.length r.1.length r.2.length = some () ∧ X.selectorRun [me, q.enc, .list (cs.map Whole.enc), ctorV selectorStage] t = .ok (resultOf whole r) t := by
    intro order hs r
    have sel : ∀ s, X.top.select [.val me, .val (.struct "ScoredPostsQuery" (queryFields q)), .val (.list (cs.map Whole.enc))] s = .ok (resultOf whole r) s :=
      fun s => select_sorted whole W S.carousel S.total S.stable cs order s hs
    have le : r.1.length ≤ 50 + l.extra := by
      show (order.take TopKProof.limit ++ _).length ≤ _
      rw [List.length_append, List.length_take]
      have := copies_length whole (wanted q k l ids) X.fm carousel (rest whole (wanted q k l ids) order cs)
      have : (wanted q k l ids).video_carousel_extra_candidates = l.extra := rfl
      simp only [TopKProof.limit]; omega
    have run := TopKProof.run_eq X.probes X.fm selectorStage X.top.select (queryFields q) (cs.map Whole.enc) (r.1.map whole.enc) (r.2.map whole.enc) []
      (by rw [List.length_map]; exact S.count _ le) sel
    simp only [List.length_map] at run
    have step : X.selectorRun [me, q.enc, .list (cs.map Whole.enc), ctorV selectorStage] t =
      match orPanic ((X.records cs.length r.1.length r.2.length).map fun _ => TopKProof.resultV (r.1.map whole.enc) (r.2.map whole.enc)) ([] : Env F) with
      | .ok v _ => .ok v t
      | .panic => .panic t
      | .stuck w => .stuck w
      | _ => .stuck "control flow" := by
      show asScore _ _ t = _
      unfold asScore
      simp only [List.map_cons, List.map_nil]
      rw [show q.enc = .struct "ScoredPostsQuery" (queryFields q) from rfl, run]; rfl
    cases e : X.records cs.length r.1.length r.2.length with
    | none => rw [e] at step; exact .inl ⟨rfl, step⟩
    | some u => rw [e] at step; exact .inr ⟨rfl, step⟩
  by_cases nn : ∀ c ∈ rivals whole (wanted q k l ids) cs, X.fm.nan (TopKProof.scoreOf X.fm (whole.post c)) = false
  · refine ⟨byScore whole X.fm (wanted q k l ids) cs, List.mergeSort_perm _ _, fun _ => rfl, ?_⟩
    rcases go _ fun s => (SelectorOrder.sort_source s S.float S.stable S.unstable sc _ nn small).1 with ⟨a, b⟩ | x
    · exact .inl ⟨.inr a, b⟩
    · exact .inr x
  · have nan : ∃ c ∈ rivals whole (wanted q k l ids) cs, X.fm.nan (TopKProof.scoreOf X.fm (whole.post c)) = true := by
      refine Classical.byContradiction fun h => nn fun c m => ?_
      cases e : X.fm.nan (TopKProof.scoreOf X.fm (whole.post c)) with
      | false => rfl
      | true => exact absurd ⟨c, m, e⟩ h
    rcases SelectorOrder.nan_keeps [] S.stable sc (rivals whole (wanted q k l ids) cs) nan with e | ⟨order, p, e⟩
    · refine ⟨_, .refl _, fun h => absurd h nn, .inl ⟨.inl nan, ?_⟩⟩
      have run := TopKProof.run_panic X.probes X.fm selectorStage X.top.select (queryFields q) (cs.map Whole.enc) []
        fun s => select_panic whole W cs s (TopKProof.sort_env X.top.sel _ [] .none e)
      show asScore _ _ t = _
      unfold asScore
      simp only [List.map_cons, List.map_nil]
      rw [show q.enc = .struct "ScoredPostsQuery" (queryFields q) from rfl, run]
    · refine ⟨order, p, fun h => absurd h nn, ?_⟩
      rcases go order (TopKProof.sort_env X.top.sel _ [] (.some _) e) with ⟨a, b⟩ | x
      · exact .inl ⟨.inr a, b⟩
      · exact .inr x
end
end FiveProof
