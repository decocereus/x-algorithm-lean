import FiveProof.Lens

/-! The parsed `score` of the last two scorers, on any type of post. The proofs are those of `PageProof/Score.lean`, with `Lens` for its posts. -/
namespace FiveProof
open Bridge SelectorProof PageProof
variable {F C : Type}
set_option linter.unusedSimpArgs false

theorem decode_score (V : Lens F C) {W : World F} (hU : UnstableSort W.unstable) (H : FloatLaws W.fm)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (cs : List C) (hl : cs.length < 2 ^ 64) (s : Env F) :
    DecodeResult W (V.views cs) s (W.decodeScore [.val decoder, .val (queryV fs), .val (.list (cs.map V.enc))] s) := by
  have dr := decoded_run hU H (scores (V.views cs)) (slots (V.views cs)) (by simp [scores, slots])
  simp only [Decoded, scoresV, slotsV] at dr
  simp [World.decodeScore, World.decodeScoreWith, show W.decodedWith Src.decodedOnTop = W.decoded from rfl, Src.decodeScore.norm_eq, Src.decodeScore.tree, rust, decoder, queryV, -List.map_map]
  rw [mapF_eq _ V.enc V.score oflt _ _ (by intro c _; simp [rust, Lens.score])]
  simp [rust, -List.map_map]
  rw [mapF_eq _ V.enc V.slot (optV u32) _ _ (by intro c _; simp [rust, Lens.slot])]
  simp [rust, -List.map_map]
  rw [V.scores_eq cs, V.slots_eq cs]
  have cl : (scores (V.views cs)).length = cs.length := by simp [scores]
  have sl : (slots (V.views cs)).length = cs.length := by simp [slots]
  have r1 : ∀ m s, W.recordRerank [.val (.str m), .val (.struct "ScoredPostsQuery" fs), .val (.int .lit 1)] s =
      orPanic ((W.note m "request" (if k.cached then "cached" else "fresh") (.int .u64 1)).map fun _ => .unit) s :=
    fun m s => recordRerank_run W m a .lit 1 rfl s
  have r2 : ∀ m (n : Nat) s, W.recordRerank [.val (.str m), .val (.struct "ScoredPostsQuery" fs), .val (.int .u64 n)] s =
      orPanic ((W.note m "request" (if k.cached then "cached" else "fresh") (.int .u64 n)).map fun _ => .unit) s :=
    fun m n s => recordRerank_run W m a .u64 n rfl s
  rcases dr [("slots", .list ((slots (V.views cs)).map (optV u32))), ("scores", .list ((scores (V.views cs)).map oflt)), ("candidates", .list (cs.map V.enc)),
    ("query", .struct "ScoredPostsQuery" fs), ("self", .struct "PageDecodeRerankScorer" [])] with ⟨e, r⟩ | ⟨_, nc, r⟩ | ⟨e, by_, so, r⟩
  · rw [r]
    simp [rust, metric_names, r1, -List.map_map]
    cases hn : W.note "PageDecodeRerank.fail_open" "request" (if k.cached then "cached" else "fresh") (.int .u64 1) with
    | none => simp [rust]; exact .inl ⟨fun h => by (rw [h.2] at hn; cases hn), rfl⟩
    | some u =>
      simp [rust, -List.map_map]
      rw [mapF_eq _ oflt (fun x => ({ score := x } : Gain F)) (fun g => okV (g.enc W)) _ _ (by
        intro x _; simp [rust, World.defaults, okFn, okV, Gain.enc])]
      simp [rust, -List.map_map]
      exact .inr ⟨ranks W.fm (scores (V.views cs)), ⟨ranks_perm _ _, fun _ => rfl⟩, by rw [decodedScores, ite_eq_left e]; rfl⟩
  · rw [r]; simp [rust]; exact .inl ⟨fun h => nc h.1, rfl⟩
  · rw [r]
    obtain ⟨vs, ev, lv⟩ := flat_slots (F := F) (slots (V.views cs))
    simp [rust, metric_names, r2, flattenMeth, countMeth, ev, cast_u64 W.fm vs.length (by omega), -List.map_map]
    cases hn : W.note "PageDecodeRerank.picks_applied" "request" (if k.cached then "cached" else "fresh") (.int .u64 vs.length) with
    | none => simp [rust]; exact .inl ⟨fun h => by (rw [h.2] at hn; cases hn), rfl⟩
    | some u =>
      simp [rust, -List.map_map]
      rw [mapF_eq _ oflt (fun x => ({ score := x } : Gain F)) (fun g => okV (g.enc W)) _ _ (by
        intro x _; simp [rust, World.defaults, okFn, okV, Gain.enc])]
      simp [rust, -List.map_map]
      exact .inr ⟨by_, so, by rw [decodedScores, ite_eq_right e]; rfl⟩

theorem explore_score (V : Lens F C) {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (cs : List C) (hf : cs.length < W.fuel) (hl : cs.length < 2 ^ 64) (s : Env F) :
    ExploreResult W k (V.views cs) s (W.exploreScore [.val explorer, .val (queryV fs), .val (.list (cs.map V.enc))] s) := by
  have cl : (scores (V.views cs)).length = cs.length := by simp [scores]
  have er := fun l s => explore_run hU hN H (scores (V.views cs)) k.topK k.temperature l s (by omega) (by omega)
  simp only [Explored, scoresV] at er
  have a1 := a.params; have a2 := a.decode; have a3 := a.topK; have a4 := a.temperature
  simp [World.exploreScore, World.exploreScoreWith, Src.exploreScore.norm_eq, Src.exploreScore.tree, rust, explorer, queryV, -List.map_map]
  rw [mapF_eq _ V.enc V.score oflt _ _ (by intro c _; simp [rust, Lens.score])]
  simp [rust, a1, a2, -List.map_map]
  rw [V.scores_eq cs]
  have rq : ∀ m s, W.recordRequest [.val (.str m)] s = orPanic ((W.note "PageRlExploration.requests" "outcome" m (.int .lit 1)).map fun _ => .unit) s :=
    recordRequest_run W
  rw [anyF_eq _ V.enc (fun c => (V.slot c).isSome) _ _ (by intro c _; cases h : V.slot c <;> simp [rust, Lens.slot, h])]
  have ite : ∀ env : Env F, (if k.decode = true then .ok (.bool (cs.any fun c => (V.slot c).isSome)) env else .ok (.bool false) env : Res F (Val F)) =
      .ok (.bool (alreadyDecoded k (V.views cs))) env := by intro env; unfold alreadyDecoded; rw [List.any_map]; simp only [Function.comp_def]; cases k.decode <;> simp
  rw [ite]
  cases ad : alreadyDecoded k (V.views cs) with
  | true =>
    simp [rust, rq, -List.map_map]
    cases hn : W.note "PageRlExploration.requests" "outcome" "decoded" (.int .lit 1) with
    | none => simp [rust]; exact .inl ⟨fun h => by (rw [h.2] at hn; cases hn), rfl⟩
    | some u =>
      simp [rust, -List.map_map]
      rw [mapF_eq _ oflt (fun x => ({ score := x } : Gain F)) (fun g => okV (g.enc W)) _ _ (by
        intro x _; simp [rust, World.defaults, okFn, okV, Gain.enc])]
      simp [rust, -List.map_map]
      exact .inr ⟨ranks W.fm (scores (V.views cs)), ⟨ranks_perm _ _, fun _ => rfl⟩, by simp [explored, ad, gainsV]⟩
  | false =>
    simp [rust, a1, a3, a4, rngFn, lending, -List.map_map]
    have zw : ∀ xs ps : List (Option F), List.zipWith (fun a b => (.tup [oflt a, oflt b] : Val F)) xs ps =
        (xs.zip ps).map fun p => .tup [oflt p.1, oflt p.2] := by
      intro xs ps; simp [List.zip, List.map_zipWith]
    have fin : ∀ (f : Fun F) (xs ps : List (Option F)) (s : Env F), (∀ x p, f [.tup [oflt x, oflt p]] s = .ok (okV (Gain.enc W { score := x, prob := .some p })) s) →
        mapF f ((xs.zip ps).map fun p => .tup [oflt p.1, oflt p.2]) s =
          .ok (((xs.zip ps).map fun p => ({ score := p.1, prob := .some p.2 } : Gain F)).map fun g => okV (g.enc W)) s :=
      fun f xs ps s h => mapF_eq f _ (fun (p : Option F × Option F) => ({ score := p.1, prob := .some p.2 } : Gain F)) (fun g => okV (g.enc W)) s _ (fun p _ => h p.1 p.2)
    rcases er 5 [("&mut temporary", rngV 0), ("decoded", .bool false), ("scores", .list ((scores (V.views cs)).map oflt)), ("candidates", .list (cs.map V.enc)),
      ("query", .struct "ScoredPostsQuery" fs), ("self", .struct "PageRlExplorationScorer" [])] rfl with ⟨nc, r⟩ | ⟨by_, so, ⟨lt, r⟩ | ⟨ge, r⟩⟩
    · rw [r]; simp [rust]; exact .inl ⟨fun h => nc h.1, rfl⟩
    · rw [r]
      simp [rust, rq, -List.map_map]
      cases hn : W.note "PageRlExploration.requests" "outcome" "pool_too_small" (.int .lit 1) with
      | none => simp [rust]; exact .inl ⟨fun h => by (rw [h.2] at hn; cases hn), rfl⟩
      | some u =>
        simp [rust, -List.map_map]
        dsimp only [usz]
        rw [show List.replicate (Int.toNat ((scores (V.views cs)).length : Int)) (.none : Val F) = (List.replicate (scores (V.views cs)).length (.none : Option F)).map oflt by simp [oflt, optV]]
        simp [rust, -List.map_map]
        have zr : List.zipWith (fun a b => (.tup [a, b] : Val F)) ((scores (V.views cs)).map oflt) (List.replicate (scores (V.views cs)).length (oflt .none)) =
            ((scores (V.views cs)).zip (List.replicate (scores (V.views cs)).length .none)).map fun p => .tup [oflt p.1, oflt p.2] := by
          rw [← zw, ← List.map_replicate, List.zipWith_map]
        rw [zr, fin _ _ _ _ (by intro x p; simp [rust, World.defaults, okFn, okV, Gain.enc])]
        simp [rust, -List.map_map]
        refine .inr ⟨by_, so, ?_⟩
        rw [explored, ite_eq_right (by simp [ad]), ite_eq_left (by omega)]
        have zp : ∀ xs : List (Option F), xs.zip (List.replicate xs.length (.none : Option F)) = xs.map fun x => (x, .none) := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ih => simp [List.replicate_succ, ih]
        rw [zp]; simp [gainsV]
    · rw [r]
      simp [rust, rq, setLevel, -List.map_map]
      cases hn : W.note "PageRlExploration.requests" "outcome" "sampled" (.int .lit 1) with
      | none => simp [rust]; exact .inl ⟨fun h => by (rw [h.2] at hn; cases hn), rfl⟩
      | some u =>
        simp [rust, pageV, scoresV, -List.map_map]
        rw [zw, fin _ _ _ _ (by intro x p; simp [rust, World.defaults, okFn, okV, Gain.enc])]
        simp [rust, -List.map_map]
        refine .inr ⟨by_, so, ?_⟩
        rw [explored, ite_eq_right (by simp [ad]), ite_eq_right (by omega)]
        simp [gainsV, List.zip, List.map_zipWith]
end FiveProof
