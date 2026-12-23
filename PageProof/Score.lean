import PageProof.Explore

/-! The parsed `score` and `enable` of both scorers, for any posts and any request. -/
namespace PageProof
open Bridge SelectorProof
variable {F : Type}

/-! ## Data -/

/-- `PostCandidate`: the fields that selection reads, the two that only these scorers read or write, and all others in
`post.rest`. -/
structure Cand (F : Type) where
  post : TopKProof.Post F
  /-- `page_decode_slot` -/
  slot : Option Nat := .none
  /-- `page_rl_exploration_prob` -/
  prob : Option F := .none

def Cand.score (c : Cand F) : Option F := c.post.score

/-- The post as `TopKProof` sees it. -/
def Cand.full (c : Cand F) : TopKProof.Post F := { c.post with
  rest := ("page_decode_slot", optV u32 c.slot) :: ("page_rl_exploration_prob", oflt c.prob) :: c.post.rest
  rest_ok := by
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · rcases List.mem_cons.mp m with rfl | m
      · simp
      · exact c.post.rest_ok p m }
def Cand.enc (c : Cand F) : Val F := c.full.enc

def scores (cs : List (Cand F)) : List (Option F) := cs.map Cand.score
def slots (cs : List (Cand F)) : List (Option Nat) := cs.map Cand.slot

/-- What the two scorers read of the request. -/
structure Knobs (F : Type) where
  cached : Bool
  decode : Bool
  explore : Bool
  temperature : F
  topK : Nat

/-- The request has the fields `fs` and the feature table `ps`. -/
structure Asks (fs ps : List (String × Val F)) (k : Knobs F) : Prop where
  params : assoc "params" fs = .some (.struct "Params" ps)
  cached : assoc "has_cached_posts" fs = .some (.bool k.cached)
  decode : assoc "EnablePageDecodeRerank" ps = .some (.bool k.decode)
  explore : assoc "EnablePageRlExploration" ps = .some (.bool k.explore)
  temperature : assoc "PageRlExplorationTemperature" ps = .some (.flt k.temperature)
  topK : assoc "PageRlExplorationTopK" ps = .some (usz k.topK)

def queryV (fs : List (String × Val F)) : Val F := .struct "ScoredPostsQuery" fs

/-- `PostCandidate::default()` has no score and no exploration probability. Both are `Option`s. -/
structure Blank (W : World F) : Prop where
  score : assoc "score" W.blank = .some .none
  prob : assoc "page_rl_exploration_prob" W.blank = .some .none

/-- What a scorer returns for one post. `prob` is `none` if the text does not set it. -/
structure Gain (F : Type) where
  score : Option F
  prob : Option (Option F) := .none

def Gain.enc (W : World F) (g : Gain F) : Val F := .struct "PostCandidate" (overlay (("score", oflt g.score) :: match g.prob with
  | .some p => [("page_rl_exploration_prob", oflt p)]
  | .none => []) W.blank)
def okV (v : Val F) : Val F := .ctor "Ok" [v]
def gainsV (W : World F) (gs : List (Gain F)) : Val F := .list (gs.map fun g => okV (g.enc W))

/-! ## Statistics -/

/-- One metric with the count `n`. `none` is a panic. -/
def World.note (W : World F) (metric label value : String) (n : Val F) : Option Unit :=
  match W.receiver with
  | .none => .none
  | .some .none => .some ()
  | .some (.some _) => W.incr (.str metric) (.list [.tup [.str label, .str value]]) n

/-- No metric panics. -/
def World.Quiet (W : World F) : Prop := ∀ m l v n, W.note m l v n = .some ()

theorem recordRerank_run (W : World F) (m : String) {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (x : IntTy)
    (n : Nat) (hx : coerce (.ty "u64" .nil) (.int x n) = (.int .u64 n : Val F)) (s : Env F) :
    W.recordRerank [.val (.str m), .val (queryV fs), .val (.int x n)] s =
      orPanic ((W.note m "request" (if k.cached then "cached" else "fresh") (.int .u64 n)).map fun _ => .unit) s := by
  have h := a.cached
  unfold World.note
  cases r : W.receiver with
  | none => simp [World.recordRerank, World.stats, Src.recordRerank.norm_eq, Src.recordRerank.tree, rust, queryV, receiverFn, r]
  | some r' => cases r' with
    | none => simp [World.recordRerank, World.stats, Src.recordRerank.norm_eq, Src.recordRerank.tree, rust, queryV, receiverFn, r]
    | some rv =>
      cases hc : k.cached <;> rw [hc] at h <;>
        simp [World.recordRerank, World.stats, Src.recordRerank.norm_eq, Src.recordRerank.tree, rust, queryV, receiverFn, r, h, incrMeth, hx] <;>
        generalize W.incr _ _ _ = o <;> cases o <;> simp [rust]

theorem recordRequest_run (W : World F) (m : String) (s : Env F) :
    W.recordRequest [.val (.str m)] s = orPanic ((W.note "PageRlExploration.requests" "outcome" m (.int .lit 1)).map fun _ => .unit) s := by
  have c : const W.fm "REQUESTS_METRIC" Src.requestsMetric = [("REQUESTS_METRIC", .str "PageRlExploration.requests")] := rfl
  unfold World.note
  cases r : W.receiver with
  | none => simp [World.recordRequest, World.stats, Src.recordRequest.norm_eq, Src.recordRequest.tree, rust, receiverFn, r]
  | some r' => cases r' with
    | none => simp [World.recordRequest, World.stats, Src.recordRequest.norm_eq, Src.recordRequest.tree, rust, receiverFn, r]
    | some rv =>
      simp [World.recordRequest, World.stats, Src.recordRequest.norm_eq, Src.recordRequest.tree, rust, receiverFn, r, incrMeth, c]
      generalize W.incr _ _ _ = o
      cases o <;> simp [rust]

/-! ## `enable` -/

/-- `&PageDecodeRerankScorer` and `&PageRlExplorationScorer`. Neither has a field. -/
def decoder : Val F := .struct "PageDecodeRerankScorer" []
def explorer : Val F := .struct "PageRlExplorationScorer" []

theorem decodeEnable_run (fm : FloatModel F) {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k)
    (s : Env F) : callFn { fm } "Self" Src.decodeEnable [.val decoder, .val (queryV fs)] s = .ok (.bool k.decode) s := by
  simp [Src.decodeEnable, rust, queryV, a.params, a.decode, decoder]
theorem exploreEnable_run (fm : FloatModel F) {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k)
    (s : Env F) : callFn { fm } "Self" Src.exploreEnable [.val explorer, .val (queryV fs)] s = .ok (.bool k.explore) s := by
  simp [Src.exploreEnable, rust, queryV, a.params, a.explore, explorer]

/-! ## `PageDecodeRerankScorer::score` -/

@[rust] theorem rd_cand (fm : FloatModel F) (s : Env F) (c : Cand F) : rd fm s c.enc = .some c.enc := rfl
theorem cand_score (c : Cand F) : fieldV "score" c.enc = .some (oflt c.score) := by
  simp [Cand.enc, TopKProof.Post.enc, TopKProof.Post.fields, fieldV, assoc, Cand.full, Cand.score, oflt]
theorem cand_slot (c : Cand F) : fieldV "page_decode_slot" c.enc = .some (optV u32 c.slot) := by
  simp [Cand.enc, TopKProof.Post.enc, TopKProof.Post.fields, fieldV, assoc, Cand.full]

/-- **The scores after page decode.** Without a slot nothing changes. -/
def decodedScores (xs : List (Option F)) (by_ : List Nat) (slots : List (Option Nat)) : List (Option F) :=
  if picked slots = [] then xs else deal xs by_ (decodeOrder by_ slots)

/-- What a call of the first scorer gives: a panic, or a score for each post. -/
def DecodeResult (W : World F) (cs : List (Cand F)) (s : Env F) (r : Res F (Val F)) : Prop :=
  (¬ (Clean W.fm (scores cs) ∧ W.Quiet) ∧ r = .panic) ∨ ∃ by_, Sorted W.fm (scores cs) by_ ∧
    r = .ok (gainsV W ((decodedScores (scores cs) by_ (slots cs)).map fun x => { score := x })) s

theorem flat_slots (xs : List (Option Nat)) : ∃ vs : List (Val F), catOptions (xs.map (optV u32)) = .some vs ∧ vs.length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨[], rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨vs, e, l⟩ := ih
    cases x with
    | none => exact ⟨vs, by simp [catOptions, e], by simp; omega⟩
    | some x => exact ⟨u32 x :: vs, by simp [catOptions, e], by simp; omega⟩

theorem cast_u64 (fm : FloatModel F) (n : Nat) (h : n < 2 ^ 64) : castV fm "u64" (usz n) = .some (.int .u64 n) := by
  have := wrap_nat .u64 n (2 ^ 64) rfl (by simp [IntTy.hi]) h
  simp [castV, usz, intTyOf, this]

theorem metric_names (fm : FloatModel F) : const fm "PICKS_APPLIED_METRIC" Src.picksApplied ++ const fm "FAIL_OPEN_METRIC" Src.failOpen =
    [("PICKS_APPLIED_METRIC", .str "PageDecodeRerank.picks_applied"), ("FAIL_OPEN_METRIC", .str "PageDecodeRerank.fail_open")] := rfl

theorem decodeScore_run {W : World F} (hU : UnstableSort W.unstable) (H : FloatLaws W.fm)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (cs : List (Cand F)) (hl : cs.length < 2 ^ 64) (s : Env F) :
    DecodeResult W cs s (W.decodeScore [.val decoder, .val (queryV fs), .val (.list (cs.map Cand.enc))] s) := by
  have dr := decoded_run hU H (scores cs) (slots cs) (by simp [scores, slots])
  simp only [Decoded, scoresV, slotsV] at dr
  simp [World.decodeScore, World.decodeScoreWith, show W.decodedWith Src.decodedOnTop = W.decoded from rfl, Src.decodeScore.norm_eq, Src.decodeScore.tree, rust, decoder, queryV, -List.map_map]
  rw [mapF_eq _ Cand.enc Cand.score oflt _ _ (by intro c _; simp [rust, cand_score])]
  simp [rust, -List.map_map]
  rw [mapF_eq _ Cand.enc Cand.slot (optV u32) _ _ (by intro c _; simp [rust, cand_slot])]
  simp [rust, -List.map_map]
  rw [show cs.map Cand.score = scores cs from rfl, show cs.map Cand.slot = slots cs from rfl]
  have cl : (scores cs).length = cs.length := by simp [scores]
  have sl : (slots cs).length = cs.length := by simp [slots]
  have r1 : ∀ m s, W.recordRerank [.val (.str m), .val (.struct "ScoredPostsQuery" fs), .val (.int .lit 1)] s =
      orPanic ((W.note m "request" (if k.cached then "cached" else "fresh") (.int .u64 1)).map fun _ => .unit) s :=
    fun m s => recordRerank_run W m a .lit 1 rfl s
  have r2 : ∀ m (n : Nat) s, W.recordRerank [.val (.str m), .val (.struct "ScoredPostsQuery" fs), .val (.int .u64 n)] s =
      orPanic ((W.note m "request" (if k.cached then "cached" else "fresh") (.int .u64 n)).map fun _ => .unit) s :=
    fun m n s => recordRerank_run W m a .u64 n rfl s
  rcases dr [("slots", .list ((slots cs).map (optV u32))), ("scores", .list ((scores cs).map oflt)), ("candidates", .list (cs.map Cand.enc)),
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
      exact .inr ⟨ranks W.fm (scores cs), ⟨ranks_perm _ _, fun _ => rfl⟩, by rw [decodedScores, ite_eq_left e]; rfl⟩
  · rw [r]; simp [rust]; exact .inl ⟨fun h => nc h.1, rfl⟩
  · rw [r]
    obtain ⟨vs, ev, lv⟩ := flat_slots (F := F) (slots cs)
    simp [rust, metric_names, r2, flattenMeth, countMeth, ev, cast_u64 W.fm vs.length (by omega), -List.map_map]
    cases hn : W.note "PageDecodeRerank.picks_applied" "request" (if k.cached then "cached" else "fresh") (.int .u64 vs.length) with
    | none => simp [rust]; exact .inl ⟨fun h => by (rw [h.2] at hn; cases hn), rfl⟩
    | some u =>
      simp [rust, -List.map_map]
      rw [mapF_eq _ oflt (fun x => ({ score := x } : Gain F)) (fun g => okV (g.enc W)) _ _ (by
        intro x _; simp [rust, World.defaults, okFn, okV, Gain.enc])]
      simp [rust, -List.map_map]
      exact .inr ⟨by_, so, by rw [decodedScores, ite_eq_right e]; rfl⟩

/-! ## `PageRlExplorationScorer::score` -/

/-- Page decode is on and some post has a slot. -/
def alreadyDecoded (k : Knobs F) (cs : List (Cand F)) : Bool := k.decode && cs.any fun c => c.slot.isSome

/-- What the exploration does to the scores and which probabilities it records. -/
def explored (W : World F) (k : Knobs F) (cs : List (Cand F)) (by_ : List Nat) : List (Gain F) :=
  let xs := scores cs
  if alreadyDecoded k cs then xs.map fun x => { score := x }
  else if min k.topK xs.length < 2 then xs.map fun x => { score := x, prob := .some .none }
  else
    let d := drawn W xs k.temperature (by_.take k.topK)
    List.zipWith (fun x p => { score := x, prob := .some p }) (deal xs by_ (exploreOrder by_ k.topK (d.map (·.1)))) (probs xs.length (by_.take k.topK) d)

/-- What a call of the second scorer gives. -/
def ExploreResult (W : World F) (k : Knobs F) (cs : List (Cand F)) (s : Env F) (r : Res F (Val F)) : Prop :=
  (¬ (Clean W.fm (scores cs) ∧ W.Quiet) ∧ r = .panic) ∨ ∃ by_, Sorted W.fm (scores cs) by_ ∧ r = .ok (gainsV W (explored W k cs by_)) s

theorem exploreScore_run {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (cs : List (Cand F)) (hf : cs.length < W.fuel) (hl : cs.length < 2 ^ 64) (s : Env F) :
    ExploreResult W k cs s (W.exploreScore [.val explorer, .val (queryV fs), .val (.list (cs.map Cand.enc))] s) := by
  have cl : (scores cs).length = cs.length := by simp [scores]
  have er := fun l s => explore_run hU hN H (scores cs) k.topK k.temperature l s (by omega) (by omega)
  simp only [Explored, scoresV] at er
  have a1 := a.params; have a2 := a.decode; have a3 := a.topK; have a4 := a.temperature
  simp [World.exploreScore, World.exploreScoreWith, Src.exploreScore.norm_eq, Src.exploreScore.tree, rust, explorer, queryV, -List.map_map]
  rw [mapF_eq _ Cand.enc Cand.score oflt _ _ (by intro c _; simp [rust, cand_score])]
  simp [rust, a1, a2, -List.map_map]
  rw [show cs.map Cand.score = scores cs from rfl]
  have rq : ∀ m s, W.recordRequest [.val (.str m)] s = orPanic ((W.note "PageRlExploration.requests" "outcome" m (.int .lit 1)).map fun _ => .unit) s :=
    recordRequest_run W
  rw [anyF_eq _ Cand.enc (fun c => c.slot.isSome) _ _ (by intro c _; cases h : c.slot <;> simp [rust, cand_slot, h])]
  have ite : ∀ env : Env F, (if k.decode = true then .ok (.bool (cs.any fun c => c.slot.isSome)) env else .ok (.bool false) env : Res F (Val F)) =
      .ok (.bool (alreadyDecoded k cs)) env := by intro env; unfold alreadyDecoded; cases k.decode <;> simp
  rw [ite]
  cases ad : alreadyDecoded k cs with
  | true =>
    simp [rust, rq, -List.map_map]
    cases hn : W.note "PageRlExploration.requests" "outcome" "decoded" (.int .lit 1) with
    | none => simp [rust]; exact .inl ⟨fun h => by (rw [h.2] at hn; cases hn), rfl⟩
    | some u =>
      simp [rust, -List.map_map]
      rw [mapF_eq _ oflt (fun x => ({ score := x } : Gain F)) (fun g => okV (g.enc W)) _ _ (by
        intro x _; simp [rust, World.defaults, okFn, okV, Gain.enc])]
      simp [rust, -List.map_map]
      exact .inr ⟨ranks W.fm (scores cs), ⟨ranks_perm _ _, fun _ => rfl⟩, by simp [explored, ad, gainsV]⟩
  | false =>
    simp [rust, a1, a3, a4, rngFn, lending, -List.map_map]
    have zw : ∀ xs ps : List (Option F), List.zipWith (fun a b => (.tup [oflt a, oflt b] : Val F)) xs ps =
        (xs.zip ps).map fun p => .tup [oflt p.1, oflt p.2] := by
      intro xs ps; simp [List.zip, List.map_zipWith]
    have fin : ∀ (f : Fun F) (xs ps : List (Option F)) (s : Env F), (∀ x p, f [.tup [oflt x, oflt p]] s = .ok (okV (Gain.enc W { score := x, prob := .some p })) s) →
        mapF f ((xs.zip ps).map fun p => .tup [oflt p.1, oflt p.2]) s =
          .ok (((xs.zip ps).map fun p => ({ score := p.1, prob := .some p.2 } : Gain F)).map fun g => okV (g.enc W)) s :=
      fun f xs ps s h => mapF_eq f _ (fun (p : Option F × Option F) => ({ score := p.1, prob := .some p.2 } : Gain F)) (fun g => okV (g.enc W)) s _ (fun p _ => h p.1 p.2)
    rcases er 5 [("&mut temporary", rngV 0), ("decoded", .bool false), ("scores", .list ((scores cs).map oflt)), ("candidates", .list (cs.map Cand.enc)),
      ("query", .struct "ScoredPostsQuery" fs), ("self", .struct "PageRlExplorationScorer" [])] rfl with ⟨nc, r⟩ | ⟨by_, so, ⟨lt, r⟩ | ⟨ge, r⟩⟩
    · rw [r]; simp [rust]; exact .inl ⟨fun h => nc h.1, rfl⟩
    · rw [r]
      simp [rust, rq, -List.map_map]
      cases hn : W.note "PageRlExploration.requests" "outcome" "pool_too_small" (.int .lit 1) with
      | none => simp [rust]; exact .inl ⟨fun h => by (rw [h.2] at hn; cases hn), rfl⟩
      | some u =>
        simp [rust, -List.map_map]
        dsimp only [usz]
        rw [show List.replicate (Int.toNat ((scores cs).length : Int)) (.none : Val F) = (List.replicate (scores cs).length (.none : Option F)).map oflt by simp [oflt, optV]]
        simp [rust, -List.map_map]
        have zr : List.zipWith (fun a b => (.tup [a, b] : Val F)) ((scores cs).map oflt) (List.replicate (scores cs).length (oflt .none)) =
            ((scores cs).zip (List.replicate (scores cs).length .none)).map fun p => .tup [oflt p.1, oflt p.2] := by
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
end PageProof
