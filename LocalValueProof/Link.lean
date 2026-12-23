import LocalValueProof.Request
import ScoringInputs
import RankerOutcome

/-!
The parsed local scorer and the parsed ranker, joined to `RankerOutcome.lean`.

That file leaves the two functions of `value_model.rs` open. `withText` fills them with the parsed ones.
-/
namespace LocalValueProof
open Bridge Bridge.Machine
open ForYou.Scoring (Arith Libm Post' Payload RankCand)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-! ## 1. The ranker's value-model stage, from its text -/

/-- The parsed parts of the ranker: `weights_from_params` and `compute_value_scores`, with both modes of `fuse_heads`. -/
def rankerWeights (fm : FloatModel α) : ScoringInputs.Fn α := ScoringInputs.linked 2 (run (paramCtx fm) Bridge.Src.weightsFromParams)
def rankerScores (fm : FloatModel α) : ScoringInputs.Fn α := ScoringInputs.linked 3 (run (scoresFnCtx fm (multFn fm)) Bridge.Src.computeValueScores)

/-- **The parsed `compute` of the ranker** on the rows that the home mixer sends is `rankerOut`, in both modes. The author rules, the clock
and `top_heads` are arbitrary. Debias returns nothing and the weights are not perturbed. -/
theorem ranker_run (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) (H : ScoringInputs.Host α) (hw : H.weights = rankerWeights fm)
    (hs : H.scores = rankerScores fm) (hd : H.debias = none) {t : List (String × Val α)} {K : Knobs α} (S : Full t K)
    (off : fm.le K.sigma (fm.lit 0 1) = true) {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x)
    (r : ScoringInputs.Req α) (is : List (Item α)) (hr : r.candidates.map (·.2) = rows K is) (D : Val α) (on : Bool)
    (hv : List (String × α × α) → Val α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none]))
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now H.clock ∧ r.now H.clock < 2 ^ 63) (hl : r.candidates.length < 2 ^ 32) (o : α)
    (hc : ForYou.Scoring.scoringContext p r.topic r.viewer_id (r.now H.clock) r.following = ctxS o)
    (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (hn : ∀ a, (is.map (·.post.author_id)).count a < 128) (hlift : ∀ i ∈ is, ∀ k, i.lift = some k → k < 2 ^ 32)
    (sorts : let far := farInputs K x (if on then some H.rules else none) is
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))) :
    ∃ v : ForYou.Scoring.VmOut α, ScoringInputs.computeFn fm H [ScoringInputs.reqV r, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV on, .bool true, D] =
        .ok (.some (ScoringInputs.outputV hv v), [none, none, none, none, none]) ∧
      v.toOut = rankerOut m K (ctxS o) x (if on then some H.rules else none) is ∧ v.debiased = false := by
  have prep : ScoringInputs.prepared (rankW fm K) x (if on then some H.rules else none) r = farInputs K x (if on then some H.rules else none) is := by
    unfold ScoringInputs.prepared farInputs; rw [rank_reads R, hr]
  have w : H.weights [ScoringInputs.paramsV t, u64 r.viewer_id] = .ok ((rankW fm K).enc, [none, none]) := by
    rw [hw]; unfold rankerWeights ScoringInputs.linked ScoringInputs.paramsV
    rw [weights_from_params_run S off]; rfl
  have run := ScoringInputs.entry_run R H ht r (rankW fm K) D on hv w hid hnow hl
    (fun l => ForYou.Scoring.valueScores m (rankS K) (ctxS o) l) head (by
      intro l h
      have hl : l = farInputs K x (if on then some H.rules else none) is := by
        rcases h with h | ⟨h, -⟩
        · rw [h, prep]
        · rw [hd] at h; cases h
      subst hl
      generalize hf : farInputs K x (if on then some H.rules else none) is = far at sorts ⊢
      have back : (far.map ScoringInputs.ofC).map toC = far := by rw [List.map_map]; exact (List.map_congr_left fun c _ => ScoringInputs.toC_ofC c).trans (List.map_id'' (fun _ => rfl) far)
      have each := far_each K x (if on then some H.rules else none) is
      rw [hf] at each
      have text := scores_run R T h01 (rankW fm K) o (far.map ScoringInputs.ofC) pre div
        (by
          rw [back]
          have : (far.map ScoringInputs.ofC).map (baseM m (rankW fm K)) = far.map fun c =>
              ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K) := by
            rw [List.map_map]; refine List.map_congr_left fun c _ => ?_
            simp only [Function.comp, baseM, weightM, ScoringInputs.toC_ofC, rank_reads R]; rfl
          rw [this]; exact sorts)
        (by
          intro c hc k hk
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          rw [each] at hc'
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
          exact hlift i hi k hk)
        (by
          have : (far.map ScoringInputs.ofC).map (·.author_id) = is.map (·.post.author_id) := by rw [each, List.map_map, List.map_map]; rfl
          rw [this]; exact hn)
      rw [back, rank_reads R] at text
      rw [hs, hc]
      unfold rankerScores ScoringInputs.linked
      have e1 : ScoringInputs.candsV far = .list ((far.map ScoringInputs.ofC).map Inputs.enc) := by
        unfold ScoringInputs.candsV; rw [List.map_map]; rfl
      have e2 : ScoringInputs.ctxV (ctxS o) = plainCtx o := rfl
      rw [e1, e2, text]; rfl) hh
  rw [prep, hd] at run
  refine ⟨_, run, ?_, ?_⟩
  · unfold ScoringInputs.finish; simp only [Option.isNone_none, Bool.or_true, ite_true]
    generalize (ScoringInputs.cached (rankW fm K) (farInputs K x _ is) && !r.include_top_heads) = z; cases z <;> rfl
  · unfold ScoringInputs.finish; simp only [Option.isNone_none, Bool.or_true, ite_true]
    generalize (ScoringInputs.cached (rankW fm K) (farInputs K x _ is) && !r.include_top_heads) = z; cases z <;> rfl

/-! ## 2. The local scorer inside `VMRanker::score` -/

/-- The parsed `weighted_score(query, weights_for(query), candidate)`. -/
def valueOf (fm : FloatModel α) (q c : Val α) : α :=
  match weightsFn fm [.val q] [] with
  | .ok w _ => match scoreFn fm [.val q, .val w, .val c] [] with
    | .ok (.flt x) _ => x
    | _ => ForYou.Scoring.zero
  | _ => ForYou.Scoring.zero
/-- The parsed `weights_for(query).multiplicative`. -/
def modeOf (fm : FloatModel α) (q : Val α) : Bool :=
  match weightsFn fm [.val q] [] with
  | .ok w _ => match fieldV "multiplicative" w with | some (.bool b) => b | _ => false
  | _ => false
/-- `O` with the two open functions of `value_model.rs` filled in. -/
def withText (fm : FloatModel α) (O : OutcomeProof.Outside α) : OutcomeProof.Outside α := { O with multiplicative := modeOf fm, value := valueOf fm }

/-- What a candidate and a query of `RankerOutcome.lean` must hold for the value model: the fields that that file does not read. -/
structure Holds (c : OutcomeProof.Cand α) (p : Post' α) : Prop where
  id : p.tweet_id = c.id
  author : p.author_id = c.post.author_id
  reply : p.in_reply_to = c.post.in_reply_to_tweet_id
  repost : p.retweeted = c.post.retweeted_tweet_id
  cached : p.weighted_score = c.weighted
  scores : ∃ more, assoc "phoenix_scores" c.post.rest = some (homeScoresV p.phoenix_scores more)
  network : assoc "in_network" c.post.rest = some (optV boolV p.in_network)
  mutual_follow : assoc "is_mutual_follow_author" c.post.rest = some (optV boolV p.mutual_follow)
  video : assoc "min_video_duration_ms" c.post.rest = some (optV i32V p.min_video_duration_ms)
  quoted : assoc "quoted_video_duration_ms" c.post.rest = some (optV i32V p.quoted_video_duration_ms)
structure Asks (q : OutcomeProof.Req α) (K : Knobs α) (followers : Option Int) : Prop where
  shared : Shared q.base.params K
  user : ∃ n fu, assoc "user_features" q.base.rest = some (.struct n fu) ∧ assoc "follower_count" fu = some (optV i64V followers)

theorem opt_same {β : Type} (e : β → Val α) (x : Option β) : ColdProof.optV e x = optV e x := by cases x <;> rfl
theorem opt_same' {β : Type} (e : β → Val α) (x : Option β) : OutcomeProof.optV e x = optV e x := by cases x <;> rfl

theorem Holds.has {c : OutcomeProof.Cand α} {p : Post' α} (h : Holds c p) : ∃ fc, c.enc = .struct "PostCandidate" fc ∧ PostHas fc p c.lift := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨-, h2, h3, h4, -, h6, h7, h8, h9, h10⟩ := h
  constructor <;>
    simp only [OutcomeProof.Cand.full, OutcomeProof.Cand.fields, List.cons_append, List.nil_append, assoc, String.reduceEq, ite_true, ite_false, opt_same, opt_same', h2, h3, h4] <;>
    first | assumption | rfl
theorem Asks.has {q : OutcomeProof.Req α} {K : Knobs α} {n : Option Int} (h : Asks q K n) : ∃ fq, q.enc = .struct "ScoredPostsQuery" fq ∧ QueryHas fq q.base.params n := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨-, h2⟩ := h
  constructor <;>
    simp only [OutcomeProof.Req.full, List.cons_append, List.nil_append, assoc, String.reduceEq, ite_true, ite_false] <;>
    first | assumption | rfl

/-- **`weigh` is the parsed local scorer**: the cached score in additive mode if there is one, else `fuse_heads` of the parsed inputs. -/
theorem weigh_text (R : Reads fm m) (h01 : UnitOrdered fm) (O : OutcomeProof.Outside α) {q : OutcomeProof.Req α} {K : Knobs α} {n : Option Int}
    (hq : Asks q K n) {c : OutcomeProof.Cand α} {p : Post' α} (hc : Holds c p) :
    OutcomeProof.weigh (withText fm O) q c = ForYou.Scoring.localWeighted m (homeS K) (big n) p := by
  obtain ⟨fq, eq, Q⟩ := hq.has
  obtain ⟨fc, ec, C⟩ := hc.has
  have w := weights_for_run (fm := fm) hq.shared (nq := "ScoredPostsQuery") Q.params []
  have s := score_run R h01 Q C "ScoredPostsQuery" "PostCandidate" (homeW fm K) []
  rw [home_reads R] at s
  have v : valueOf fm q.enc c.enc = ForYou.Scoring.fuseHeads m (homeS K) (ForYou.Scoring.localInput (homeS K) (big n) p) := by
    unfold valueOf; rw [eq, ec, w]; simp only [s]
  have b : modeOf fm q.enc = (homeS K).multiplicative := by
    unfold modeOf; rw [eq, w, ← home_reads R]; rfl
  unfold OutcomeProof.weigh ForYou.Scoring.localWeighted
  show (match c.weighted with | some x => if modeOf fm q.enc then valueOf fm q.enc c.enc else x | none => valueOf fm q.enc c.enc) = _
  rw [v, b, hc.cached]
  cases c.weighted <;> cases (homeS K).multiplicative <;> rfl

/-! ## 3. The whole stage: an answer and a failure -/

/-- The pool of the stage: each candidate with its values, and the local final score and the lift that are sent. -/
structure Pool (cs : List (OutcomeProof.Cand α)) (o : ColdProof.Outcome α) (is : List (Item α)) : Prop where
  length : is.length = cs.length
  holds : ∀ (i : Nat) (c : OutcomeProof.Cand α) (x : Item α), cs[i]? = some c → is[i]? = some x → Holds c x.post
  score : ∀ (i : Nat) (x : Item α), is[i]? = some x → o.scores[i]? = some x.score
  lift : ∀ (i : Nat) (x : Item α), is[i]? = some x → x.lift = OutcomeProof.liftOf o i

theorem pool_weights (R : Reads fm m) (h01 : UnitOrdered fm) (O : OutcomeProof.Outside α) {q : OutcomeProof.Req α} {K : Knobs α} {n : Option Int}
    (hq : Asks q K n) {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α} {is : List (Item α)} (P : Pool cs o is) :
    cs.map (OutcomeProof.weigh (withText fm O) q) = localScores m K (big n) is := by
  refine List.ext_getElem? fun i => ?_
  simp only [localScores, List.getElem?_map]
  cases e : cs[i]? with
  | none =>
    have : is[i]? = none := by rw [List.getElem?_eq_none_iff] at e ⊢; rw [P.length]; exact e
    rw [this]; rfl
  | some c =>
    have lt : i < is.length := by rw [P.length]; exact (List.getElem?_eq_some_iff.mp e).1
    rw [List.getElem?_eq_getElem lt]
    exact congrArg some (weigh_text R h01 O hq (P.holds i c _ e (List.getElem?_eq_getElem lt)))

/-- **On `f64` the local final scores are the outcome of the parsed author cold start.** -/
theorem local_final (pow : Float → Float → Float) {O : OutcomeProof.Outside Float} (b : ColdStartSelection.Binary64 O.cold pow)
    {q : OutcomeProof.Req Float} {K : Knobs Float} {n : Option Int} (hq : Asks q K n) {cs : List (OutcomeProof.Cand Float)} {p : ColdProof.Switches Float}
    {o : ColdProof.Outcome Float} (L : RankerOutcome.Local (withText (f64 pow) O) q cs p o) {is : List (Item Float)} (P : Pool cs o is) :
    localFinal (floatLibm pow) K (big n) is = o.scores := by
  have w := pool_weights (f64_reads pow) (unit_float pow) O hq P
  unfold RankerOutcome.Local at L
  rw [w] at L
  refine ColdStartSelection.ranker_repeats b L _ ?_
  refine List.ext_getElem? fun i => ?_
  have len : (localScores (floatLibm pow) K (big n) is).length = is.length := by simp [localScores]
  simp only [rows, List.map_map, List.getElem?_map, len]
  by_cases lt : i < is.length
  · rw [List.getElem?_eq_getElem lt, List.getElem?_range lt]
    exact congrArg some (P.lift i _ (List.getElem?_eq_getElem lt))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using Nat.not_lt.mp lt)]; rfl

/-- The reply that carries the ranker's value-model stage and nothing else. -/
def replyOf (cs : List (OutcomeProof.Cand α)) (out : ForYou.Scoring.Out α) : List (OutcomeProof.Row α) :=
  List.zipWith (fun c x => ⟨c.id, x.1, some x.2, []⟩) cs (out.scores.zip out.weighted)

/-- With distinct ids each post gets its own row. -/
theorem last_of {β : Type} {cs : List (OutcomeProof.Cand α)} (nd : (cs.map OutcomeProof.Cand.id).Nodup) (f : OutcomeProof.Cand α → β → OutcomeProof.Row α)
    (own : ∀ c x, (f c x).id = c.id) (l : List β) (len : l.length = cs.length) {i : Nat} {c : OutcomeProof.Cand α} (h : cs[i]? = some c) :
    ∃ x, l[i]? = some x ∧ OutcomeProof.rowAt cs (some (List.zipWith f cs l)) i c = some (f c x) := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have same : ∀ {j : Nat} (lj : j < cs.length), cs[j].id = c.id → j = i := by
    intro j lj e
    refine (List.Nodup.getElem_inj nd (hi := by simpa using lj) (hj := by simpa using lt)).mp ?_
    rw [List.getElem_map, List.getElem_map]; exact e.trans (congrArg OutcomeProof.Cand.id (List.getElem?_eq_some_iff.mp h).2.symm)
  have first : c.id ∉ (cs.take i).map OutcomeProof.Cand.id := by
    intro m
    obtain ⟨d, hd, e⟩ := List.mem_map.mp m
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    have lj : j < i := by simp at hj; omega
    rw [List.getElem_take] at e
    have := same (by omega) e
    omega
  refine ⟨l[i], List.getElem?_eq_getElem (by omega), ?_⟩
  unfold OutcomeProof.rowAt; simp only [first, ite_false]
  cases e : OutcomeProof.lastRow (List.zipWith f cs l) c.id with
  | none =>
    exact absurd (own c l[i]) (OutcomeProof.lastRow_none.mp e _ (List.mem_of_getElem? (i := i) (by
      rw [List.getElem?_zipWith, h, List.getElem?_eq_getElem (by omega)])))
  | some r =>
    obtain ⟨m, id⟩ := OutcomeProof.lastRow_mem e
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp m
    rw [List.getElem_zipWith] at id ⊢
    have := same (by simp at hj; omega) ((own _ _).symm.trans id)
    subst this
    rw [(List.getElem?_eq_some_iff.mp h).2]

/-- **Every post gets the ranker's score** if the reply has the value-model stage and no id repeats. -/
theorem answered {O : OutcomeProof.Outside α} {q : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α}
    {out : ForYou.Scoring.Out α} (nd : (cs.map OutcomeProof.Cand.id).Nodup) (l1 : out.scores.length = cs.length) (l2 : out.weighted.length = cs.length)
    {i : Nat} {c x : OutcomeProof.Cand α} (hc : cs[i]? = some c) (h : OutcomeProof.At O q cs o (some (replyOf cs out)) i c x) :
    x.score = out.scores[i]? ∧ x.weighted = out.weighted[i]? := by
  obtain ⟨y, hy, r⟩ := last_of nd (fun c x => ⟨c.id, x.1, some x.2, []⟩) (fun _ _ => rfl) (out.scores.zip out.weighted) (by simp [l1, l2]) hc
  obtain ⟨s, -, b⟩ := h.score
  have w := h.weighted
  unfold replyOf at b w
  rw [r] at b w
  rw [List.getElem?_zip_eq_some] at hy
  exact ⟨by rw [b, hy.1], by rw [w, hy.2]; rfl⟩

end LocalValueProof
