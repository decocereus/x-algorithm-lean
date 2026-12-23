import LocalValueProof.Link
import LocalValueProof.Rerun

/-!
The whole scorer stage of the home mixer, once with an answer of the ranker and once with an error.

The answer carries the ranker's value-model stage for the same posts. The error leaves the local scores.
-/
namespace LocalValueProof
open Bridge Bridge.Machine
open ForYou.Scoring (Arith Libm Post' Payload RankCand)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

variable {α : Type} [Arith α]

/-! ## 1. The pool that is sent -/

/-- Each post with its local final score and the lift of the author cold start. -/
def itemsOf (ps : List (Post' α × Option (Payload α))) (o : ColdProof.Outcome α) : List (Item α) :=
  ps.zipIdx.map fun p => { post := p.1.1, score := o.scores[p.2]?.getD ForYou.Scoring.zero, lift := OutcomeProof.liftOf o p.2, payload := p.1.2 }

theorem items_at (ps : List (Post' α × Option (Payload α))) (o : ColdProof.Outcome α) (i : Nat) : (itemsOf ps o)[i]? =
    ps[i]?.map fun p => { post := p.1, score := o.scores[i]?.getD ForYou.Scoring.zero, lift := OutcomeProof.liftOf o i, payload := p.2 } := by
  simp only [itemsOf, List.getElem?_map, List.getElem?_zipIdx]
  cases ps[i]? <;> simp

theorem pool_of {cs : List (OutcomeProof.Cand α)} {ps : List (Post' α × Option (Payload α))} {o : ColdProof.Outcome α} (len : ps.length = cs.length)
    (scored : o.scores.length = cs.length) (h : ∀ (i : Nat) (c : OutcomeProof.Cand α) (p : Post' α × Option (Payload α)), cs[i]? = some c → ps[i]? = some p → Holds c p.1) :
    Pool cs o (itemsOf ps o) where
  length := by simp [itemsOf, len]
  holds i c x hc hx := by
    rw [items_at] at hx
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact h i c p hc hp
  score i x hx := by
    rw [items_at] at hx
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
    have lt : i < o.scores.length := by rw [scored, ← len]; exact (List.getElem?_eq_some_iff.mp hp).1
    simp [List.getElem?_eq_getElem lt]
  lift i x hx := by
    rw [items_at] at hx
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
    rfl

/-! ## 2. An answer and an error -/

/-- The outside with the parsed local scorer and with a ranker that answers `d` on both routes. -/
def served (fm : FloatModel α) (O : OutcomeProof.Outside α) (d : Except (Val α) (List (OutcomeProof.Row α))) : OutcomeProof.Outside α :=
  { withText fm O with dns := fun _ _ => .gave d, xds := fun _ _ => .gave d }

/-- **The stage with that ranker returns, and its reply is `d`.** The outcome `o` of the cold start is the same for every `d`: the ranker is asked
only after it. So an error and an answer can be compared for one request. -/
theorem stage_served {fm : FloatModel α} {O : OutcomeProof.Outside α} {q : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {p : ColdProof.Switches α}
    {k : OutcomeProof.Knobs α} (S : RankerOutcome.Setting (withText fm O) q cs p k) (A : (withText fm O).Answers) (w : OutcomeProof.wants (withText fm O) q k = false)
    (att : cs.head?.bind (·.attached) = none) (b : OutcomeProof.Built) (st : Val α) (t : OutcomeProof.Past α) (d : Except (Val α) (List (OutcomeProof.Row α))) :
    ∃ o cs' t', (RankerOutcome.Local (withText fm O) q cs p o ∧ Drawn (withText fm O) q cs t o) ∧
      RankerOutcome.stage (served fm O d) b q cs st t = .ok (.list (cs'.map OutcomeProof.Cand.enc)) t' ∧ RankerOutcome.Kept (withText fm O) q cs o d.toOption cs' := by
  have S' : RankerOutcome.Setting (served fm O d) q cs p k := ⟨S.laws, S.cold, S.knobs, S.counts⟩
  have A' : (served fm O d).Answers := ⟨A.topics, A.labels, A.build, A.recent, A.gate, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, A.phoenix⟩
  obtain ⟨o, t0, first, c⟩ := ColdStartSelection.contract O.cold S.laws (q := q.full) S.cold (cs.map OutcomeProof.Cand.full)
    (cs.map (OutcomeProof.weigh (withText fm O) q)) (by simp) S.counts t.tick
  rw [List.map_map] at first
  have c' : RankerOutcome.Local (served fm O d) q cs p o := c
  have run := stage_at (served fm O d) b q cs S' st t c' first
  obtain ⟨out, t', e, -⟩ := OutcomeProof.scoreM_returns b q k cs A' o { t with tick := t0 }
  obtain ⟨ls, r, rfl, heard⟩ := OutcomeProof.scoreM_told e
  have kept := RankerOutcome.kept_answer (O := served fm O d) (q := q) (RankerOutcome.scored_each c') ls r
  have run : RankerOutcome.stage (served fm O d) b q cs st t = .ok (.list ((List.zipWith OutcomeProof.Cand.keep cs
      (OutcomeProof.answer (served fm O d) q cs o ls r)).map OutcomeProof.Cand.enc)) t' := by
    rw [run]
    show OutcomeProof.M.bind _ _ _ = _
    unfold OutcomeProof.M.bind
    rw [e]; rfl
  generalize List.zipWith OutcomeProof.Cand.keep cs (OutcomeProof.answer (served fm O d) q cs o ls r) = cs' at kept run
  rw [att] at heard
  have h : OutcomeProof.Heard (served fm O d) q k t.calls r t'.calls := heard
  have same : r = d.toOption := by
    generalize t'.calls = all at h
    cases h with
    | dns _ _ x => cases x; rfl
    | xds _ _ x => cases x; rfl
    | critic _ _ w' => rw [show OutcomeProof.wants (served fm O d) q k = OutcomeProof.wants (withText fm O) q k from rfl, w] at w'; cases w'
    | dnsFailed _ _ x => cases x; rfl
    | xdsFailed _ _ _ x => cases x; rfl
  subst same
  exact ⟨o, cs', t', ⟨c, t0, first⟩, run, kept.length, fun i c h => let ⟨x, a, s, y⟩ := kept.each i c h; ⟨x, a, s, y.score, y.weighted, y.lift, y.slate, y.negative⟩⟩

theorem ranker_lengths (m : Libm α) (K : Knobs α) (ctx : ForYou.Scoring.Ctx α) (x : Bool) (rules : Option (Nat → α)) (is : List (Item α)) :
    (rankerOut m K ctx x rules is).scores.length = is.length ∧ (rankerOut m K ctx x rules is).weighted.length = is.length := by
  have l : (farInputs K x rules is).length = is.length := by rw [far_each]; simp
  constructor
  · unfold rankerOut ForYou.Scoring.valueScores ForYou.Scoring.valueScoresWith
    dsimp only
    split <;>
      simp only [ForYou.Scoring.zip3, List.length_zipWith, List.length_zip, ForYou.Scoring.cold_start_length, List.length_map, l,
        ForYou.Scoring.multipliers] <;> split <;> simp [ForYou.Scoring.authorPoolCounts, l]
  · unfold rankerOut ForYou.Scoring.valueScores ForYou.Scoring.valueScoresWith
    dsimp only
    split <;> simp [l]

/-- What the theorem below assumes of a request, apart from the ranker. -/
structure Request (pow : Float → Float → Float) (O : OutcomeProof.Outside Float) (q : OutcomeProof.Req Float) (cs : List (OutcomeProof.Cand Float))
    (ps : List (Post' Float × Option (Payload Float))) (K : Knobs Float) (n : Option Int) (p : ColdProof.Switches Float) (k : OutcomeProof.Knobs Float) : Prop where
  machine : ColdStartSelection.Binary64 O.cold pow
  setting : RankerOutcome.Setting (withText (f64 pow) O) q cs p k
  answers : (withText (f64 pow) O).Answers
  no_critic : OutcomeProof.wants (withText (f64 pow) O) q k = false
  no_reply : cs.head?.bind (·.attached) = none
  asks : Asks q K n
  length : ps.length = cs.length
  holds : ∀ (i : Nat) (c : OutcomeProof.Cand Float) (p : Post' Float × Option (Payload Float)), cs[i]? = some c → ps[i]? = some p → Holds c p.1

variable {pow : Float → Float → Float} {O : OutcomeProof.Outside Float} {q : OutcomeProof.Req Float} {cs : List (OutcomeProof.Cand Float)}
  {ps : List (Post' Float × Option (Payload Float))} {K : Knobs Float} {n : Option Int} {p : ColdProof.Switches Float} {k : OutcomeProof.Knobs Float}

/-- **After an error the stage returns the local value scores of the parsed `value_model.rs`**, lifted by the author cold start. -/
theorem stage_error (Q : Request pow O q cs ps K n p k) (b : OutcomeProof.Built) (st : Val Float) (t : OutcomeProof.Past Float) (e : Val Float) :
    ∃ o, ∃ (cs' : List (OutcomeProof.Cand Float)), ∃ t', (RankerOutcome.Local (withText (f64 pow) O) q cs p o ∧ Drawn (withText (f64 pow) O) q cs t o) ∧
      RankerOutcome.stage (served (f64 pow) O (.error e)) b q cs st t = .ok (.list (cs'.map OutcomeProof.Cand.enc)) t' ∧
      cs'.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧
      cs'.map (·.score) = (localFinal (floatLibm pow) K (big n) (itemsOf ps o)).map some ∧
      cs'.map (·.weighted) = (localScores (floatLibm pow) K (big n) (itemsOf ps o)).map some := by
  obtain ⟨o, cs', t', L, run, kept⟩ := stage_served Q.setting Q.answers Q.no_critic Q.no_reply b st t (.error e)
  have P := pool_of Q.length (RankerOutcome.scored_each L.1) Q.holds
  refine ⟨o, cs', t', L, run, kept.ids, ?_, ?_⟩
  · rw [local_final pow Q.machine Q.asks L.1 P]
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map]
    cases hc : cs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hc
      rw [List.getElem?_eq_none (by rw [kept.length]; exact hc), List.getElem?_eq_none (by rw [RankerOutcome.scored_each L.1]; exact hc)]; rfl
    | some c =>
      obtain ⟨x, hx, -, a⟩ := kept.each i c hc
      obtain ⟨s, h1, h2⟩ := a.score
      rw [hx, h1]; exact congrArg some h2
  · rw [← pool_weights (f64_reads pow) (unit_float pow) O Q.asks P]
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map]
    cases hc : cs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hc
      rw [List.getElem?_eq_none (by rw [kept.length]; exact hc)]; rfl
    | some c =>
      obtain ⟨x, hx, -, a⟩ := kept.each i c hc
      rw [hx]; exact congrArg some a.weighted

/-- **After an answer with the ranker's value-model stage it returns that stage**: `ranker_run` says that the parsed ranker computes it on the
rows of this pool. No id repeats. -/
theorem stage_answer (Q : Request pow O q cs ps K n p k) (nd : (cs.map OutcomeProof.Cand.id).Nodup) (b : OutcomeProof.Built) (st : Val Float)
    (t : OutcomeProof.Past Float) (out : ForYou.Scoring.Out Float) (l1 : out.scores.length = cs.length) (l2 : out.weighted.length = cs.length) :
    ∃ o, ∃ (cs' : List (OutcomeProof.Cand Float)), ∃ t', (RankerOutcome.Local (withText (f64 pow) O) q cs p o ∧ Drawn (withText (f64 pow) O) q cs t o) ∧
      RankerOutcome.stage (served (f64 pow) O (.ok (replyOf cs out))) b q cs st t = .ok (.list (cs'.map OutcomeProof.Cand.enc)) t' ∧
      cs'.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧
      cs'.map (·.score) = out.scores.map some ∧ cs'.map (·.weighted) = out.weighted.map some := by
  obtain ⟨o, cs', t', L, run, kept⟩ := stage_served Q.setting Q.answers Q.no_critic Q.no_reply b st t (.ok (replyOf cs out))
  refine ⟨o, cs', t', L, run, kept.ids, ?_, ?_⟩ <;>
  · refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map]
    cases hc : cs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hc
      rw [List.getElem?_eq_none (by rw [kept.length]; exact hc), List.getElem?_eq_none (by omega)]; rfl
    | some c =>
      obtain ⟨x, hx, -, a⟩ := kept.each i c hc
      have := answered nd l1 l2 hc a
      have lt := (List.getElem?_eq_some_iff.mp hc).1
      rw [hx]
      simp only [Option.map_some, this]
      rw [List.getElem?_eq_getElem (by omega)]; rfl

/-! ## 3. Config sync off -/

/-- The rows of a ranker without a value model: it copies the scores that it was sent and gives no weighted score. -/
def copyOf (cs : List (OutcomeProof.Cand α)) (ss : List α) : List (OutcomeProof.Row α) := List.zipWith (fun c s => ⟨c.id, s, none, []⟩) cs ss

/-- **Without parameters the parsed ranker has no value model**, and `served_pre_dpp_scores` returns the `score` of each row: the local
final score that the home mixer sent. This holds for any weights, scorer, rules and debias. -/
theorem ranker_off (fm : FloatModel α) (H : ScoringInputs.Host α) (r : ScoringInputs.Req α) (is : List (Item α)) (K : Knobs α)
    (hr : r.candidates.map (·.2) = rows K is) (D : Val α) (on : Bool) :
    ScoringInputs.computeFn fm H [ScoringInputs.reqV r, .none, ScoringInputs.rulesV on, .bool true, D] = .ok (.none, [none, none, none, none, none]) ∧
    ScoringInputs.servedFn fm [ScoringInputs.reqV r, .none] = .ok (.list (is.map fun i => .some (.flt i.score)), [none, none]) := by
  refine ⟨ScoringInputs.entry_missing fm H r D on, ?_⟩
  rw [(ScoringInputs.served_run fm .unit r (fun _ => .unit) ⟨⟨[], []⟩, false, none⟩).2]
  have : (r.candidates.map fun c => optV Val.flt c.2.score) = (rows K is).map fun c => optV Val.flt c.score := by rw [← hr, List.map_map]; rfl
  rw [this, rows, List.map_map]; rfl

/-- **Such an answer changes nothing**: each post has the scores that it has after an error. -/
theorem copied {O : OutcomeProof.Outside α} {q : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α}
    (nd : (cs.map OutcomeProof.Cand.id).Nodup) (len : o.scores.length = cs.length) {cs' : List (OutcomeProof.Cand α)}
    (h : RankerOutcome.Kept O q cs o (some (copyOf cs o.scores)) cs') : RankerOutcome.Kept O q cs o none cs' := by
  refine ⟨h.length, fun i c hc => ?_⟩
  obtain ⟨x, hx, same, h⟩ := h.each i c hc
  refine ⟨x, hx, same, ?_⟩
  obtain ⟨s, hs, r⟩ := last_of nd (fun c s => ⟨c.id, s, none, []⟩) (fun _ _ => rfl) o.scores len hc
  obtain ⟨⟨s', h1, h2⟩, w, l, z, n⟩ := h
  unfold copyOf at h2 w
  rw [r] at h2 w
  rw [hs] at h1; cases h1
  exact ⟨⟨s, hs, h2⟩, w, l, z, n⟩

end LocalValueProof
