import PageProof.Score
import RankerOutcome

/-!
Each scorer as a stage of the pipeline: the parsed `Scorer::run` calls its `score`, and the parsed `update_all` calls its `update`.
Those texts, and what they mean, are in `OutcomeProof`.
-/
namespace PageProof
open Bridge SelectorProof
open OutcomeProof (Fn Outside Past stageFn updateFn fieldOf setField)
variable {F : Type}
set_option linter.unusedSimpArgs false

/-- A run of this evaluator as a call of the other one. Neither scorer asks a service, so the past `h` stays as it is. -/
def asScore (run : List (Arg F) → Env F → Res F (Val F)) : Fn F := fun vs h => match run (vs.map .val) [] with
  | .ok v _ => .ok v h
  | .panic => .panic h
  | .stuck w => .stuck w
  | _ => .stuck "control flow"

/-- What `PageDecodeRerankScorer::update` leaves. -/
def Cand.decode (c : Cand F) (g : Gain F) : Cand F := { c with post := { c.post with score := g.score } }
/-- What `PageRlExplorationScorer::update` leaves. A probability that the result does not mention is that of the default: none. -/
def Cand.explore (c : Cand F) (g : Gain F) : Cand F := { c with post := { c.post with score := g.score }, prob := g.prob.join }

theorem assoc_overlay {k : String} {v : Val F} (fs gs : List (String × Val F)) (h : assoc k gs = .some v) :
    assoc k (overlay fs gs) = .some ((assoc k fs).getD v) := by
  induction gs with
  | nil => cases h
  | cons p gs ih =>
    obtain ⟨f, u⟩ := p
    simp only [assoc, overlay] at h ⊢
    split at h
    · rename_i e; subst e; cases h; simp
    · rename_i e; simp only [e, ite_false]; exact ih h

theorem gain_score {W : World F} (b : Blank W) (g : Gain F) : fieldOf "score" (g.enc W) = .some (oflt g.score) := by
  show assoc "score" (overlay _ _) = _
  rw [assoc_overlay _ _ b.score]; cases g.prob <;> simp [assoc]
theorem gain_prob {W : World F} (b : Blank W) (g : Gain F) : fieldOf "page_rl_exploration_prob" (g.enc W) = .some (oflt g.prob.join) := by
  show assoc _ (overlay _ _) = _
  rw [assoc_overlay _ _ b.prob]; cases g.prob <;> simp [assoc, oflt, optV]

theorem decodeUpdate_run (O : Outside F) {W : World F} (b : Blank W) (self : Val F) (c : Cand F) (g : Gain F) :
    updateFn O OutcomeProof.Src.decodeUpdate [self, c.enc, g.enc W] = pure (c.decode g).enc := by
  have h := gain_score b g
  generalize g.enc W = x at h
  unfold updateFn OutcomeProof.Src.decodeUpdate
  simp [outcome, h]
  rfl

theorem exploreUpdate_run (O : Outside F) {W : World F} (b : Blank W) (self : Val F) (c : Cand F) (g : Gain F) :
    updateFn O OutcomeProof.Src.exploreUpdate [self, c.enc, g.enc W] = pure (c.explore g).enc := by
  have h := gain_score b g
  have h' := gain_prob b g
  generalize g.enc W = x at h h'
  unfold updateFn OutcomeProof.Src.exploreUpdate
  simp [outcome, h, h']
  rfl

/-! ## The two stages -/

/-- `run`, `score`, `update_all` and `update` of `PageDecodeRerankScorer`. `st` is the stage name, which is only logged. -/
def World.decodeStage (W : World F) (O : Outside F) (fs : List (String × Val F)) (st : Val F) (cs : List (Cand F)) : OutcomeProof.M F (Val F) :=
  stageFn O (asScore W.decodeScore) (updateFn O OutcomeProof.Src.decodeUpdate) decoder (queryV fs) st (cs.map Cand.enc)
/-- The same for `PageRlExplorationScorer`. -/
def World.exploreStage (W : World F) (O : Outside F) (fs : List (String × Val F)) (st : Val F) (cs : List (Cand F)) : OutcomeProof.M F (Val F) :=
  stageFn O (asScore W.exploreScore) (updateFn O OutcomeProof.Src.exploreUpdate) explorer (queryV fs) st (cs.map Cand.enc)

theorem stage_panics (O : Outside F) (run : List (Arg F) → Env F → Res F (Val F)) (update : Fn F) (self q st : Val F)
    (own : ∀ vs, OutcomeProof.ours (self :: vs) = true) (cs : List (Val F)) (t : Past F) (h : run [.val self, .val q, .val (.list cs)] [] = .panic) :
    stageFn O (asScore run) update self q st cs t = .panic t := by
  show OutcomeProof.M.bind _ _ t = _
  unfold OutcomeProof.M.bind
  rw [OutcomeProof.run_run O _ _ _ _ own, show asScore run [self, q, .list cs] t = .panic t by simp [asScore, h]]

theorem stage_returns (O : Outside F) {W : World F} (run : List (Arg F) → Env F → Res F (Val F)) (update : Fn F) (g : Cand F → Gain F → Cand F)
    (self q st : Val F) (own : ∀ vs, OutcomeProof.ours (self :: vs) = true) (hu : ∀ c x, update [self, Cand.enc c, x.enc W] = pure (g c x).enc)
    (cs : List (Cand F)) (gs : List (Gain F)) (hl : gs.length = cs.length) (t : Past F)
    (h : run [.val self, .val q, .val (.list (cs.map Cand.enc))] [] = .ok (gainsV W gs) []) :
    stageFn O (asScore run) update self q st (cs.map Cand.enc) t = .ok (.list ((List.zipWith g cs gs).map Cand.enc)) t := by
  have a := RankerOutcome.any_scorer O Cand.enc (fun x : Gain F => x.enc W) (asScore run) update g self q st own hu cs (gs.map .ok) t t (by
    simp only [asScore, List.map_cons, List.map_nil, h, gainsV, List.map_map]; rfl)
  rw [a, ite_eq_left (by simpa using hl), List.zipWith_map_right]
  rfl

/-! ## What they do to the list -/

/-- The post without the two fields that the scorers write. -/
def Cand.bare (c : Cand F) : Cand F := { c with post := { c.post with score := .none }, prob := .none }

/-- **`cs'` is `cs` with its scores dealt again.** `by_` is the order by score, and the post at place `r` of `order` gets the score at
place `r` of `by_`. Nothing else changes but the exploration probability: the list has the same posts at the same places. -/
structure Dealt (fm : FloatModel F) (cs cs' : List (Cand F)) (by_ order : List Nat) : Prop where
  sorted : Sorted fm (scores cs) by_
  moved : order.Perm by_
  scores : scores cs' = deal (scores cs) by_ order
  same : cs'.map Cand.bare = cs.map Cand.bare

theorem Dealt.length {fm : FloatModel F} {cs cs' : List (Cand F)} {by_ order : List Nat} (h : Dealt fm cs cs' by_ order) : cs'.length = cs.length := by
  simpa using congrArg List.length h.same
theorem Dealt.slots {fm : FloatModel F} {cs cs' : List (Cand F)} {by_ order : List Nat} (h : Dealt fm cs cs' by_ order) : slots cs' = slots cs := by
  simpa [PageProof.slots, Function.comp_def, Cand.bare] using congrArg (List.map Cand.slot) h.same
theorem Dealt.ids {fm : FloatModel F} {cs cs' : List (Cand F)} {by_ order : List Nat} (h : Dealt fm cs cs' by_ order) :
    cs'.map (·.post.tweet_id) = cs.map (·.post.tweet_id) := by
  simpa [Function.comp_def, Cand.bare] using congrArg (List.map fun c : Cand F => c.post.tweet_id) h.same
/-- **The same scores, bit for bit**: none is lost, none is new. -/
theorem Dealt.multiset {fm : FloatModel F} {cs cs' : List (Cand F)} {by_ order : List Nat} (h : Dealt fm cs cs' by_ order) :
    (PageProof.scores cs').Perm (PageProof.scores cs) := by
  rw [h.scores]; exact deal_perm h.moved h.sorted.nodup h.sorted.lt

theorem zip_scores (g : Cand F → Gain F → Cand F) (hg : ∀ c x, (g c x).score = x.score) : ∀ (cs : List (Cand F)) (gs : List (Gain F)), gs.length = cs.length →
    scores (List.zipWith g cs gs) = gs.map (·.score)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: cs, x :: gs, h => by
    have := zip_scores g hg cs gs (by simpa using h)
    simp only [scores] at this ⊢
    simp [hg, this]
theorem zip_bare (g : Cand F → Gain F → Cand F) (hg : ∀ c x, (g c x).bare = c.bare) : ∀ (cs : List (Cand F)) (gs : List (Gain F)), gs.length = cs.length →
    (List.zipWith g cs gs).map Cand.bare = cs.map Cand.bare
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: cs, x :: gs, h => by simp [hg, zip_bare g hg cs gs (by simpa using h)]

theorem decodeOrder_none {by_ : List Nat} {slots : List (Option Nat)} (h : picked slots = []) : decodeOrder by_ slots = by_ := by
  simp [decodeOrder, h]
theorem decodedScores_eq (xs : List (Option F)) (by_ : List Nat) (slots : List (Option Nat)) :
    decodedScores xs by_ slots = deal xs by_ (decodeOrder by_ slots) := by
  unfold decodedScores
  split
  · rename_i h; rw [decodeOrder_none h, deal_same]
  · rfl

/-- **The first stage deals the scores along the decoded order**, or panics because of a NaN or a broken metric. -/
theorem decodeStage_run {W : World F} (hU : UnstableSort W.unstable) (H : FloatLaws W.fm) (b : Blank W) (O : Outside F)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (st : Val F) (cs : List (Cand F)) (hl : cs.length < 2 ^ 64) (t : Past F) :
    (¬ (Clean W.fm (scores cs) ∧ W.Quiet) ∧ W.decodeStage O fs st cs t = .panic t) ∨
    ∃ by_ cs', W.decodeStage O fs st cs t = .ok (.list (cs'.map Cand.enc)) t ∧ Dealt W.fm cs cs' by_ (decodeOrder by_ (slots cs)) ∧
      cs'.map (·.prob) = cs.map (·.prob) := by
  rcases decodeScore_run hU H a cs hl [] with ⟨h, e⟩ | ⟨by_, so, e⟩
  · exact .inl ⟨h, stage_panics O _ _ _ _ _ (fun _ => rfl) _ t e⟩
  · have gl : ((decodedScores (scores cs) by_ (slots cs)).map fun x => ({ score := x } : Gain F)).length = cs.length := by
      rw [List.length_map, decodedScores_eq, deal_length]; simp [scores]
    refine .inr ⟨by_, _, stage_returns O _ _ Cand.decode _ _ _ (fun _ => rfl) (decodeUpdate_run O b _) cs _ gl t e, ⟨so, ?_, ?_, ?_⟩, ?_⟩
    · refine decodeOrder_perm so.nodup fun i => ?_
      rw [so.perm.mem_iff, List.mem_range]; simp [scores, slots]
    · rw [zip_scores Cand.decode (fun _ _ => rfl) _ _ gl, List.map_map, decodedScores_eq]
      exact List.map_id _
    · exact zip_bare Cand.decode (fun _ _ => rfl) _ _ gl
    · have z : ∀ (cs : List (Cand F)) (gs : List (Gain F)), gs.length = cs.length → (List.zipWith Cand.decode cs gs).map (·.prob) = cs.map (·.prob) := by
        intro cs; induction cs with
        | nil => intro gs h; cases gs <;> simp at h ⊢
        | cons c cs ih => intro gs h; cases gs with
          | nil => simp at h
          | cons x gs => simp [Cand.decode]; simpa [Cand.decode] using ih gs (by simpa using h)
      exact z _ _ gl

/-- The exploration leaves the scores alone: page decode has placed the posts, or there are not two to draw from. -/
def skips (k : Knobs F) (cs : List (Cand F)) : Bool := alreadyDecoded k cs || decide (min k.topK cs.length < 2)
/-- The posts that were drawn: `(place in the pool, probability)`, first draw first. -/
def World.draws (W : World F) (k : Knobs F) (cs : List (Cand F)) (by_ : List Nat) : List (Nat × F) := drawn W (scores cs) k.temperature (by_.take k.topK)
/-- **The order of the second stage.** -/
def World.exploredOrder (W : World F) (k : Knobs F) (cs : List (Cand F)) (by_ : List Nat) : List Nat :=
  if skips k cs then by_ else exploreOrder by_ k.topK ((W.draws k cs by_).map (·.1))
/-- The recorded probabilities. -/
def World.exploredProbs (W : World F) (k : Knobs F) (cs : List (Cand F)) (by_ : List Nat) : List (Option F) :=
  if skips k cs then List.replicate cs.length .none else probs cs.length (by_.take k.topK) (W.draws k cs by_)

theorem probs_length (n : Nat) (pool : List Nat) (d : List (Nat × F)) : (probs n pool d).length = n := by
  unfold probs
  suffices ∀ P : List (Option F), (d.foldl (fun P p => P.set (pool[p.1]?.getD 0) (.some p.2)) P).length = P.length by simpa using this (List.replicate n .none)
  induction d with
  | nil => intro P; rfl
  | cons p d ih => intro P; rw [List.foldl_cons, ih, List.length_set]

theorem explored_eq (W : World F) (k : Knobs F) (cs : List (Cand F)) (by_ : List Nat) : (explored W k cs by_).length = cs.length ∧
    (explored W k cs by_).map (·.score) = deal (scores cs) by_ (W.exploredOrder k cs by_) ∧
    (explored W k cs by_).map (·.prob.join) = W.exploredProbs k cs by_ := by
  have l : (scores cs).length = cs.length := by simp [scores]
  unfold explored World.exploredOrder World.exploredProbs skips
  dsimp only
  rw [l]
  cases alreadyDecoded k cs with
  | true => simp [l, deal_same, Function.comp_def, List.map_const']
  | false =>
    by_cases h : min k.topK cs.length < 2
    · simp [h, l, deal_same, Function.comp_def, List.map_const']
    · simp only [Bool.false_eq_true, ite_false, h, decide_false, Bool.or_false]
      have a : ∀ xs ps : List (Option F), xs.length = ps.length →
          (List.zipWith (fun x p => ({ score := x, prob := .some p } : Gain F)) xs ps).map (·.score) = xs ∧
          (List.zipWith (fun x p => ({ score := x, prob := .some p } : Gain F)) xs ps).map (·.prob.join) = ps := by
        intro xs; induction xs with
        | nil => intro ps h; cases ps <;> simp at h ⊢
        | cons x xs ih => intro ps h; cases ps with
          | nil => simp at h
          | cons p ps => have := ih ps (by simpa using h); simp [this.1, this.2]
      have := a (deal (scores cs) by_ (exploreOrder by_ k.topK ((W.draws k cs by_).map (·.1)))) (probs cs.length (by_.take k.topK) (W.draws k cs by_)) (by
        rw [deal_length, probs_length, l])
      refine ⟨?_, this.1, this.2⟩
      rw [List.length_zipWith, deal_length, probs_length, l, Nat.min_self]

theorem draws_perm (W : World F) (k : Knobs F) (cs : List (Cand F)) (by_ : List Nat) :
    ((W.draws k cs by_).map (·.1)).Perm (List.range (min k.topK by_.length)) := by
  have := drawAll_perm W (logitsOf W.fm (scores cs) k.temperature (by_.take k.topK))
  simpa [World.draws, drawn, logitsOf] using this

theorem exploredOrder_perm (W : World F) (k : Knobs F) (cs : List (Cand F)) (by_ : List Nat) : (W.exploredOrder k cs by_).Perm by_ := by
  unfold World.exploredOrder
  split
  · exact .refl _
  · exact exploreOrder_perm (draws_perm W k cs by_)

/-- **The second stage deals the scores along the explored order**, or panics because of a NaN or a broken metric. -/
theorem exploreStage_run {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm) (b : Blank W) (O : Outside F)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (st : Val F) (cs : List (Cand F)) (hf : cs.length < W.fuel)
    (hl : cs.length < 2 ^ 64) (t : Past F) :
    (¬ (Clean W.fm (scores cs) ∧ W.Quiet) ∧ W.exploreStage O fs st cs t = .panic t) ∨
    ∃ by_ cs', W.exploreStage O fs st cs t = .ok (.list (cs'.map Cand.enc)) t ∧ Dealt W.fm cs cs' by_ (W.exploredOrder k cs by_) ∧
      cs'.map (·.prob) = W.exploredProbs k cs by_ := by
  rcases exploreScore_run hU hN H a cs hf hl [] with ⟨h, e⟩ | ⟨by_, so, e⟩
  · exact .inl ⟨h, stage_panics O _ _ _ _ _ (fun _ => rfl) _ t e⟩
  · obtain ⟨l, x, y⟩ := explored_eq W k cs by_
    refine .inr ⟨by_, _, stage_returns O _ _ Cand.explore _ _ _ (fun _ => rfl) (exploreUpdate_run O b _) cs _ l t e, ⟨so, exploredOrder_perm W k cs by_, ?_, ?_⟩, ?_⟩
    · rw [zip_scores Cand.explore (fun _ _ => rfl) _ _ l, x]
    · exact zip_bare Cand.explore (fun _ _ => rfl) _ _ l
    · have z : ∀ (cs : List (Cand F)) (gs : List (Gain F)), gs.length = cs.length → (List.zipWith Cand.explore cs gs).map (·.prob) = gs.map (·.prob.join) := by
        intro cs; induction cs with
        | nil => intro gs h; cases gs <;> simp at h ⊢
        | cons c cs ih => intro gs h; cases gs with
          | nil => simp at h
          | cons x gs => simp [Cand.explore]; simpa [Cand.explore] using ih gs (by simpa using h)
      rw [z _ _ l, y]

/-! ## Both, behind their switches -/

/-- A stage runs if the parsed `enable` says so. Otherwise the list stays as it is. That is how `StageRunner` picks its scorers. -/
def turn (fm : FloatModel F) (enable : Rs) (self q : Val F) (cs : List (Cand F)) (run : OutcomeProof.M F (Val F)) : OutcomeProof.M F (Val F) :=
  match callFn { fm } "Self" enable [.val self, .val q] [] with
  | .ok (.bool on) _ => if on then run else pure (.list (cs.map Cand.enc))
  | _ => OutcomeProof.stuck "enable"

def World.decodeTurn (W : World F) (O : Outside F) (fs : List (String × Val F)) (st : Val F) (cs : List (Cand F)) : OutcomeProof.M F (Val F) :=
  turn W.fm Src.decodeEnable decoder (queryV fs) cs (W.decodeStage O fs st cs)
def World.exploreTurn (W : World F) (O : Outside F) (fs : List (String × Val F)) (st : Val F) (cs : List (Cand F)) : OutcomeProof.M F (Val F) :=
  turn W.fm Src.exploreEnable explorer (queryV fs) cs (W.exploreStage O fs st cs)

theorem decodeTurn_eq (W : World F) (O : Outside F) {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (st : Val F) (cs : List (Cand F)) :
    W.decodeTurn O fs st cs = if k.decode then W.decodeStage O fs st cs else pure (.list (cs.map Cand.enc)) := by
  unfold World.decodeTurn turn; rw [decodeEnable_run W.fm a]
theorem exploreTurn_eq (W : World F) (O : Outside F) {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (st : Val F) (cs : List (Cand F)) :
    W.exploreTurn O fs st cs = if k.explore then W.exploreStage O fs st cs else pure (.list (cs.map Cand.enc)) := by
  unfold World.exploreTurn turn; rw [exploreEnable_run W.fm a]

/-- **The order that both scorers together deal along**, for scores without a NaN. Only one of them ever does anything. -/
def World.pageOrder (W : World F) (k : Knobs F) (cs : List (Cand F)) : List Nat :=
  if alreadyDecoded k cs then decodeOrder (ranks W.fm (scores cs)) (slots cs)
  else if k.explore then W.exploredOrder k cs (ranks W.fm (scores cs)) else ranks W.fm (scores cs)

theorem picked_none {cs : List (Cand F)} (h : (cs.any fun c => c.slot.isSome) = false) : picked (slots cs) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun i m => ?_
  obtain ⟨s, e⟩ := picked_mem.mp m
  have m := List.mem_of_getElem? e
  obtain ⟨c, mc, e⟩ := List.mem_map.mp m
  have := List.any_eq_false.mp h c mc
  simp [e] at this

theorem clean_perm {fm : FloatModel F} {xs ys : List (Option F)} (p : ys.Perm xs) (h : Clean fm xs) : Clean fm ys := fun x m => h x (p.mem_iff.mp m)

theorem decoded_congr {k : Knobs F} {cs cs' : List (Cand F)} (h : slots cs' = slots cs) : alreadyDecoded k cs' = alreadyDecoded k cs := by
  have e : ∀ cs : List (Cand F), (cs.any fun c => c.slot.isSome) = (slots cs).any Option.isSome := fun cs => by simp [slots, List.any_map, Function.comp_def]
  unfold alreadyDecoded; rw [e, e, h]

theorem explored_congr (W : World F) {k : Knobs F} {cs cs' : List (Cand F)} (h : slots cs' = slots cs) (h' : scores cs' = scores cs) (by_ : List Nat) :
    W.exploredOrder k cs' by_ = W.exploredOrder k cs by_ := by
  have l : cs'.length = cs.length := by simpa [scores] using congrArg List.length h'
  unfold World.exploredOrder skips World.draws
  rw [decoded_congr h, l, h']

/-- Every choice of the switches, for scores without a NaN and metrics that work. The list keeps its posts and its order, and the scores are
dealt along `pageOrder`. -/
theorem page_run_length {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm) (b : Blank W) (O : Outside F)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (st st' : Val F) (cs : List (Cand F)) (hf : cs.length < W.fuel)
    (hl : cs.length < 2 ^ 64) (hc : Clean W.fm (scores cs)) (hq : W.Quiet) (t : Past F) :
    ∃ cs1 cs2, W.decodeTurn O fs st cs t = .ok (.list (cs1.map Cand.enc)) t ∧ W.exploreTurn O fs st' cs1 t = .ok (.list (cs2.map Cand.enc)) t ∧
      cs1.length = cs.length ∧ Dealt W.fm cs cs2 (ranks W.fm (scores cs)) (W.pageOrder k cs) := by
  have so : Sorted W.fm (scores cs) (ranks W.fm (scores cs)) := ⟨ranks_perm _ _, fun _ => rfl⟩
  -- the first turn
  obtain ⟨cs1, e1, d1⟩ : ∃ cs1, W.decodeTurn O fs st cs t = .ok (.list (cs1.map Cand.enc)) t ∧ Dealt W.fm cs cs1 (ranks W.fm (scores cs))
      (if alreadyDecoded k cs then decodeOrder (ranks W.fm (scores cs)) (slots cs) else ranks W.fm (scores cs)) := by
    rw [decodeTurn_eq W O a]
    cases hd : k.decode with
    | false => exact ⟨cs, rfl, so, by simp [alreadyDecoded, hd], by simp [alreadyDecoded, hd, deal_same], rfl⟩
    | true =>
      rcases decodeStage_run hU H b O a st cs hl t with ⟨n, _⟩ | ⟨by_, cs1, e, d, _⟩
      · exact absurd ⟨hc, hq⟩ n
      · rw [d.sorted.clean hc] at d
        refine ⟨cs1, e, ?_⟩
        cases an : cs.any fun c => c.slot.isSome with
        | true => simpa [alreadyDecoded, hd, an] using d
        | false => rw [decodeOrder_none (picked_none an)] at d; simpa [alreadyDecoded, hd, an] using d
  refine ⟨cs1, ?_⟩
  rw [exploreTurn_eq W O a]
  cases he : k.explore with
  | false => exact ⟨cs1, e1, rfl, d1.length, by simpa [World.pageOrder, he] using d1⟩
  | true =>
    rcases exploreStage_run hU hN H b O a st' cs1 (by rw [d1.length]; exact hf) (by rw [d1.length]; exact hl) t with ⟨n, _⟩ | ⟨by_, cs2, e2, d2, _⟩
    · exact absurd ⟨clean_perm d1.multiset hc, hq⟩ n
    · refine ⟨cs2, e1, e2, d1.length, so, ?_, ?_, d2.same.trans d1.same⟩
      · unfold World.pageOrder
        cases alreadyDecoded k cs with
        | true => exact decodeOrder_perm so.nodup fun i => by rw [so.perm.mem_iff, List.mem_range]; simp [scores, slots]
        | false => rw [he]; exact exploredOrder_perm W k cs _
      · have sl := d1.slots
        rw [d2.scores]
        unfold World.pageOrder
        cases ad : alreadyDecoded k cs with
        | true =>
          rw [show W.exploredOrder k cs1 by_ = by_ by simp [World.exploredOrder, skips, decoded_congr sl, ad], deal_same, d1.scores, ad]; rfl
        | false =>
          have s1 : scores cs1 = scores cs := by rw [d1.scores, ad]; exact deal_same _ _
          rw [explored_congr W sl s1, d2.sorted.clean (s1 ▸ hc), s1]; simp [he]

theorem page_run {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm) (b : Blank W) (O : Outside F)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (st st' : Val F) (cs : List (Cand F)) (hf : cs.length < W.fuel)
    (hl : cs.length < 2 ^ 64) (hc : Clean W.fm (scores cs)) (hq : W.Quiet) (t : Past F) :
    ∃ cs1 cs2, W.decodeTurn O fs st cs t = .ok (.list (cs1.map Cand.enc)) t ∧ W.exploreTurn O fs st' cs1 t = .ok (.list (cs2.map Cand.enc)) t ∧
      Dealt W.fm cs cs2 (ranks W.fm (scores cs)) (W.pageOrder k cs) :=
  let ⟨cs1, cs2, e1, e2, _, d⟩ := page_run_length hU hN H b O a st st' cs hf hl hc hq t
  ⟨cs1, cs2, e1, e2, d⟩

/-! ## The published defaults -/

/-- What the four parsed `param!` declarations say. -/
def published (fm : FloatModel F) : List (String × Val F) := featureTable fm
  (.cons Src.enablePageDecodeRerank (.cons Src.enablePageRlExploration (.cons Src.pageRlExplorationTemperature (.cons Src.pageRlExplorationTopK .nil))))

theorem published_eq (fm : FloatModel F) : published fm = [("EnablePageDecodeRerank", .bool false), ("EnablePageRlExploration", .bool false),
    ("PageRlExplorationTemperature", .flt (fm.lit 2 1)), ("PageRlExplorationTopK", usz 64)] := by
  simp [published, featureTable, rust, Src.enablePageDecodeRerank, Src.enablePageRlExploration, Src.pageRlExplorationTemperature, Src.pageRlExplorationTopK, usz]
  rfl

end PageProof
