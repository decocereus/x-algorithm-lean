import ColdStartClosureProof.InCall
import RankerOutcome

/-!
From the cold start to the posts that `VMRanker` gives back. `RankerOutcome` proves that some outcome of the cold start explains the
returned posts. Here it is the outcome of the one call that the stage makes, at the tick at which the stage starts.
-/
namespace ColdStartClosureProof
open OutcomeProof
open Bridge (Rs Val assoc)
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
variable {F : Type} {O : Outside F} {q : Req F} {cs : List (Cand F)} {p : ColdProof.Switches F} {k : Knobs F}

/-- The run of the parsed `apply_with_decisions` that `local_scores` makes: on all posts, with their local weighted scores. -/
abbrev coldRun (O : Outside F) (q : Req F) (cs : List (Cand F)) (t : Nat) : ColdProof.Ans F :=
  ColdProof.coldStartFn O.cold [ColdProof.scorer, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh O q))] t

/-- The promise of that run. -/
abbrev Called (O : Outside F) (q : Req F) (cs : List (Cand F)) (p : ColdProof.Switches F) (t t' : Nat) (o : ColdProof.Outcome F) : Prop :=
  InCall O.cold p q.full (cs.map Cand.full) (cs.map (weigh O q)) t t' o

/-- The tactic `steps` of `OutcomeProof/Laws.lean`. `StageProof/Order.lean` has another tactic with that name, both are imported here,
and Lean would take the other one. -/
local macro "outcome_steps" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [↓OutcomeProof.lazyBind, ↓OutcomeProof.lazyNext, outcome, -bind_pure_comp, -bind_assoc, -pure_bind, $l,*])

/-- `OutcomeProof.local_run`, with the call and its ticks. -/
theorem local_in_call (h : ColdProof.Laws O.cold) (b : Built) (tb : ColdProof.Table q.base.params p)
    (hf : ColdProof.Counts (cs.map Cand.full)) (t : Past F) :
    ∃ o t', coldRun O q cs t.tick = .ok o.enc t' ∧ Called O q cs p t.tick t' o ∧
    localFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t =
      .ok (.struct "LocalScores" [("weighted", ColdProof.flts (cs.map (weigh O q))), ("cold_start", o.enc)]) { t with tick := t' } := by
  have w : localFn O [b.enc, q.enc, .list (cs.map Cand.enc)] = (do
      let v ← OutcomeProof.lift (ColdProof.coldStartFn O.cold) [ColdProof.scorer, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh O q))]
      pure (.struct "LocalScores" [("weighted", ColdProof.flts (cs.map (weigh O q))), ("cold_start", v)])) := by
    unfold localFn Src.localScores
    outcome_steps []
    rw [mapF_pure _ Cand.enc (fun c => .flt (weigh O q c)) cs]
    · outcome_steps [ColdProof.flts, Function.comp_def]
      refine after _ fun v => ?_
      outcome_steps [ColdProof.flts, Function.comp_def]
    · intro c _
      cases a : c.weighted <;> cases b : O.multiplicative q.enc <;> outcome_steps [a, b, weigh]
  obtain ⟨o, t', run, c⟩ := cold_start_in_call O.cold h (q := q.full) tb (cs.map Cand.full) (cs.map (weigh O q)) (by simp) hf t.tick
  have run : coldRun O q cs t.tick = .ok o.enc t' := by rw [List.map_map] at run; exact run
  refine ⟨o, t', run, c, ?_⟩
  have run' : OutcomeProof.lift (ColdProof.coldStartFn O.cold) [ColdProof.scorer, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh O q))] t =
      .ok o.enc { t with tick := t' } := lift_ok _ _ t run
  rw [w]
  show M.bind _ _ t = _
  unfold M.bind
  rw [run']; rfl

/-- `OutcomeProof.stage_run` for a given run of `score`. -/
theorem stage_rest (b : Built) (o : ColdProof.Outcome F) (st : Val F) {t : Past F} {t' : Nat}
    (run : scoreFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t =
      ((fun out => .list (out.map fun c => okV c.enc)) <$> scoreM O b q k cs o) { t with tick := t' }) :
    stageFn O (scoreFn O) (updateFn O Src.update) b.enc q.enc st (cs.map Cand.enc) t =
      ((fun out => .list ((List.zipWith Cand.keep cs out).map Cand.enc)) <$> scoreM O b q k cs o) { t with tick := t' } := by
  have en := scoreM_ensures O b q k cs o { t with tick := t' }
  show M.bind _ _ t = M.bind _ (fun a => M.pure _) _
  have run' : scoreFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t = _ := run
  rw [show (fun out => Val.list (out.map fun c => okV c.enc)) <$> scoreM O b q k cs o =
    (M.bind (scoreM O b q k cs o) fun out => M.pure (.list (out.map fun c => okV c.enc))) from rfl] at run'
  unfold M.bind at run' ⊢
  rw [run_run O _ _ _ _ (fun vs => b_ours b vs), run']
  cases e : scoreM O b q k cs o { t with tick := t' } with
  | ok out h' =>
    rw [e] at en
    obtain ⟨ls, r, rfl⟩ := en
    simp only [M.pure, List.length_map, answer_length, ite_true]
    have u := update_all_run O Cand.enc Cand.enc (updateFn O Src.update) Cand.keep b.enc (update_run O b.enc) cs
      ((answer O q cs o ls r).map .ok)
    rw [List.map_map] at u
    rw [show (fun c : Cand F => okV c.enc) = result Cand.enc ∘ Except.ok from rfl, u]
    rw [List.length_map, answer_length, List.drop_length, List.append_nil, List.zipWith_map_right]
    rfl
  | panic _ => rfl
  | never _ => rfl
  | stuck _ => rw [e] at en

/-- **The stage and its cold start.** The first line is the call. The last is that every returned post is explained by its outcome. -/
theorem stage_in_call (S : RankerOutcome.Setting O q cs p k) (b : Built) (st : Val F) (t : Past F) :
    ∃ o t₁, coldRun O q cs t.tick = .ok o.enc t₁ ∧ Called O q cs p t.tick t₁ o ∧
      (RankerOutcome.stage O b q cs st t).Sat fun v => ∃ cs' reply, v = .list (cs'.map Cand.enc) ∧ RankerOutcome.Kept O q cs o reply cs' := by
  obtain ⟨o, t₁, call, c, run⟩ := local_in_call S.laws b S.cold S.counts t
  have scored := score_rest O b q cs o (ColdStartSelection.rank_small O.cold (q := q.full) S.cold c.base) S.knobs
    (by simpa using c.base.length) t t₁ run
  refine ⟨o, t₁, call, c, ?_⟩
  unfold RankerOutcome.stage
  rw [stage_rest b o st scored]
  have en := scoreM_ensures O b q k cs o { t with tick := t₁ }
  refine sat_map ?_
  cases e : scoreM O b q k cs o { t with tick := t₁ } <;> rw [e] at en
  · obtain ⟨ls, r, rfl⟩ := en
    exact ⟨_, r, rfl, RankerOutcome.kept_answer (RankerOutcome.scored_each c.base) ls r⟩
  · trivial
  · trivial
  · exact en

/-! ## The rank of a returned post -/

theorem liftOf_some {o : ColdProof.Outcome F} {i r : Nat} : liftOf o i = some r ↔ o.lift = some (i, r) := by
  unfold liftOf
  cases o.lift with
  | none => simp
  | some l =>
    obtain ⟨j, s⟩ := l
    by_cases e : j = i <;> simp [e]

/-- What the returned posts `cs'` say about the lift. `t₀` and `t₁` are the ticks at which the cold start began and returned. -/
structure Ranked (O : Outside F) (q : Req F) (cs : List (Cand F)) (p : ColdProof.Switches F) (o : ColdProof.Outcome F) (t₀ t₁ : Nat)
    (cs' : List (Cand F)) : Prop where
  /-- At most one returned post has a rank. -/
  one : ∀ (i j : Nat) (c d : Cand F) (r s : Nat), cs'[i]? = some c → cs'[j]? = some d → c.lift = some r → d.lift = some s → i = j
  /-- A returned post with a rank is the post that was at this place before. It passed every gate at an age of the call. The rank
  is in the drawn range, and it is the place whose score was the target. -/
  every : ∀ (i : Nat) (c' : Cand F) (r : Nat), cs'[i]? = some c' → c'.lift = some r → ∃ c u a, cs[i]? = some c ∧ Same c c' ∧
    t₀ ≤ u ∧ u < t₁ ∧ O.cold.age u c.id = some a ∧
    ColdProof.gates O.cold p q.base.understood_languages (cs.map (weigh O q)) c.full i (some a) = true ∧
    q.base.topic_ids = [] ∧ p.enabled = true ∧ ColdProof.slotLo p cs.length ≤ r ∧ r < ColdProof.slotHi p cs.length ∧
    o.scores[i]? = some (O.cold.fm.max (ColdProof.nth O.cold (cs.map (weigh O q)) i)
      (ColdProof.nth O.cold (ColdProof.ranked O.cold (cs.map (weigh O q))) r))
  /-- The recorded lift is not lost on the way. -/
  arrives : ∀ i r, o.lift = some (i, r) → ∃ c', cs'[i]? = some c' ∧ c'.lift = some r

theorem kept_at {o : ColdProof.Outcome F} {reply : Option (List (Row F))} {cs' : List (Cand F)} (K : RankerOutcome.Kept O q cs o reply cs')
    {i : Nat} {c' : Cand F} (e : cs'[i]? = some c') : ∃ c, cs[i]? = some c ∧ Same c c' ∧ At O q cs o reply i c c' := by
  have lt : i < cs.length := by rw [← K.length]; exact (List.getElem?_eq_some_iff.mp e).1
  obtain ⟨d, e', s, a⟩ := K.each i cs[i] (List.getElem?_eq_getElem lt)
  rw [e] at e'
  cases e'
  exact ⟨cs[i], List.getElem?_eq_getElem lt, s, a⟩

theorem kept_ranked {o : ColdProof.Outcome F} {t₀ t₁ : Nat} {reply : Option (List (Row F))} {cs' : List (Cand F)}
    (C : Called O q cs p t₀ t₁ o) (K : RankerOutcome.Kept O q cs o reply cs') : Ranked O q cs p o t₀ t₁ cs' := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j c d r s hi hj lr ls
    obtain ⟨_, _, _, a⟩ := kept_at K hi
    obtain ⟨_, _, _, b⟩ := kept_at K hj
    have x := liftOf_some.mp (a.lift.symm.trans lr)
    have y := liftOf_some.mp (b.lift.symm.trans ls)
    exact congrArg Prod.fst (Option.some.inj (x.symm.trans y))
  · intro i c' r hi lr
    obtain ⟨c, hc, s, a⟩ := kept_at K hi
    have l := liftOf_some.mp (a.lift.symm.trans lr)
    obtain ⟨d, u, hd, lo, up, g⟩ := C.passed i r l
    obtain ⟨tp, en, rl, rh, _, _, new⟩ := C.base.lifted i r l
    rw [List.getElem?_map, hc, Option.map_some] at hd
    have e : d = c.full := (Option.some.inj hd).symm
    subst e
    rw [List.length_map] at rl rh
    obtain ⟨_, _, _, _, ⟨n, hn, _⟩, _⟩ := (ColdStartSelection.gates_iff O.cold).mp g
    rw [hn] at g
    exact ⟨c, u, n, hc, s, lo, up, hn, g, tp, en, rl, rh, new⟩
  · intro i r l
    have lt := (C.base.lifted i r l).2.2.2.2.1
    rw [List.length_map] at lt
    obtain ⟨c', e, _, a⟩ := K.each i cs[i] (List.getElem?_eq_getElem lt)
    exact ⟨c', e, a.lift.trans (liftOf_some.mpr l)⟩
end ColdStartClosureProof
