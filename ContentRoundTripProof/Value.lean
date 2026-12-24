import ContentRoundTripProof.Trip

/-!
The round with a config, where the value model and content dedup are the parsed texts.

The conditions on the server are those of `RoundTripProof.Valued`, and `Deduping` is about content dedup and the two stages beside it. `RoundTripProof.Steady.still`, that content dedup changes nothing, is gone: what it does
is computed from the request of the run.
-/
namespace ContentRoundTripProof
open Bridge (Val FloatModel UnitOrdered)
open Bridge.Machine (Reads Totals ctxS SortableOn)
open ReplyPathProof (order sentBack Switches filled debiasV Even)
open RoundTripProof (Site Message Client Reached Posted Valued)
open ContentReplyProof (Repeats Idle keys valued answer)
open ContentProof (cleared)
open RequestPathProof (Elsewhere Marks Flags Ask Extras Sent Reads' Rest paired)
open LocalValueProof (Holds Drawn Item Pool itemsOf Asks rankerOut farInputs far_each rankS ranker_lengths)
open ForYou.Scoring (Arith Post' Libm)
open OutcomeProof (Req Cand Row Built Past Event)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : Elsewhere α}
  {marks : List (Val α) → List (Event α) → Nat → Marks} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)}
  {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α} {K : LocalValueProof.Knobs α} {sw : Switches α} {w : α} {x : Bool} {rules : Nat → α}
  {head : ForYou.Scoring.Cand α → List (String × α × α)}

/-! ## 1. The service -/

/-- **Content dedup is on, and the two stages around it are not**: negativity demotion is off, and the critic does nothing. `finite` is about the model of the numbers: `is_finite` is that of `Scoring.lean`. -/
structure Deduping (fm : FloatModel α) (sw : Switches α) : Prop where
  dedup : sw.dedup = true
  demotion : sw.demotion = false
  critic : Idle fm sw
  finite : fm.finite = Arith.fin

/-- The rows that the service sends back for `R`: those of the value model for the pool `is`, after the rule of content dedup for the posts of `R`. -/
def rowsFor (fm : FloatModel α) (m : Libm α) (K : LocalValueProof.Knobs α) (md5 : Bool) (w : α) (x : Bool) (rules : Nat → α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (is : List (Item α)) (R : Message α) : List (Row α) := answer fm md5 (some (valued m K w x rules is head R)) R

/-- The value model has one number of each kind for each post. -/
theorem valued_even {is : List (Item α)} {R : Message α} (n : is.length = R.rows.length) : Even (some (valued m K w x rules is head R)) R.rows.length := by
  obtain ⟨l1, l2⟩ := ranker_lengths m K (ctxS w) x (some rules) is
  refine ⟨?_, ?_, ?_⟩
  · intro v e; cases e; exact l1.trans n
  · intro v e; cases e; exact l2.trans n
  · intro v h e eh; cases e
    show h.length = _
    have eh : (if R.topHeads then some ((farInputs K x (some rules) is).map head) else none) = some h := eh
    split at eh
    · cases eh; rw [List.length_map, far_each, List.length_map]; exact n
    · cases eh

/-- **The parsed service on the request that `score` sent.** `R` is any request that is about the candidates. Nothing is assumed about repeats among them. -/
theorem content_serves (Rd : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) {s : Site α} (V : Valued fm s a f K sw w x rules head) (D : Deduping fm sw)
    {n : Option Int} (Q : Reads' q f a) (A : Asks q K n) (len : ps.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) {o : ColdProof.Outcome α} (scored : o.scores.length = cs.length)
    (lifts : ∀ l, o.lift = some l → l.2 < 2 ^ 32) (user : a.user < 2 ^ 64) (small : cs.length < 2 ^ 32)
    (off : fm.le K.sigma (fm.lit 0 1) = true) (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (authors : ∀ y, (ps.map (·.1.author_id)).count y < 128)
    {ts : List (Option (Val α))} {ls : List (OutcomeProof.Label α)} {mk : Nat → Marks} {R : Message α} (S : Sent E f a q cs ps o ts ls mk R)
    (sorts : let far := farInputs K x (some rules) (itemsOf (paired ps R) o)
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K))))
    (logs : ∃ l, s.around.sorts order ((rowsFor fm m K sw.md5 w x rules head (itemsOf (paired ps R) o) R).map Row.enc) = .ok l) :
    serve fm s R.seen = .ok (sentBack (rowsFor fm m K sw.md5 w x rules head (itemsOf (paired ps R) o) R), [none, none]) := by
  obtain ⟨H, link, hw, hs, hd, hr, hh, now⟩ := V.host
  obtain ⟨t, c, ht, full, has, tab, ctx⟩ := V.table
  have ot := S.others
  have e1 : R.viewerId = a.user := (congrArg RequestPathProof.Request.viewerId ot).trans rfl
  have e2 : R.viewer = a.viewer := (congrArg RequestPathProof.Request.viewer ot).trans rfl
  have e3 : R.topicRequest = !a.topicIds.isEmpty := (congrArg RequestPathProof.Request.topicRequest ot).trans rfl
  have e4 : R.allHeads = RequestPathProof.exact f a := (congrArg RequestPathProof.Request.allHeads ot).trans rfl
  have rt : ContentReplyProof.tableFor s.outside R = t := by unfold ContentReplyProof.tableFor; rw [e2]; exact ht
  have W : ContentReplyProof.Values fm m s.outside H s.server R K sw w x (itemsOf (paired ps R) o) head := {
    link := link
    weights := hw
    scores := hs
    debias := hd
    heads := by rw [e4]; exact hh
    config := V.config
    no_dpp := by rw [V.no_dpp] <;> rfl
    full := by rw [rt]; exact full
    has := by rw [rt]; exact has
    context := ⟨c, by rw [rt]; exact tab, by rw [e3, ← ctx]; cases a.topicIds.isEmpty <;> rfl⟩
    demotion := D.demotion
    critic := D.critic
    dedup := D.dedup
    sigma := off
    pool := S.rows len scored hold K (RequestPathProof.same_mode Q A)
    viewer := by rw [e1]; exact user
    now := by
      show 0 ≤ ((R.viewer.map (·.now)).getD (H.clock : Int)) ∧ ((R.viewer.map (·.now)).getD (H.clock : Int)) < 2 ^ 63
      rw [e2]; exact now
    size := by rw [S.length]; exact small
    pre := pre
    diversity := div
    authors := by rw [S.authors len]; exact authors
    lifts := RequestPathProof.lifts_small lifts
    sorts := by rw [hr]; exact sorts }
  have Z := ContentReplyProof.values_set Rd T h01 W (debiasV s.around)
  rw [hr] at Z
  exact method_answers V.permit (ContentReplyProof.rank_dedups D.finite T Z) logs

/-- The rows have the ids of the candidates, in order. -/
theorem rows_for_ids (len : ps.length = cs.length) (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) {o : ColdProof.Outcome α} {md5 : Bool}
    {ts : List (Option (Val α))} {ls : List (OutcomeProof.Label α)} {mk : Nat → Marks} {R : Message α} (S : Sent E f a q cs ps o ts ls mk R) :
    (rowsFor fm m K md5 w x rules head (itemsOf (paired ps R) o) R).map (·.id) = cs.map Cand.id := by
  have n1 := S.length
  have ni : (itemsOf (paired ps R) o).length = R.rows.length := by rw [n1]; simp [itemsOf, S.paired_length len]
  refine (ContentReplyProof.answer_each (valued_even ni)).2.trans ?_
  show (R.rows.map ContentReplyProof.posted).map (·.2.tweet_id) = _
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map]
  cases hc : cs[i]? with
  | none =>
    have : R.rows[i]? = none := by rw [List.getElem?_eq_none_iff] at hc ⊢; omega
    rw [this] <;> rfl
  | some c =>
    obtain ⟨r, hr, e, -⟩ := S.ids len hold hc
    rw [hr]; exact congrArg some e

/-! ## 2. The whole run -/

/-- **What a post ends with.** `y` is the post after the stage. `s` and `v` are the final and the weighted score of the ranker's value model for it. A post that repeats a better one ends with 0, every other post
with `s`, and both with `v`. -/
structure Ends (fm : FloatModel α) (again : Prop) (s v : α) (y : Cand α) : Prop where
  weighted : y.weighted = some v
  taken : again → y.score = some (fm.lit 0 1)
  stays : ¬again → y.score = some s

/-- **What every post ends with**, post by post. `scores` and `weighted` are those of the ranker's value model, and `rs` are the posts of the request as the ranker reads them. -/
def Each (fm : FloatModel α) (md5 : Bool) (cs cs' : List (Cand α)) (rs : List (ForYou.Scoring.RankCand α)) (scores weighted : List α) : Prop :=
  ∀ i c, cs[i]? = some c → ∃ y s v, cs'[i]? = some y ∧ y.id = c.id ∧ scores[i]? = some s ∧ weighted[i]? = some v ∧ Ends fm (Repeats md5 rs (scores.map some) i) s v y

/-- **There and back, with content dedup.** -/
theorem content_round (Rd : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) {n : Option Int} (A : Asks q K n)
    (V : ∀ vs past, (at' vs past).down = none → Valued fm (at' vs past) a f K sw w x rules head) (D : Deduping fm sw) (user : a.user < 2 ^ 64) (small : cs.length < 2 ^ 32)
    (off : fm.le K.sigma (fm.lit 0 1) = true) (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (authors : ∀ y, (ps.map (·.1.author_id)).count y < 128) (b : Built) (st : Val α) (t : Past α)
    (N : ∀ o R, RankerOutcome.Local (Live fm at' M E marks) q cs p o → Drawn (Live fm at' M E marks) q cs t o → Posted fm at' M E marks q f a cs ps b o R →
      let is := itemsOf (paired ps R) o
      let far := farInputs K x (some rules) is
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K))) ∧
      ∀ vs past, (at' vs past).down = none → ∃ l, (at' vs past).around.sorts order ((rowsFor fm m K sw.md5 w x rules head is R).map Row.enc) = .ok l) :
    ∃ o R cs' t', RankerOutcome.Local (Live fm at' M E marks) q cs p o ∧ Drawn (Live fm at' M E marks) q cs t o ∧
      let is := itemsOf (paired ps R) o
      let out := rankerOut m K (ctxS w) x (some rules) is
      Trip fm at' M E marks q f a cs ps k b st t o R (rowsFor fm m K sw.md5 w x rules head is R) cs' t' ∧ Pool cs o is ∧ cs'.map Cand.id = cs.map Cand.id ∧
      cs'.map Cand.score = (filled fm (cleared sw.md5 (keys R) (out.scores.map some))).map some ∧ cs'.map Cand.weighted = out.weighted.map some ∧
      Each fm sw.md5 cs cs' (keys R) out.scores out.weighted := by
  have Set : RankerOutcome.Setting (Live fm at' M E marks) q cs p k := setting_any (M := M) (E := E) (marks := marks) _ _ _ _ C.setting
  -- the outcome of the cold start is fixed first, so that the rows are a function of the request alone
  obtain ⟨o0, t0, first, L0⟩ := ColdStartSelection.contract (Live fm at' M E marks).cold Set.laws (q := q.full) Set.cold (cs.map Cand.full)
    (cs.map (OutcomeProof.weigh (Live fm at' M E marks) q)) (by simp) Set.counts t.tick
  rw [List.map_map] at first
  have D0 : Drawn (Live fm at' M E marks) q cs t o0 := ⟨t0, first⟩
  obtain ⟨o, R, cs', t', L, Dr, r⟩ := closed C U b st t (fun R => rowsFor fm m K sw.md5 w x rules head (itemsOf (paired ps R) o0) R) (by
    intro o R L Dr sent
    have ⟨ts, ls, mk, _, _, s⟩ := sent
    obtain rfl := D0.one Dr
    refine ⟨rows_for_ids C.length C.holds s, fun vs past u => ?_⟩
    obtain ⟨n1, n2⟩ := N _ R L Dr sent
    exact content_serves Rd T h01 (V vs past u) D C.reads A C.length C.holds (RankerOutcome.scored_each L)
      (fun l => ColdStartSelection.rank_small (Live fm at' M E marks).cold (q := q.full) Set.cold L l.1 l.2) user small off pre div authors s n1 (n2 vs past u))
  obtain rfl := D0.one Dr
  obtain ⟨ts, ls, mk, _, _, s⟩ := r.sent
  have n0 := RankerOutcome.scored_each L
  have ni : (itemsOf (paired ps R) o0).length = R.rows.length := by rw [s.length]; simp [itemsOf, s.paired_length C.length]
  obtain ⟨l1, l2⟩ := ranker_lengths m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)
  have Ev := valued_even (m := m) (K := K) (w := w) (x := x) (rules := rules) (head := head) ni
  have es := scores_back r C.once
  have ew : cs'.map Cand.weighted = (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).weighted.map some :=
    weighted_back r C.once (ContentReplyProof.answer_weighted (fm := fm) (md5 := sw.md5) Ev)
  refine ⟨o0, R, cs', t', L, Dr, r, s.pool C.length n0 C.holds, r.kept.ids, ?_, ew, ?_⟩
  · refine es.trans ?_
    have h := congrArg (List.map some) (ContentReplyProof.answer_scores (fm := fm) (md5 := sw.md5) Ev)
    rw [List.map_map] at h
    exact h
  · intro i c hc
    obtain ⟨y, z, hy, hz, -, id, ys, yw⟩ := from_row r C.once hc
    have li : i < R.rows.length := by rw [s.length]; exact (List.getElem?_eq_some_iff.mp hc).1
    have hr := List.getElem?_eq_getElem li
    have g1 : i < (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).scores.length := by omega
    have g2 : i < (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).weighted.length := by omega
    have h1 := List.getElem?_eq_getElem (l := (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).scores) (i := i) g1
    have h2 := List.getElem?_eq_getElem (l := (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).weighted) (i := i) g2
    have hb : (ReplyPathProof.before (some (valued m K w x rules (itemsOf (paired ps R) o0) head R)) (ContentReplyProof.posts R))[i]? =
        some (some (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).scores[i]) := by
      show ((rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).scores.map some)[i]? = _
      rw [List.getElem?_map, h1] <;> rfl
    obtain ⟨cut, keep⟩ := ContentReplyProof.row_is (fm := fm) (md5 := sw.md5) T hr hb
    refine ⟨y, _, _, hy, id, h1, h2, ?_, fun g => ?_, fun g => ?_⟩
    · have col : (cs'.map Cand.weighted)[i]? = ((rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).weighted.map some)[i]? := by rw [ew]
      rw [List.getElem?_map, List.getElem?_map, hy, h2] at col
      exact Option.some.inj col
    · have e := Option.some.inj (hz.symm.trans (cut g))
      rw [ys, e] <;> rfl
    · have e := Option.some.inj (hz.symm.trans (keep g))
      rw [ys, e] <;> rfl

end ContentRoundTripProof
