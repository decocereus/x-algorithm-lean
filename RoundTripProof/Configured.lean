import RoundTripProof.Copy
import RequestPathProof.Compute
import ReplyPathProof.Home

/-!
The round with a service that has a config, no DPP and no debias, for the message of the home mixer.

The conditions on the numbers are those of `LocalValue.ranker_source`. That the request holds the pool of the home mixer is not among them: `Sent.rows` gives it.
-/
namespace RoundTripProof
open Bridge (Rs Val FloatModel assoc optV)

section
open RequestPathProof (Reads' context_read inputs_read entry_message plainContext)
open ScoringInputs
open LocalValueProof
open ReplyPathProof (outOf)
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV Inputs UnitOrdered plainCtx)
open ForYou.Scoring (Arith Libm Cand)
open Bridge.Machine hiding baseM
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- `RequestPathProof.stage_read` with the reported heads, with the same proof. -/
theorem stage_full (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) (H : ScoringInputs.Host α) (hw : H.weights = rankerWeights fm)
    (hs : H.scores = rankerScores fm) (hd : H.debias = none) {t : List (String × Val α)} {K : Knobs α} (S : Full t K)
    (off : fm.le K.sigma (fm.lit 0 1) = true) {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x)
    (q : Message α) (is : List (Item α)) (hr : q.req.candidates.map (·.2) = rows K is) (D : Val α) (on : Bool)
    (hv : List (String × α × α) → Val α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool q.allHeads] = .ok (hv (head c), [none, none, none]))
    (hid : q.viewerId < 2 ^ 64) (hnow : 0 ≤ q.req.now H.clock ∧ q.req.now H.clock < 2 ^ 63) (hl : q.rows.length < 2 ^ 32) (o : α)
    (hc : (if q.topicRequest then { effective_oon_weight := p.topic_oon } else plainContext p) = ctxS o)
    (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (hn : ∀ a, (is.map (·.post.author_id)).count a < 128) (hlift : ∀ i ∈ is, ∀ k, i.lift = some k → k < 2 ^ 32)
    (sorts : let far := farInputs K x (if on then some H.rules else none) is
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))) :
    ScoringInputs.computeFn fm H [q.seen, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV on, .bool true, D] =
      .ok (.some (ScoringInputs.outputV hv (outOf m K (ctxS o) x (if on then some H.rules else none) is q.topHeads head)), [none, none, none, none, none]) := by
  have e2 := context_read R ht q H.clock hid hnow
  have e4 := inputs_read R ht q (rankW fm K) (by omega)
  rw [hc] at e2
  have hr' : ReqHas _ q.req := ⟨show Bridge.assoc "viewer_id" (match q.enc with | .struct _ fs => fs | _ => []) = _ from by simp [RequestPathProof.Request.enc, RequestPathProof.Request.req, sir],
    by simp [RequestPathProof.Request.enc, RequestPathProof.Request.req, sir], by simp [RequestPathProof.Request.enc, RequestPathProof.Request.req, sir]⟩
  generalize hR : q.req = r at *
  have hl : r.candidates.length < 2 ^ 32 := by rw [← hR]; simpa [RequestPathProof.Request.req] using hl
  have hall : q.allHeads = r.include_all_heads := by rw [← hR]; rfl
  rw [hall] at hh
  have prep : ScoringInputs.prepared (rankW fm K) x (if on then some H.rules else none) r = farInputs K x (if on then some H.rules else none) is := by
    unfold ScoringInputs.prepared farInputs; rw [rank_reads R, hr]
  have w : H.weights [ScoringInputs.paramsV t, u64 r.viewer_id] = .ok ((rankW fm K).enc, [none, none]) := by
    rw [hw]; unfold rankerWeights ScoringInputs.linked ScoringInputs.paramsV
    rw [weights_from_params_run S off]; rfl
  have e4 : candidateFn fm [q.seen, paramsV t, (rankW fm K).enc] = .ok (candsV (r.candidates.map fun c =>
      ForYou.Scoring.candInput (toW (rankW fm K)) x c.2), [none, none, none]) := by rw [e4, ← hR]; simp only [RequestPathProof.Request.req, candsV, List.map_map]; rfl
  have run := entry_message R H (V := q.seen) rfl (ctxS o) r (rankW fm K) D on hv hr' e2 e4 w hl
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
      rw [hs]
      unfold rankerScores ScoringInputs.linked
      have e1 : ScoringInputs.candsV far = .list ((far.map ScoringInputs.ofC).map Inputs.enc) := by
        unfold ScoringInputs.candsV; rw [List.map_map]; rfl
      have e2 : ScoringInputs.ctxV (ctxS o) = plainCtx o := rfl
      rw [e1, e2, text]; rfl) hh
  rw [prep, hd] at run
  rw [run]
  have ht : q.topHeads = r.include_top_heads := by rw [← hR]; rfl
  rw [ht]
  unfold ScoringInputs.finish outOf; simp only [Option.isNone_none, Bool.or_true, ite_true, Option.getD_none]
  generalize ScoringInputs.cached (rankW fm K) (farInputs K x _ is) = z
  cases z <;> cases r.include_top_heads <;> rfl
end

open ReplyPathProof
open RequestPathProof (Elsewhere Marks Flags Ask Extras Sent Typed Reads' Rest paired plainContext)
open LocalValueProof (Holds Drawn Item Pool itemsOf Asks rankerOut farInputs rankS rankW rankerWeights rankerScores Full ranker_lengths)
open ForYou.Scoring (Arith Post' Libm VmOut)
open Bridge.Machine (Reads Totals ctxS SortableOn)
open OutcomeProof hiding copies Reads plain
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : Elsewhere α}
  {marks : List (Val α) → List (Event α) → Nat → Marks} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)}
  {p : ColdProof.Switches α} {k : Knobs α} {K : LocalValueProof.Knobs α}

/-- Rows with the ids of the candidates, in order: each candidate takes the row at its own place. -/
theorem own_row {rows : List (Row α)} (ids : rows.map (·.id) = cs.map Cand.id) (nd : (cs.map Cand.id).Nodup) {i : Nat} {c : Cand α} (hc : cs[i]? = some c) :
    ∃ r, rows[i]? = some r ∧ r.id = c.id ∧ rowAt cs (some rows) i c = some r := by
  have len : rows.length = cs.length := by simpa using congrArg List.length ids
  have at_ : ∀ j : Nat, rows[j]?.map (·.id) = cs[j]?.map Cand.id := fun j => by have := congrArg (·[j]?) ids; simpa using this
  have e : List.zipWith (fun (c : Cand α) (r : Row α) => { r with id := c.id }) cs rows = rows := by
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_zipWith]
    have h := at_ j
    cases hr : rows[j]? with
    | none => cases cs[j]? <;> rfl
    | some r =>
      rw [hr] at h
      cases hd : cs[j]? with
      | none => rw [hd] at h; cases h
      | some d => rw [hd] at h; simp only [Option.map_some, Option.some.injEq] at h; simp only [← h]
  obtain ⟨r, hr, row⟩ := LocalValueProof.last_of nd (fun c (r : Row α) => { r with id := c.id }) (fun _ _ => rfl) rows len hc
  rw [e] at row
  have h := at_ i
  rw [hr, hc] at h
  simp only [Option.map_some, Option.some.injEq] at h
  exact ⟨r, hr, h, by rw [row, ← h]⟩

/-- **A server with a config** and no DPP, that has a permit. Its value model is the parsed one with the parsed weights and scorer and without debias.
`w` is the weight for posts out of network and `rules` are the author rules. The conditions are about the server, the viewer and the clock. -/
structure Valued (fm : FloatModel α) (s : Site α) (a : Ask α) (f : Flags) (K : LocalValueProof.Knobs α) (sw : Switches α) (w : α) (x : Bool) (rules : Nat → α)
    (head : ForYou.Scoring.Cand α → List (String × α × α)) : Prop where
  permit : s.around.permit = true
  config : s.server.config = true
  no_dpp : s.server.dpp = none
  host : ∃ H : ScoringInputs.Host α, s.outside.compute = ScoringInputs.computeFn fm H ∧ H.weights = rankerWeights fm ∧ H.scores = rankerScores fm ∧ H.debias = none ∧
    H.rules = rules ∧ (∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool (RequestPathProof.exact f a)] = .ok (headsV (head c), [none, none, none])) ∧
    let z := (a.viewer.map (·.now)).getD (H.clock : Int); 0 ≤ z ∧ z < 2 ^ 63
  /-- The parameters for the viewer context that was sent, or the anonymous ones. They are the switches of `K`, which the home mixer has too. -/
  table : ∃ t c, (match a.viewer with | some v => s.outside.resolve v.sent | none => s.outside.anonymous) = t ∧ Full t K ∧ Has t sw ∧ ScoringInputs.Table t c x ∧
    (if a.topicIds.isEmpty then plainContext c else { effective_oon_weight := c.topic_oon }) = ctxS w

/-- What is assumed of the numbers of one pool, at one server. -/
structure Steady (fm : FloatModel α) (m : Libm α) (s : Site α) (K : LocalValueProof.Knobs α) (sw : Switches α) (w : α) (x : Bool) (rules : Nat → α) (is : List (Item α)) : Prop where
  sorts : let far := farInputs K x (some rules) is
    SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))
  /-- Demotion, content dedup and the critic change nothing. -/
  still : chain fm s.outside (some sw) ((rankerOut m K (ctxS w) x (some rules) is).scores.map some) = .ok ((rankerOut m K (ctxS w) x (some rules) is).scores.map some)

/-- The rows that such a server sends back. -/
def valueRows (m : Libm α) (K : LocalValueProof.Knobs α) (w : α) (x : Bool) (rules : Nat → α) (head : ForYou.Scoring.Cand α → List (String × α × α)) (is : List (Item α)) (R : Message α) :
    List (Row α) := scoredRows (outOf m K (ctxS w) x (some rules) is R.topHeads head) (posts R)

/-- **The parsed service with a config, on the request that `score` sent.** `R` is any request that is about the candidates. -/
theorem valued_serves (Rd : Reads fm m) (T : Totals fm) (h01 : Bridge.UnitOrdered fm) {s : Site α} {sw : Switches α} {w : α} {x : Bool} {rules : Nat → α}
    {head : ForYou.Scoring.Cand α → List (String × α × α)} (V : Valued fm s a f K sw w x rules head) {n : Option Int} (Q : Reads' q f a) (A : Asks q K n) (len : ps.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) {o : ColdProof.Outcome α} (scored : o.scores.length = cs.length)
    (lifts : ∀ l, o.lift = some l → l.2 < 2 ^ 32) (user : a.user < 2 ^ 64) (small : cs.length < 2 ^ 32)
    (off : fm.le K.sigma (fm.lit 0 1) = true) (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (authors : ∀ y, (ps.map (·.1.author_id)).count y < 128)
    {ts : List (Option (Val α))} {ls : List (Label α)} {mk : Nat → Marks} {R : Message α} (S : Sent E f a q cs ps o ts ls mk R)
    (N : Steady fm m s K sw w x rules (itemsOf (paired ps R) o))
    (logs : ∃ l, s.around.sorts order ((valueRows m K w x rules head (itemsOf (paired ps R) o) R).map Row.enc) = .ok l) :
    s.serve fm R.seen = .ok (sentBack (valueRows m K w x rules head (itemsOf (paired ps R) o) R), [none, none]) := by
  obtain ⟨H, link, hw, hs, hd, hr, hh, now⟩ := V.host
  obtain ⟨t, c, ht, full, has, tab, ctx⟩ := V.table
  have ot := S.others
  have e1 : R.viewerId = a.user := (congrArg RequestPathProof.Request.viewerId ot).trans rfl
  have e2 : R.viewer = a.viewer := (congrArg RequestPathProof.Request.viewer ot).trans rfl
  have e3 : R.topicRequest = !a.topicIds.isEmpty := (congrArg RequestPathProof.Request.topicRequest ot).trans rfl
  have e4 : R.allHeads = RequestPathProof.exact f a := (congrArg RequestPathProof.Request.allHeads ot).trans rfl
  have pool := S.rows len scored hold K (RequestPathProof.same_mode Q A)
  have run := stage_full Rd T h01 H hw hs hd full off tab R _ pool (debiasV s.around) true headsV head (by rw [e4]; exact hh) (by rw [e1]; exact user)
    (by show _ ≤ ((R.viewer.map (·.now)).getD _) ∧ ((R.viewer.map (·.now)).getD _) < _; rw [e2]; exact now) (by rw [S.length]; exact small) w
    (by rw [e3, ← ctx]; cases a.topicIds.isEmpty <;> rfl) pre div (by rw [S.authors len]; exact authors) (RequestPathProof.lifts_small lifts)
    (by rw [hr]; exact N.sorts)
  simp only [ite_true, hr] at run
  have still := N.still
  generalize hi : itemsOf (paired ps R) o = is at *
  have rt : tableOf s.outside s.server R = some t := by unfold tableOf; rw [V.config, e2]; exact congrArg some ht
  have cp : Computes s.outside s.server R (debiasV s.around) (some (outOf m K (ctxS w) x (some rules) is R.topHeads head)) := by
    unfold Computes; rw [rt, link, V.config]; exact run
  have nis : is.length = (posts R).length := by have := congrArg List.length pool; simpa [LocalValueProof.rows, posts] using this.symm
  obtain ⟨l1, l2⟩ := ranker_lengths m K (ctxS w) x (some rules) is
  have rk := rank_message (fm := fm) (k := some sw) (by rw [rt]; exact has) (by simp [usesDpp, V.no_dpp]) cp
  have fl : ∀ l : List α, ReplyPathProof.filled fm (l.map some) = l := fun l => by
    unfold ReplyPathProof.filled; rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id' l)
  have cov : Covers (some (outOf m K (ctxS w) x (some rules) is R.topHeads head)) (min (posts R).length (outOf m K (ctxS w) x (some rules) is R.topHeads head).scores.length) := by
    intro v e; cases e
    refine ⟨?_, fun h eh => ?_⟩
    · show min _ (rankerOut m K (ctxS w) x (some rules) is).scores.length ≤ (rankerOut m K (ctxS w) x (some rules) is).weighted.length
      omega
    · have eh : (if R.topHeads then some ((farInputs K x (some rules) is).map head) else none) = some h := eh
      split at eh
      · cases eh
        rw [List.length_map, LocalValueProof.far_each, List.length_map, nis]; exact Nat.min_le_left _ _
      · cases eh
  have st : chain fm s.outside (some sw) (before (some (outOf m K (ctxS w) x (some rules) is R.topHeads head)) (posts R)) =
      .ok ((outOf m K (ctxS w) x (some rules) is R.topHeads head).scores.map some) := still
  simp only [plain, st, fl, reply, cov, ite_true, told] at rk
  exact method_answers V.permit rk logs

theorem value_ids {w : α} {x : Bool} {rules : Nat → α} {head : ForYou.Scoring.Cand α → List (String × α × α)} (len : ps.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) {o : ColdProof.Outcome α}
    {ts : List (Option (Val α))} {ls : List (Label α)} {mk : Nat → Marks} {R : Message α} (S : Sent E f a q cs ps o ts ls mk R) :
    (valueRows m K w x rules head (itemsOf (paired ps R) o) R).map (·.id) = cs.map Cand.id := by
  have n1 := S.length
  have ni : (itemsOf (paired ps R) o).length = cs.length := by simp [itemsOf, S.paired_length len]
  obtain ⟨l1, -⟩ := ranker_lengths m K (ctxS w) x (some rules) (itemsOf (paired ps R) o)
  unfold valueRows scoredRows
  rw [((one_each _ _ _).mpr (by show (posts R).length ≤ _; rw [show (outOf m K (ctxS w) x (some rules) (itemsOf (paired ps R) o) R.topHeads head).scores.length = _ from l1, ni, posts_eq]; simp [n1])).2]
  rw [posts_eq]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map]
  cases hc : cs[i]? with
  | none =>
    have : R.rows[i]? = none := by rw [List.getElem?_eq_none_iff] at hc ⊢; omega
    rw [this]; rfl
  | some c =>
    obtain ⟨r, hr, e, -⟩ := S.ids len hold hc
    rw [hr]; exact congrArg some e

/-- **There and back with a config.** The final and the weighted score of every post are those of the parsed value-model stage of the ranker, for the pool that the home mixer has
scored in the same run. The request, its rows and the reply are not assumed. The conditions on the numbers (`Steady`) and the sort for the log are asked of the pools that
can come up in this run. -/
theorem value_round (Rd : Reads fm m) (T : Totals fm) (h01 : Bridge.UnitOrdered fm) (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) {n : Option Int} (A : Asks q K n)
    {sw : Switches α} {w : α} {x : Bool} {rules : Nat → α} {head : ForYou.Scoring.Cand α → List (String × α × α)}
    (V : ∀ vs past, (at' vs past).down = none → Valued fm (at' vs past) a f K sw w x rules head) (user : a.user < 2 ^ 64) (small : cs.length < 2 ^ 32)
    (off : fm.le K.sigma (fm.lit 0 1) = true) (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (authors : ∀ y, (ps.map (·.1.author_id)).count y < 128) (b : Built) (st : Val α) (t : Past α)
    (N : ∀ o R, RankerOutcome.Local (World fm at' M E marks) q cs p o → Drawn (World fm at' M E marks) q cs t o → Posted fm at' M E marks q f a cs ps b o R → ∀ vs past, (at' vs past).down = none →
      Steady fm m (at' vs past) K sw w x rules (itemsOf (paired ps R) o) ∧
      ∃ l, (at' vs past).around.sorts order ((valueRows m K w x rules head (itemsOf (paired ps R) o) R).map Row.enc) = .ok l) :
    ∃ o R cs' t', RankerOutcome.Local (World fm at' M E marks) q cs p o ∧ Drawn (World fm at' M E marks) q cs t o ∧
      let is := itemsOf (paired ps R) o
      Round fm at' M E marks q f a cs ps k b st t o R (valueRows m K w x rules head is R) cs' t' ∧ Pool cs o is ∧
      cs'.map Cand.id = cs.map Cand.id ∧ cs'.map Cand.score = (rankerOut m K (ctxS w) x (some rules) is).scores.map some ∧
      cs'.map Cand.weighted = (rankerOut m K (ctxS w) x (some rules) is).weighted.map some := by
  -- the outcome of the cold start is fixed first, so that the rows are a function of the request alone
  obtain ⟨o0, t0, first, L0⟩ := ColdStartSelection.contract (World fm at' M E marks).cold C.setting.laws (q := q.full) C.setting.cold (cs.map Cand.full)
    (cs.map (weigh (World fm at' M E marks) q)) (by simp) C.setting.counts t.tick
  rw [List.map_map] at first
  have D0 : Drawn (World fm at' M E marks) q cs t o0 := ⟨t0, first⟩
  obtain ⟨o, R, cs', t', L, D, r⟩ := closed C U b st t (fun R => valueRows m K w x rules head (itemsOf (paired ps R) o0) R) (by
    intro o R L D sent
    have ⟨ts, ls, mk, _, _, s⟩ := sent
    obtain rfl := D0.one D
    refine ⟨value_ids C.length C.holds s, fun vs past u => ?_⟩
    obtain ⟨n1, n2⟩ := N _ R L D sent vs past u
    exact valued_serves Rd T h01 (V vs past u) C.reads A C.length C.holds (RankerOutcome.scored_each L)
      (fun l => ColdStartSelection.rank_small (World fm at' M E marks).cold (q := q.full) C.setting.cold L l.1 l.2) user small off pre div authors s n1 n2)
  obtain rfl := D0.one D
  obtain ⟨ts, ls, mk, _, _, s⟩ := r.sent
  have n0 := RankerOutcome.scored_each L
  refine ⟨o0, R, cs', t', L, D, r, s.pool C.length n0 C.holds, r.kept.ids, ?_⟩
  have ni : (itemsOf (paired ps R) o0).length = cs.length := by simp [itemsOf, s.paired_length C.length]
  obtain ⟨l1, l2⟩ := ranker_lengths m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)
  have each : ∀ (i : Nat) c, cs[i]? = some c → ∃ y : Cand α, cs'[i]? = some y ∧ y.score = (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).scores[i]? ∧
      y.weighted = (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).weighted[i]? := by
    intro i c hc
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨y, hy, -, A⟩ := r.kept.each i c hc
    obtain ⟨u, hu, -, row⟩ := own_row r.rows_ids C.once hc
    have h1 := List.getElem?_eq_getElem (l := (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).scores) (i := i) (by omega)
    have h2 := List.getElem?_eq_getElem (l := (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).weighted) (i := i) (by omega)
    have h3 := List.getElem?_eq_getElem (l := posts R) (i := i) (by rw [posts_eq, List.length_map, s.length]; exact lt)
    unfold valueRows scoredRows at hu
    rw [row_at, h3] at hu
    have hu : (match some _, (rankerOut m K (ctxS w) x (some rules) (itemsOf (paired ps R) o0)).scores[i]? with | some c, some s => some (rowAt' _ i c s) | _, _ => none) = some u := hu
    rw [h1] at hu; cases hu
    obtain ⟨_, -, y1⟩ := A.score
    have y2 := A.weighted
    rw [row] at y1 y2
    refine ⟨y, hy, by rw [y1, h1]; rfl, ?_⟩
    rw [y2]
    simp only [rowAt', Option.bind_some, outOf, h2, Option.getD_some]
  constructor <;>
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map]
    cases hc : cs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hc
      rw [List.getElem?_eq_none (by rw [r.kept.length]; exact hc), List.getElem?_eq_none (by omega)]; rfl
    | some c =>
      have lt := (List.getElem?_eq_some_iff.mp hc).1
      obtain ⟨y, hy, e1, e2⟩ := each i c hc
      rw [hy]
      simp only [Option.map_some, e1, e2]
      rw [List.getElem?_eq_getElem (by omega)]; rfl

end RoundTripProof
