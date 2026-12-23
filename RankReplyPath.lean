import ReplyPathProof.Closing
import ReplyPathProof.Examples
import ReplyPathProof.Witness

/-!
# What the ranker answers

`LocalValue.lean` and `RankerOutcome.lean` say what the home mixer does with a reply of the ranker. This file says which reply the ranker
makes. The kernel parses the exact text of `rank`, `resolve_params`, `dpp_enabled`, `apply_dpp_overrides` and `ranked_candidates` in
`vm-ranker/scoring/mod.rs`, of the entries of the three stages after the value model, and of the gRPC method in `vm-ranker/ranker_service.rs`.

* `params_source`: there are no parameters without a config. **With one, an anonymous request has parameters too**, though the metric calls it
  `no_viewer_context`.
* `dpp_switch`: **without parameters DPP is on**, if the server was started with it. With them it has a switch, and a second one for topics.
* `rows_source`, `row_of_post`, `one_row_each`: row `i` is about post `i`. There is one row for each post exactly if there are at least as many
  final scores as posts. A list that is too short shortens the reply, and no error is reported.
* `rows_by_id`: an id has as many rows as the request has posts with it. One row for each id needs a request without repeated ids.
* `rank_source`, `dpp_source`: the parsed `rank` without and with DPP, for any value model, stages and DPP.
* `release_default`: no config and no DPP, as `args.rs` declares: the reply copies the scores that were sent, with no weighted scores and no heads.
* `unscored_row`: there, a post that was sent without a score has a row with 0.0. It is not missing from the reply.
* `answers_each`, `with_config`: without DPP there is one row for each post. With a config they hold what the parsed value model computes.
* `dpp_answer`, `dpp_closing`: with DPP the rows follow the list that DPP returns. Its closing expression gives one score for each post.
* `dpp_errors`, `plain_panics`, `model_panics`: a panic in the blocking task of DPP is an `Err`. Without DPP the call has no answer.
* `service_source`, `service_answers`, `service_default`, `service_refuses`, `service_fails`: the method refuses without a permit, reports an `Err`
  as an internal error, and else sends the rows. If the sort for its log line panicked, it would send nothing. Whether that happens is open.
* `off_round`, `off_stage`, `on_round`: the reply that `LocalValue` assumed is the one that the parsed `rank` gives, if the request holds the pool.
* `round_example`, `orders_change`, `examples`, `changed_texts`: the conditions can be met, the cases occur, and edited texts do something else.

Parameters of the theorems, which may be anything: the body of demotion, content dedup and the critic after their switches, what DPP computes, the
semantic ids, debias, the parameter values, and the runtime. `value_model::compute` is the parsed one of `ScoringInputs.lean` where the theorem says so.
That the request holds the pool is a condition here. The limits are in `notes/RankReplyPath.md`. `checks/RankReplyPath.py` compares the evaluator
with rustc on samples. It is not proved against Rust.
-/
namespace RankReplyPath
open ReplyPathProof
open Bridge (Rs Val FloatModel)
open Bridge.Machine (Reads Totals f64 floatLibm ctxS)
open ScoringInputs (Ans Fn Sent)
open OutcomeProof (Row)
open ForYou.Scoring (Arith Libm VmOut Post' Payload)
open LocalValueProof (Knobs Item Pool rows rankerOut replyOf copyOf localFinal localScores big itemsOf withText served Drawn)
set_option autoImplicit false

section
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α} {O : Outside α} {v : Server α} {q : Call α} {D : Val α}

/-! ## 1. The switches -/

/-- **The parsed `resolve_params`.** -/
theorem params_source (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) :
    resolveFn fm O [q.enc, if v.config then .some configV else .none] = .ok (paramsO (resolved O v q), [none, none]) ∧
    (v.config = false → resolved O v q = none) ∧ (v.config = true → q.core.viewer = none → resolved O v q = some O.anonymous) ∧
    ∀ now, v.config = true → q.core.viewer = some now → resolved O v q = some (O.resolve (.struct "ViewerContext" [("now_ms", Bridge.i64V now)])) :=
  ⟨resolve_run fm O v q, fun h => by simp [resolved, h], fun h e => by simp [resolved, h, e], fun now h e => by simp [resolved, h, e]⟩

/-- **The parsed `dpp_enabled`.** -/
theorem dpp_switch (fm : FloatModel α) (q : Call α) {t : Option (List (String × Val α))} {k : Option (Switches α)} (h : Holding t k) :
    enabledFn fm [q.enc, paramsO t] = .ok (.bool (dppOn k q.core.topic), [none, none]) ∧
    (k = none → dppOn k q.core.topic = true) ∧ ∀ s, k = some s → (dppOn k q.core.topic = true ↔ s.dpp = true ∧ (q.core.topic = true → s.topic_dpp = true)) :=
  ⟨enabled_run fm q h, fun e => by rw [e]; rfl, fun s e => by subst e; cases h1 : s.dpp <;> cases h2 : s.topic_dpp <;> cases h3 : q.core.topic <;> simp [dppOn, h1, h2]⟩

/-! ## 2. The rows -/

/-- **The parsed `ranked_candidates`.** `Covers`: the value model has a weighted score, and heads if any, for each row. Otherwise it panics. -/
theorem rows_source (fm : FloatModel α) (q : Call α) (scores : List α) (vm : Option (VmOut α)) :
    (Covers vm (min q.core.candidates.length scores.length) → rowsFn fm [q.enc, .list (scores.map .flt), modelV vm] =
      .ok (.list ((rowsOf vm q.core.candidates scores).map Row.enc), [none, none, none])) ∧
    (¬ Covers vm (min q.core.candidates.length scores.length) → rowsFn fm [q.enc, .list (scores.map .flt), modelV vm] = .panic) := rows_run fm q scores vm

/-- **Row `i` has the id of post `i`, final score `i`, and the value model's weighted score and heads `i`.** There are no other rows. -/
theorem row_of_post (vm : Option (VmOut α)) (cs : List (Sent α)) (scores : List α) (i : Nat) :
    (rowsOf vm cs scores)[i]? = match cs[i]?, scores[i]? with
      | some c, some s => some { id := c.2.tweet_id, score := s, weighted := vm.bind (·.weighted[i]?), heads := (((vm.bind (·.top_heads)).bind (·[i]?)).getD []).map headV }
      | _, _ => none := row_at vm cs scores i

/-- **One row for each post, in order, exactly if the scores are not too few.** Too few cut off the end. -/
theorem one_row_each (vm : Option (VmOut α)) (cs : List (Sent α)) (scores : List α) :
    (OneEach cs (rowsOf vm cs scores) ↔ cs.length ≤ scores.length) ∧ (rowsOf vm cs scores).length = min cs.length scores.length ∧
      (rowsOf vm cs scores).map (·.id) = (cs.map (·.2.tweet_id)).take scores.length :=
  ⟨one_each vm cs scores, rows_length vm cs scores, rows_ids vm cs scores⟩

/-- **Rows and ids.** With enough scores an id has as many rows as the request has posts with it. No id has two rows exactly if no id was sent twice. -/
theorem rows_by_id (vm : Option (VmOut α)) (cs : List (Sent α)) (scores : List α) (h : cs.length ≤ scores.length) :
    (∀ id, ((rowsOf vm cs scores).map (·.id)).count id = (cs.map (·.2.tweet_id)).count id) ∧
      (((rowsOf vm cs scores).map (·.id)).Nodup ↔ (cs.map (·.2.tweet_id)).Nodup) := rows_count vm cs scores h

/-! ## 3. `rank` -/

/-- **The parsed `rank` without DPP.** `vm` is what `value_model::compute` gives for the arguments that `rank` passes. -/
theorem rank_source (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)} (h : Holding (resolved O v q) k)
    (off : usesDpp v q k = false) {vm : Option (VmOut α)} (c : Computes O v q D (resolved O v q) (wants q k) vm) :
    rankFn fm O [q.enc, v.enc D] = told (plain fm O k vm q.core.candidates) := plain_run fm O v q D h off c

/-- **The parsed `rank` with DPP.** `diversify` gets the settings of `tuned` and the scores after the three stages. -/
theorem dpp_source (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)} (h : Holding (resolved O v q) k)
    (F : Fits fm q) {vm : Option (VmOut α)} (c : Computes O v q D (resolved O v q) (wants q k) vm) {d : DppCfg α} (hd : v.dpp = some d)
    (on : dppOn k q.core.topic = true) :
    rankFn fm O [q.enc, v.enc D] = settled O.dropped (diverse fm O k (tuned fm d k q.dpp) v.sid vm q.core.candidates) := dpp_run fm O v q D h F c hd on

/-- **The release default copies.** No config and no DPP. Nothing is assumed about the request, the posts or the numbers, and asking for the value
model changes nothing. A post that came without a score gets `0.0`. -/
theorem release_default {H : ScoringInputs.Host α} (link : O.compute = linkCompute fm H) (c : v.config = false) (d : v.dpp = none) (q : Call α) (D : Val α) :
    rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" [.list ((q.core.candidates.map fun c =>
      ({ id := c.2.tweet_id, score := c.2.score.getD (fm.lit 0 1), weighted := none, heads := [] } : Row α)).map Row.enc)], [none, none]) := no_config link c d q D

/-- **A post without a score has a row with 0.0**, in the release default. A missing row would mean something else: the home mixer then keeps its local
score (`RankerOutcome.missing_keeps_local`), and 0.0 replaces it. -/
theorem unscored_row {H : ScoringInputs.Host α} (link : O.compute = linkCompute fm H) (c : v.config = false) (d : v.dpp = none) (q : Call α) (D : Val α)
    {i : Nat} {p : Sent α} (at_i : q.core.candidates[i]? = some p) (unscored : p.2.score = none) :
    ∃ r, Gives fm O v q D r ∧ r.length = q.core.candidates.length ∧ r[i]? = some ⟨p.2.tweet_id, fm.lit 0 1, none, []⟩ :=
  ⟨_, no_config link c d q D, by simp [copies], by simp [copies, at_i, unscored]⟩

/-- **Without DPP there is one row for each post**, if the stages end and write into their slice only, and the value model has a number for each post. -/
theorem answers_each (K : Keeps O) {k : Option (Switches α)} (h : Holding (resolved O v q) k) (off : usesDpp v q k = false) {vm : Option (VmOut α)}
    (c : Computes O v q D (resolved O v q) (wants q k) vm) (E : Even vm q.core.candidates.length) {l : List (Option α)}
    (ends : chain fm O k (before vm q.core.candidates) = .ok l) :
    rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" [.list ((rowsOf vm q.core.candidates (filled fm l)).map Row.enc)], [none, none]) ∧
      OneEach q.core.candidates (rowsOf vm q.core.candidates (filled fm l)) := by
  obtain ⟨-, a, b⟩ := plain_each (fm := fm) K E ends
  exact ⟨by rw [plain_run fm O v q D h off c, a]; rfl, b⟩

/-- **With a config: the numbers of the parsed value model**, for the pool that the request holds. `Values` lists the conditions. -/
theorem with_config (R : Reads fm m) (T : Totals fm) (h01 : Bridge.UnitOrdered fm) {H : ScoringInputs.Host α} {K : Knobs α} {k : Switches α} {o : α} {x : Bool}
    {is : List (Item α)} {head : ForYou.Scoring.Cand α → List (String × α × α)} (V : Values fm m O H v q D K k o x is head) :
    let out := outOf m K (ctxS o) x (some H.rules) is q.core.include_top_heads head
    rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" [.list ((rowsOf (some out) q.core.candidates out.scores).map Row.enc)], [none, none]) ∧
      OneEach q.core.candidates (rowsOf (some out) q.core.candidates out.scores) := ReplyPathProof.with_config R T h01 V

/-- **With DPP: the rows follow the list that DPP returns.** One for each post exactly if that list is long enough. -/
theorem dpp_answer {k : Option (Switches α)} (h : Holding (resolved O v q) k) (F : Fits fm q) {vm : Option (VmOut α)}
    (c : Computes O v q D (resolved O v q) (wants q k) vm) {d : DppCfg α} (hd : v.dpp = some d) (on : dppOn k q.core.topic = true) (alive : O.dropped = false)
    {l : List (Option α)} (ends : chain fm O k (before vm q.core.candidates) = .ok l) {s : List α}
    (gave : let t := tuned fm d k q.dpp; O.diversify t (codesOf fm O v.sid t.window) l = .ok s) (cov : Covers vm (min q.core.candidates.length s.length)) :
    rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" [.list ((rowsOf vm q.core.candidates s).map Row.enc)], [none, none]) ∧
      (OneEach q.core.candidates (rowsOf vm q.core.candidates s) ↔ q.core.candidates.length ≤ s.length) := by
  refine ⟨?_, one_each _ _ _⟩
  rw [dpp_run fm O v q D h F c hd on]
  simp only [settled, diverse, ends, gave, reply, cov, alive, ite_true, Bool.false_eq_true, ite_false]

/-- **How long that list is.** The first part runs the closing expression of `dpp_model::rank_with_memo`, `closed`: whatever scores the map `m` holds,
it gives one for each post, and 0.0 for a post that is not in the map. If DPP returns such a list, there is one row for each post. That the code
before this expression ends, and with which map, is not proved. -/
theorem dpp_closing {k : Option (Switches α)} (h : Holding (resolved O v q) k) (F : Fits fm q) {vm : Option (VmOut α)}
    (c : Computes O v q D (resolved O v q) (wants q k) vm) {d : DppCfg α} (hd : v.dpp = some d) (on : dppOn k q.core.topic = true) (alive : O.dropped = false)
    {l : List (Option α)} (ends : chain fm O k (before vm q.core.candidates) = .ok l) (m : List (Nat × α)) (E : Even vm q.core.candidates.length) :
    closingFn fm [q.enc, .map (scoreMap m)] = .ok (.list ((closed fm m q.core.candidates).map .flt), [none, none]) ∧
    ((let t := tuned fm d k q.dpp; O.diversify t (codesOf fm O v.sid t.window) l = .ok (closed fm m q.core.candidates)) →
      rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" [.list ((rowsOf vm q.core.candidates (closed fm m q.core.candidates)).map Row.enc)], [none, none]) ∧
      OneEach q.core.candidates (rowsOf vm q.core.candidates (closed fm m q.core.candidates))) := by
  refine ⟨closing_run fm q m, fun gave => ?_⟩
  have n := closed_length fm m q.core.candidates
  obtain ⟨a, b⟩ := dpp_answer h F c hd on alive ends gave (by rw [n, Nat.min_self]; exact E.covers)
  exact ⟨a, b.mpr (by omega)⟩

/-- **With DPP a panic in the blocking task is an `Err`.** `Computes` says that the value model ends. After it the panic can be in a stage, in DPP or in
`ranked_candidates`. A task that the runtime gives up is an `Err` too. The task starts after the history and the semantic codes are read. Those are
total functions here, so this says nothing about a panic in them. -/
theorem dpp_errors {k : Option (Switches α)} (h : Holding (resolved O v q) k) (F : Fits fm q) {vm : Option (VmOut α)}
    (c : Computes O v q D (resolved O v q) (wants q k) vm) {d : DppCfg α} (hd : v.dpp = some d) (on : dppOn k q.core.topic = true) :
    rankFn fm O [q.enc, v.enc D] ≠ .panic ∧
      (O.dropped = true ∨ diverse fm O k (tuned fm d k q.dpp) v.sid vm q.core.candidates = .panic →
        rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Err" [.ctor "String" []], [none, none])) := by
  rw [dpp_run fm O v q D h F c hd on]
  constructor
  · unfold settled; split
    · nofun
    · split <;> nofun
  · rintro (e | e) <;> unfold settled <;> rw [e]
    · rfl
    · cases O.dropped <;> rfl

/-- **Without DPP the same panic is no answer at all**: exactly if a stage panics, or the value model is too short for the rows. -/
theorem plain_panics {k : Option (Switches α)} (h : Holding (resolved O v q) k) (off : usesDpp v q k = false) {vm : Option (VmOut α)}
    (c : Computes O v q D (resolved O v q) (wants q k) vm) :
    rankFn fm O [q.enc, v.enc D] = .panic ↔ chain fm O k (before vm q.core.candidates) = .panic ∨
      ∃ l, chain fm O k (before vm q.core.candidates) = .ok l ∧ ¬ Covers vm (min q.core.candidates.length l.length) := by
  rw [plain_run fm O v q D h off c]
  unfold plain
  cases e : chain fm O k (before vm q.core.candidates) with
  | panic => simp [told]
  | stuck w => simp [told]
  | ok l =>
    have n : (filled fm l).length = l.length := by simp [filled]
    by_cases C : Covers vm (min q.core.candidates.length l.length)
    · simp [told, reply, n, C]
    · simp [told, reply, n, C]

/-- **A panic in the value model itself**: no answer without DPP, and an `Err` with it. -/
theorem model_panics {k : Option (Switches α)} (h : Holding (resolved O v q) k) (b : Breaks O v q D (resolved O v q) (wants q k)) :
    (usesDpp v q k = false → rankFn fm O [q.enc, v.enc D] = .panic) ∧
    ∀ d, v.dpp = some d → dppOn k q.core.topic = true → Fits fm q → rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Err" [.ctor "String" []], [none, none]) :=
  ⟨fun off => plain_model_panics fm O v q D h off b, fun _ hd on F => dpp_model_panics fm O v q D h F hd on b⟩

/-! ## 4. The gRPC method -/

/-- **The parsed method around any `rank`.** `handled` is what it makes of the answer. -/
theorem service_source (A : Around α) (rank : Fn α) (v : Server α) (q : Call α) (ans : Answered (rank [q.enc, v.enc (debiasV A)])) :
    handlerFn fm A rank [serviceV v A, .ctor "Request" [q.enc]] =
      match (if A.permit then handled A (rank [q.enc, v.enc (debiasV A)]) else .ok refused) with
      | .ok a => .ok (a, [none, none])
      | .panic => .panic
      | .stuck w => .stuck w := handler_run ans

/-- **Rows of the parsed `rank` are sent unchanged**, with or without a config and DPP, if there is a permit and the sort for the log ends. The home
mixer reads this `RankResponse`. -/
theorem service_answers {A : Around α} {r : List (Row α)} (g : Gives fm O v q (debiasV A) r) (permit : A.permit = true) {us : List (Val α)}
    (sorts : A.sorts order (r.map Row.enc) = .ok us) :
    handlerFn fm A (rankFn fm O) [serviceV v A, .ctor "Request" [q.enc]] = .ok (sentBack r, [none, none]) := by
  unfold Gives at g
  rw [handler_run (by rw [g]; exact True.intro), g]
  simp only [permit, ite_true, handled, sorts]; rfl

/-- **The whole server in the release default**, with a permit and a sort that ends: the `RankResponse` that the home mixer reads has the copied scores. -/
theorem service_default {H : ScoringInputs.Host α} (link : O.compute = linkCompute fm H) (c : v.config = false) (d : v.dpp = none) (q : Call α) {A : Around α}
    (permit : A.permit = true) {us : List (Val α)} (sorts : A.sorts order ((copies fm q.core.candidates).map Row.enc) = .ok us) :
    handlerFn fm A (rankFn fm O) [serviceV v A, .ctor "Request" [q.enc]] = .ok (sentBack (copies fm q.core.candidates), [none, none]) :=
  service_answers (no_config link c d q (debiasV A)) permit sorts

/-- **Without a permit the call is refused**, for any request, server and `rank`. `rank` is not called: the answer does not depend on it. -/
theorem service_refuses (A : Around α) (rank : Fn α) (v : Server α) (q : Call α) (ans : Answered (rank [q.enc, v.enc (debiasV A)])) (permit : A.permit = false) :
    handlerFn fm A rank [serviceV v A, .ctor "Request" [q.enc]] = .ok (refused, [none, none]) := by
  rw [handler_run ans]; simp [permit]

/-- **An `Err` is sent as an internal error.** And if the sort for the log lines panics, there is no reply. That it does is a hypothesis here. -/
theorem service_fails (A : Around α) (rank : Fn α) (v : Server α) (q : Call α) (permit : A.permit = true) :
    (∀ e, rank [q.enc, v.enc (debiasV A)] = .ok (.ctor "Err" [e], [none, none]) → handlerFn fm A rank [serviceV v A, .ctor "Request" [q.enc]] = .ok (failed e, [none, none])) ∧
    ∀ r : List (Row α), rank [q.enc, v.enc (debiasV A)] = .ok (.ctor "Ok" [.list (r.map Row.enc)], [none, none]) → A.sorts order (r.map Row.enc) = .panic →
      handlerFn fm A rank [serviceV v A, .ctor "Request" [q.enc]] = .panic := by
  constructor
  · intro e h; rw [handler_run (by rw [h]; exact True.intro), h]; simp [permit, handled]
  · intro r h s; rw [handler_run (by rw [h]; exact True.intro), h]; simp [permit, handled, s]

/-! ## 5. The round, from the pool to the pool -/

/-- **Without a config: what explains the posts after the answer of the parsed `rank` also explains those after a failed call.** `LocalValue.config_off`
assumed the reply. `off_stage` has the two runs. -/
theorem off_round {H : ScoringInputs.Host α} (link : O.compute = linkCompute fm H) (c : v.config = false) (d : v.dpp = none)
    (q : Call α) (D : Val α) {K : Knobs α} {is : List (Item α)} (pool : q.core.candidates.map (·.2) = rows K is)
    {M : OutcomeProof.Outside α} {hq : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α} (P : Pool cs o is)
    (nd : (cs.map OutcomeProof.Cand.id).Nodup) (len : o.scores.length = cs.length) :
    ∃ r, Gives fm O v q D r ∧ r = copyOf cs o.scores ∧ ∀ cs', RankerOutcome.Kept M hq cs o (some r) cs' → RankerOutcome.Kept M hq cs o none cs' :=
  ReplyPathProof.off_round link c d q D pool P nd len

/-- **Without a config: one request with an error and with the answer of the parsed `rank`.** Both runs return the same ids, scores and weighted scores,
in the same order. The posts have distinct ids, no reply is attached, and the cached critic is not used. -/
theorem off_stage {H : ScoringInputs.Host α} (link : O.compute = linkCompute fm H) (c : v.config = false) (d : v.dpp = none)
    {M : OutcomeProof.Outside α} {hq : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α}
    (S : RankerOutcome.Setting (withText fm M) hq cs p k) (A : (withText fm M).Answers) (w : OutcomeProof.wants (withText fm M) hq k = false)
    (att : cs.head?.bind (·.attached) = none) (nd : (cs.map OutcomeProof.Cand.id).Nodup) (b : OutcomeProof.Built) (st e : Val α) (t : OutcomeProof.Past α) :
    ∃ (o : ColdProof.Outcome α) (X : List (OutcomeProof.Cand α)) (t1 : _), (RankerOutcome.Local (withText fm M) hq cs p o ∧ Drawn (withText fm M) hq cs t o) ∧
      RankerOutcome.stage (served fm M (.error e)) b hq cs st t = .ok (.list (X.map OutcomeProof.Cand.enc)) t1 ∧ X.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧
      ∀ (q : Call α) (D : Val α) {K : Knobs α} {is : List (Item α)}, q.core.candidates.map (·.2) = rows K is → Pool cs o is →
        ∃ (r : List (Row α)) (Y : List (OutcomeProof.Cand α)) (t2 : _), Gives fm O v q D r ∧
          RankerOutcome.stage (served fm M (.ok r)) b hq cs st t = .ok (.list (Y.map OutcomeProof.Cand.enc)) t2 ∧
          Y.map OutcomeProof.Cand.id = X.map OutcomeProof.Cand.id ∧ Y.map (·.score) = X.map (·.score) ∧ Y.map (·.weighted) = X.map (·.weighted) :=
  ReplyPathProof.off_stage link c d S A w att nd b st e t
end

/-- **With a config, on `f64`: one request, with an error and with the answer of the parsed `rank`.** The first gives the local scores, the second
those of the ranker's value model for the same pool. `Values` also asks for no DPP, no debias, and later stages that change nothing. The rows can
have heads. -/
theorem on_round {pow : Float → Float → Float} {M : OutcomeProof.Outside Float} {hq : OutcomeProof.Req Float} {cs : List (OutcomeProof.Cand Float)}
    {ps : List (Post' Float × Option (Payload Float))} {K : Knobs Float} {n : Option Int} {p : ColdProof.Switches Float} {k : OutcomeProof.Knobs Float}
    (Q : LocalValueProof.Request pow M hq cs ps K n p k) (nd : (cs.map OutcomeProof.Cand.id).Nodup) (b : OutcomeProof.Built) (st e : Val Float) (t : OutcomeProof.Past Float) :
    ∃ o, (RankerOutcome.Local (withText (f64 pow) M) hq cs p o ∧ Drawn (withText (f64 pow) M) hq cs t o) ∧
      (∃ (A : List (OutcomeProof.Cand Float)) (t1 : _), RankerOutcome.stage (served (f64 pow) M (.error e)) b hq cs st t = .ok (.list (A.map OutcomeProof.Cand.enc)) t1 ∧
        A.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧ A.map (·.score) = (localFinal (floatLibm pow) K (big n) (itemsOf ps o)).map some ∧
        A.map (·.weighted) = (localScores (floatLibm pow) K (big n) (itemsOf ps o)).map some) ∧
      ∀ {O : Outside Float} {H : ScoringInputs.Host Float} {v : Server Float} {q : Call Float} {D : Val Float} {s : Switches Float} {w : Float} {x : Bool}
        {head : ForYou.Scoring.Cand Float → List (String × Float × Float)},
        Values (f64 pow) (floatLibm pow) O H v q D K s w x (itemsOf ps o) head →
        ∃ (r : List (Row Float)) (B : List (OutcomeProof.Cand Float)) (t2 : _), Gives (f64 pow) O v q D r ∧
          RankerOutcome.stage (served (f64 pow) M (.ok r)) b hq cs st t = .ok (.list (B.map OutcomeProof.Cand.enc)) t2 ∧
          B.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧
          B.map (·.score) = (rankerOut (floatLibm pow) K (ctxS w) x (some H.rules) (itemsOf ps o)).scores.map some ∧
          B.map (·.weighted) = (rankerOut (floatLibm pow) K (ctxS w) x (some H.rules) (itemsOf ps o)).weighted.map some :=
  ReplyPathProof.on_round Q nd b st e t

/-! ## 6. The conditions can be met -/

open LocalValueProof.Witness (pow PoolOf) in
/-- **All conditions of `with_config` and `on_round` hold together** for each pool of fewer than 16 posts without a NaN, at the published parameters.
Content dedup is on in them, and finds no repeat here. -/
theorem round_example {mode : String} {ps : PoolOf Float} (few : ps.length < 16) (calm : Witness.tame mode ps = true) (D : Val Float) :
    Values (f64 pow) (floatLibm pow) (Witness.outside mode) LocalValueProof.Witness.host Witness.configured (Witness.call mode ps) D (LocalValueProof.Witness.knobs (f64 pow) mode)
      (Witness.switches (f64 pow)) ((f64 pow).lit 75 2) true (LocalValueProof.Witness.sentPool (floatLibm pow) (LocalValueProof.Witness.knobs (f64 pow) mode) ps) (fun _ => []) :=
  Witness.values few calm D

open LocalValueProof.Witness (pow network author) in
/-- **The order of two posts can depend on whether the ranker answers.** `Changes`: after an error the first has the higher score, and after the answer
of the parsed `rank` the second. The predictions are made up. -/
theorem orders_change : Witness.Changes "weighted" (network (f64 pow)) 0 1 ∧ Witness.Changes "weighted" (author (f64 pow)) 1 2 ∧
    Witness.Changes "multiplicative" (network (f64 pow)) 0 1 := ⟨Witness.network_changes, Witness.author_changes, Witness.multiplicative_changes⟩

open Examples in
/-- **What `rank` answers in small cases**, with a made-up value model and DPP. In order: the release default copies; a config gives three numbers for
each row; an anonymous request has them too; a repeated post is served with 0; DPP runs without a config and for a topic, and with the published
parameters not for a topic; a DPP list with one score gives one row for three posts; and one panic in the value model, without and with DPP. -/
theorem examples :
    released.run = .rows [(1, 4, none, []), (2, 0, none, []), (3, 5, none, [])] ∧
    ({} : Case).run = .rows [(1, 6, some 7, ["like"]), (2, 8, some 8, []), (3, 3, some 9, ["reply", "like"])] ∧
    { ({} : Case) with viewer := none }.run = ({} : Case).run ∧
    { ({} : Case) with dedup := fun l => .ok (l.set 1 none) }.run = .rows [(1, 6, some 7, ["like"]), (2, 0, some 8, []), (3, 3, some 9, ["reply", "like"])] ∧
    { Examples.diverse with topic := true }.run = .rows [(1, 1 / 2, none, []), (2, 40, none, []), (3, 100, none, [])] ∧
    { Examples.diverse with server := ⟨some settings, false, true⟩, topic := true }.run = ({} : Case).run ∧
    { Examples.diverse with diversify := fun _ _ _ => .ok [9] }.run = .rows [(1, 9, none, [])] ∧
    { ({} : Case) with model := .panic }.run = .panic ∧ { Examples.diverse with server := ⟨some settings, false, true⟩, model := .panic }.run = .error "String" :=
  ⟨released_copies, configured, anonymous_has, repeated, dpp_runs.2.trans dpp_runs.1, dpp_topics.2, dpp_short, panics.1, panics.2.1⟩

/-- **The comparison in the log sort is no order if there is a NaN.** Rust documents that `sort_by` may panic then. The first part is the closure in the
text. `cmp` is its meaning, written by hand. That a NaN gets there on a real server is not claimed. -/
theorem log_sort_nan : order = .clos (.cons (.var "a") (.cons (.var "b") .nil))
      (.blk (.cons (.mcall (.mcall (.field (.var "b") "score") "partial_cmp" .nil (.cons (.addr (.field (.var "a") "score")) .nil)) "unwrap_or" .nil
        (.cons (.path "Ordering::Equal") .nil)) .nil)) ∧
    Examples.cmp 1 (0 / 0) = .eq ∧ Examples.cmp (0 / 0) 2 = .eq ∧ Examples.cmp 1 2 = .gt := ⟨Examples.order_text, Examples.nan_no_order⟩

open Examples in
/-- **Eight texts with one change do something else** on the same calls, so the theorems are false for them. -/
theorem changed_texts :
    Examples.diverse.run (fns := [("dpp_enabled", callFn { fm := Bridge.rat, consts := names } "Self" Edited.dppNeedsConfig)]) ≠ Examples.diverse.run ∧
    { ({} : Case) with viewer := none }.run (fns := [("resolve_params", callFn { fm := Bridge.rat, consts := names, meths := [
      ("resolve", fun _ => .ok (ScoringInputs.paramsV params))] } "Self" Edited.knownViewers)]) ≠ { ({} : Case) with viewer := none }.run ∧
    ({} : Case).run (fns := [("ranked_candidates", callFn { fm := Bridge.rat, dflt := some (.list []) } "Self" Edited.finalAsWeighted)]) ≠ ({} : Case).run ∧
    { Examples.diverse with overrides := some ⟨0, 9, 0⟩ }.run (fns := [("apply_dpp_overrides", callFn { fm := Bridge.rat } "Self" Edited.zeroCounts)]) ≠
      { Examples.diverse with overrides := some ⟨0, 9, 0⟩ }.run ∧
    (let c := { ({} : Case) with table := params [("ContentDedupEnabled", .bool false)], dedup := fun _ => .panic };
      c.run (fns := [("content_dedup::apply", callFn { fm := Bridge.rat, consts := names, fns := [("rest", onScores 2 c.dedup)] } "Self" (cutAt 2 "rest" Edited.alwaysDedup))]) ≠ c.run) ∧
    (let c := { ({} : Case) with critic := fun _ => .panic };
      c.run (fns := [("critic::apply", callFn { fm := Bridge.rat, consts := names, fns := [("rest", onScores 2 c.critic)] } "Self" (cutAt 4 "rest" Edited.anyWeight))]) ≠ c.run) ∧
    ({} : Case).run Edited.forgetWeighted ≠ ({} : Case).run ∧
    service released { around with sorts := fun _ vs => .ok vs.reverse } Edited.sortedReply ≠ service released { around with sorts := fun _ vs => .ok vs.reverse } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [needs_config]; decide +kernel
  · rw [known_viewers]; decide +kernel
  · rw [final_as_weighted]; decide +kernel
  · rw [zero_counts]; decide +kernel
  · simp only; rw [always_dedup.2]; decide +kernel
  · simp only; rw [any_weight]; decide +kernel
  · rw [forget_weighted]; decide +kernel
  · rw [sorted_reply.1, sorted_reply.2]; decide +kernel

end RankReplyPath
