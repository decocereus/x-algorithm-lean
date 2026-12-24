import RankOrderProof.Cases

/-!
# In which order the ranker calls its stages

`rank` in `vm-ranker/scoring/mod.rs` has two paths, one with DPP and one without. `RankReplyPath.lean` runs its parsed text on each. This file puts the
results into one statement about the order.

* `rank_order`: on both paths the scores go through the value model, negativity demotion, content dedup and the critic, in this order. **Only the path with
  DPP then calls DPP.** The theorem also says when a stage does nothing, what is used if the value model gives nothing, and what a panic and a dropped
  task lead to.
* `dpp_not_called`: without DPP the answer is the same for every DPP, even for one that always panics. `dpp_called`: with DPP such a one leaves no rows.
* `not_on_both`: so "DPP runs on both paths", read literally, is false. There is a request that gets its rows while DPP would panic on any input.
* `order_matters`: if content dedup and the critic change places in the text, a small request gets other scores, on each path.
* `conditions_met`: the conditions of `rank_order` hold for that request on both paths, with content dedup and the critic on.

**What the order is about.** It is the order of the calls in `rank`, seen in the scores that each hands to the next. What a stage computes inside is open:
the bodies of demotion, content dedup, the critic and DPP are arbitrary functions of the scores, and the value model gives an arbitrary output.
The settings of DPP, the history and the semantic codes are read before the value model runs. Only the DPP call itself comes last.

The Rust meaning is written by hand and compared with rustc on samples. It is not proved against Rust. The limits are in `notes/RankOrder.md`.
This does not close `ranker-1`. Which reading of its sentence is meant is for the owner of the repository to say.
-/
namespace RankOrder
open ReplyPathProof RankOrderProof
open Bridge (Val FloatModel rat)
open ScoringInputs (Ans)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false

/-- **The order of the parsed `rank`, on both paths.** `h`: there are parameters exactly if there is a config, and `k` are the switches in them.
`a`: the value model gives `m`, which is an output, no output, or a panic. In this order:

1. DPP runs exactly if the server has it and the switches allow it. So each call takes one of the two paths below.
2. Without DPP: `inOrder`, ending with 0.0 for each missing score. There is no answer exactly if a step panics.
3. With DPP: `inOrder`, ending with DPP. `Fits` is needed here only. A panic in a step, or a task that the runtime drops, is an `Err`.
4. Each stage between the value model and the end does nothing unless its switches are on. Then it is the function in `O`.
5. The first scores are those of the value model. If it gives none, they are the ones that were sent. -/
theorem rank_order {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) :
    (usesDpp v q k = true ↔ ∃ d, v.dpp = some d ∧ dppOn k q.core.topic = true) ∧
    (usesDpp v q k = false →
      rankFn fm O [q.enc, v.enc D] = told (plainPath fm O q k m) ∧
      (rankFn fm O [q.enc, v.enc D] = .panic ↔ plainPath fm O q k m = .panic)) ∧
    (∀ d, v.dpp = some d → dppOn k q.core.topic = true → Fits fm q →
      rankFn fm O [q.enc, v.enc D] = settled O.dropped (dppPath fm O v q k d m) ∧
      rankFn fm O [q.enc, v.enc D] ≠ .panic ∧
      (O.dropped = true ∨ dppPath fm O v q k d m = .panic → rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Err" [.ctor "String" []], [none, none]))) ∧
    (∀ l, demoted O k l = (if demotes k then O.demote l else .ok l) ∧
      deduped O k l = (if dedups k then O.dedup l else .ok l) ∧
      criticised fm O k l = (if criticises fm k l then O.critic l else .ok l)) ∧
    before none q.core.candidates = q.core.candidates.map (fun c => c.2.score) ∧
    ∀ w : VmOut α, before (some w) q.core.candidates = w.scores.map some := by
  refine ⟨uses_iff v q k, fun off => ?_, fun d hd on F => ?_, fun l => ⟨demoted_is O k l, deduped_is O k l, criticised_is fm O k l⟩, rfl, fun _ => rfl⟩
  · have e := plain_order fm O v q D h a off
    exact ⟨e, by rw [e]; exact told_panics _⟩
  · have e := dpp_order fm O v q D h a hd on F
    exact ⟨e, by rw [e]; exact settled_returns _ _, fun bad => by rw [e]; exact settled_error _ _ bad⟩

/-- **Without DPP it is not called.** Any other DPP gives the same answer, also one that panics on every input. -/
theorem dpp_not_called {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) (off : usesDpp v q k = false)
    (other : DppCfg α → List (Val α × Val α) → List (Option α) → Ans (List α)) :
    rankFn fm { O with diversify := other } [q.enc, v.enc D] = rankFn fm O [q.enc, v.enc D] :=
  (plain_order fm { O with diversify := other } v q D (k := k) (m := m) h (gives_same a other) off).trans
    ((congrArg told (plain_same fm O q k m other)).trans (plain_order fm O v q D h a off).symm)

/-- **With DPP its answer is needed.** If it panics on every input, `rank` returns no rows. -/
theorem dpp_called {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) {d : DppCfg α} (hd : v.dpp = some d)
    (on : dppOn k q.core.topic = true) (F : Fits fm q) (bad : ∀ c codes l, O.diversify c codes l = .panic) (rows : List (Val α)) :
    rankFn fm O [q.enc, v.enc D] ≠ .ok (.ctor "Ok" rows, [none, none]) := by
  rw [dpp_order fm O v q D h a hd on F]
  intro e
  obtain ⟨r, e⟩ := settled_rows e
  exact no_rows fm O k q.core.candidates m (closing := fun c => O.diversify (tuned fm d k q.dpp) (codesOf fm O v.sid (tuned fm d k q.dpp).window) c)
    (fun l => bad _ _ l) r e

/-- **"DPP runs on both paths" is false if it is read literally.** Then a DPP that panics on every input could leave no call with rows. `Cases.mute` has
rows, on a server without DPP. So has `Cases.muteTopic`, a topic request to a server with DPP. -/
theorem not_on_both : (¬ ∀ c : Examples.Case, (∀ d codes l, c.diversify d codes l = .panic) → ∀ r, c.run ≠ .rows r) ∧
    Cases.mute.run = Cases.bare.run ∧ Cases.muteTopic.run = Cases.bare.run ∧ Cases.muteDpp.run = .error "String" :=
  ⟨fun every => every Cases.mute (fun _ _ _ => rfl) _ Cases.mute_runs, Cases.mute_runs.trans Cases.bare_runs.symm,
    Cases.topic_runs.trans Cases.bare_runs.symm, Cases.dpp_fails⟩

/-- **The order of content dedup and the critic can be seen in the scores.** The rows are id, final score, weighted score and heads. In `plainSwapped` and
`dppSwapped` the two calls change places on one path of the text. Then post 1 keeps its score and post 2 loses it. In the published text it is the other way
round. Each edit leaves the other path alone. -/
theorem order_matters :
    (Cases.bare.run = .rows [(1, 0, some 7, []), (2, 8, some 8, []), (3, 3, some 9, [])] ∧
      Cases.bare.run Edited.plainSwapped = .rows [(1, 9, some 7, []), (2, 0, some 8, []), (3, 3, some 9, [])]) ∧
    (Cases.withDpp.run = .rows [(1, 0, some 7, []), (2, 108, some 8, []), (3, 103, some 9, [])] ∧
      Cases.withDpp.run Edited.dppSwapped = .rows [(1, 109, some 7, []), (2, 0, some 8, []), (3, 103, some 9, [])]) ∧
    Cases.bare.run Edited.dppSwapped = Cases.bare.run ∧ Cases.withDpp.run Edited.plainSwapped = Cases.withDpp.run :=
  ⟨⟨Cases.bare_runs, Cases.bare_swapped⟩, ⟨Cases.with_runs, Cases.with_swapped⟩, Cases.other_path⟩

/-- **The conditions of `rank_order` can be met on both paths**, with content dedup and the critic switched on. -/
theorem conditions_met :
    (Holding (resolved Cases.bare.outside Cases.bare.server Cases.bare.call) (some (Cases.turned rat 1)) ∧
      ModelGives Cases.bare.outside Cases.bare.server Cases.bare.call .none (some (Cases.turned rat 1)) (.ok (some Cases.made)) ∧
      usesDpp Cases.bare.server Cases.bare.call (some (Cases.turned rat 1)) = false) ∧
    (Holding (resolved Cases.withDpp.outside Cases.withDpp.server Cases.withDpp.call) (some (Cases.turned rat 1)) ∧
      ModelGives Cases.withDpp.outside Cases.withDpp.server Cases.withDpp.call .none (some (Cases.turned rat 1)) (.ok (some Cases.made)) ∧
      (Cases.withDpp.server.dpp = some Examples.settings ∧ dppOn (some (Cases.turned rat 1)) Cases.withDpp.call.core.topic = true) ∧
      Fits rat Cases.withDpp.call) :=
  ⟨⟨Cases.bare_holds, Cases.bare_gives, Cases.bare_path⟩, ⟨Cases.with_holds, Cases.with_gives, Cases.with_path, Cases.with_fits⟩⟩

end RankOrder
