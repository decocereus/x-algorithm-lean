import RankSitesProof.Edited

/-!
# Where and in which order the parsed `rank` calls its stages

`RankOrder.lean` proves in which order the scores pass through the stages of `rank` in `vm-ranker/scoring/mod.rs`. It reads this from the results, so it
cannot tell apart two texts with the same results. This file is about the calls themselves.

* `text_calls`: **every call by name in the text of `rank`**, in order, with the branches, closures and the blocking task around it. The list comes from a
  function on syntax trees, `sites`, that knows nothing about the ranker and also finds calls whose value is thrown away.
* `every_text`: what the list has to do with a run, for any text. The calls of a run are a selection of the list in the same order. The result depends on
  the linked functions only through these calls. A panic in one of them ends the run, unless it is in the blocking task.
* `plain_calls`, `dpp_calls`: the calls of a run of `rank` on each path with all their arguments, next to the result from `rank_order`.
* `plain_without_dpp`: without DPP whatever stands for `rank_with_memo` cannot matter, since the run does not call it.
* `stages_by_path`: the four stages before DPP are called in order on both paths, and DPP after them on its own path. A panic can cut this short.
  `not_all_on_both`: that all five are called on both paths is false.
* `still_called`, `cut_short`: a stage that is switched off is called all the same. A panic or a dropped task ends the list early.
* `swap_is_seen`, `extra_call_is_seen`: two edits. A second call of the value model whose value is thrown away changes no result at all, and is found.

**Two things that are not the same.** A place in the text is not a call that happens: `error!` stands in the list and runs only for some requests. That a
run calls a function is read from `log`, which follows the evaluator `ReplyPathProof.eval`. The evaluator is written by hand and compared with rustc on
samples. It is not proved against Rust. The limits are in `notes/RankSites.md`.

This does not close `ranker-1`. Which reading of its sentence is meant is for the owner of the repository to say.
-/
namespace RankSites
open RankSitesProof ReplyPathProof RankOrderProof
open Bridge (Rs Val FloatModel)
open ScoringInputs (Ans)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## 1. The text -/

/-- `return`, `?`, `break` and `continue`: what can leave a text before its end, other than a panic. -/
def leaves : Rs → List Unit
  | .ret _ | .tryE _ | .brk | .cont => [()]
  | _ => []

/-- **All calls by name in the parsed `rank`.** In this order:

1. `headSites`: `resolve_params` and `dpp_enabled`, before the paths part.
2. Inside the `if let` for DPP: `setup`, which has four calls and no stage, then `spawn_blocking`, and in its closure `taskSites`. These are the five shared
   calls, the memo, `rank_with_memo` and `ranked_candidates`. After them comes the `format!` in the closure of `map_err`.
3. After the `if let`: `plainSites`, the five shared calls and `ranked_candidates`.

So the text calls a stage at nine places, and not at ten. It uses the names of the stages only to call them: none is passed on, renamed or shadowed.
There is one way out before the end, which is the `return` of the DPP path. -/
theorem text_calls :
    sites (bodyOf Src.rank) = headSites ++
      (setup ++ (⟨[.yes], "task::spawn_blocking"⟩ : Site) :: (taskSites ++ (⟨[.yes, .closure], "format!"⟩ : Site) :: plainSites)) ∧
    stagesAt [.yes, .task] (bodyOf Src.rank) = stages ∧ stagesAt [] (bodyOf Src.rank) = stages.take 4 ∧ stageCount (bodyOf Src.rank) = 9 ∧
    (∀ g ∈ stages, OnlyCalled (bodyOf Src.rank) g) ∧ (Bridge.gather leaves (bodyOf Src.rank)).length = 1 := by decide +kernel

/-! ## 2. The text and a run -/

/-- **What the list says about a run, for every text `f`**, every context and all arguments. `runLog` are the calls of the run.

1. They are calls of the text, in its order, each place at most once.
2. Put other functions behind the names. If they give the same answers to these calls, the result is the same. So no call that matters is missing. The
   functions named in `loose` have to stay, because their calls are not logged: those in a `for`, in the closure of a method, or passed on by name.
3. If a call outside a blocking task panics, `f` panics. So no such call is made up. -/
theorem every_text {F : Type} (G : Ctx F) (f : Rs) (vs : List (Val F)) :
    ((runLog G f vs).map Entry.site).Sublist (sites (bodyOf f)) ∧
    (∀ (fns' : List (String × ScoringInputs.Fn F)) (self : String), RankSitesProof.Keeps G fns' (loose (bodyOf f)) →
      (∀ c ∈ runLog G f vs, answer (relink G fns') c = answer G c) → callFn (relink G fns') self f vs = callFn G self f vs) ∧
    ∀ (self : String), ∀ c ∈ runLog G f vs, Frame.task ∉ c.site.within → answer G c = some .panic → callFn G self f vs = .panic :=
  ⟨run_order G f vs, fun fns' self k ag => run_decides G fns' self f vs k ag, fun self _ i o p => run_counts G self f vs i o p⟩

/-! ## 3. The two paths -/

/-- **A run without DPP.** `h` and `a` are the conditions of `RankOrder.rank_order`. `stageLog` has the shape of `inOrder`, so each stage is called with the
scores that the one before it gave, and only if it gave some.

1. The calls and their arguments. 2. The result. 3. The places are the beginning of `headSites ++ plainSites`, and all of them if there are rows. -/
theorem plain_calls {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) (off : usesDpp v q k = false) :
    runLog (rankCtx fm O) Src.rank [q.enc, v.enc D] = opened O v q ++ stageLog fm O v q D k m (plainLast fm q) ∧
    rankFn fm O [q.enc, v.enc D] = told (plainPath fm O q k m) ∧
    (runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site <+: headSites ++ plainSites ∧
    ∀ rows o, rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" rows, o) →
      (runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site = headSites ++ plainSites :=
  ⟨plain_log h a off, plain_order fm O v q D h a off, plain_places h a off⟩

/-- **A run with DPP.** `pre` are the calls that prepare DPP. Which of them run is not said here, only that they come from `setup` in its order. The rest
is in the blocking task. If the runtime drops the task, its calls are not listed, because the model does not say how far it came. -/
theorem dpp_calls {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) {d : DppCfg α} (hd : v.dpp = some d)
    (on : dppOn k q.core.topic = true) (F : ReplyPathProof.Fits fm q) :
    (∃ pre : List (Entry α), (pre.map Entry.site).Sublist setup ∧ runLog (rankCtx fm O) Src.rank [q.enc, v.enc D] =
      opened O v q ++ (pre ++ if O.dropped then [] else (stageLog fm O v q D k m (dppLast fm O v q k d)).map inTask)) ∧
    rankFn fm O [q.enc, v.enc D] = settled O.dropped (dppPath fm O v q k d m) ∧
    ∃ pre rest : List Site, (runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site = headSites ++ (pre ++ rest) ∧
      pre.Sublist setup ∧ rest <+: taskSites ∧ ∀ rows o, rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" rows, o) → rest = taskSites :=
  ⟨dpp_log h a hd on F, dpp_order fm O v q D h a hd on F, dpp_places h a hd on F⟩

/-- **Without DPP nothing behind `rank_with_memo` can matter**, not even a function that gives no answer or none at all. This follows from the calls of the
run by `every_text`. `RankOrder.dpp_not_called` reads it from the results. -/
theorem plain_without_dpp {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) (off : usesDpp v q k = false)
    (fns' : List (String × ScoringInputs.Fn α))
    (same : ∀ g, g ≠ "dpp_model::rank_with_memo" → Bridge.assoc g fns' = Bridge.assoc g (rankCtx fm O).fns) :
    callFn (relink (rankCtx fm O) fns') "Self" Src.rank [q.enc, v.enc D] = rankFn fm O [q.enc, v.enc D] := by
  have free : ∀ g ∈ loose (bodyOf Src.rank), g ≠ "dpp_model::rank_with_memo" := by decide +kernel
  have other : ∀ x ∈ headSites ++ plainSites, x.name ≠ "dpp_model::rank_with_memo" := by decide +kernel
  exact run_decides (rankCtx fm O) fns' "Self" Src.rank _ (fun g i => same g (free g i)) fun c i =>
    answer_same (same _ (other c.site ((plain_places h a off).1.subset (List.mem_map_of_mem i))))

/-! ## 4. The target `ranker-1` -/

/-- **What holds of the sentence of `ranker-1`**, if it means that DPP comes last where it runs. The calls of the stages in a run are the beginning of the
value model, negativity demotion, content dedup and the critic, and with DPP also `rank_with_memo`. If the run gives rows, they are all of these. -/
theorem stages_by_path {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) :
    (usesDpp v q k = false →
      stagesIn ((runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site) <+: stages.take 4 ∧
      ∀ rows o, rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" rows, o) →
        stagesIn ((runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site) = stages.take 4) ∧
    (usesDpp v q k = true → ReplyPathProof.Fits fm q →
      stagesIn ((runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site) <+: stages ∧
      ∀ rows o, rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" rows, o) →
        stagesIn ((runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site) = stages) := by
  constructor
  · intro off
    have z : stagesIn (headSites ++ plainSites) = stages.take 4 := by decide +kernel
    obtain ⟨p, all⟩ := plain_places (fm := fm) h a off
    have p := stages_prefix p
    rw [z] at p
    exact ⟨p, fun rows o e => (congrArg stagesIn (all rows o e)).trans z⟩
  · intro u F
    obtain ⟨d, hd, on⟩ := (uses_iff v q k).1 u
    have z : stagesIn taskSites = stages := by decide +kernel
    have y : stagesIn headSites = [] := by decide +kernel
    obtain ⟨pre, rest, e, sub, p, all⟩ := dpp_places h a hd on F
    have x : stagesIn ((runLog (rankCtx fm O) Src.rank [q.enc, v.enc D]).map Entry.site) = stagesIn rest := by
      rw [e, stages_append, stages_append, setup_stages sub, y, List.nil_append, List.nil_append]
    have p := stages_prefix p
    rw [z] at p
    rw [x]
    exact ⟨p, fun rows o r => (congrArg stagesIn (all rows o r)).trans z⟩

/-- **Read literally the sentence of `ranker-1` is false**, in the text and in a run. Outside the DPP branch the text has no call of `rank_with_memo`, and
`Cases.bare` gets its rows without one. The same request to a server with DPP has it, after the other four. -/
theorem not_all_on_both :
    "dpp_model::rank_with_memo" ∉ stagesAt [] (bodyOf Src.rank) ∧
    (¬ ∀ (c : Examples.Case) r, c.run = .rows r → "dpp_model::rank_with_memo" ∈ namesOf c) ∧
    (namesOf Cases.bare).filter stages.contains = stages.take 4 ∧ (namesOf Cases.withDpp).filter stages.contains = stages :=
  ⟨by decide +kernel, fun every => absurd (every Cases.bare _ Cases.bare_runs) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-! ## 5. Switches, panics and a dropped task -/

/-- **A stage that is switched off is called all the same.** In `off` demotion and content dedup are off, and the critic has the published weight 0. Their
bodies would panic. The calls are the same as for `Cases.bare`, and the rows are those of the request without them. -/
theorem still_called : off.run = ({} : Examples.Case).run ∧ namesOf off = namesOf Cases.bare :=
  ⟨off_names.1, off_names.2.trans bare_names.symm⟩

/-- **What ends the list early.** If content dedup panics, the critic is not called, on either path. With DPP `rank` then returns an `Err`, without DPP it
panics. If the runtime drops the task, the log ends before it. -/
theorem cut_short :
    (halted.run = .panic ∧ (namesOf halted).filter stages.contains = stages.take 3) ∧
    (haltedDpp.run = .error "String" ∧ (namesOf haltedDpp).filter stages.contains = stages.take 3) ∧
    (given.run = .error "String" ∧ (namesOf given).filter stages.contains = []) := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := halted_names
  rw [a', b', c']
  exact ⟨⟨a, by decide +kernel⟩, ⟨b, by decide +kernel⟩, c, by decide +kernel⟩

/-! ## 6. Edited texts -/

/-- **Content dedup and the critic change places on one path.** The list shows it on that path and leaves the other one alone. `RankOrder.order_matters` has
the scores that change with it. -/
theorem swap_is_seen :
    (stagesAt [] (bodyOf RankOrderProof.Edited.plainSwapped) =
        ["value_model::compute", "negativity_demotion::apply", "critic::apply", "content_dedup::apply"] ∧
      stagesAt [.yes, .task] (bodyOf RankOrderProof.Edited.plainSwapped) = stages) ∧
    (stagesAt [.yes, .task] (bodyOf RankOrderProof.Edited.dppSwapped) =
        ["value_model::compute", "negativity_demotion::apply", "critic::apply", "content_dedup::apply", "dpp_model::rank_with_memo"] ∧
      stagesAt [] (bodyOf RankOrderProof.Edited.dppSwapped) = stages.take 4) ∧
    namesOf Cases.bare RankOrderProof.Edited.plainSwapped ≠ namesOf Cases.bare ∧
    namesOf Cases.withDpp RankOrderProof.Edited.dppSwapped ≠ namesOf Cases.withDpp := by decide +kernel

/-- **An extra call that no result shows.** `Edited.again` calls the value model once more after the critic, on the path without DPP, and throws the value
away. For every request that `rank_order` speaks of, on both paths, the result is the same as for the published text. The list of the text has the tenth
call of a stage, and so has the run. The task is unchanged. -/
theorem extra_call_is_seen :
    (∀ {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)},
      Holding (resolved O v q) k → ∀ {m : Ans (Option (VmOut α))}, ModelGives O v q D k m → (usesDpp v q k = true → ReplyPathProof.Fits fm q) →
      callFn (rankCtx fm O) "Self" RankSitesProof.Edited.again [q.enc, v.enc D] = rankFn fm O [q.enc, v.enc D]) ∧
    stagesAt [] (bodyOf RankSitesProof.Edited.again) = stages.take 4 ++ ["value_model::compute"] ∧
    stagesAt [.yes, .task] (bodyOf RankSitesProof.Edited.again) = stages ∧ stageCount (bodyOf RankSitesProof.Edited.again) = 10 ∧
    (namesOf Cases.bare RankSitesProof.Edited.again).filter stages.contains = stages.take 4 ++ ["value_model::compute"] :=
  ⟨fun fm O v q D _ h _ a F => again_same fm O v q D h a F, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end RankSites
