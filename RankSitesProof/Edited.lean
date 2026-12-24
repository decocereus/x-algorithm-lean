import RankOrderProof.Cases
import RankSitesProof.Runs

/-!
A third edited text of `rank`. On the path without DPP it calls the value model once more, after the critic, and throws the result away. It is made
like the two of `RankOrderProof/Edited.lean`, from the literal in `ReplyPathProof/Source.lean`.

No result shows this call: `again_same`. Only `sites` and the log do.
-/
namespace RankSitesProof
open ReplyPathProof RankOrderProof
open Bridge (Rs Val FloatModel rat)
open ScoringInputs (Ans Sent)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Edited

edited_rank again of ReplyPathProof.Src.rank, "    let served = served_pre_dpp.iter()" => "    value_model::compute(
        &req,
        params.as_ref(),
        ctx.config.as_deref().map(RankingConfig::author_rules),
        compute_value_model,
        &ctx.debias,
    );
    let served = served_pre_dpp.iter()"

end Edited

/-! ## 1. The same results -/

/-- The statement that is added. -/
def extra : Rs := .semi (modelCall (.field (.var "ctx") "config"))
/-- The body of the edited text. -/
def orderedAgain : Rs := opening (part 3 (items Src.rank)) (shared (.field (.var "ctx") "config") (.cons extra (after 9 (items Src.rank))))

/-- Two bodies that end in the same way make the same function. -/
theorem same_call {F : Type} {G : Ctx F} {self n : String} {ps rt a b : Rs} {vs : List (Val F)} {e : ScoringInputs.Env F} (sa : safe (.blk a) = true)
    (sb : safe (.blk b) = true) (f : ScoringInputs.frame ps vs = some e) (h : stmts G a e.reverse = stmts G b e.reverse) :
    callFn G self (.fn n ps rt (.blk a)) vs = callFn G self (.fn n ps rt (.blk b)) vs := by
  have h : eval G (.blk a) e.reverse = eval G (.blk b) e.reverse := congrArg (ScoringInputs.Res.pop e.reverse.length) h
  simp only [callFn, sa, sb, f, reduceIte, h]

/-- After the critic the added statement gives a value that nobody reads. -/
theorem extra_run {α : Type} [Arith α] {fm : FloatModel α} {O : Outside α} {cf w : Bool} {Q P D V W : Val α} {vm : Option (VmOut α)}
    (model : O.compute (modelGets Q P D cf w) = .ok (modelV vm, [none, none, none, none, none])) {s : ScoringInputs.Env α}
    (hc : ScoringInputs.look "ctx" s = some (.val (.struct "RankContext" [("dpp", W), ("debias", D), ("config", if cf then .some configV else .none)])))
    (hq : ScoringInputs.look "req" s = some (.val Q)) (hp : ScoringInputs.look "params" s = some (.val P))
    (hw : ScoringInputs.look "compute_value_model" s = some (.val (.bool w))) (hn : ∀ g ∈ called, ScoringInputs.look g s = none) (e t : Rs) :
    stmts (rankCtx fm O) (.cons extra (.cons e t)) (("served_pre_dpp", .val V) :: ("value_model", .val (modelV vm)) :: s) =
      stmts (rankCtx fm O) (.cons e t) (("served_pre_dpp", .val V) :: ("value_model", .val (modelV vm)) :: s) := by
  generalize hs : (("served_pre_dpp", .val V) :: ("value_model", .val (modelV vm)) :: s : ScoringInputs.Env α) = s1
  have hc' : ScoringInputs.look "ctx" s1 =
      some (.val (.struct "RankContext" [("dpp", W), ("debias", D), ("config", if cf then .some configV else .none)])) := by
    subst hs; simp [ScoringInputs.look, hc]
  have cfg : eval (rankCtx fm O) (.field (.var "ctx") "config") s1 = .ok (if cf then .some configV else .none) s1 := by simp [sir, hc']
  have n : ∀ g ∈ called, ScoringInputs.look g s1 = none := by
    intro g hg
    have n1 : "served_pre_dpp" ≠ g := by rintro rfl; simp [called] at hg
    have n2 : "value_model" ≠ g := by rintro rfl; simp [called] at hg
    subst hs
    simp [ScoringInputs.look, n1, n2, hn g hg]
  have me := model_ok (O := O) (fm := fm) (s := s1) model cfg (by subst hs; simp [ScoringInputs.look, hq]) (by subst hs; simp [ScoringInputs.look, hp])
    (by subst hs; simp [ScoringInputs.look, hw]) hc' rfl n
  unfold extra
  rw [semi_step]
  have x : eval (rankCtx fm O) (.semi (modelCall (.field (.var "ctx") "config"))) s1 = .ok unit s1 := by
    show (eval (rankCtx fm O) (modelCall (.field (.var "ctx") "config")) s1).bind (fun _ s => .ok unit s) = _
    rw [me]
    rfl
  rw [x]
  rfl

/-- **The added call changes no result.** This holds for all requests, servers and stages that `rank_order` speaks of, on both paths. Also if the value
model panics: then `rank` never comes to the second call. -/
theorem again_same {α : Type} [Arith α] (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) {k : Option (Switches α)}
    (h : Holding (resolved O v q) k) {m : Ans (Option (VmOut α))} (a : ModelGives O v q D k m) (F : usesDpp v q k = true → ReplyPathProof.Fits fm q) :
    callFn (rankCtx fm O) "Self" Edited.again [q.enc, v.enc D] = rankFn fm O [q.enc, v.enc D] := by
  have shape : ∃ n ps rt, Edited.again = .fn n ps rt (.blk orderedAgain) ∧ Src.rank = .fn n ps rt (.blk ordered) ∧ safe (.blk orderedAgain) = true ∧
      safe (.blk ordered) = true ∧ ScoringInputs.frame ps [q.enc, v.enc D] = some [("req", .val q.enc), ("ctx", .val (v.enc D))] :=
    ⟨_, _, _, rfl, rfl, by decide +kernel, by decide +kernel, rfl⟩
  obtain ⟨n, ps, rt, e1, e2, s1, s2, f⟩ := shape
  unfold rankFn
  rw [e1, e2]
  refine same_call s1 s2 f ?_
  show stmts (rankCtx fm O) orderedAgain [("ctx", .val (v.enc D)), ("req", .val q.enc)] =
    stmts (rankCtx fm O) ordered [("ctx", .val (v.enc D)), ("req", .val q.enc)]
  unfold orderedAgain ordered
  rw [start_run h, start_run h]
  show stmts _ (.cons (part 3 (items Src.rank)) (.cons (.letS (.var "value_model") .nil _ .nil) _)) _ =
    stmts _ (.cons (part 3 (items Src.rank)) (.cons (.letS (.var "value_model") .nil _ .nil) _)) _
  rw [any_step rfl, any_step rfl]
  cases u : usesDpp v q k with
  | true =>
    -- the branch returns, or panics
    obtain ⟨d, hd, on⟩ := (uses_iff v q k).1 u
    have work : ∃ r, Works fm O v q D k (tuned fm d k q.dpp) r := by
      cases m with
      | ok vm => exact ⟨_, works_diverse h a _⟩
      | panic => exact ⟨_, works_panic a _⟩
      | stuck _ => exact False.elim a
    obtain ⟨r, work⟩ := work
    rw [on, branch_run h (F u) hd work]
    cases settled O.dropped r <;> rfl
  | false =>
    rw [skip_run _ _ _ u]
    have cfg : eval (rankCtx fm O) (.field (.var "ctx") "config") (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) =
        .ok (if v.config then .some configV else .none) (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) := by
      simp [start, ctxFields, Server.enc, sir]
    have c : ∀ g ∈ called, ScoringInputs.look g (start q.enc (paramsO (resolved O v q)) (ctxFields v D) (wants q k) (dppOn k q.core.topic)) = none := by
      simp [called, start, ScoringInputs.look]
    show stmts _ (shared (.field (.var "ctx") "config") (.cons extra (.cons (part 9 (items Src.rank)) (.cons (part 10 (items Src.rank)) .nil)))) _ =
      stmts _ (shared (.field (.var "ctx") "config") (.cons (part 9 (items Src.rank)) (.cons (part 10 (items Src.rank)) .nil))) _
    cases m with
    | stuck _ => exact False.elim a
    | panic => rw [shared_panic a cfg rfl rfl rfl rfl rfl c, shared_panic a cfg rfl rfl rfl rfl rfl c]
    | ok vm =>
      have H := facts (fm := fm) h a
      rw [shared_run H cfg rfl rfl rfl rfl rfl c, shared_run H cfg rfl rfl rfl rfl rfl c]
      cases chain fm O k (before vm q.core.candidates) with
      | panic => rfl
      | stuck _ => rfl
      | ok l => exact extra_run H.model rfl rfl rfl rfl c _ _

/-! ## 2. Other places -/

/-- The names of the calls in one run of a text on a small request. -/
def namesOf (c : Examples.Case) (text : Rs := Src.rank) : List String := (runLog (rankCtx rat c.outside) text c.args).map fun x => x.site.name

/-- The runs of `RankOrderProof/Cases.lean`, by their calls. -/
theorem bare_names : namesOf Cases.bare = ["resolve_params", "dpp_enabled"] ++ firstFive ++ ["ranked_candidates"] := by decide +kernel
theorem with_names : namesOf Cases.withDpp = ["resolve_params", "dpp_enabled", "HashMap::new"] ++ firstFive ++
    ["EmbeddingMemo::default", "dpp_model::rank_with_memo", "ranked_candidates"] := by decide +kernel
theorem again_names : namesOf Cases.bare Edited.again = ["resolve_params", "dpp_enabled"] ++ firstFive ++ ["value_model::compute", "ranked_candidates"] ∧
    namesOf Cases.withDpp Edited.again = namesOf Cases.withDpp := by decide +kernel
theorem swapped_names :
    namesOf Cases.bare RankOrderProof.Edited.plainSwapped = ["resolve_params", "dpp_enabled", "value_model::compute", "served_pre_dpp_scores",
      "negativity_demotion::apply", "critic::apply", "content_dedup::apply", "ranked_candidates"] ∧
    namesOf Cases.withDpp RankOrderProof.Edited.dppSwapped = ["resolve_params", "dpp_enabled", "HashMap::new", "value_model::compute", "served_pre_dpp_scores",
      "negativity_demotion::apply", "critic::apply", "content_dedup::apply", "EmbeddingMemo::default", "dpp_model::rank_with_memo", "ranked_candidates"] ∧
    namesOf Cases.bare RankOrderProof.Edited.dppSwapped = namesOf Cases.bare ∧
    namesOf Cases.withDpp RankOrderProof.Edited.plainSwapped = namesOf Cases.withDpp := by decide +kernel

/-- With every switch off the stages are called all the same. -/
def off : Examples.Case := { table := Examples.params [("NegativityDemotionEnabled", .bool false), ("ContentDedupEnabled", .bool false)],
  demote := fun _ => .panic, dedup := fun _ => .panic, critic := fun _ => .panic }
theorem off_names : off.run = ({} : Examples.Case).run ∧ namesOf off = ["resolve_params", "dpp_enabled"] ++ firstFive ++ ["ranked_candidates"] := by decide +kernel

/-- A panic in content dedup, on each path, and a task that the runtime gives up. -/
def halted : Examples.Case := { Cases.bare with dedup := fun _ => .panic }
def haltedDpp : Examples.Case := { Cases.withDpp with dedup := fun _ => .panic }
def given : Examples.Case := { Cases.withDpp with dropped := true }
theorem halted_names :
    (halted.run = .panic ∧ namesOf halted = ["resolve_params", "dpp_enabled", "value_model::compute", "served_pre_dpp_scores", "negativity_demotion::apply",
      "content_dedup::apply"]) ∧
    (haltedDpp.run = .error "String" ∧ namesOf haltedDpp = ["resolve_params", "dpp_enabled", "HashMap::new", "value_model::compute", "served_pre_dpp_scores",
      "negativity_demotion::apply", "content_dedup::apply"]) ∧
    (given.run = .error "String" ∧ namesOf given = ["resolve_params", "dpp_enabled", "HashMap::new"]) := by decide +kernel

end RankSitesProof
