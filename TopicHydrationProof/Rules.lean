import TopicFilterProof.Rules
import TopicHydrationProof.Shape

/-!
# Rules for the forms of the hydrator, and the functions that `apply` calls

Most rules are from `CarouselSelectionProof/Steps.lean` and `TopicFilterProof/Rules.lean`. This file adds `return` out of a block, a `for` loop that may leave by `return`,
an assignment, and a call that changes what its `&mut` argument points to. Then it runs `TopicFilteringExperiment::parse`, `topic_ids_for_experiment`, `resolve` and
`experiment`, each on every input.
-/
namespace TopicHydration
open Bridge
open TopicFilter (idV idsV not_let stmt_last let_plain blk_to ite_run ite_no arm_yes find_top var_top args_ref ids_ok bulk_helper excluded_helper pop_one pop_two)
open CarouselSelectionProof (turn blk_run blk_last guard_skip guard_ret or_run letc_run letc_no args_nil call_run meth_run lib_run mtch_run unit_run callFn_run)
variable {F : Type} {G : Ctx F} {s s' u : Env F} {v w : Val F}

/-! ## Forms -/

theorem blk_ret {ss : Rs} (h : stmts G ss s = .ret v s') (hp : popTo s.length s' = u) : eval G (.blk ss) s = .ret v u := by
  rw [blk_run, h]
  exact congrArg (Res.ret v) hp
/-- `if` with a test that holds, and a `return` in its block. -/
theorem ite_ret {c x y : Rs} {t : Env F} (hc : eval G c s = .ok (.bool true) s') (hx : eval G x s' = .ret v u) (hp : popTo s.length u = t) :
    eval G (.ite c x y) s = .ret v t := by
  rw [ite_run, hc]
  simp only [bind_ok, asBool, ite_true, hx, Res.pop, hp]

/-- A statement with one after it, whatever it gives. -/
theorem stmts_two {e h t : Rs} (hl : TopicFilter.isLet e = false) : stmts G (.cons e (.cons h t)) s = (eval G e s).bind fun _ s => stmts G (.cons h t) s := by
  have no := not_let hl
  cases e <;> first | rfl | exact (no _ _ _ _ rfl).elim
/-- `for p in it { b }`, whatever its turns give. -/
theorem for_eq {p it b : Rs} {vs : List (Val F)} (hi : eval G it s = .ok v s) (hv : iterOf G.fm s v = some vs) :
    eval G (.forE p it b) s = forLoop (turn G p b) vs s := by
  have e : eval G (.forE p it b) s = (eval G it s).bind fun v s => match iterOf G.fm s v with
      | .some vs => forLoop (turn G p b) vs s
      | .none => .stuck "for" := by
    first | rfl | (simp only [eval, turn]; done)
  rw [e, hi, bind_ok, hv] <;> rfl

theorem loop_ok {f : Val F → Env F → Res F (Val F)} {x : Val F} {xs : List (Val F)} (h : f x s = .ok v s') : forLoop f (x :: xs) s = forLoop f xs s' := by
  simp only [forLoop, h]
theorem loop_cont {f : Val F → Env F → Res F (Val F)} {x : Val F} {xs : List (Val F)} (h : f x s = .cont s') : forLoop f (x :: xs) s = forLoop f xs s' := by
  simp only [forLoop, h]
theorem loop_ret {f : Val F → Env F → Res F (Val F)} {x : Val F} {xs : List (Val F)} (h : f x s = .ret v s') : forLoop f (x :: xs) s = .ret v s' := by
  simp only [forLoop, h]

/-- `a = b;` -/
theorem assign_run {a b : Rs} {pl : Place F} (hb : eval G b s = .ok v s) (hp : place G a s = .ok (some pl) s) (hr : isRef v = false)
    (hw : writePl G.fm pl v s = some s') : eval G (.assign a b) s = .ok .unit s' := by
  first
  | (simp only [eval, hb, bind_ok, hp, hr, Bool.false_eq_true, ite_false, hw, need]; done)
  | (simp [eval, hb, hp, hr, hw, need]; done)

/-- A call that changes what a `&mut` argument points to. `u` is what the caller has after it. -/
theorem callFn_out {self n : String} {ps rt body : Rs} {as : List (Arg F)} {e : List (String × Val F)} (h1 : argsOk as = true)
    (h2 : frame G.fm s ps as = some (e, [])) (h3 : eval { G with clos := [], self := self } body e.reverse = .ok v s') (h4 : copyOut G.fm s' 0 ps as s = some u) :
    callFn G self (.fn n ps rt body) as s = .ok (coerceF G.fm rt v) u := by
  unfold callFn
  simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false, h2, h3, h4, need, bind_ok]

/-! ## `match` on a text -/

theorem str_hit {x t : String} {b r : Rs} (h : t = x) (hb : eval G b s = .ok v s) : arms G (.cons (.arm (.str x) .nil b) r) (.str t) s = .ok v s := by
  have e : bindPat G.fm s (.str x) (.str t) = matchIf (some (decide (t = x))) := by kernel_rfl
  rw [decide_eq_true h] at e
  exact arm_yes [] (e.trans rfl) hb
theorem str_miss {x t : String} {b r : Rs} (h : t ≠ x) : arms G (.cons (.arm (.str x) .nil b) r) (.str t) s = arms G r (.str t) s := by
  have e : bindPat G.fm s (.str x) (.str t) = matchIf (some (decide (t = x))) := by kernel_rfl
  rw [decide_eq_false h] at e
  exact CarouselSelectionProof.arm_no (e.trans rfl)

variable (fm : FloatModel F)

/-- The context in which `Bridge` runs the bodies of the two functions of `candidate_features.rs`. -/
def inFeatures : Ctx F := { featureCtx fm with clos := [], self := "Self" }

theorem parse_arms (t : String) (s : Env F) : arms (inFeatures fm) parseArms (.str t) s = .ok (Kind.parse t).val s := by
  unfold Kind.parse
  by_cases h1 : t = "Unfiltered"
  · rw [ite_eq_left h1]; exact str_hit h1 (by kernel_rfl)
  rw [ite_eq_right h1]; refine (str_miss h1).trans ?_
  by_cases h2 : t = "CuratedV0"
  · rw [ite_eq_left h2]; exact str_hit h2 (by kernel_rfl)
  rw [ite_eq_right h2]; refine (str_miss h2).trans ?_
  by_cases h3 : t = "CuratedV0V1"
  · rw [ite_eq_left h3]; exact str_hit h3 (by kernel_rfl)
  rw [ite_eq_right h3]; refine (str_miss h3).trans ?_
  by_cases h4 : t = "PostBased90Pct"
  · rw [ite_eq_left h4]; exact str_hit h4 (by kernel_rfl)
  rw [ite_eq_right h4]; refine (str_miss h4).trans ?_
  by_cases h5 : t = "PostBased75Pct"
  · rw [ite_eq_left h5]; exact str_hit h5 (by kernel_rfl)
  rw [ite_eq_right h5]; refine (str_miss h5).trans ?_
  by_cases h6 : t = "PostBased50Pct"
  · rw [ite_eq_left h6]; exact str_hit h6 (by kernel_rfl)
  rw [ite_eq_right h6]; refine (str_miss h6).trans ?_
  exact arm_yes [] (by kernel_rfl) (by kernel_rfl)

/-- **`TopicFilteringExperiment::parse`, by its text.** -/
theorem parse_text (t : String) (s : Env F) : parseFn fm [.val (.str t)] s = .ok (Kind.parse t).val s := by
  have body : eval (inFeatures fm) (.blk (.cons (.mtch (.var "s") parseArms) .nil)) [("s", .str t)] = .ok (Kind.parse t).val [("s", .str t)] :=
    blk_last (not_let rfl) (Eq.trans (mtch_run (var_top _ _ _)) (parse_arms fm t _))
  have call : callFn (featureCtx fm) "Self" (.fn "parse" parseParams (.ty "Self" .nil) (.blk (.cons (.mtch (.var "s") parseArms) .nil))) [.val (.str t)] s =
      .ok (coerceF (featureCtx fm).fm (.ty "Self" .nil) (Kind.parse t).val) s :=
    callFn_run (s' := [("s", .str t)]) (e := [("s", .str t)]) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  rw [← parse_shape] at call
  refine Eq.trans call ?_
  kernel_rfl

/-- **`topic_ids_for_experiment`, by its text.** -/
theorem labels_text (a : Answer) (k : Kind) (s : Env F) : labelsFn fm [.val a.enc, .val k.val] s = .ok (optV idsV (a.labels k)) s := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  cases k with
  | unfiltered => cases a1 <;> kernel_rfl
  | curatedV0 => cases a2 <;> kernel_rfl
  | curatedV0V1 => cases a3 <;> kernel_rfl
  | post90 => cases a4 <;> kernel_rfl
  | post75 => cases a5 <;> kernel_rfl
  | post50 => cases a6 <;> kernel_rfl

/-! ## The overrides -/

theorem same_id (a b : Int) : eqTrue fm (idV a) (idV b) = decide (a = b) := eqTrue_int fm .i64 a b

theorem key_lookup (m : List (Int × Kind)) (t : Int) : lookupKey fm (idV t) (m.map overrideV) = (override m t).map Kind.val := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨a, k⟩ := e
    have step : lookupKey fm (idV t) (((a, k) :: m).map overrideV) =
        if eqTrue fm (idV a) (idV t) then some k.val else lookupKey fm (idV t) (m.map overrideV) := by kernel_rfl
    rw [step, same_id, ih]
    by_cases h : a = t
    · have o : override ((a, k) :: m) t = some k := ite_eq_left h
      rw [o, decide_eq_true h] <;> rfl
    · have o : override ((a, k) :: m) t = override m t := ite_eq_right h
      rw [o, decide_eq_false h] <;> rfl

def inResolve : Ctx F := { resolveCtx fm with clos := [], self := "Self" }
/-- The arguments of `resolve`, the last one first. -/
def resolveVars (m : List (Int × Kind)) (ts : List Int) (k : Kind) : Env F := [("default", k.val), ("query_topic_ids", idsV ts), ("self", overridesV m)]

section
variable (m : List (Int × Kind)) (ts : List Int) (k : Kind) (t : Int)

/-- `self.overrides.get(&tid)` -/
theorem lookup_run : eval (inResolve fm) lookupTree (("tid", idV t) :: resolveVars m ts k) = .ok (optV Kind.val (override m t)) (("tid", idV t) :: resolveVars m ts k) := by
  have keys : keyed fm "get" (.map (m.map overrideV)) [.val (idV t)] = true := by
    have e : keyed fm "get" (.map (m.map overrideV)) [.val (idV t)] = keysOk fm ((m.map overrideV).map (·.1)) (idV t) := by kernel_rfl
    have g : (m.map (overrideV (F := F))).map (·.1) = (m.map (·.1)).map idV := by rw [List.map_map, List.map_map] <;> rfl
    rw [e, g]
    exact ids_ok fm _ t
  refine Eq.trans (lib_run (v := .map (m.map overrideV)) (w := .map (m.map overrideV)) M.get (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl)
    (by kernel_rfl) (args_ref (find_top _ _ _)) rfl keys) ?_
  have e : M.get fm (.map (m.map overrideV)) [.val (idV t)] (("tid", idV t) :: resolveVars m ts k) =
      .ok (match lookupKey fm (idV t) (m.map overrideV) with | .some v => .some v | .none => .none) (("tid", idV t) :: resolveVars m ts k) := by kernel_rfl
  refine Eq.trans e ?_
  rw [key_lookup]
  cases override m t <;> rfl

theorem override_turn : turn (inResolve fm) (.var "tid") overrideTurn (idV t) (resolveVars m ts k) = match override m t with
    | some e => .ret e.val (resolveVars m ts k)
    | none => .ok .unit (resolveVars m ts k) := by
  refine Eq.trans (b := Res.pop (resolveVars (F := F) m ts k).length (eval (inResolve fm) overrideTurn (("tid", idV t) :: resolveVars m ts k))) (by kernel_rfl) ?_
  have look := lookup_run fm m ts k t
  cases h : override m t with
  | none =>
    rw [h] at look
    have one : eval (inResolve fm) overrideTurn (("tid", idV t) :: resolveVars m ts k) = .ok .unit (("tid", idV t) :: resolveVars m ts k) :=
      blk_last (not_let rfl) (ite_no (letc_no look (by kernel_rfl)) (popTo_self _) (unit_run _) (popTo_self _))
    rw [one]
    exact congrArg (Res.ok Val.unit) (pop_one _ _)
  | some e =>
    rw [h] at look
    have out : eval (inResolve fm) (.blk (.cons (.semi (.ret (.var "exp"))) .nil)) (("exp", e.val) :: ("tid", idV t) :: resolveVars m ts k) =
        .ret e.val (("exp", e.val) :: ("tid", idV t) :: resolveVars m ts k) := by kernel_rfl
    have one : eval (inResolve fm) overrideTurn (("tid", idV t) :: resolveVars m ts k) = .ret e.val (("tid", idV t) :: resolveVars m ts k) :=
      blk_ret (Eq.trans (stmt_last rfl) (ite_ret (letc_run [("exp", e.val)] look (by kernel_rfl)) out (pop_one _ _))) (popTo_self _)
    rw [one]
    exact congrArg (Res.ret e.val) (pop_one _ _)

theorem override_loop (some' : List Int) : forLoop (turn (inResolve fm) (.var "tid") overrideTurn) (some'.map idV) (resolveVars m ts k) = match firstOverride m some' with
    | some e => .ret e.val (resolveVars m ts k)
    | none => .ok .unit (resolveVars m ts k) := by
  induction some' with
  | nil => rfl
  | cons a r ih =>
    have one := override_turn fm m ts k a
    cases h : override m a with
    | none =>
      have first' : firstOverride m (a :: r) = firstOverride m r := by simp only [firstOverride, h]
      rw [h] at one
      rw [List.map_cons, loop_ok one, first']
      exact ih
    | some e =>
      have first' : firstOverride m (a :: r) = some e := by simp only [firstOverride, h]
      rw [h] at one
      rw [List.map_cons, loop_ret one, first'] <;> rfl
end

theorem no_override (ts : List Int) : firstOverride [] ts = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

/-- **`resolve`, by its text**: the override of the first requested topic that has one, else the default. -/
theorem resolve_text (m : List (Int × Kind)) (ts : List Int) (k : Kind) (s : Env F) :
    resolveFn fm [.val (overridesV m), .val (idsV ts), .val k.val] s = .ok ((firstOverride m ts).getD k).val s := by
  have body : eval (inResolve fm) resolveBody (resolveVars m ts k) = .ok ((firstOverride m ts).getD k).val (resolveVars m ts k) ∨
      eval (inResolve fm) resolveBody (resolveVars m ts k) = .ret ((firstOverride m ts).getD k).val (resolveVars m ts k) := by
    cases m with
    | nil =>
      refine .inr (blk_ret (s' := resolveVars [] ts k) ?_ (popTo_self _))
      rw [no_override]
      exact guard_ret (by kernel_rfl) (by kernel_rfl)
    | cons e m =>
      have loop : eval (inResolve fm) overrideLoop (resolveVars (e :: m) ts k) = match firstOverride (e :: m) ts with
          | some o => .ret o.val (resolveVars (e :: m) ts k)
          | none => .ok .unit (resolveVars (e :: m) ts k) :=
        (for_eq (v := idsV ts) (vs := ts.map idV) (by kernel_rfl) rfl).trans (override_loop fm (e :: m) ts k ts)
      have rest : stmts (inResolve fm) (.cons (.ite noOverrides (.blk (.cons (.semi (.ret (.var "default"))) .nil)) (.tup .nil)) (.cons overrideLoop (.cons (.var "default") .nil)))
          (resolveVars (e :: m) ts k) = (eval (inResolve fm) overrideLoop (resolveVars (e :: m) ts k)).bind fun _ s => stmts (inResolve fm) (.cons (.var "default") .nil) s :=
        (guard_skip (s' := resolveVars (e :: m) ts k) (by kernel_rfl) (popTo_self _)).trans (stmts_two rfl)
      rw [loop] at rest
      cases h : firstOverride (e :: m) ts with
      | none =>
        rw [h] at rest
        exact .inl (blk_to (s' := resolveVars (e :: m) ts k) (rest.trans (by kernel_rfl)) (popTo_self _))
      | some o =>
        rw [h] at rest
        exact .inr (blk_ret (s' := resolveVars (e :: m) ts k) (rest.trans rfl) (popTo_self _))
  have call : callFn (resolveCtx fm) "Self" (.fn "resolve" resolveParams (.ty "TopicFilteringExperiment" .nil) resolveBody) [.val (overridesV m), .val (idsV ts), .val k.val] s =
      .ok (coerceF (resolveCtx fm).fm (.ty "TopicFilteringExperiment" .nil) ((firstOverride m ts).getD k).val) s :=
    callFn_run (s' := resolveVars m ts k) (e := [("self", overridesV m), ("query_topic_ids", idsV ts), ("default", k.val)]) (by kernel_rfl) (by kernel_rfl) body (by kernel_rfl)
  rw [← resolve_shape] at call
  refine Eq.trans call ?_
  kernel_rfl

/-! ## The experiment -/

section
variable (table : Table) (q : Request F)

def inExperiment : Ctx F := { experimentCtx fm table with clos := [], self := "Self" }

theorem wide_run : eval (inExperiment fm table) isWide [("query", q.ask.enc)] = .ok (.bool q.wide) [("query", q.ask.enc)] :=
  or_run (x := decide (6 < q.topics.length)) (y := !q.excluded.isEmpty)
    (Eq.trans (meth_run (f := TopicFilter.helper fm TopicFilter.Src.isBulkTopicRequest) (w := q.ask.enc) (by kernel_rfl) (var_top _ _ _) (args_nil _) rfl) (bulk_helper fm q.ask _))
    fun _ => Eq.trans (meth_run (f := TopicFilter.helper fm TopicFilter.Src.hasExcludedTopics) (w := q.ask.enc) (by kernel_rfl) (var_top _ _ _) (args_nil _) rfl)
      (excluded_helper fm q.ask _)

/-- **`experiment`, by its text.** -/
theorem experiment_text (s : Env F) : experimentFn fm table [.val q.ask.enc] s = .ok (chosen table q).val s := by
  have test := wide_run fm table q
  have body : eval (inExperiment fm table) experimentBody [("query", q.ask.enc)] = .ok (chosen table q).val [("query", q.ask.enc)] ∨
      eval (inExperiment fm table) experimentBody [("query", q.ask.enc)] = .ret (chosen table q).val [("query", q.ask.enc)] := by
    cases h : q.wide with
    | true =>
      have e : chosen table q = .unfiltered := ite_eq_left h
      rw [h] at test
      rw [e]
      exact .inr (blk_ret (guard_ret test (by kernel_rfl)) (popTo_self _))
    | false =>
      have e : chosen table q = (firstOverride (table q.overrides) q.topics).getD (Kind.parse q.id) := ite_eq_right fun g => Bool.false_ne_true (h.symm.trans g)
      rw [h] at test
      rw [e]
      have one : eval (inExperiment fm table) defaultTree [("query", q.ask.enc)] = .ok (Kind.parse q.id).val [("query", q.ask.enc)] :=
        Eq.trans (call_run (f := parseFn fm) (vs := [.val (.str q.id)]) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)) (parse_text fm q.id _)
      have two : eval (inExperiment fm table) overridesTree [("default_experiment", (Kind.parse q.id).val), ("query", q.ask.enc)] =
          .ok (overridesV (table q.overrides)) [("default_experiment", (Kind.parse q.id).val), ("query", q.ask.enc)] :=
        Eq.trans (call_run (f := overridesFn table) (vs := [.val (.str q.overrides)]) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)) rfl
      have three : eval (inExperiment fm table) resolveCall
          [("override_map", overridesV (table q.overrides)), ("default_experiment", (Kind.parse q.id).val), ("query", q.ask.enc)] =
          .ok ((firstOverride (table q.overrides) q.topics).getD (Kind.parse q.id)).val
          [("override_map", overridesV (table q.overrides)), ("default_experiment", (Kind.parse q.id).val), ("query", q.ask.enc)] :=
        Eq.trans (meth_run (f := resolveFn fm) (w := overridesV (table q.overrides)) (vs := [.val (idsV q.topics), .val (Kind.parse q.id).val]) (by kernel_rfl)
          (var_top _ _ _) (by kernel_rfl) rfl) (resolve_text fm _ _ _ _)
      refine .inl (blk_to (Eq.trans (guard_skip test (popTo_self _)) (Eq.trans (let_plain one) (Eq.trans (let_plain two) (Eq.trans (stmt_last rfl) three)))) (pop_two _ _ _))
  have call : callFn (experimentCtx fm table) "Self" (.fn "experiment" experimentParams (.ty "TopicFilteringExperiment" .nil) experimentBody) [.val q.ask.enc] s =
      .ok (coerceF (experimentCtx fm table).fm (.ty "TopicFilteringExperiment" .nil) (chosen table q).val) s :=
    callFn_run (s' := [("query", q.ask.enc)]) (e := [("query", q.ask.enc)]) (by kernel_rfl) (by kernel_rfl) body (by kernel_rfl)
  rw [← experiment_shape] at call
  refine Eq.trans call ?_
  kernel_rfl
end

end TopicHydration
