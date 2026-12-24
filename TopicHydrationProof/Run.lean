import TopicFilterProof.Run
import TopicHydrationProof.Rules

/-!
# The runs of `enable`, `experiment` and `apply`, and of `filter` after them

`apply_run` runs the published text on every list of posts, every list of lookups and every table of overrides. `both_run` gives what it leaves to the published `filter`.
-/
namespace TopicHydration
open Bridge
open TopicFilter (Post idsV postsV not_let stmt_last let_plain blk_to ite_yes ite_no find_top find_over var_top pop_one topic_helper excluded_helper outcome resultV run_of)
open CarouselSelectionProof (let_run semi_run semi_last turn blk_last or_run args_nil args_var args_clos clo_run call_run meth_run mut_run lib_run for_run var_run callFn_run)
variable {F : Type}

/-! ## The variables, the last one first -/

/-- `&mut candidates[i]` -/
def refAt (i : Nat) : Val F := .ref 2 [.idx i]
/-- The arguments of `apply`. -/
def args4 (q : Request F) (cs : List (Post F)) (vals : List Look) : Env F := [("values", looksV vals), ("candidates", postsV cs), ("query", q.ask.enc), ("self", selfV)]
/-- In the loop. -/
def loopVars (k : Kind) (q : Request F) (cs : List (Post F)) (vals : List Look) : Env F :=
  ("need_unfiltered", .bool k.needs) :: ("experiment", k.val) :: args4 q cs vals
/-- In one turn, after `let Some(topics) = topics`. -/
def turnVars (o : Option Answer) (i : Nat) (k : Kind) (q : Request F) (cs : List (Post F)) (vals : List Look) : Env F :=
  ("topics", topicsV o) :: ("topics", .some (topicsV o)) :: ("candidate", refAt i) :: loopVars k q cs vals

variable (fm : FloatModel F) (table : Table)

/-- The context in which `Bridge` runs the body of `apply`. -/
def inApply : Ctx F := { applyCtx fm table with clos := [], self := "Self" }

/-! ## The labels of one post -/

theorem topics_rd (s : Env F) (o : Option Answer) : rd fm s (topicsV o) = some (topicsV o) := by cases o <;> rfl

/-- The closure `topic_ids`, for the experiment `k` in the variable `experiment`. -/
theorem labels_run {s : Env F} {l m : Nat} (o : Option Answer) (k : Kind) (ho : find "topics" s = some (l, topicsV o)) (hk : find "experiment" s = some (m, k.val)) :
    eval (inApply fm table) labelsTree s = .ok (optV idsV (o.bind (·.labels k))) s := by
  have ref : eval (inApply fm table) (.mcall (.var "topics") "as_ref" .nil .nil) s = .ok (topicsV o) s :=
    Eq.trans (lib_run M.same (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) (var_run ho) (args_nil _) (topics_rd fm s o) (by kernel_rfl)) rfl
  refine Eq.trans (lib_run M.andThen (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) ref (args_clos (args_nil s)) (topics_rd fm s o) (by kernel_rfl)) ?_
  cases o with
  | none => rfl
  | some a =>
    show CarouselSelectionProof.clo (inApply fm table) (.cons (.var "topics") .nil)
      (.mcall (.mcall (.var "topics") "topic_ids_for_experiment" .nil (.cons (.var "experiment") .nil)) "cloned" .nil .nil) [a.enc] s = .ok (optV idsV (a.labels k)) s
    refine clo_run [("topics", a.enc)] (by kernel_rfl) ?_
    have one : eval (inApply fm table) (.mcall (.var "topics") "topic_ids_for_experiment" .nil (.cons (.var "experiment") .nil)) (("topics", a.enc) :: s) =
        .ok (optV idsV (a.labels k)) (("topics", a.enc) :: s) :=
      Eq.trans (meth_run (f := labelsFn fm) (w := a.enc) (by kernel_rfl) (var_top _ _ _) (args_var (Eq.trans (find_over (by decide) _ _) hk) (args_nil _)) rfl) (labels_text fm a k _)
    have same : rd fm (("topics", a.enc) :: s) (optV idsV (a.labels k)) = some (optV idsV (a.labels k)) := by cases a.labels k <;> rfl
    exact Eq.trans (lib_run M.same (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) one (args_nil _) same (by kernel_rfl)) rfl

/-- `topic_ids(a)`, where `a` gives the experiment `k`. -/
theorem call_labels {s : Env F} {l : Nat} {a : Rs} (o : Option Answer) (k : Kind) (ho : find "topics" s = some (l, topicsV o))
    (ha : eval (inApply fm table) a s = .ok k.val s) :
    eval (inApply fm table) (.blk (.cons (.letS (.var "experiment") .nil a .nil) (.cons (.blk (.cons labelsTree .nil)) .nil))) s =
      .ok (optV idsV (o.bind (·.labels k))) s :=
  blk_to (Eq.trans (let_plain ha) (Eq.trans (stmt_last rfl)
    (blk_last (not_let rfl) (labels_run fm table o k (Eq.trans (find_over (by decide) _ _) ho) (find_top _ _ _))))) (pop_one _ _)

/-! ## One assignment -/

/-- A write to a field of the post with `done.length` posts before it. -/
theorem write_field (f : String) (new : Val F) (c c' : Post F) (done todo : List (Post F)) (h : writeP fm new [.fld f] c.enc = some c'.enc) :
    writeP fm new [.idx done.length, .fld f] (postsV (done ++ c :: todo)) = some (postsV (done ++ c' :: todo)) := by
  have step : writeP fm new [.idx done.length, .fld f] (postsV (done ++ c :: todo)) =
      ((done ++ c :: todo).map Post.enc)[done.length]?.bind fun u =>
        (writeP fm new [.fld f] u).map fun u => Val.list (((done ++ c :: todo).map Post.enc).set done.length u) := by kernel_rfl
  have old : ((done ++ c :: todo).map Post.enc)[done.length]? = some c.enc := by
    rw [List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] <;> rfl
  have put' : ((done ++ c :: todo).map Post.enc).set done.length c'.enc = (done ++ c' :: todo).map Post.enc := by
    rw [← List.map_set, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self] <;> rfl
  rw [step, old, Option.bind_some, h, Option.map_some, put'] <;> rfl

section
variable (o : Option Answer) (k : Kind) (q : Request F) (vals : List Look) (done todo : List (Post F))

/-- `candidate.f = b;` -/
theorem set_run {f : String} {b : Rs} {new : Val F} (c c' : Post F)
    (hb : eval (inApply fm table) b (turnVars o done.length k q (done ++ c :: todo) vals) = .ok new (turnVars o done.length k q (done ++ c :: todo) vals))
    (hr : isRef new = false) (h : writeP fm new [.fld f] c.enc = some c'.enc) :
    eval (inApply fm table) (.assign (.field (.var "candidate") f) b) (turnVars o done.length k q (done ++ c :: todo) vals) =
      .ok .unit (turnVars o done.length k q (done ++ c' :: todo) vals) := by
  refine assign_run (pl := (2, [.idx done.length, .fld f])) hb (by kernel_rfl) hr ?_
  have step : writePl fm (2, [.idx done.length, .fld f]) new (turnVars o done.length k q (done ++ c :: todo) vals) =
      (writeP fm new [.idx done.length, .fld f] (postsV (done ++ c :: todo))).map fun u => setLevel 2 u (turnVars o done.length k q (done ++ c :: todo) vals) := by kernel_rfl
  refine Eq.trans step ?_
  rw [write_field fm f new c c' done todo h, Option.map_some]
  -- `kernel_rfl` reads only an unmarked goal.
  refine Eq.trans ?_ rfl
  kernel_rfl

/-- What one successful lookup writes. `none` is an answer without topics. -/
def filled (k : Kind) (c : Post F) (o : Option Answer) : Post F :=
  { c with filtered := o.bind (·.labels k), unfiltered := if k.needs = true then o.bind (·.labels .unfiltered) else none }

/-- After the first of the two assignments. -/
def half (k : Kind) (c : Post F) (o : Option Answer) : Post F := { c with filtered := o.bind (·.labels k) }

theorem raw_run (cs : List (Post F)) (i : Nat) : eval (inApply fm table) rawValue (turnVars o i k q cs vals) =
    .ok (optV idsV (if k.needs = true then o.bind (·.labels .unfiltered) else none)) (turnVars o i k q cs vals) := by
  have test : eval (inApply fm table) (.var "need_unfiltered") (turnVars o i k q cs vals) = .ok (.bool k.needs) (turnVars o i k q cs vals) := by kernel_rfl
  have yes : eval (inApply fm table) (.blk (.cons rawLabels .nil)) (turnVars o i k q cs vals) = .ok (optV idsV (o.bind (·.labels .unfiltered))) (turnVars o i k q cs vals) :=
    blk_last (not_let rfl) (call_labels fm table o .unfiltered (find_top _ _ _) (by kernel_rfl))
  have no : eval (inApply fm table) (.blk (.cons (.path "None") .nil)) (turnVars o i k q cs vals) = .ok .none (turnVars o i k q cs vals) := by kernel_rfl
  cases h : k.needs with
  | true =>
    rw [h] at test
    exact ite_yes test yes (popTo_self _)
  | false =>
    rw [h] at test
    exact ite_no test (popTo_self _) no (popTo_self _)

/-- One turn for a lookup that worked. -/
theorem turn_done (c : Post F) : turn (inApply fm table) turnPat turnBody (.tup [refAt done.length, .some (topicsV o)]) (loopVars k q (done ++ c :: todo) vals) =
    .ok .unit (loopVars k q (done ++ filled k c o :: todo) vals) := by
  have ask : find "experiment" (turnVars o done.length k q (done ++ c :: todo) vals) = some (4, k.val) := by kernel_rfl
  have one : eval (inApply fm table) setFiltered (turnVars o done.length k q (done ++ c :: todo) vals) = .ok .unit (turnVars o done.length k q (done ++ half k c o :: todo) vals) :=
    set_run fm table o k q vals done todo c (half k c o) (call_labels fm table o k (find_top _ _ _) (var_run ask)) (isRef_optV _ _) (by kernel_rfl)
  have two : eval (inApply fm table) setUnfiltered (turnVars o done.length k q (done ++ half k c o :: todo) vals) =
      .ok .unit (turnVars o done.length k q (done ++ filled k c o :: todo) vals) :=
    set_run fm table o k q vals done todo (half k c o) (filled k c o) (raw_run fm table o k q vals _ _) (isRef_optV _ _) (by kernel_rfl)
  have body : eval (inApply fm table) turnBody (("topics", .some (topicsV o)) :: ("candidate", refAt done.length) :: loopVars k q (done ++ c :: todo) vals) =
      .ok .unit (("topics", .some (topicsV o)) :: ("candidate", refAt done.length) :: loopVars k q (done ++ filled k c o :: todo) vals) :=
    blk_to (s' := turnVars o done.length k q (done ++ filled k c o :: todo) vals)
      (Eq.trans (let_run [("topics", topicsV o)] (var_top _ _ _) (by kernel_rfl)) (Eq.trans (semi_run one) (semi_last two))) (by kernel_rfl)
  refine Eq.trans (b := Res.pop (loopVars k q (done ++ c :: todo) vals).length
    (eval (inApply fm table) turnBody (("topics", .some (topicsV o)) :: ("candidate", refAt done.length) :: loopVars k q (done ++ c :: todo) vals))) (by kernel_rfl) ?_
  rw [body]
  -- `kernel_rfl` reads only an unmarked goal.
  refine Eq.trans ?_ rfl
  kernel_rfl

/-- One turn for a lookup that failed: `continue`, before anything is written. -/
theorem turn_failed (cs : List (Post F)) (i : Nat) : turn (inApply fm table) turnPat turnBody (.tup [refAt i, .none]) (loopVars k q cs vals) = .cont (loopVars k q cs vals) := by
  kernel_rfl

theorem filled_empty (c : Post F) : filled k c none = write k c .empty := by
  show ({ c with filtered := none, unfiltered := if k.needs = true then none else none } : Post F) = { c with filtered := none, unfiltered := none }
  cases k.needs <;> rfl

/-- The pairs that the loop goes through, from post `i` on. -/
def pairs (i : Nat) (n : Nat) (vs : List Look) : List (Val F) := List.zipWith (fun a b => .tup [a, b]) ((List.range' i n).map refAt) (vs.map Look.enc)

theorem pairs_cons (i n : Nat) (v : Look) (vs : List Look) : (pairs i (n + 1) (v :: vs) : List (Val F)) = .tup [refAt i, v.enc] :: pairs (i + 1) n vs := rfl

theorem loop_run (vs : List Look) : forLoop (turn (inApply fm table) turnPat turnBody) (pairs done.length todo.length vs) (loopVars k q (done ++ todo) vals) =
    .ok .unit (loopVars k q (done ++ hydrated k todo vs) vals) := by
  induction todo generalizing done vs with
  | nil => first | rfl | kernel_rfl
  | cons c todo ih =>
    cases vs with
    | nil => first | rfl | kernel_rfl
    | cons v vs =>
      have next : ∀ c' : Post F, forLoop (turn (inApply fm table) turnPat turnBody) (pairs (done.length + 1) todo.length vs) (loopVars k q (done ++ c' :: todo) vals) =
          .ok .unit (loopVars k q (done ++ c' :: hydrated k todo vs) vals) := by
        intro c'
        have g := ih (done ++ [c']) vs
        rw [List.length_append, List.append_assoc, List.append_assoc] at g
        exact g
      show forLoop (turn (inApply fm table) turnPat turnBody) (.tup [refAt done.length, v.enc] :: pairs (done.length + 1) todo.length vs) (loopVars k q (done ++ c :: todo) vals) =
        .ok .unit (loopVars k q (done ++ write k c v :: hydrated k todo vs) vals)
      cases v with
      | failed => exact Eq.trans (loop_cont (turn_failed fm table k q vals (done ++ c :: todo) done.length)) (next c)
      | empty =>
        have one := turn_done fm table none k q vals done todo c
        rw [filled_empty] at one
        exact Eq.trans (loop_ok one) (next (write k c .empty))
      | found a => exact Eq.trans (loop_ok (turn_done fm table (some a) k q vals done todo c)) (next (write k c (.found a)))
end

/-! ## The whole texts -/

section
variable (q : Request F) (cs : List (Post F)) (vals : List Look)

theorem need_run (k : Kind) : eval (inApply fm table) needTree (("experiment", k.val) :: args4 q cs vals) = .ok (.bool k.needs) (("experiment", k.val) :: args4 q cs vals) := by
  cases k <;> kernel_rfl

/-- `candidates.iter_mut().zip(values)` -/
theorem pairs_run (k : Kind) : eval (inApply fm table) pairsTree (loopVars k q cs vals) = .ok (.list (pairs 0 cs.length vals)) (loopVars k q cs vals) := by
  have refs : eval (inApply fm table) (.mcall (.var "candidates") "iter_mut" .nil .nil) (loopVars k q cs vals) =
      .ok (.list ((List.range' 0 cs.length).map refAt)) (loopVars k q cs vals) := by
    refine Eq.trans (mut_run (l := 2) (v := postsV cs) (f := iterMut fm) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (args_nil _)) ?_
    have e : iterMut fm [.val (.ref 2 [])] (loopVars k q cs vals) = .ok (.list ((List.range (cs.map Post.enc).length).map refAt)) (loopVars k q cs vals) := by kernel_rfl
    rw [e, List.length_map, List.range_eq_range'] <;> rfl
  have own : args (inApply fm table) (.cons (.var "values") .nil) (loopVars k q cs vals) = .ok [.val (looksV vals)] (loopVars k q cs vals) :=
    args_var (l := 3) (by kernel_rfl) (args_nil _)
  exact Eq.trans (lib_run M.zip (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) refs own rfl (by kernel_rfl)) rfl

theorem body_run : eval (inApply fm table) applyBody (args4 q cs vals) = .ok .unit (args4 q (hydrated (chosen table q) cs vals) vals) := by
  have one : eval (inApply fm table) experimentCall (args4 q cs vals) = .ok (chosen table q).val (args4 q cs vals) :=
    Eq.trans (call_run (f := experimentFn fm table) (vs := [.val q.ask.enc]) (by kernel_rfl) (by kernel_rfl) (args_var (l := 1) (by kernel_rfl) (args_nil _)))
      (experiment_text fm table q _)
  generalize chosen table q = k at one ⊢
  have loop : eval (inApply fm table) (.forE turnPat pairsTree turnBody) (loopVars k q cs vals) = .ok .unit (loopVars k q (hydrated k cs vals) vals) :=
    for_run (pairs_run fm table q cs vals k) rfl (loop_run fm table k q vals [] cs vals)
  exact blk_to (s' := loopVars k q (hydrated k cs vals) vals) (Eq.trans (let_plain one) (Eq.trans (let_plain (need_run fm table q cs vals k)) (Eq.trans (stmt_last rfl) loop)))
    (by kernel_rfl)

/-- **`apply`, by its text.** -/
theorem apply_run : runApply fm table Src.apply q cs vals = some (postsV (hydrated (chosen table q) cs vals)) := by
  have call : callFn (applyCtx fm table) "Self" (.fn "apply" applyParams (.tup .nil) applyBody) [.val selfV, .val q.ask.enc, .val (.ref 0 []), .val (looksV vals)]
      [("candidates", postsV cs)] = .ok (coerceF (applyCtx fm table).fm (.tup .nil) .unit) [("candidates", postsV (hydrated (chosen table q) cs vals))] :=
    callFn_out (e := [("self", selfV), ("query", q.ask.enc), ("candidates", postsV cs), ("values", looksV vals)]) (by kernel_rfl) (by kernel_rfl)
      (body_run fm table q cs vals) (by kernel_rfl)
  rw [← apply_shape] at call
  unfold runApply
  rw [call] <;> rfl

/-- **`experiment`, by its text.** -/
theorem experiment_run : runExperiment fm table Src.experiment q = some (chosen table q).val :=
  run_of (as := [q.ask.enc]) (experiment_text fm table q [])

/-- **`enable`, by its text.** -/
theorem enable_run : runEnable fm Src.enable q = some (.bool (!q.topics.isEmpty || !q.excluded.isEmpty)) := by
  have body : eval { enableCtx fm with clos := [], self := "Self" } enableBody [("query", q.ask.enc), ("self", selfV)] =
      .ok (.bool (!q.topics.isEmpty || !q.excluded.isEmpty)) [("query", q.ask.enc), ("self", selfV)] :=
    blk_last (not_let rfl) (or_run
      (Eq.trans (meth_run (f := TopicFilter.helper fm TopicFilter.Src.isTopicRequest) (w := q.ask.enc) (by kernel_rfl) (var_top _ _ _) (args_nil _) rfl) (topic_helper fm q.ask _))
      fun _ => Eq.trans (meth_run (f := TopicFilter.helper fm TopicFilter.Src.hasExcludedTopics) (w := q.ask.enc) (by kernel_rfl) (var_top _ _ _) (args_nil _) rfl)
        (excluded_helper fm q.ask _))
  have call : callFn (enableCtx fm) "Self" (.fn "enable" enableParams (.ty "bool" .nil) enableBody) [.val selfV, .val q.ask.enc] [] =
      .ok (coerceF (enableCtx fm).fm (.ty "bool" .nil) (.bool (!q.topics.isEmpty || !q.excluded.isEmpty))) [] :=
    callFn_run (s' := [("query", q.ask.enc), ("self", selfV)]) (e := [("self", selfV), ("query", q.ask.enc)]) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  have same : coerceF (enableCtx fm).fm (.ty "bool" .nil) (.bool (!q.topics.isEmpty || !q.excluded.isEmpty)) = (.bool (!q.topics.isEmpty || !q.excluded.isEmpty) : Val F) := by
    kernel_rfl
  rw [same, ← enable_shape] at call
  exact run_of (as := [selfV, q.ask.enc]) call

/-- **`apply` and then `filter`, by their texts.** -/
theorem both_run (T : TopicFilter.Topics) (stats : Bool) : runBoth fm table T stats Src.apply TopicFilter.Src.filter q cs vals =
    some (resultV (outcome T q.ask (hydrated (chosen table q) cs vals))) := by
  unfold runBoth
  rw [apply_run]
  exact TopicFilter.filter_run fm T stats q.ask (hydrated (chosen table q) cs vals)
end

end TopicHydration
