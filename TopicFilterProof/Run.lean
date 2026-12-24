import TopicFilterProof.Closures

/-!
# The runs of `enable` and `filter`

`filter_run` and `enable_run` run the published texts on every request, every list of posts and every topic table.
-/
namespace TopicFilter
open Bridge
open CarouselSelectionProof (let_run let_var let_mut semi_run semi_last or_run letc_run letc_no args_nil addr_run var_run call_run meth_run into_run iter_run
  collect_run field_run turn for_run callFn_run blk_last unit_run)
variable {F : Type}

/-- A tuple of two lists of posts. -/
def pairV (r : List (Post F) × List (Post F)) : Val F := .tup [postsV r.1, postsV r.2]

/-! ## The variables, the last one first -/

section
variable (T : Topics) (q : Ask F) (cs : List (Post F))
/-- The arguments of `filter`. -/
def base : Env F := [("candidates", postsV cs), ("query", q.enc), ("self", selfV)]
/-- In the block of a topic request. -/
def asked : Env F := ("expanded", setV (T.expand q.topics)) :: ("query_topic_ids", setV q.topics) :: base q cs
def bulkVars : Env F := ("excluded", setV (T.others q.topics)) :: ("all_topic_ids", setV T.production) :: asked T q cs
def ordinaryVars : Env F := ("supertopic_expanded", .list (q.topics.map (entry T))) :: asked T q cs
/-- After the first statement. `r`: what is kept and removed so far. -/
def state (r : List (Post F) × List (Post F)) : Env F := ("removed", postsV r.2) :: ("kept", postsV r.1) :: base q cs
/-- In the block of the excluded topics. -/
def exclusionVars (r : List (Post F) × List (Post F)) : Env F :=
  ("excluded_expanded", setV (T.expand q.excluded ++ q.excluded)) :: ("excluded_ids", setV q.excluded) :: state q cs r
end

variable (fm : FloatModel F) (T : Topics) (stats : Bool) (q : Ask F) (cs : List (Post F))

/-! ## The first statement -/

theorem bulk_run : eval (inside fm T stats) bulkBlock (asked T q cs) = .ok (pairV (cut (fun c => bulkKeeps T q.topics c.filtered) cs)) (asked T q cs) := by
  have every : eval (inside fm T stats) everyTree (asked T q cs) = .ok (setV T.production) (asked T q cs) :=
    Eq.trans (call_run (f := productionFn T) (by kernel_rfl) (by kernel_rfl) (args_nil _)) rfl
  have gone : eval (inside fm T stats) goneTree (("all_topic_ids", setV T.production) :: asked T q cs) =
      .ok (idsV (T.others q.topics)) (("all_topic_ids", setV T.production) :: asked T q cs) :=
    collect_run (vs := (T.others q.topics).map idV) (by kernel_rfl) (copied_run (by kernel_rfl)
      (Eq.trans (meth_run (f := difference fm) (w := setV T.production) (by kernel_rfl) (var_run (find_top _ _ _))
        (args_ref (Eq.trans (find_over (by decide) _ _) (find_top _ _ _))) rfl) (difference_ok fm T.production (T.expand q.topics) _)))
  have parts : eval (inside fm T stats) bulkSplit (bulkVars T q cs) = .ok (pairV (cut (fun c => bulkKeeps T q.topics c.filtered) cs)) (bulkVars T q cs) :=
    partition_run Post.enc cs (fun c => bulkKeeps T q.topics c.filtered) (fun c => [("c", c.enc)]) (by kernel_rfl)
      (into_run (by kernel_rfl) (var_run (l := 2) (by kernel_rfl))) (fun _ => by kernel_rfl)
      fun c _ => bulk_post fm T stats q.topics c (find_top _ _ _) (Eq.trans (find_over (by decide) _ _) (find_top _ _ _))
  generalize cut (fun c => bulkKeeps T q.topics c.filtered) cs = r at parts ⊢
  refine blk_to (s' := ("removed", postsV r.2) :: ("kept", postsV r.1) :: bulkVars T q cs) ?_ (pop_four _ _ _ _ _)
  refine Eq.trans (let_plain every) (Eq.trans (let_var (w := setV (T.others q.topics)) gone (by kernel_rfl)) ?_)
  refine Eq.trans (let_run [("removed", postsV r.2), ("kept", postsV r.1)] parts (by kernel_rfl)) (Eq.trans (stmt_last rfl) ?_)
  kernel_rfl

theorem ordinary_run : eval (inside fm T stats) ordinaryBlock (asked T q cs) =
    .ok (pairV (cut (fun c => ordinaryKeeps T q.topics c.filtered c.unfiltered) cs)) (asked T q cs) := by
  have supers : eval (inside fm T stats) superTree (asked T q cs) = .ok (.list (q.topics.map (entry T))) (asked T q cs) :=
    collect_run (by kernel_rfl) (map_run idV (entry T) q.topics (fun t => [("tid", idV t)]) (by kernel_rfl) (by kernel_rfl)
      (iter_run (by kernel_rfl) (topics_field (l := 1) q (by kernel_rfl))) (fun _ => by kernel_rfl) fun _ _ => by kernel_rfl)
  have parts : eval (inside fm T stats) ordinarySplit (ordinaryVars T q cs) =
      .ok (pairV (cut (fun c => ordinaryKeeps T q.topics c.filtered c.unfiltered) cs)) (ordinaryVars T q cs) :=
    partition_run Post.enc cs (fun c => ordinaryKeeps T q.topics c.filtered c.unfiltered) (fun c => [("c", c.enc)]) (by kernel_rfl)
      (into_run (by kernel_rfl) (var_run (l := 2) (by kernel_rfl))) (fun _ => by kernel_rfl)
      fun c _ => ordinary_post fm T stats q c (find_top _ _ _) (Eq.trans (find_over (by decide) _ _) (show find "query" (ordinaryVars T q cs) = some (1, q.enc) by kernel_rfl))
        (Eq.trans (find_over (by decide) _ _) (find_top _ _ _))
  generalize cut (fun c => ordinaryKeeps T q.topics c.filtered c.unfiltered) cs = r at parts ⊢
  refine blk_to (s' := ("removed", postsV r.2) :: ("kept", postsV r.1) :: ordinaryVars T q cs) ?_ (pop_three _ _ _ _)
  refine Eq.trans (let_var (w := .list (q.topics.map (entry T))) supers (by kernel_rfl)) ?_
  refine Eq.trans (let_run [("removed", postsV r.2), ("kept", postsV r.1)] parts (by kernel_rfl)) (Eq.trans (stmt_last rfl) ?_)
  kernel_rfl

/-- A request with topics: more than six are read in the bulk way. -/
theorem topic_block : eval (inside fm T stats) topicBlock (base q cs) = .ok (pairV (cut (firstKeeps T q.topics) cs)) (base q cs) := by
  have one : eval (inside fm T stats) wantedTree (base q cs) = .ok (idsV q.topics) (base q cs) :=
    gather_run fm T stats (vs := q.topics.map idV) (topics_field (l := 1) q (by kernel_rfl))
  have two : eval (inside fm T stats) expandedTree (("query_topic_ids", setV q.topics) :: base q cs) =
      .ok (setV (T.expand q.topics)) (("query_topic_ids", setV q.topics) :: base q cs) := expand_run fm T stats (find_top _ _ _)
  have choose : eval (inside fm T stats) (.ite isBulk bulkBlock ordinaryBlock) (asked T q cs) = .ok (pairV (cut (firstKeeps T q.topics) cs)) (asked T q cs) := by
    have many := is_bulk fm T stats q (s := asked T q cs) (l := 1) (by kernel_rfl)
    by_cases h : 6 < q.topics.length
    · have e : (firstKeeps T q.topics : Post F → Bool) = fun c => bulkKeeps T q.topics c.filtered := funext fun c => ite_eq_left h
      rw [decide_eq_true h] at many
      rw [e]
      exact ite_yes many (bulk_run fm T stats q cs) (popTo_self _)
    · have e : (firstKeeps T q.topics : Post F → Bool) = fun c => ordinaryKeeps T q.topics c.filtered c.unfiltered := funext fun c => ite_eq_right h
      rw [decide_eq_false h] at many
      rw [e]
      exact ite_no many (popTo_self _) (ordinary_run fm T stats q cs) (popTo_self _)
  refine blk_to (s' := asked T q cs) ?_ (pop_two _ _ _)
  exact Eq.trans (let_var (w := setV q.topics) one (by kernel_rfl)) (Eq.trans (let_plain two) (Eq.trans (stmt_last rfl) choose))

theorem first_run : eval (inside fm T stats) firstTree (base q cs) = .ok (pairV (byTopics T q cs)) (base q cs) := by
  have some' := is_topic fm T stats q (s := base q cs) (l := 1) (by kernel_rfl)
  have plain : eval (inside fm T stats) plainBlock (base q cs) = .ok (pairV (cs, [])) (base q cs) := blk_last (not_let rfl) (by kernel_rfl)
  unfold byTopics
  cases h : q.topics.isEmpty with
  | true =>
    rw [h] at some'
    exact ite_no some' (popTo_self _) plain (popTo_self _)
  | false =>
    rw [h] at some'
    exact ite_yes some' (topic_block fm T stats q cs) (popTo_self _)

/-! ## The excluded topics -/

/-- The metric changes no variable, with a receiver and without one. -/
theorem count_run {s : Env F} {l : Nat} (h : find "query" s = some (l, q.enc)) : eval (inside fm T stats) countTree s = .ok .unit s := by
  have ask : eval (inside fm T stats) (.call (.var "global_stats_receiver") .nil) s = statsFn stats [] s :=
    call_run (f := statsFn stats) (by kernel_rfl) (by kernel_rfl) (args_nil _)
  cases stats with
  | false => exact ite_no (letc_no (v := .none) ask (by kernel_rfl)) (popTo_self _) (unit_run _) (popTo_self _)
  | true =>
    refine ite_yes (letc_run (v := .some (.ctor "StatsReceiver" [])) [("receiver", .ctor "StatsReceiver" [])] ask (by kernel_rfl)) (u := ("receiver", .ctor "StatsReceiver" []) :: s)
      ?_ (pop_one _ _)
    refine blk_last (not_let rfl) (for_run (v := .list (q.excluded.map idV)) (vs := q.excluded.map idV)
      (Eq.trans (addr_run _) (excluded_field q (Eq.trans (find_over (by decide) _ _) h))) rfl (forLoop_unit _ _ _ fun v hv => ?_))
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hv
    have body : eval (inside fm T true) countBody (("tid", idV n) :: ("receiver", .ctor "StatsReceiver" []) :: s) =
        .ok .unit (("tid", idV n) :: ("receiver", .ctor "StatsReceiver" []) :: s) := by
      refine blk_to (s' := ("tid_str", .str (toString n)) :: ("tid", idV n) :: ("receiver", .ctor "StatsReceiver" []) :: s) ?_ (pop_one _ _)
      exact Eq.trans (let_plain (v := .str (toString n)) (by kernel_rfl)) (semi_last (v := .unit) (by kernel_rfl))
    refine Eq.trans (b := Res.pop (("receiver", Val.ctor "StatsReceiver" []) :: s).length
      (eval (inside fm T true) countBody (("tid", idV n) :: ("receiver", .ctor "StatsReceiver" []) :: s))) (by kernel_rfl) ?_
    rw [body]
    exact congrArg (Res.ok Val.unit) (pop_one _ _)

/-- `excluded_expanded.extend(&excluded_ids);` -/
theorem own_run (r : List (Post F) × List (Post F)) :
    eval (inside fm T stats) ownTree (("excluded_expanded", setV (T.expand q.excluded)) :: ("excluded_ids", setV q.excluded) :: state q cs r) =
      .ok .unit (exclusionVars T q cs r) := by
  have both : (Val.set ((T.expand q.excluded).map idV ++ q.excluded.map idV) : Val F) = setV (T.expand q.excluded ++ q.excluded) := congrArg Val.set (map_join _ _ _)
  unfold exclusionVars
  rw [← both]
  -- `have` marks the goal, and `kernel_rfl` reads only an unmarked one.
  refine Eq.trans ?_ rfl
  kernel_rfl

/-- `kept = new_kept;` -/
theorem keep_run (r p : List (Post F) × List (Post F)) :
    eval (inside fm T stats) setKept (("new_removed", postsV p.2) :: ("new_kept", postsV p.1) :: exclusionVars T q cs r) =
      .ok .unit (("new_removed", postsV p.2) :: ("new_kept", postsV p.1) :: exclusionVars T q cs (p.1, r.2)) := by kernel_rfl
/-- `removed.extend(new_removed);` -/
theorem removed_run (r p : List (Post F) × List (Post F)) :
    eval (inside fm T stats) addRemoved (("new_removed", postsV p.2) :: ("new_kept", postsV p.1) :: exclusionVars T q cs (p.1, r.2)) =
      .ok .unit (("new_removed", postsV p.2) :: ("new_kept", postsV p.1) :: exclusionVars T q cs (p.1, r.2 ++ p.2)) := by
  have both : (Val.list (r.2.map Post.enc ++ p.2.map Post.enc) : Val F) = postsV (r.2 ++ p.2) := congrArg Val.list (map_join _ _ _)
  have raw : eval (inside fm T stats) addRemoved (("new_removed", postsV p.2) :: ("new_kept", postsV p.1) :: exclusionVars T q cs (p.1, r.2)) =
      .ok .unit (("new_removed", postsV p.2) :: ("new_kept", postsV p.1) :: ("excluded_expanded", setV (T.expand q.excluded ++ q.excluded)) ::
        ("excluded_ids", setV q.excluded) :: ("removed", .list (r.2.map Post.enc ++ p.2.map Post.enc)) :: ("kept", postsV p.1) :: base q cs) := by kernel_rfl
  rw [both] at raw
  exact raw

theorem exclusion_run (r : List (Post F) × List (Post F)) : eval (inside fm T stats) exclusionBlock (state q cs r) =
    .ok .unit (state q cs ((cut (fun c => exclusionKeeps T q.excluded c.filtered) r.1).1, r.2 ++ (cut (fun c => exclusionKeeps T q.excluded c.filtered) r.1).2)) := by
  have metric := count_run fm T stats q (s := state q cs r) (l := 1) (by kernel_rfl)
  have ids : eval (inside fm T stats) excludedTree (state q cs r) = .ok (idsV q.excluded) (state q cs r) :=
    gather_run fm T stats (vs := q.excluded.map idV) (excluded_field (l := 1) q (by kernel_rfl))
  have more : eval (inside fm T stats) moreTree (("excluded_ids", setV q.excluded) :: state q cs r) =
      .ok (setV (T.expand q.excluded)) (("excluded_ids", setV q.excluded) :: state q cs r) := expand_run fm T stats (find_top _ _ _)
  have parts : eval (inside fm T stats) exclusionSplit (exclusionVars T q cs r) =
      .ok (pairV (cut (fun c => exclusionKeeps T q.excluded c.filtered) r.1)) (exclusionVars T q cs r) :=
    partition_run Post.enc r.1 (fun c => exclusionKeeps T q.excluded c.filtered) (fun c => [("c", c.enc)]) (by kernel_rfl)
      (into_run (by kernel_rfl) (var_run (l := 3) (by kernel_rfl))) (fun _ => by kernel_rfl)
      fun c _ => excluded_post fm T stats q.excluded c (find_top _ _ _) (Eq.trans (find_over (by decide) _ _) (find_top _ _ _))
  generalize cut (fun c => exclusionKeeps T q.excluded c.filtered) r.1 = p at parts ⊢
  refine blk_to (s' := ("new_removed", postsV p.2) :: ("new_kept", postsV p.1) :: exclusionVars T q cs (p.1, r.2 ++ p.2)) ?_ (pop_four _ _ _ _ _)
  refine Eq.trans (stmt_next (e := countTree) rfl metric) (Eq.trans (let_var (w := setV q.excluded) ids (by kernel_rfl)) ?_)
  refine Eq.trans (let_mut (w := setV (T.expand q.excluded)) more (by kernel_rfl)) (Eq.trans (semi_run (own_run fm T stats q cs r)) ?_)
  refine Eq.trans (let_run [("new_removed", postsV p.2), ("new_kept", postsV p.1)] parts (by kernel_rfl)) ?_
  exact Eq.trans (semi_run (keep_run fm T stats q cs r p)) (semi_last (removed_run fm T stats q cs r p))

theorem second_run (r : List (Post F) × List (Post F)) : eval (inside fm T stats) secondTree (state q cs r) = .ok .unit (state q cs (byExclusion T q r)) := by
  have some' := has_excluded fm T stats q (s := state q cs r) (l := 1) (by kernel_rfl)
  unfold byExclusion
  cases h : q.excluded.isEmpty with
  | true =>
    rw [h] at some'
    exact ite_no some' (popTo_self _) (unit_run _) (popTo_self _)
  | false =>
    rw [h] at some'
    exact ite_yes some' (exclusion_run fm T stats q cs r) (popTo_self _)

/-! ## The whole texts -/

theorem body_run : eval (inside fm T stats) filterBody (base q cs) = .ok (resultV (outcome T q cs)) (base q cs) := by
  have one := first_run fm T stats q cs
  unfold outcome
  generalize byTopics T q cs = r at one ⊢
  have two := second_run fm T stats q cs r
  generalize byExclusion T q r = p at two ⊢
  refine blk_to (s' := state q cs p) ?_ (pop_two _ _ _)
  refine Eq.trans (let_run [("removed", postsV r.2), ("kept", postsV r.1)] one (by kernel_rfl)) (Eq.trans (stmt_next (e := secondTree) rfl two) (Eq.trans (stmt_last rfl) ?_))
  kernel_rfl

/-- A call that returns gives the result of the run. -/
theorem run_of {G : Ctx F} {f : Rs} {as : List (Val F)} {v : Val F} {s : Env F} (h : callFn G "Self" f (as.map .val) [] = .ok v s) : run G f as = some v := by
  simp only [run, h]

/-- **`filter`, by its text.** -/
theorem filter_run : runFilter fm T stats Src.filter q cs = some (resultV (outcome T q cs)) := by
  have call : callFn (ctx fm T stats) "Self" (.fn "filter" filterParams postResult filterBody) [.val selfV, .val q.enc, .val (postsV cs)] [] =
      .ok (coerceF (ctx fm T stats).fm postResult (resultV (outcome T q cs))) [] :=
    callFn_run (s' := base q cs) (e := [("self", selfV), ("query", q.enc), ("candidates", postsV cs)]) (by kernel_rfl) (by kernel_rfl) (.inl (body_run fm T stats q cs))
      (by kernel_rfl)
  have same : coerceF (ctx fm T stats).fm postResult (resultV (outcome T q cs)) = resultV (outcome T q cs) := by kernel_rfl
  rw [same, ← filter_shape] at call
  exact run_of (as := [selfV, q.enc, postsV cs]) call

/-- **`enable`, by its text.** -/
theorem enable_run : runEnable fm T stats Src.enable q = some (.bool (!q.topics.isEmpty || !q.excluded.isEmpty)) := by
  have body : eval (inside fm T stats) enableBody [("query", q.enc), ("self", selfV)] =
      .ok (.bool (!q.topics.isEmpty || !q.excluded.isEmpty)) [("query", q.enc), ("self", selfV)] :=
    blk_last (not_let rfl) (or_run (is_topic fm T stats q (l := 1) (by kernel_rfl)) fun _ => has_excluded fm T stats q (l := 1) (by kernel_rfl))
  have call : callFn (ctx fm T stats) "Self" (.fn "enable" enableParams (.ty "bool" .nil) enableBody) [.val selfV, .val q.enc] [] =
      .ok (coerceF (ctx fm T stats).fm (.ty "bool" .nil) (.bool (!q.topics.isEmpty || !q.excluded.isEmpty))) [] :=
    callFn_run (s' := [("query", q.enc), ("self", selfV)]) (e := [("self", selfV), ("query", q.enc)]) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  have same : coerceF (ctx fm T stats).fm (.ty "bool" .nil) (.bool (!q.topics.isEmpty || !q.excluded.isEmpty)) =
      (.bool (!q.topics.isEmpty || !q.excluded.isEmpty) : Val F) := by kernel_rfl
  rw [same, ← enable_shape] at call
  exact run_of (as := [selfV, q.enc]) call

end TopicFilter
