import TopicFilterProof.Rules
import TopicFilterProof.Shape

/-!
# The questions that the filter asks about one post

Each theorem runs one closure of `filter`, with the variables that it reads given by `find`. So nothing here depends on where a variable stands.
-/
namespace TopicFilter
open Bridge
open CarouselSelectionProof (field_run and_run letc_run args_nil args_val addr_run var_run tup_run call_run meth_run lib_run into_run iter_run collect_run any_run guard_skip
  guard_ret mtch_run arm_no blk_last blk_run)
variable {F : Type}

/-- The context in which `Bridge` runs the bodies. -/
def inside (fm : FloatModel F) (T : Topics) (stats : Bool) : Ctx F := { ctx fm T stats with clos := [], self := "Self" }

variable (fm : FloatModel F) (T : Topics) (stats : Bool)

/-! ## The request -/

section
variable (q : Ask F) {s : Env F} {l : Nat}

theorem is_topic (h : find "query" s = some (l, q.enc)) : eval (inside fm T stats) isTopic s = .ok (.bool !q.topics.isEmpty) s :=
  Eq.trans (meth_run (f := helper fm Src.isTopicRequest) (w := q.enc) (by kernel_rfl) (var_run h) (args_nil _) rfl) (topic_helper fm q s)
theorem is_bulk (h : find "query" s = some (l, q.enc)) : eval (inside fm T stats) isBulk s = .ok (.bool (decide (6 < q.topics.length))) s :=
  Eq.trans (meth_run (f := helper fm Src.isBulkTopicRequest) (w := q.enc) (by kernel_rfl) (var_run h) (args_nil _) rfl) (bulk_helper fm q s)
theorem has_excluded (h : find "query" s = some (l, q.enc)) : eval (inside fm T stats) hasExcluded s = .ok (.bool !q.excluded.isEmpty) s :=
  Eq.trans (meth_run (f := helper fm Src.hasExcludedTopics) (w := q.enc) (by kernel_rfl) (var_run h) (args_nil _) rfl) (excluded_helper fm q s)

theorem topics_field {G : Ctx F} (h : find "query" s = some (l, q.enc)) : eval G (.field (.var "query") "topic_ids") s = .ok (.list (q.topics.map idV)) s :=
  field_run (u := q.enc) (var_run h) rfl (by kernel_rfl)
theorem excluded_field {G : Ctx F} (h : find "query" s = some (l, q.enc)) :
    eval G (.field (.var "query") "excluded_topic_ids") s = .ok (.list (q.excluded.map idV)) s :=
  field_run (u := q.enc) (var_run h) rfl (by kernel_rfl)

/-- `list.iter().copied().collect()` -/
theorem gather_run {r : Rs} {vs : List (Val F)} (h : eval (inside fm T stats) r s = .ok (.list vs) s) :
    eval (inside fm T stats) (.mcall (.mcall (.mcall r "iter" .nil .nil) "copied" .nil .nil) "collect" .nil .nil) s = .ok (.list vs) s :=
  collect_run (by kernel_rfl) (copied_run (by kernel_rfl) (iter_run (by kernel_rfl) h))
/-- `TopicIdExpansion::expand(&x)` -/
theorem expand_run {x : String} {ts : List Int} (h : find x s = some (l, setV ts)) :
    eval (inside fm T stats) (.call (.var "TopicIdExpansion::expand") (.cons (.addr (.var x)) .nil)) s = .ok (setV (T.expand ts)) s :=
  Eq.trans (call_run (f := expandFn T) (by kernel_rfl) (by kernel_rfl) (args_ref h)) (expand_ok T ts s)
end

/-! ## Lists of labels -/

/-- `x.iter().any(|y| z.contains(y))` for a list or a set `z`. -/
theorem any_in {x y z : String} {s : Env F} {l r : List Int} {v : Val F} {m n : Nat} (hx : find x s = some (m, idsV l)) (hz : find z s = some (n, v))
    (hv : v = idsV r ∨ v = setV r) (ne : y ≠ z) :
    eval (inside fm T stats) (.mcall (.mcall (.var x) "iter" .nil .nil) "any" .nil (.cons (.clos (.cons (.var y) .nil)
      (.mcall (.var z) "contains" .nil (.cons (.var y) .nil))) .nil)) s = .ok (.bool (l.any r.contains)) s := by
  refine any_run idV l r.contains (fun k => [(y, idV k)]) (by kernel_rfl) (iter_run (by kernel_rfl) (var_run hx)) (fun _ => by kernel_rfl) fun k _ => ?_
  have hz' : find z ((y, idV k) :: s) = some (n, v) := Eq.trans (find_over ne _ _) hz
  show eval (inside fm T stats) (.mcall (.var z) "contains" .nil (.cons (.var y) .nil)) ((y, idV k) :: s) = .ok (.bool (r.contains k)) ((y, idV k) :: s)
  rcases hv with rfl | rfl
  · exact in_list (by kernel_rfl) (var_run hz') (args_top _ _ _)
  · exact in_set (by kernel_rfl) (var_run hz') (args_top _ _ _)
/-- `x.iter().all(|y| z.contains(y))` for a set `z`. -/
theorem all_in {x y z : String} {s : Env F} {l r : List Int} {m n : Nat} (hx : find x s = some (m, idsV l)) (hz : find z s = some (n, setV r)) (ne : y ≠ z) :
    eval (inside fm T stats) (.mcall (.mcall (.var x) "iter" .nil .nil) "all" .nil (.cons (.clos (.cons (.var y) .nil)
      (.mcall (.var z) "contains" .nil (.cons (.var y) .nil))) .nil)) s = .ok (.bool (l.all r.contains)) s := by
  refine all_run idV l r.contains (fun k => [(y, idV k)]) (by kernel_rfl) (iter_run (by kernel_rfl) (var_run hx)) (fun _ => by kernel_rfl) fun k _ => ?_
  show eval (inside fm T stats) (.mcall (.var z) "contains" .nil (.cons (.var y) .nil)) ((y, idV k) :: s) = .ok (.bool (r.contains k)) ((y, idV k) :: s)
  exact in_set (by kernel_rfl) (var_run (Eq.trans (find_over ne _ _) hz)) (args_top _ _ _)

section
variable (c : Post F) {s : Env F} {l : Nat}

theorem labels_run {G : Ctx F} (h : find "c" s = some (l, c.enc)) : eval G (.field (.var "c") "filtered_topic_ids") s = .ok (optV idsV c.filtered) s :=
  field_run (u := c.enc) (var_run h) rfl (by kernel_rfl)
theorem raw_run {G : Ctx F} (h : find "c" s = some (l, c.enc)) : eval G (.field (.var "c") "unfiltered_topic_ids") s = .ok (optV idsV c.unfiltered) s :=
  field_run (u := c.enc) (var_run h) rfl (by kernel_rfl)
theorem labelsOf_run {G : Ctx F} (h : find "c" s = some (l, c.enc)) : eval G labelsOf s = .ok (optV idsV c.filtered) s := Eq.trans (addr_run _) (labels_run c h)
end

theorem nonEmpty_ne : nonEmpty ≠ .nil := by
  unfold nonEmpty
  intro h
  cases h

/-! ## A bulk request -/

/-- `match &c.filtered_topic_ids { Some(ids) if !ids.is_empty() => !ids.iter().all(..), _ => true }` -/
theorem bulk_post (asked : List Int) (c : Post F) {s : Env F} {l m : Nat} (h1 : find "c" s = some (l, c.enc)) (h2 : find "excluded" s = some (m, setV (T.others asked))) :
    eval (inside fm T stats) bulkBody s = .ok (.bool (bulkKeeps T asked c.filtered)) s := by
  refine Eq.trans (mtch_run (labelsOf_run c h1)) ?_
  cases c.filtered with
  | none => exact Eq.trans (arm_no (by kernel_rfl)) (arm_yes [] (by kernel_rfl) (by kernel_rfl))
  | some ids =>
    cases ids with
    | nil =>
      exact Eq.trans (arm_skip [("candidate_topics", idsV [])] nonEmpty_ne (by kernel_rfl) (by kernel_rfl)) (arm_yes [] (by kernel_rfl) (by kernel_rfl))
    | cons a ids =>
      refine arm_take [("candidate_topics", idsV (a :: ids))] nonEmpty_ne (by kernel_rfl) (by kernel_rfl) ?_
      have every : eval (inside fm T stats) allGone (("candidate_topics", idsV (a :: ids)) :: s) =
          .ok (.bool ((a :: ids).all (T.others asked).contains)) (("candidate_topics", idsV (a :: ids)) :: s) :=
        all_in fm T stats (find_top _ _ _) (Eq.trans (find_over (by decide) _ _) h2) (by decide)
      rw [others_contains] at every
      have out := blk_last (e := .not allGone) (not_let rfl) (not_run every)
      exact out

/-! ## Excluded topics -/

/-- `match &c.filtered_topic_ids { Some(ids) if !ids.is_empty() => !ids.iter().any(..), _ => false }` -/
theorem excluded_post (ex : List Int) (c : Post F) {s : Env F} {l m : Nat} (h1 : find "c" s = some (l, c.enc))
    (h2 : find "excluded_expanded" s = some (m, setV (T.expand ex ++ ex))) :
    eval (inside fm T stats) exclusionBody s = .ok (.bool (exclusionKeeps T ex c.filtered)) s := by
  refine Eq.trans (mtch_run (labelsOf_run c h1)) ?_
  cases c.filtered with
  | none => exact Eq.trans (arm_no (by kernel_rfl)) (arm_yes [] (by kernel_rfl) (by kernel_rfl))
  | some ids =>
    cases ids with
    | nil =>
      exact Eq.trans (arm_skip [("candidate_topics", idsV [])] nonEmpty_ne (by kernel_rfl) (by kernel_rfl)) (arm_yes [] (by kernel_rfl) (by kernel_rfl))
    | cons a ids =>
      refine arm_take [("candidate_topics", idsV (a :: ids))] nonEmpty_ne (by kernel_rfl) (by kernel_rfl) ?_
      have some' : eval (inside fm T stats) anyExcluded (("candidate_topics", idsV (a :: ids)) :: s) =
          .ok (.bool ((a :: ids).any (T.expand ex ++ ex).contains)) (("candidate_topics", idsV (a :: ids)) :: s) :=
        any_in fm T stats (find_top _ _ _) (Eq.trans (find_over (by decide) _ _) h2) (.inr rfl) (by decide)
      have out := not_run some'
      exact out

/-! ## An ordinary request -/

/-- `x.as_deref().unwrap_or(&[])`: absent labels are no labels. -/
theorem deref_run {r : Rs} {o : Option (List Int)} {s : Env F} (h : eval (inside fm T stats) r s = .ok (optV idsV o) s) :
    eval (inside fm T stats) (.mcall (.mcall r "as_deref" .nil .nil) "unwrap_or" .nil (.cons (.addr (.arr .nil)) .nil)) s = .ok (idsV (o.getD [])) s := by
  have h1 : eval (inside fm T stats) (.mcall r "as_deref" .nil .nil) s = .ok (optV idsV o) s := by
    refine Eq.trans (meth_run (f := asDeref) (w := optV idsV o) (by kernel_rfl) h (args_nil _) (by cases o <;> rfl)) ?_
    cases o <;> rfl
  have ha : args (inside fm T stats) (.cons (.addr (.arr .nil)) .nil) s = .ok [.val (.list [])] s := by kernel_rfl
  refine Eq.trans (lib_run M.unwrapOr (w := optV idsV o) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) h1 ha (by cases o <;> rfl)
    (by kernel_rfl)) ?_
  cases o <;> rfl

/-- The labels that count as topic `t`. -/
theorem label_run (t : Int) (s : Env F) : eval (inside fm T stats) labelTree (("tid", idV t) :: s) = .ok (idsV (T.labels t)) (("tid", idV t) :: s) := by
  have call : eval (inside fm T stats) (.call (.var "TopicIdExpansion::category_ids") (.cons (.var "tid") .nil)) (("tid", idV t) :: s) =
      .ok (optV idsV (T.category t)) (("tid", idV t) :: s) :=
    Eq.trans (call_run (f := categoryFn T) (by kernel_rfl) (by kernel_rfl) (args_top _ _ _)) rfl
  refine Eq.trans (mtch_run call) ?_
  unfold Topics.labels
  cases T.category t with
  | none => exact Eq.trans (arm_no (by kernel_rfl)) (arm_yes [] (by kernel_rfl) (by kernel_rfl))
  | some ids => exact arm_yes [("ids", idsV ids)] (by kernel_rfl) (by kernel_rfl)

/-- The second way to match: by an unfiltered label, if a filtered one is in the supertopic. -/
theorem super_run {topics : List Int} {t : Int} (ht : t ∈ topics) {f u ls : List Int} {s : Env F} {i j k m n : Nat}
    (h1 : find "supertopic_expanded" s = some (i, .list (topics.map (entry T)))) (h2 : find "tid" s = some (j, idV t)) (h3 : find "unf_topics" s = some (k, idsV u))
    (h4 : find "exp_topics" s = some (m, idsV f)) (h5 : find "tid_expanded" s = some (n, idsV ls)) :
    eval (inside fm T stats) bySuper s = .ok (.bool (u.any ls.contains && f.any (T.supertopic t).contains)) s := by
  have get : eval (inside fm T stats) superGet s = .ok (.some (setV (T.supertopic t))) s :=
    Eq.trans (meth_run (f := mapGet fm) (w := .list (topics.map (entry T))) (by kernel_rfl) (var_run h1) (args_ref h2) rfl) (get_ok fm T topics ht s)
  have body : eval (inside fm T stats) superBlock (("st_ids", setV (T.supertopic t)) :: s) =
      .ok (.bool (u.any ls.contains && f.any (T.supertopic t).contains)) (("st_ids", setV (T.supertopic t)) :: s) := by
    refine blk_to (s' := ("exp_has_supertopic", .bool (f.any (T.supertopic t).contains)) :: ("unf_has_topic", .bool (u.any ls.contains)) ::
      ("st_ids", setV (T.supertopic t)) :: s) ?_ (pop_two _ _ _)
    have one : eval (inside fm T stats) unfHas (("st_ids", setV (T.supertopic t)) :: s) = .ok (.bool (u.any ls.contains)) (("st_ids", setV (T.supertopic t)) :: s) :=
      any_in fm T stats (Eq.trans (find_over (by decide) _ _) h3) (Eq.trans (find_over (by decide) _ _) h5) (.inl rfl) (by decide)
    have two : eval (inside fm T stats) expHas (("unf_has_topic", .bool (u.any ls.contains)) :: ("st_ids", setV (T.supertopic t)) :: s) =
        .ok (.bool (f.any (T.supertopic t).contains)) (("unf_has_topic", .bool (u.any ls.contains)) :: ("st_ids", setV (T.supertopic t)) :: s) :=
      any_in fm T stats (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) h4)) (Eq.trans (find_over (by decide) _ _) (find_top _ _ _)) (.inr rfl) (by decide)
    refine Eq.trans (let_plain one) (Eq.trans (let_plain two) (Eq.trans (stmt_last rfl) ?_))
    exact and_run (var_run (Eq.trans (find_over (by decide) _ _) (find_top _ _ _))) fun _ => var_top _ _ _
  exact ite_yes (letc_run [("st_ids", setV (T.supertopic t))] get (by kernel_rfl)) body (pop_one _ _)

/-- After the two `let`s: `if path1 { return true; }` and the second way. -/
theorem tail_run {topics : List Int} {t : Int} (ht : t ∈ topics) {f u : List Int} {s : Env F} {i k m : Nat} (p : Bool)
    (h1 : find "supertopic_expanded" s = some (i, .list (topics.map (entry T)))) (h3 : find "unf_topics" s = some (k, idsV u)) (h4 : find "exp_topics" s = some (m, idsV f)) :
    (Res.pop (("tid", idV t) :: s).length (stmts (inside fm T stats)
      (.cons (.ite (.var "path1") (.blk (.cons (.semi (.ret (.bool true))) .nil)) (.tup .nil)) (.cons bySuper .nil))
      (("path1", .bool p) :: ("tid_expanded", idsV (T.labels t)) :: ("tid", idV t) :: s))).unret =
      .ok (.bool (p || (u.any (T.labels t).contains && f.any (T.supertopic t).contains))) (("tid", idV t) :: s) := by
  cases p with
  | true =>
    have r := guard_ret (G := inside fm T stats) (a := .bool true) (h := bySuper) (t := .nil) (v := .bool true)
      (var_top "path1" (.bool true) (("tid_expanded", idsV (T.labels t)) :: ("tid", idV t) :: s)) (by kernel_rfl)
    rw [r]
    exact congrArg (Res.ok (Val.bool true)) (pop_two _ _ (("tid", idV t) :: s))
  | false =>
    have r := guard_skip (G := inside fm T stats) (x := .blk (.cons (.semi (.ret (.bool true))) .nil)) (h := bySuper) (t := .nil)
      (var_top "path1" (.bool false) (("tid_expanded", idsV (T.labels t)) :: ("tid", idV t) :: s)) (popTo_self _)
    have b : eval (inside fm T stats) bySuper (("path1", .bool false) :: ("tid_expanded", idsV (T.labels t)) :: ("tid", idV t) :: s) = _ :=
      super_run fm T stats ht (f := f) (u := u) (ls := T.labels t)
        (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) h1)))
        (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) (find_top _ _ _)))
        (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) h3)))
        (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) h4)))
        (Eq.trans (find_over (by decide) _ _) (find_top _ _ _))
    rw [r, stmt_last (e := bySuper) rfl, b]
    exact congrArg (Res.ok (Val.bool (u.any (T.labels t).contains && f.any (T.supertopic t).contains))) (pop_two _ _ (("tid", idV t) :: s))

/-- **Whether a post answers topic `t` of the request.** -/
theorem topic_run {topics : List Int} {t : Int} (ht : t ∈ topics) {f u : List Int} {s : Env F} {i k m : Nat}
    (h1 : find "supertopic_expanded" s = some (i, .list (topics.map (entry T)))) (h3 : find "unf_topics" s = some (k, idsV u)) (h4 : find "exp_topics" s = some (m, idsV f)) :
    (eval (inside fm T stats) topicBody (("tid", idV t) :: s)).unret = .ok (.bool (T.hit f u t)) (("tid", idV t) :: s) := by
  have path : eval (inside fm T stats) pathTree (("tid_expanded", idsV (T.labels t)) :: ("tid", idV t) :: s) =
      .ok (.bool (f.any (T.labels t).contains)) (("tid_expanded", idsV (T.labels t)) :: ("tid", idV t) :: s) :=
    any_in fm T stats (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) h4)) (find_top _ _ _) (.inl rfl) (by decide)
  refine Eq.trans (congrArg Res.unret (Eq.trans (blk_run _ _) (congrArg (Res.pop (("tid", idV t) :: s).length)
    (Eq.trans (let_plain (label_run fm T stats t s)) (let_plain path))))) ?_
  exact tail_run fm T stats ht (f.any (T.labels t).contains) h1 h3 h4

/-- The closure of the ordinary request. -/
theorem ordinary_post (q : Ask F) (c : Post F) {s : Env F} {i j k : Nat} (h1 : find "c" s = some (i, c.enc)) (h2 : find "query" s = some (j, q.enc))
    (h3 : find "supertopic_expanded" s = some (k, .list (q.topics.map (entry T)))) :
    eval (inside fm T stats) ordinaryBody s = .ok (.bool (ordinaryKeeps T q.topics c.filtered c.unfiltered)) s := by
  have one : eval (inside fm T stats) expTree s = .ok (idsV (c.filtered.getD [])) s := deref_run fm T stats (labels_run c h1)
  have two : eval (inside fm T stats) unfTree (("exp_topics", idsV (c.filtered.getD [])) :: s) = .ok (idsV (c.unfiltered.getD [])) (("exp_topics", idsV (c.filtered.getD [])) :: s) :=
    deref_run fm T stats (raw_run c (Eq.trans (find_over (by decide) _ _) h1))
  refine blk_to (s' := ("unf_topics", idsV (c.unfiltered.getD [])) :: ("exp_topics", idsV (c.filtered.getD [])) :: s) ?_ (pop_two _ _ _)
  refine Eq.trans (let_plain one) (Eq.trans (let_plain two) (Eq.trans (stmt_last rfl) ?_))
  exact any_out idV q.topics (T.hit (c.filtered.getD []) (c.unfiltered.getD [])) (fun t => [("tid", idV t)]) (by kernel_rfl)
    (iter_run (by kernel_rfl) (topics_field q (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) h2)))) (fun _ => by kernel_rfl)
    fun t ht => topic_run fm T stats ht (Eq.trans (find_over (by decide) _ _) (Eq.trans (find_over (by decide) _ _) h3)) (find_top _ _ _)
      (Eq.trans (find_over (by decide) _ _) (find_top _ _ _))

end TopicFilter
