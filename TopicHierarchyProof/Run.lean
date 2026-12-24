import TopicHierarchyProof.Rules

/-!
# The six functions, by their texts

Each theorem runs a parsed text with `Bridge.eval` on **every** number or every list of members. The right sides use only the tables that `Context.lean` reads from the
texts. `Filters.lean` is not imported here.
-/
namespace TopicHierarchy
open Bridge
open TopicFilter (idV idsV setV ids_ok not_let stmt_last stmt_next let_plain blk_to var_top args_top args_ref arm_yes copied_run)
open CarouselSelectionProof (let_var let_mut semi_last blk_last var_run args_nil call_run meth_run iter_run collect_run turn for_run callFn_run mtch_run arm_no)
variable {F : Type}

/-- The context in which `Bridge` runs the body of a function. -/
def inside (G : Ctx F) : Ctx F := { G with clos := [], self := "Self" }

section
variable (fm : FloatModel F) (order : List Int → List Int) (s : Env F)

/-! ## `category_ids` and `supertopic` -/

/-- **`category_ids`, by its text**, for every number. -/
theorem category_run (t : Int) : categoryText fm [.val (idV t)] s = .ok (optV idsV (category t)) s := by
  have hk : ∀ r, r ∈ categoryNames → ∀ n, n ∈ r.1 ++ r.2 → assoc n (inside (tableCtx fm)).consts = some (idV (value n)) ∧ n ≠ "None" := fun _ h _ m => known (category_used h m)
  have found' : arms (inside (tableCtx fm)) (armsOf someOf (.path "None") categoryNames) (idV t) [("topic_id", idV t)] =
      .ok (((category t).map fun l => Val.some (idsV l)).getD .none) [("topic_id", idV t)] :=
    arms_run someOf (fun ms => ms.map value) (fun l => Val.some (idsV l)) t [("topic_id", idV t)] (.path "None") .none (by kernel_rfl) categoryNames
      (fun r h n m => hk r h n (List.mem_append_left _ m))
      (fun r h s' => some_run (by intro _ g; cases g) (by intro _ _ g; cases g)
        (Eq.trans (CarouselSelectionProof.addr_run _) (names_run s' r.2 fun n m => hk r h n (List.mem_append_right _ m))))
  have body : eval (inside (tableCtx fm)) categoryBody [("topic_id", idV t)] =
      .ok (((category t).map fun l => Val.some (idsV l)).getD .none) [("topic_id", idV t)] := blk_last (not_let rfl) (Eq.trans (mtch_run (var_top _ _ _)) found')
  have call : callFn (tableCtx fm) "Self" (.fn "category_ids" idParam listTy categoryBody) [.val (idV t)] s =
      .ok (coerceF (tableCtx fm).fm listTy (((category t).map fun l => Val.some (idsV l)).getD .none)) s :=
    callFn_run (s' := [("topic_id", idV t)]) (e := [("topic_id", idV t)]) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  rw [← category_shape] at call
  refine Eq.trans call ?_
  cases category t <;> kernel_rfl

/-- **`supertopic`, by its text**, for every number. -/
theorem supertopic_run (t : Int) : supertopicText fm [.val (idV t)] s = .ok (idV (parent t)) s := by
  have hk : ∀ r, r ∈ supertopicNames → ∀ n, n ∈ r.1 ++ [r.2.2] → assoc n (inside (tableCtx fm)).consts = some (idV (value n)) ∧ n ≠ "None" :=
    fun _ h _ m => known (supertopic_used h m)
  have found' : arms (inside (tableCtx fm)) (armsOf nameOf (.var "topic_id") supertopicNames) (idV t) [("topic_id", idV t)] =
      .ok (((pick t parentRows).map idV).getD (idV t)) [("topic_id", idV t)] :=
    arms_run nameOf (fun b => value b.2) idV t [("topic_id", idV t)] (.var "topic_id") (idV t) (var_top _ _ _) supertopicNames
      (fun r h n m => hk r h n (List.mem_append_left _ m))
      (fun r h s' => nameOf_run s' r.2 (hk r h r.2.2 (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
  have same' : ((pick t parentRows).map (idV (F := F))).getD (idV t) = idV (parent t) := by
    unfold parent
    cases pick t parentRows <;> rfl
  rw [same'] at found'
  have body : eval (inside (tableCtx fm)) supertopicBody [("topic_id", idV t)] = .ok (idV (parent t)) [("topic_id", idV t)] :=
    blk_last (not_let rfl) (Eq.trans (mtch_run (var_top _ _ _)) found')
  have call : callFn (tableCtx fm) "Self" (.fn "supertopic" idParam idTy supertopicBody) [.val (idV t)] s = .ok (coerceF (tableCtx fm).fm idTy (idV (parent t))) s :=
    callFn_run (s' := [("topic_id", idV t)]) (e := [("topic_id", idV t)]) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  rw [← supertopic_shape] at call
  refine Eq.trans call ?_
  kernel_rfl

/-- **`resolve_first`, by its text**: it gives its argument back. -/
theorem resolveFirst_run (t : Int) : resolveFirstText fm [.val (idV t)] s = .ok (idV t) s := by
  have body : eval (inside (tableCtx fm)) resolveFirstBody [("topic_id", idV t)] = .ok (idV t) [("topic_id", idV t)] := blk_last (not_let rfl) (var_top _ _ _)
  have call : callFn (tableCtx fm) "Self" (.fn "resolve_first" idParam idTy resolveFirstBody) [.val (idV t)] s = .ok (coerceF (tableCtx fm).fm idTy (idV t)) s :=
    callFn_run (s' := [("topic_id", idV t)]) (e := [("topic_id", idV t)]) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  rw [← resolveFirst_shape] at call
  refine Eq.trans call ?_
  kernel_rfl

/-! ## `expand` -/

/-- The variables of `expand`, the last one first: what is in `expanded` so far, and the argument. -/
def held (l a : List Int) : Env F := [("expanded", setV a), ("topic_ids", setV l)]
/-- In the arm `Some(ids)`. -/
def inArm (l ids : List Int) (t : Int) (a : List Int) : Env F := ("ids", idsV ids) :: ("topic_id", idV t) :: held l a

/-- One turn of the inner loop. -/
theorem inner_turn (l ids : List Int) (t : Int) (a : List Int) (n : Int) :
    turn (inside (expandCtx fm order)) (.var "id") (insertBlock "id") (idV n) (inArm l ids t a) = .ok .unit (inArm l ids t (add a n)) := by
  have put : eval (inside (expandCtx fm order)) (insertTree "id") (("id", idV n) :: inArm l ids t a) = .ok (.bool !a.contains n) (("id", idV n) :: inArm l ids t (add a n)) :=
    insert_run (l := 1) (vs := a.map idV) (us := (add a n).map idV) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (args_top _ _ _) (ids_ok _ _ _) (add_ok _ _ _)
      (by kernel_rfl)
  exact turn_run (blk_to (s' := ("id", idV n) :: inArm l ids t (add a n)) (semi_last put) (by kernel_rfl)) rfl

/-- One turn of the outer loop adds what the topic is expanded to. -/
theorem outer_turn (l a : List Int) (t : Int) :
    turn (inside (expandCtx fm order)) (.var "topic_id") expandTurn (idV t) (held l a) = .ok .unit (held l ((members t).foldl add a)) := by
  have call : eval (inside (expandCtx fm order)) (categoryCall "topic_id") (("topic_id", idV t) :: held l a) = .ok (optV idsV (category t)) (("topic_id", idV t) :: held l a) :=
    Eq.trans (call_run (f := categoryText fm) (vs := [.val (idV t)]) (by kernel_rfl) (by kernel_rfl) (args_top _ _ _)) (category_run fm _ t)
  have chosen : arms (inside (expandCtx fm order)) expandArms (optV idsV (category t)) (("topic_id", idV t) :: held l a) =
      .ok .unit (("topic_id", idV t) :: held l ((members t).foldl add a)) := by
    unfold members
    cases category t with
    | none =>
      have put : eval (inside (expandCtx fm order)) (insertTree "topic_id") (("topic_id", idV t) :: held l a) = .ok (.bool !a.contains t) (("topic_id", idV t) :: held l (add a t)) :=
        insert_run (l := 1) (vs := a.map idV) (us := (add a t).map idV) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (args_top _ _ _) (ids_ok _ _ _) (add_ok _ _ _)
          (by kernel_rfl)
      have block : eval (inside (expandCtx fm order)) (insertBlock "topic_id") (("topic_id", idV t) :: held l a) = .ok .unit (("topic_id", idV t) :: held l (add a t)) :=
        blk_to (s' := ("topic_id", idV t) :: held l (add a t)) (semi_last put) (by kernel_rfl)
      exact Eq.trans (arm_no (by kernel_rfl)) (arm_to (s' := ("topic_id", idV t) :: held l (add a t)) [] (by kernel_rfl) block (by kernel_rfl))
    | some ids =>
      have loop : forLoop (turn (inside (expandCtx fm order)) (.var "id") (insertBlock "id")) (ids.map idV) (inArm l ids t a) = .ok .unit (inArm l ids t (ids.foldl add a)) :=
        loop_fold idV (inArm l ids t) add (inner_turn fm order l ids t) ids a
      have each : eval (inside (expandCtx fm order)) (.forE (.var "id") (.var "ids") (insertBlock "id")) (inArm l ids t a) = .ok .unit (inArm l ids t (ids.foldl add a)) :=
        for_run (v := idsV ids) (vs := ids.map idV) (var_top _ _ _) rfl loop
      have block : eval (inside (expandCtx fm order)) (.blk (.cons (.forE (.var "id") (.var "ids") (insertBlock "id")) .nil)) (inArm l ids t a) =
          .ok .unit (inArm l ids t (ids.foldl add a)) := blk_to (s' := inArm l ids t (ids.foldl add a)) (Eq.trans (stmt_last rfl) each) (by kernel_rfl)
      exact arm_to (s' := inArm l ids t (ids.foldl add a)) [("ids", idsV ids)] (by kernel_rfl) block (by kernel_rfl)
  exact turn_run (blk_to (s' := ("topic_id", idV t) :: held l ((members t).foldl add a)) (Eq.trans (stmt_last rfl) (Eq.trans (mtch_run call) chosen)) (by kernel_rfl)) rfl

/-- **`expand`, by its text**, for every list of members and every order of the loop. -/
theorem expand_run (l : List Int) : expandText fm order [.val (setV l)] s = .ok (setV (gathered (order l))) s := by
  have start : eval (inside (expandCtx fm order)) (.call (.var "HashSet::new") .nil) [("topic_ids", setV l)] = .ok (setV []) [("topic_ids", setV l)] := by kernel_rfl
  have visit' : eval (inside (expandCtx fm order)) (.mcall (.var "topic_ids") "visited'" .nil .nil) (held l []) = .ok (idsV (order l)) (held l []) :=
    Eq.trans (meth_run (f := visited order) (v := setV l) (w := setV l) (by kernel_rfl) (var_run (l := 0) (by kernel_rfl)) (args_nil _) rfl) (visited_ok order l _)
  have loop : forLoop (turn (inside (expandCtx fm order)) (.var "topic_id") expandTurn) ((order l).map idV) (held l []) = .ok .unit (held l (gathered (order l))) :=
    loop_fold idV (held l) (fun a t => (members t).foldl add a) (outer_turn fm order l) (order l) []
  have each : eval (inside (expandCtx fm order)) (.forE (.var "topic_id") (.mcall (.var "topic_ids") "visited'" .nil .nil) expandTurn) (held l []) =
      .ok .unit (held l (gathered (order l))) := for_run (v := idsV (order l)) (vs := (order l).map idV) visit' rfl loop
  have last : eval (inside (expandCtx fm order)) (.var "expanded") (held l (gathered (order l))) = .ok (setV (gathered (order l))) (held l (gathered (order l))) :=
    var_run (l := 1) (by kernel_rfl)
  have body : eval (inside (expandCtx fm order)) expandBody [("topic_ids", setV l)] = .ok (setV (gathered (order l))) [("topic_ids", setV l)] :=
    blk_to (s' := held l (gathered (order l)))
      (Eq.trans (let_mut (w := setV []) start (by kernel_rfl)) (Eq.trans (stmt_next (v := .unit) (s' := held l (gathered (order l))) rfl each) (Eq.trans (stmt_last rfl) last)))
      (by kernel_rfl)
  have call : callFn (expandCtx fm order) "Self" (.fn "expand" setParam setTy expandBody) [.val (setV l)] s =
      .ok (coerceF (expandCtx fm order).fm setTy (setV (gathered (order l)))) s :=
    callFn_run (s' := [("topic_ids", setV l)]) (e := [("topic_ids", setV l)]) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  rw [← expand_shape] at call
  refine Eq.trans call ?_
  kernel_rfl

/-! ## `all_production_topic_ids` and `expand_supertopic` -/

/-- **`all_production_topic_ids`, by its text.** -/
theorem production_run : productionText fm order [] s = .ok (setV (gathered (order asked))) s := by
  have list : eval (inside (productionCtx fm order)) (.arr (pathsOf (askedNames Src.production))) [] = .ok (idsV asked) [] :=
    names_run [] (askedNames Src.production) fun _ m => known (asked_used m)
  have first' : eval (inside (productionCtx fm order)) (.mcall (.arr (pathsOf (askedNames Src.production))) "into" .nil .nil) [] = .ok (idsV asked) [] :=
    Eq.trans (meth_run (f := into) (v := idsV asked) (w := idsV asked) (by kernel_rfl) list (args_nil _) rfl) (by kernel_rfl)
  have second' : eval (inside (productionCtx fm order)) (.call (.var "Self::expand") (.cons (.addr (.var "all_client_topics")) .nil)) [("all_client_topics", setV asked)] =
      .ok (setV (gathered (order asked))) [("all_client_topics", setV asked)] :=
    Eq.trans (call_run (f := expandText fm order) (vs := [.val (setV asked)]) (by kernel_rfl) (by kernel_rfl) (args_ref (l := 0) (by kernel_rfl))) (expand_run fm order _ asked)
  have body : eval (inside (productionCtx fm order)) productionBody [] = .ok (setV (gathered (order asked))) [] :=
    blk_to (s' := [("all_client_topics", setV asked)]) (Eq.trans (let_var (w := setV asked) first' (by kernel_rfl)) (Eq.trans (stmt_last rfl) second')) (by kernel_rfl)
  have call : callFn (productionCtx fm order) "Self" (.fn "all_production_topic_ids" .nil setTy productionBody) [] s =
      .ok (coerceF (productionCtx fm order).fm setTy (setV (gathered (order asked)))) s :=
    callFn_run (s' := []) (e := []) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  rw [← production_shape] at call
  refine Eq.trans call ?_
  kernel_rfl

/-- **`expand_supertopic`, by its text**, for every number. -/
theorem expandSupertopic_run (t : Int) : expandSupertopicText fm [.val (idV t)] s = .ok (setV (members (parent t))) s := by
  have one : eval (inside (expandSupertopicCtx fm)) (.call (.var "Self::supertopic") (.cons (.var "topic_id") .nil)) [("topic_id", idV t)] = .ok (idV (parent t)) [("topic_id", idV t)] :=
    Eq.trans (call_run (f := supertopicText fm) (vs := [.val (idV t)]) (by kernel_rfl) (by kernel_rfl) (args_top _ _ _)) (supertopic_run fm _ t)
  have call' : eval (inside (expandSupertopicCtx fm)) (categoryCall "st") [("st", idV (parent t)), ("topic_id", idV t)] =
      .ok (optV idsV (category (parent t))) [("st", idV (parent t)), ("topic_id", idV t)] :=
    Eq.trans (call_run (f := categoryText fm) (vs := [.val (idV (parent t))]) (by kernel_rfl) (by kernel_rfl) (args_top _ _ _)) (category_run fm _ (parent t))
  have two : arms (inside (expandSupertopicCtx fm)) supertopicArms (optV idsV (category (parent t))) [("st", idV (parent t)), ("topic_id", idV t)] =
      .ok (idsV (members (parent t))) [("st", idV (parent t)), ("topic_id", idV t)] := by
    unfold members
    cases category (parent t) with
    | none =>
      have list : eval (inside (expandSupertopicCtx fm)) (.arr (.cons (.var "st") .nil)) [("st", idV (parent t)), ("topic_id", idV t)] =
          .ok (idsV [parent t]) [("st", idV (parent t)), ("topic_id", idV t)] := arr_run (args_top _ _ _) rfl
      have set : eval (inside (expandSupertopicCtx fm)) (.mcall (.arr (.cons (.var "st") .nil)) "into" .nil .nil) [("st", idV (parent t)), ("topic_id", idV t)] =
          .ok (idsV [parent t]) [("st", idV (parent t)), ("topic_id", idV t)] :=
        Eq.trans (meth_run (f := into) (v := idsV [parent t]) (w := idsV [parent t]) (by kernel_rfl) list (args_nil _) rfl) (by kernel_rfl)
      exact Eq.trans (arm_no (by kernel_rfl)) (arm_yes [] (by kernel_rfl) set)
    | some ids =>
      have each : eval (inside (expandSupertopicCtx fm)) (.mcall (.mcall (.mcall (.var "ids") "iter" .nil .nil) "copied" .nil .nil) "collect" .nil .nil)
          [("ids", idsV ids), ("st", idV (parent t)), ("topic_id", idV t)] = .ok (idsV ids) [("ids", idsV ids), ("st", idV (parent t)), ("topic_id", idV t)] :=
        collect_run (vs := ids.map idV) (by kernel_rfl) (copied_run (by kernel_rfl) (iter_run (by kernel_rfl) (var_top _ _ _)))
      exact arm_yes [("ids", idsV ids)] (by kernel_rfl) each
  have body : eval (inside (expandSupertopicCtx fm)) expandSupertopicBody [("topic_id", idV t)] = .ok (idsV (members (parent t))) [("topic_id", idV t)] :=
    blk_to (s' := [("st", idV (parent t)), ("topic_id", idV t)]) (Eq.trans (let_plain one) (Eq.trans (stmt_last rfl) (Eq.trans (mtch_run call') two))) (by kernel_rfl)
  have call : callFn (expandSupertopicCtx fm) "Self" (.fn "expand_supertopic" idParam setTy expandSupertopicBody) [.val (idV t)] s =
      .ok (coerceF (expandSupertopicCtx fm).fm setTy (idsV (members (parent t)))) s :=
    callFn_run (s' := [("topic_id", idV t)]) (e := [("topic_id", idV t)]) (by kernel_rfl) (by kernel_rfl) (.inl body) (by kernel_rfl)
  rw [← expandSupertopic_shape] at call
  refine Eq.trans call ?_
  kernel_rfl
end

end TopicHierarchy
