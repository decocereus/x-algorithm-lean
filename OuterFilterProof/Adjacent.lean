import OuterFilterProof.Rounds
import OuterFilterProof.Plain

/-!
`AdAdjacentServedFilter::filter`, whole. `adjacent_run` gives its result for every number of rounds that a `while` may take.
-/
namespace OuterFilter
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type}

def cut {α : Type} (n : Nat) : Out X α → Out X α
  | .ok a s => .ok a { s with env := s.env.drop (s.env.length - n) }
  | .ret v s => .ret v { s with env := s.env.drop (s.env.length - n) }
  | .cont s => .cont { s with env := s.env.drop (s.env.length - n) }
  | .panic => .panic
  | .tired => .tired
  | .stuck => .stuck
theorem inBlock_run {α : Type} (m : M X α) (s : St X) : inBlock m s = cut s.env.length (m s) := by
  unfold inBlock cut; cases m s <;> rfl

theorem ite_run {W : World X} {c t f : Rs} {s : St X} {b : Bool} (h : eval W c s = .ok (.bool b) s) :
    eval W (.ite c t f) s = if b then cut s.env.length (eval W t s) else eval W f s := by
  rw [eval_ite, bind_run, inBlock_run]
  simp only [bind_run, h, truth_bool, pure_run]
  cases b
  · simp only [Bool.false_eq_true, ite_false, pure_run, cut, Nat.sub_self, List.drop_zero]
  · simp only [ite_true, bind_run]
    cases eval W t s <;> rfl
theorem seq_ret {W : World X} {e a r : Rs} {s s' : St X} {v : Val X} (h : eval W e s = .ret v s') : seq W (.cons e (.cons a r)) s = .ret v s' := by
  rw [seq_more, bind_run, h]
theorem blk_run {W : World X} {ss : Rs} {s : St X} : eval W (.blk ss) s = cut s.env.length (seq W ss s) := by
  rw [eval_blk, inBlock_run]
/-- The last word belongs to a statement that does not come back. -/
theorem seq_tired {W : World X} {e a r : Rs} {s : St X} (h : eval W e s = .tired) : seq W (.cons e (.cons a r)) s = .tired := by
  rw [seq_more, bind_run, h]

def piece (r : Rs) (n : Nat) : Rs := match stmts r n with | .cons e _ => e | _ => .nil
/-- The block of `if drop_count > 0`. -/
def ends : Rs := match stmt 14 with | .ite _ (.blk b) _ => b | _ => .nil

section
variable (R : Reads X) (n : Nat) (F : Fixed X)

theorem trimmed_text (V : Vars X) (d : Nat) (h : d ≤ V.removed.length) :
    ∃ t : Val X, (∃ as : List (X × Ad), t = .list (as.map fun a => .ad a.1 a.2)) ∧ eval (linked file R n 3) (piece ends 2) (at_ F V d) =
      .ok .unit { env := ("trimmed", t) :: (at_ F V d).env } := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  refine ⟨.list (((removed.drop d).filterMap (adOf R)).map fun a => .ad a.1 a.2), ⟨_, rfl⟩, ?_⟩
  simp only [piece, ends, stmt, stmts, body, fnBody, Src.adjacent]
  simp only at h
  crunch [List.length_map, h, ← List.map_drop]
  rw [each_run (h := fun c => (adOf R c).toList.map fun a => .ad a.1 a.2)]
  · crunch [flat_posts]
  · intro c _
    crunch [run_asAd]
    rcases adOf R c with _ | a <;> crunch [adV] <;> rfl

theorem dropped_text (V : Vars X) (d : Nat) (as : List (X × Ad)) : ∃ drops,
    seq (linked file R n 3) (stmts ends 3) { env := ("trimmed", .list (as.map fun a => .ad a.1 a.2)) :: (at_ F V d).env } =
      .ok .unit { env := ("trimmed", .list (as.map fun a => .ad a.1 a.2)) :: (at_ F { V with drops } d).env } := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  refine ⟨drops ++ as.map fun a => .app "dropped_ad" [.ad a.1 a.2, .tag "AdDropReason::Truncated"], ?_⟩
  simp only [ends, stmt, stmts, body, fnBody, Src.adjacent]
  crunch []
  rw [each_run (h := fun a => .app "dropped_ad" [.ad a.1 a.2, .tag "AdDropReason::Truncated"])]
  · crunch []
  · intro a _; crunch []

/-- `if drop_count > 0 { … }` -/
theorem ends_text (V : Vars X) (d : Nat) (h : d ≤ V.removed.length) : ∃ drops, eval (linked file R n 3) (stmt 14) (at_ F V d) =
    if d = 0 then .ok .unit (at_ F V d)
    else if (V.items.reverse.takeWhile (isAd R)).length < n ∧ ((V.items.reverse.dropWhile (isAd R)).reverse.takeWhile (isAd R)).length < n then
      .ok .unit (at_ F { V with drops, items := (trim R V.items).1, removed := V.removed ++ (trim R V.items).2 } d)
    else .tired := by
  have cond : ∃ c t, stmt 14 = .ite c (.blk ends) t ∧ eval (linked file R n 3) c (at_ F V d) = .ok (.bool (decide (0 < d))) (at_ F V d) ∧
      eval (linked file R n 3) t (at_ F V d) = .ok .unit (at_ F V d) := by
    refine ⟨_, _, rfl, ?_, rfl⟩
    crunch [Int.natCast_pos]
  obtain ⟨c, t, e, hc, ht⟩ := cond
  rw [e, ite_run hc]
  by_cases z : d = 0
  · subst z; exact ⟨V.drops, by simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false, ite_true, ht]⟩
  · have pos : 0 < d := by omega
    simp only [pos, decide_true, ite_true, z, ite_false, blk_run]
    have p1 : eval (linked file R n 3) (piece ends 0) (at_ F V d) = _ := pop_all R n F d n V
    rw [show seq (linked file R n 3) ends = seq (linked file R n 3) (.cons (piece ends 0) (.cons (piece ends 1) (stmts ends 2))) from rfl]
    by_cases a : (V.items.reverse.takeWhile (isAd R)).length < n
    · rw [ite_eq_left a] at p1
      rw [seq_step p1]
      have p2 : eval (linked file R n 3) (piece ends 1) _ = _ := shift_all R n F d n { V with items := (V.items.reverse.dropWhile (isAd R)).reverse, removed := V.removed ++ V.items.reverse.takeWhile (isAd R) }
      simp only at p2
      rw [show seq (linked file R n 3) (.cons (piece ends 1) (stmts ends 2)) = seq (linked file R n 3) (.cons (piece ends 1) (.cons (piece ends 2) (stmts ends 3))) from rfl]
      by_cases b : ((V.items.reverse.dropWhile (isAd R)).reverse.takeWhile (isAd R)).length < n
      · rw [ite_eq_left b] at p2
        rw [seq_step p2]
        obtain ⟨t, ⟨as, rfl⟩, p3⟩ := trimmed_text R n F { V with items := (V.items.reverse.dropWhile (isAd R)).reverse.dropWhile (isAd R), removed := V.removed ++ V.items.reverse.takeWhile (isAd R) ++ (V.items.reverse.dropWhile (isAd R)).reverse.takeWhile (isAd R) } d
          (by simp only [List.length_append]; omega)
        rw [show seq (linked file R n 3) (.cons (piece ends 2) (stmts ends 3)) = seq (linked file R n 3) (.cons (piece ends 2) (.cons (piece ends 3) (stmts ends 4))) from rfl, seq_step p3]
        obtain ⟨drops, p4⟩ := dropped_text R n F { V with items := (V.items.reverse.dropWhile (isAd R)).reverse.dropWhile (isAd R), removed := V.removed ++ V.items.reverse.takeWhile (isAd R) ++ (V.items.reverse.dropWhile (isAd R)).reverse.takeWhile (isAd R) } d as
        refine ⟨drops, ?_⟩
        rw [show Rs.cons (piece ends 3) (stmts ends 4) = stmts ends 3 from rfl, p4, ite_eq_left ⟨a, b⟩]
        unfold trim
        rw [List.append_assoc]
        rfl
      · rw [ite_eq_right b] at p2
        rw [seq_tired p2]
        exact ⟨V.drops, by rw [ite_eq_right fun h => b h.2]; rfl⟩
    · rw [ite_eq_right a] at p1
      rw [seq_tired p1]
      exact ⟨V.drops, by rw [ite_eq_right fun h => a h.1]; rfl⟩

/-! ## New positions -/

theorem number_loop (f : M X Unit) (s : St X) (one : ∀ (x : FeedItem X) (i : Nat), inBlock (do push [("item", .item x), ("i", .int i)]; f; get "item") s =
      .ok (.item { x with position := i32 i }) s) (xs : List (FeedItem X)) (m : Nat) :
    loopMut "i" "item" f m (xs.map .item) s = .ok ((xs.mapIdx fun i x => { x with position := i32 ((m + i : Nat) : Int) }).map .item) s := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, loopMut, bind_run, one x m]
    have e : (fun (i : Nat) (y : FeedItem X) => { y with position := i32 ((m + 1 + i : Nat) : Int) }) = fun i y => { y with position := i32 ((m + (i + 1) : Nat) : Int) } := by
      funext i y; rw [show m + 1 + i = m + (i + 1) by omega]
    simp only [bind_run, ih (m+1), pure_run, List.mapIdx_cons, List.map_cons, Nat.add_zero, e]

theorem positions_text (V : Vars X) (d : Nat) : eval (linked file R n 3) (stmt 15) (at_ F V d) =
    .ok .unit (at_ F { V with items := if decide (0 < V.swaps) || !V.removed.isEmpty then numbered V.items else V.items } d) := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  simp only [stmt, stmts, body, fnBody, Src.adjacent]
  rw [ite_run (b := decide (0 < swaps) || !removed.isEmpty)]
  · cases b : (decide (0 < swaps) || !removed.isEmpty)
    · rfl
    · have run := number_loop (X := X) (do let _ ← eval (linked file R n 3) (.blk (.cons (.semi (.assign (.field (.var "item") "position") (.cast (.var "i") (.ty "i32" .nil)))) .nil)); pure ())
        (at_ F ⟨acted, swaps, drops, removed, xs⟩ d) (fun x i => by crunch []) xs 0
      have g : get "items" (at_ F ⟨acted, swaps, drops, removed, xs⟩ d) = .ok (feed xs) (at_ F ⟨acted, swaps, drops, removed, xs⟩ d) := rfl
      simp only [ite_true, blk_run, seq_last, eval_for, mutOf, forWith, and_self, bind_run, g, run]
      simp only [Nat.zero_add]
      rfl
  · crunch [Int.natCast_pos]
    cases h : decide (0 < swaps) <;> crunch [h, List.isEmpty_map]

theorem outcome_text (V : Vars X) (d : Nat) : eval (linked file R n 3) (stmt 16) (at_ F V d) = .ok .unit (at_ F V d) := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  simp only [stmt, stmts, body, fnBody, Src.adjacent]
  cases acted with
  | nil => crunch [List.map_nil, List.isEmpty_nil]
  | cons a as =>
    crunch [List.map_cons, List.isEmpty_cons]
    rw [each_run (h := fun c => (adOf R c).toList.map fun a => .ad a.1 a.2)]
    · crunch [flat_posts]
      rw [each_run (h := fun a => .int a.2.postId)]
      · crunch []
        generalize xs.filterMap (adOf R) = ads
        rw [split_run (p := fun n => hasInt n (ads.map fun a => (Val.int a.2.postId : Val X)))]
        · have le := List.length_filter_le (fun n => hasInt n (ads.map fun a => (Val.int a.2.postId : Val X))) (a :: as)
          rw [List.length_cons] at le
          have le : ((((a :: as).filter fun n => hasInt n (ads.map fun a => (Val.int a.2.postId : Val X))).length : Nat) : Int) ≤ ((as.length + 1 : Nat) : Int) := by omega
          crunch [List.length_map, le]
        · intro m _; crunch []
      · intro a _; crunch []
    · intro c _
      crunch [run_asAd]
      rcases adOf R c with _ | a <;> crunch [adV] <;> rfl

theorem last_text (V : Vars X) (d : Nat) : back_ ["self", "query", "candidates"] (seq (linked file R n 3) (stmts body 17) (at_ F V d)) =
    .ok (.struct "FilterResult" [("kept", feed V.items), ("removed", feed V.removed)]) .unit := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  simp only [stmts, body, fnBody, Src.adjacent]
  crunch [back_]

/-- What a query leaves before the first statement. -/
abbrev start (q : Query X) (cs : List (FeedItem X)) : St X := { env := [("self", .unit), ("query", .query q), ("candidates", feed cs)] }
abbrev same (cs : List (FeedItem X)) : Val X := .struct "FilterResult" [("kept", feed cs), ("removed", .list [])]

theorem empty_text (q : Query X) (cs : List (FeedItem X)) : eval (linked file R n 3) (stmt 0) (start q cs) =
    if cs.isEmpty then .ret (same cs) (start q cs) else .ok .unit (start q cs) := by
  simp only [stmt, stmts, body, fnBody, Src.adjacent]
  crunch [List.isEmpty_map]
  cases cs.isEmpty <;> crunch []

/-- After `count_served_posts`. -/
abbrev counted (q : Query X) (cs : List (FeedItem X)) : St X :=
  { env := ("unserved_posts", .app "unserved" [feed cs, ids q.servedIds]) :: ("served_posts", .app "served" [feed cs, ids q.servedIds]) :: ("served", ids q.servedIds) :: (start q cs).env }

theorem counted_text (q : Query X) (cs : List (FeedItem X)) : seq (linked file R n 3) (stmts body 1) (start q cs) = seq (linked file R n 3) (stmts body 5) (counted q cs) := by
  have h1 : eval (linked file R n 3) (stmt 1) (start q cs) = .ok .unit { env := ("served", ids q.servedIds) :: (start q cs).env } := by
    simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch []
  have h2 : eval (linked file R n 3) (stmt 2) { env := ("served", ids q.servedIds) :: (start q cs).env } = .ok .unit (counted q cs) := by
    simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch []
  have h3 : eval (linked file R n 3) (stmt 3) (counted q cs) = .ok .unit (counted q cs) := by
    simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch []
  have h4 : eval (linked file R n 3) (stmt 4) (counted q cs) = .ok .unit (counted q cs) := by
    simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch []
  show seq _ (.cons (stmt 1) (.cons (stmt 2) (stmts body 3))) _ = _
  rw [seq_step h1]
  show seq _ (.cons (stmt 2) (.cons (stmt 3) (stmts body 4))) _ = _
  rw [seq_step h2]
  show seq _ (.cons (stmt 3) (.cons (stmt 4) (stmts body 5))) _ = _
  rw [seq_step h3]
  show seq _ (.cons (stmt 4) (.cons (stmt 5) (stmts body 6))) _ = _
  rw [seq_step h4]
  rfl

theorem unseen_text (q : Query X) (cs : List (FeedItem X)) : eval (linked file R n 3) (stmt 5) (counted q cs) =
    if q.servedIds.isEmpty then .ret (same cs) (counted q cs) else .ok .unit (counted q cs) := by
  simp only [stmt, stmts, body, fnBody, Src.adjacent]
  crunch [List.isEmpty_map]
  cases q.servedIds.isEmpty
  · crunch []
  · crunch []
    rw [each_run (h := fun c => (adOf R c).toList.map fun a => .ad a.1 a.2)]
    · crunch []
    · intro c _
      crunch [run_asAd]
      rcases adOf R c with _ | a <;> crunch [adV] <;> rfl

theorem ready_text (q : Query X) (cs : List (FeedItem X)) : ∃ total, seq (linked file R n 3) (stmts body 6) (counted q cs) = seq (linked file R n 3) (stmts body 13)
    (at_ ⟨total, .app "unserved" [feed cs, ids q.servedIds], .app "served" [feed cs, ids q.servedIds], q.servedIds, q, cs⟩ { items := cs } 0) := by
  have h6 : eval (linked file R n 3) (stmt 6) (counted q cs) = .ok .unit
      { env := ("total_ads", .int ((cs.map fun c => (adOf R c).toList.map fun a => (.ad a.1 a.2 : Val X)).flatten.length : Nat)) :: (counted q cs).env } := by
    simp only [stmt, stmts, body, fnBody, Src.adjacent]
    crunch []
    rw [each_run (h := fun c => (adOf R c).toList.map fun a => .ad a.1 a.2)]
    · crunch []
    · intro c _
      crunch [run_asAd]
      rcases adOf R c with _ | a <;> crunch [adV] <;> rfl
  have lets : ∀ v : Val X, seq (linked file R n 3) (stmts body 7) { env := ("total_ads", v) :: (counted q cs).env } = seq (linked file R n 3) (stmts body 13)
      { env := ("acted_ad_ids", .list []) :: ("drop_count", .int 0) :: ("insert_count", .int 0) :: ("drops", .list []) :: ("removed", .list []) :: ("items", feed cs) :: ("total_ads", v) ::
        (counted q cs).env } := by
    intro v
    show seq _ (.cons (stmt 7) (.cons (stmt 8) (stmts body 9))) _ = _
    rw [seq_step (s' := { env := ("items", feed cs) :: ("total_ads", v) :: (counted q cs).env }) (v := .unit) (by simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch [])]
    show seq _ (.cons (stmt 8) (.cons (stmt 9) (stmts body 10))) _ = _
    rw [seq_step (s' := { env := ("removed", .list []) :: ("items", feed cs) :: ("total_ads", v) :: (counted q cs).env }) (v := .unit) (by simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch [])]
    show seq _ (.cons (stmt 9) (.cons (stmt 10) (stmts body 11))) _ = _
    rw [seq_step (s' := { env := ("drops", .list []) :: ("removed", .list []) :: ("items", feed cs) :: ("total_ads", v) :: (counted q cs).env }) (v := .unit) (by simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch [])]
    show seq _ (.cons (stmt 10) (.cons (stmt 11) (stmts body 12))) _ = _
    rw [seq_step (s' := { env := ("insert_count", .int 0) :: ("drops", .list []) :: ("removed", .list []) :: ("items", feed cs) :: ("total_ads", v) :: (counted q cs).env }) (v := .unit) (by simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch [])]
    show seq _ (.cons (stmt 11) (.cons (stmt 12) (stmts body 13))) _ = _
    rw [seq_step (s' := { env := ("drop_count", .int 0) :: ("insert_count", .int 0) :: ("drops", .list []) :: ("removed", .list []) :: ("items", feed cs) :: ("total_ads", v) :: (counted q cs).env }) (v := .unit) (by simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch [])]
    show seq _ (.cons (stmt 12) (.cons (stmt 13) (stmts body 14))) _ = _
    rw [seq_step (s' := { env := ("acted_ad_ids", .list []) :: ("drop_count", .int 0) :: ("insert_count", .int 0) :: ("drops", .list []) :: ("removed", .list []) :: ("items", feed cs) :: ("total_ads", v) :: (counted q cs).env }) (v := .unit) (by simp only [stmt, stmts, body, fnBody, Src.adjacent]; crunch [])]
    rfl
  refine ⟨((cs.map fun c => (adOf R c).toList.map fun a => (.ad a.1 a.2 : Val X)).flatten.length : Nat), ?_⟩
  show seq _ (.cons (stmt 6) (.cons (stmt 7) (stmts body 8))) _ = _
  rw [seq_step h6]
  exact lets _

/-- **Exact result.** `n` is how many rounds a `while` may take. -/
theorem adjacent_run (q : Query X) (cs : List (FeedItem X)) : runFilter file R Src.adjacent n q cs =
    if cs.isEmpty || q.servedIds.isEmpty then .gives (cs, []) else match settle R q.servedIds n cs with
      | none => .tired
      | some s => if s.dropped = [] ∨ (s.items.reverse.takeWhile (isAd R)).length < n ∧ ((s.items.reverse.dropWhile (isAd R)).reverse.takeWhile (isAd R)).length < n then
          .gives (finish R s) else .tired := by
  have body_ : runFilter file R Src.adjacent n q cs = asRan (back_ ["self", "query", "candidates"] (seq (linked file R n 3) (stmts body 0) (start q cs))) := by
    unfold runFilter
    rw [call_body rfl]
    rfl
  have done : asRan (.ok (same cs) .unit) = .gives (cs, []) := by
    show (match asResult (same cs) with | some r => Ran.gives r | none => .stuck) = _
    rw [show asResult (same cs) = some (cs, []) from as_result cs []]
  rw [body_]
  show asRan (back_ _ (seq _ (.cons (stmt 0) (.cons (stmt 1) (stmts body 2))) _)) = _
  have h0 := empty_text R n q cs
  cases e : cs.isEmpty
  · rw [e, ite_eq_right Bool.false_ne_true] at h0
    rw [seq_step h0]
    show asRan (back_ _ (seq _ (stmts body 1) _)) = _
    rw [counted_text]
    show asRan (back_ _ (seq _ (.cons (stmt 5) (.cons (stmt 6) (stmts body 7))) _)) = _
    have h5 := unseen_text R n q cs
    cases e' : q.servedIds.isEmpty
    · rw [e', ite_eq_right Bool.false_ne_true] at h5
      rw [seq_step h5]
      obtain ⟨total, h6⟩ := ready_text R n q cs
      show asRan (back_ _ (seq _ (stmts body 6) _)) = _
      rw [h6]
      simp only [Bool.or_false, Bool.false_eq_true, ite_false]
      generalize hF : (⟨total, .app "unserved" [feed cs, ids q.servedIds], .app "served" [feed cs, ids q.servedIds], q.servedIds, q, cs⟩ : Fixed X) = F
      have hs : F.served = q.servedIds := by rw [← hF]
      show asRan (back_ _ (seq _ (.cons (stmt 13) (.cons (stmt 14) (stmts body 15))) _)) = _
      have rs := rounds_text R n F n { items := cs }
      rw [hs] at rs
      simp only at rs
      rcases e1 : settle R q.servedIds n cs with _ | r
      · rw [e1] at rs
        have rs : eval (linked file R n 3) (stmt 13) (at_ F { items := cs } 0) = .tired := rs
        rw [seq_tired rs]; rfl
      · rw [e1] at rs
        obtain ⟨acted, drops, swaps, more, rs⟩ := rs
        have rs : eval (linked file R n 3) (stmt 13) (at_ F { items := cs } 0) =
          .ok .unit (at_ F { acted, drops, swaps, removed := r.dropped, items := r.items } r.dropped.length) := rs
        simp only [Nat.lt_irrefl, false_or] at more
        rw [seq_step rs]
        obtain ⟨drops', h14⟩ := ends_text R n F { acted, drops, swaps, removed := r.dropped, items := r.items } r.dropped.length (Nat.le_refl _)
        show asRan (back_ _ (seq _ (.cons (stmt 14) (.cons (stmt 15) (stmts body 16))) _)) = _
        have tail : ∀ V : Vars X, asRan (back_ ["self", "query", "candidates"] (seq (linked file R n 3) (.cons (stmt 15) (stmts body 16)) (at_ F V r.dropped.length))) =
            .gives (if decide (0 < V.swaps) || !V.removed.isEmpty then numbered V.items else V.items, V.removed) := by
          intro V
          show asRan (back_ _ (seq _ (.cons (stmt 15) (.cons (stmt 16) (stmts body 17))) _)) = _
          rw [seq_step (positions_text R n F V _)]
          show asRan (back_ _ (seq _ (.cons (stmt 16) (.cons (stmt 17) (stmts body 18))) _)) = _
          rw [seq_step (outcome_text R n F _ _)]
          show asRan (back_ _ (seq _ (stmts body 17) _)) = _
          rw [last_text]
          unfold asRan
          simp only [as_result]
        have swapped : decide (0 < swaps) = r.swapped := by
          cases h : r.swapped
          · exact decide_eq_false fun p => by have := more.1 p; rw [h] at this; cases this
          · exact decide_eq_true (more.2 h)
        simp only at h14
        by_cases z : r.dropped = []
        · rw [ite_eq_left (by rw [z]; rfl)] at h14
          rw [seq_step h14, tail]
          simp only [z, true_or, ite_true, finish, swapped, List.isEmpty_nil, List.append_nil]
        · have z' : ¬ r.dropped.length = 0 := fun h => z (List.eq_nil_of_length_eq_zero h)
          rw [ite_eq_right z'] at h14
          by_cases fits : (r.items.reverse.takeWhile (isAd R)).length < n ∧ ((r.items.reverse.dropWhile (isAd R)).reverse.takeWhile (isAd R)).length < n
          · rw [ite_eq_left fits] at h14
            rw [seq_step h14, tail]
            have z2 : r.dropped.isEmpty = false := by cases h : r.dropped with | nil => exact absurd h z | cons _ _ => rfl
            simp only [fits, and_self, or_true, ite_true, finish, swapped, z2, Bool.false_eq_true, ite_false]
          · rw [ite_eq_right fits] at h14
            rw [seq_tired h14]
            simp only [z, fits, or_self, ite_false]
            rfl
    · rw [e', ite_eq_left rfl] at h5
      rw [seq_ret h5]
      simp only [Bool.or_true, ite_true]
      exact done
  · rw [e, ite_eq_left rfl] at h0
    rw [seq_ret h0]
    simp only [Bool.true_or, ite_true]
    exact done
end

end OuterFilter
