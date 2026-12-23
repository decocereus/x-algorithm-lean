import ContentProof.Loop
import ContentProof.Order

/-! Before the loop: the switches, the finite scores and the sort. After it: the metrics. Then the whole function. -/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]


/-! ## 1. The switches -/

/-- The variables at the start. -/
abbrev start (q P scores : Val α) : Env α := [("scores", scores), ("params", P), ("req", q)]

theorem text_is : text = .fn "apply" params (.tup .nil) (.blk main) := by decide +kernel

/-- Rust hands the scores back however the function ends. -/
theorem apply_end {fm : FloatModel α} {n : String} {fs : List (String × Val α)} {p s s' : Val α} (hp : p = .none ∨ ∃ t, p = .some (.struct "Params" t))
    (h : eval (library fm) (.blk main) (start (.struct n fs) p s) = .ok .unit (start (.struct n fs) p s') ∨
      eval (library fm) (.blk main) (start (.struct n fs) p s) = .ret .unit (start (.struct n fs) p s')) :
    applyFn fm [.struct n fs, p, s] = .ok (.unit, [none, none, some s']) := by
  have g : ({ library fm with clos := [], self := "Self" } : Ctx α) = library fm := rfl
  rw [applyFn, callWith, text_is]
  rcases hp with rfl | ⟨t, rfl⟩ <;> rcases h with h | h <;>
    simp [callFn, argsOk, params, frame, paramName, refOk, isRef, rd, readPl, atLevel, readP, coerce, coerceF, copyOut, writePl, writeP, setLevel, need, g, h, start] at h ⊢ <;>
    simp [g, h, copyOut, atLevel, writePl, writeP, setLevel, need]
theorem apply_panic {fm : FloatModel α} {n : String} {fs : List (String × Val α)} {p s : Val α} (hp : p = .none ∨ ∃ t, p = .some (.struct "Params" t))
    (h : eval (library fm) (.blk main) (start (.struct n fs) p s) = .panic) : applyFn fm [.struct n fs, p, s] = .panic := by
  have g : ({ library fm with clos := [], self := "Self" } : Ctx α) = library fm := rfl
  rw [applyFn, callWith, text_is]
  rcases hp with rfl | ⟨t, rfl⟩ <;>
    simp [callFn, argsOk, params, frame, paramName, refOk, isRef, rd, readPl, atLevel, readP, coerce, start] at h ⊢ <;>
    simp [g, h]

def switch : Rs := reduced% takeS 3 setup
def collect : Rs := reduced% headS (dropS 3 setup)
def sortText : Rs := reduced% headS (dropS 4 setup)
def zeros : Rs := reduced% dropS 5 setup
theorem setup_parts : setup = switch.app (.cons collect (.cons sortText zeros)) := rfl

variable {fm : FloatModel α} (q : Val α) (m : String) (t : List (String × Val α))

/-- An element of `scores.iter().enumerate()`. -/
def scoreV (p : Option α × Nat) : Val α := .tup [usz p.2, optV .flt p.1]
theorem cat_pairs (l : List (Option (Nat × α))) : catOptions (l.map (optV pairV)) = some ((l.filterMap id).map pairV) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [catOptions, ih]

theorem collected (F : fm.finite = Arith.fin) (md5 : Bool) (l : List (Option α)) (P P' : Val α) (X Y : Rs) :
    stmts (library fm) (.cons collect (.cons X Y)) (("use_md5", .bool md5) :: ("params", P) :: start q P' (ReplyPathProof.slotsV l)) =
      stmts (library fm) (.cons X Y) (("order", .list ((present l).map pairV)) :: ("use_md5", .bool md5) :: ("params", P) :: start q P' (ReplyPathProof.slotsV l)) := by
  simp [rust, collect, library, ReplyPathProof.slotsV]
  rw [show (List.map (fun x => Val.tup [usz x.snd, x.fst]) (List.map (optV Val.flt) l).zipIdx : List (Val α)) = l.zipIdx.map scoreV by
      rw [List.zipIdx_map, List.map_map]; rfl,
    mapF_eq _ scoreV (fun p : Option α × Nat => (p.1.filter Arith.fin).map (p.2, ·)) (optV pairV)]
  · simp only [Res.lazy, bind_ok, cat_pairs]
    simp [rust, present, List.filterMap_map]
  · rintro ⟨x, i⟩ _
    cases x with
    | none => simp [rust, scoreV]
    | some x => cases f : (Arith.fin x : Bool) <;> simp [rust, scoreV, F, f, pairV, Option.filter]

theorem sorted_run (T : Machine.Totals fm) (md5 : Bool) (l : List (Option α)) (s P P' : Val α) :
    eval (library fm) sortText (("order", .list ((present l).map pairV)) :: ("use_md5", .bool md5) :: ("params", P) :: start q P' s) =
      .ok .unit (("order", .list ((ranked l).map pairV)) :: ("use_md5", .bool md5) :: ("params", P) :: start q P' s) := by
  simp [rust, sortText, library, sortUnstable]
  rw [sortV_map pairV _ (cmp fm) ?_ (cmp_swap T) ?_, sorted_is T]
  · rfl
  · intro a b
    simp only [cmp]
    cases e : fm.total b.2 a.2 <;> cases e' : compare a.1 b.1 <;> simp [cmpOf, rust, pairV, thenWith, e, e', ordV, toOrd, Ordering.then]
  · intro a b d h k
    rw [cmp_before T] at h k ⊢
    exact before_trans T h k

theorem zeroed (md5 : Bool) (o : List (Val α)) (l : List (Option α)) (P : Val α) (X Y : Rs) :
    stmts (library fm) (zeros.app (.cons X Y)) (("order", .list o) :: ("use_md5", .bool md5) :: ("params", P) :: start q (.some P) (ReplyPathProof.slotsV l)) =
      stmts (library fm) (.cons X Y) (({ scores := l } : State α).env q P md5 o) := by
  simp [rust, zeros, Rs.app, library, State.env]

/-! ## 2. The metrics -/

/-! The nine statements after the loop. Each runs alone, so that the case splits do not multiply. -/
def after1 : Rs := reduced% headS after
def after2 : Rs := reduced% headS (dropS 1 after)
def after3 : Rs := reduced% headS (dropS 2 after)
def after4 : Rs := reduced% headS (dropS 3 after)
def after5 : Rs := reduced% headS (dropS 4 after)
def after6 : Rs := reduced% headS (dropS 5 after)
def after7 : Rs := reduced% headS (dropS 6 after)
def after8 : Rs := reduced% headS (dropS 7 after)
def after9 : Rs := reduced% headS (dropS 8 after)
theorem after_parts : after = .cons after1 (.cons after2 (.cons after3 (.cons after4 (.cons after5 (.cons after6 (.cons after7 (.cons after8 (.cons after9 .nil)))))))) := rfl

section
variable (md5 : Bool) (o : List (Val α)) (P : Val α) (u : State α)

theorem above (n : Int) (s : Env α) : arithL fm ">" (.int .u64 n) (.int .lit 0) s = .ok (.bool (decide (0 < n))) s := by
  simp [arithL, arith, unify]

/-- The variables after `total_dropped` is bound. -/
abbrev sumEnv (N : Int) : Env α := ("total_dropped", .int .u64 N) :: u.env q P md5 o

theorem run1 : eval (library fm) after1 (u.env q P md5 o) = .ok .unit (u.env q P md5 o) := by
  rcases Nat.eq_zero_or_pos u.withMedia with h | h
  · simp [rust, after1, library, metric, incBy, State.env, above, h]
  · have h' : (0 : Int) < (u.withMedia : Int) := Int.natCast_pos.mpr h
    simp [rust, after1, library, metric, incBy, State.env, above, h, h']
theorem run2 {k : Nat} (h : u.nPost + u.nMedia + u.nMd5 ≤ k) (few : k < 2 ^ 64) (X Y : Rs) :
    stmts (library fm) (.cons after2 (.cons X Y)) (u.env q P md5 o) =
      stmts (library fm) (.cons X Y) (sumEnv q md5 o P u ((u.nPost : Int) + (u.nMedia : Int) + (u.nMd5 : Int))) := by
  have fit : ∀ n : Nat, n ≤ k → (mkInt .u64 (n : Int) : Option (Val α)) = some (.int .u64 n) := by
    intro n h; unfold mkInt; rw [ite_eq_left (by simp [IntTy.lo, IntTy.hi]; omega)]
  have f1 := fit (u.nPost + u.nMedia) (by omega)
  have f2 := fit (u.nPost + u.nMedia + u.nMd5) h
  simp only [Int.natCast_add] at f1 f2
  simp [rust, after2, library, State.env, sumEnv, f1, f2]
theorem run3 (N : Int) : eval (library fm) after3 (sumEnv q md5 o P u N) = .ok .unit (sumEnv q md5 o P u N) := by
  rcases Nat.eq_zero_or_pos u.nPost with h | h
  · simp [rust, after3, library, metric, labelled, incBy, State.env, above, h]
  · have h' : (0 : Int) < (u.nPost : Int) := Int.natCast_pos.mpr h
    simp [rust, after3, library, metric, labelled, incBy, State.env, above, h, h']
theorem run4 (N : Int) : eval (library fm) after4 (sumEnv q md5 o P u N) = .ok .unit (sumEnv q md5 o P u N) := by
  rcases Nat.eq_zero_or_pos u.nMedia with h | h
  · simp [rust, after4, library, metric, labelled, incBy, State.env, above, h]
  · have h' : (0 : Int) < (u.nMedia : Int) := Int.natCast_pos.mpr h
    simp [rust, after4, library, metric, labelled, incBy, State.env, above, h, h']
theorem run5 (N : Int) : eval (library fm) after5 (sumEnv q md5 o P u N) = .ok .unit (sumEnv q md5 o P u N) := by
  rcases Nat.eq_zero_or_pos u.nMd5 with h | h
  · simp [rust, after5, library, metric, labelled, incBy, State.env, above, h]
  · have h' : (0 : Int) < (u.nMd5 : Int) := Int.natCast_pos.mpr h
    simp [rust, after5, library, metric, labelled, incBy, State.env, above, h, h']
/-- `n as f64` of a counter. `usz` must stay folded below: the set `rust` folds it, so to unfold it in the same call does not end. -/
theorem count_cast (n : Nat) : castV fm "f64" (usz n) = some (.flt (fm.ofInt n)) := by simp [castV, usz]
theorem run6 (N : Int) : eval (library fm) after6 (sumEnv q md5 o P u N) = .ok .unit (sumEnv q md5 o P u N) := by
  simp [rust, after6, library, metric, labelled, observe, State.env, count_cast]
theorem run7 (N : Int) : eval (library fm) after7 (sumEnv q md5 o P u N) = .ok .unit (sumEnv q md5 o P u N) := by
  simp [rust, after7, library, metric, labelled, observe, State.env, count_cast]

def outcome (N : Int) : String := if 0 < N then "applied" else "no_drops"
theorem run8 (N : Int) (X Y : Rs) : stmts (library fm) (.cons after8 (.cons X Y)) (sumEnv q md5 o P u N) =
    stmts (library fm) (.cons X Y) (("outcome", .str (outcome N)) :: sumEnv q md5 o P u N) := by
  by_cases h : 0 < N <;> simp [rust, after8, library, State.env, above, outcome, h]
theorem run9 (N : Int) (w : String) : eval (library fm) after9 (("outcome", .str w) :: sumEnv q md5 o P u N) =
    .ok .unit (("outcome", .str w) :: sumEnv q md5 o P u N) := by
  simp [rust, after9, library, metric, labelled, inc, State.env]

/-- What follows the loop counts and changes no score. -/
theorem after_run {k : Nat} (h : u.Upto k) (few : k < 2 ^ 64) :
    ∃ bs, stmts (library fm) after (u.env q P md5 o) = .ok .unit (bs ++ u.env q P md5 o) := by
  refine ⟨[("outcome", .str (outcome ((u.nPost : Int) + (u.nMedia : Int) + (u.nMd5 : Int)))), ("total_dropped", .int .u64 ((u.nPost : Int) + (u.nMedia : Int) + (u.nMd5 : Int)))], ?_⟩
  rw [after_parts, seq rfl, run1, bind_ok, run2 q md5 o P u h.all few]
  generalize (u.nPost : Int) + (u.nMedia : Int) + (u.nMd5 : Int) = N
  rw [seq rfl, run3, bind_ok, seq rfl, run4, bind_ok, seq rfl, run5, bind_ok, seq rfl, run6, bind_ok, seq rfl, run7, bind_ok, run8, last rfl]
  exact run9 q md5 o P u N _
end

/-! ## 3. The switches and the loop -/

theorem main_is : main = switch.app (.cons collect (.cons sortText (zeros.app (.cons loopText after)))) := rfl

/-- No parameters: the function returns at its first statement. -/
theorem no_params (s : Val α) (X Y : Rs) : stmts (library fm) (switch.app (.cons X Y)) (start q .none s) = .ret .unit (start q .none s) := by
  simp [rust, switch, Rs.app, library, start]
/-- The switch is off. -/
theorem switched_off (s : Val α) (off : assoc "ContentDedupEnabled" t = some (.bool false)) (X Y : Rs) :
    stmts (library fm) (switch.app (.cons X Y)) (start q (.some (.struct "Params" t)) s) =
      .ret .unit (("params", .struct "Params" t) :: start q (.some (.struct "Params" t)) s) := by
  simp [rust, switch, Rs.app, library, start, off]
theorem switched_on (md5 : Bool) (s : Val α) (on : assoc "ContentDedupEnabled" t = some (.bool true)) (h5 : assoc "ContentDedupUseMd5" t = some (.bool md5)) (X Y : Rs) :
    stmts (library fm) (switch.app (.cons X Y)) (start q (.some (.struct "Params" t)) s) =
      stmts (library fm) (.cons X Y) (("use_md5", .bool md5) :: ("params", .struct "Params" t) :: start q (.some (.struct "Params" t)) s) := by
  simp [rust, switch, Rs.app, library, start, on, h5]

/-- `into_iter().enumerate()` numbers the sorted posts. -/
theorem items_are (L : List (Nat × α)) : ∀ k, (((L.map pairV).zipIdx k).map fun x => (.tup [.int .usize (x.2 : Nat), x.1] : Val α)) = items k L := by
  induction L with
  | nil => intro _; rfl
  | cons p L ih => intro k; exact congrArg (item k p.1 p.2 :: ·) (ih (k + 1))

theorem iter_run (md5 : Bool) (P : Val α) (L : List (Nat × α)) (u : State α) :
    eval (library fm) iter (u.env q P md5 (L.map pairV)) = .ok (.list (items 0 L)) (u.env q P md5 (L.map pairV)) := by
  rw [← items_are L 0]
  generalize L.map pairV = o
  simp [rust, iter, library, State.env] <;> rfl

theorem loop_eval (md5 : Bool) (P : Val α) (L : List (Nat × α)) (u : State α) :
    eval (library fm) loopText (u.env q P md5 (L.map pairV)) = forLoop (once fm) (items 0 L) (u.env q P md5 (L.map pairV)) := by
  rw [loop_parts, eval, iter_run, bind_ok] <;> rfl

theorem sort_seq (s : Env α) : stmts (library fm) (.cons sortText (zeros.app (.cons loopText after))) s =
    (eval (library fm) sortText s).bind fun _ s => stmts (library fm) (zeros.app (.cons loopText after)) s := seq rfl s
theorem loop_seq (s : Env α) : stmts (library fm) (.cons loopText after) s =
    (eval (library fm) loopText s).bind fun _ s => stmts (library fm) after s := seq rfl s

/-- With the switch on, the function is the loop over the ranked posts, and the metrics. -/
theorem up_to_loop (F : fm.finite = Arith.fin) (T : Machine.Totals fm) (md5 : Bool) (l : List (Option α)) (on : assoc "ContentDedupEnabled" t = some (.bool true))
    (h5 : assoc "ContentDedupUseMd5" t = some (.bool md5)) :
    stmts (library fm) main (start q (.some (.struct "Params" t)) (ReplyPathProof.slotsV l)) =
      (forLoop (once fm) (items 0 (ranked l)) (({ scores := l } : State α).env q (.struct "Params" t) md5 ((ranked l).map pairV))).bind
        fun _ s => stmts (library fm) after s := by
  rw [main_is, switched_on q t md5 _ on h5, collected q F md5 l, sort_seq, sorted_run q T md5 l, bind_ok, zeroed, loop_seq, loop_eval]

/-! ## 4. The whole function -/

theorem ranked_length (l : List (Option α)) : (ranked l).length ≤ l.length := by
  rw [(ranked_perm l).length_eq]
  unfold present
  exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_zipIdx)
theorem ranked_mem {l : List (Option α)} {p : Nat × α} (h : p ∈ ranked l) : l[p.1]? = some (some p.2) ∧ Arith.fin p.2 = true :=
  (mem_present l p.1 p.2).mp ((ranked_perm l).mem_iff.mp h)
theorem ranked_lt {l : List (Option α)} {p : Nat × α} (h : p ∈ ranked l) : p.1 < l.length := by
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp (ranked_mem h).1
  exact lt

theorem upto_zero (l : List (Option α)) : ({ scores := l } : State α).Upto 0 := ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩

/-- At the end of the body only the arguments are left. -/
theorem pop_start (bs : Env α) (p s s' : Val α) : popTo (start q p s).length (bs ++ start q p s') = start q p s' := popTo_append bs (start q p s')

section
variable {n : String} {fs : List (String × Val α)} {vs : List (Val α)} {cs : List (RankCand α)} (F : fm.finite = Arith.fin) (T : Machine.Totals fm)
  (hq : assoc "candidates" fs = some (.list vs)) (M : Posts vs cs) (md5 : Bool) (l : List (Option α)) (on : assoc "ContentDedupEnabled" t = some (.bool true))
  (h5 : assoc "ContentDedupUseMd5" t = some (.bool md5)) (few : l.length < 2 ^ 64)
include F T hq M on h5 few

theorem on_run (inside : ∀ p ∈ ranked l, p.1 < cs.length) :
    eval (library fm) (.blk main) (start (.struct n fs) (.some (.struct "Params" t)) (ReplyPathProof.slotsV l)) =
      .ok .unit (start (.struct n fs) (.some (.struct "Params" t)) (ReplyPathProof.slotsV (passes md5 cs 0 { scores := l } (ranked l)).scores)) := by
  have len := ranked_length l
  obtain ⟨r1, r2, -⟩ := loop_run fm (n := n) hq (.struct "Params" t) md5 ((ranked l).map pairV) M (ranked l) { scores := l } 0 0 (upto_zero l) (by omega)
    (fun p m => ⟨inside p m, ranked_lt m⟩)
  obtain ⟨bs, a⟩ := after_run (fm := fm) (.struct n fs) md5 ((ranked l).map pairV) (.struct "Params" t) _ r2 (by omega)
  rw [eval, up_to_loop (.struct n fs) t F T md5 l on h5, r1, bind_ok, a]
  generalize passes md5 cs 0 { scores := l } (ranked l) = u
  have split : bs ++ u.env (.struct n fs) (.struct "Params" t) md5 ((ranked l).map pairV) =
      (bs ++ (u.env (.struct n fs) (.struct "Params" t) md5 ((ranked l).map pairV)).take 12) ++ start (.struct n fs) (.some (.struct "Params" t)) (ReplyPathProof.slotsV u.scores) := by
    rw [List.append_assoc] <;> rfl
  rw [split]
  exact congrArg (Res.ok Val.unit) (pop_start _ _ _ _ _)

/-- A score without a post stops the function, if it is finite. -/
theorem out_run (bad : ∃ p ∈ ranked l, cs.length ≤ p.1) :
    eval (library fm) (.blk main) (start (.struct n fs) (.some (.struct "Params" t)) (ReplyPathProof.slotsV l)) = .panic := by
  have len := ranked_length l
  have r := loop_out fm (n := n) hq (.struct "Params" t) md5 ((ranked l).map pairV) M (ranked l) { scores := l } 0 0 (upto_zero l) (by omega) (fun p m => ranked_lt m) bad
  rw [eval, up_to_loop (.struct n fs) t F T md5 l on h5, r, bind_panic] <;> rfl
end

/-! The calls. -/

/-- **No parameters: nothing changes.** The request and the scores may be anything. -/
theorem apply_none {n : String} {fs : List (String × Val α)} (s : Val α) : applyFn fm [.struct n fs, .none, s] = .ok (.unit, [none, none, some s]) := by
  refine apply_end (.inl rfl) (.inr ?_)
  rw [eval, main_is, no_params]
  exact congrArg (Res.ret Val.unit) (popTo_self _)
/-- **The switch is off: nothing changes.** -/
theorem apply_off {n : String} {fs : List (String × Val α)} (s : Val α) (off : assoc "ContentDedupEnabled" t = some (.bool false)) :
    applyFn fm [.struct n fs, .some (.struct "Params" t), s] = .ok (.unit, [none, none, some s]) := by
  refine apply_end (.inr ⟨t, rfl⟩) (.inr ?_)
  rw [eval, main_is, switched_off _ t s off]
  exact congrArg (Res.ret Val.unit) (popTo_cons _ _)

variable {Q : Val α} {cs : List (RankCand α)} (F : fm.finite = Arith.fin) (T : Machine.Totals fm) (M : Message Q cs) (md5 : Bool) (l : List (Option α))
  (on : assoc "ContentDedupEnabled" t = some (.bool true)) (h5 : assoc "ContentDedupUseMd5" t = some (.bool md5)) (few : l.length < 2 ^ 64)
include F T M on h5 few

theorem apply_on (inside : ∀ p ∈ ranked l, p.1 < cs.length) : applyFn fm [Q, .some (.struct "Params" t), ReplyPathProof.slotsV l] =
    .ok (.unit, [none, none, some (ReplyPathProof.slotsV (passes md5 cs 0 { scores := l } (ranked l)).scores)]) := by
  obtain ⟨n, fs, vs, cs, field, posts⟩ := M
  exact apply_end (.inr ⟨t, rfl⟩) (.inl (on_run t F T field posts md5 l on h5 few inside))
theorem apply_out (bad : ∃ p ∈ ranked l, cs.length ≤ p.1) : applyFn fm [Q, .some (.struct "Params" t), ReplyPathProof.slotsV l] = .panic := by
  obtain ⟨n, fs, vs, cs, field, posts⟩ := M
  exact apply_panic (.inr ⟨t, rfl⟩) (out_run t F T field posts md5 l on h5 few bad)

end ContentProof
