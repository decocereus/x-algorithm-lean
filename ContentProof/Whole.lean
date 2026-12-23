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

/-- What follows the loop counts and changes no score. -/
theorem after_run (md5 : Bool) (o : List (Val α)) (P : Val α) (u : State α) {k : Nat} (h : u.Upto k) (few : k < 2 ^ 64) :
    ∃ bs, stmts (library fm) after (u.env q P md5 o) = .ok .unit (bs ++ u.env q P md5 o) := by
  have fit : ∀ n : Nat, n ≤ k → (mkInt .u64 (n : Int) : Option (Val α)) = some (.int .u64 n) := by
    intro n h; unfold mkInt; rw [ite_eq_left (by simp [IntTy.lo, IntTy.hi]; omega)]
  have f1 := fit (u.nPost + u.nMedia) (by have := h.all; omega)
  have f2 := fit (u.nPost + u.nMedia + u.nMd5) h.all
  simp only [Int.natCast_add] at f1 f2
  refine ⟨[("outcome", _), ("total_dropped", _)], ?_⟩
  simp [rust, after, library, State.env, f1, f2, labelled, incBy, observe, inc]
  trace_state
  sorry

end ContentProof
