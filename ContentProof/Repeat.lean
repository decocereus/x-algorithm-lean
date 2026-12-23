import ContentProof.Tests

/-! What a pass does with a repeated post: it clears the score, counts, and goes on with the next one. -/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]


/-- The state after a repeated post in place `r` with index `i`. `b` and `b'` are the first two tests. -/
def State.clear (t : State α) (b b' : Bool) (r i : Nat) : State α := { t with
  scores := t.scores.set i none
  nPost := t.nPost + if b then 1 else 0
  nMedia := t.nMedia + if !b && b' then 1 else 0
  nMd5 := t.nMd5 + if b || b' then 0 else 1
  top50 := t.top50 + if r < 50 then 1 else 0
  top150 := t.top150 + if r < 150 then 1 else 0 }

/-- Every counter can still go up. -/
structure State.Room (t : State α) : Prop where
  post : t.nPost + 1 < 2 ^ 64
  media : t.nMedia + 1 < 2 ^ 64
  md5 : t.nMd5 + 1 < 2 ^ 64
  top50 : t.top50 + 1 < 2 ^ 64
  top150 : t.top150 + 1 < 2 ^ 64

variable (fm : FloatModel α) (q P : Val α) (md5 : Bool) (o : List (Val α)) (t : State α) (v pv : Val α) (c : RankCand α) (r i : Nat)

/-- The variables of a pass after the tests. -/
abbrev testEnv (b b' b'' : Bool) : Env α := ("md5_hit", .bool b'') :: ("media_hit", .bool b') :: ("post_hit", .bool b) :: rowEnv v pv c r i (t.env q P md5 o)

theorem fresh_run : eval (library fm) drop (testEnv q P md5 o t v pv c r i false false false) = .ok .unit (testEnv q P md5 o t v pv c r i false false false) := by
  simp [rust, drop, library]

theorem less (r : Nat) (k : Int) (s : Env α) : arithL fm "<" (usz r) (.int .lit k) s = .ok (.bool (decide ((r : Int) < k))) s := by
  simp [usz, arithL, arith, unify]
theorem up (n : Nat) (h : n + 1 < 2 ^ 64) (s : Env α) : arithL fm "+" (usz n) (.int .lit 1) s = .ok (usz (n + 1)) s := by
  have f := count_fits (α := α) n .usize (.inr rfl) h
  simp [usz, arithL, arith, unify, f, orPanic]

def dropCond : Rs := reduced% match drop with | .ite c _ _ => c | _ => .nil
def dropSs : Rs := reduced% match drop with | .ite _ (.blk ss) _ => ss | _ => .nil
def drop1 : Rs := reduced% headS dropSs
def drop2 : Rs := reduced% headS (dropS 1 dropSs)
def drop3 : Rs := reduced% headS (dropS 2 dropSs)
def drop4 : Rs := reduced% headS (dropS 3 dropSs)
theorem drop_parts : drop = .ite dropCond (.blk (.cons drop1 (.cons drop2 (.cons drop3 (.cons drop4 (.cons (.semi .cont) .nil)))))) (.tup .nil) := rfl

variable (b b' b'' : Bool)

theorem cond_run : eval (library fm) dropCond (testEnv q P md5 o t v pv c r i b b' b'') = .ok (.bool (b || b' || b'')) (testEnv q P md5 o t v pv c r i b b' b'') := by
  cases b <;> cases b' <;> simp [rust, dropCond, library]

/-- Rust would stop at an index out of range. The index is in range, because it was read from this slice. -/
theorem cleared_run (lt : i < t.scores.length) : eval (library fm) drop1 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with scores := t.scores.set i none } v pv c r i b b' b'') := by
  simp [rust, drop1, library, rowEnv, State.env, ReplyPathProof.slotsV, lt]

theorem count_run (h : t.Room) : eval (library fm) drop2 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with nPost := t.nPost + if b then 1 else 0, nMedia := t.nMedia + if !b && b' then 1 else 0, nMd5 := t.nMd5 + if b || b' then 0 else 1 }
      v pv c r i b b' b'') := by
  have f1 := count_fits (α := α) t.nPost .u64 (.inl rfl) h.post
  have f2 := count_fits (α := α) t.nMedia .u64 (.inl rfl) h.media
  have f3 := count_fits (α := α) t.nMd5 .u64 (.inl rfl) h.md5
  cases b <;> cases b' <;> simp [rust, drop2, library, rowEnv, State.env, f1, f2, f3]

theorem top50_run (h : t.top50 + 1 < 2 ^ 64) : eval (library fm) drop3 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with top50 := t.top50 + if r < 50 then 1 else 0 } v pv c r i b b' b'') := by
  have f := up fm t.top50 h
  by_cases h50 : r < 50
  · have : (r : Int) < 50 := by omega
    simp [rust, drop3, library, rowEnv, State.env, h50, this, less, f]
  · have : ¬(r : Int) < 50 := by omega
    simp [rust, drop3, library, rowEnv, State.env, h50, this, less]

theorem top150_run (h : t.top150 + 1 < 2 ^ 64) : eval (library fm) drop4 (testEnv q P md5 o t v pv c r i b b' b'') =
    .ok .unit (testEnv q P md5 o { t with top150 := t.top150 + if r < 150 then 1 else 0 } v pv c r i b b' b'') := by
  have f := up fm t.top150 h
  by_cases h50 : r < 150
  · have : (r : Int) < 150 := by omega
    simp [rust, drop4, library, rowEnv, State.env, h50, this, less, f]
  · have : ¬(r : Int) < 150 := by omega
    simp [rust, drop4, library, rowEnv, State.env, h50, this, less]

theorem repeat_run (h : t.Room) (lt : i < t.scores.length) (some' : (b || b' || b'') = true) :
    eval (library fm) drop (testEnv q P md5 o t v pv c r i b b' b'') = .cont (testEnv q P md5 o (t.clear b b' r i) v pv c r i b b' b'') := by
  have len : ∀ t : State α, (testEnv q P md5 o t v pv c r i b b' b'').length = 27 := fun _ => rfl
  rw [drop_parts, eval]
  rw [cond_run, some']
  simp only [bind_ok, asBool, ite_true, eval]
  rw [seq rfl, cleared_run fm q P md5 o t v pv c r i b b' b'' lt, bind_ok, seq rfl, count_run, bind_ok, seq rfl, top50_run, bind_ok, seq rfl, top150_run, bind_ok]
  · simp only [stmts, eval, bind_cont, Res.pop, len, popTo]; rfl
  · exact h.top150
  · exact h.top50
  · exact ⟨h.post, h.media, h.md5, h.top50, h.top150⟩

end ContentProof
