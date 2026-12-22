import ScoringInputProof.Context
import ScoringInputProof.Candidates
import ScoringInputProof.Centering
import ScoringInputProof.Bonuses

/-!
`compute_or_fallback` and `compute`, run from source.

`Host` lists everything that the parsed functions call and that this area does not
derive: the clock, a random draw for metrics, author rules, user debias, the weights,
the value scores and the reported heads. The theorems hold for every `Host`.
-/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

structure Host (α : Type) [Arith α] where
  /-- `now_ms()`, read when the request has no viewer. -/
  clock : Nat
  /-- `rand::random_bool`, which only decides whether metrics are recorded. -/
  coin : Bool
  /-- `AuthorRulesEvaluator::get(author, AuthorExplorationBonus)`. -/
  rules : Nat → α
  /-- What `debias::recenter` returns in this call. -/
  debias : Option (List (Cand α))
  /-- `weights_from_params`. -/
  weights : Fn α
  /-- `compute_value_scores`. -/
  scores : Fn α
  /-- `top_heads`. -/
  heads : Fn α

def candsV (cs : List (Cand α)) : Val α := .list (cs.map candV)

/-- A function that returns `()` and changes no argument. Metrics and logs. -/
def silent (n : Nat) : Fn α := fun _ => .ok (unit, List.replicate n none)

def fallbackFn (fm : FloatModel α) : Fn α := callFn { fm := fm } "Fallback" fallbackNew

def entryCtx (fm : FloatModel α) (H : Host α) : Ctx α where
  fm := fm
  consts := ("SCORE_METRICS_SAMPLE_RATE", constV fm sampleRate) :: features
  fns := [("Fallback::new", fallbackFn fm), ("weights_from_params", H.weights), ("scoring_context", contextFn fm H.clock),
    ("candidate_inputs", candidateFn fm), ("set_future_time_5m_centered_secs", futureFn fm),
    ("set_user_video_continuation", videoFn fm), ("set_author_exploration_bonuses", bonusFn fm H.rules),
    ("compute_value_scores", H.scores), ("rand::random_bool", fun _ => .ok (.bool H.coin, [none])),
    ("record_score_metrics", silent 2), ("debias::recenter", fun _ => .ok (optV candsV H.debias, List.replicate 4 none)),
    ("top_heads", H.heads)]

def tryFn (fm : FloatModel α) (H : Host α) : Fn α := callFn (entryCtx fm H) "Self" computeOrFallback

/-- Statement `n` of a function body. -/
def stmt (n : Nat) : Bridge.Rs → Bridge.Rs
  | .fn _ _ _ (.blk b) => go n b
  | _ => .nil
where go : Nat → Bridge.Rs → Bridge.Rs
  | 0, .cons a _ => a
  | n + 1, .cons _ t => go n t
  | _, _ => .nil

/-- The right side of a `let`. -/
def rhs : Bridge.Rs → Bridge.Rs
  | .letS _ _ i _ => i
  | _ => .nil

def isClos : Bridge.Rs → Bool
  | .clos .. => true
  | _ => false

theorem let_step (G : Ctx α) (x : String) (i t : Bridge.Rs) (s s' : Env α) (v : Val α) (hi : isClos i = false)
    (e : eval G i s = .ok v s') : stmts G (.cons (.letS (.var x) .nil i .nil) t) s = stmts G t ((x, .val v) :: s') := by
  cases i <;> first | (simp [isClos] at hi; done) | simp [stmts, e, Res.bind, bindPat]

theorem mut_step (G : Ctx α) (x : String) (i t : Bridge.Rs) (s s' : Env α) (v : Val α) (hi : isClos i = false)
    (e : eval G i s = .ok v s') : stmts G (.cons (.letS (.bindMut x) .nil i .nil) t) s = stmts G t ((x, .val v) :: s') := by
  cases i <;> first | (simp [isClos] at hi; done) | simp [stmts, e, Res.bind, bindPat]

def isLet : Bridge.Rs → Bool
  | .letS .. => true
  | _ => false

theorem seq_step (G : Ctx α) (a b t : Bridge.Rs) (s s' : Env α) (v : Val α) (ha : isLet a = false)
    (e : eval G a s = .ok v s') : stmts G (.cons a (.cons b t)) s = stmts G (.cons b t) s' := by
  cases a <;> first | (simp [isLet] at ha; done) | simp [stmts, e, Res.bind]

theorem ret_step (G : Ctx α) (a b t : Bridge.Rs) (s s' : Env α) (v : Val α) (ha : isLet a = false)
    (e : eval G a s = .ret v s') : stmts G (.cons a (.cons b t)) s = .ret v s' := by
  cases a <;> first | (simp [isLet] at ha; done) | simp [stmts, e, Res.bind]

end ScoringInputs
