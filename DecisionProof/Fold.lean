import DecisionProof.Step

/-!
# The loop of `fold_from`: definitions

The body is run in two parts. The first is the guard, the second the truth value and the step.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit)
open Visibility (Hydrators Truth)
set_option autoImplicit false

simproc pure_lit (pure _) := groundStep
attribute [de] pure_lit

/-- The statements of the loop. -/
def foldBody : Rs := match Src.foldFrom with
  | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons (.forE _ _ (.blk b)) _))))))) => b
  | _ => .nil
/-- The first `n` statements, then `T`. -/
def graft : Nat → Rs → Rs → Rs
  | 0, _, T => T
  | n+1, .cons s t, T => .cons s (graft n t T)
  | _, _, _ => .nil
def after : Nat → Rs → Rs
  | 0, t => t
  | n+1, .cons _ t => after n t
  | _, _ => .nil
theorem fold_split : foldBody = graft 6 foldBody (after 6 foldBody) := rfl

abbrev foldedVal (media term : Option Val) (w m e : Hydrators) : Val :=
  .struct "Folded" [("decision", decisionVal media w m e), ("terminal", optVal term)]
abbrev policyVal (rows masks : List Val) (used : BitVec 64) (h : Hydrators) : Val := .struct "Policy"
  [("rules", .list rows), ("hot_masks", .list masks), ("used_facts", word used), ("has_experiments", .bool false),
   ("hydrators", hyd h)]
abbrev rowVal (nm : String) (rule : Val) (k : Compiled) : Val :=
  .tup [.tup [.str nm, rule, .ctor "None" []], k.guard]

/-- The variables of `fold_from` when the loop starts. -/
abbrev foldEnv (q : Req) (b : Bool) (f : Hydrators) (pol : Val) (facts : BitVec 64) (fv : Val) : Env :=
  [("post", q.postOpt b), ("author", q.authorVal), ("no_experiments", .bool true),
   ("no_failures", .bool (decide (f = 0))), ("failed", hyd f), ("folded", fv), ("facts", word facts),
   ("context", q.ctx b f), ("policy", pol)]
/-- The variables that a round adds, once a rule is not skipped. -/
abbrev roundEnv (i : Nat) (k : Compiled) (nm : String) (rule : Val) (f : Hydrators) : Env :=
  [("inputs_ok", .bool (decide (f = 0) || decide (f &&& k.requirements = 0))), ("rule", rule), ("by", .str nm),
   ("guard", k.guard), ("wired", .tup [.str nm, rule, .ctor "None" []]), ("expected", word k.expected),
   ("mask", word k.mask), ("index", .nat i)]

/-- The guard says that the rule cannot hold: a fact differs from what the rule needs, or a label is
missing. -/
def Compiled.blocks (W : World) (k : Compiled) (q : Req) (b : Bool) (facts : BitVec 64) : Bool :=
  !decide ((facts ^^^ k.expected) &&& k.mask = 0) || W.rejects k.guard q.authorVal (q.postOpt b)
/-- The rule is skipped before it is evaluated. `sup` says that its slot is filled. -/
def skips (W : World) (k : Compiled) (q : Req) (b : Bool) (facts : BitVec 64) (f : Hydrators) (sup : Bool) : Bool :=
  if f = 0 then k.blocks W q b facts || sup else decide (f &&& k.requirements = 0) && k.blocks W q b facts

@[runs] theorem run_rejects (W : World) (n : Nat) (g a p : Val) :
    call W (n+1) "RuleGuard::rejects_labels" [g, a, p] = .ok (.bool (W.rejects g a p)) [] := rfl
end DecisionProof
