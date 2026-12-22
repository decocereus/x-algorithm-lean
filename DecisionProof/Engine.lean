import DecisionProof.Source
import DecisionProof.Semantics
import TimelineProof.Rules
import Visibility

/-!
# The rule engine, linked

`program W n` links the parsed functions of the engine with each other. `n` bounds the depth of calls,
because `evaluate` and `group` call each other. A run that needs more depth is stuck.

`World` is everything that is not parsed. Its fields are arbitrary functions, and the theorems say what
they need of them. They are the guard compiler with the bit facts it reads, what each condition reads,
and the checks and names of start-up.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit)
open Visibility (Hydrators)

/-- `RuleGuard::compile`: the mask, the expected bits, and the guard. `tweet` and `author` are its two
label fields, which only `rejects_labels` reads. -/
structure Compiled where
  mask : BitVec 64
  expected : BitVec 64
  requirements : Hydrators
  tweet : Val
  author : Val
  kind : Val
  exact : Bool

structure World where
  /-- `rule::validate`: the error, if any. -/
  invalid : List Val → Option Val
  /-- `Rule::is_user_only`. -/
  userOnly : Val → Bool
  /-- `interned_name`: from the table, an ID and an action to a name and a new table. `none` is a panic. -/
  intern : List Val → Val → Val → Option (String × List Val)
  /-- `RuleGuard::compile`. -/
  compile : Val → Compiled
  /-- `RuleGuard::rejects_labels`: guard, author, optional post. -/
  rejects : Val → Val → Val → Bool
  /-- `candidate_facts`: viewer ID, author, edges, optional post, placement, mask of used facts. -/
  facts : Val → Val → Val → Val → Val → BitVec 64 → BitVec 64
  /-- `UserLeaf::requirements` and `PostLeaf::requirements`. -/
  userReads : Val → Hydrators
  postReads : Val → Hydrators
  /-- `UserLeaf::holds` and `PostLeaf::holds`: leaf, context. -/
  userHolds : Val → Val → Bool
  postHolds : Val → Val → Bool
  /-- `Viewer::user_id`. -/
  viewerId : Val → Option Nat

/-- A `u64`, and a `Hydrators`, which wraps one. -/
abbrev word (b : BitVec 64) : Val := .nat b.toNat
abbrev hyd (h : Hydrators) : Val := .ctor "Hydrators" [word h]

def Compiled.guard (k : Compiled) : Val := .struct "RuleGuard" [("requirements", hyd k.requirements),
  ("required_tweet_label", k.tweet), ("required_author_label", k.author), ("kind", k.kind),
  ("exact", .bool k.exact)]
def Compiled.masks (k : Compiled) : Val := .tup [word k.mask, word k.expected]

/-- The functions that are not parsed. -/
def outside (W : World) : List (String × Fn) :=
  [("rule::validate", pureFn fun
      | [.list rs] => some (match W.invalid rs with | some e => .ctor "Err" [e] | none => .ctor "Ok" [unit])
      | _ => none),
   ("Rule::is_user_only", pureFn fun | [r] => some (.bool (W.userOnly r)) | _ => none),
   ("interned_name", { muts := [0], run := fun
      | [.list t, i, a] => match W.intern t i a with | some (n, t) => .ok (.str n) [.list t] | none => .panic
      | _ => .stuck }),
   ("RuleGuard::compile", pureFn fun
      | [r] => some (.tup [(W.compile r).masks, (W.compile r).guard]) | _ => none),
   ("RuleGuard::rejects_labels", pureFn fun | [g, a, p] => some (.bool (W.rejects g a p)) | _ => none),
   ("compiled::candidate_facts", pureFn fun
      | [v, a, e, p, l, .nat u] => some (word (W.facts v a e p l (.ofNat 64 u))) | _ => none),
   ("UserLeaf::requirements", pureFn fun | [l] => some (hyd (W.userReads l)) | _ => none),
   ("PostLeaf::requirements", pureFn fun | [l] => some (hyd (W.postReads l)) | _ => none),
   ("UserLeaf::holds", pureFn fun | [l, c] => some (.bool (W.userHolds l c)) | _ => none),
   ("PostLeaf::holds", pureFn fun | [l, c] => some (.bool (W.postHolds l c)) | _ => none),
   ("Viewer::user_id", pureFn fun | [v] => some (optVal ((W.viewerId v).map .nat)) | _ => none)]

/-- `#[derive(Default)]`, from the declarations. -/
def decls : List (String × Rs) :=
  [("Folded", Src.foldedDecl), ("Decision", Src.decisionDecl), ("Defaults", Src.defaultsDecl)]
def defaultFns : List (String × Fn) :=
  [("Folded::default", pureFn fun | [] => derived decls 4 (.ty "Folded" .nil) | _ => none)]

/-- The parsed functions: the name in calls, the type of the `impl` block, the text. -/
def table : List (String × String × Rs) :=
  [("fold_from", "", Src.foldFrom), ("finish", "", Src.finish),
   ("Decision::filled", "Decision", Src.filled), ("Decision::step", "Decision", Src.decisionStep),
   ("Decision::finish", "Decision", Src.decisionFinish),
   ("PostPolicy::fold_post", "PostPolicy", Src.foldPost), ("PostPolicy::gated", "PostPolicy", Src.postGated),
   ("Policy::evaluate_with_request_facts", "Policy", Src.evaluateWithRequestFacts),
   ("Policy::new", "Policy", Src.policyNew), ("Policy::user", "Policy", Src.policyUser),
   ("Policy::gated", "Policy", Src.policyGated),
   ("named_policy", "", Src.namedPolicy), ("named", "", Src.named), ("named_rows", "", Src.namedRows),
   ("ActionKind::severity", "ActionKind", Src.severity),
   ("ActionKind::suppressed_by", "ActionKind", Src.suppressedBy),
   ("ActionKind::admits_defaults", "ActionKind", Src.admitsDefaults),
   ("ActionKind::bucket", "ActionKind", Src.bucket),
   ("Defaults::admit", "Defaults", Src.admit), ("Defaults::relied_on_by", "Defaults", Src.reliedOnBy),
   ("evaluate", "", Src.evaluate), ("group", "", Src.group), ("observed::evaluate_rule", "", Src.evaluateRule),
   ("truth_of", "", Src.truthOf), ("Predicate::requirements", "Predicate", Src.predicateRequirements),
   ("Audience::condition", "Audience", Src.condition),
   ("UserLeaf::leaf", "UserLeaf", Src.userLeafLeaf), ("RuleCond::leaf", "RuleCond", Src.condLeaf),
   ("DropAs::reason", "DropAs", Src.reason),
   ("ActionSpec::requirements", "ActionSpec", Src.actionRequirements),
   ("ActionSpec::complete", "ActionSpec", Src.complete), ("ActionSpec::kind", "ActionSpec", Src.actionKind),
   ("Truth::resolves_true", "Truth", Src.resolvesTrue), ("Truth::and", "Truth", Src.truthAnd),
   ("Truth::or", "Truth", Src.truthOr), ("Truth::not", "Truth", Src.truthNot),
   ("RuleContext::for_post", "RuleContext", Src.forPost),
   ("RuleContext::for_post_author", "RuleContext", Src.forPostAuthor),
   ("RuleContext::narrow", "RuleContext", Src.narrow), ("RuleContext::failed", "RuleContext", Src.ctxFailed),
   ("RuleContext::viewer_id", "RuleContext", Src.viewerId),
   ("RuleContext::placement", "RuleContext", Src.placement),
   ("RuleContext::author_raw", "RuleContext", Src.authorRaw),
   ("RuleContext::post_raw", "RuleContext", Src.postRaw), ("RuleContext::edges_raw", "RuleContext", Src.edgesRaw),
   ("Hydrators::empty", "Hydrators", Src.hydratorsEmpty), ("Hydrators::union", "Hydrators", Src.hydratorsUnion),
   ("Hydrators::intersection", "Hydrators", Src.hydratorsIntersection),
   ("Hydrators::is_empty", "Hydrators", Src.hydratorsIsEmpty),
   ("Hydrators::must_have", "Hydrators", Src.mustHave),
   ("Hydrators::has_must_have", "Hydrators", Src.hasMustHave),
   ("Withholding::kind", "Withholding", Src.withholdingKind), ("Notice::kind", "Notice", Src.noticeKind),
   ("LimitedEngagement::new", "LimitedEngagement", Src.limitedNew)]

/-- `enum`s that the engine names. -/
def enumNames : List String :=
  ["ActionKind", "Bucket", "Truth", "RuleCond", "Predicate", "UserLeaf", "PostLeaf", "Audience", "ActionSpec",
   "DropAs", "DropReason", "NsfwViewerDropReason", "FilteredReason", "SafetyResultReason", "Action",
   "Contribution", "Withholding", "Notice", "Verdict", "Evaluation"]

/-- The two conditions that `Audience::condition` names, from their text. `MUST_HAVE` is the set of
`Visibility.lean`. `MustHave.lean` proves that its text computes the same. -/
def baseConsts : List (String × Val) := [("MUST_HAVE", hyd Visibility.MUST_HAVE)]
/-- `use super::leaves::{..}` in `rule.rs`. `leaves` re-exports the variants of `UserLeaf`. No other
embedded text names a variant without its enum. -/
def importedLeaves : List (String × String) :=
  [("ViewerIsAuthor", "UserLeaf::ViewerIsAuthor"), ("ViewerFollowsAuthor", "UserLeaf::ViewerFollowsAuthor")]
def baseCtx : Ctx where
  enums := enumNames
  imported := importedLeaves
  fns := fun p => if p = "UserLeaf::leaf" then
    some (fnOf { self := "UserLeaf", enums := enumNames } Src.userLeafLeaf) else none
def audienceConsts : List (String × Val) :=
  match constOf baseCtx Src.nonAuthors, constOf baseCtx Src.nonFollowers with
  | some a, some b => [("NON_AUTHORS", a), ("NON_FOLLOWERS", b)]
  | _, _ => []

/-- The context of a body in an `impl` block of `self`. -/
def ctxOf (fns : String → Option Fn) (self : String) : Ctx where
  self := self
  fns := fns
  consts := audienceConsts ++ baseConsts
  enums := enumNames
  imported := importedLeaves

def program (W : World) : Nat → String → Option Fn
  | 0 => fun _ => none
  | n+1 => fun g => match assoc g table with
    | some (self, f) => some (fnOf (ctxOf (program W n) self) f)
    | none => match assoc g (outside W) with
      | some f => some f
      | none => assoc g defaultFns

/-- Call a function of the program. -/
def call (W : World) (n : Nat) (g : String) (vs : List Val) : Out :=
  match program W n g with
  | some f => f.run vs
  | none => .stuck

/-! ### `mutating` is complete -/

/-- `m` of `T::m`, or the whole name. -/
def method (g : String) : String :=
  match g.toList.dropWhile (· != ':') with
  | ':' :: ':' :: m => String.ofList m
  | _ => g

theorem assoc_mem {α} {k : String} {v : α} : {l : List (String × α)} → assoc k l = some v → (k, v) ∈ l
  | (x, u) :: t, h => by
    simp only [assoc] at h
    split at h
    · next e => cases h; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (assoc_mem h)

/-- `mutating` names every function of the program that writes, so `pure` misses none. -/
theorem muts_complete {W : World} {n : Nat} {g : String} {f : Fn} (h : program W n g = some f)
    (m : f.muts ≠ []) : method g ∈ mutating := by
  have key : ∀ e ∈ table, (fnOf {} e.2.2).muts ≠ [] → method e.1 ∈ mutating := by decide +kernel
  have same : ∀ (G : Ctx) (r : Rs), (fnOf G r).muts = (fnOf {} r).muts := by
    intro G r; cases r <;> rfl
  cases n with
  | zero => cases h
  | succ n =>
    simp only [program] at h
    split at h
    · next s r e =>
      cases h
      exact key _ (assoc_mem e) (by rw [same] at m; exact m)
    · split at h
      · next e =>
        cases h
        have := assoc_mem e
        simp only [outside, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
        rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
          ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | exact absurd rfl m | decide +kernel
      · have := assoc_mem h
        simp only [defaultFns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
        rcases this with ⟨-, rfl⟩; exact absurd rfl m

end DecisionProof
