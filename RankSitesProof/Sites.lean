import ReplyPathProof.Semantics

/-!
Every place in a parsed Rust text where a function is called by name, in the order in which the text would evaluate them, and what stands around it.

`sites` is a function on syntax trees. It knows nothing about the ranker. It goes into every part that can hold a call: a value that is thrown away, an
argument, a branch, a closure, a `return`, the arguments of a log macro. It does not say that a call runs. `Log.lean` compares it with a run.

`words` collects every name in a tree, also in types and patterns. If a name occurs as often in `words` as in `sites`, it is used nowhere else: it is not
passed on as a value, given a second name, or used as a method.
-/
namespace RankSitesProof
open Bridge (Rs)
set_option autoImplicit false

/-! ## 1. Places -/

/-- What stands between a call and the text around it. -/
inductive Frame
  /-- The first or the second branch of an `if`. The `else` of a `let` counts as a second branch. -/
  | yes
  | no
  /-- The right side of `&&` or `||`. -/
  | right
  /-- The guard or the body of a `match` arm. -/
  | guard
  | arm
  /-- The body of a `for`. -/
  | loop
  /-- The body of a closure that is not the one of a blocking task. -/
  | closure
  /-- The body of the closure in `tokio::task::spawn_blocking(move || ..)`. -/
  | task
  /-- An argument of a log macro or `format!`. Rust evaluates it if the line is written. `ReplyPathProof.eval` never does. -/
  | shown
  /-- The body of an item inside the text. -/
  | item
  deriving DecidableEq, Repr

/-- A call by name, and the frames around it from the outside in. -/
structure Site where
  within : List Frame
  name : String
  deriving DecidableEq, Repr

def Site.under (f : Frame) (x : Site) : Site := ⟨f :: x.within, x.name⟩

/-- **All calls by name in a tree**, in the order of evaluation: arguments before the call, the right side of an assignment before its left side.

`g(..)` is one if `g` is a function. A constructor such as `Some(..)` and a method such as `x.get(..)` are not, but their arguments are searched. The
parser writes `move || b` as a call of `move`. As the argument of `spawn_blocking` that is the task, and the word `move` is left out. -/
def sites : Rs → List Site
  | .cons a b => sites a ++ sites b
  | .bin _ a b => sites a ++ sites b
  | .and a b => sites a ++ (sites b).map (Site.under .right)
  | .or a b => sites a ++ (sites b).map (Site.under .right)
  | .not a => sites a
  | .neg a => sites a
  | .addr a => sites a
  | .addrMut a => sites a
  | .deref a => sites a
  | .field a _ => sites a
  | .index a b => sites a ++ sites b
  | .call f as => match f with
    | .var g =>
      if g = "task::spawn_blocking" then ⟨[], g⟩ :: (match as with
        | .cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil => (sites b).map (Site.under .task)
        | as => sites as)
      else if g = "impl Drop" then (sites as).map (Site.under .shown) ++ [⟨[], g⟩]
      else if ReplyPathProof.logs.contains g then (sites as).map (Site.under .shown) ++ [⟨[], g⟩]
      else if g = "format!" then (sites as).map (Site.under .shown) ++ [⟨[], g⟩]
      else sites as ++ [⟨[], g⟩]
    | .path _ => sites as
    | f => sites f ++ sites as
  | .mcall r _ ts as => sites r ++ (sites ts ++ sites as)
  | .clos _ b => (sites b).map (Site.under .closure)
  | .cast a _ => sites a
  | .tryE a => sites a
  | .ite c t e => sites c ++ ((sites t).map (Site.under .yes) ++ (sites e).map (Site.under .no))
  | .letc _ e => sites e
  | .mtch e as => sites e ++ sites as
  | .arm _ g b => (sites g).map (Site.under .guard) ++ (sites b).map (Site.under .arm)
  | .blk ss => sites ss
  | .semi e => sites e
  | .letS _ _ i e => sites i ++ (sites e).map (Site.under .no)
  | .forE _ i b => sites i ++ (sites b).map (Site.under .loop)
  | .ret e => sites e
  | .assign a b => sites b ++ sites a
  | .opAssign _ a b => sites b ++ sites a
  | .struct _ fs b => sites fs ++ sites b
  | .init _ e => sites e
  | .range a b => sites a ++ sites b
  | .tup es => sites es
  | .arr es => sites es
  | .rep a b => sites a ++ sites b
  | .fn _ _ _ b => (sites b).map (Site.under .item)
  | .const _ _ e => (sites e).map (Site.under .item)
  | .feature _ _ e => (sites e).map (Site.under .item)
  -- Leaves, and what stands only in patterns and types.
  | .nil | .int _ _ | .flt _ _ | .str _ | .bool _ | .var _ | .path _ | .brk | .cont | .wild | .bindMut _ | .alt _ _ | .ty _ _ | .param _ _
  | .structDecl _ _ => []

def siteNames (e : Rs) : List String := (sites e).map Site.name

/-- The body of a function. -/
def bodyOf : Rs → Rs
  | .fn _ _ _ b => b
  | _ => .nil

/-! ## 2. Names -/

/-- **Every name in a tree**, wherever it stands: variables, functions, constructors, constants, fields, methods, binders and types. Only the text of a
string is left out. Every constructor is listed, so none is left out by a last case. -/
def words : Rs → List String
  | .var x | .path x | .bindMut x => [x]
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .clos a b | .cast a b | .letc a b | .mtch a b | .assign a b
  | .opAssign _ a b | .range a b | .rep a b | .alt a b | .param a b => words a ++ words b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .tryE a | .blk a | .semi a | .ret a | .tup a | .arr a => words a
  | .field a f => words a ++ [f]
  | .mcall r m ts as => words r ++ m :: (words ts ++ words as)
  | .ite a b c | .arm a b c | .forE a b c => words a ++ (words b ++ words c)
  | .letS a b c d => words a ++ (words b ++ (words c ++ words d))
  | .struct n a b | .const n a b | .feature n a b => n :: (words a ++ words b)
  | .init n a | .ty n a | .structDecl n a => n :: words a
  | .fn n a b c => n :: (words a ++ (words b ++ words c))
  | .nil | .int _ _ | .flt _ _ | .str _ | .bool _ | .brk | .cont | .wild => []

/-- `g` is used in `e` only to call it. -/
def OnlyCalled (e : Rs) (g : String) : Prop := (words e).count g = (siteNames e).count g
instance (e : Rs) (g : String) : Decidable (OnlyCalled e g) := inferInstanceAs (Decidable ((words e).count g = (siteNames e).count g))

/-! ## 3. The stages of the ranker -/

/-- The five stages that the target `ranker-1` names. -/
def stages : List String := ["value_model::compute", "negativity_demotion::apply", "content_dedup::apply", "critic::apply", "dpp_model::rank_with_memo"]

/-- The stages that a text calls directly inside the frames `w`, in the order of the text. -/
def stagesAt (w : List Frame) (e : Rs) : List String :=
  ((sites e).filter fun x => decide (x.within = w) && stages.contains x.name).map Site.name
/-- How many calls of a stage a text has anywhere. -/
def stageCount (e : Rs) : Nat := (sites e).countP fun x => stages.contains x.name

end RankSitesProof
