import WiringProof.Source

/-!
What a constructor builds and what a getter returns.

A constructor of a pipeline is a list of `let`s and a final struct. `runBody` follows them and gives a `Built`: each
component with its type, the way it was made and what it was made from. A getter is one expression about `self`.

Two things are the same here although Rust tells them apart:

* a value and a `Box`, `Arc`, reference, clone or awaited future of it. So a `Built` says which value a component
  was made from, and not whether it is shared;
* the constructor of a component and its result. `T::new(..)` is known by its name and arguments only.

Everything else that the fragment allows gives `none`: `if`, a loop, a closure, a changed variable, a method other
than `clone`, `Vec::push` and so on. `Refused.lean` has examples.
-/
namespace WiringProof
open Bridge (Rs isUpper)

/-- A value. Sequences use `nil` and `cons`, so there is no nested induction. -/
inductive Built
  | nil
  | cons (h t : Built)
  /-- An argument of the function, with its declared type. -/
  | arg (x : String) (ty : Rs)
  /-- `T { .. }` if `how` is `{}`, the unit struct `T` if it is empty, and `T::how(..)` otherwise. -/
  | made (ty how : String) (parts : Built)
  /-- A field of a struct. -/
  | named (f : String) (v : Built)
  /-- `f(..)`, a function without a type. -/
  | call (f : String) (args : Built)
  | vec (vs : Built)
  | some (v : Built)
  | none
  | lit (e : Rs)
  /-- A constant. -/
  | const (p : String)
  /-- A field of an argument. -/
  | part (v : Built) (f : String)
  | unit
  deriving DecidableEq, Repr, Lean.ToExpr

def Built.list : Built → Option (List Built)
  | .nil => Option.some []
  | .cons h t => t.list.map (h :: ·)
  | _ => Option.none

def Built.look (f : String) : Built → Option Built
  | .cons (.named g v) r => if g = f then Option.some v else r.look f
  | _ => Option.none

/-- `(T, new)` for `T::new` or `m::T::new`, of which the parser keeps `T::new`. -/
def splitPath (p : String) : String × String := go [] p.toList
where
  go : List Char → List Char → String × String
    | acc, ':' :: ':' :: r => (String.ofList acc.reverse, String.ofList r)
    | acc, c :: r => go (c :: acc) r
    | acc, [] => ("", String.ofList acc.reverse)

/-- All letters are capitals, as Rust's lints ask of constants. -/
def isConst (s : String) : Bool := s.toList.all fun c => !c.isLower

/-- The last segment. -/
def lastOf (p : String) : String := match splitPath p with | (_, b) => b

abbrev Env := List (String × Built)

def find (x : String) : Env → Option Built
  | [] => Option.none
  | (y, v) :: r => if y = x then Option.some v else find x r

/-- One expression. -/
def eval (σ : Env) : Rs → Option Built
  | .var x => find x σ
  | .path p =>
    if p = "None" then Option.some .none
    else if isConst (lastOf p) then Option.some (.const p) else Option.some (.made (lastOf p) "" .nil)
  | .int n s => Option.some (.lit (.int n s))
  | .str s => Option.some (.lit (.str s))
  | .bool b => Option.some (.lit (.bool b))
  | .addr a => eval σ a
  | .field a f => if f = "await" then eval σ a else (eval σ a).bind fun v => match v with
    | .made _ "{}" fs => fs.look f
    | .arg .. => Option.some (.part v f)
    | _ => Option.none
  | .mcall a m .nil .nil => if m = "clone" then eval σ a else Option.none
  | .arr vs => (eval σ vs).map .vec
  | .nil => Option.some .nil
  | .cons a b => (eval σ a).bind fun v => (eval σ b).map (.cons v ·)
  | .init f a => (eval σ a).map (.named f ·)
  | .struct t fs .nil => (eval σ fs).map (.made (lastOf t) "{}" ·)
  | .call (.path p) as => if p = "Some" then (eval σ as).bind fun v => match v with
      | .cons v .nil => Option.some (.some v)
      | _ => Option.none
    else Option.none
  | .call (.var f) as => (eval σ as).bind fun vs =>
    if f = "Box::new" ∨ f = "Arc::new" ∨ f = "Arc::clone" then (match vs with
      | .cons v .nil => Option.some v
      | _ => Option.none)
    else if isUpper (splitPath f).1 then Option.some (.made (splitPath f).1 (splitPath f).2 vs)
    -- A closure or a local function would need its body.
    else if (find f σ).isNone ∧ (splitPath f).1 ≠ "" then Option.some (.call f vs)
    else Option.none
  | _ => Option.none

/-- `let x = e;` as often as there are, and then one expression. -/
def runBody (σ : Env) : Rs → Option Built
  | .cons (.letS (.var x) _ e .nil) r => (eval σ e).bind fun v => runBody ((x, v) :: σ) r
  | .cons e .nil => eval σ e
  | .nil => Option.some .unit
  | _ => Option.none

/-- The arguments, known by their names. -/
def params : Rs → Option Env
  | .nil => Option.some []
  | .cons (.param (.var x) t) r => (params r).map ((x, .arg x t) :: ·)
  | _ => Option.none

/-- `T` for `T` and for the future of an `async fn`. -/
def output : Rs → Rs
  | .ty "async" (.cons t .nil) => t
  | t => t

/-- What a constructor of `S` returns: an `S`, with its fields. -/
def construct (S : String) : Rs → Option Built
  | .fn _ ps t (.blk b) =>
    if output t = .ty "Self" .nil ∨ output t = .ty S .nil then
      (params ps).bind fun σ => (runBody σ b).bind fun v => match v with
        | .made n "{}" fs => if n = "Self" ∨ n = S then Option.some (.made S "{}" fs) else Option.none
        | _ => Option.none
    else Option.none
  | _ => Option.none

/-! ## Getters -/

/-- The function `n` in a list of functions. A name that occurs twice gives `none`. -/
def fnNamed (n : String) : Rs → Option Rs
  | .cons (.fn m ps t b) r =>
    if m = n then (match fnNamed n r with | Option.none => Option.some (.fn m ps t b) | _ => Option.none) else fnNamed n r
  | _ => Option.none

def fnNames : Rs → List String
  | .cons (.fn m _ _ _) r => m :: fnNames r
  | _ => []

/-- The defaults that `CandidatePipeline` has for the methods that a pipeline may leave out. -/
def defaults : Rs := .cons Src.dependentDefault <| .cons Src.spawnedDefault <| .cons Src.sizeForDefault <|
  .cons Src.finalizeDefault <| .cons Src.retainDefault .nil

/-- The method `n` of a pipeline: its own, or the default. -/
def methodOf (own : Rs) (n : String) : Option Rs := (fnNamed n own).or (fnNamed n defaults)

/-- What `self.n(..)` returns if `self` is `me`. One call of another method without arguments is followed. -/
def get (own : Rs) (me : Built) : Nat → String → Option Built
  | 0, _ => Option.none
  | k+1, n => (methodOf own n).bind fun
    | .fn _ (.cons (.param (.var "self") (.addr (.ty "Self" .nil))) ps) _ (.blk b) => (params ps).bind fun σ => match b with
      | .cons (.mcall (.var "self") m .nil .nil) .nil => get own me k m
      | b => runBody (("self", me) :: σ) b
    | _ => Option.none

/-! ## Numbers -/

/-- A constant of `params/config.rs`, in the scope of that file. -/
def number (scope : List (String × Rs)) : Nat → Rs → Option Nat
  | 0, _ => Option.none
  | k+1, e => match e with
    | .int n _ => Option.some n
    | .path p => match scope.lookup p with
      | Option.some (.const _ (.ty "usize" .nil) e) => number scope k e
      | _ => Option.none
    | .bin "+" a b => (number scope k a).bind fun x => (number scope k b).map (x + ·)
    | .bin "-" a b => (number scope k a).bind fun x => (number scope k b).bind fun y => if y ≤ x then Option.some (x - y) else Option.none
    | _ => Option.none

/-- The constants of `params/config.rs`. -/
def config : List (String × Rs) := [
  ("RESULT_SIZE", Src.RESULT_SIZE), ("FEED_MODULE_SLOTS", Src.FEED_MODULE_SLOTS),
  ("MAX_JETFUEL_FRAMES_PER_RESPONSE", Src.MAX_JETFUEL_FRAMES_PER_RESPONSE),
  ("FOR_YOU_MAX_RESULT_SIZE", Src.FOR_YOU_MAX_RESULT_SIZE),
  ("RANKED_FOLLOWING_MAX_RESULT_SIZE", Src.RANKED_FOLLOWING_MAX_RESULT_SIZE),
  ("FOLLOWING_MAX_RESULT_SIZE", Src.FOLLOWING_MAX_RESULT_SIZE), ("FOLLOWING_ADS_TOP_K", Src.FOLLOWING_ADS_TOP_K),
  ("FOLLOWING_POST_FETCH_SIZE", Src.FOLLOWING_POST_FETCH_SIZE),
  ("FOLLOWING_PIPELINE_RESULT_SIZE", Src.FOLLOWING_PIPELINE_RESULT_SIZE)]

/-! ## A pipeline -/

/-- When `execute_stages` keeps a copy of the retrieved candidates. -/
inductive Retain
  | always
  /-- If this field of the query is true. -/
  | field (f : String)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- All that a pipeline tells the runner. -/
structure Wiring where
  name : String
  query : List Built
  dependent : List Built
  sources : List Built
  hydrators : List Built
  /-- `spawned_hydrators` is `Some`, for every query. -/
  spawned : Option (List Built)
  filters : List Built
  scorers : List Built
  selector : Built
  post : List Built
  postFilters : List Built
  effects : List Built
  size : Nat
  retain : Retain
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The getters that a pipeline has, or may have. -/
def getters : List String := ["query_hydrators", "dependent_query_hydrators", "sources", "hydrators", "spawned_hydrators", "filters",
  "scorers", "selector", "post_selection_hydrators", "post_selection_filters", "side_effects", "result_size",
  "result_size_for", "finalize", "retain_retrieved_candidates"]

/-- A constructor, the `impl` of `CandidatePipeline`, and the constants that the getters can name, as the file names
them. -/
structure Text where
  name : String
  build : Rs
  impl : Rs
  scope : List (String × Rs)

/-- **What the text of a pipeline says**: build the pipeline, then ask each getter. `none` if any part of either is
outside the fragment, if the `impl` has a method that is not a getter, or if it does something in `finalize`. -/
def wire (t : Text) : Option Wiring := do
  let .struct head own _ := t.impl | Option.none
  guard (head = "impl CandidatePipeline for " ++ t.name)
  guard ((fnNames own).Nodup ∧ ∀ f ∈ fnNames own, f ∈ getters)
  let me ← construct t.name t.build
  let ask := get own me 2
  let many := fun n => (ask n).bind fun | .vec vs => vs.list | _ => Option.none
  let .const size ← ask "result_size_for" | Option.none
  let .unit ← ask "finalize" | Option.none
  return {
    name := t.name
    query := ← many "query_hydrators"
    dependent := ← many "dependent_query_hydrators"
    sources := ← many "sources"
    hydrators := ← many "hydrators"
    spawned := ← (ask "spawned_hydrators").bind fun
      | .none => Option.some Option.none
      | .some (.vec vs) => vs.list.map Option.some
      | _ => Option.none
    filters := ← many "filters"
    scorers := ← many "scorers"
    selector := ← ask "selector"
    post := ← many "post_selection_hydrators"
    postFilters := ← many "post_selection_filters"
    effects := ← many "side_effects"
    size := ← (t.scope.lookup size).bind fun
      | .const _ (.ty "usize" .nil) e => number config 5 e
      | _ => Option.none
    retain := ← (ask "retain_retrieved_candidates").bind fun
      | .lit (.bool true) => Option.some .always
      | .part (.arg _ (.addr (.ty "ScoredPostsQuery" .nil))) f => Option.some (.field f)
      | _ => Option.none }

open Lean Meta in
/-- Adds `w` as `n`, written out, and `n.read : wire t = some n`. The proof is `rfl`, so the kernel runs `wire`: a wrong
`w` is no harm. -/
def addWiring (n t : Name) (w : Option Wiring) : CoreM Unit := do
  let some w := w | throwError "{t}: outside the fragment"
  let ty := mkConst ``Wiring
  addAndCompile <| .defnDecl {
    name := n, levelParams := [], type := ty, value := toExpr w, hints := .abbrev, safety := .safe }
  let opt := mkApp (mkConst ``Option [0]) ty
  let some' := mkApp2 (mkConst ``Option.some [0]) ty (mkConst n)
  addDecl <| .thmDecl {
    name := n ++ `read, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``wire) (mkConst t)) some'
    value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

/-- `wiring_of w t` adds what `wire t` gives as `w`, and `w.read : wire t = some w`. It is `#eval!`, since the check
script also runs a copy without proofs, which `#eval` refuses. -/
macro "wiring_of " id:ident t:ident : command =>
  `(#eval! show Lean.CoreM Unit from do
      addWiring ((← Lean.getCurrNamespace) ++ $(Lean.quote id.getId))
        (← Lean.realizeGlobalConstNoOverload (Lean.mkIdent $(Lean.quote t.getId))) (wire $t))

/-- The type of a component. That of an argument is declared in the signature. -/
def Built.type : Built → String
  | .made t _ _ => t
  | .arg _ (.ty t .nil) => t
  | _ => "?"

end WiringProof
