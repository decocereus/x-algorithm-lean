import Lean

/-!
Report what one compiled module contains, as JSON. Run by VerifyAll.py.

    lean --run Inventory/Audit.lean Module Local.Module ...

The first argument is audited. All arguments are treated as this repository's
modules when following definitions. The report comes from the compiled
environment, so private, renamed and generated declarations cannot be missed.
-/
open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every axiom reachable from the given constants through types, values and proofs. -/
partial def axiomsOf (env : Environment) (start : List Name) : IO (List Name) :=
  go start {} []
where
  go : List Name → NameSet → List Name → IO (List Name)
    | [], _, found => pure found
    | c :: cs, seen, found => do
      if seen.contains c then return ← go cs seen found
      let some i := env.find? c | throw <| IO.userError s!"unknown constant {c}"
      let found := if i matches .axiomInfo _ then c :: found else found
      go (i.getUsedConstantsAsSet.toList ++ cs) (seen.insert c) found

/-- Embedded upstream text reached from `e` by unfolding this repository's definitions,
never by looking inside proofs. A text is `X.src : String` beside its syntax tree `X`. -/
partial def sourcesOf (env : Environment) (isLocal : Name → Bool) (e : Expr) : Array Name :=
  (go e.getUsedConstants.toList |>.run ({}, #[])).2.2
where
  go : List Name → StateM (NameSet × Array Name) Unit
    | [] => pure ()
    | c :: cs => do
      let (seen, found) ← get
      if seen.contains c || !isLocal c then go cs else
        set (seen.insert c, if env.contains (c ++ `src) then found.push c else found)
        match env.find? c with
        | some (.thmInfo i) => go (i.type.getUsedConstants.toList ++ cs)
        | some i => go (i.getUsedConstantsAsSet.toList ++ cs)
        | none => go cs

/-- Each parser that can support `source` evidence, the module that must define it, and its language.
A parser of the same name from anywhere else is not accepted. -/
def parsers : List (Name × Name × String) :=
  [(`Bridge.parseItem, `Bridge.Syntax, "rust"), (`Bridge.parseItems, `Bridge.Syntax, "rust"),
   (`SelectorProof.parseItem, `SelectorProof.Syntax, "rust"),
   (`StageProof.parseItem, `StageProof.Syntax, "rust"),
   (`TopKProof.parseItem, `TopKProof.Syntax, "rust"),
   (`LateSelectionProof.parseItem, `LateSelectionProof.Syntax, "rust"),
   (`CarouselSelectionProof.parseItem, `CarouselSelectionProof.Syntax, "rust"),
   (`FilterMissing.parseItem, `FilterMissingProof.Reader, "rust"),
   (`TimelineProof.parseItem, `TimelineProof.Syntax, "rust"),
   (`HydrationProof.parseItem, `HydrationProof.Syntax, "rust"),
   (`DecisionProof.parseItem, `DecisionProof.Syntax, "rust"),
   (`GuardProof.parseItem, `GuardProof.Syntax, "rust"),
   (`ServerProof.parseItem, `ServerProof.Syntax, "rust"),
   (`HandlerProof.parseItem, `HandlerProof.Syntax, "rust"),
   (`WiringProof.parseItem, `WiringProof.Syntax, "rust"),
   (`PathProof.parseItem, `PathProof.Syntax, "rust"),
   (`NetworkProof.parseItem, `NetworkProof.Syntax, "rust"),
   (`OutputProof.parseItem, `OutputProof.Syntax, "rust"),
   (`FieldProof.parseItem, `FieldProof.Syntax, "rust"),
   (`CacheProof.parseItem, `CacheProof.Syntax, "rust"),
   (`OuterFilter.parseItem, `OuterFilterProof.Syntax, "rust"),
   (`OuterSource.parseItem, `OuterSourceProof.Syntax, "rust"),
   (`BlenderProof.parseItem, `BlenderProof.Syntax, "rust"),
   (`OutcomeProof.parseItem, `OutcomeProof.Syntax, "rust"),
   (`PageProof.parseItem, `PageProof.Syntax, "rust"),
   (`ReplyPathProof.parseItem, `ReplyPathProof.Syntax, "rust"),
   (`ScoringInputs.readItem, `ScoringInputProof.Reader, "rust"),
   (`PythonBridge.parseModule, `PythonSource.Syntax, "python"),
   (`ScalaSource.parseItem, `ScalaSource.Syntax, "scala")]

def definedIn (env : Environment) (c module : Name) : Bool :=
  (env.getModuleIdxFor? c).any fun i => env.header.moduleNames[i.toNat]! == module

/-- The language of the parser `P`, if `t` states `P X.src = some X`. -/
def statesParse (env : Environment) (x : Name) (t : Expr) : Option String :=
  match t.eq? with
  | some (_, .app (.const p _) (.const s _), .app (.app (.const ``some _) _) (.const y _)) => do
    let (_, module, language) ← parsers.find? (·.1 == p)
    if s == x ++ `src && y == x && definedIn env p module then some language else none
  | _ => none

/-- The language and exact text of `X`, if `X.src` is a literal and `X.parses` says that `X` is its tree. -/
def parsedText (env : Environment) (x : Name) : Option (String × String) :=
  match env.find? (x ++ `src), env.find? (x ++ `parses) with
  | some (.defnInfo d), some (.thmInfo i) => match d.value with
    | .lit (.strVal s) => (statesParse env x i.type).map (·, s)
    | _ => none
  | _, _ => none

/-! ## Runs of parsed Python and Scala

For these languages it is not enough that a statement reaches a text. Reaching a table of linked
members, or a file of which one function is called, says nothing about the other members. So the
report names what the conclusion of a theorem runs. Hypotheses do not count. Neither does a
conclusion that would hold whatever the run returned, as far as its form shows that. -/

/-- Subterms of a conclusion. The domain of `∀` and `→` is a hypothesis. `a = a` says nothing, and
neither does `∃ r, a = r`. -/
partial def conclusions (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  if let some (_, a, b) := e.eq? then
    if a == b || a.isBVar || b.isBVar then out else conclusions b (conclusions a (out.push e))
  else match e with
  | .forallE _ _ b _ | .lam _ _ b _ | .mdata _ b | .proj _ _ b => conclusions b out
  | .letE _ _ v b _ => conclusions b (conclusions v out)
  | .app .. => e.getAppArgs.foldl (fun out a => conclusions a out) (out.push e)
  | _ => out

/-- Whether a postcondition depends on the result, apart from equations such as `r = r` and `∃ v, r = v`. -/
def usesResult (post : Expr) : Bool :=
  let empty (e : Expr) := e.eq?.any fun (_, a, b) => a == b || a.isBVar && b.isBVar
  (post.replace fun e => if empty e then some (mkConst ``True) else none).hasLooseBVar 0

/-- Results that mean the evaluator gave no answer. A theorem about them says nothing about the code. -/
def noAnswer : List Name :=
  [`PythonBridge.stuck, `PythonBridge.Err.stuck, `ScalaSource.Res.stuck, `ScalaSource.Res.fuel, `ScalaSource.Out.stuck]

/-- Unfold this repository's definitions at the head of `e`. -/
partial def exposed (env : Environment) (isLocal : Name → Bool) (e : Expr) (fuel : Nat := 20) : Expr :=
  match fuel, e.consumeMData.getAppFn with
  | fuel+1, .const c us => match env.find? c with
    | some (.defnInfo d) => if isLocal c then
        exposed env isLocal ((d.value.instantiateLevelParams d.levelParams us).beta e.consumeMData.getAppArgs) fuel
      else e
    | _ => e
  | _, _ => e

/-- The trees `X` of a list `[X.src, …]`. -/
partial def textsOf (env : Environment) (isLocal : Name → Bool) (e : Expr) : Option (List Name) :=
  match (exposed env isLocal e).getAppFnArgs with
  | (``List.nil, _) => some []
  | (``List.cons, #[_, .const (.str x "src") _, r]) => do
    guard ((parsedText env x).any (·.1 == "python"))
    return x :: (← textsOf env isLocal r)
  | _ => none

/-- `f`, `C.__init__` or `C.m` for the function value that `Calls` applies. -/
def called (env : Environment) (isLocal : Name → Bool) (f : Expr) : Option String :=
  match (exposed env isLocal f).getAppFnArgs with
  | (`PythonBridge.Val.glob, #[.lit (.strVal f)]) => some f
  | (`PythonBridge.Val.cls, #[.lit (.strVal c)]) => some s!"{c}.__init__"
  | (`PythonBridge.Val.bound, #[x, .lit (.strVal m)]) =>
    match (exposed env isLocal x).getAppFnArgs with
    | (`PythonBridge.Val.obj, #[.lit (.strVal c), _]) => some s!"{c}.{m}"
    | _ => none
  | _ => none

/-- What the conclusion of a statement runs. `trusted` says whether `PythonBridge.Calls` has the
meaning that VerifyAll.py relies on. -/
def runsOf (env : Environment) (isLocal : Name → Bool) (trusted : Bool) (statement : Expr) : Array Json := Id.run do
  let mut out := #[]
  let parts := conclusions statement
  let answered := parts.all fun e => !noAnswer.any e.getUsedConstants.contains
  if !answered then return out
  for e in parts do
    match e.getAppFnArgs with
    | (`PythonBridge.Calls, #[texts, _, f, _, .lam _ _ post _, _]) =>
      if trusted && usesResult post then
        if let (some texts, some f) := (textsOf env isLocal texts, called env isLocal f) then
          out := out.push <| Json.mkObj [("language", "python"), ("call", f), ("texts", toJson (texts.map toString))]
    | (`ScalaSource.run, #[_, c, _, _, .const x _, _, _]) =>
      if definedIn env `ScalaSource.run `ScalaSource.Semantics && (parsedText env x).any (·.1 == "scala") then
        let linked := (sourcesOf env isLocal c).filter fun y => (parsedText env y).any (·.1 == "scala")
        out := out.push <| Json.mkObj [("language", "scala"), ("call", toString x), ("texts", toJson (linked.map toString))]
    | _ => pure ()
  return out.foldl (fun seen j => if seen.contains j then seen else seen.push j) #[]

/-- `Calls` and `load` stand between a theorem and the evaluator. The kernel must find them equal to
these, so that weakening either of them removes the evidence instead of keeping it. -/
def callsMeans : List (String × String) :=
  [("@PythonBridge.Calls",
    "fun (texts : List String) (L : PythonBridge.Lib) (f : PythonBridge.Val) (xs : List PythonBridge.Val)
      (post : PythonBridge.M PythonBridge.Val → Prop) (ext : List String → List PythonBridge.Val → Option PythonBridge.Val) =>
      ∃ mod, PythonBridge.load texts = some mod ∧ ∀ N, 200 ≤ N →
        post (PythonBridge.apply { mod := mod, lib := L, extern := ext } N f xs [])"),
   ("PythonBridge.load []", "(some [] : Option (List PythonBridge.Py))"),
   ("fun (s : String) (r : List String) => PythonBridge.load (s :: r)",
    "fun (s : String) (r : List String) => (PythonBridge.parseModule s).bind fun m =>
      (PythonBridge.load r).map fun ms => m.toList ++ ms")]

open Elab Term Meta in
def callsTrusted (env : Environment) : IO Bool := do
  if !(env.contains `PythonBridge.Calls && definedIn env `PythonBridge.apply `PythonSource.Semantics
      && definedIn env `PythonBridge.parseModule `PythonSource.Syntax) then return false
  let term (s : String) : TermElabM Expr := do
    let stx ← ofExcept (Parser.runParserCategory env `term s)
    let e ← withoutErrToSorry <| elabTerm stx none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasSorry then throwError "not elaborated"
    return e
  let check : TermElabM Bool := callsMeans.allM fun (a, b) => do
    let a ← term a
    let b ← term b
    ofExceptKernelException (Kernel.isDefEq env {} a b)
  try
    let (ok, _, _) ← (check.run' {}).toIO { fileName := "Audit", fileMap := default, maxRecDepth := 10000 } { env }
    return ok
  catch _ => return false

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  let target :: _ := names | throw <| IO.userError "usage: Audit.lean Module ..."
  enableInitializersExecution
  let env ← importModules #[{ module := target }] {} (loadExts := true)
  let some index := env.getModuleIdx? target | throw <| IO.userError s!"{target} not loaded"
  let isLocal (c : Name) := match env.getModuleIdxFor? c with
    | some i => names.contains env.header.moduleNames[i.toNat]!
    | none => false
  let decls := env.header.moduleData[index.toNat]!.constNames.toList.filterMap fun n =>
    (env.find? n).map (n, ·)
  -- One shared pass first. Blame individual declarations only if it finds something.
  let used ← axiomsOf env (decls.map (·.1))
  let blame ← if used.all standardAxioms.contains then pure [] else decls.filterMapM fun (n, _) => do
    let bad := (← axiomsOf env [n]).filter (!standardAxioms.contains ·)
    return if bad.isEmpty then none else some s!"{n}: {bad}"
  let own := decls.filterMap fun (n, i) => if i matches .axiomInfo _ then some n else none
  -- The compiler would run something other than the definition the theorems describe.
  let swapped := decls.filterMap fun (n, i) =>
    -- Lean itself gives `T.ctorIdx` a compiled form. For an inductive `T` nobody else can define it.
    let generated := match n with
      | .str p "ctorIdx" => (env.find? p).any (·.isInductive)
      | _ => false
    let unsafeImpl := (Compiler.implementedByAttr.getParam? env n).isSome
    if !generated && (unsafeImpl || isExtern env n) || (i matches .thmInfo _ && Compiler.hasCSimpAttribute env n)
    then some n else none
  let written := decls.filterMap fun (n, i) =>
    if i matches .thmInfo _ then
      match declRangeExt.find? (level := .server) env n with
      | some r => if n.isInternalDetail then none else some (n, i, r.selectionRange.pos)
      | none => none
    else none
  -- `at` is where the name stands in the file. VerifyAll.py uses it to tell a written
  -- theorem from one that a macro generated.
  let trusted ← callsTrusted env
  let theorems := written.map fun (n, i, pos) =>
    (toString n, Json.mkObj [("sources", toJson ((sourcesOf env isLocal i.type).map toString)),
                             ("runs", toJson (runsOf env isLocal trusted i.type)),
                             ("true", toJson (i.type.isConstOf ``True)),
                             ("closed", toJson (!i.type.isForall)),
                             ("at", toJson [pos.line, pos.column])])
  -- Private theorems cannot be named by a claim, but every axiom check above covers them.
  let hidden := decls.filter fun (n, i) => i matches .thmInfo _ && isPrivateName n &&
    !(privateToUserName n).isInternalDetail && (declRangeExt.find? (level := .server) env n).isSome
  let texts := decls.filterMap fun (n, _) => match n with
    | .str p "src" => (parsedText env p).map fun (language, text) => (toString p, language, text)
    | _ => none
  let embedded := texts.filterMap fun (n, language, text) => if language == "rust" then some (n, Json.str text) else none
  let parsed := texts.filterMap fun (n, language, text) => if language == "rust" then none else
    some (n, Json.mkObj [("language", language), ("text", text)])
  IO.println <| Json.compress <| Json.mkObj [
    ("declarations", toJson decls.length),
    ("private_theorems", toJson hidden.length),
    ("axioms", toJson (used.map toString)),
    ("forbidden", toJson (blame ++ own.map fun n => s!"{n}: declared as an axiom")),
    ("swapped", toJson (swapped.map toString)),
    ("theorems", Json.mkObj theorems),
    ("embedded", Json.mkObj embedded),
    ("parsed", Json.mkObj parsed)]
  return 0
