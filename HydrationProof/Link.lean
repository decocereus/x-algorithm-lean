import HydrationProof.Model

/-!
The calls that the theorems are about: parsed functions of the pipeline, linked against the parsed methods of
its components, which in turn call what an implementor writes. Definitions only. `checks/Hydration.py` runs them.
-/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

/-! ## Hydration stages -/

def handle (i : Nat) : Val Q C := .obj "hydrator" i

/-- `G` with the methods that `hydrate` calls. `sp`: `spawned_hydrators` returns `Some`. -/
def hydrateCtx (G : Ctx Q C) (n : Nat) (sp : Bool) : Ctx Q C :=
  { G with meth := fun k m =>
      if k = "pipeline" ∧ m = "run_hydrators" then some fun i vs s => callFn G Src.runHydrators (.obj "pipeline" i :: vs) s
      else if k = "pipeline" ∧ m = "run_spawned_hydrators" then
        some fun i vs s => callFn G Src.runSpawnedHydrators (.obj "pipeline" i :: vs) s
      else if k = "pipeline" ∧ (m = "hydrators" ∨ m = "post_selection_hydrators") then
        some fun _ _ s => .ok (.list ((List.range n).map handle)) s
      else if k = "pipeline" ∧ m = "spawned_hydrators" then
        some fun _ _ s => .ok (if sp then .some (.list ((List.range n).map handle)) else .none) s
      else G.meth k m }

/-! ## Query hydrators -/

/-- An implementor of `QueryHydrator`. `hydrate` gives `none` if it panics. -/
structure QueryComp (Q : Type) where
  enable : Q → Bool := fun _ => true
  hydrate : Q → Option (Except String Q)
  update : Q → Q → Q

def encQ : Except String Q → Val Q C
  | .ok q => .good (.qry q)
  | .error e => .bad (.str e)

def QueryComp.toDelivery (h : QueryComp Q) : Delivery.QueryHydrator Q where
  enable := h.enable
  run q := (h.hydrate q).bind Except.toOption
  update := h.update

def queryHandle (i : Nat) : Val Q C := .obj "query" i

/-- What the query hydrators write. -/
def queryOwn (C : Type) (hs : List (QueryComp Q)) : Ctx Q C where
  meth k m := if k = "query" then
      if m = "enable" then some fun i vs s => match hs[i]?, vs with
        | some h, [.qry q] => .ok (.bool (h.enable q)) s
        | _, _ => .stuck m
      else if m = "hydrate" then some fun i vs s => match hs[i]?, vs with
        | some h, [.qry q] => .ok (futOf ((h.hydrate q).map encQ)) s
        | _, _ => .stuck m
      else if m = "update" then some fun i vs s => match hs[i]?, vs with
        | some h, [.ref a none, .qry r] => match s.cells[a]? with
          | some (.qry q) => .ok .unit { s with cells := s.cells.set a (.qry (h.update q r)) }
          | _ => .stuck m
        | _, _ => .stuck m
      else if m = "name" then some fun _ => nameM
      else none
    else none

/-- … and the methods that the stage calls. -/
def queryCtx (C : Type) (hs : List (QueryComp Q)) : Ctx Q C :=
  { queryOwn C hs with
    meth := fun k m =>
      if k = "query" ∧ m = "run" then some fun i vs s => callFn (queryOwn C hs) Src.queryRun (.obj "query" i :: vs) s
      else if k = "pipeline" ∧ (m = "query_hydrators" ∨ m = "dependent_query_hydrators") then
        some fun _ _ s => .ok (.list ((List.range hs.length).map queryHandle)) s
      else (queryOwn C hs).meth k m }

/-! ## Sources -/

/-- An implementor of `Source`. `source` gives `none` if it panics. -/
structure SourceComp (Q C : Type) where
  enable : Q → Bool := fun _ => true
  source : Q → Option (Except String (List C))

def encS : Except String (List C) → Val Q C
  | .ok cs => .good (cands cs)
  | .error e => .bad (.str e)

def SourceComp.toDelivery (h : SourceComp Q C) : Delivery.Source Q C where
  enable := h.enable
  run q := (h.source q).bind Except.toOption

def sourceHandle (i : Nat) : Val Q C := .obj "source" i

def sourceOwn (hs : List (SourceComp Q C)) : Ctx Q C where
  meth k m := if k = "source" then
      if m = "enable" then some fun i vs s => match hs[i]?, vs with
        | some h, [.qry q] => .ok (.bool (h.enable q)) s
        | _, _ => .stuck m
      else if m = "source" then some fun i vs s => match hs[i]?, vs with
        | some h, [.qry q] => .ok (futOf ((h.source q).map encS)) s
        | _, _ => .stuck m
      else if m = "name" then some fun _ => nameM
      else none
    else none

def sourceCtx (hs : List (SourceComp Q C)) : Ctx Q C :=
  { sourceOwn hs with
    meth := fun k m =>
      if k = "source" ∧ m = "run" then some fun i vs s => callFn (sourceOwn hs) Src.sourceRun (.obj "source" i :: vs) s
      else if k = "pipeline" ∧ m = "sources" then
        some fun _ _ s => .ok (.list ((List.range hs.length).map sourceHandle)) s
      else (sourceOwn hs).meth k m }

/-! ## Cached hydrators -/

abbrev Log (Q C : Type) := List (String × List (Val Q C))

/-- What an implementor of `CachedFetch` writes. Cached values and keys are arbitrary. -/
structure Cached (Q C : Type) where
  existing : C → Option (Val Q C)
  key : Q → C → Val Q C
  /-- What the cache answers. It may depend on everything that happened before, so it may forget or change. -/
  lookup : Log Q C → Val Q C → Option (Val Q C)
  /-- `fetch_values`. `none`: it panics. The list may have any length. -/
  values : Q → List C → Option (List (Option (Val Q C)))

namespace Cached
variable (h : Cached Q C)

def encV (v : Val Q C) : Val Q C := .ctor "value" [v]
def encO : Option (Val Q C) → Val Q C
  | some v => .some (encV v)
  | none => .none
def encK (v : Val Q C) : Val Q C := .ctor "key" [v]

def ctx : Ctx Q C where
  meth k m := if k = "self" then
      if m = "existing_value" then some fun _ vs s => match vs with
        | [.cand c] => .ok (encO (h.existing c)) s
        | _ => .stuck m
      else if m = "cache_key" then some fun _ vs s => match vs with
        | [.qry q, .cand c] => .ok (encK (h.key q c)) s
        | _ => .stuck m
      else if m = "cache_store" then some fun _ _ s => .ok (.obj "store" 0) s
      else if m = "fetch_values" then some fun _ => readM fun q cs => (h.values q cs).map fun vs => .list (vs.map encO)
      else if m = "name" then some fun _ => nameM
      else none
    else if k = "store" then
      if m = "get" then some fun _ vs s => match vs with
        | [k] => .ok (.fut (encO (h.lookup s.log k))) { s with log := s.log ++ [("get", [k])] }
        | _ => .stuck m
      else if m = "insert" then some fun _ vs s => .ok (.fut .unit) { s with log := s.log ++ [("insert", vs)] }
      else none
    else none

end Cached

/-- A `CachedHydrator` whose `hydrate_cached` returns anything. No published file implements this trait. -/
def cachedCtx (upd : C → C → C) (run : Q → List C → Option (List (Answer C))) : Ctx Q C where
  meth k m := if k = "self" then
      if m = "hydrate_cached" then some fun _ => readM fun q cs => (run q cs).map answers
      else if m = "update" then some fun _ => updateM upd
      else if m = "name" then some fun _ => nameM
      else none
    else none
  checkedLen := some (callFn {} Src.checkedLen)

end HydrationProof

namespace Hydration
open Bridge (Rs)
open HydrationProof
variable {Q C : Type}

/-! ## A pipeline -/

/-- A hydrator of the pipeline. `one` implements `Hydrator`, `two` implements `TwoPhaseHydrator`. -/
inductive Part (Q C : Type)
  | one (h : Hyd Q C)
  | two (h : Two Q C)

def Part.comp : Part Q C → Comp Q C
  | .one h => h.comp
  | .two h => h.comp

/-- The pipeline's hydrators, linked against the parsed `fetch_output` and `apply_output`. -/
def link (S : Sched Q C) (ps : List (Part Q C)) : Ctx Q C where
  sched := S
  fuel := ps.length + 1
  meth k m :=
    if k = "hydrator" then
      if m = "enable" then some fun i vs s => match ps[i]?, vs with
        | some p, [.qry q] => .ok (.bool (p.comp.enable q)) s
        | _, _ => .stuck m
      else if m = "fetch_output" then some fun i vs s => match ps[i]? with
        | some (.one h) => callFn h.full Src.fetchOutput (.obj "self" i :: vs) s
        | some (.two h) => callFn h.full Src.implFetchOutput (.obj "self" i :: vs) s
        | none => .stuck m
      else if m = "apply_output" then some fun i vs s => match ps[i]? with
        | some (.one h) => callFn h.full Src.applyOutput (.obj "self" i :: vs) s
        | some (.two h) => callFn h.full Src.implApplyOutput (.obj "self" i :: vs) s
        | none => .stuck m
      else none
    else if k = "pipeline" ∧ m = "name" then some fun _ => nameM
    else none

/-- The call `pipeline.hydrate(query, candidates)`, run from source. -/
def hydrate (S : Sched Q C) (ps : List (Part Q C)) (sp : Bool) (q : Q) (cs : List C) (s : St Q C) : Res Q C (Val Q C) :=
  callFn (hydrateCtx (link S ps) ps.length sp) Src.hydrate [.obj "pipeline" 0, .qry q, cands cs] s

/-- The call `pipeline.hydrate_post_selection(query, candidates)`, run from source. -/
def hydratePost (S : Sched Q C) (ps : List (Part Q C)) (q : Q) (cs : List C) (s : St Q C) : Res Q C (Val Q C) :=
  callFn (hydrateCtx (link S ps) ps.length false) Src.hydratePostSelection [.obj "pipeline" 0, .qry q, cands cs] s

end Hydration
