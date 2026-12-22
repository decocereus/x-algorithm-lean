import HydrationProof.Eval
import HydrationProof.Source
import Delivery

/-!
What a hydrator is, and the plain functions that the parsed code is proved to compute.

`Delivery.checkedLen` and `Delivery.updateAll` were written by reading the source. The theorems of
`Update.lean` and `Stage.lean` prove that the parsed code computes them.
-/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

/-- One answer of `hydrate`. -/
abbrev Answer (C : Type) := Except String C

def encA : Answer C → Val Q C
  | .ok c => .good (.cand c)
  | .error e => .bad (.str e)

def cands (cs : List C) : Val Q C := .list (cs.map .cand)
def answers (rs : List (Answer C)) : Val Q C := .list (rs.map encA)

/-- The text that `format!` builds is not modelled. -/
def mismatch (n : Nat) : List (Answer C) := List.replicate n (.error "message")

/-- `checked_len`, with the errors kept. -/
def checked (rs : List (Answer C)) (n : Nat) : List (Answer C) := if rs.length = n then rs else mismatch n

/-- What `update_all` makes of a list. -/
def settle (upd : C → C → C) (cs : List C) (rs : List (Answer C)) : List C :=
  Delivery.updateAll upd cs (rs.map Except.toOption)

/-- `fn update(&self, candidate: &mut C, hydrated: C)`, for a hydrator that computes `upd`. -/
def updateM (upd : C → C → C) : Fun Q C := fun vs s => match vs with
  | [.ref a i, .cand h] => match load (a, i) s with
    | some (.cand c) => need (store (a, i) (.cand (upd c h)) s) s "update" |>.bind fun s' _ => .ok .unit s'
    | _ => .stuck "update"
  | _ => .stuck "update"

/-- Replace the list in cell `a`. -/
def St.put (s : St Q C) (a : Nat) (cs : List C) : St Q C := { s with cells := s.cells.set a (cands cs) }

/-! ## Components -/

/-- A `PipelineStage`. -/
abbrev stage (t : String) : Val Q C := .ctor t []

def output (v : Val Q C) : Val Q C := .ctor "HydratorOutput" [v]

/-- The future of an async call. `none`: it panics. -/
def futOf : Option (Val Q C) → Val Q C
  | some v => .fut v
  | none => .futPanic

/-- Everything a pipeline can see of a hydrator. `fetch` and `apply` stand for `fetch_output` and
`apply_output`. `fetch` gives `none` if it panics. Rust passes `apply_output` a `&mut [C]`, which fixes
the length and nothing else. -/
structure Comp (Q C : Type) where
  enable : Q → Bool
  fetch : Q → List C → Option (Val Q C)
  apply : Q → List C → Val Q C → List C
  len : ∀ q cs o, (apply q cs o).length = cs.length

/-- The methods of the components of kind `kind` in `G` behave as `hs` says. -/
structure Linked (G : Ctx Q C) (kind : String) (hs : List (Comp Q C)) : Prop where
  enable : ∃ f, G.meth kind "enable" = some f ∧
    ∀ (i : Nat) h q s, hs[i]? = some h → f i [.qry q] s = .ok (.bool (h.enable q)) s
  fetch : ∃ f, G.meth kind "fetch_output" = some f ∧
    ∀ (i : Nat) h q cs t s, hs[i]? = some h → f i [.qry q, cands cs, stage t] s = .ok (futOf (h.fetch q cs)) s
  apply : ∃ f, G.meth kind "apply_output" = some f ∧
    ∀ (i : Nat) h q cs₀ cs o a s, hs[i]? = some h → h.fetch q cs₀ = some o → s.cells[a]? = some (cands cs) →
      f i [.qry q, .ref a none, o] s = .ok .unit (s.put a (h.apply q cs o))

def uncands : List (Val Q C) → Option (List C)
  | [] => some []
  | .cand c :: t => (uncands t).map (c :: ·)
  | _ => none

theorem uncands_map (cs : List C) : uncands (cs.map (Val.cand (Q := Q))) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [uncands, ih]

/-- An async method that reads the query and the candidates. -/
def readM (f : Q → List C → Option (Val Q C)) : Fun Q C := fun vs s => match vs with
  | .qry q :: .list us :: _ => match uncands us with
    | some cs => .ok (futOf (f q cs)) s
    | none => .stuck "candidates"
  | _ => .stuck "arguments"

@[simp] theorem readM_run (f : Q → List C → Option (Val Q C)) (q : Q) (cs : List C) (t : List (Val Q C)) (s : St Q C) :
    readM f (.qry q :: cands cs :: t) s = .ok (futOf (f q cs)) s := by
  simp [readM, cands, uncands_map]

def nameM : Fun Q C := fun _ s => .ok (.str "name") s

/-- An implementor of `Hydrator` that writes only `enable`, `hydrate` and `update`, as published ones do.
Its other methods are the parsed defaults. -/
structure Hyd (Q C : Type) where
  enable : Q → Bool := fun _ => true
  /-- `none`: it panics. The list may have any length. -/
  hydrate : Q → List C → Option (List (Answer C))
  update : C → C → C

/-- `Vec<Result<C, String>>` -/
abbrev answersTy : Rs := retOf Src.run

namespace Hyd
variable (h : Hyd Q C)

/-- What the implementor writes. -/
def own : Ctx Q C where
  meth k m := if k = "self" then
      if m = "hydrate" then some fun _ => readM fun q cs => (h.hydrate q cs).map answers
      else if m = "update" then some fun _ => updateM h.update
      else if m = "name" then some fun _ => nameM
      else none
    else none
  checkedLen := some (callFn {} Src.checkedLen)

/-- `own` with a parsed method added. -/
def _root_.HydrationProof.Ctx.add (G : Ctx Q C) (m : String) (f : Ctx Q C) (src : Rs) : Ctx Q C :=
  { G with
    meth := fun k n => if k = "self" ∧ n = m then some fun i vs s => callFn f src (.obj "self" i :: vs) s else G.meth k n
    ret := fun n => if n = m then retOf src else G.ret n }

def runs : Ctx Q C := h.own.add "hydrate_for_stage" h.own Src.hydrateForStage
def full : Ctx Q C := (h.own.add "run" h.runs Src.run).add "update_all" h.own Src.updateAll

/-- What `fetch_output` hands over. -/
def out (q : Q) (cs : List C) : Option (Val Q C) :=
  (h.hydrate q cs).map fun rs => output (.box answersTy (answers (checked rs cs.length)))

/-- A hydrator as the pipeline sees it. An output of another type changes nothing. -/
def comp : Comp Q C where
  enable := h.enable
  fetch := h.out
  apply _ cs o := match o with
    | .ctor _ [.box t (.list vs)] => if t = answersTy then settle h.update cs (vs.filterMap unanswer) else cs
    | _ => cs
  len _ cs o := by split <;> (try split) <;> simp [settle, Delivery.updateAll_length]
where
  unanswer : Val Q C → Option (Answer C)
    | .good (.cand c) => some (.ok c)
    | .bad (.str e) => some (.error e)
    | _ => none

end Hyd

/-! ## Two-phase hydrators -/

/-- An implementor of `TwoPhaseHydrator` that writes `enable`, `fetch` or `fetch_for_stage`, `apply` and
`merge`. The other methods are the parsed defaults and the parsed blanket `impl Hydrator for T`. -/
structure Two (Q C : Type) where
  enable : Q → Bool := fun _ => true
  /-- What `fetch_for_stage` returns. `none`: it panics. Nobody checks the shape of a fetched value. -/
  fetch : Q → List C → Option (Except String (Val Q C))
  /-- What `apply` makes of the slice. Its type fixes the length. -/
  apply : Q → List C → Val Q C → List C
  len : ∀ q cs v, (apply q cs v).length = cs.length

namespace Two
variable (h : Two Q C)

def encF : Except String (Val Q C) → Val Q C
  | .ok v => .good v
  | .error e => .bad (.str e)

def applyM : Fun Q C := fun vs s => match vs with
  | [.qry q, .ref a none, v] => match s.cells[a]? with
    | some (.list us) => match uncands us with
      | some cs => .ok .unit (s.put a (h.apply q cs v))
      | none => .stuck "apply"
    | _ => .stuck "apply"
  | _ => .stuck "apply"

def own : Ctx Q C where
  meth k m := if k = "self" then
      if m = "fetch_for_stage" then some fun _ => readM fun q cs => (h.fetch q cs).map encF
      else if m = "apply" then some fun _ => h.applyM
      else if m = "name" then some fun _ => nameM
      else none
    else none

/-- In `impl Hydrator for T` the type `Self::Fetched` of the trait is `T::Fetched`. -/
def asT : Rs → Rs
  | .ty n as => .ty (if n = "Self::Fetched" then "T::Fetched" else n) (asT as)
  | .cons a b => .cons (asT a) (asT b)
  | t => t

/-- `Result<T::Fetched, String>` -/
abbrev fetchedTy : Rs := asT (retOf Src.runFetch)

def full : Ctx Q C :=
  let G := h.own.add "run_fetch" h.own Src.runFetch
  { G with ret := fun n => asT (G.ret n) }

def out (q : Q) (cs : List C) : Option (Val Q C) :=
  (h.fetch q cs).map fun r => output (.box fetchedTy (encF r))

/-- A failed fetch changes nothing. -/
def comp : Comp Q C where
  enable := h.enable
  fetch := h.out
  apply q cs o := match o with
    | .ctor _ [.box t (.good v)] => if t = fetchedTy then h.apply q cs v else cs
    | _ => cs
  len q cs o := by split <;> (try split) <;> simp [h.len]

end Two

end HydrationProof
