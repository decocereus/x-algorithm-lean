import Bridge.Default
import Bridge.Filters2
import HistoryProof.Source
import Lean.Elab.Tactic

/-!
What `Bridge.eval` needs to run the texts of `HistoryProof/Source.lean`.

`Bridge.eval` has no `flat_map`, `flatten`, `count`, `sort_by_key`, `sort_unstable`, `is_err` or `Iterator::max`. They are given here by hand, as linked
functions. So is what is outside the release. A closure is run by `eval`, also inside these methods. **These definitions are read against the Rust
documentation and tested against compiled Rust. That is not a proof about the standard library.**

`link` renames three kinds of node that `eval` refuses, so that they become calls of linked functions. It changes nothing else:

* a call of a tuple constructor other than `Some`, such as `Reverse(x)`, which in Rust is a function of that name,
* `e.await`, which the parser reads as the field `await`,
* `e as f64`, because the score of a post is an `f32`.
-/
namespace HistoryProof
open Bridge hiding asU64

def link : Rs → Rs
  | .call (.path p) as => if p = "Some" then .call (.path p) (link as) else .call (.var p) (link as)
  | .call f as => .call f (link as)
  | .field a f => if f = "await" then .call (.var ".await") (.cons (link a) .nil) else .field (link a) f
  | .cast a t => if t = .ty "f64" .nil then .call (.var "as f64") (.cons (link a) .nil) else .cast (link a) t
  | .cons a b => .cons (link a) (link b)
  | .bin op a b => .bin op (link a) (link b)
  | .and a b => .and (link a) (link b)
  | .or a b => .or (link a) (link b)
  | .not a => .not (link a)
  | .addr a => .addr (link a)
  | .mcall r m t as => .mcall (link r) m t (link as)
  | .clos ps b => .clos ps (link b)
  | .ite c t e => .ite (link c) (link t) (link e)
  | .letc p e => .letc p (link e)
  | .mtch e as => .mtch (link e) (link as)
  | .arm p g b => .arm p (link g) (link b)
  | .blk a => .blk (link a)
  | .semi a => .semi (link a)
  | .letS p t i e => .letS p t (link i) (link e)
  | .ret a => .ret (link a)
  | .struct n fs b => .struct n (link fs) (link b)
  | .init f e => .init f (link e)
  | .tup a => .tup (link a)
  | .arr a => .arr (link a)
  | .fn n ps t b => .fn n ps t (link b)
  | r => r

open Lean Elab Tactic Meta in
/-- `rfl` that only the kernel checks, as `computes` in `ServerProof/Laws.lean`. That file is not imported, so that these modules build without the server. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  goal.assign (← mkEqRefl a)

variable {F : Type}

/-! ## The values -/

/-- `ItemIds`, as far as these texts read it. -/
structure Ids where
  tweet : Option Int
  source : Option Int
  deriving DecidableEq, Repr

/-- `EntryWithItemIds`. `kind` is the name of the constant of `EntityIdType`, whose numbers are not in the release. -/
structure Entry where
  kind : String
  ids : Option (List Ids)
  deriving DecidableEq, Repr

/-- `ServedHistory`: one earlier response. -/
structure Response where
  time : Option Int
  entries : List Entry
  deriving DecidableEq, Repr

def Ids.enc (i : Ids) : Val F :=
  .struct "ItemIds" [("tweet_id", optV i64V i.tweet), ("source_tweet_id", optV i64V i.source)]
def listV {α : Type} (e : α → Val F) (l : List α) : Val F := .list (l.map e)
def Entry.enc (e : Entry) : Val F :=
  .struct "EntryWithItemIds" [("entity_type", .ctor e.kind []), ("item_ids", optV (listV Ids.enc) e.ids)]
def Response.enc (r : Response) : Val F :=
  .struct "ServedHistory" [("served_time_ms", optV i64V r.time), ("entries", listV Entry.enc r.entries)]

/-- `id as u64` for an `i64`. -/
def asU64 (i : Int) : Nat := (i % 2 ^ 64).toNat

/-! ## The library -/

/-- The elements of every element. -/
def flat (fm : FloatModel F) (s : Env F) (vs : List (Val F)) : Option (List (Val F)) :=
  (vs.mapM (iterOf fm s)).map List.flatten

/-- `Iterator::flatten`. -/
def flatten (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs)], s => need ((flat fm s vs).map .list) s "flatten"
  | _, _ => .stuck "flatten"

/-- `Iterator::flat_map`. It is lazy in Rust, so a panic of the closure is `stuck`, as for `map` in `Bridge`. -/
def flatMap (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs), .fn true f], s => (mapF f vs s).lazy.bind fun us s => need ((flat fm s us).map .list) s "flat_map"
  | _, _ => .stuck "flat_map"

/-- `Iterator::count`. -/
def count : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs)], s => .ok (.int .usize vs.length) s
  | _, _ => .stuck "count"

def asI64 : Val F → Option Int
  | .int .i64 n => .some n
  | _ => .none

/-- `Iterator::max` for `i64`. -/
def maxI64 : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs)], s => need ((vs.mapM asI64).map fun ns => optV i64V ns.max?) s "max"
  | _, _ => .stuck "max"

/-- The key `Reverse(t)` with `t : Option<i64>`. -/
def revKey : Val F → Option (Option Int)
  | .ctor "Reverse" [.none] => .some .none
  | .ctor "Reverse" [.some (.int .i64 n)] => .some (.some n)
  | _ => .none

/-- `a <= b` for `Option<i64>`: `None` is the least. -/
def optLe : Option Int → Option Int → Bool
  | .none, _ => true
  | .some _, .none => false
  | .some a, .some b => decide (a ≤ b)

/-- Elements beside their keys, by `Reverse(key)`. **Stable**, as `slice::sort_by_key` is documented to be. -/
def sortDown {α : Type} (l : List (Option Int × α)) : List α :=
  (l.mergeSort fun a b => optLe b.1 a.1).map (·.2)

/-- `slice::sort_by_key` for a key `Reverse(Option<i64>)`. -/
def sortByKey (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ref l p), .fn true f], s => match readPl fm (l, p) s with
    | .some (.list vs) => (mapF f vs s).bind fun ks s => match ks.mapM revKey with
      | .some ks => need (writePl fm (l, p) (.list (sortDown (ks.zip vs))) s) s "sort_by_key" |>.bind fun s' _ => .ok .unit s'
      | .none => .stuck "sort_by_key"
    | _ => .stuck "sort_by_key"
  | _, _ => .stuck "sort_by_key"

def asU64V : Val F → Option Nat
  | .int .u64 n => .some n.toNat
  | _ => .none

/-- `slice::sort_unstable` for `u64`. Equal numbers cannot be told apart, so its order is determined. -/
def sortUnstable (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ref l p)], s => match (readPl fm (l, p) s).bind fun | .list vs => vs.mapM asU64V | _ => .none with
    | .some ns => need (writePl fm (l, p) (.list ((ns.mergeSort fun a b => decide (a ≤ b)).map u64)) s) s "sort_unstable" |>.bind fun s' _ => .ok .unit s'
    | .none => .stuck "sort_unstable"
  | _, _ => .stuck "sort_unstable"

/-- `Reverse(x)` and any other tuple constructor. -/
def tuple (n : String) : List (Arg F) → Env F → Res F (Val F) := fun as s => need ((vArgs as).map (.ctor n)) s n

def isErr : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ctor "Err" [_])], s => .ok (.bool true) s
  | [.val (.ctor "Ok" [_])], s => .ok (.bool false) s
  | _, _ => .stuck "is_err"

/-- `Result::ok`. -/
def resultOk : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ctor "Err" [_])], s => .ok .none s
  | [.val (.ctor "Ok" [v])], s => .ok (.some v) s
  | _, _ => .stuck "Result::ok"

/-- A constant of `EntityIdType` is its name. So `==` compares names: see the claims for what this assumes. -/
def kinds : List (String × Val F) :=
  ["EntityIdType::TWEET", "EntityIdType::VIDEO_CAROUSEL_MODULE"].map fun n => (n, .ctor n [])

/-- The context for the two helpers without `async`. -/
def G (fm : FloatModel F) : Ctx F where
  fm := fm
  consts := kinds
  fns := [("Reverse", tuple "Reverse")]
  meths := [("flatten", false, flatten fm), ("flat_map", false, flatMap fm), ("max", false, maxI64), ("sort_by_key", true, sortByKey fm)]

/-- **`recently_served_ids`, by its text.** `none` if the run panics or is stuck. -/
def runRecent (fm : FloatModel F) (text : Rs) (h : List Response) (now : Int) (minutes max : Nat) : Option (Val F) :=
  run (G fm) (link text) [listV Response.enc h, i64V now, .int .u32 minutes, usz max]

/-- **`is_module_eligible`, by its text.** -/
def runEligible (fm : FloatModel F) (text : Rs) (h : List Response) (kind : String) (gap now : Int) : Option (Val F) :=
  run (G fm) (link text) [listV Response.enc h, .ctor kind [], i64V gap, i64V now]

end HistoryProof
