import FieldProof.Source
import NetworkProof.Source

/-!
Two lists for each query hydrator, each read off one parsed text:

* `writes`: the fields that its `update` changes, and how.
* `exits`: every way in which its `hydrate` can end. For an `Ok` that is the list of fields that the struct expression names. All others
  come from `..Default::default()`.

`exits` leaves open what a call answers and which branch is taken. So it lists at least all ends that can occur, and `unknown` stands for an
end that it cannot read. No text gives `unknown` (`Own.lean`). A panic and a call that never answers give no end.
-/
namespace FieldProof
open Bridge (Rs)

/-- A field of the query, or of its `user_features`. -/
abbrev Path := List String

/-! ## `update` -/

/-- How `update` changes a field. -/
inductive How
  /-- It takes the value of what `hydrate` returned. -/
  | copy
  /-- `|=`. -/
  | or
  /-- `OnceLock::set`, if what `hydrate` returned has a value. -/
  | once
  /-- Anything else. -/
  | other
  deriving DecidableEq, Repr

/-- `x.a.b` as `[a, b]`. -/
def pathOf (x : String) : Rs → Option Path
  | .var y => if x = y then some [] else none
  | .field e f => (pathOf x e).map (· ++ [f])
  | _ => none

/-- Every assignment in the body, by the field that is assigned. `q` and `h` are the names of the two parameters. -/
def assigned (q h : String) : Rs → List (Path × How)
  | .blk s | .semi s => assigned q h s
  | .cons a b => assigned q h a ++ assigned q h b
  | .assign p e => match pathOf q p with
    | some f => [(f, if pathOf h e = some f then .copy else .other)]
    | none => []
  | .opAssign op p e => match pathOf q p with
    | some f => [(f, if op = "|" ∧ pathOf h e = some f then .or else .other)]
    | none => []
  | .ite (.letc _ (.mcall e "get" .nil .nil)) (.blk (.cons (.letS .wild .nil (.mcall p "set" _ _) .nil) .nil)) (.tup .nil) =>
    match pathOf q p with
    | some f => [(f, if pathOf h e = some f then .once else .other)]
    | none => []
  | _ => []

/-- `self.inner.update(query, hydrated)`. -/
def handsOn : Rs → Bool
  | .blk (.cons (.semi (.mcall (.field (.var "self") "inner") "update" .nil _)) .nil) => true
  | _ => false

/-- The type of the field `inner`. Only this hydrator has one. -/
def inner (type : String) : Option String := if type = "AdsUserStateQueryHydrator" then some "UserDemographicsQueryHydrator" else none

def writesText : Rs → List (Path × How)
  | .fn "update" (.cons _ (.cons (.param (.var q) _) (.cons (.param (.var h) _) .nil))) _ b => assigned q h b
  | _ => []

/-- **The fields that `update` changes**, read from its text. -/
def writes (type : String) : List (Path × How) :=
  match NetworkProof.Src.updates.lookup type with
  | some text => match text with
    | .fn _ _ _ b => if handsOn b then ((inner type).bind fun t => NetworkProof.Src.updates.lookup t).elim [] writesText else writesText text
    | _ => []
  | none => []

/-- The names of those fields. -/
def fields (type : String) : List Path := (writes type).map (·.1)

def how (type : String) (p : Path) : Option How := (writes type).lookup p

/-! ## `hydrate` -/

/-- An end of `hydrate`. -/
inductive Exit
  | err
  /-- `Ok` of a new query with these fields. -/
  | made (fields : List Path)
  /-- What `hydrate` of `self.inner` gives. -/
  | inner
  | unknown
  deriving DecidableEq, Repr

/-- The fields that a struct expression names. `user_features` is itself one. -/
def named : Rs → Option (List Path)
  | .nil => some []
  | .cons (.init "user_features" (.struct "UserFeatures" fs (.call (.var "Default::default") .nil))) r =>
    (named fs).bind fun a => (named r).map fun b => a.map ("user_features" :: ·) ++ b
  | .cons (.init f _) r => if f = "user_features" then none else (named r).map ([f] :: ·)
  | _ => none

/-- The argument of an `Ok`. -/
def okExit : Rs → Exit
  | .call (.var "ScoredPostsQuery::default") .nil => .made []
  | .struct "ScoredPostsQuery" fs (.call (.var "Default::default") .nil) => (named fs).elim .unknown .made
  | _ => .unknown

mutual
/-- The ends by `?` and `return` anywhere in an expression. A closure and an `async` block keep theirs. -/
def early : Rs → List Exit
  | .tryE a => .err :: early a
  | .ret a => ends a
  | .clos _ _ | .call (.var "async block") _ => []
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .cast a b | .letc a b | .mtch a b | .assign a b
  | .opAssign _ a b | .struct _ a b | .range a b | .rep a b => early a ++ early b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .blk a | .semi a | .init _ a | .tup a | .arr a => early a
  | .mcall a _ _ b => early a ++ early b
  | .ite a b c | .arm a b c | .forE a b c => early a ++ early b ++ early c
  | .letS _ _ a b => early a ++ early b
  | _ => []
/-- The ends of an expression whose value the function returns. -/
def ends : Rs → List Exit
  | .blk s => ends s
  | .cons a .nil => ends a
  | .cons a r => early a ++ ends r
  | .ret a => ends a
  | .ite c t f => early c ++ ends t ++ ends f
  | .mtch e as => early e ++ armEnds as
  | .call (.path "Ok") (.cons a .nil) => early a ++ [okExit a]
  | .call (.path "Err") (.cons a .nil) => early a ++ [.err]
  | .field (.mcall (.field (.var "self") "inner") "hydrate" .nil (.cons (.var "query") .nil)) "await" => [.inner]
  | _ => [.unknown]
def armEnds : Rs → List Exit
  | .cons (.arm _ g b) r => early g ++ ends b ++ armEnds r
  | .nil => []
  | _ => [.unknown]
end

def exitsText : Rs → List Exit
  | .fn "hydrate" _ _ b => ends b
  | _ => [.unknown]

/-- **The ends of `hydrate`**, read from its text. -/
def exits (type : String) : List Exit :=
  let own := fun t => (Src.hydrates.lookup t).elim [.unknown] exitsText
  ((own type).flatMap fun
    | .inner => ((inner type).map own).getD [.unknown]
    | x => [x]).eraseDups

/-- The fields that `hydrate` fills on some way to an `Ok`. -/
def fills (type : String) : List Path :=
  ((exits type).flatMap fun | .made ps => ps | _ => []).eraseDups

/-! ## Time limits -/

/-- All limits of `tokio::time::timeout` in a text. -/
def limits : Rs → List Rs
  | .fn _ _ _ b => Bridge.gather (fun
    | .call (.var "time::timeout") (.cons d _) => [d]
    | _ => []) b
  | _ => []

end FieldProof
