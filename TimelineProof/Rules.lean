import TimelineProof.Source
import TimelineProof.Semantics
import Visibility

/-!
# The two ranking levels, from the text of the rules

`level` runs the published Rust: `SafetyLevel::spec` picks a constant of `levels.rs`,
`PostRules::lists` flattens it, and every rule, condition and list in it is evaluated from its own
text. `decodeRules` then reads the resulting value as rules of `Visibility.lean`. `home_level` and
`recommendations_level` say that this gives exactly `Visibility.TIMELINE_HOME` and
`Visibility.TIMELINE_HOME_RECOMMENDATIONS`, so theorems about those two hold for the parsed text.
-/
namespace TimelineProof
open Bridge (Rs)
open Visibility (Cond UserLeaf PostLeaf Label AuthorLabel CountryList RuleSwitch RuleId DropAs
  BlurReason PostRules)

/-! ## Reading values as rules -/

open Lean Elab Command Term Meta in
/-- `names t T "P"` defines `t`, which maps `P::X` to `T.X` for every constructor `X` of `T` that has
no data. -/
elab "names " t:ident ty:ident pre:str : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload ty
  let .inductInfo i ← getConstInfo n | throwError "{n}: not an inductive type"
  let mut es := #[]
  for c in i.ctors do
    if (← getConstInfoCtor c).numFields = 0 then
      es := es.push (← `(($(quote s!"{pre.getString}::{c.getString!}"), $(mkIdent (`_root_ ++ c)))))
  elabCommand (← `(def $t : List (String × $(mkIdent (`_root_ ++ n))) := [$es,*]))

names ruleIds Visibility.RuleId "RuleId"
names labels Visibility.Label "SafetyLabelType"
names authorLabels Visibility.AuthorLabel "AuthorLabel"
names countryLists Visibility.CountryList "CountryList"
names ruleSwitches Visibility.RuleSwitch "RuleSwitch"
names dropReasons Visibility.DropAs "DropAs"
names blurReasons Visibility.BlurReason "InterstitialReason"
names audiences Visibility.Audience "Audience"
names userLeaves Visibility.UserLeaf "UserLeaf"
names postLeaves Visibility.PostLeaf "PostLeaf"

def plainCtor {α} (t : List (String × α)) : Val → Option α
  | .ctor n [] => assoc n t
  | _ => none

/-- A leaf with data, for the data that occurs at these levels, or one without. -/
def decodeUser : Val → Option UserLeaf
  | .ctor n [a] =>
    if n = "UserLeaf::AuthorHasLabel" then (plainCtor authorLabels a).map .AuthorHasLabel
    else if n = "UserLeaf::ViewerAccountOrRequestCountryIn" then
      (plainCtor countryLists a).map .ViewerAccountOrRequestCountryIn
    else if n = "UserLeaf::RuleSwitchEnabled" then (plainCtor ruleSwitches a).map .RuleSwitchEnabled
    else if n = "UserLeaf::RequestCountryIs" then
      match a with | .str c => some (.RequestCountryIs c) | _ => none
    else none
  | v => plainCtor userLeaves v
def decodePost : Val → Option PostLeaf
  | .ctor n [a] =>
    if n = "PostLeaf::TweetHasLabel" then (plainCtor labels a).map .TweetHasLabel
    else if n = "PostLeaf::TweetCreatedAfter" then
      match a with | .nat t => some (.TweetCreatedAfter t) | _ => none
    else none
  | v => plainCtor postLeaves v

mutual
/-- `Visibility.Cond` has no names. A named condition is read as its definition. -/
def decodeCond : Val → Option Cond
  | .ctor n [a] =>
    if n = "RuleCond::Leaf" then match a with
      | .ctor p [x] =>
        if p = "Predicate::User" then (decodeUser x).map fun l => .leaf (.user l)
        else if p = "Predicate::Post" then (decodePost x).map fun l => .leaf (.post l)
        else none
      | _ => none
    else if n = "RuleCond::Not" then (decodeCond a).map .no
    else if n = "RuleCond::Named" then match a with
      | .struct "NamedCond" [("name", .str _), ("condition", c)] => decodeCond c
      | _ => none
    else if n = "RuleCond::All" then match a with
      | .list cs => (decodeConds cs).map .all
      | _ => none
    else if n = "RuleCond::Any" then match a with
      | .list cs => (decodeConds cs).map .any
      | _ => none
    else none
  | _ => none
def decodeConds : List Val → Option (List Cond)
  | [] => some []
  | v :: vs => match decodeCond v, decodeConds vs with
    | some c, some cs => some (c :: cs)
    | _, _ => none
end

/-- The two kinds of action at these levels: a drop, and a blur without an age prompt. -/
def decodeAction : Val → Option Visibility.Action
  | .ctor "ActionSpec::Drop" [r] => (plainCtor dropReasons r).map .drop
  | .ctor "ActionSpec::MediaRestriction" [.ctor "MediaRestriction::MediaInterstitial"
      [.struct "MediaInterstitial" [("reason", .ctor r [.bool true]), ("prompt", .ctor "None" [])]]] =>
    (assoc r blurReasons).map fun r => .media (.blur r false)
  | _ => none

def decodeRule : Val → Option Visibility.Rule
  | .struct "Rule" [("id", i), ("audience", a), ("when", w), ("action", x)] => do
    return ⟨← plainCtor ruleIds i, ← plainCtor audiences a, ← decodeCond w, ← decodeAction x⟩
  | _ => none

/-- A row of a post list. Only a row without an experiment is read. -/
def decodeRow : Val → Option Visibility.Rule
  | .struct "PostRow" [("rule", r), ("experiment", .ctor "None" [])] => decodeRule r
  | _ => none

def decodeAll (f : Val → Option Visibility.Rule) : List Val → Option (List Visibility.Rule)
  | [] => some []
  | v :: vs => match f v, decodeAll f vs with
    | some r, some rs => some (r :: rs)
    | _, _ => none

def decodeRules : Val → Option PostRules
  | .struct "LevelLists" [("user", .list us), ("post", .list ps)] => do
    return ⟨← decodeAll decodeRule us, ← decodeAll decodeRow ps⟩
  | _ => none

/-! ## Running the text -/

/-- What `use Enum::*` brings into scope. -/
def variantsOf : Rs → List (String × String)
  | .structDecl n vs => go (String.ofList (n.toList.drop 5)) vs
  | _ => []
where go (n : String) : Rs → List (String × String)
  | .cons (.param (.path v) _) r => (v, n ++ "::" ++ v) :: go n r
  | _ => []

/-- The enums that the rules name in full. -/
def enumNames : List String :=
  ["RuleCond", "Predicate", "RuleId", "SafetyLabelType", "AuthorLabel", "CountryList", "RuleSwitch",
   "DropAs", "InterstitialReason", "ActionSpec", "MediaRestriction", "Audience", "SafetyLevel",
   "LevelSpec", "ThriftLevel", "QuoteEntries"]

def base : Ctx where
  enums := enumNames
  imported := variantsOf Src.userLeaf ++ variantsOf Src.postLeaf ++ variantsOf Src.audience

/-- `leaf` has one body for each type. They are told apart by the enum of the receiver. -/
def leafOf (v : Val) : Fn := fun as => match v with
  | .ctor n _ =>
    let e := enumOf n
    if e = "UserLeaf" then fnOf base Src.userLeafLeaf (v :: as)
    else if e = "PostLeaf" then fnOf base Src.postLeafLeaf (v :: as)
    else if e = "RuleCond" then fnOf base Src.condLeaf (v :: as)
    else none
  | _ => none

/-- What the rule constants call. -/
def ruleCtx : Ctx :=
  { base with
    meths := [("leaf", leafOf)]
    fns := [("drop_post", fnOf base Src.dropPost),
      ("blur", fnOf { base with fns := [("media_interstitial", fnOf base Src.mediaInterstitial)] }
        Src.blur)] }

/-- Every constant that the two levels reach, with its value. -/
def linked : Option Ctx :=
  link ruleCtx (Src.conditions ++ Src.authorRules ++ Src.tweetRules ++ Src.levelRules)

/-- `spec` writes `levels::X` for the constant `X` of `levels.rs`. -/
def levelCtx (G : Ctx) : Ctx :=
  { G with
    consts := G.consts.map fun p => ("levels::" ++ p.1, p.2)
    meths := [("row", fun v as => fnOf G Src.row (v :: as))] }

/-- The `rules` of a level that serves posts. -/
def specRules : Val → Option Val
  | .ctor "LevelSpec::Posts" [.struct "PostLevel" fs] => assoc "rules" fs
  | _ => none

/-- `SafetyLevel::<l>.spec().rules.lists()`. Only the arm of `l` is evaluated, so a level whose
rules are not embedded has no value. -/
def level (l : String) : Option PostRules := do
  let G ← linked
  let s ← fnOf (levelCtx G) Src.spec [.ctor l []]
  let r ← specRules s
  decodeRules (← fnOf (levelCtx G) Src.lists [r])

end TimelineProof
