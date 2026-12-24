import Bridge.Lemmas
import TopicFilterProof.Context
import TopicHierarchyProof.Source

/-!
# The tables in the texts, and what the texts are linked against

**Read from the trees.** `named`, `categories`, `parentRows` and `asked` are computed from the parsed texts by the functions below. Nothing in them is copied by hand. A mistake
in one of these functions cannot hide: `Shape.lean` builds each tree again from what was read, and the kernel compares it with the parsed one.

**Written by hand, and trusted.** `Bridge.eval` gives no meaning to these, so they are linked functions:

* the constants `Self::A`, each an `i64` with the value in its declaration,
* `visited'`: a `for` over a borrowed `HashSet` visits the members in the order `order`, which is **arbitrary**. The theorems ask only that it has the same members,
* `into`: an array gives its elements. The type that Rust expects turns them into a `HashSet`,
* a call of `Self::f` runs the parsed text of `f`.

A set is a list of its members, as in `TopicFilterProof/Context.lean`. Its order means nothing, and it may have a member twice.
-/
namespace TopicHierarchy
open Bridge
open TopicFilter (Linked Topics idV idsV setV idsOf)
variable {F : Type}

/-! ## Reading the trees -/

/-- The constants of `const A: i64 = 1;` lines. -/
def constantRows : Rs → List (String × Int)
  | .cons (.const n _ (.int k _)) r => (n, (k : Int)) :: constantRows r
  | _ => []

def pathNames : Rs → List String
  | .cons (.path p) r => p :: pathNames r
  | _ => []

/-- The names in the test of an arm, from left to right. -/
def testNames : Rs → List String
  | .bin _ _ (.path p) => [p]
  | .or a b => testNames a ++ testNames b
  | _ => []

/-- The arms of a function that is one `match`. -/
def matchArms : Rs → Rs
  | .fn _ _ _ (.blk (.cons (.mtch _ arms) .nil)) => arms
  | _ => .nil

/-- The arms `it' if .. => Some(&[..])`: the names that are matched and the names in the list. -/
def categoryRows : Rs → List (List String × List String)
  | .cons (.arm (.var _) g (.call _ (.cons (.addr (.arr ms)) .nil))) r => (testNames g, pathNames ms) :: categoryRows r
  | _ => []

def isBlock : Rs → Bool
  | .blk _ => true
  | _ => false
def lastName : Rs → String
  | .path p => p
  | .blk (.cons (.path p) .nil) => p
  | _ => ""

/-- The arms `it' if .. => A` and `it' if .. => { A }`: the names that are matched, whether there are braces, and `A`. -/
def supertopicRows : Rs → List (List String × Bool × String)
  | .cons (.arm (.var _) g b) r => (testNames g, isBlock b, lastName b) :: supertopicRows r
  | _ => []

/-- The array in the first statement of `all_production_topic_ids`. -/
def askedNames : Rs → List String
  | .fn _ _ _ (.blk (.cons (.letS _ _ (.mcall (.arr xs) _ _ _) _) _)) => pathNames xs
  | _ => []

/-! ## Values of names

The kernel compares two numbers much faster than two strings. So a name is found by a number made from its letters, and `Shape.lean` compares the name that was found. -/

def code (s : String) : Nat := s.toList.foldl (fun n c => 256 * n + c.toNat) 0
/-- The first entry whose name has the number `k`. -/
def seek (k : Nat) : List (String × Int) → Option (String × Int)
  | [] => none
  | e :: r => if code e.1 == k then some e else seek k r

/-- Every constant of the block with its value. -/
def named : List (String × Int) := constantRows Src.constants
def found (n : String) : Option (String × Int) := seek (code n) named
/-- The value of a constant, or `0`. `Shape.lean` shows that every name in the texts has one. -/
def value (n : String) : Int := match found n with
  | some e => e.2
  | none => 0

/-! ## The tables, from the texts -/

/-- `category_ids`: the topics that are matched and the list that they give, in the order of the arms. -/
def categories : List (List Int × List Int) := (categoryRows (matchArms Src.category)).map fun r => (r.1.map value, r.2.map value)
/-- `supertopic`: the topics that are matched and their supertopic. -/
def parentRows : List (List Int × Int) := (supertopicRows (matchArms Src.supertopic)).map fun r => (r.1.map value, value r.2.2)
/-- The array in `all_production_topic_ids`. -/
def asked : List Int := (askedNames Src.production).map value

/-! ## What the functions should do -/

/-- The first row that has `t`. -/
def pick {α : Type} (t : Int) : List (List Int × α) → Option α
  | [] => none
  | r :: rs => if r.1.contains t then some r.2 else pick t rs

def category (t : Int) : Option (List Int) := pick t categories
def parent (t : Int) : Int := (pick t parentRows).getD t
/-- What a topic is expanded to. Without a category it is the topic itself. -/
def members (t : Int) : List Int := (category t).getD [t]

/-- `HashSet::insert`. -/
def add (l : List Int) (t : Int) : List Int := if l.contains t then l else l ++ [t]
/-- The loop of `expand` over these topics, with this set to begin with. -/
def addAll (l : List Int) (ts : List Int) : List Int := ts.foldl (fun l t => (members t).foldl add l) l
/-- `expand`, if the loop visits these topics in this order. -/
def gathered (ts : List Int) : List Int := addAll [] ts

/-- **`TopicIdExpansion`, from its texts**, for loops that visit a set in the order `order`. -/
def fromText (order : List Int → List Int) : Topics where
  expand l := gathered (order l)
  production := gathered (order asked)
  category := category
  supertopic t := members (parent t)

/-! ## The linked functions -/

/-- `for .. in s` for a set `s`: its members in the order `order`. -/
def visited (order : List Int → List Int) : Linked F
  | [.val (.set vs)], s => need ((idsOf vs).map fun l => idsV (order l)) s "visited'"
  | _, _ => .stuck "visited'"
/-- `into` of an array. -/
def into : Linked F
  | [.val (.list vs)], s => .ok (.list vs) s
  | _, _ => .stuck "into"

def constantV (e : String × Int) : String × Val F := (e.1, idV e.2)
def constantsV : List (String × Val F) := named.map constantV

section
variable (fm : FloatModel F) (order : List Int → List Int)

/-- For `category_ids`, `supertopic` and `resolve_first`, which only read constants. -/
def tableCtx : Ctx F where
  fm := fm
  consts := constantsV
def categoryText : Linked F := callFn (tableCtx fm) "Self" Src.category
def supertopicText : Linked F := callFn (tableCtx fm) "Self" Src.supertopic
def resolveFirstText : Linked F := callFn (tableCtx fm) "Self" Src.resolveFirst

def expandCtx : Ctx F where
  fm := fm
  consts := constantsV
  fns := [("Self::category_ids", categoryText fm)]
  meths := [("visited'", false, visited order)]
def expandText : Linked F := callFn (expandCtx fm order) "Self" Src.expand

def productionCtx : Ctx F where
  fm := fm
  consts := constantsV
  fns := [("Self::expand", expandText fm order)]
  meths := [("into", false, into)]
def productionText : Linked F := callFn (productionCtx fm order) "Self" Src.production

def expandSupertopicCtx : Ctx F where
  fm := fm
  consts := constantsV
  fns := [("Self::supertopic", supertopicText fm), ("Self::category_ids", categoryText fm)]
  meths := [("into", false, into)]
def expandSupertopicText : Linked F := callFn (expandSupertopicCtx fm) "Self" Src.expandSupertopic
end

end TopicHierarchy
