import GuardProof.Program

/-!
# The names in patterns

`bindPat` compares a path in a pattern with the full name of a value, and says that they differ if the
texts differ. That would be wrong for a constant, a type alias or an imported variant. No pattern of
the program is one: each path is `None`, `Some` or a variant by its full name.
-/
namespace GuardProof
open Bridge (Rs)

/-- The paths in the patterns of a tree, and the variables with a capital, which could be constants. `p` says whether the tree is itself a pattern. -/
def patternPaths (p : Bool) : Rs → List String
  | .path x => if p then [x] else []
  | .var x | .bindMut x => if p && x.toList.any Char.isUpper then [x] else []
  | .struct x a b => (if p then [x] else []) ++ patternPaths p a ++ patternPaths p b
  | .letc a b | .clos a b | .param a b => patternPaths true a ++ patternPaths p b
  | .arm a b c | .forE a b c => patternPaths true a ++ patternPaths p b ++ patternPaths p c
  -- `const X: T = e;` in a body is a `let` that binds `X`
  | .letS (.var _) _ b c => patternPaths p b ++ patternPaths p c
  | .letS a _ b c => patternPaths true a ++ patternPaths p b ++ patternPaths p c
  | .fn _ a _ b | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .mtch a b | .assign a b
  | .opAssign _ a b | .alt a b | .mcall a _ _ b | .range a b | .rep a b => patternPaths p a ++ patternPaths p b
  | .ite a b c => patternPaths p a ++ patternPaths p b ++ patternPaths p c
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .cast a _ | .tryE a | .blk a | .semi a | .ret a
  | .init _ a | .tup a | .arr a | .const _ _ a => patternPaths p a
  | .feature _ _ a => patternPaths p a
  | .nil | .int .. | .flt .. | .str _ | .bool _ | .brk | .cont | .wild | .ty .. | .structDecl .. => []

def fullName (x : String) : Bool := x == "None" || x == "Some" || (assoc x ctors).any (·.2.1 == x)

kernel_eq patterns_named :
  ((functions ++ constants).flatMap fun f => patternPaths false f.2).all fullName = true
kernel_eq patterns_found : ((functions ++ constants).flatMap fun f => patternPaths false f.2).length = 412

end GuardProof
