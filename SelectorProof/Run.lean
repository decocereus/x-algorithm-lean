import SelectorProof.Source
import SelectorProof.Context

/-! The parsed `sort` in its context. -/
namespace SelectorProof
open Bridge

/-- The parsed `Selector::sort` as a method. -/
def Link.sort {F : Type} (L : Link F) : List (Arg F) → Env F → Res F (Val F) := callFn L.ctx "Self" Src.sort

end SelectorProof
