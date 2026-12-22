import Bridge.Sort

/-!
What the parsed `sort` is linked against: the names it uses that `Bridge.Semantics` does not define.

`sort_by` and `sort_unstable_by` are parameters. The theorems assume of them only what the Rust
documentation promises, stated in `StableSort` and `UnstableSort`.
-/
namespace SelectorProof
open Bridge
variable {F : Type}

/-! ## The two library sorts -/

/-- A comparator on values. `none` means that it did not return an ordering. -/
abbrev Cmp (F : Type) := Val F → Val F → Option Ordering

/-- A library sort. `none` is a panic. -/
abbrev SortFn (F : Type) := Cmp F → List (Val F) → Option (List (Val F))

/-- The documented contract of `slice::sort_by`. If the comparator is a total order on the elements,
the result is the stable sort. If it is not, the sort may panic, and if it returns, the slice still
holds the same elements in an order that is not specified. -/
structure StableSort (S : SortFn F) : Prop where
  sorts : ∀ c l, totalOn c l = true → S c l = .some (l.mergeSort fun a b => c a b != .some .gt)
  keeps : ∀ c l l', S c l = .some l' → l'.Perm l

/-- The documented contract of `slice::sort_unstable_by`. As above, but equal elements may end up in
any order. -/
structure UnstableSort (U : SortFn F) : Prop where
  sorts : ∀ c l, totalOn c l = true →
    ∃ l', U c l = .some l' ∧ l'.Pairwise fun a b => (c a b != .some .gt) = true
  keeps : ∀ c l l', U c l = .some l' → l'.Perm l

/-- The meaning of a sort method. The comparator runs in the environment of the call. It must have no
side effect and return an ordering for every two elements, or the call is stuck. -/
def sortMeth (fm : FloatModel F) (S : SortFn F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ref l p), .fn true f], s => match readPl fm (l, p) s with
    | .some (.list vs) =>
      if vs.all fun a => vs.all fun b => (cmpOf f s a b).isSome then
        match S (cmpOf f s) vs with
        | .some us => match writePl fm (l, p) (.list us) s with
          | .some s' => .ok .unit s'
          | .none => .stuck "sort"
        | .none => .panic
      else .stuck "comparator"
    | _ => .stuck "sort"
  | _, _ => .stuck "sort"

/-! ## The other names -/

/-- `slice::swap`. It panics if an index is out of bounds. -/
def swapMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ref l p), .val a, .val b], s =>
    match readPl fm (l, p) s, idxOf a, idxOf b with
    | .some (.list vs), .some i, .some j => match vs[i]?, vs[j]? with
      | .some x, .some y => match writePl fm (l, p) (.list ((vs.set i y).set j x)) s with
        | .some s' => .ok .unit s'
        | .none => .stuck "swap"
      | _, _ => .panic
    | _, _, _ => .stuck "swap"
  | _, _ => .stuck "swap"

def isNanMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.flt x)], s => .ok (.bool (fm.nan x)) s
  | _, _ => .stuck "is_nan"

/-- `Ordering::then_with` runs its closure only on `Equal`. -/
def thenWithMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val v, .fn _ f], s => match toOrd v with
    | .some .eq => f [] s
    | .some _ => .ok v s
    | .none => .stuck "then_with"
  | _, _ => .stuck "then_with"

/-- `size_of::<C>()`. The parser drops the type argument. `sort` asks for no other size. -/
def sizeFn (size : Nat) : List (Arg F) → Env F → Res F (Val F)
  | [], s => .ok (usz size) s
  | _, _ => .stuck "size_of"

/-- What a `while` loop runs over: see `whileTree`. -/
def whileFn (fuel : Nat) : List (Arg F) → Env F → Res F (Val F)
  | [], s => .ok (.list (List.replicate fuel (.bool true) ++ [.bool false])) s
  | _, _ => .stuck "while"

/-- What `sort` runs against. `size` is `size_of::<C>()` and `score` is the implementor's method. -/
structure Link (F : Type) where
  fm : FloatModel F
  size : Nat
  fuel : Nat
  score : List (Arg F) → Env F → Res F (Val F)
  stable : SortFn F
  unstable : SortFn F

def Link.ctx (L : Link F) : Ctx F where
  fm := L.fm
  fns := [("mem::size_of", sizeFn L.size), ("while", whileFn L.fuel)]
  meths := [("score", false, L.score), ("sort_by", true, sortMeth L.fm L.stable),
    ("sort_unstable_by", true, sortMeth L.fm L.unstable), ("swap", true, swapMeth L.fm),
    ("is_nan", false, isNanMeth L.fm), ("then_with", false, thenWithMeth)]

/-- `&self`. The score method is a parameter, so nothing else reads it. -/
def me : Val F := .ctor "Self" []

/-- `enc` writes candidates as values and `score` is what the method returns for them, every time and
with no side effect. -/
structure Scored {C : Type} (L : Link F) (enc : C → Val F) (score : C → F) : Prop where
  value : ∀ c, isRef (enc c) = false
  score : ∀ c s, L.score [.val me, .val (enc c)] s = .ok (.flt (score c)) s

/-! ## Laws of floats -/

/-- What `f64` comparison must satisfy: NaN is unordered and the rest is totally preordered. -/
structure FloatLaws (fm : FloatModel F) : Prop where
  nan : ∀ x y, fm.nan x = true → fm.le x y = false ∧ fm.le y x = false
  total : ∀ x y, fm.nan x = false → fm.nan y = false → fm.le x y = true ∨ fm.le y x = true
  trans : ∀ x y z, fm.le x y = true → fm.le y z = true → fm.le x z = true

/-- `b` may follow `a` in a descending order. -/
def desc {C : Type} (fm : FloatModel F) (score : C → F) (a b : C) : Bool := fm.le (score b) (score a)

/-- Highest score first, ties in input order. -/
def descending {C : Type} (fm : FloatModel F) (score : C → F) (cs : List C) : List C :=
  cs.mergeSort (desc fm score)

/-- `partial_cmp(b, a).unwrap_or(Equal)`, the comparator of both sorts. -/
def scoreOrd (fm : FloatModel F) (x y : F) : Ordering := (Bridge.partialCmp fm y x).getD .eq

/-- The comparator of `sort_unstable_by`: by score, then by position. -/
def pairOrd (fm : FloatModel F) (a b : F × Nat) : Ordering :=
  if scoreOrd fm a.1 b.1 = .eq then compare a.2 b.2 else scoreOrd fm a.1 b.1

end SelectorProof
