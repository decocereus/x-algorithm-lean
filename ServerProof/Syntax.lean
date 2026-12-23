import Bridge.Syntax

/-!
The parser for the request handlers in `home-mixer/server.rs` and `home-mixer/for_you_server.rs`.

It is `Bridge.step` with the additions below. Each new tree uses a name with a keyword, a space, `!` or `%`,
so no other Rust text can produce it.

| Rust | Tree |
| --- | --- |
| `async fn f(..) -> T` | `fn f`, with return type `ty "async" [T]` |
| `async { b }` | `call (var "async block") (blk b)` |
| `tokio::join!(a, b)` | `call (var "tokio::join!") [a, b]` |
| `info_span!(..)`, `format!(..)`, `tracing::info!(..)`, `tracing::warn!(..)` | `call (var "info_span!") args`, and so on |
| `name = e` and `%e` as an argument of those four | `init name e` and `call (var "%") [e]` |
| `S { f: p, mut g, h }` as a pattern | `struct "S"` with one `init` per field |
| `E::a` and `E::a(p)` as patterns, with a small letter | `path "E::a"` and `call (path "E::a") [p]`. A variable has no `::` |

`e.await` needs no addition: `Bridge.step` reads it as the field `await`, which cannot name a real field.
`Bridge.accepts` describes the limits of `Bridge.eval`, which is not used here. `ServerProof.eval` is stuck on
whatever it does not know, and every theorem about a run rules `stuck` out.
-/
namespace ServerProof
open Bridge

/-- The fields of a struct pattern, after `{`. -/
def patFields (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => do
    if ← opt (.p '}' ' ') then return .nil
    let isMut ← opt (.kw 2)
    let f ← ident
    let p ← (do
      if isMut then return Rs.bindMut f
      if ← opt (.p ':' ' ') then self .pat else return Rs.var f)
    if ← opt (.p ',' ' ') then
      let r ← patFields self n
      return .cons (.init f p) r
    eat (.p '}' ' ')
    return .cons (.init f p) .nil

/-- One argument of a logging or formatting macro. -/
def logArg (self : Mode → P Rs) : P Rs := fun ts =>
  let value : P Rs := do
    if ← opt (.p '%' ' ') then
      let e ← self (.expr 1 false)
      return .call (.var "%") (.cons e .nil)
    self (.expr 1 false)
  match ts with
  | .id f :: .p '=' ' ' :: r => (do let e ← value; return Rs.init f e) r
  | ts => value ts

/-- The arguments of such a macro, after `(`. -/
def logArgs (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => do
    if ← opt (.p ')' ' ') then return .nil
    let a ← logArg self
    if ← opt (.p ',' ' ') then
      let r ← logArgs self n
      return .cons a r
    eat (.p ')' ' ')
    return .cons a .nil

/-- A pattern with `::` names a constructor or constant, whatever its first letter is. -/
def pathPat : Rs → Rs
  | .var x => .path x
  | .call (.var f) ps => .call (.path f) ps
  | p => p

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .kw 26 :: .p '{' ' ' :: r => (do let b ← self .stmts; return Rs.call (.var "async block") (.blk b)) r
  | .unary _, .id "tokio" :: .p ':' ':' :: .id "join" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← self (.exprs ')'); return Rs.call (.var "tokio::join!") es) r
  | .unary _, .id "tracing" :: .p ':' ':' :: .id "info" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← logArgs self 100; return Rs.call (.var "tracing::info!") es) r
  | .unary _, .id "tracing" :: .p ':' ':' :: .id "warn" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← logArgs self 100; return Rs.call (.var "tracing::warn!") es) r
  | .unary _, .id "info_span" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← logArgs self 100; return Rs.call (.var "info_span!") es) r
  | .unary _, .id "format" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← logArgs self 100; return Rs.call (.var "format!") es) r
  | .patAlt .nil, .id s :: .p '{' ' ' :: r =>
    if isUpper s then (do let fs ← patFields self 100; return Rs.struct s fs .nil) r else .err ts
  | .patAlt .nil, .id s :: .p ':' ':' :: r => (do let p ← Bridge.step self (.patAlt .nil); return pathPat p) (.id s :: .p ':' ':' :: r)
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- The tree of a whole item: a function or a constant. -/
def tree (ts : List Tok) : Option Rs :=
  let (async, ts) := match skipVis ts with
    | .kw 26 :: r => (true, r)
    | ts => (false, ts)
  match item (parse fuel) ts with
  | .ok (.fn n ps t b) [] => some (.fn n ps (if async then .ty "async" (.cons t .nil) else t) b)
  | .ok (.const n t e) [] => if async then none else some (.const n t e)
  | _ => none

/-- Parse one Rust function or constant. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => tree ts

open Lean Elab Command Term Meta in
/-- `server_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "server_item " id:ident s:str : command => do
  let src := s.getString
  let some r := parseItem src | throwError "{id}: outside the Rust fragment"
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `src, levelParams := [], type := mkConst ``String
      value := mkStrLit src, hints := .abbrev, safety := .safe }
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``Rs
      value := toExpr r, hints := .abbrev, safety := .safe }
    enableRealizationsForConst n
    let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Rs) (mkConst n)
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rs)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``parseItem) (mkConst (n ++ `src))) some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

end ServerProof
