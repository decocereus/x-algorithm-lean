import Bridge.Syntax

/-!
What a filter does with its list of posts, read from the text of its `impl` block.

`readImpl` takes the text from `impl Filter<ScoredPostsQuery, PostCandidate> for X {` to the last brace. The lexer is `Bridge.lex`. The result has the type name `X`, the
name of the parameter that holds the posts, and a `Code`: the statements that touch the posts, in order, with the branches between them.

Everything else is kept as tokens. Such tokens are allowed only if `quiet` finds none of the variables that hold posts in them, apart from a shared borrow `&x` that is a
whole argument. They may not leave the function, and no macro is allowed in them except `vec!`, `format!` and `matches!`.

**What is not recognised is refused**: `readImpl` gives `none`. Nothing is skipped silently except what `Bridge.lex` drops, which is comments and lifetimes. There is no rule
that a filter keeps a sublist. `Code` can put removed posts back, and `Thin.lean` has to find out that a text does not.

Refused as well: an `impl` with any function besides `enable` and `filter`, so none of these types can replace `Filter::run`.
-/
namespace PartitionFilterProof
open Bridge (Tok)
set_option linter.unusedVariables false

/-- What stands where a list of posts is expected: a variable, or `vec![]` or `Vec::new()`. -/
inductive Slot
  | var (x : String)
  | empty
  deriving DecidableEq, Repr

/-- The part of a function body that touches posts. -/
inductive Code
  /-- Nothing more. The value is `()`. -/
  | unit
  /-- A statement that does not touch the posts. -/
  | skip (ts : List Tok)
  /-- `FilterResult::partition(x, p)` or `x.into_iter().partition(p)`. -/
  | split (x : String) (p : List Tok)
  /-- `FilterResult { kept: a, removed: b }` or `(a, b)`. -/
  | pair (a b : Slot)
  /-- A variable that holds such a pair. -/
  | held (x : String)
  | ret (c : Code)
  | seq (a k : Code)
  /-- `let (a, b) = e; k` -/
  | letTwo (a b : String) (e k : Code)
  /-- `let x = e; k` -/
  | letOne (x : String) (e k : Code)
  /-- `x = y` -/
  | set (x : String) (y : Slot)
  /-- `x.extend(y)` -/
  | extend (x : String) (y : Slot)
  | ite (c : List Tok) (t e : Code)
  deriving DecidableEq, Repr

/-- Whether a `return` of the function is in it. -/
def Code.returns : Code → Bool
  | .ret _ => true
  | .seq a k => a.returns || k.returns
  | .letTwo _ _ e k => e.returns || k.returns
  | .letOne _ e k => e.returns || k.returns
  | .ite _ t e => t.returns || e.returns
  | _ => false

/-! ## Tokens -/

/-- The rest after a fixed beginning. -/
def strip : List Tok → List Tok → Option (List Tok)
  | [], ts => some ts
  | _ :: _, [] => none
  | p :: ps, t :: ts => if p = t then strip ps ts else none

def opens : Tok → Bool
  | .p '(' _ => true
  | .p '[' _ => true
  | .p '{' _ => true
  | _ => false
def closes : Tok → Bool
  | .p ')' _ => true
  | .p ']' _ => true
  | .p '}' _ => true
  | _ => false

/-- Split at the first `stop` outside brackets, and drop it. `none` if a bracket that was open before closes first. The number counts open brackets. -/
def upto (stop : Tok) : Nat → List Tok → Option (List Tok × List Tok)
  | _, [] => none
  | 0, t :: ts =>
    if t = stop then some ([], ts)
    else if closes t then none
    else (upto stop (if opens t then 1 else 0) ts).map fun r => (t :: r.1, r.2)
  | n+1, t :: ts =>
    (upto stop (if opens t then n+2 else if closes t then n else n+1) ts).map fun r => (t :: r.1, r.2)

/-- An argument ends here. -/
def ends : List Tok → Bool
  | .p ',' _ :: _ => true
  | .p ')' _ :: _ => true
  | _ => false
def bang : List Tok → Bool
  | .p '!' ' ' :: _ => true
  | _ => false
def macros : List String := ["vec", "format", "matches"]

/-- **The tokens do not touch the posts.** `vars` are the variables that hold posts. A name of one of them may only occur as `&x` before `,` or `)`. `inner` allows `return`,
inside the closure of a partition. `unsafe`, `?`, other macros and local items are refused. The last flag says that `&` comes right before. -/
def quiet (vars : List String) (inner : Bool) : Bool → List Tok → Bool
  | _, [] => true
  | amp, t :: ts =>
    (match t with
      | .id x => (!vars.contains x || (amp && ends ts)) && (!bang ts || macros.contains x)
      | .kw k => k != 11 && k != 14 && k != 15 && k != 19 && k != 25 && (inner || k != 8)
      | .p '?' _ => false
      | _ => true) && quiet vars inner (decide (t = .p '&' ' ')) ts

/-- A closure with one parameter, without a comma outside brackets. -/
def closure (vars : List String) : List Tok → Bool
  | .p '|' ' ' :: ts => (upto (.p ',' ' ') 0 ts).isNone && quiet vars true false ts
  | _ => false

/-! ## Expressions -/

/-- A closing parenthesis and nothing after it. -/
def shut : List Tok := [.p ')' ' ']
def lastComma : List Tok := [.p ',' ' ']

def slot (ts : List Tok) : Option (Slot × List Tok) :=
  match strip [.id "Vec", .p ':' ':', .id "new", .p '(' ' ', .p ')' ' '] ts with
  | some r => some (.empty, r)
  | none => match strip [.id "vec", .p '!' ' ', .p '[' ' ', .p ']' ' '] ts with
    | some r => some (.empty, r)
    | none => match ts with
      | .id x :: r => some (.var x, r)
      | _ => none

/-- `f: x` or `f`, which means `f: f`. -/
def field : List Tok → Option (String × Slot × List Tok)
  | .id f :: .p ':' ' ' :: ts => (slot ts).map fun r => (f, r.1, r.2)
  | .id f :: ts => some (f, .var f, ts)
  | _ => none

/-- The two fields of a `FilterResult`, in either order. -/
def fields (ts : List Tok) : Option Code := do
  let (f, a, r) ← field ts
  let r ← strip [.p ',' ' '] r
  let (g, b, r) ← field r
  if r = [] ∨ r = lastComma then
    if f = "kept" ∧ g = "removed" then some (.pair a b)
    else if f = "removed" ∧ g = "kept" then some (.pair b a)
    else none
  else none

/-- What follows `if`: the condition, the first block, the second one if there is an `else`, and the rest. `else if` is refused. -/
def branch (ts : List Tok) : Option (List Tok × List Tok × Option (List Tok) × List Tok) := do
  let (c, r) ← upto (.p '{' ' ') 0 ts
  let (t, r) ← upto (.p '}' ' ') 0 r
  match r with
  | .kw 4 :: .p '{' ' ' :: r => do
    let (e, r) ← upto (.p '}' ' ') 0 r
    some (c, t, some e, r)
  | .kw 4 :: _ => none
  | r => some (c, t, none, r)

/-- A condition. `if`, `for`, `match`, `while` and `loop` have blocks of their own, so the `{` found would be the wrong one. -/
def condition (vars : List String) (c : List Tok) : Bool :=
  c != [] && quiet vars false false c && c.all fun t => t != .kw 3 && t != .kw 5 && t != .kw 6 && t != .kw 21 && t != .kw 22

/-- `block` reads the statements between two braces. -/
def branches (block : List String → List Tok → Option Code) (vars : List String) (ts : List Tok) : Option (Code × List Tok) := do
  let (c, t, e, r) ← branch ts
  if condition vars c then do
    let t ← block vars t
    let e ← match e with
      | some e => block vars e
      | none => some Code.unit
    some (.ite c t e, r)
  else none

/-- An expression that gives two lists of posts. -/
def value (block : List String → List Tok → Option Code) (vars : List String) (ts : List Tok) : Option Code :=
  match strip [.id "FilterResult", .p ':' ':', .id "partition", .p '(' ' '] ts with
  | some (.id x :: .p ',' ' ' :: r) => do
    let (p, r) ← upto (.p ')' ' ') 0 r
    if r = [] ∧ closure vars p = true then some (.split x p) else none
  | some _ => none
  | none => match strip [.id "FilterResult", .p '{' ' '] ts with
  | some r => do
    let (p, r) ← upto (.p '}' ' ') 0 r
    if r = [] then fields p else none
  | none => match strip [.id "tokio", .p ':' ':', .id "task", .p ':' ':', .id "block_in_place", .p '(' ' ', .p '|' '|', .p '{' ' '] ts with
  | some r => do
    -- The closure runs once, here, and gives its value. A `return` in it would leave the closure only.
    let (b, r) ← upto (.p '}' ' ') 0 r
    let c ← block vars b
    if r = shut ∧ c.returns = false then some c else none
  | none => match ts with
    | .kw 3 :: r => do
      let (c, r) ← branches block vars r
      if r = [] then some c else none
    | .p '(' ' ' :: r => do
      let (a, r) ← slot r
      let r ← strip [.p ',' ' '] r
      let (b, r) ← slot r
      if r = shut then some (.pair a b) else none
    | [.id x] => some (.held x)
    | .id x :: r => do
      let r ← strip [.p '.' ' ', .id "into_iter", .p '(' ' ', .p ')' ' ', .p '.' ' ', .id "partition", .p '(' ' '] r
      let (p, r) ← upto (.p ')' ' ') 0 r
      if r = [] ∧ closure vars p = true then some (.split x p) else none
    | _ => none

/-! ## Statements -/

/-- `x` or `mut x`. -/
def name : List Tok → Option (String × List Tok)
  | .kw 2 :: .id x :: ts => some (x, ts)
  | .id x :: ts => some (x, ts)
  | _ => none

/-- `(a, b) = e` or `(a, b): (Vec<_>, Vec<_>) = e`, after `let`. -/
def twoNames (ts : List Tok) : Option (String × String × List Tok) := do
  let r ← strip [.p '(' ' '] ts
  let (a, r) ← name r
  let r ← strip [.p ',' ' '] r
  let (b, r) ← name r
  let r ← strip [.p ')' ' '] r
  match strip [.p '=' ' '] r with
  | some e => some (a, b, e)
  | none => do
    let e ← strip [.p ':' ' ', .p '(' ' ', .id "Vec", .p '<' ' ', .id "_", .p '>' ' ', .p ',' ' ', .id "Vec", .p '<' ' ', .id "_", .p '>' ' ', .p ')' ' ', .p '=' ' '] r
    some (a, b, e)

/-- `x = y` or `x.extend(y)`. -/
def write : List Tok → Option Code
  | .id x :: .p '=' ' ' :: ts => do
    let (y, r) ← slot ts
    if r = [] then some (.set x y) else none
  | .id x :: .p '.' ' ' :: .id "extend" :: .p '(' ' ' :: ts => do
    let (y, r) ← slot ts
    if r = shut then some (.extend x y) else none
  | _ => none

def skipBlock (ts : List Tok) : Option (List Tok) := do
  let (_, r) ← upto (.p '{' ' ') 0 ts
  let (_, r) ← upto (.p '}' ' ') 0 r
  some r

/-- The rest after an `if` with all its branches, or after a `for`. -/
def after : Nat → List Tok → Option (List Tok)
  | 0, _ => none
  | n+1, ts => match ts with
    | .kw 3 :: r => do
      let r ← skipBlock r
      match r with
      | .kw 4 :: .kw 3 :: r => after n (.kw 3 :: r)
      | .kw 4 :: r => do
        let r ← strip [.p '{' ' '] r
        let (_, r) ← upto (.p '}' ' ') 0 r
        some r
      | r => some r
    | .kw 6 :: r => skipBlock r
    | _ => none

/-- An item, or something that continues the statement before. -/
def odd : Tok → Bool
  | .id x => ["use", "macro_rules", "type", "mod", "static", "enum", "trait", "union", "extern"].contains x
  | .p '.' _ => true
  | .p '?' _ => true
  | _ => false

/-- The statements of a block. `self` reads shorter ones. A new variable for posts may not hide an older one. -/
def step (self : List String → List Tok → Option Code) (vars : List String) (ts : List Tok) : Option Code :=
  match ts with
  | [] => some .unit
  | .kw 1 :: r => do
    let (d, k) ← upto (.p ';' ' ') 0 r
    if quiet vars false false d then (self vars k).map (Code.seq (Code.skip d))
    else match twoNames d with
      | some (a, b, e) =>
        if a = b ∨ vars.contains a = true ∨ vars.contains b = true then none
        else do
          let e ← value self vars e
          let k ← self (a :: b :: vars) k
          some (.letTwo a b e k)
      | none => do
        let (x, e) ← name d
        let e ← strip [.p '=' ' '] e
        if vars.contains x = true then none
        else do
          let e ← value self vars e
          let k ← self (x :: vars) k
          some (.letOne x e k)
  | .kw 8 :: r => match upto (.p ';' ' ') 0 r with
    | some (d, []) => (value self vars d).map Code.ret
    | some _ => none
    | none => (value self vars r).map Code.ret
  | .kw 3 :: r => do
    let k ← after ts.length ts
    let whole := ts.take (ts.length - k.length)
    if quiet vars false false whole then (self vars k).map (Code.seq (Code.skip whole))
    else do
      let (c, k) ← branches self vars r
      if k = [] then some c else (self vars k).map (Code.seq c)
  | .kw 6 :: _ => do
    let k ← after ts.length ts
    let whole := ts.take (ts.length - k.length)
    if quiet vars false false whole then (self vars k).map (Code.seq (Code.skip whole)) else none
  | t :: _ =>
    if odd t then none
    else match upto (.p ';' ' ') 0 ts with
      | some (d, k) =>
        if quiet vars false false d then (self vars k).map (Code.seq (Code.skip d))
        else do
          let c ← write d
          (self vars k).map (Code.seq c)
      | none => value self vars ts

def reader : Nat → List String → List Tok → Option Code
  | 0 => fun _ _ => none
  | n+1 => step (reader n)

/-- The statements of a body, whose posts are in `x`. -/
def readBody (x : String) (s : String) : Option Code := do
  let ts ← Bridge.lex (4 * Bridge.fuel) false s.toList
  reader 100 [x] ts

/-! ## The whole `impl` -/

/-- A filter as read: the type, the parameter with the posts, and the body of `filter`. -/
structure Read where
  name : String
  input : String
  body : Code
  deriving DecidableEq, Repr

structure Fn where
  name : String
  params : List Tok
  type : List Tok
  body : List Tok

/-- The functions of an `impl`. An attribute, a `const` or anything else is refused. -/
def functions : Nat → List Tok → Option (List Fn)
  | 0, _ => none
  | n+1, ts => match ts with
    | [] => some []
    | .kw 11 :: .id f :: .p '(' ' ' :: r => do
      let (ps, r) ← upto (.p ')' ' ') 0 r
      let (t, r) ← upto (.p '{' ' ') 0 r
      let (b, r) ← upto (.p '}' ' ') 0 r
      let fs ← functions n r
      some (⟨f, ps, t, b⟩ :: fs)
    | _ => none

def takesPosts : List Tok := [.p ':' ' ', .id "Vec", .p '<' ' ', .id "PostCandidate", .p '>' ' ', .p ',' ' ']
def givesPosts : List Tok := [.p '-' '>', .id "FilterResult", .p '<' ' ', .id "PostCandidate", .p '>' ' ']

/-- `&self, q: &ScoredPostsQuery, x: Vec<PostCandidate>,` gives `x`. -/
def input (ts : List Tok) : Option String := do
  let r ← strip [.p '&' ' ', .id "self", .p ',' ' '] ts
  let (_, r) ← name r
  let r ← strip [.p ':' ' ', .p '&' ' ', .id "ScoredPostsQuery", .p ',' ' '] r
  let (x, r) ← name r
  if r = takesPosts then some x else none

/-- **Read one `impl` block.** -/
def readImpl (s : String) : Option Read := do
  let ts ← Bridge.lex (4 * Bridge.fuel) false s.toList
  let r ← strip [.kw 19, .id "Filter", .p '<' ' ', .id "ScoredPostsQuery", .p ',' ' ', .id "PostCandidate", .p '>' ' ', .kw 6] ts
  let (t, r) ← name r
  let r ← strip [.p '{' ' '] r
  let (b, r) ← upto (.p '}' ' ') 0 r
  let fs ← functions 10 b
  if r = [] ∧ (fs.map (·.name) = ["filter"] ∨ fs.map (·.name) = ["enable", "filter"]) then do
    let f ← fs.getLast?
    let x ← input f.params
    if f.type = givesPosts then do
      let c ← reader 100 [x] f.body
      some ⟨t, x, c⟩
    else none
  else none
end PartitionFilterProof
