import Lean

/-- Unfolds the interpreter on concrete syntax. -/
register_simp_attr rust

/-!
Concrete syntax for a fragment of Rust, defined inside Lean.

`parseItem : String → Option Rs` is an ordinary total Lean function: a lexer
followed by a fuelled recursive-descent parser. The `rust_item` command stores
the *source text* of an upstream item, evaluates the parser on it, and adds a
theorem `name.parses : parseItem name.src = some name` whose proof is checked by
the Lean kernel by running the parser. No external translator is trusted.

Constructs outside the fragment make the parser return `none`, so `rust_item`
fails. That includes syntax whose meaning `eval` would get wrong: see `accepts`.
Nothing is skipped silently except line comments, lifetimes, visibility and generic
parameter lists or `where` clauses of an item. An attribute outside those is refused.
`Refused.lean` checks this for the fields of a structure, and where a statement or a
`match` arm ends.
-/
namespace Bridge

/-- Two-character operators use both fields. One-character operators pad with a
space. `..=` is `.p '.' '='`. -/
inductive Tok
  | p (a b : Char)
  | id (s : String)
  | kw (k : Nat)
  | int (n : Nat) (suf : String)
  | flt (m e : Nat)
  | str (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- One recursive type holds expressions, patterns, types, statements and items.
Sequences use `nil` and `cons`, so there is no nested induction. -/
inductive Rs
  | nil
  | cons (h t : Rs)
  | int (n : Nat) (suf : String)
  /-- `m / 10^e` -/
  | flt (m e : Nat)
  | str (s : String)
  | bool (b : Bool)
  /-- A variable or function. A longer path keeps its last two segments. -/
  | var (x : String)
  /-- A constructor or constant, such as `None` or `ServedType::ForYou`. -/
  | path (p : String)
  | bin (op : String) (a b : Rs)
  | and (a b : Rs)
  | or (a b : Rs)
  | not (a : Rs)
  | neg (a : Rs)
  | addr (a : Rs)
  | addrMut (a : Rs)
  | deref (a : Rs)
  | field (a : Rs) (f : String)
  | index (a i : Rs)
  | call (f args : Rs)
  | mcall (r : Rs) (m : String) (targs args : Rs)
  | clos (ps body : Rs)
  | cast (a ty : Rs)
  | tryE (a : Rs)
  | ite (c t e : Rs)
  | letc (pat e : Rs)
  | mtch (e arms : Rs)
  | arm (pat guard body : Rs)
  | blk (ss : Rs)
  | semi (e : Rs)
  | letS (pat ty init els : Rs)
  | forE (pat it body : Rs)
  | ret (e : Rs)
  | brk
  | cont
  | assign (a b : Rs)
  | opAssign (op : String) (a b : Rs)
  | struct (name : String) (fields base : Rs)
  | init (f : String) (e : Rs)
  | range (lo hi : Rs)
  | tup (es : Rs)
  | arr (es : Rs)
  | rep (e n : Rs)
  | alt (a b : Rs)
  | wild
  | bindMut (x : String)
  | ty (name : String) (args : Rs)
  | fn (name : String) (params ret body : Rs)
  | param (pat ty : Rs)
  | const (name : String) (ty e : Rs)
  | structDecl (name : String) (fields : Rs)
  | feature (name : String) (ty default : Rs)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-! ## Lexer -/

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Keyword codes. -/
def kwOf : List Char → Option Nat
  | ['l','e','t'] => some 1
  | ['m','u','t'] => some 2
  | ['i','f'] => some 3
  | ['e','l','s','e'] => some 4
  | ['m','a','t','c','h'] => some 5
  | ['f','o','r'] => some 6
  | ['i','n'] => some 7
  | ['r','e','t','u','r','n'] => some 8
  | ['b','r','e','a','k'] => some 9
  | ['c','o','n','t','i','n','u','e'] => some 10
  | ['f','n'] => some 11
  | ['a','s'] => some 12
  | ['p','u','b'] => some 13
  | ['c','o','n','s','t'] => some 14
  | ['s','t','r','u','c','t'] => some 15
  | ['t','r','u','e'] => some 16
  | ['f','a','l','s','e'] => some 17
  | ['m','o','v','e'] => some 18
  | ['i','m','p','l'] => some 19
  | ['w','h','e','r','e'] => some 20
  | ['w','h','i','l','e'] => some 21
  | ['l','o','o','p'] => some 22
  | ['d','y','n'] => some 23
  | ['r','e','f'] => some 24
  | ['u','n','s','a','f','e'] => some 25
  | ['a','s','y','n','c'] => some 26
  | _ => none

def two : Char → Char → Bool
  | '-', '>' | '=', '>' | '=', '=' | '!', '=' | '<', '=' | '>', '=' | '&', '&'
  | '|', '|' | '.', '.' | ':', ':' | '+', '=' | '-', '=' | '*', '=' | '/', '='
  | '%', '=' => true
  | _, _ => false

def one (c : Char) : Bool :=
  "(){}[]<>=!&|+-*/%.,;:?#".toList.contains c

def spanC (f : Char → Bool) : List Char → List Char → List Char × List Char
  | acc, [] => (acc.reverse, [])
  | acc, c :: cs => if f c then spanC f (c :: acc) cs else (acc.reverse, c :: cs)

def digits (cs : List Char) (n : Nat) : Nat :=
  cs.foldl (fun n c => if c == '_' then n else 10 * n + (c.toNat - 48)) n

def countDigits (cs : List Char) : Nat := (cs.filter (· != '_')).length

def dropLine : List Char → List Char
  | [] => []
  | '\n' :: cs => cs
  | _ :: cs => dropLine cs

def isNum (c : Char) : Bool := c.isDigit || c == '_'

/-- Anything else after digits, as in `0x10`, is outside the fragment. -/
def suffixes : List String := ["", "u8", "u32", "u64", "u128", "usize", "i32", "i64", "f64"]

/-- Reads a number. `noFloat` holds right after a `.` token (`x.0.1`). -/
def lexNum (noFloat : Bool) (cs : List Char) : Option (Tok × List Char) :=
  let (ds, r) := spanC isNum [] cs
  let int :=
    let (suf, r) := spanC isIdChar [] r
    if suffixes.contains (String.ofList suf) then
      some (Tok.int (digits ds 0) (String.ofList suf), r) else none
  match r with
  | '.' :: d :: r' =>
    if noFloat || !d.isDigit then int else
      let (fs, r) := spanC isNum [] (d :: r')
      match r with
      | 'e' :: _ => none
      | _ => some (.flt (digits fs (digits ds 0)) (countDigits fs), r)
  | 'e' :: '-' :: r' =>
    let (es, r) := spanC isNum [] r'
    if es.isEmpty then none else some (.flt (digits ds 0) (digits es 0), r)
  | 'e' :: d :: r' =>
    let (es, r) := spanC isNum [] (d :: r')
    if es.isEmpty then none else some (.flt (digits ds 0 * 10 ^ digits es 0) 0, r)
  | _ => int

def lex : Nat → Bool → List Char → Option (List Tok)
  | 0, _, _ => none
  | _+1, _, [] => some []
  | n+1, dot, c :: cs =>
    if c == ' ' || c == '\n' || c == '\t' then lex n dot cs
    else if isIdStart c then
      let (w, r) := spanC isIdChar [] (c :: cs)
      let t := match kwOf w with | some k => Tok.kw k | none => .id (String.ofList w)
      (lex n false r).map (t :: ·)
    else if c.isDigit then
      match lexNum dot (c :: cs) with
      | some (t, r) => (lex n false r).map (t :: ·)
      | none => none
    else if c == '"' then
      let (w, r) := spanC (fun c => c != '"' && c != '\\') [] cs
      match r with
      | '"' :: r => (lex n false r).map (.str (String.ofList w) :: ·)
      | _ => none
    else if c == '\'' then
      -- Lifetimes are dropped. Character literals are outside the fragment.
      let (w, r) := spanC isIdChar [] cs
      match w, r with
      | [], _ => none
      | _, '\'' :: _ => none
      | _, _ => lex n false r
    else match c, cs with
      | '/', '/' :: r => lex n false (dropLine r)
      -- Block comments nest in Rust. They are outside the fragment.
      | '/', '*' :: _ => none
      | '.', '.' :: '=' :: r => (lex n false r).map (.p '.' '=' :: ·)
      | c, d :: r =>
        if two c d then (lex n false r).map (.p c d :: ·)
        else if one c then (lex n (c == '.') (d :: r)).map (.p c ' ' :: ·)
        else none
      | c, [] => if one c then some [.p c ' '] else none

/-! ## Parser -/

/-- `err` keeps the remaining tokens for diagnostics only. -/
inductive PR (α : Type)
  | ok (a : α) (rest : List Tok)
  | err (at_ : List Tok)

abbrev P (α : Type) := List Tok → PR α

@[inline] def P.bind {α β} (p : P α) (f : α → P β) : P β := fun ts =>
  match p ts with
  | .ok a r => f a r
  | .err e => .err e

instance : Monad P where
  pure a := fun ts => .ok a ts
  bind := P.bind

def fail {α} : P α := .err
def eat (t : Tok) : P Unit
  | [] => .err []
  | u :: r => if u = t then .ok () r else .err (u :: r)
def ident : P String
  | .id s :: r => .ok s r
  | ts => .err ts
/-- Consume `t` if it is next. -/
def opt (t : Tok) : P Bool
  | [] => .ok false []
  | u :: r => if u = t then .ok true r else .ok false (u :: r)
def peek (t : Tok) : P Bool
  | [] => .ok false []
  | u :: r => .ok (decide (u = t)) (u :: r)

inductive Mode
  | expr (prec : Nat) (noStruct : Bool)
  | binr (lhs : Rs) (prec : Nat) (noStruct : Bool)
  | unary (noStruct : Bool)
  | post (e : Rs)
  | exprs (close : Char)
  | pat
  | patAlt (l : Rs)
  | pats (close : Char)
  | patBar
  | ty
  | tys (close : Char)
  | stmts
  | arms
  | inits (name : String) (acc : Rs)
  | params
  | fields
  | block

def Rs.app : Rs → Rs → Rs
  | .cons h t, b => .cons h (t.app b)
  | _, b => b

def isUpper (s : String) : Bool :=
  match s.toList with
  | c :: _ => c.isUpper
  | [] => false

/-- Skip a balanced `<…>` group after its opening bracket. -/
def skipAngles : Nat → List Tok → PR Unit
  | _, [] => .err []
  | d, t :: r =>
    if t = .p '<' ' ' then skipAngles (d+1) r
    else if t = .p '>' ' ' then (match d with | 0 => .ok () r | d+1 => skipAngles d r)
    else skipAngles d r

def skipTo (t : Tok) : List Tok → PR Unit
  | [] => .err []
  | u :: r => if u = t then .ok () (u :: r) else skipTo t r

/-- A path after its first segment. Keeps the last two segments, so
`std::mem::replace` reads `mem::replace`, and drops generic arguments. -/
def pathTail : Nat → Option String → String → P (String × String)
  | 0, _, _ => fail
  | n+1, prev, s => fun ts => match ts with
    | .p ':' ':' :: .id t :: r => pathTail n (some s) t r
    | .p ':' ':' :: .p '<' ' ' :: r =>
      (match skipAngles 0 r with
       | .ok _ r => pathTail n prev s r
       | .err e => .err e)
    | ts => .ok (match prev with | none => s | some p => p ++ "::" ++ s, s) ts

/-- Names of types, constructors and constants become `path`. Variables and
functions become `var`. Rust's naming lints make the first letter decide. -/
def mkPath (p : String × String) : Rs :=
  if isUpper p.2 then .path p.1 else .var p.1

def binOp : Tok → Option (String × Nat)
  | .p '|' '|' => some ("||", 3)
  | .p '&' '&' => some ("&&", 4)
  | .p '=' '=' => some ("==", 5)
  | .p '!' '=' => some ("!=", 5)
  | .p '<' ' ' => some ("<", 5)
  | .p '>' ' ' => some (">", 5)
  | .p '<' '=' => some ("<=", 5)
  | .p '>' '=' => some (">=", 5)
  | .p '+' ' ' => some ("+", 7)
  | .p '-' ' ' => some ("-", 7)
  | .p '*' ' ' => some ("*", 8)
  | .p '/' ' ' => some ("/", 8)
  | .p '%' ' ' => some ("%", 8)
  | _ => none

def mkBin (op : String) (prec : Nat) (a b : Rs) : Rs :=
  match prec with
  | 3 => .or a b
  | 4 => .and a b
  | _ => .bin op a b

def assignOp : Tok → Option String
  | .p '+' '=' => some "+"
  | .p '-' '=' => some "-"
  | .p '*' '=' => some "*"
  | .p '/' '=' => some "/"
  | .p '%' '=' => some "%"
  | _ => none

/-- Tokens after which a range has no upper bound. -/
def endsRange : List Tok → Bool
  | .p ')' _ :: _ | .p ']' _ :: _ | .p ',' _ :: _ | .p '{' _ :: _ | .p '}' _ :: _
  | .p ';' _ :: _ | [] => true
  | _ => false

def peekEnd : P Bool := fun ts => .ok (endsRange ts) ts

/-- An `if`, `match`, `for` or block. As a statement, or as the body of a `match` arm, Rust ends it at
its `}`. See `blockEnd`. -/
def blockLike : List Tok → Bool
  | .kw 3 :: _ | .kw 5 :: _ | .kw 6 :: _ | .p '{' _ :: _ => true
  | _ => false

/-- What still belongs to it after that `}`: a method, a field or `?`. A `(`, `[`, operator or range
starts the next statement, or the pattern of the next arm. -/
def continues : List Tok → Bool
  | .p '.' ' ' :: _ | .p '?' _ :: _ => true
  | _ => false

/-- A prefix operator, closure, `return`, `break` or `continue`. A method, call or index after it belongs
to its operand, so `return { x }.f()` returns `{ x }.f()`. -/
def prefixed : List Tok → Bool
  | .p '!' _ :: _ | .p '-' _ :: _ | .p '*' _ :: _ | .p '&' _ :: _ | .p '|' _ :: _
  | .kw 8 :: _ | .kw 9 :: _ | .kw 10 :: _ | .kw 18 :: _ => true
  | _ => false

/-- A `match` after its keyword, up to its `}`. -/
def matchE (self : Mode → P Rs) : P Rs := do
  let e ← self (.expr 1 true); eat (.p '{' ' ')
  let arms ← self .arms; return Rs.mtch e arms

/-- What `blockLike` accepts, where Rust ends it at its `}`, and whether it did end there. If a method, field
or `?` continued it, then it needs a `;` or `,` like any other expression. -/
def blockEnd (self : Mode → P Rs) : P (Rs × Bool) := do
  let e ← (fun ts => match ts with
    -- `unary` would read a `(` or `[` after the `}` as a call or an index
    | .kw 5 :: r => matchE self r
    | ts => self (.unary false) ts : P Rs)
  fun ts => if continues ts then (do let e ← self (.post e); let e ← self (.binr e 1 false); return (e, false)) ts
    else .ok (e, true) ts

/-- One unfolding of the grammar. `self` parses strict sub-phrases. -/
def step (self : Mode → P Rs) : Mode → P Rs
  | .expr p ns => do
    let ts ← fun ts => PR.ok ts ts
    match ts with
    | .p '.' '.' :: _ => do
      eat (.p '.' '.')
      if ← peekEnd then return Rs.range .nil .nil
      let hi ← self (.expr 3 ns)
      return Rs.range .nil hi
    | _ => do
      let l ← self (.unary ns)
      self (.binr l p ns)
  | .binr l p ns => fun ts => match ts with
    | [] => .ok l []
    | t :: r =>
      match binOp t with
      | some (op, q) =>
        if q < p then .ok l ts else
          (do let b ← self (.expr (q+1) ns)
              self (.binr (mkBin op q l b) p ns)) r
      | none => match assignOp t with
        | some op => if 1 < p then .ok l ts else
            (do let b ← self (.expr 1 ns); return Rs.opAssign op l b) r
        | none => match t with
          | .kw 12 => if 9 < p then .ok l ts else
            (do let t ← self .ty; self (.binr (.cast l t) p ns)) r
          | .p '=' ' ' => if 1 < p then .ok l ts else
            (do let b ← self (.expr 1 ns); return Rs.assign l b) r
          | .p '.' '.' => if 2 < p then .ok l ts else
            (do if ← peekEnd then return Rs.range l .nil
                let h ← self (.expr 3 ns)
                return Rs.range l h) r
          | _ => .ok l ts
  | .unary ns => fun ts => match ts with
    | .p '!' ' ' :: r => (do let e ← self (.unary ns); return Rs.not e) r
    | .p '-' ' ' :: r => (do let e ← self (.unary ns); return Rs.neg e) r
    | .p '*' ' ' :: r => (do let e ← self (.unary ns); return Rs.deref e) r
    | .p '&' ' ' :: .kw 2 :: r => (do let e ← self (.unary ns); return Rs.addrMut e) r
    | .p '&' ' ' :: r => (do let e ← self (.unary ns); return Rs.addr e) r
    | .p '&' '&' :: r => (do let e ← self (.unary ns); return Rs.addr (.addr e)) r
    | .p '|' '|' :: r => (do let b ← self (.expr 1 ns); return Rs.clos .nil b) r
    | .p '|' ' ' :: r =>
      (do let ps ← self .patBar; let b ← self (.expr 1 ns); return Rs.clos ps b) r
    | .kw 8 :: r =>
      (do if ← peekEnd then return Rs.ret (.tup .nil)
          let e ← self (.expr 1 ns); return Rs.ret e) r
    | .kw 9 :: r => .ok .brk r
    | .kw 10 :: r => .ok .cont r
    | .kw 1 :: r =>
      (do let p ← self .pat; eat (.p '=' ' '); let e ← self (.expr 5 true)
          return Rs.letc p e) r
    | .kw 3 :: r =>
      (do let c ← self (.expr 1 true)
          let t ← self .block
          if ← opt (.kw 4) then
            if ← peek (.kw 3) then
              let e ← self (.unary ns); return Rs.ite c t e
            let e ← self .block; return Rs.ite c t e
          return Rs.ite c t (.tup .nil)) r
    | .kw 5 :: r =>
      (do let e ← matchE self; self (.post e)) r
    | .kw 6 :: r =>
      (do let p ← self .pat; eat (.kw 7); let e ← self (.expr 1 true)
          let b ← self .block; return Rs.forE p e b) r
    | .kw 16 :: r => .ok (.bool true) r
    | .kw 17 :: r => .ok (.bool false) r
    | .p '{' ' ' :: r => (do let b ← self .stmts; return Rs.blk b) r
    | .int n s :: r => self (.post (.int n s)) r
    | .flt m e :: r => self (.post (.flt m e)) r
    | .str s :: r => self (.post (.str s)) r
    | .p '(' ' ' :: r =>
      (do if ← opt (.p ')' ' ') then return ← self (.post (.tup .nil))
          let e ← self (.expr 1 false)
          -- `(e)` is grouping and `(e,)` is a tuple
          if ← opt (.p ')' ' ') then return ← self (.post e)
          eat (.p ',' ' ')
          let es ← self (.exprs ')')
          self (.post (.tup (.cons e es)))) r
    | .p '[' ' ' :: r => (do let es ← self (.exprs ']'); self (.post es)) r
    | .id x :: .p '!' ' ' :: r =>
      if x = "vec" then
        (do eat (.p '[' ' '); let es ← self (.exprs ']'); self (.post es)) r
      else if x = "matches" then
        (do eat (.p '(' ' '); let e ← self (.expr 1 false); eat (.p ',' ' ')
            let p ← self .pat; let _ ← opt (.p ',' ' '); eat (.p ')' ' ')
            return Rs.mtch e (.cons (.arm p .nil (.bool true))
              (.cons (.arm .wild .nil (.bool false)) .nil))) r
      else .err ts
    | .id x :: r =>
      (do let p ← pathTail 8 none x
          if !ns && isUpper p.2 then
            if ← opt (.p '{' ' ') then
              let s ← self (.inits p.1 .nil)
              return ← self (.post s)
          self (.post (mkPath p))) r
    | ts => .err ts
  | .post e => fun ts => match ts with
    | .p '?' ' ' :: r => self (.post (.tryE e)) r
    | .p '[' ' ' :: r =>
      (do let i ← self (.expr 1 false); eat (.p ']' ' '); self (.post (.index e i))) r
    | .p '(' ' ' :: r =>
      (do let as ← self (.exprs ')')
          self (.post (.call e (match as with | .arr a => a | a => a)))) r
    | .p '.' ' ' :: .int n _ :: r => self (.post (.field e (toString n))) r
    | .p '.' ' ' :: .id m :: .p ':' ':' :: .p '<' ' ' :: r =>
      (do let ts ← self (.tys '>'); eat (.p '(' ' ')
          let as ← self (.exprs ')'); self (.post (.mcall e m ts as))) r
    | .p '.' ' ' :: .id m :: .p '(' ' ' :: r =>
      (do let as ← self (.exprs ')'); self (.post (.mcall e m .nil as))) r
    | .p '.' ' ' :: .id f :: r => self (.post (.field e f)) r
    | ts => .ok e ts
  | .exprs c => do
    -- `]` wraps the result: `[a, b]` is `arr`, `[e; n]` is `rep`
    let wrap := fun es => if c = ']' then Rs.arr es else es
    if ← opt (.p c ' ') then return wrap .nil
    let e ← self (.expr 1 false)
    if c = ']' then
      if ← opt (.p ';' ' ') then
        let n ← self (.expr 1 false); eat (.p ']' ' ')
        return Rs.rep e n
    if ← opt (.p ',' ' ') then
      let r ← self (.exprs c)
      match r with
      | .arr r => return Rs.arr (.cons e r)
      | r => return Rs.cons e r
    eat (.p c ' ')
    return wrap (.cons e .nil)
  | .pat => do let p ← self (.patAlt .nil); self (.patAlt p)
  | .patAlt l => fun ts => match l, ts with
    | .nil, .p '|' ' ' :: r => self (.patAlt .nil) r
    -- `&mut x` copies out of a reference, which `bindPat` would not do
    | .nil, .p '&' ' ' :: .kw 2 :: _ => .err ts
    | .nil, .p '&' ' ' :: r => self (.patAlt .nil) r
    | .nil, .p '&' '&' :: r => self (.patAlt .nil) r
    | .nil, .kw 2 :: .id x :: r => .ok (.bindMut x) r
    | .nil, .kw 16 :: r => .ok (.bool true) r
    | .nil, .kw 17 :: r => .ok (.bool false) r
    | .nil, .int n s :: r => .ok (.int n s) r
    | .nil, .str s :: r => .ok (.str s) r
    | .nil, .p '(' ' ' :: r =>
      (do if ← opt (.p ')' ' ') then return Rs.tup .nil
          let p ← self .pat
          if ← opt (.p ')' ' ') then return p
          eat (.p ',' ' ')
          let ps ← self (.pats ')')
          return Rs.tup (.cons p ps)) r
    | .nil, .p '[' ' ' :: r => (do let ps ← self (.pats ']'); return Rs.arr ps) r
    | .nil, .id x :: r =>
      if x = "_" then .ok .wild r else
      (do let p ← pathTail 8 none x
          if ← opt (.p '(' ' ') then
            let ps ← self (.pats ')')
            return Rs.call (mkPath p) ps
          return mkPath p) r
    | .nil, ts => .err ts
    | l, .p '|' ' ' :: r => (do let p ← self (.patAlt .nil); self (.patAlt (.alt l p))) r
    | l, ts => .ok l ts
  | .pats c => do
    if ← opt (.p c ' ') then return Rs.nil
    let p ← self .pat
    if ← opt (.p ',' ' ') then let r ← self (.pats c); return Rs.cons p r
    eat (.p c ' ')
    return Rs.cons p .nil
  | .patBar => do
    -- closure parameters, separated by commas and closed by `|`
    let p ← self (.patAlt .nil)
    if ← opt (.p ':' ' ') then let _ ← self .ty
    if ← opt (.p ',' ' ') then let r ← self .patBar; return Rs.cons p r
    eat (.p '|' ' ')
    return Rs.cons p .nil
  | .ty => fun ts => match ts with
    | .p '&' ' ' :: .kw 2 :: r => (do let t ← self .ty; return Rs.addrMut t) r
    | .p '&' ' ' :: r => (do let t ← self .ty; return Rs.addr t) r
    | .kw 19 :: r => (do let t ← self .ty; return Rs.ty "impl" (.cons t .nil)) r
    | .kw 23 :: r => (do let t ← self .ty; return Rs.ty "dyn" (.cons t .nil)) r
    | .p '(' ' ' :: r => (do let ts ← self (.tys ')'); return Rs.tup ts) r
    | .p '[' ' ' :: r =>
      (do let t ← self .ty
          if ← opt (.p ';' ' ') then
            let n ← self (.expr 1 false); eat (.p ']' ' '); return Rs.rep t n
          eat (.p ']' ' '); return Rs.arr (.cons t .nil)) r
    | .id x :: r =>
      (do let (p, _) ← pathTail 8 none x
          if ← opt (.p '<' ' ') then let ts ← self (.tys '>'); return Rs.ty p ts
          if ← opt (.p '(' ' ') then
            let ts ← self (.tys ')')
            if ← opt (.p '-' '>') then
              let r ← self .ty; return Rs.ty p (.cons (.tup ts) (.cons r .nil))
            return Rs.ty p (.cons (.tup ts) .nil)
          return Rs.ty p .nil) r
    | ts => .err ts
  | .tys c => do
    if ← opt (.p c ' ') then return Rs.nil
    let t ← self .ty
    -- `Item = u64` in a bound
    let t ← (do if ← opt (.p '=' ' ') then self .ty else return t)
    if ← opt (.p ',' ' ') then let r ← self (.tys c); return Rs.cons t r
    eat (.p c ' ')
    return Rs.cons t .nil
  | .block => do eat (Tok.p '{' ' '); let b ← self .stmts; return Rs.blk b
  | .stmts => fun ts => match ts with
    | .p '}' ' ' :: r => .ok .nil r
    | .p ';' ' ' :: r => self .stmts r
    | .kw 1 :: r =>
      (do let p ← self .pat
          let t ← (do if ← opt (.p ':' ' ') then self .ty else return Rs.nil)
          let i ← (do if ← opt (.p '=' ' ') then self (.expr 1 false) else return Rs.nil)
          let e ← (do if ← opt (.kw 4) then self .block else return Rs.nil)
          eat (.p ';' ' ')
          let r ← self .stmts
          return Rs.cons (.letS p t i e) r) r
    | ts =>
      (do let (e, ended) ← (if blockLike ts then blockEnd self else do
            let e ← self (.unary false)
            let e ← (if prefixed ts then return e else self (.post e))
            let e ← self (.binr e 1 false); return (e, false))
          if ← opt (.p ';' ' ') then
            let r ← self .stmts; return Rs.cons (.semi e) r
          if ← peek (Tok.p '}' ' ') then
            let r ← self .stmts; return Rs.cons e r
          if ended then
            let r ← self .stmts; return Rs.cons e r
          fail) ts
  | .arms => do
    if ← opt (.p '}' ' ') then return Rs.nil
    let p ← self .pat
    let g ← (do if ← opt (.kw 3) then self (.expr 1 true) else return Rs.nil)
    eat (.p '=' '>')
    let e ← fun ts => if blockLike ts then (do let (e, _) ← blockEnd self; return e) ts else self (.expr 1 false) ts
    let _ ← opt (.p ',' ' ')
    let r ← self .arms
    return Rs.cons (.arm p g e) r
  | .inits name acc => do
    if ← opt (.p '}' ' ') then return Rs.struct name acc .nil
    if ← opt (.p '.' '.') then
      let b ← self (.expr 1 false); let _ ← opt (.p ',' ' '); eat (.p '}' ' ')
      return Rs.struct name acc b
    let f ← ident
    let e ← (do if ← opt (.p ':' ' ') then self (.expr 1 false) else return Rs.var f)
    if ← opt (.p ',' ' ') then
      return ← self (.inits name (acc.app (.cons (.init f e) .nil)))
    eat (.p '}' ' ')
    return Rs.struct name (acc.app (.cons (.init f e) .nil)) .nil
  | .params => fun ts => match ts with
    | .p ')' ' ' :: r => .ok .nil r
    | ts =>
      (do let p ← ((fun ts => match ts with
            | .p '&' ' ' :: .kw 2 :: .id "self" :: r =>
              .ok (.param (.var "self") (.addrMut (.ty "Self" .nil))) r
            | .p '&' ' ' :: .id "self" :: r =>
              .ok (.param (.var "self") (.addr (.ty "Self" .nil))) r
            | .kw 2 :: .id "self" :: r => .ok (.param (.bindMut "self") (.ty "Self" .nil)) r
            | .id "self" :: r => .ok (.param (.var "self") (.ty "Self" .nil)) r
            | ts => (do let p ← self .pat; eat (.p ':' ' '); let t ← self .ty
                        return Rs.param p t) ts) : P Rs)
          if ← opt (.p ',' ' ') then let r ← self .params; return Rs.cons p r
          eat (.p ')' ' ')
          return Rs.cons p .nil) ts
  | .fields => fun ts => match ts with
    | .p '}' ' ' :: r => .ok .nil r
    | .kw 13 :: r => self .fields r
    | ts =>
      -- `ident` refuses an attribute here, since `cfg` could remove the field
      (do let f ← ident; eat (.p ':' ' '); let t ← self .ty
          if ← opt (.p ',' ' ') then
            let r ← self .fields; return Rs.cons (.param (.var f) t) r
          eat (.p '}' ' '); return Rs.cons (.param (.var f) t) .nil) ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Visibility and qualifiers in front of an item. -/
def skipVis : List Tok → List Tok
  | .kw 13 :: .p '(' ' ' :: .id _ :: .p ')' ' ' :: r => r
  | .kw 13 :: r => r
  | ts => ts

def item (self : Mode → P Rs) : P Rs := fun ts => match skipVis ts with
  | .kw 11 :: .id name :: r =>
    (do if ← opt (.p '<' ' ') then skipAngles 0
        eat (.p '(' ' ')
        let ps ← self .params
        let t ← (do if ← opt (.p '-' '>') then self .ty else return Rs.tup .nil)
        if ← opt (.kw 20) then skipTo (.p '{' ' ')
        let b ← self .block
        return Rs.fn name ps t b) r
  | .kw 14 :: .id name :: r =>
    (do eat (.p ':' ' '); let t ← self .ty; eat (.p '=' ' ')
        let e ← self (.expr 1 false); eat (.p ';' ' ')
        return Rs.const name t e) r
  | .kw 15 :: .id name :: r =>
    (do if ← opt (.p '<' ' ') then skipAngles 0
        eat (.p '{' ' '); let fs ← self .fields; return Rs.structDecl name fs) r
  | .id "param" :: .p '!' ' ' :: .p '(' ' ' :: .id name :: r =>
    (do eat (.p ',' ' '); let t ← self .ty; eat (.p ',' ' ')
        let _ ← self (.expr 1 false); eat (.p ',' ' ')
        let e ← self (.expr 1 false); let _ ← opt (.p ',' ' ')
        eat (.p ')' ' '); eat (.p ';' ' ')
        return Rs.feature name t e) r
  | ts => .err ts

def items (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => fun ts => match ts with
    | [] => .ok .nil []
    | ts => (do let i ← item self; let r ← items self n; return Rs.cons i r) ts

/-! ## Restrictions

The grammar accepts more than `eval` models. `accepts` rejects the rest, so an
item that relies on it is not parsed at all. These rules are syntactic and refuse
some harmless programs.

**Mutable borrows.** `eval` holds a `&mut` parameter as a value that is written
back on return, and any other `&mut` as the stack position of what it borrows.
Neither may be stored, returned or passed on, because a copy would miss later
writes and a position means nothing in another function. So a borrow may only be

* created as an argument of a function or method that writes it back, or as the
  whole right side of a `let`, `if let` or `match`,
* used through its name: `*r`, `r.f`, `r[i]`, or `r.m()` where `m` borrows `r`.

**Constructors** are not resolved here. `eval` is stuck on a name it does not
know: see `variants` in `Semantics.lean`. -/

/-- Everything `f` finds in `e` and below it. -/
def gather {α : Type} (f : Rs → List α) (e : Rs) : List α :=
  f e ++ match e with
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .clos a b
  | .cast a b | .letc a b | .mtch a b | .assign a b | .opAssign _ a b | .struct _ a b
  | .range a b | .rep a b | .alt a b => gather f a ++ gather f b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a
  | .semi a | .ret a | .init _ a | .tup a | .arr a => gather f a
  | .mcall a _ _ b => gather f a ++ gather f b
  | .ite a b d | .arm a b d | .forE a b d => gather f a ++ gather f b ++ gather f d
  | .letS a _ b d => gather f a ++ gather f b ++ gather f d
  | _ => []

def isMutRef : Rs → Bool
  | .addrMut _ => true
  | _ => false

def anyOf (p : Rs → Bool) : Rs → Bool
  | .cons h t => p h || anyOf p t
  | _ => false

def allOf (p : Rs → Bool) : Rs → Bool
  | .cons h t => p h && allOf p t
  | _ => true

/-- A type that `eval` represents. `f32` has no model of its own. -/
def okTy : Rs → Bool
  | .ty n as => n != "f32" && okTy as
  | .cons a b | .rep a b => okTy a && okTy b
  | .addr t | .addrMut t | .tup t | .arr t => okTy t
  | _ => true

/-- A type that mentions `&mut`. -/
def hasMutRef : Rs → Bool
  | .addrMut _ => true
  | .addr t | .ty _ t | .tup t | .arr t => hasMutRef t
  | .cons a b | .rep a b => hasMutRef a || hasMutRef b
  | _ => false

/-- `&mut` below the top of a type, as in `Option<&mut T>` or `impl FnMut(&mut T)`. -/
def nestsMutRef : Rs → Bool
  | .addrMut t => hasMutRef t
  | t => hasMutRef t

def vecTy : Rs → Bool
  | .ty n _ => n == "Vec"
  | _ => false

/-- Types that fix what `collect`, `sum` and `partition` build. -/
def okTarget (m : String) (t : Rs) : Bool :=
  match t with
  | .ty n _ =>
    if m == "collect" then (["Vec", "HashSet", "FxHashSet"] : List String).contains n
    else if m == "sum" then
      (["f64", "u8", "u32", "u64", "u128", "usize", "i32", "i64"] : List String).contains n
    else false
  | .tup ts => m == "partition" && allOf vecTy ts
  | _ => false

/-! ### Names -/

/-- Library methods that `eval` implements, by whether they change their receiver.
`library_names` in `SemanticsAudit.lean` compares both lists with its tables. -/
def readNames : List String :=
  ["iter", "into_iter", "copied", "cloned", "clone", "collect", "to_vec", "as_ref", "len",
   "is_empty", "is_some", "is_none", "unwrap", "expect", "unwrap_or", "unwrap_or_else",
   "is_some_and", "is_none_or", "or_else", "and_then", "map_or", "map", "filter", "filter_map",
   "any", "all", "find", "find_map", "position", "partition", "fold", "enumerate", "zip",
   "chain", "take", "first", "contains", "sum", "max", "min", "clamp", "powf", "is_finite",
   "cmp", "partial_cmp", "total_cmp", "then", "get"]
def writeNames : List String :=
  ["push", "insert", "extend", "append", "split_off", "next", "entry", "get_mut",
   "split_at_mut", "sort_by", "extract_if"]

def libName (m : String) : Bool := readNames.contains m || writeNames.contains m

/-- Methods that return a `&mut` into their receiver, or something holding one. -/
def lendNames : List String := ["entry", "get_mut", "split_at_mut"]

/-- Library methods that only borrow their receiver. The others take it by value,
and `&mut I` is an iterator itself: `r.take(2)` would advance what `r` borrows. -/
def borrowsSelf (m : String) : Bool :=
  writeNames.contains m || (["iter", "clone", "to_vec", "as_ref", "len", "is_empty", "is_some",
    "is_none", "first", "contains", "is_finite", "get"] : List String).contains m

/-- An expression whose value is, or holds, a new mutable borrow. -/
def lends : Rs → Bool
  | .addrMut _ => true
  | .mcall _ m _ _ => lendNames.contains m
  | _ => false

/-- The variables a pattern binds. -/
def patVars : Rs → List String
  | .var x | .bindMut x => [x]
  | .cons a b | .alt a b => patVars a ++ patVars b
  | .call _ a | .tup a | .arr a => patVars a
  | .arm p _ _ => patVars p
  | .param p _ => patVars p
  | _ => []

def isBinder : Rs → Bool
  | .var _ | .bindMut _ => true
  | _ => false

/-- Every variable bound in a body, and whether it is known to be a `Vec`. -/
def binders : Rs → List (String × Bool) := gather fun
  | .letS p ty i _ =>
    let vec := isBinder p && (vecTy ty || (ty == .nil && match i with
      | .arr _ | .rep .. => true
      | _ => false))
    (patVars p).map (·, vec)
  | .letc p _ | .forE p _ _ | .arm p _ _ | .clos p _ => (patVars p).map (·, false)
  | _ => []

/-- Names that the `if let`s of a condition bind to a mutable borrow. -/
def condBorrows : Rs → List String := gather fun
  | .letc p e => if lends e then patVars p else []
  | _ => []

/-- Names of the parameters whose type satisfies `p`. -/
def namesOf (p : Rs → Bool) : Rs → List String
  | .cons (.param x t) r => if p t then patVars x ++ namesOf p r else namesOf p r
  | .cons _ r => namesOf p r
  | _ => []

/-! ### Untyped `collect` -/

/-- Fields that `eval` may take for a `Vec` without seeing the declaration.
`Self` is `FilterResult`: its only use here is `FilterResult::partition`.
`Bridge.partition_fields` checks one declaration in Lean and
`checks/SemanticsAudit.py` compares both with upstream. -/
def vecFields : List (String × String) :=
  [("Self", "kept"), ("Self", "removed"), ("FilterResult", "kept"), ("FilterResult", "removed"),
   ("ValueScores", "weighted"), ("ValueScores", "scores")]

/-- Whether `x` occurs in `e` other than as the whole value of a field in
`vecFields`. `s` is the structure whose fields are being read. -/
def usedElsewhere (x s : String) : Rs → Bool
  | .var y => x == y
  | .init f (.var y) => x == y && !vecFields.contains (s, f)
  | .struct n a b => usedElsewhere x n a || usedElsewhere x "" b
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .clos a b
  | .cast a b | .letc a b | .mtch a b | .assign a b | .opAssign _ a b
  | .range a b | .rep a b | .alt a b => usedElsewhere x s a || usedElsewhere x s b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a
  | .semi a | .ret a | .init _ a | .tup a | .arr a => usedElsewhere x s a
  | .mcall a _ b d | .ite a b d | .arm a b d | .forE a b d =>
    usedElsewhere x s a || usedElsewhere x s b || usedElsewhere x s d
  | .letS a b d e => usedElsewhere x s a || usedElsewhere x s b || usedElsewhere x s d ||
    usedElsewhere x s e
  | _ => false

/-- `let x = it.collect();` where `x` is only stored in fields listed in `vecFields`.
Its type is then that of the field, a `Vec`. The embedded code does this twice: in
`FilterResult::partition` and in `compute_value_scores_with_adjustment`. -/
def fieldLet (h r : Rs) : Rs :=
  match h with
  | .letS (.var x) .nil _ _ => if usedElsewhere x "" r then .nil else .ty "Vec" .nil
  | _ => .nil

/-! ### The check -/

/-- What becomes of the value of an expression. -/
inductive Use
  /-- It may be stored, returned or passed on. -/
  | value
  /-- It is matched against a pattern at once. -/
  | bind
  /-- It is dropped or dereferenced at once. -/
  | drop
  /-- It is an argument that the callee writes back. -/
  | arg
  deriving DecidableEq

structure Scope where
  /-- `&mut` parameters, which `eval` holds by value. -/
  muts : List String := []
  /-- Other names bound to a mutable borrow. -/
  refs : List String := []
  /-- All parameters. Calling one runs a closure, which is an effect. -/
  params : List String := []
  /-- Names bound in the body. -/
  locals : List String := []
  /-- Locals and parameters that can only be a `Vec`. -/
  vecs : List String := []
  ret : Rs := .nil
  /-- Inside a closure that Rust runs later, or not at all. -/
  lazy : Bool := false
  /-- Parameters of the lazy closures around the expression. -/
  inner : List String := []
  use : Use := .value
  /-- The arms being read match on a mutable borrow. -/
  lent : Bool := false

/-- The scope of the variables of `p`, bound to a mutable borrow or to a value. -/
def Scope.bind (c : Scope) (p : Rs) (lent : Bool) : Scope :=
  let xs := patVars p
  { c with
    muts := c.muts.filter (!xs.contains ·)
    refs := if lent then xs ++ c.refs else c.refs.filter (!xs.contains ·) }

/-- The scope after the condition `e` held. -/
def Scope.after (c : Scope) (e : Rs) : Scope := { c with refs := condBorrows e ++ c.refs }

def Scope.as (c : Scope) (u : Use) : Scope := { c with use := u }
def Scope.v (c : Scope) : Scope := c.as .value

def borrowed (c : Scope) : Rs → Bool
  | .var x => c.muts.contains x || c.refs.contains x
  | _ => false

def rootIn (xs : List String) : Rs → Bool
  | .var x => xs.contains x
  | .deref a | .field a _ | .index a _ => rootIn xs a
  | _ => false

/-- An expression that `place` can follow. -/
def isPlace : Rs → Bool
  | .var _ => true
  | .deref a | .field a _ | .index a _ => isPlace a
  | _ => false

/-- Writes nothing and calls no unknown method. `extract_if` hands its closure a
`&mut T`, of which `eval` has only the value. -/
def quiet (e : Rs) : Bool := (gather (fun
  | .assign .. | .opAssign .. | .addrMut _ => [()]
  | .mcall _ m _ _ => if readNames.contains m then [] else [()]
  | _ => []) e).isEmpty

/-- `Default::default()` has a type that `eval` cannot see. -/
def defaultCall : Rs := .call (.var "Default::default") .nil

/-- A constant of the current type, which `eval` cannot look up. -/
def okPath (p : String) : Bool := p.toList.take 6 != "Self::".toList

def okPat (p : Rs) : Bool := (gather (fun
  | .path p => if okPath p then [] else [()]
  | _ => []) p).isEmpty

/-- A borrow made by a method must be taken apart: `x = m.get_mut(k)` would leave
one inside an `Option`. -/
def okBind (p e : Rs) : Bool := isMutRef e || !lends e || !isBinder p

/-- `t` is the type expected of the expression, or `nil` if not known here. -/
def ok (c : Scope) (t : Rs) : Rs → Bool
  | .var x => !borrowed c (.var x)
  | .path p => okPath p
  | .cons h .nil => ok c t h
  | .cons h r => ok c (match h with | .arm .. => t | h => fieldLet h r) h &&
    ok (match h with | .letS p _ i _ => c.bind p (lends i) | _ => c) t r
  | .addrMut a => (c.use == .bind || c.use == .arg) && isPlace a &&
    (match a with | .var _ => true | a => ok c.v .nil a)
  | .addr a => (match a with | .var x => !c.refs.contains x | a => ok c.v .nil a)
  | .deref a => (match a with | .var _ => true | a => ok (c.as .drop) .nil a)
  | .field a _ => (match a with | .var _ => true | a => ok c.v .nil a)
  | .index a b => (match a with | .var _ => true | a => ok c.v .nil a) && ok c.v .nil b
  | .and a b => ok c.v .nil a && ok (c.v.after a) .nil b
  | .or a b | .range a b | .rep a b | .bin _ a b => ok c.v .nil a && ok c.v .nil b
  | .not a | .neg a | .tryE a | .tup a | .arr a | .init _ a => ok c.v .nil a
  | .semi a => ok (c.as .drop) .nil a
  | .cast a t => ok c.v .nil a && okTy t
  | .call f as => match f with
    | .path _ => ok c.v .nil as
    | .var g =>
      -- a local name hides the function or closure of that name
      !c.locals.contains g &&
      -- a closure could run in the wrong environment, or too early
      (if c.params.contains g then !c.lazy && ok c.v .nil as
      else if g == "FxHashMap::with_capacity_and_hasher" then match as with
        | .cons n (.cons d .nil) => d == defaultCall && ok c.v .nil n
        | _ => false
      else g != "Default::default" &&
        -- a library function such as `iter::once` would store the borrow
        ok (if g == "mem::replace" || !g.toList.contains ':' then c.as .arg else c.v) .nil as)
    | _ => false
  | .mcall r m targs as =>
    let c' := c.v
    targs == .nil &&
    -- `collect` and `sum` build what the context asks for
    (if m == "collect" || m == "sum" || m == "partition" then okTarget m t else true) &&
    -- lazy: must be consumed at once
    m != "extract_if" &&
    -- these advance a stored iterator, which `eval` would not do
    (if (["any", "all", "find", "find_map", "position"] : List String).contains m then
      match r with | .mcall .. => true | .call .. => true | _ => false else true) &&
    (!borrowed c r || !libName m || borrowsSelf m) &&
    (!lendNames.contains m || c.use == .bind) &&
    -- `VacantEntry::insert` returns a `&mut`
    (m != "insert" || c.use == .drop || !rootIn c.refs r) &&
    -- an unknown method may take `&mut self`. On a temporary `eval` is then stuck.
    (!c.lazy || libName m || !isPlace r || rootIn c.inner r) &&
    ok { c' with
      use := if m == "append" || !libName m then .arg else .value
      lazy := c.lazy ||
        (["map", "filter", "filter_map", "find_map", "sort_by"] : List String).contains m } .nil as &&
    (match r with
    | .var _ => true
    | .mcall r' "extract_if" .nil as' => m == "collect" && isPlace r' && quiet as' &&
      (match r' with | .var _ => true | r' => ok c' .nil r') && ok c' .nil as'
    | r => ok c' .nil r)
  | .clos ps b => okPat ps && ok { c.v.bind ps false with
      ret := .nil, inner := if c.lazy then c.inner ++ patVars ps else [] } .nil b
  | .ite a b e => ok c.v .nil a && ok (c.v.after a) t b && ok c.v t e
  | .letc p e => okPat p && okBind p e && ok (c.as .bind) .nil e
  | .mtch e as => allOf (fun | .arm p _ _ => okBind p e | _ => false) as &&
    ok (c.as .bind) .nil e && ok { c.v with lent := lends e } t as
  | .arm p g b =>
    let c' := { c.v.bind p c.lent with lent := false }
    okPat p && ok c' .nil g && ok (c'.after g) t b
  | .blk ss => ok c.v t ss
  | .letS p ty i e => okPat p && okTy ty && !nestsMutRef ty && okBind p i &&
    ok (c.as .bind) (if ty == .nil then t else ty) i && ok c.v .nil e
  | .forE p i b => okPat p && ok (c.v.bind p (lends i)) .nil b && (match i with
    -- iterating over `&mut it` would advance the iterator `it`
    | .addrMut a => (match a with | .var x => c.vecs.contains x | _ => false)
    | i => ok c.v .nil i)
  | .ret a => ok c.v c.ret a
  | .assign a b | .opAssign _ a b => isPlace a && ok c.v .nil b &&
    (match a with | .var _ => true | a => ok c.v .nil a)
  | .struct _ fs b => ok c.v .nil fs && (b == defaultCall || ok c.v .nil b)
  | _ => true

def paramTys : Rs → Bool
  | .cons (.param _ t) r => okTy t && !nestsMutRef t && paramTys r
  | _ => true

def scopeOf (ps rt b : Rs) : Scope :=
  let bs := binders b ++ (namesOf vecTy ps).map (·, true) ++ (namesOf (!vecTy ·) ps).map (·, false)
  { muts := namesOf isMutRef ps
    params := namesOf (fun _ => true) ps
    locals := (binders b).map (·.1)
    vecs := (bs.map (·.1)).filter fun x => bs.all fun y => y.1 != x || y.2
    ret := rt }

def accepts : Rs → Bool
  | .fn _ ps rt b => paramTys ps && okTy rt && !hasMutRef rt && ok (scopeOf ps rt b) rt b
  | .const _ t e | .feature _ t e => okTy t && ok {} t e
  | .cons a b => accepts a && accepts b
  | _ => true

def fuel : Nat := 20000

def parseItemD (s : String) : Except String Rs :=
  match lex (4 * fuel) false s.toList with
  | none => .error "lexer"
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if accepts r then .ok r else .error "a restriction in `accepts`"
    | .ok _ ts => .error s!"trailing {repr (ts.take 12)}"
    | .err ts => .error s!"at {repr (ts.take 12)}"

/-- Parse one Rust item. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if accepts r then some r else none
    | _ => none

def parseItems (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match items (parse fuel) 1000 ts with
    | .ok r [] => if accepts r then some r else none
    | _ => none

/-! ## Commands -/

open Lean Elab Command Term Meta in
/-- `rust_item f "…"` adds `f.src`, its syntax tree `f`, and `f.parses`. The
last is a definitional equality, so the kernel itself runs the parser. -/
def addParsed (name : Name) (src : String) (many : Bool) : CommandElabM Unit := do
  let r ← match many with
    | false => match parseItemD src with
      | .ok r => pure r
      | .error e => throwError "{name}: outside the Rust fragment, {e}"
    | true => match parseItems src with
      | some r => pure r
      | none => throwError "{name}: outside the Rust fragment"
  let ns ← getCurrNamespace
  let n := ns ++ name
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `src, levelParams := [], type := mkConst ``String
      value := mkStrLit src, hints := .abbrev, safety := .safe }
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``Rs
      value := toExpr r, hints := .abbrev, safety := .safe }
    let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Rs) (mkConst n)
    let lhs := mkApp (mkConst (if many then ``parseItems else ``parseItem)) (mkConst (n ++ `src))
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rs)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt lhs some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

open Lean Elab Command in
elab "rust_item " n:ident s:str : command => addParsed n.getId s.getString false
open Lean Elab Command in
elab "rust_items " n:ident s:str : command => addParsed n.getId s.getString true

open Lean Elab Command Term Meta in
/-- Add the defining equations of each function to the `rust` simp set, so it
unfolds on a constructor and stays folded on a variable. -/
elab "rust_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [rust] $(mkIdent (`_root_ ++ e))))

end Bridge
