import Lean

/-- One step of the evaluator on concrete syntax. -/
register_simp_attr py

/-!
A parser for a fragment of Python, defined inside Lean.

`parseModule : String → Option Py` is a total function: a lexer that tracks indentation, then a
fuelled recursive-descent parser. The `python_source` command stores the text of an upstream file or
excerpt, runs the parser on it, and adds a theorem `name.parses : parseModule name.src = some name`.
The kernel checks that theorem by running the parser, so no external translator is trusted.

Anything outside the fragment makes the parser return `none`: `while`, `try`, `with`, `async`, `del`,
`global`, `yield`, chained comparisons, `f`-strings, escapes, starred arguments, generator
expressions, semicolons, line continuations, tabs. Only comments and blank lines are skipped.
Annotations and decorators are kept in the tree. checks/PythonBridge.py compares each tree with the
one CPython builds.
-/
namespace PythonBridge

inductive Tok
  /-- Operators of one or two characters. One character pads with a space. -/
  | p (a b : Char)
  | id (s : String)
  | kw (k : Nat)
  | int (n : Nat)
  /-- `m / 10^e` -/
  | flt (m e : Nat)
  | str (s : String)
  | ell
  | newline
  | indent
  | dedent
  deriving DecidableEq, Repr, Inhabited

/-- One recursive type for expressions, statements and lists of them. `nil` also marks an absent part. -/
inductive Py
  | nil
  | cons (h t : Py)
  | int (n : Nat)
  | flt (m e : Nat)
  | str (s : String)
  | none
  | bool (b : Bool)
  | ell
  | name (x : String)
  | un (op : String) (a : Py)
  | bin (op : String) (a b : Py)
  | cmp (op : String) (a b : Py)
  | and (a b : Py)
  | or (a b : Py)
  /-- `a if c else b` -/
  | ite (c a b : Py)
  | attr (a : Py) (f : String)
  | sub (a i : Py)
  | slice (lo hi step : Py)
  | tup (es : Py)
  | lst (es : Py)
  /-- A list of `kv`. -/
  | dict (es : Py)
  | kv (k v : Py)
  | call (f args : Py)
  /-- A keyword argument. -/
  | kwarg (x : String) (e : Py)
  | lam (ps body : Py)
  /-- `[elt for x in it]` -/
  | comp (elt x it : Py)
  | assign (target e : Py)
  | annot (target ty e : Py)
  | aug (op : String) (target e : Py)
  | expr (e : Py)
  | ret (e : Py)
  | raise (e : Py)
  | assert (c msg : Py)
  | pass
  | ifs (c t e : Py)
  | fors (x it body : Py)
  | fn (name : String) (ps ret body : Py)
  | param (x : String) (ty dflt : Py)
  /-- A bare `*`: later parameters are keyword-only. -/
  | star
  | cls (name : String) (bases body : Py)
  | deco (e item : Py)
  /-- `import path as x`. The path is reversed: `jax.numpy` is `["numpy", "jax"]`. -/
  | imp (path : List String) (as : Option String)
  /-- `from path import x as y, …`, a list of `impName`. -/
  | impFrom (path : List String) (names : Py)
  | impName (x : String) (as : Option String)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-! ## Lexer -/

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Every Python keyword has a code, so none can be read as a name. Codes 90 and up are unsupported. -/
def kwOf : List Char → Option Nat
  | ['F','a','l','s','e'] => some 1
  | ['N','o','n','e'] => some 2
  | ['T','r','u','e'] => some 3
  | ['a','n','d'] => some 4
  | ['a','s'] => some 5
  | ['a','s','s','e','r','t'] => some 6
  | ['c','l','a','s','s'] => some 7
  | ['d','e','f'] => some 8
  | ['e','l','i','f'] => some 9
  | ['e','l','s','e'] => some 10
  | ['f','o','r'] => some 11
  | ['f','r','o','m'] => some 12
  | ['i','f'] => some 13
  | ['i','m','p','o','r','t'] => some 14
  | ['i','n'] => some 15
  | ['i','s'] => some 16
  | ['l','a','m','b','d','a'] => some 17
  | ['n','o','t'] => some 18
  | ['o','r'] => some 19
  | ['p','a','s','s'] => some 20
  | ['r','a','i','s','e'] => some 21
  | ['r','e','t','u','r','n'] => some 22
  | ['a','s','y','n','c'] | ['a','w','a','i','t'] | ['b','r','e','a','k']
  | ['c','o','n','t','i','n','u','e'] | ['d','e','l'] | ['e','x','c','e','p','t']
  | ['f','i','n','a','l','l','y'] | ['g','l','o','b','a','l'] | ['n','o','n','l','o','c','a','l']
  | ['t','r','y'] | ['w','h','i','l','e'] | ['w','i','t','h'] | ['y','i','e','l','d'] => some 90
  | _ => .none

def two : Char → Char → Bool
  | '*', '*' | '/', '/' | '=', '=' | '!', '=' | '<', '=' | '>', '=' | '-', '>' | '+', '=' | '-', '='
  | '*', '=' | '/', '=' | '<', '<' | '>', '>' | ':', '=' | '@', '=' | '|', '=' | '&', '=' | '%', '='
  | '^', '=' => true
  | _, _ => false

def one : Char → Bool
  | '(' | ')' | '[' | ']' | '{' | '}' | '<' | '>' | '=' | '|' | '&' | '~' | '+' | '-' | '*' | '/'
  | '%' | '.' | ',' | ':' | '@' => true
  | _ => false

def spanC (f : Char → Bool) : List Char → List Char → List Char × List Char
  | acc, [] => (acc.reverse, [])
  | acc, c :: cs => if f c then spanC f (c :: acc) cs else (acc.reverse, c :: cs)

def digits (cs : List Char) (n : Nat) : Nat :=
  cs.foldl (fun n c => if c == '_' then n else 10 * n + (c.toNat - 48)) n

def isNum (c : Char) : Bool := c.isDigit || c == '_'

/-- The exponent of a float: its sign and digits. -/
def expo : List Char → Option (Bool × Nat × List Char)
  | 'e' :: '-' :: cs => match spanC isNum [] cs with
    | ([], _) => .none
    | (ds, r) => some (true, digits ds 0, r)
  | 'e' :: '+' :: cs | 'e' :: cs => match spanC isNum [] cs with
    | ([], _) => .none
    | (ds, r) => some (false, digits ds 0, r)
  | cs => some (false, 0, cs)

def mkFlt (m places : Nat) : Bool × Nat → Tok
  | (true, x) => .flt m (places + x)
  | (false, x) => if x ≤ places then .flt m (places - x) else .flt (m * 10 ^ (x - places)) 0

/-- A number that starts at a digit. A letter straight after it is an error. -/
def number (cs : List Char) : Option (Tok × List Char) :=
  let (ds, r) := spanC isNum [] cs
  let res := match r with
    | '.' :: r => match spanC isNum [] r with
      | (fs, r) => (expo r).map fun (neg, x, r) =>
        (mkFlt (digits fs (digits ds 0)) (fs.filter (· != '_')).length (neg, x), r)
    | 'e' :: _ => (expo r).map fun (neg, x, r) => (mkFlt (digits ds 0) 0 (neg, x), r)
    | _ => some (.int (digits ds 0), r)
  match res with
  | some (t, c :: r) => if isIdStart c || c == '.' then .none else some (t, c :: r)
  | r => r

/-- A one-line string without escapes. -/
def string (q : Char) : List Char → List Char → Option (List Char × List Char)
  | _, [] => .none
  | acc, c :: cs =>
    if c == q then some (acc.reverse, cs)
    else if c == '\\' || c == '\n' then .none
    else string q (c :: acc) cs

def skipLine : List Char → List Char
  | [] => []
  | '\n' :: cs => '\n' :: cs
  | _ :: cs => skipLine cs

/-- Close indentation levels down to `k`. `none` if no open level is `k`. -/
def dedents (k : Nat) : List Nat → Option (List Tok × List Nat)
  | [] => .none
  | t :: st => if k == t then some ([], t :: st)
    else if k < t then (dedents k st).map fun (ts, st) => (.dedent :: ts, st) else .none

/-- `depth` counts open brackets, inside which newlines are plain space. `st` holds the open
indentation levels. The first line sets the lowest, so a method can be read without its class. -/
def lex : Nat → (start : Bool) → (depth : Nat) → List Nat → List Char → Option (List Tok)
  | 0, _, _, _, _ => .none
  | n+1, true, d, st, cs =>
    let (sp, r) := spanC (· == ' ') [] cs
    match r with
    | [] => some (st.drop 1 |>.map fun _ => .dedent)
    | '\n' :: r => lex n true d st r
    | '#' :: r => lex n true d st (skipLine r)
    | r => match st with
      | [] => lex n false d [sp.length] r
      | t :: st' =>
        if t < sp.length then (lex n false d (sp.length :: t :: st') r).map (.indent :: ·)
        else match dedents sp.length st with
          | some (ts, st) => (lex n false d st r).map (ts ++ ·)
          | .none => .none
  | n+1, false, d, st, cs => match cs with
    | [] => if d == 0 then some (.newline :: (st.drop 1 |>.map fun _ => .dedent)) else .none
    | '\n' :: r => if d == 0 then (lex n true d st r).map (.newline :: ·) else lex n false d st r
    | ' ' :: r => lex n false d st r
    | '#' :: r => lex n false d st (skipLine r)
    | '.' :: '.' :: '.' :: r => (lex n false d st r).map (.ell :: ·)
    | c :: r =>
      if isIdStart c then
        let (w, r) := spanC isIdChar [] (c :: r)
        if (match r with | '"' :: _ => true | '\'' :: _ => true | _ => false) then .none else
          let t := match kwOf w with | some k => .kw k | .none => .id (String.ofList w)
          (lex n false d st r).map (t :: ·)
      else if c.isDigit then match number (c :: r) with
        | some (t, r) => (lex n false d st r).map (t :: ·)
        | .none => .none
      else if c == '"' || c == '\'' then match string c [] r with
        -- `""` right before another quote starts a triple-quoted string
        | some ([], c' :: r) => if c' == c then .none else (lex n false d st (c' :: r)).map (.str "" :: ·)
        | some (s, r) => (lex n false d st r).map (.str (String.ofList s) :: ·)
        | .none => .none
      else match r with
        | [] => if one c then (lex n false (d - 1) st []).map (.p c ' ' :: ·) else .none
        | c' :: r' =>
          if two c c' then (lex n false d st r').map (.p c c' :: ·)
          else if one c then
            let d := if c == '(' || c == '[' || c == '{' then d + 1
              else if c == ')' || c == ']' || c == '}' then d - 1 else d
            (lex n false d st r).map (.p c ' ' :: ·)
          else .none

/-! ## Parser -/

inductive R (α : Type)
  | ok (a : α) (rest : List Tok)
  | err (at_ : List Tok)

def P (α : Type) := List Tok → R α

instance : Monad P where
  pure a := fun ts => .ok a ts
  bind p f := fun ts => match p ts with
    | .ok a ts => f a ts
    | .err ts => .err ts

def fail : P α := fun ts => .err ts
def eat (t : Tok) : P Unit := fun ts => match ts with
  | t' :: r => if t' == t then .ok () r else .err ts
  | [] => .err ts
def opt (t : Tok) : P Bool := fun ts => match ts with
  | t' :: r => if t' == t then .ok true r else .ok false ts
  | [] => .ok false ts
def peek : P (Option Tok) := fun ts => .ok ts.head? ts
def ident : P String := fun ts => match ts with
  | .id s :: r => .ok s r
  | ts => .err ts
def skip : P Unit := fun ts => .ok () ts.tail

inductive Mode
  /-- A conditional expression or lambda. -/
  | test
  /-- A binary expression whose operators bind at least this tightly. -/
  | bin (k : Nat)
  | unary
  /-- Extend a left operand while the next operator binds at least this tightly. -/
  | more (k : Nat) (left : Py)
  | postfix (e : Py)
  /-- Comma separated: call arguments, elements, dict entries, subscripts. Ends at the token. -/
  | args (close : Tok)
  | elems (close : Tok)
  | entries
  | subs
  /-- An expression, or a tuple written without brackets. -/
  | tests
  | testsTail
  | params (close : Tok)
  | lamParams
  | block
  | stmts
  | stmt
  | elses
  | names (close : Tok)

/-- Binary operators: precedence and name. Comparisons and `not` are handled apart. -/
def binop : Tok → Option (Nat × String)
  | .p '|' ' ' => some (5, "|")
  | .p '&' ' ' => some (7, "&")
  | .p '<' '<' => some (8, "<<")
  | .p '>' '>' => some (8, ">>")
  | .p '+' ' ' => some (9, "+")
  | .p '-' ' ' => some (9, "-")
  | .p '*' ' ' => some (10, "*")
  | .p '/' ' ' => some (10, "/")
  | .p '/' '/' => some (10, "//")
  | .p '%' ' ' => some (10, "%")
  | .p '@' ' ' => some (10, "@")
  | _ => .none

/-- Read a comparison operator, if there is one. -/
def cmpop : P (Option String) := fun ts => match ts with
  | .p '<' ' ' :: r => .ok (some "<") r
  | .p '>' ' ' :: r => .ok (some ">") r
  | .p '<' '=' :: r => .ok (some "<=") r
  | .p '>' '=' :: r => .ok (some ">=") r
  | .p '=' '=' :: r => .ok (some "==") r
  | .p '!' '=' :: r => .ok (some "!=") r
  | .kw 15 :: r => .ok (some "in") r
  | .kw 18 :: .kw 15 :: r => .ok (some "not in") r
  | .kw 16 :: .kw 18 :: r => .ok (some "is not") r
  | .kw 16 :: r => .ok (some "is") r
  | ts => .ok .none ts

def augop : Tok → Option String
  | .p '+' '=' => some "+"
  | .p '-' '=' => some "-"
  | .p '*' '=' => some "*"
  | .p '/' '=' => some "/"
  | _ => .none

/-- What may stand left of `=`: a name, an attribute, a subscript, or a tuple of names. -/
def isTarget : Py → Bool
  | .name _ | .attr _ _ | .sub _ _ => true
  | .tup es => go es
  | _ => false
where go : Py → Bool
  | .cons (.name _) r => go r
  | .nil => true
  | _ => false

def dotted : Nat → P (List String)
  | 0 => fail
  | n+1 => do
    let x ← ident
    if ← opt (.p '.' ' ') then return (← dotted n) ++ [x] else return [x]

def asName : P (Option String) := do
  if ← opt (.kw 5) then return some (← ident) else return .none

def step (self : Mode → P Py) : Mode → P Py
  | .test => do
    if ← opt (.kw 17) then
      let ps ← self .lamParams
      return .lam ps (← self .test)
    let a ← self (.bin 1)
    if ← opt (.kw 13) then
      let c ← self (.bin 1); eat (.kw 10)
      return .ite c a (← self .test)
    return a
  | .bin k => do
    if k ≤ 3 && (← opt (.kw 18)) then
      let a ← self (.bin 3)
      self (.more k (.un "not" a))
    else self (.more k (← self .unary))
  | .unary => do
    match ← peek with
    | some (.p '-' ' ') => skip; return .un "-" (← self .unary)
    | some (.p '+' ' ') => skip; return .un "+" (← self .unary)
    | some (.p '~' ' ') => skip; return .un "~" (← self .unary)
    | some t =>
      let a ← (match t with
        | .int n => do skip; return .int n
        | .flt m e => do skip; return .flt m e
        | .str s => do skip; return .str s
        | .id x => do skip; return .name x
        | .kw 1 => do skip; return .bool false
        | .kw 2 => do skip; return .none
        | .kw 3 => do skip; return .bool true
        | .ell => do skip; return .ell
        | .p '(' ' ' => do
          skip
          if ← opt (.p ')' ' ') then return .tup .nil
          let e ← self .tests; eat (.p ')' ' '); return e
        | .p '[' ' ' => do
          skip
          if ← opt (.p ']' ' ') then return .lst .nil
          let e ← self .test
          if ← opt (.kw 11) then
            let x ← ident; eat (.kw 15)
            let it ← self (.bin 1); eat (.p ']' ' ')
            return .comp e (.name x) it
          if ← opt (.p ',' ' ') then return .lst (.cons e (← self (.elems (.p ']' ' '))))
          eat (.p ']' ' '); return .lst (.cons e .nil)
        | .p '{' ' ' => do skip; return .dict (← self .entries)
        | _ => fail : P Py)
      let a ← self (.postfix a)
      if ← opt (.p '*' '*') then return .bin "**" a (← self .unary) else return a
    | .none => fail
  | .more k a => do
    match (← peek).bind binop with
    | some (j, op) =>
      if k ≤ j then
        skip
        let b ← self (.bin (j + 1))
        self (.more k (.bin op a b))
      else return a
    | .none =>
      -- a tighter level leaves the operator to an outer one
      if 4 < k then return a
      match ← cmpop with
      | some op =>
        let b ← self (.bin 5)
        match ← cmpop with
        | some _ => fail
        | .none => self (.more (min k 3) (.cmp op a b))
      | .none =>
        if k ≤ 2 && (← opt (.kw 4)) then
          let b ← self (.bin 3); self (.more k (.and a b))
        else if k ≤ 1 && (← opt (.kw 19)) then
          let b ← self (.bin 2); self (.more k (.or a b))
        else return a
  | .postfix e => do
    if ← opt (.p '.' ' ') then self (.postfix (.attr e (← ident)))
    else if ← opt (.p '(' ' ') then self (.postfix (.call e (← self (.args (.p ')' ' ')))))
    else if ← opt (.p '[' ' ') then self (.postfix (.sub e (← self .subs)))
    else return e
  | .args c => do
    if ← opt c then return .nil
    let e ← self .test
    let e ← (do
      if ← opt (.p '=' ' ') then
        match e with
        | .name x => return .kwarg x (← self .test)
        | _ => fail
      else return e : P Py)
    if ← opt (.p ',' ' ') then return .cons e (← self (.args c))
    eat c; return .cons e .nil
  | .elems c => do
    if ← opt c then return .nil
    let e ← self .test
    if ← opt (.p ',' ' ') then return .cons e (← self (.elems c))
    eat c; return .cons e .nil
  | .entries => do
    if ← opt (.p '}' ' ') then return .nil
    let k ← self .test; eat (.p ':' ' ')
    let v ← self .test
    if ← opt (.p ',' ' ') then return .cons (.kv k v) (← self .entries)
    eat (.p '}' ' '); return .cons (.kv k v) .nil
  | .subs => do
    -- one item, then a tuple if there is a comma
    let item : P Py := do
      let lo ← (do if (← peek) == some (.p ':' ' ') then return .nil else self .test : P Py)
      if ← opt (.p ':' ' ') then
        let stop : P Bool := return (match ← peek with
          | some (.p ',' ' ') | some (.p ']' ' ') | some (.p ':' ' ') => true
          | _ => false)
        let hi ← (do if ← stop then return .nil else self .test : P Py)
        let st ← (do
          if ← opt (.p ':' ' ') then (do if ← stop then return .nil else self .test) else return .nil : P Py)
        return .slice lo hi st
      else return lo
    let i ← item
    if ← opt (.p ']' ' ') then return i
    eat (.p ',' ' ')
    if ← opt (.p ']' ' ') then return .tup (.cons i .nil)
    match ← self .subs with
    | .tup r => return .tup (.cons i r)
    | j => return .tup (.cons i (.cons j .nil))
  | .tests => do
    let e ← self .test
    if ← opt (.p ',' ' ') then return .tup (.cons e (← self .testsTail)) else return e
  | .testsTail => do
    match ← peek with
    | some (.p ')' ' ') | some .newline | some (.p '=' ' ') => return .nil
    | _ =>
      let e ← self .test
      if ← opt (.p ',' ' ') then return .cons e (← self .testsTail) else return .cons e .nil
  | .params c => do
    if ← opt c then return .nil
    let p ← (do
      if ← opt (.p '*' ' ') then
        if (← peek) == some (.p ',' ' ') then return .star else fail
      let x ← ident
      let ty ← (do if ← opt (.p ':' ' ') then self .test else return .nil : P Py)
      let d ← (do if ← opt (.p '=' ' ') then self .test else return .nil : P Py)
      return .param x ty d : P Py)
    if ← opt (.p ',' ' ') then return .cons p (← self (.params c))
    eat c; return .cons p .nil
  | .lamParams => do
    if ← opt (.p ':' ' ') then return .nil
    let x ← ident
    if ← opt (.p ',' ' ') then return .cons (.param x .nil .nil) (← self .lamParams)
    eat (.p ':' ' '); return .cons (.param x .nil .nil) .nil
  | .block => do
    eat (.p ':' ' '); eat .newline; eat .indent
    let ss ← self .stmts
    eat .dedent; return ss
  | .stmts => do
    let s ← self .stmt
    match ← peek with
    | .none | some .dedent => return .cons s .nil
    | _ => return .cons s (← self .stmts)
  | .elses => do
    if ← opt (.kw 9) then
      let c ← self .test; let t ← self .block
      return .cons (.ifs c t (← self .elses)) .nil
    if ← opt (.kw 10) then self .block else return .nil
  | .names c => do
    let x ← ident
    let i := .impName x (← asName)
    if ← opt (.p ',' ' ') then
      if c != .newline && (← opt c) then return .cons i .nil
      return .cons i (← self (.names c))
    eat c; return .cons i .nil
  | .stmt => do
    match ← peek with
    | some (.kw 13) =>
      skip
      let c ← self .test; let t ← self .block
      return .ifs c t (← self .elses)
    | some (.kw 11) =>
      skip
      let x ← self (.elems (.kw 15))
      let x := match x with | .cons x .nil => x | es => .tup es
      if !isTarget x then fail
      let it ← self .tests; let b ← self .block
      -- `for … else` is outside the fragment
      if (← peek) == some (.kw 10) then fail
      return .fors x it b
    | some (.kw 8) =>
      skip
      let f ← ident; eat (.p '(' ' ')
      let ps ← self (.params (.p ')' ' '))
      let r ← (do if ← opt (.p '-' '>') then self .test else return .nil : P Py)
      return .fn f ps r (← self .block)
    | some (.kw 7) =>
      skip
      let c ← ident
      let bs ← (do if ← opt (.p '(' ' ') then self (.args (.p ')' ' ')) else return .nil : P Py)
      return .cls c bs (← self .block)
    | some (.p '@' ' ') =>
      skip
      let e ← self .test; eat .newline
      let t ← peek
      if t != some (.kw 7) && t != some (.kw 8) && t != some (.p '@' ' ') then fail
      return .deco e (← self .stmt)
    | some (.kw 14) =>
      skip
      let p ← dotted 20; let a ← asName; eat .newline
      return .imp p a
    | some (.kw 12) =>
      skip
      let p ← dotted 20; eat (.kw 14)
      if ← opt (.p '(' ' ') then
        let ns ← self (.names (.p ')' ' ')); eat .newline; return .impFrom p ns
      return .impFrom p (← self (.names .newline))
    | some (.kw 22) =>
      skip
      if ← opt .newline then return .ret .none
      let e ← self .tests; eat .newline; return .ret e
    | some (.kw 21) =>
      skip
      let e ← self .test; eat .newline; return .raise e
    | some (.kw 6) =>
      skip
      let c ← self .test
      let m ← (do if ← opt (.p ',' ' ') then self .test else return .nil : P Py)
      eat .newline; return .assert c m
    | some (.kw 20) => skip; eat .newline; return .pass
    | _ =>
      let e ← self .tests
      match ← peek with
      | some (.p '=' ' ') =>
        skip
        if !isTarget e then fail
        -- `a = b = c` fails here, at the second `=`
        let v ← self .tests; eat .newline; return .assign e v
      | some (.p ':' ' ') =>
        skip
        match e with
        | .name _ =>
          let ty ← self .test
          let v ← (do if ← opt (.p '=' ' ') then self .tests else return .nil : P Py)
          eat .newline; return .annot e ty v
        | _ => fail
      | some .newline => skip; return .expr e
      | some t => match augop t, e with
        | some op, .name _ => skip; let v ← self .tests; eat .newline; return .aug op e v
        | _, _ => fail
      | .none => fail

def parse : Nat → Mode → P Py
  | 0 => fun _ => fail
  | n+1 => step (parse n)

/-! ## Names -/

def Py.toList : Py → List Py
  | .cons h t => h :: t.toList
  | _ => []

def targets : Py → List String
  | .name x => [x]
  | .tup es => go es
  | _ => []
where go : Py → List String
  | .cons (.name x) r => x :: go r
  | _ => []

/-- Names a statement list binds, as Python decides which names are local. -/
def assigned : Py → List String
  | .cons a b => assigned a ++ assigned b
  | .assign t _ | .annot t _ _ | .aug _ t _ => targets t
  | .ifs _ a b => assigned a ++ assigned b
  | .fors x _ b => targets x ++ assigned b
  | .fn f _ _ _ | .cls f _ _ => [f]
  | .deco _ i => assigned i
  | .imp p a => match a with
    | some x => [x]
    | .none => (p.getLast?).toList
  | .impFrom _ ns => assigned ns
  | .impName x a => [a.getD x]
  | _ => []

/-- Every name that occurs in an expression or statement. -/
def used : Py → List String
  | .name x => [x]
  | .cons a b | .bin _ a b | .cmp _ a b | .and a b | .or a b | .sub a b | .kv a b | .call a b
  | .lam a b | .assign a b | .aug _ a b | .assert a b | .deco a b | .cls _ a b => used a ++ used b
  | .un _ a | .attr a _ | .tup a | .lst a | .dict a | .kwarg _ a | .expr a | .ret a | .raise a => used a
  | .ite a b c | .slice a b c | .comp a b c | .annot a b c | .ifs a b c | .fors a b c
  | .fn _ a b c => used a ++ used b ++ used c
  | .param _ a b => used a ++ used b
  | _ => []

/-- Names used inside a `lambda` or a nested `def`, which Python looks up when the function runs. -/
def captured : Py → List String
  | .lam _ b => used b
  | .fn _ _ _ b => used b
  | .cons a b | .bin _ a b | .cmp _ a b | .and a b | .or a b | .sub a b | .kv a b | .call a b
  | .assign a b | .aug _ a b | .assert a b => captured a ++ captured b
  | .un _ a | .attr a _ | .tup a | .lst a | .dict a | .kwarg _ a | .expr a | .ret a | .raise a => captured a
  | .ite a b c | .slice a b c | .comp a b c | .annot a b c | .ifs a b c | .fors a b c =>
    captured a ++ captured b ++ captured c
  | _ => []

/-! ## Restrictions

The evaluator copies values and captures variables by value. Python shares objects and captures by
reference. `accepts` refuses the programs where that could matter, before any theorem is stated. -/

def disjoint (xs ys : List String) : Bool := xs.all fun x => !ys.contains x

def Py.isDef : Py → Bool
  | .fn .. | .cls .. | .deco .. => true
  | _ => false

/-- `x = <module>.DataFrame(…)`: `x` is then the only name for a new table. -/
def freshFrame (x : String) : Py → Bool
  | .assign (.name y) (.call (.attr (.name _) f) _) => x == y && f == "DataFrame"
  | _ => false

mutual
/-- `prev` is the statement before this one. -/
def okStmt (prev : Py) : Py → Bool
  | .assign t _ => match t with
    | .sub (.name x) _ => freshFrame x prev
    | .sub _ _ => false
    | .attr (.name x) _ => x == "self"
    | .attr _ _ => false
    | _ => true
  | .ifs _ a b => okStmts .nil a && okStmts .nil b
  | .fors x _ b => disjoint (captured b) (targets x ++ assigned b) && okStmts .nil b
  | .fn _ _ _ b => okStmts .nil b
  | .cls _ _ b => okStmts .nil b
  | .deco _ s => okStmt .nil s
  | _ => true
/-- In a function body, no name captured by an inner function is bound again afterwards. -/
def okStmts (prev : Py) : Py → Bool
  | .cons s r => okStmt prev s && (s.isDef && r.toList.all Py.isDef || disjoint (captured s) (assigned r)) &&
    okStmts s r
  | _ => true
end

/-- No duplicates: every module-level name has one binding, so a lookup does not depend on time. -/
def distinctNames : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinctNames xs

def accepts (m : Py) : Bool :=
  distinctNames (assigned m) && m.toList.all fun s => okStmt .nil s

def fuel : Nat := 20000

def parseModuleD (s : String) : Except String Py :=
  match lex (4 * fuel) true 0 [] s.toList with
  | .none => .error "lexer"
  | some ts => match parse fuel .stmts ts with
    | .ok r [] => if accepts r then .ok r else .error "a restriction in `accepts`"
    | .ok _ ts => .error s!"trailing {repr (ts.take 12)}"
    | .err ts => .error s!"at {repr (ts.take 12)}"

/-- Parse a file or an excerpt of whole top-level statements. `none` outside the fragment. -/
def parseModule (s : String) : Option Py :=
  match lex (4 * fuel) true 0 [] s.toList with
  | .none => .none
  | some ts => match parse fuel .stmts ts with
    | .ok r [] => if accepts r then some r else .none
    | _ => .none

/-! ## Command -/

open Lean Elab Command Term Meta in
/-- `python_source f "…"` adds `f.src`, its syntax tree `f`, and `f.parses`, which the kernel checks by
running the parser. -/
elab "python_source " name:ident s:str : command => do
  let src := s.getString
  let r ← match parseModuleD src with
    | .ok r => pure r
    | .error e => throwError "{name.getId}: outside the Python fragment, {e}"
  let n := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `src, levelParams := [], type := mkConst ``String
      value := mkStrLit src, hints := .abbrev, safety := .safe }
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``Py
      value := toExpr r, hints := .abbrev, safety := .safe }
    let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Py) (mkConst n)
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Py)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``parseModule) (mkConst (n ++ `src))) some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

end PythonBridge
