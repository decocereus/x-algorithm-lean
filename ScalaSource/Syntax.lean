import Lean

/-!
Concrete syntax for a fragment of Scala 2, defined inside Lean.

`parseItem : String → Option Sc` is an ordinary total function: a lexer, the
newline rules of the Scala language specification (section 1.2) and a fuelled
recursive-descent parser. `scala_item f "…"` stores the exact source text of one
upstream member as `f.src`, its syntax tree as `f`, and a theorem
`f.parses : parseItem f.src = some f` that the kernel checks by running the parser.

Anything outside the fragment makes the parser return `none`, so the command
fails. Comments, string interpolation, character literals, exponents, hex numbers,
`try`, `throw`, `do`, type patterns, right-associative operators and user-defined
postfix operators are all outside it. Modifiers and generic parameter lists of the
item itself are skipped. Nothing else is.

An identifier is a natural number, its ASCII bytes in base 256. The kernel compares
such numbers in one step. `n%"foo"` writes one.
-/
namespace ScalaSource

def enc (cs : List Char) : Nat := cs.foldl (fun n c => 256 * n + c.toNat) 0

open Lean in
/-- `n%"foo"` is the number that stands for the identifier `foo`. -/
macro:max "n%" s:str : term => return Syntax.mkNumLit (toString (enc s.getString.toList))

/-- The identifier a number stands for. Used in messages only. -/
def dec (n : Nat) : String := String.ofList (go 200 n [])
where go : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | f+1, n, acc => if n = 0 then acc else go f (n / 256) (Char.ofNat (n % 256) :: acc)

inductive Tok
  | id (n : Nat)
  | kw (n : Nat)
  | op (n : Nat)
  /-- One of `( ) [ ] { } , ; .` -/
  | p (n : Nat)
  | int (n : Nat) (long : Bool)
  | flt (m e : Nat)
  | str (n : Nat)
  | nl
  deriving Repr, Inhabited, DecidableEq

/-- Expressions, patterns, types, statements and members share one type. Sequences
use `nil` and `cons`, so there is no nested induction. -/
inductive Sc
  | nil
  | cons (h t : Sc)
  | int (n : Nat) (long : Bool)
  /-- `m / 10^e` -/
  | flt (m e : Nat)
  | str (n : Nat)
  | bool (b : Bool)
  | null
  | unit
  | var (x : Nat)
  | sel (a : Sc) (f : Nat)
  | app (f args : Sc)
  | named (x : Nat) (e : Sc)
  | tapp (e ts : Sc)
  | bin (op : Nat) (a b : Sc)
  | un (op : Nat) (a : Sc)
  | ite (c t e : Sc)
  | mtch (e cs : Sc)
  | cas (p g b : Sc)
  /-- `{ case … }` as a function -/
  | pf (cs : Sc)
  | lam (ps b : Sc)
  | blk (ss : Sc)
  | valS (p ty e : Sc)
  | varS (x : Nat) (ty e : Sc)
  | asg (a e : Sc)
  /-- `a op= e` -/
  | opAsg (op : Nat) (a e : Sc)
  | whl (c b : Sc)
  | forD (gs b : Sc)
  | gen (p e : Sc)
  | new (ty args : Sc)
  | ret (e : Sc)
  | tup (es : Sc)
  | imp
  | wild
  | pcon (name : Sc) (ps : Sc)
  | ty (n : Nat) (args : Sc)
  | tfun (a r : Sc)
  | param (x : Nat) (ty dflt : Sc)
  | member (name : Nat) (ps ret body : Sc)
  deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

/-! ## Lexer -/

def isLower (c : Char) : Bool := 97 ≤ c.toNat && c.toNat ≤ 122
def isUpper (c : Char) : Bool := 65 ≤ c.toNat && c.toNat ≤ 90
def isDig (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57
def isIdStart (c : Char) : Bool := isLower c || isUpper c || c.toNat == 95
def isIdChar (c : Char) : Bool := isIdStart c || isDig c
/-- `+ - * / < > = ! & | : % ^ ~ # ?` -/
def isOp (c : Char) : Bool :=
  [43, 45, 42, 47, 60, 62, 61, 33, 38, 124, 58, 37, 94, 126, 35, 63].contains c.toNat
/-- `( ) [ ] { } , ; .` -/
def isPunct (c : Char) : Bool := [40, 41, 91, 93, 123, 125, 44, 59, 46].contains c.toNat

def keywords : List Nat :=
  [n%"abstract", n%"case", n%"catch", n%"class", n%"def", n%"do", n%"else", n%"extends",
   n%"false", n%"final", n%"finally", n%"for", n%"forSome", n%"if", n%"implicit", n%"import",
   n%"lazy", n%"match", n%"new", n%"null", n%"object", n%"override", n%"package", n%"private",
   n%"protected", n%"return", n%"sealed", n%"super", n%"this", n%"throw", n%"trait", n%"try",
   n%"true", n%"type", n%"val", n%"var", n%"while", n%"with", n%"yield", n%"_"]

def spanC (f : Char → Bool) : List Char → List Char → List Char × List Char
  | acc, [] => (acc.reverse, [])
  | acc, c :: cs => if f c then spanC f (c :: acc) cs else (acc.reverse, c :: cs)

def digits (cs : List Char) (n : Nat) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - 48)) n

/-- The rest must not continue the number, as in `0x10` or `1e6`. -/
def numEnd (t : Tok) : List Char → Option (Tok × List Char)
  | [] => some (t, [])
  | c :: cs => if isIdChar c then none else some (t, c :: cs)

def lexNum (cs : List Char) : Option (Tok × List Char) :=
  let (a, r) := spanC isDig [] cs
  match r with
  | '.' :: d :: r' =>
    if isDig d then
      let (b, r) := spanC isDig [] (d :: r')
      let t := Tok.flt (digits b (digits a 0)) b.length
      match r with
      | 'd' :: r => numEnd t r
      | r => numEnd t r
    else numEnd (.int (digits a 0) false) r
  | 'L' :: r => numEnd (.int (digits a 0) true) r
  | r => numEnd (.int (digits a 0) false) r

def lex : Nat → List Char → Option (List Tok)
  | 0, _ => none
  | _+1, [] => some []
  | n+1, c :: cs =>
    if c.toNat == 32 then lex n cs
    else if c.toNat == 10 then (lex n cs).map (.nl :: ·)
    else if isIdStart c then
      let (w, r) := spanC isIdChar [] (c :: cs)
      let k := enc w
      let t := if keywords.contains k then Tok.kw k else .id k
      -- `s"…"` is interpolation
      match r with
      | '"' :: _ => none
      | r => (lex n r).map (t :: ·)
    else if isDig c then
      match lexNum (c :: cs) with
      | some (t, r) => (lex n r).map (t :: ·)
      | none => none
    else if c.toNat == 34 then
      let (w, r) := spanC (fun c => c.toNat != 34 && c.toNat != 92 && c.toNat != 10) [] cs
      match r with
      | '"' :: r => (lex n r).map (.str (enc w) :: ·)
      | _ => none
    else if isPunct c then (lex n cs).map (.p c.toNat :: ·)
    else if isOp c then
      let (w, r) := spanC isOp [] (c :: cs)
      -- a comment
      if w.take 2 == ['/', '/'] || w.take 2 == ['/', '*'] then none
      else (lex n r).map (.op (enc w) :: ·)
    else none

/-! ## Newlines

A newline separates statements when the token before it can end one, the token
after it can begin one, and the innermost open bracket is a brace. An infix
operator also absorbs the newline after it. -/

def endsStat : Tok → Bool
  | .id _ | .int .. | .flt .. | .str _ => true
  | .kw k => [n%"this", n%"null", n%"true", n%"false", n%"return", n%"type", n%"_"].contains k
  | .p c => c == 41 || c == 93 || c == 125
  | _ => false

def startsStat : Tok → Bool
  | .kw k => !([n%"case", n%"catch", n%"else", n%"extends", n%"finally", n%"forSome", n%"match",
      n%"with", n%"yield"].contains k)
  | .p c => c == 40 || c == 123
  | .op o => !([n%"=", n%"=>", n%"<-", n%":", n%"#", n%"<:", n%">:"].contains o)
  | .nl => false
  | _ => true

def dropNl : List Tok → List Tok
  | .nl :: r => dropNl r
  | r => r

inductive Region | paren | brace | case
  deriving DecidableEq

/-- `st` holds the open regions, innermost first. A `case` opens one that its arrow
closes. -/
def layout : List Region → Option Tok → List Tok → List Tok
  | _, _, [] => []
  | st, prev, .nl :: r =>
    let keep := (st.head? = none ∨ st.head? = some .brace) && prev.any endsStat &&
      (match dropNl r with | t :: _ => startsStat t | [] => false)
    if keep then .nl :: layout st none r else layout st prev r
  | st, _, t :: r =>
    let st := match t with
      | .p c => if c == 40 || c == 91 then .paren :: st else if c == 123 then .brace :: st
        else if c == 41 || c == 93 || c == 125 then st.tail else st
      | .kw k => if k == n%"case" then .case :: st else st
      | .op o => if o == n%"=>" && st.head? = some .case then st.tail else st
      | _ => st
    t :: layout st (some t) r

/-! ## Parser -/

/-- `err` keeps the remaining tokens for diagnostics only. The number counts the
placeholders `_` met in the innermost expression. -/
inductive PR (α : Type)
  | ok (a : α) (holes : Nat) (rest : List Tok)
  | err (at_ : List Tok)

abbrev P (α : Type) := Nat → List Tok → PR α

@[inline] def P.bind {α β} (p : P α) (f : α → P β) : P β := fun k ts =>
  match p k ts with
  | .ok a k r => f a k r
  | .err e => .err e

instance : Monad P where
  pure a := fun k ts => .ok a k ts
  bind := P.bind

def fail {α} : P α := fun _ ts => .err ts
def eat (t : Tok) : P Unit := fun k ts => match ts with
  | [] => .err []
  | u :: r => if u = t then .ok () k r else .err ts
def opt (t : Tok) : P Bool := fun k ts => match ts with
  | [] => .ok false k []
  | u :: r => if u = t then .ok true k r else .ok false k ts
def next : P (Option Tok) := fun k ts => .ok ts.head? k ts
def rest : P (List Tok) := fun k ts => .ok ts k ts
def ident : P Nat := fun k ts => match ts with
  | .id s :: r => .ok s k r
  | ts => .err ts
/-- An `import` runs up to the end of its line. It has no effect on evaluation: the
names it brings in are resolved by the semantics. -/
def skipLine : P Unit := fun k ts => .ok () k (ts.dropWhile (· ≠ .nl))
def skipNl : P Unit := fun k ts => .ok () k (dropNl ts)

abbrev LP := Tok.p 40
abbrev RP := Tok.p 41
abbrev LS := Tok.p 91
abbrev RS := Tok.p 93
abbrev LB := Tok.p 123
abbrev RB := Tok.p 125
abbrev COMMA := Tok.p 44
abbrev DOT := Tok.p 46
abbrev EQ := Tok.op n%"="
abbrev ARROW := Tok.op n%"=>"
abbrev COLON := Tok.op n%":"

/-- The tokens after a balanced group, given those after its opening bracket. -/
def afterGroup : Nat → List Tok → List Tok
  | _, [] => []
  | d, t :: r =>
    if t = LP ∨ t = LS ∨ t = LB then afterGroup (d+1) r
    else if t = RP ∨ t = RS ∨ t = RB then
      match d with | 0 => r | d+1 => afterGroup d r
    else afterGroup d r

/-- Whether a function literal starts here. -/
def lamAhead : List Tok → Bool
  | .id _ :: t :: _ => t = ARROW
  | t :: r => t = LP && (afterGroup 0 r).head? = some ARROW
  | _ => false

/-- The first character of an operator fixes its precedence. An assignment operator
comes last and is handled apart. A word is weaker than any symbol. -/
def precOf (o : Nat) : Nat → Nat
  | 0 => 0
  | f+1 => if o < 256 then
      (if o == 124 then 2 else if o == 94 then 3 else if o == 38 then 4
       else if o == 61 || o == 33 then 5 else if o == 60 || o == 62 then 6
       else if o == 43 || o == 45 then 8
       else if o == 42 || o == 47 || o == 37 then 9 else 0)
    else precOf (o / 256) f

/-- `Sum.inl` is an ordinary infix operator, `Sum.inr` an assignment operator. -/
def infixOp : Tok → Option (Nat ⊕ Nat)
  | .id n => some (.inl n)
  | .op o =>
    if [n%"=", n%"=>", n%"<-", n%":", n%"#", n%"<:", n%">:"].contains o then none
    else if o % 256 == 58 then none
    else if o % 256 == 61 && !([n%"<=", n%">=", n%"!=", n%"=="].contains o) then some (.inr (o / 256))
    else some (.inl o)
  | _ => none

inductive Mode
  | expr
  /-- An expression that is its own scope for placeholders. -/
  | scope
  | binr (l : Sc) (prec : Nat)
  | operand (prec : Nat)
  | unary
  | post (e : Sc)
  | args
  | block
  | stmts
  | cases
  | pat
  | pats
  | ty
  | tys (close : Tok)
  | gens
  | params
  | lamParams

def isUpperId (n : Nat) : Bool := go 100 n
where go : Nat → Nat → Bool
  | 0, _ => false
  | f+1, n => if n < 256 then 65 ≤ n && n ≤ 90 else go f (n / 256)

/-- Placeholders are numbered `_0`, `_1` in order of appearance. -/
def holeVar (k : Nat) : Nat := 256 * n%"_" + (48 + k)

def holeParams : Nat → Sc → Sc
  | 0, acc => acc
  | k+1, acc => holeParams k (.cons (.param (holeVar k) .nil .nil) acc)

/-- Runs `p` with a fresh placeholder count. A lone `_` is left to the enclosing
expression, as in `f(_)`. -/
def scopeOf (p : P Sc) : P Sc := fun k ts => match p 0 ts with
  | .err e => .err e
  | .ok e j r =>
    if j == 0 then .ok e k r
    else if e = .var (holeVar 0) then .ok (.var (holeVar k)) (k+1) r
    else if j > 9 then .err ts
    else .ok (.lam (holeParams j .nil) e) k r

def afterDots : Nat → Sc → P Sc
  | 0, _ => fail
  | n+1, e => do
    if ← opt DOT then afterDots n (Sc.sel e (← ident)) else return e

/-- A type keeps the last name of its path. A `java.` path adds `!`, since
`java.util.HashMap` and `mutable.HashMap` have different methods. -/
def javaName : Sc → Nat → Nat
  | .sel r _, f => javaName r f
  | .var x, f => if x == n%"java" then 256 * f + 33 else f
  | _, f => f

/-- One unfolding of the grammar. `self` parses strict sub-phrases. -/
def step (self : Mode → P Sc) : Mode → P Sc
  | .scope => scopeOf (self .expr)
  | .expr => do
    if lamAhead (← rest) then
      let ps ← self .lamParams
      eat ARROW
      return Sc.lam ps (← self .scope)
    match ← next with
    | some (Tok.kw k) =>
      if k == n%"if" then
        eat (Tok.kw k); eat LP
        let c ← self .scope
        eat RP; skipNl
        let t ← self .scope
        if ← opt (Tok.kw n%"else") then return Sc.ite c t (← self .scope)
        return Sc.ite c t .unit
      else if k == n%"while" then
        eat (Tok.kw k); eat LP
        let c ← self .scope
        eat RP; skipNl
        return Sc.whl c (← self .scope)
      else if k == n%"for" then
        eat (Tok.kw k); eat LP
        let gs ← self .gens
        skipNl
        if ← opt (Tok.kw n%"yield") then fail
        return Sc.forD gs (← self .scope)
      else if k == n%"return" then
        eat (Tok.kw k)
        return Sc.ret (← self .scope)
      else self (.operand 0)
    | _ => self (.operand 0)
  | .operand prec => do
    let e ← self (.binr (← self .unary) prec)
    if prec == 0 then
      if ← opt (Tok.kw n%"match") then
        eat LB
        return Sc.mtch e (← self .cases)
      if ← opt EQ then return Sc.asg e (← self .scope)
    return e
  | .binr l prec => fun k ts => match ts with
    | [] => .ok l k []
    | t :: r => match infixOp t with
      | none => .ok l k ts
      | some (.inr o) => if prec == 0 then
          (do skipNl; return Sc.opAsg o l (← self .scope)) k r
        else .ok l k ts
      | some (.inl o) =>
        let q := 1 + precOf o 100
        if q < prec then .ok l k ts else
          -- a word must be followed by an operand, not by the end of a statement
          (do skipNl
              let b ← self (.operand (q+1))
              self (.binr (.bin o l b) prec)) k r
  | .unary => fun k ts => match ts with
    | .op o :: r =>
      if o == n%"-" || o == n%"!" then (do return Sc.un o (← self .unary)) k r else .err ts
    | .int n l :: r => self (.post (.int n l)) k r
    | .flt m e :: r => self (.post (.flt m e)) k r
    | .str s :: r => self (.post (.str s)) k r
    | .id x :: r => self (.post (.var x)) k r
    | .kw w :: r =>
      if w == n%"_" then self (.post (.var (holeVar k))) (k+1) r
      else if w == n%"this" then self (.post (.var n%"this")) k r
      else if w == n%"true" then .ok (.bool true) k r
      else if w == n%"false" then .ok (.bool false) k r
      else if w == n%"null" then .ok .null k r
      else if w == n%"new" then
        (do let t ← self .ty
            let mut as := Sc.nil
            if ← opt LP then as ← self .args
            self (.post (.new t as))) k r
      else .err ts
    | t :: r =>
      if t = LP then
        (do let es ← self .args
            match es with
            | .nil => self (.post .unit)
            | .cons e .nil => self (.post e)
            | es => self (.post (.tup es))) k r
      else if t = LB then (do let b ← self .block; self (.post b)) k r
      else .err ts
    | [] => .err ts
  | .post e => fun k ts => match ts with
    | t :: r =>
      if t = DOT then (do let f ← ident; self (.post (.sel e f))) k r
      else if t = LS then (do let as ← self (.tys RS); self (.post (.tapp e as))) k r
      else if t = LP then (do let as ← self .args; self (.post (.app e as))) k r
      else if t = LB then (do let b ← self .block; self (.post (.app e (.cons b .nil)))) k r
      else .ok e k ts
    | [] => .ok e k []
  | .args => do
    -- after `(`, up to and including `)`; a trailing comma is allowed
    if ← opt RP then return Sc.nil
    let e ← (do
      match ← rest with
      | .id x :: t :: _ =>
        if t = EQ then eat (.id x); eat EQ; return Sc.named x (← self .scope)
        else self .scope
      | _ => self .scope)
    if ← opt COMMA then return Sc.cons e (← self .args)
    eat RP
    return Sc.cons e .nil
  | .block => do
    -- after `{`, up to and including `}`
    if (← next) = some (Tok.kw n%"case") then return Sc.pf (← self .cases)
    if lamAhead (← rest) then
      let ps ← self .lamParams
      eat ARROW; skipNl
      return Sc.lam ps (.blk (← self .stmts))
    return Sc.blk (← self .stmts)
  | .stmts => fun k ts => match ts with
    | [] => .err []
    | t :: r =>
      if t = RB then .ok .nil k r
      else if t = Tok.nl ∨ t = Tok.p 59 then
        -- `f(x)` newline `{` would continue the call
        (do if (← next) = some LB then fail
            self .stmts) k r
      else if t = Tok.kw n%"case" then .ok .nil k ts
      else if lamAhead ts then
        -- the body of a function literal in a block runs to the end of the block
        (do let ps ← self .lamParams
            eat ARROW; skipNl
            return Sc.cons (.lam ps (.blk (← self .stmts))) .nil) k ts
      else
        (do let s ← (do
              if t = Tok.kw n%"val" then
                eat t
                let p ← self .pat
                let ty ← (do if ← opt COLON then self .ty else return Sc.nil)
                eat EQ
                return Sc.valS p ty (← self .scope)
              else if t = Tok.kw n%"var" then
                eat t
                let x ← ident
                let ty ← (do if ← opt COLON then self .ty else return Sc.nil)
                eat EQ
                return Sc.varS x ty (← self .scope)
              else if t = Tok.kw n%"import" then
                eat t
                skipLine
                return Sc.imp
              else self .scope)
            match ← next with
            | some u =>
              if u = Tok.nl ∨ u = Tok.p 59 ∨ u = RB ∨ u = Tok.kw n%"case" then
                return Sc.cons s (← self .stmts)
              else fail
            | none => fail) k ts
  | .cases => do
    if ← opt RB then return Sc.nil
    eat (Tok.kw n%"case")
    let p ← self .pat
    let g ← (do if ← opt (Tok.kw n%"if") then self .scope else return Sc.nil)
    eat ARROW; skipNl
    -- the statements stop before the next `case`, or consume `}`
    let b ← self .stmts
    let more := (← next) = some (Tok.kw n%"case")
    if more then return Sc.cons (.cas p g (.blk b)) (← self .cases)
    return Sc.cons (.cas p g (.blk b)) .nil
  | .pat => fun k ts => match ts with
    | .int n l :: r => .ok (.int n l) k r
    | .kw w :: r => if w == n%"_" then .ok .wild k r else .err ts
    | .id x :: r =>
      (do let e ← afterDots 9 (.var x)
          if ← opt LP then return Sc.pcon e (← self .pats)
          match e with
          | .var x => if isUpperId x then return Sc.pcon e .nil else return Sc.var x
          | e =>
            -- `import a.b._`
            return Sc.pcon e .nil) k r
    | t :: r =>
      if t = LP then
        (do let ps ← self .pats
            match ps with
            | .cons p .nil => return p
            | ps => return Sc.tup ps) k r
      else .err ts
    | [] => .err []
  | .pats => do
    if ← opt RP then return Sc.nil
    let p ← self .pat
    if ← opt COMMA then return Sc.cons p (← self .pats)
    eat RP
    return Sc.cons p .nil
  | .ty => do
    let t ← (do
      if ← opt LP then return Sc.tup (← self (.tys RP))
      let e ← afterDots 9 (.var (← ident))
      let n := match e with | .sel r f => javaName r f | .var x => x | _ => 0
      if ← opt LS then return Sc.ty n (← self (.tys RS))
      return Sc.ty n .nil)
    if ← opt ARROW then return Sc.tfun t (← self .ty)
    return t
  | .tys close => do
    let t ← self .ty
    if ← opt COMMA then return Sc.cons t (← self (.tys close))
    eat close
    return Sc.cons t .nil
  | .gens => do
    -- one generator `p <- e` up to and including `)`
    let p ← self .pat
    eat (Tok.op n%"<-")
    let e ← self .scope
    eat RP
    return Sc.cons (.gen p e) .nil
  | .lamParams => do
    match ← next with
    | some (.id x) => eat (.id x); return Sc.cons (.param x .nil .nil) .nil
    | _ => eat LP; self .params
  | .params => do
    if ← opt RP then return Sc.nil
    let _ ← opt (Tok.kw n%"implicit")
    let x ← ident
    let ty ← (do if ← opt COLON then self .ty else return Sc.nil)
    let d ← (do if ← opt EQ then self .scope else return Sc.nil)
    if ← opt COMMA then return Sc.cons (.param x ty d) (← self .params)
    eat RP
    return Sc.cons (.param x ty d) .nil

def parse : Nat → Mode → P Sc
  | 0 => fun _ => fail
  | n+1 => step (parse n)

def Sc.append : Sc → Sc → Sc
  | .cons h t, b => .cons h (t.append b)
  | _, b => b

/-- `override`, `private[x]`, `final`, `implicit` and `lazy` before a member. -/
def skipMods : Nat → P Unit
  | 0 => fail
  | n+1 => fun k ts => match ts with
    | .kw w :: r =>
      if [n%"override", n%"private", n%"final", n%"implicit", n%"lazy"].contains w then
        (match r with
        | .p 91 :: .id _ :: .p 93 :: r => skipMods n k r
        | r => skipMods n k r)
      else .ok () k ts
    | ts => .ok () k ts

def paramLists (self : Mode → P Sc) : Nat → P Sc
  | 0 => fail
  | n+1 => do
    if ← opt LP then
      let a ← self .params
      return a.append (← paramLists self n)
    return Sc.nil

/-- `def name[T](…)(…): R = body` or `val name: T = body`. All parameter lists are
joined. A member without parameters has `nil`. -/
def member (self : Mode → P Sc) : P Sc := do
  skipMods 9
  if ← opt (Tok.kw n%"def") then
    let x ← ident
    if ← opt LS then let _ ← self (.tys RS)
    let ps ← paramLists self 9
    let t ← (do if ← opt COLON then self .ty else return Sc.nil)
    eat EQ
    return Sc.member x ps t (← self .scope)
  eat (Tok.kw n%"val")
  let x ← ident
  let t ← (do if ← opt COLON then self .ty else return Sc.nil)
  eat EQ
  return Sc.member x .nil t (← self .scope)

def parseItemD (s : String) : Except String Sc :=
  match lex 40000 s.toList with
  | none => .error "lexer"
  | some ts => match member (parse 20000) 0 (dropNl (layout [] none ts)) with
    | .ok r _ [] => .ok r
    | .ok _ _ ts => .error s!"trailing {repr (ts.take 9)}"
    | .err ts => .error s!"at {repr (ts.take 9)}"

/-- Parse one member. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Sc :=
  match lex 40000 s.toList with
  | none => none
  | some ts => match member (parse 20000) 0 (dropNl (layout [] none ts)) with
    | .ok r _ [] => some r
    | _ => none

/-! ## Command -/

open Lean Elab Command Term Meta in
/-- Adds `f.src`, its syntax tree `f`, and `f.parses`. The last is a definitional
equality, so the kernel itself runs the parser. -/
elab "scala_item " id:ident s:str : command => do
  let r ← match parseItemD s.getString with
    | .ok r => pure r
    | .error e => throwError "{id.getId}: outside the Scala fragment, {e}"
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `src, levelParams := [], type := mkConst ``String
      value := mkStrLit s.getString, hints := .abbrev, safety := .safe }
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``Sc
      value := toExpr r, hints := .abbrev, safety := .safe }
    let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Sc) (mkConst n)
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Sc)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``parseItem) (mkConst (n ++ `src))) some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

end ScalaSource
