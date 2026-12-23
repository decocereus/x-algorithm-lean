import BlenderProof.Library
import BlenderProof.SourceSelector
import BlenderProof.SourceUtil
import BlenderProof.SourceSlots
import BlenderProof.SourceOthers
import BlenderProof.SourceLeast

/-!
An evaluator for the text of the For You blender.

`eval n e` runs the expression `e` with fuel `n`. It follows Rust in what matters for posts: a value in a variable moves out when it is
used, `&` gives a look at it, `&mut` a pointer to it, and a closure works on the variables of the function that made it. Iterators are
lists, so a chain runs one stage after the other. In Rust the stages take turns, which only side effects could show.

Anything outside the fragment is `stuck`. This is a definition. `checks/BlenderPath.py` compares it with rustc. It is not proved to match Rust.
-/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

/-- The functions of the files, by the file that asks and by name. -/
structure Texts where
  function : String → String → Option (String × Rs)
  method : String → String → Option (String × Rs)
  constant : String → Option Rs

variable {X : Type}

/-! ## Patterns -/

def isRest : Rs → Bool | .path p => p = ".." | _ => false
def patCount : Rs → Nat | .cons _ r => patCount r + 1 | _ => 0

mutual
/-- `none`: it does not match. -/
def bindPat : Rs → Val X → Res (Option (List (String × Val X)))
  | .var x, v | .bindMut x, v => .ok (.some [(x, v)])
  | .wild, _ => .ok (.some [])
  | .bool b, .bool c => .ok (if b = c then .some [] else .none)
  | .str a, .str b => .ok (if a = b then .some [] else .none)
  | .int a _, .int b _ => .ok (if (a : Int) = b then .some [] else .none)
  | .path p, v => match v with
    | .none => .ok (if p = "None" then .some [] else .none)
    | .some _ => if p = "None" then .ok .none else .error .stuck
    | .tag q => .ok (if p = q then .some [] else .none)
    | .con _ _ => .ok .none
    | _ => .error .stuck
  | .alt p q, v => match bindPat p v with
    | .ok .none => bindPat q v
    | r => r
  | .tup ps, .tup vs => bindPats ps vs
  | .arr ps, .list vs => bindPats ps vs
  | .call (.path p) ps, v => match v with
    | .some w => if p = "Some" then bindPats ps [w] else .error .stuck
    | .none => if p = "Some" then .ok .none else .error .stuck
    | .con q vs => if p = q then bindPats ps vs else .ok .none
    | .tag _ => .ok .none
    | _ => .error .stuck
  | .struct n ps _, .struct m fs => if n = m then bindFields ps fs else .error .stuck
  | _, _ => .error .stuck
/-- One pattern for each value, or some and `..`. -/
def bindPats : Rs → List (Val X) → Res (Option (List (String × Val X)))
  | .nil, [] => .ok (.some [])
  | .nil, _ :: _ => .ok .none
  | .cons p ps, vs =>
    if isRest p then (if patCount ps ≤ vs.length then bindPats ps (vs.drop (vs.length - patCount ps)) else .ok .none)
    else match vs with
      | [] => .ok .none
      | v :: vs => match bindPat p v, bindPats ps vs with
        | .ok (.some a), .ok (.some b) => .ok (.some (b ++ a))
        | .ok _, .ok _ => .ok .none
        | .error w, _ | _, .error w => .error w
  | _, _ => .error .stuck
/-- The fields that a pattern names, in the order of the fields. -/
def bindFields : Rs → List (String × Val X) → Res (Option (List (String × Val X)))
  | .nil, _ => .ok (.some [])
  | .cons (.init f p) ps, (g, v) :: fs => if f = g then match bindPat p v, bindFields ps fs with
      | .ok (.some a), .ok (.some b) => .ok (.some (b ++ a))
      | .ok _, .ok _ => .ok .none
      | .error w, _ | _, .error w => .error w
    else .error .stuck
  | _, _ => .error .stuck
end

/-- A pattern that must match. -/
def bindTo (p : Rs) (v : Val X) : M X Unit := do
  match ← lift (bindPat p v) with
  | .some b => push b
  | .none => stuck

/-! ## Control -/

def truth : Val X → M X Bool | .bool b => pure b | _ => stuck

/-- `for`. `continue` ends one round and `break` ends all. -/
def loop {α : Type} (body : α → M X Unit) : List α → M X (Val X)
  | [] => pure .unit
  | a :: as => fun s => match inBlock (body a) s with
    | .ok _ s | .cont s => loop body as s
    | .brk s => .ok .unit s
    | .ret v s => .ret v s
    | .no w => .no w

/-- `while`. A round gives `false` if the condition did not hold, and `again` is the rest of the loop. -/
def whileOnce (round : M X Bool) (again : M X (Val X)) : M X (Val X) := fun s => match inBlock round s with
  | .ok true s | .cont s => again s
  | .ok false s | .brk s => .ok .unit s
  | .ret v s => .ret v s
  | .no w => .no w

def early (v : Val X) : M X (Val X) := fun s => .ret v s

/-! ## Function arguments -/

abbrev Fun (X : Type) := List (Val X) → M X (Val X)

def mapM (f : Val X → M X (Val X)) : List (Val X) → M X (List (Val X))
  | [] => pure []
  | v :: vs => do let w ← f v; let ws ← mapM f vs; pure (w :: ws)

/-- What satisfies `f`, and the rest, in order. The function sees a borrowed element. -/
def split (f : Fun X) : List (Val X) → M X (List (Val X) × List (Val X))
  | [] => pure ([], [])
  | v :: vs => do
    let b ← truth (← f [v.borrow])
    let r ← split f vs
    pure (if b then (v :: r.1, r.2) else (r.1, v :: r.2))

/-- The first that satisfies `f`, with its place. What comes after is not asked. -/
def search (f : Fun X) (see : Bool) : Nat → List (Val X) → M X (Option (Nat × Val X))
  | _, [] => pure .none
  | n, v :: vs => do if ← truth (← f [if see then v.borrow else v]) then pure (.some (n, v.borrow)) else search f see (n+1) vs

/-- `find`: like `search`, but it gives the element itself. -/
def pickFirst (f : Fun X) : List (Val X) → M X (Val X)
  | [] => pure .none
  | v :: vs => do if ← truth (← f [v.borrow]) then pure (.some v) else pickFirst f vs

def findMap (f : Fun X) : List (Val X) → M X (Val X)
  | [] => pure .none
  | v :: vs => do
    match ← f [v] with
    | .none => findMap f vs
    | .some w => pure (.some w)
    | _ => stuck

/-- The elements up to the first that fails. For `take_while`, and for `partition_point` on a slice that is partitioned. -/
def whileTrue (f : Fun X) : List (Val X) → M X (List (Val X))
  | [] => pure []
  | v :: vs => do if ← truth (← f [v.borrow]) then do let r ← whileTrue f vs; pure (v :: r) else pure []

/-- Put `v` in front of the first element that `f` says is greater. -/
def insertBy (f : Fun X) (v : Val X) : List (Val X) → M X (List (Val X))
  | [] => pure [v]
  | w :: ws => do
    match ← f [v.borrow, w.borrow] with
    | .tag "Ordering::Less" => pure (v :: w :: ws)
    | .tag _ => do let r ← insertBy f v ws; pure (w :: r)
    | _ => stuck

/-- A stable sort. For a total preorder every stable sort gives this list. -/
def sortBy (f : Fun X) : List (Val X) → List (Val X) → M X (List (Val X))
  | acc, [] => pure acc
  | acc, v :: vs => do let acc ← insertBy f v acc; sortBy f acc vs

/-- Sort by keys, stable. -/
def leKey (a b : Val X × Val X) : Bool := leInt a.1 b.1
def sortByKey (f : Fun X) (vs : List (Val X)) : M X (List (Val X)) := do
  let ks ← mapM (fun v => f [v.borrow]) vs
  pure ((sorted leKey ((ks.map Val.borrow).zip vs)).map (·.2))

def takesFn (m : String) : Bool :=
  m = "map" ∨ m = "filter" ∨ m = "filter_map" ∨ m = "flat_map" ∨ m = "find" ∨ m = "find_map" ∨ m = "any" ∨ m = "all" ∨ m = "position" ∨ m = "partition_point" ∨
    m = "take_while" ∨ m = "min_by_key" ∨ m = "and_then" ∨ m = "or_else" ∨ m = "is_some_and" ∨ m = "is_none_or" ∨ m = "unwrap_or_else" ∨ m = "map_or"

/-- A method whose last argument `f` is a function. -/
def higher (m : String) (v : Val X) (f : Fun X) (as : List (Val X)) : M X (Val X) := match v, as with
  | .some v, [] =>
    if m = "map" then do let w ← f [v]; pure (.some w)
    else if m = "and_then" ∨ m = "is_some_and" ∨ m = "is_none_or" then f [v]
    else if m = "filter" then do if ← truth (← f [v.borrow]) then pure (.some v) else pure .none
    else if m = "or_else" then pure (.some v)
    else if m = "unwrap_or_else" then pure v
    else stuck
  | .none, [] =>
    if m = "map" ∨ m = "and_then" ∨ m = "filter" then pure .none
    else if m = "is_some_and" then pure (.bool false) else if m = "is_none_or" then pure (.bool true)
    else if m = "or_else" ∨ m = "unwrap_or_else" then f []
    else stuck
  | .some v, [_] => if m = "map_or" then f [v] else stuck
  | .none, [d] => if m = "map_or" then pure d else stuck
  | v, [] => match items v with
    | .none => stuck
    | .some l =>
      if m = "map" then do let r ← mapM (fun v => f [v]) l; pure (.list r)
      else if m = "filter" then do let r ← split f l; pure (.list r.1)
      else if m = "filter_map" ∨ m = "flat_map" then do
        let r ← mapM (fun v => f [v]) l
        match flat r with | .some r => pure (.list r) | .none => stuck
      else if m = "find" then pickFirst f l
      else if m = "find_map" then findMap f l
      else if m = "any" then do let r ← search f false 0 l; pure (.bool r.isSome)
      else if m = "all" then do let r ← search (fun vs => do let b ← truth (← f vs); pure (.bool !b)) false 0 l; pure (.bool r.isNone)
      else if m = "position" then do let r ← search f false 0 l; pure (opt (r.map fun p => nat p.1))
      else if m = "partition_point" then do let r ← whileTrue f l; pure (nat r.length)
      else if m = "take_while" then do let r ← whileTrue f l; pure (.list r)
      else if m = "min_by_key" then do let r ← sortByKey f l; pure (opt r.head?)
      else stuck
  | _, _ => stuck

/-! ## Calls -/

def typeOf : Val X → String | .struct n _ | .tag n => n | _ => ""

/-- How a method takes `self`. -/
inductive Self | value | look | change
def selfOf : Rs → Self
  | .fn _ (.cons (.param _ (.addrMut _)) _) _ _ => .change
  | .fn _ (.cons (.param _ (.addr _)) _) _ _ => .look
  | _ => .value

/-- The variables of a call. -/
def params : Rs → List (Val X) → Option (List (String × Val X))
  | .nil, [] => .some []
  | .cons (.param (.var x) _) ps, v :: vs | .cons (.param (.bindMut x) _) ps, v :: vs => (params ps vs).map ((x, v) :: ·)
  | .cons (.param p _) ps, v :: vs => match bindPat p v, params ps vs with
    | .ok (.some a), .some b => .some (a ++ b)
    | _, _ => .none
  | _, _ => .none

/-- `Self` in front of a name, for the names in the texts. -/
def named (type n : String) : String :=
  if n = "Self" then type else if n = "Self::default" then type ++ "::default" else if n = "Self::Safe" then type ++ "::Safe"
  else if n = "Self::Low" then type ++ "::Low" else if n = "Self::Medium" then type ++ "::Medium" else if n = "Self::High" then type ++ "::High" else n

/-- `Self` and the current file. -/
def here : M X (String × String) := fun s => match s with | f :: _ => .ok (f.type, f.file) s | [] => .no .stuck

section
variable (T : Texts) (R : Reads X) (ev : Rs → M X (Val X))

/-- Run a text on the values of its arguments. -/
def runText (type file : String) (f : Rs) (vs : List (Val X)) : M X (Val X) := match f with
  | .fn _ ps _ b => match params ps vs with
    | .some env => inFrame ⟨env, type, file⟩ (ev b)
    | .none => stuck
  | _ => stuck

/-- `PostClass::of` is a function of the type `PostClass`. -/
def typeIn (f : String) : String :=
  if f = "PostClass::of" then "PostClass" else if f = "ClassCounts::of" then "ClassCounts" else if f = "AdRules::new" then "AdRules"
  else if f = "NeighbourChecker::new" then "NeighbourChecker" else if f = "Layout::new" then "Layout" else if f = "BlenderSelector::new" then "BlenderSelector"
  else if f = "SafeGapAdsBlender::default" then "SafeGapAdsBlender" else ""

def callFn (f : String) (vs : List (Val X)) : M X (Val X) := do
  let h ← here
  let f := named h.1 f
  match T.function h.2 f with
  | .some (file, text) => runText ev (typeIn f) file text vs
  | .none => lift (libraryFunction R f vs)

/-- Call a value: a closure, or a function by name. -/
def applyTo (f : Val X) (vs : List (Val X)) : M X (Val X) := match f with
  | .clo l d ps b => do
    match ← lift (bindPats ps vs) with
    | .some e => inClosure l d e (ev b)
    | .none => stuck
  | .tag n => if n = "Some" then match vs with | [v] => pure (.some v) | _ => stuck else callFn T R ev n vs
  | _ => stuck

/-! ## Places -/

/-- An expression that names a place in memory. -/
def isPlace : Rs → Bool
  | .var _ => true
  | .deref e | .field e _ | .index e _ => isPlace e
  | _ => false

def place : Rs → M X Ref
  | .var x => do
    match ← variable? x with
    | .some (_, _, .ref r) => pure r
    | .some (r, _, _) => pure r
    | .none => stuck
  | .deref e => place e
  | .field e f => do let r ← place e; pure { r with path := r.path ++ [.field f] }
  | .index e i => do
    let r ← place e
    match ← ev i with
    | .int n _ => pure { r with path := r.path ++ [.at_ n.toNat] }
    | _ => stuck
  | _ => stuck

/-- `v.f`. Through a reference it is a copy, so no post. -/
def through (f : String) (v : Val X) : M X (Val X) := match v with
  | .ref r => do let v ← lookAt r; let w ← lift (field R f v); pure w.borrow
  | v => lift (field R f v)

/-- `&e` -/
def look : Rs → M X (Val X)
  | .var x => do
    match ← variable? x with
    | .some (_, _, .ref r) => lookAt r
    | .some (_, _, v) => pure v
    | .none => do let v ← ev (.var x); pure v.borrow
  | .deref e | .addr e => look e
  | .field e f => do let v ← look e; let w ← lift (field R f v); pure w.borrow
  | .index e i => do let v ← look e; let i ← ev i; let w ← lift (index v i); pure w.borrow
  | e => do let v ← ev e; pure v.borrow

/-- `&mut e`. A value without a place gets one, until the end of the block. -/
def pointer (e : Rs) : M X Ref := if isPlace e then place ev e else do
  let v ← ev e
  push [("&mut", v)]
  match ← variable? "&mut" with
  | .some (r, _, _) => pure r
  | .none => stuck

/-! ## Arguments, fields, statements and arms -/

def args : Rs → M X (List (Val X))
  | .nil => pure []
  | .cons e r => do let v ← ev e; let vs ← args r; pure (v :: vs)
  | _ => stuck

def inits : Rs → M X (List (String × Val X))
  | .nil => pure []
  | .cons (.init f e) r => do let v ← ev e; let vs ← inits r; pure ((f, v) :: vs)
  | _ => stuck

/-- The fields of `..base` that are not given. -/
def others (set_ : List (String × Val X)) : Val X → List (String × Val X)
  | .struct _ fs => fs.filter fun p => !set_.any (·.1 = p.1)
  | _ => []

def seq : Rs → M X (Val X)
  | .nil => pure .unit
  | .cons e .nil => ev e
  | .cons e r => do let _ ← ev e; seq r
  | _ => stuck

/-- The arms of a `match`. A guard sees a borrowed value. -/
def arms : Rs → Val X → M X (Val X)
  | .cons (.arm p g b) r, v => do
    match ← lift (bindPat p v.borrow) with
    | .none => arms r v
    | .some e => do
      let yes ← if g = .nil then pure true else inBlock do push e; truth (← ev g)
      if yes then
        match ← lift (bindPat p v) with
        | .some e => inBlock do push e; ev b
        | .none => stuck
      else arms r v
  | _, _ => stuck

/-! ## Methods -/

/-- The last argument as a function, and the others. -/
def lastFn : List (Val X) → Option (List (Val X) × Val X)
  | [f] => .some ([], f)
  | [d, f] => .some ([d], f)
  | _ => .none

/-- A method that takes a function and writes. -/
def writeWith (m : String) (r : Ref) (f : Val X) : M X (Val X) := do
  let v ← takeAt r
  match v with
  | .list l =>
    if m = "sort_by" then do let l ← sortBy (applyTo T R ev f) [] l; putAt r (.list l); pure .unit
    else if m = "sort_by_key" then do let l ← sortByKey (applyTo T R ev f) l; putAt r (.list l); pure .unit
    else if m = "retain" then do let l ← split (applyTo T R ev f) l; putAt r (.list l.1); pure .unit
    else stuck
  | .some w => if m = "get_or_insert_with" then do let b := w.borrow; putAt r (.some w); pure b else stuck
  | .none => if m = "get_or_insert_with" then do let w ← applyTo T R ev f []; let b := w.borrow; putAt r (.some w); pure b else stuck
  | _ => stuck

def writesWith (m : String) : Bool := m = "sort_by" ∨ m = "sort_by_key" ∨ m = "retain" ∨ m = "get_or_insert_with"

def argCount : Rs → Nat | .cons _ r => argCount r + 1 | _ => 0

/-- Methods that look at their receiver. The others take it. -/
def looks (m : String) : Bool :=
  m = "iter" ∨ m = "len" ∨ m = "is_empty" ∨ m = "first" ∨ m = "last" ∨ m = "get" ∨ m = "as_ref" ∨ m = "contains" ∨ m = "as_slice" ∨ m = "windows" ∨ m = "clone" ∨
    m = "to_vec" ∨ m = "is_some" ∨ m = "is_none" ∨ m = "partition_point" ∨ m = "split_at" ∨ m = "as_chunks" ∨ m = "as_flattened" ∨ m = "as_str" ∨ m = "keywords" ∨
    m = "first_match" ∨ m = "brand_safety_verdict" ∨ m = "brand_safety_risk" ∨ m = "contains_keyword_sequence" ∨ telemetryMethod m

/-- The places in a list, for `iter_mut`. -/
def pointers (r : Ref) (n : Nat) : List (Val X) := (List.range n).map fun i => .ref { r with path := r.path ++ [.at_ i] }

def receiver (m : String) (e : Rs) : M X (Val X) := if looks m then look R ev e else ev e

/-- A method with a text of its own, on `v`, a look at the value of `e`. -/
def callText (e as : Rs) (v : Val X) (file : String) (text : Rs) : M X (Val X) := do
  let s ← match selfOf text with
    | .change => (do let r ← place ev e; pure (.ref r) : M X (Val X))
    | .look => pure v
    | .value => ev e
  let vs ← args ev as
  runText ev (typeOf v) file text (s :: vs)

/-- A method of the library, or one with a text on a value that has no place. -/
def callOn (e : Rs) (m : String) (as : Rs) : M X (Val X) := do
  let v ← receiver R ev m e
  let vs ← args ev as
  if takesFn m then match lastFn vs with
    | .some (vs, f) => higher m v (applyTo T R ev f) vs
    | .none => stuck
  else match T.method (typeOf v) m with
    | .some (file, text) => runText ev (typeOf v) file text (v :: vs)
    | .none => lift (method R m v vs)

def callMethod (e : Rs) (m : String) (as : Rs) : M X (Val X) :=
  -- `AdDrops::extend` writes to a log for the ad server. Nothing here reads it.
  if m = "extend" ∧ e = .field (.var "query") "ad_drops" then do let _ ← args ev as; pure .unit
  else if m = "iter_mut" then do
    let r ← place ev e
    match ← lookAt r with | .list l => pure (.list (pointers r l.length)) | _ => stuck
  else if m = "get_mut" then do
    let r ← place ev e
    match ← args ev as, ← lookAt r with
    | [.int n _], .list l => pure (if n.toNat < l.length then .some (.ref { r with path := r.path ++ [.at_ n.toNat] }) else .none)
    | _, _ => stuck
  else if isWrite m (argCount as) then do
    let r ← pointer ev e
    let vs ← args ev as
    let v ← takeAt r
    let p ← lift (write m v vs)
    putAt r p.2
    pure p.1
  else if writesWith m then do
    let r ← pointer ev e
    match ← args ev as with
    | [f] => writeWith T R ev m r f
    | _ => stuck
  else if isPlace e ∨ e = .path "METRICS" then do
    let v ← look R ev e
    match T.method (typeOf v) m with
    | .some (file, text) => callText ev e as v file text
    | .none => callOn T R ev e m as
  else callOn T R ev e m as

/-! ## Expressions -/

def constant (p : String) : M X (Val X) := do
  let h ← here
  if p = "None" then pure .none
  else if p = "u64::MAX" then pure (.int 18446744073709551615 false)
  else match T.constant p with
    | .some (.const _ (.ty t _) e) => do let v ← ev e; if t = "i32" ∨ t = "i64" then lift (castTo R t v) else pure v
    | .some (.const _ _ e) => ev e
    | .some _ => stuck
    | .none => pure (.tag (named h.1 p))

/-- `let x;` -/
def nameOf : Rs → String | .var x => x | _ => ""

/-- One step of the evaluator. `ev` runs what is inside. -/
def step : Rs → M X (Val X)
  | .int n s => pure (.int n (s = "i32" ∨ s = "i64"))
  | .flt m e => pure (.flt (R.literal m e) true)
  | .str s => pure (.str s)
  | .bool b => pure (.bool b)
  | .tup es => do let vs ← args ev es; pure (if vs.isEmpty then .unit else .tup vs)
  | .arr es => do let vs ← args ev es; pure (.list vs)
  | .rep e n => do
    let v ← lift (← ev e).copy
    match ← ev n with | .int n _ => pure (.list ((List.replicate n.toNat v).map Val.borrow)) | _ => stuck
  | .var x => do
    match ← variable? x with
    | .some (r, true, _) => takeAt r
    | .some (_, false, v) => pure v
    | .none => pure (.tag x)
  | .path p => constant T R ev p
  | .addr e => look R ev e
  | .addrMut e => do let r ← pointer ev e; pure (.ref r)
  | .deref e => look R ev e
  | .field e f => do let v ← ev e; through R f v
  | .index e i => look R ev (.index e i)
  | .not e => do let b ← truth (← ev e); pure (.bool !b)
  | .and a b => do if ← truth (← ev a) then ev b else pure (.bool false)
  | .or a b => do if ← truth (← ev a) then pure (.bool true) else ev b
  | .bin op a b => do let v ← ev a; let w ← ev b; lift (binary R op v w)
  | .cast e (.ty t .nil) => do let v ← ev e; lift (castTo R t v)
  | .tryE e => do
    match ← ev e with
    | .some v => pure v
    | .none => early .none
    | _ => stuck
  | .range a b =>
    if a = .nil then do let v ← ev b; pure (.con "Range" [nat 0, v])
    else if b = .nil then do let v ← ev a; pure (.con "From" [v])
    else do let v ← ev a; let w ← ev b; pure (.con "Range" [v, w])
  | .struct n fs b => do
    let h ← here
    let n := named h.1 n
    if n = "ScoredPost" then fails .forged else do
      let vs ← inits ev fs
      if b = .nil then pure (.struct n vs) else do
        let w ← ev b
        pure (.struct n (vs ++ others vs w))
  | .clos ps b => fun s => .ok (.clo s.tail.length (depth s) ps b) s
  | .call (.path p) as => do
    let vs ← args ev as
    if p = "Some" then match vs with | [v] => pure (.some v) | _ => stuck else pure (.con p vs)
  | .call (.var f) as =>
    if f = "while" then match as with
      | .cons c (.cons b .nil) => whileOnce (do if ← truth (← ev c) then do let _ ← ev b; pure true else pure false) (ev (.call (.var f) as))
      | _ => stuck
    else if f = "..=" then do
      match ← args ev as with
      | [a, .int b s] => pure (.con "Range" [a, .int (b + 1) s])
      | _ => stuck
    else do
      let known ← variable? f
      let vs ← args ev as
      match known with
      | .some (_, _, .ref r) => do let g ← lookAt r; applyTo T R ev g vs
      | .some (_, _, g) => applyTo T R ev g vs
      | .none => callFn T R ev f vs
  | .mcall e m _ as => callMethod T R ev e m as
  | .letS p _ e b => if e = .nil then do push [(nameOf p, .moved)]; pure .unit else do
    let v ← ev e
    match ← lift (bindPat p v) with
    | .some b => do push b; pure .unit
    -- The block after `else` has to leave.
    | .none => do let _ ← ev b; stuck
  | .semi e => do let _ ← ev e; pure .unit
  | .blk ss => inBlock (seq ev ss)
  | .letc p e => do
    let v ← ev e
    match ← lift (bindPat p v) with
    | .some b => do push b; pure (.bool true)
    | .none => pure (.bool false)
  | .ite c t f => inBlock do if ← truth (← ev c) then ev t else ev f
  | .mtch e as => do let v ← ev e; arms ev as v
  | .assign p e => do let v ← ev e; let r ← place ev p; putAt r v; pure .unit
  | .opAssign op p e => do
    let w ← ev e
    let r ← place ev p
    let v ← lookAt r
    let u ← lift (binary R op v w)
    putAt r u
    pure .unit
  | .cont => fun s => .cont s
  | .brk => fun s => .brk s
  | .ret e => do let v ← ev e; early v
  | .forE p e b => do
    let v ← ev e
    match items v with
    | .some l => loop (fun v => do bindTo p v; let _ ← ev b; pure ()) l
    | .none => stuck
  | _ => stuck
end

def eval (T : Texts) (R : Reads X) : Nat → Rs → M X (Val X)
  | 0 => fun _ => fails .tired
  | n+1 => step T R (eval T R n)

/-! ## The texts -/

/-- Functions, by the file of the caller. Two files have a function of the same name only if both are private. -/
def functions (file f : String) : Option (String × Rs) := match f with
  | "insert_prompts" => some ("selector", Src.insertPrompts)
  | "insert_who_to_follow" => some ("selector", Src.insertWhoToFollow)
  | "insert_video_carousel" => some ("selector", Src.insertVideoCarousel)
  | "drop_carousel_if_who_to_follow_present" => some ("selector", Src.dropCarouselIfWhoToFollowPresent)
  | "pin_push_to_home" => some ("selector", Src.pinPushToHome)
  | "insert_frames" => some ("selector", Src.insertFrames)
  | "insert_planned_frames" => some ("selector", Src.insertPlannedFrames)
  | "insert_feed_survey" => some ("selector", Src.insertFeedSurvey)
  | "partition_feed_items" => some ("selector", Src.partitionFeedItems)
  | "build_non_selected" => some ("selector", Src.buildNonSelected)
  | "select_ads_only" => some ("selector", Src.selectAdsOnly)
  | "BlenderSelector::new" => some ("selector", Src.newBlender)
  | "SafeGapAdsBlender::default" => some ("safe_gap", Src.newSafeGap)
  | "has_avoid" => some ("util", Src.hasAvoid)
  | "is_high_risk" => some ("util", Src.isHighRisk)
  | "is_medium_risk" => some ("util", Src.isMediumRisk)
  | "find_safe_gaps" => some ("util", Src.findSafeGaps)
  | "compute_spacing" => some ("util", Src.computeSpacing)
  | "is_bsr_low_ad" => some ("util", Src.isBsrLowAd)
  | "is_bsr_high_ad" => some ("util", Src.isBsrHighAd)
  | "is_bsr_ias_ad" => some ("util", Src.isBsrIasAd)
  | "low_risk_block" => some ("util", Src.lowRiskBlock)
  | "handle_block" => some ("util", Src.handleBlock)
  | "keyword_block" => some ("util", Src.keywordBlock)
  | "should_drop_bsr_low" => some ("util", Src.shouldDropBsrLow)
  | "should_drop_handle" => some ("util", Src.shouldDropHandle)
  | "posts_to_feed_items" => some ("util", Src.postsToFeedItems)
  | "interleave_and_finalize" => some ("util", Src.interleaveAndFinalize)
  | "truncate_recording_drops" => some ("drops", Src.truncateRecordingDrops)
  | "AdRules::new" => some ("neighbours", Src.newRules)
  | "NeighbourChecker::new" => some ("neighbours", Src.newChecker)
  | "PostClass::of" => some ("neighbours", Src.postClass)
  | "ClassCounts::of" => some ("neighbours", Src.classCounts)
  | "assemble" => some ("neighbours", Src.assemble)
  | "page_capacity" => some ("neighbours", Src.pageCapacity)
  | "unplaceable_drop" => some ("neighbours", Src.unplaceableDrop)
  | "safe_slot_estimate" => some ("neighbours", Src.safeSlotEstimate)
  | "blend_with_load" => some ("slot_spread", Src.blendWithLoad)
  | "spread_slots" => some ("slot_spread", Src.spreadSlots)
  | "assign" => some ("slot_spread", Src.assign)
  | "pick" => some ("slot_spread", Src.pick)
  | "nearest" => some ("slot_spread", Src.nearest)
  | "unpaired_drop" => some ("slot_spread", Src.unpairedDrop)
  | "low_risk_shortage_drop" => some ("slot_spread", Src.lowRiskShortageDrop)
  | "assign_ads_to_gaps" => some ("safe_gap", Src.assignAdsToGaps)
  | "find_best_gap" => some ("safe_gap", Src.findBestGap)
  | "push_post" => some ("time_gap", Src.pushPost)
  | "push_ad" => some ("time_gap", Src.pushAd)
  | "assemble_time_gap" => some ("time_gap", Src.assembleTimeGap)
  | "Layout::new" => some ("least_movement", Src.newLayout)
  | "match_pairs" => some ("least_movement", Src.matchPairs)
  | "augment" => some ("least_movement", Src.augment)
  | "is_strict_subset" => some ("least_movement", Src.isStrictSubset)
  | "candidate_pairs" => some ("least_movement", Src.candidatePairs)
  | "nearest_to" => some ("least_movement", Src.nearestTo)
  | "select" => if file = "least_movement" then some ("least_movement", Src.leastSelect) else none
  | "blend" => if file = "least_movement" then some ("least_movement", Src.leastBlend) else if file = "slot_spread" then some ("slot_spread", Src.blend) else none
  | "blend_with_drops" =>
    if file = "least_movement" then some ("least_movement", Src.leastBlendWithDrops) else if file = "multi_risk" then some ("multi_risk", Src.multiRiskBlend) else none
  | "blend_impl" =>
    if file = "partition_organic" then some ("partition_organic", Src.partitionBlend) else if file = "safe_gap" then some ("safe_gap", Src.safeGapBlend)
    else if file = "time_gap" then some ("time_gap", Src.timeGapBlend) else none
  | _ => none

/-- What each blender defines of the trait `AdsBlender`. The rest are the defaults of the trait. -/
def methods (type m : String) : Option (String × Rs) :=
  let blender (file own : String) (text : Rs) : Option (String × Rs) :=
    if m = own then some (file, text) else match m with
    | "blend" => some ("ads", Src.blendAds)
    | "blend_inner" => some ("ads", Src.blendInner)
    | "blend_inner_with_drops" => some ("ads", Src.blendInnerWithDrops)
    | _ => none
  match type with
  | "BlenderSelector" => if m = "select" then some ("selector", Src.select) else none
  | "SlotSpreadAdsBlender" => blender "slot_spread" "blend_inner_with_drops" Src.slotSpread
  | "PartitionOrganicAdsBlender" => blender "partition_organic" "blend_inner" Src.partitionOrganic
  | "SafeGapAdsBlender" => blender "safe_gap" "blend_inner" Src.safeGap
  | "MultiRiskAdsBlender" => blender "multi_risk" "blend_inner_with_drops" Src.multiRisk
  | "LeastMovementAdsBlender" => blender "least_movement" "blend_inner_with_drops" Src.leastMovement
  | "TimeGapAdsBlender" => blender "time_gap" "blend_inner" Src.timeGap
  | "TimeGapConfig" => match m with
    | "normalized_dwell" => some ("time_gap", Src.normalizedDwell) | "need_sec" => some ("time_gap", Src.needSec) | _ => none
  | "NeighbourChecker" => match m with
    | "fit" => some ("neighbours", Src.fit) | "compatible" => some ("neighbours", Src.compatible) | "class" => some ("neighbours", Src.classOf)
    | "tweet_id" => some ("neighbours", Src.tweetId) | _ => none
  | "UserAdLoad" => match m with
    | "for_page" => some ("user_load", Src.forPage) | "kept_count" => some ("user_load", Src.keptCount) | "thin" => some ("user_load", Src.thin) | _ => none
  | "PageScoreTiers" => if m = "tier" then some ("user_load", Src.tier) else none
  | "Layout" => match m with
    | "run" => some ("least_movement", Src.run) | "membership" => some ("least_movement", Src.membership) | "place_tight" => some ("least_movement", Src.placeTight)
    | "best_choice" => some ("least_movement", Src.bestChoice) | "choices" => some ("least_movement", Src.choices) | "choice" => some ("least_movement", Src.choice)
    | "movement" => some ("least_movement", Src.movement) | _ => none
  | _ => none

def constants (p : String) : Option Rs := match p with
  | "RESULT_SIZE" => some Src.resultSize
  | "PROMPTS_POSITION" => some Src.promptsPosition
  | "WHO_TO_FOLLOW_POSITION" => some Src.whoToFollowPosition
  | "FEED_SURVEY_POSITION" => some Src.feedSurveyPosition
  | "MIN_POSTS_FOR_ADS" => some Src.minPostsForAds
  | "MIN_REQUESTED_GAP" => some Src.minRequestedGap
  | "DEFAULT_SPACING" => some Src.defaultSpacing
  | "MIN_KEEP_PCT" => some Src.minKeepPct
  | "PAGE_TIERS" => some Src.pageTiers
  | "SLACK_WEIGHT" => some Src.slackWeight
  | "FIRST_AD_SLACK_WEIGHT" => some Src.firstAdSlackWeight
  | _ => none

def published : Texts := ⟨functions, methods, constants⟩

/-! ## The selector -/

/-- A feed item as the struct of the release. -/
def itemV (R : Reads X) (i : FeedItem X) : Val X := .struct "FeedItem" [("position", .int i.position true), ("item", match i.item with
  | .post p => .some (.con "Item::Post" [.post p])
  | .frame f => .some (.con "Item::Frame" [.frame f])
  | .other x => .some (.con (R.kind x) [.load x])
  | .unset => .none)]

/-- Back again. An item with a borrowed or a blank post is none. -/
def asItem (R : Reads X) : Val X → Option (FeedItem X)
  | .struct "FeedItem" [("position", .int p _), ("item", v)] => match v with
    | .none => some ⟨p, .unset⟩
    | .some (.con k [.post q]) => if k = "Item::Post" then some ⟨p, .post q⟩ else none
    | .some (.con k [.frame f]) => if k = "Item::Frame" then some ⟨p, .frame f⟩ else none
    | .some (.con k [.load x]) => if k = R.kind x then some ⟨p, .other x⟩ else none
    | _ => none
  | _ => none

def asItems (R : Reads X) : List (Val X) → Option (List (FeedItem X))
  | [] => some []
  | v :: vs => match asItem R v, asItems R vs with | some i, some is => some (i :: is) | _, _ => none

/-- What `build_non_selected` keeps count of: a blank post, or an ad that is not in the feed. -/
inductive Left (X : Type) | post | ad (x : X)
  deriving DecidableEq
def asLeft : Val X → Option (Left X)
  | .struct "FeedItem" [("position", .int 0 _), ("item", .some (.con k [v]))] => match v with
    | .blank => if k = "Item::Post" then some .post else none
    | .load x => if k = "Item::Ad" then some (.ad x) else none
    | _ => none
  | _ => none
def asLefts : List (Val X) → Option (List (Left X))
  | [] => some []
  | v :: vs => match asLeft v, asLefts vs with | some i, some is => some (i :: is) | _, _ => none

structure Selected (X : Type) where
  items : List (FeedItem X)
  left : List (Left X)

/-- `SelectResult` as the runner gets it. -/
def asSelected (R : Reads X) : Val X → Option (Selected X)
  | .struct "SelectResult" fs => match fieldOf "selected" fs, fieldOf "non_selected" fs with
    | some (.list a), some (.list b) => match asItems R a, asLefts b with | some a, some b => some ⟨a, b⟩ | _, _ => none
    | _, _ => none
  | _ => none

/-- A run of one function on an empty stack. -/
def result (m : M X (Val X)) : Res (Val X) := match m [] with
  | .ok v _ => .ok v
  | .no w => .error w
  | _ => .error .stuck

/-- `BlenderSelector::new().run(query, candidates, PipelineStage::Selector)` -/
def runM (T : Texts) (R : Reads X) (n : Nat) (q : Query X) (cs : List (FeedItem X)) : M X (Val X) := do
  let s ← runText (eval T R n) "BlenderSelector" "selector" Src.newBlender []
  runText (eval T R n) "BlenderSelector" "selector" Src.selectorRun [s, .query q, .list (cs.map (itemV R)), .tag "PipelineStage::Selector"]

/-- **The text of the selector** on a query and the items that reached it, with fuel `n`. -/
def runSelector (T : Texts) (R : Reads X) (n : Nat) (q : Query X) (cs : List (FeedItem X)) : Res (Selected X) :=
  match result (runM T R n q cs) with
  | .ok v => match asSelected R v with | some r => .ok r | none => .error .stuck
  | .error w => .error w

end BlenderProof
