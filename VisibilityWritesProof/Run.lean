import TimelineProof.Semantics

/-!
# Running the `apply` of a two-phase hydrator

`runApply` runs a parsed `fn apply(&self, query, candidates, fetched)` whose body is one loop over the posts. It is a program. It writes to every place that the text names, whether that
is a post or the fetched value, and it knows nothing about which fields should stay.

**Supported.**

* The loop: `for (c, p) in candidates.iter_mut().zip(e) { .. }` and `for (p, c) in candidates.iter_mut().enumerate() { .. }`. `zip` stops at the shorter side and leaves the other
  posts alone.
* Statements: `c.f = e;`, `let p = e;`, `if let p = e { .. }` with or without `else`, and blocks. A variable is gone after the block that declared it.
* Expressions: variables, fields, `None`, `Some(e)`, tuples, `&e` and whole numbers.
* `m.remove(&k)` on a map in a variable or in a field of one. It gives the entry and **takes it out of the map**, so a later round does not find it.
* `o.map_or(d, |p| e)`. The closure has no effect.
* Patterns: variables, `_`, tuples and `Some(p)`.

Everything else has no meaning here and gives `none`: other methods, calls, operators, `return`, `continue`, `*c = e`, and an assignment to a field that the value does not have.

**Values** are those of `TimelineProof`, and so are `assoc`, `put`, `store`, `mapGet` and `Match.seq`. A map is a list of entries, and a lookup takes the first one for its key.
While the loop runs, the list of posts cannot be read, as in Rust. Types, moves and `mut` are not checked, because rustc has done that for the published text.

**A gap.** A post is a value here, and in Rust it is a `&mut`. So `let d = c;` gives a copy, and a later write to `d` would miss the post. `Fits` in `Follow.lean` refuses every text that
uses the post otherwise than in `c.f = e;`, and none of the seven does.

This is a definition. `checks/VisibilityWrites.py` compares it with compiled Rust on samples. It is not proven to match rustc.
-/
namespace VisibilityWrites
open TimelineProof (Val Env assoc store mapGet)
open Bridge (Rs)
set_option autoImplicit false

/-! ## Expressions -/

/-- An expression without an effect. A sequence, such as the arguments of a call, gives the tuple of its values. -/
def value : Rs → Env → Option Val
  | .nil, _ => some (.tup [])
  | .cons a t, s => match value a s, value t s with
    | some v, some (.tup vs) => some (.tup (v :: vs))
    | _, _ => none
  | .int n _, _ => some (.nat n)
  | .var x, s => assoc x s
  | .path p, _ => if p = "None" then some (.ctor "None" []) else none
  | .addr a, s => value a s
  | .field a f, s => match value a s with
    | some (.struct _ fs) => assoc f fs
    | _ => none
  | .tup es, s => value es s
  | .call f as, s => match f, value as s with
    | .path p, some (.tup [v]) => if p = "Some" then some (.ctor "Some" [v]) else none
    | _, _ => none
  | _, _ => none

/-- Patterns against values, one for one. `none`: no meaning. `some none`: no match. Otherwise the new variables. -/
def hit : Rs → List Val → TimelineProof.Match
  | .nil, vs => match vs with
    | [] => some (some [])
    | _ :: _ => none
  | .cons p ps, vs => match vs with
    | v :: vs => TimelineProof.Match.seq (hit p [v]) (hit ps vs)
    | [] => none
  | .wild, _ => some (some [])
  | .var x, vs => match vs with
    | [v] => some (some [(x, v)])
    | _ => none
  | .tup ps, vs => match vs with
    | [.tup us] => hit ps us
    | _ => none
  | .call f ps, vs => match f, vs with
    | .path p, [.ctor n us] => if p = "Some" then if n = "Some" then hit ps us else if n = "None" then some none else none else none
    | _, _ => none
  | _, _ => none

/-- The entries for other keys. A lookup takes the first entry for its key, so all entries for `k` go. -/
def without (k : Nat) (es : List (Nat × Val)) : List (Nat × Val) := es.filter fun e => e.1 != k

/-- A lookup as an `Option`. -/
def found : Option Val → Val
  | some v => .ctor "Some" [v]
  | none => .ctor "None" []

/-- `m.remove(&k)`: the entry, and the variables with the smaller map. `k` is the list of arguments. -/
def take (m : Rs) (k : Option Val) (s : Env) : Option (Val × Env) :=
  match k, value m s with
  | some (.tup [.nat k]), some (.map es) => (store m (.map (without k es)) s).map fun t => (found (mapGet k es), t)
  | _, _ => none

/-- `o.map_or(d, |p| b)`. Rust evaluates `d` in any case. -/
def mapOr (as : Rs) (o : Val) (s : Env) : Option Val :=
  match as with
  | .cons d (.cons (.clos (.cons p .nil) b) .nil) => (value d s).bind fun d => match o with
    | .ctor n [v] => if n = "Some" then match hit p [v] with
        | some (some bs) => value b (bs ++ s)
        | _ => none
      else none
    | .ctor n [] => if n = "None" then some d else none
    | _ => none
  | _ => none

/-- An expression, and the variables after it. Only `remove` changes them. -/
def expr : Rs → Env → Option (Val × Env)
  | .mcall r m _ as, s =>
    if m = "remove" then take r (value as s) s
    else if m = "map_or" then (expr r s).bind fun o => (mapOr as o.1 o.2).map fun v => (v, o.2)
    else none
  | e, s => (value e s).map fun v => (v, s)

/-! ## Statements -/

/-- Leave a block: only the oldest `n` variables stay. -/
def leave (n : Nat) (t : Env) : Env := t.drop (t.length - n)

/-- The variables of a pattern that must match. -/
def declare (m : TimelineProof.Match) (s : Env) : Option Env :=
  match m with
  | some (some bs) => some (bs ++ s)
  | _ => none

/-- `if let`: `f` runs if the pattern matched, and `g` if it did not. -/
def enter (f g : Env → Option Env) (m : TimelineProof.Match) (s : Env) : Option Env :=
  match m with
  | some (some bs) => (f (bs ++ s)).map (leave s.length)
  | some none => g s
  | none => none

/-- The variables after a statement or a list of statements. The post is one of them. -/
def exec : Rs → Env → Option Env
  | .nil, s => some s
  | .cons h t, s => (exec h s).bind fun s => exec t s
  | .blk ss, s => (exec ss s).map (leave s.length)
  | .semi e, s => exec e s
  -- `()`, which the parser puts in the place of a missing `else`
  | .tup es, s => if es = .nil then some s else none
  | .letS p _ e els, s => if els = .nil then (expr e s).bind fun r => declare (hit p [r.1]) r.2 else none
  | .ite b t e, s => match b with
    | .letc p x => (expr x s).bind fun r => enter (exec t) (exec e) (hit p [r.1]) r.2
    | _ => none
  | .assign p e, s => match p with
    | .field a f => match a with
      | .var x => (expr e s).bind fun r => store (.field (.var x) f) r.1 r.2
      | _ => none
    | _ => none
  | _, _ => none

/-! ## The loop -/

/-- After a round: the post, which is the newest variable left, and then the other rounds. -/
def onward (go : Env → Option (List Val)) (t : Env) : Option (List Val) :=
  match t with
  | (_, w) :: s => (go s).map fun ws => w :: ws
  | [] => none

/-- One round for each pair of a post and an item. `c` is the post and `p` the pattern of the item. Posts without an item stay as they are. -/
def rounds (c : String) (p : Rs) (body : Env → Option Env) : List Val → List Val → Env → Option (List Val)
  | [], _, _ => some []
  | v :: vs, [], _ => some (v :: vs)
  | v :: vs, u :: us, s => (declare (hit p [u]) ((c, v) :: s)).bind fun t => (body t).bind fun t =>
      onward (rounds c p body vs us) (leave (s.length + 1) t)

/-- What the loop goes over besides the posts `cs`: the name of the post, the pattern of the item, and the argument of `zip`. `none` in its place is `enumerate`. -/
def header (cs : String) : Rs → Rs → Option (String × Rs × Option Rs)
  | .tup (.cons (.var c) (.cons p .nil)), .mcall (.mcall (.var x) "iter_mut" .nil .nil) "zip" .nil (.cons e .nil) =>
    if x = cs then some (c, p, some e) else none
  | .tup (.cons p (.cons (.var c) .nil)), .mcall (.mcall (.var x) "iter_mut" .nil .nil) "enumerate" .nil .nil =>
    if x = cs then some (c, p, none) else none
  | _, _ => none

/-- The items for `n` posts: the elements of the list, or the positions. -/
def items (e : Option Rs) (n : Nat) (s : Env) : Option (List Val) :=
  match e with
  | some e => match value e s with
    | some (.list us) => some us
    | _ => none
  | none => some ((List.range n).map .nat)

/-- `for p in it { body }` over the posts `vs`. -/
def over (cs : String) (p it : Rs) (body : Env → Option Env) (vs : List Val) (s : Env) : Option (List Val) :=
  (header cs p it).bind fun h => (items h.2.2 vs.length s).bind fun us => rounds h.1 h.2.1 body vs us s

/-- The name of a parameter `x` or `mut x`. -/
def paramName : Rs → Option String
  | .var x => some x
  | .bindMut x => some x
  | _ => none

/-- **The posts after the parsed `apply` `f`.** `none`: the evaluator gives the text no meaning on these values. -/
def runApply (f : Rs) (self query fetched : Val) (vs : List Val) : Option (List Val) :=
  match f with
  | .fn _ (.cons (.param (.var a) _) (.cons (.param (.var q) _) (.cons (.param (.var cs) _) (.cons (.param z _) .nil)))) _ (.blk (.cons (.forE p it b) .nil)) =>
    (paramName z).bind fun z => over cs p it (exec b) vs [(z, fetched), (q, query), (a, self)]
  | _ => none

/-- The same as a function on lists of posts. Without a result the posts stay as they were. `VisibilityWritesProof/Defined.lean` says when there is a result. -/
def applyText (f : Rs) (self query fetched : Val) (vs : List Val) : List Val := (runApply f self query fetched vs).getD vs

tl_eqns value hit found take mapOr expr leave declare enter exec onward rounds header items over paramName runApply applyText

end VisibilityWrites
