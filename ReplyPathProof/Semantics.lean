import ReplyPathProof.Source
import ScoringInputProof.Semantics

/-!
A small evaluator for the Rust that builds a reply of the ranker.

It extends `ScoringInputProof/Semantics.lean`: the values, variables, places, operators and most methods are those, so the parsed
`compute` and `served_pre_dpp_scores` of that file can be called from here. Added are literal and `_` patterns, guards, `let .. else`,
an index, `await`, a blocking task, a sort in place, and a few methods.

**Waiting.** `e.await` is the value of `e`. So a call that never answers is not modelled: each outside function gives a value or panics.

**A blocking task** (`tokio::task::spawn_blocking`) runs its closure at once. It gives `Ok` with the value, or `Err` if the closure panics
or the runtime gives the task up (`dropped`). This is tokio's documented behaviour for a build that unwinds.

**`sort_by`** gives whatever `sorts` says, which may be a panic: Rust allows a panic if the closure is no total order.

**No answer.** `stuck` means that the evaluator gives no meaning. A theorem that states a result, or a panic, rules it out. A closure with
an effect is refused (`safe`), except in a blocking task, whose variables nobody sees again.

This is a definition. It is compared with rustc on samples, not proved against it.
-/
namespace ReplyPathProof
open Bridge (Rs Val FloatModel IntTy assoc)
open ScoringInputs (Ans Ent Env Res Place Arg Fun Fn Match)
variable {F : Type}

structure Ctx (F : Type) where
  fm : FloatModel F
  consts : List (String × Val F) := []
  fns : List (String × Fn F) := []
  /-- Methods of types from other files. The receiver comes first. -/
  meths : List (String × (List (Val F) → Ans (Val F))) := []
  /-- What `unwrap_or_default` returns for `None`. The caller's type decides it. -/
  dflt : Option (Val F) := none
  /-- The runtime gives up a blocking task. -/
  dropped : Bool := false
  /-- `sort_by` with this closure. -/
  sorts : Rs → List (Val F) → Ans (List (Val F)) := fun _ _ => .stuck "sort_by"

/-! ## Patterns -/

mutual
def pat : Rs → Val F → Match F
  | .wild, _ => some (some [])
  | .var x, v => some (some [(x, .val v)])
  | .bindMut x, v => some (some [(x, .val v)])
  | .bool b, v => match v with | .bool c => some (if b = c then some [] else none) | _ => none
  | .int n _, v => match v with | .int _ k => some (if (n : Int) = k then some [] else none) | _ => none
  | .tup ps, v => match v with | .tup vs => pats ps vs | _ => none
  | .path p, v => if p = "None" then match v with
      | .none => some (some [])
      | .some _ => some none
      | _ => none
    else none
  | .call f ps, v => match f with
    | .path p => if p = "Some" then match v with
        | .none => some none
        | .some u => pats ps [u]
        | _ => none
      else if p = "Ok" ∨ p = "Err" then match v with
        | .ctor q us => if q = p then pats ps us else some none
        | _ => none
      else none
    | _ => none
  | _, _ => none
def pats : Rs → List (Val F) → Match F
  | .nil, [] => some (some [])
  | .cons p ps, v :: vs => ScoringInputs.Match.seq (pat p v) (pats ps vs)
  | _, _ => none
end

/-! ## Methods -/

abbrev Meth (F : Type) := Ctx F → Val F → List (Arg F) → Env F → Res F (Val F)

/-- `0, 1, ..` next to the elements. -/
def numbered : Nat → List (Val F) → List (Val F)
  | _, [] => []
  | n, v :: vs => .tup [.int .usize n, v] :: numbered (n + 1) vs

/-- `f64::clamp`: a panic unless `lo <= hi`. -/
def clampF (fm : FloatModel F) (x lo hi : F) : F :=
  let x := if fm.lt x lo then lo else x
  if fm.lt hi x then hi else x

abbrev unit : Val F := .tup []

namespace M
def enumerate : Meth F
  | _, .list vs, [], s => .ok (.list (numbered 0 vs)) s
  | _, _, _, _ => .stuck "enumerate"
def andThen : Meth F
  | _, .some v, [.fn f], s => f [v] s
  | _, .none, [.fn _], s => .ok .none s
  | _, _, _, _ => .stuck "and_then"
def isNoneOr : Meth F
  | _, .some v, [.fn f], s => f [v] s
  | _, .none, [.fn _], s => .ok (.bool true) s
  | _, _, _, _ => .stuck "is_none_or"
def mapOr : Meth F
  | _, .some v, [.val _, .fn f], s => f [v] s
  | _, .none, [.val d, .fn _], s => .ok d s
  | _, _, _, _ => .stuck "map_or"
def mapErr : Meth F
  | _, .ctor "Ok" [v], [.fn _], s => .ok (.ctor "Ok" [v]) s
  | _, .ctor "Err" [e], [.fn f], s => (f [e] s).bind fun e s => .ok (.ctor "Err" [e]) s
  | _, _, _, _ => .stuck "map_err"
def take : Meth F
  | _, .list vs, [.val (.int _ n)], s => .ok (.list (vs.take n.toNat)) s
  | _, _, _, _ => .stuck "take"
def clamp : Meth F
  | G, .flt x, [.val (.flt lo), .val (.flt hi)], s => if G.fm.le lo hi then .ok (.flt (clampF G.fm x lo hi)) s else .panic
  | _, _, _, _ => .stuck "clamp"
/-- Of a slice or a string. -/
def isEmpty : Meth F
  | _, .list vs, [], s => .ok (.bool vs.isEmpty) s
  | _, .str t, [], s => .ok (.bool (t == "")) s
  | _, _, _, _ => .stuck "is_empty"
end M

/-- A method of `ScoringInputProof/Semantics.lean` that borrows no map. -/
def old (m : ScoringInputs.Meth F) : Meth F := fun G v as s => m { fm := G.fm, dflt := G.dflt } none v as s

/-- The value of a `u64` key in a map with one entry for each key. -/
def lookup (es : List (Val F × Val F)) (k : Int) : Option (Val F) :=
  (es.find? fun p => match p.1 with | .int .u64 j => decide (j = k) | _ => false).map (·.2)
/-- `HashMap::get` with a `u64` key. For anything else it is the older method. -/
def M.get : Meth F
  | _, .map es, [.val (.int .u64 k)], s => .ok (match lookup es k with | some v => .some v | none => .none) s
  | G, v, as, s => old ScoringInputs.M.get G v as s

def methods : List (String × Meth F) :=
  [("enumerate", M.enumerate), ("and_then", M.andThen), ("is_none_or", M.isNoneOr), ("map_or", M.mapOr), ("map_err", M.mapErr), ("take", M.take),
   ("clamp", M.clamp), ("is_empty", M.isEmpty), ("clone", old ScoringInputs.M.same), ("iter", old ScoringInputs.M.iter), ("as_ref", old ScoringInputs.M.same),
   ("as_deref", old ScoringInputs.M.same), ("collect", old ScoringInputs.M.collect), ("is_some_and", old ScoringInputs.M.isSomeAnd), ("map", old ScoringInputs.M.map),
   ("unwrap_or", old ScoringInputs.M.unwrapOr), ("unwrap_or_default", old ScoringInputs.M.unwrapOrDefault), ("zip", old ScoringInputs.M.zip),
   ("then", old ScoringInputs.M.then_), ("len", old ScoringInputs.M.len), ("is_finite", old ScoringInputs.M.isFinite), ("get", M.get), ("copied", old ScoringInputs.M.same),
   ("with_label_values", old (ScoringInputs.M.metric (.ctor "metric" []))), ("inc", old (ScoringInputs.M.metric unit)),
   ("observe", old (ScoringInputs.M.metric unit))]

/-- A method of this file, or else of another one. -/
def method (G : Ctx F) (m : String) (v : Val F) (as : List (Arg F)) (s : Env F) : Res F (Val F) :=
  match assoc m methods with
  | some f => f G v as s
  | none => match assoc m G.meths, ScoringInputs.vals as with
    | some f, some vs => (f (v :: vs)).res s
    | _, _ => .stuck m

/-! ## Operators -/

/-- Strings are compared too. The rest is as in `ScoringInputs`. -/
def binop (fm : FloatModel F) (op : String) (x y : Val F) : Ans (Val F) :=
  match x, y with
  | .str a, .str b => if op = "!=" then .ok (.bool (a != b)) else if op = "==" then .ok (.bool (a == b)) else .stuck op
  | x, y => ScoringInputs.binop fm op x y

/-- `as f64` of an integer, and the casts between integers. -/
def castTo (fm : FloatModel F) (t : Rs) (v : Val F) : Option (Val F) :=
  match t, v with
  | .ty "f64" .nil, .int .usize n => some (.flt (fm.ofInt n))
  | t, v => ScoringInputs.castTo t v

/-- `v[i]`. Outside the list Rust panics. -/
def at' (v i : Val F) : Ans (Val F) :=
  match v, i with
  | .list vs, .int .usize n => match vs[n.toNat]? with
    | some x => .ok x
    | none => .panic
  | _, _ => .stuck "index"

/-- Log macros. Their arguments are only shown. -/
def logs : List String := ["tracing::error!", "tracing::warn!", "tracing::info!", "tracing::debug!"]

/-- The error of a blocking task that did not finish. -/
def joinError : Val F := .ctor "Err" [.ctor "JoinError" []]
/-- What `spawn_blocking(..).await` gives. -/
def joined (dropped : Bool) (r : Res F (Val F)) (s : Env F) : Res F (Val F) :=
  if dropped then .ok joinError s else match r with
    | .ok v _ | .ret v _ => .ok (.ctor "Ok" [v]) s
    | .panic => .ok joinError s
    | .stuck w => .stuck w

/-- Where a `&mut` parameter writes. `&mut e` names a place. A variable `x` alone is written only if the parameter is `&mut`: then `x` is one
itself, and Rust borrows it again. -/
inductive Dest where
  | none
  | place (p : Option Place)
  | var (x : String)
def dests : Rs → List Dest
  | .cons (.addrMut e) t => .place (ScoringInputs.placeOf e) :: dests t
  | .cons (.var x) t => .var x :: dests t
  | .cons _ t => .none :: dests t
  | _ => []
def writeBack : List Dest → List (Option (Val F)) → Env F → Option (Env F)
  | [], [], s => some s
  | d :: ds, v :: vs, s => match d, v with
    | .none, none => writeBack ds vs s
    | .var _, none => writeBack ds vs s
    | .var x, some v => (ScoringInputs.store (x, []) v s).bind (writeBack ds vs)
    | .place (some p), some v => (ScoringInputs.store p v s).bind (writeBack ds vs)
    | _, _ => none
  | _, _, _ => none

/-- A call of a function item. `f64::from` and `HashMap::new` come from the library. -/
def callItem (G : Ctx F) (g : String) (vs : List (Val F)) (ds : List Dest) (s : Env F) : Res F (Val F) :=
  match assoc g G.fns with
  | some f => (Ans.res s (f vs)).bind fun r s => (ScoringInputs.need (writeBack ds r.2 s) s "&mut").bind fun s' _ => .ok r.1 s'
  | none => Ans.res s (ScoringInputs.lib G.fm g vs)

/-- The guard that lowers a counter when it is dropped. -/
def dropGuard : Rs → Bool
  | .cons (.path _) (.cons (.fn "drop" _ _ (.blk (.cons (.semi (.mcall (.path "IN_FLIGHT_REQUESTS") "dec" .nil .nil)) .nil))) .nil) => true
  | _ => false

/-! ## Which programs may run -/

/-- No closure has an effect, except the one of a blocking task. No guard of an arm has one. -/
def safe : Rs → Bool
  | .clos _ b => ScoringInputs.pure b && safe b
  | .call f as => match f, as with
    | .var "move", .cons (.clos .nil b) .nil => safe b
    | f, as => safe f && safe as
  | .arm _ g b => ScoringInputs.pure g && safe g && safe b
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .range a b | .rep a b | .letc a b
  | .cast a b | .mtch a b | .struct _ a b | .assign a b | .opAssign _ a b => safe a && safe b
  | .mcall r _ _ as => safe r && safe as
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .semi a
  | .ret a | .tup a | .arr a | .blk a | .init _ a => safe a
  | .ite a b c | .forE a b c => safe a && safe b && safe c
  | .letS _ _ c d => safe c && safe d
  | _ => true

/-! ## Evaluation -/

/-- The type of a `let`: none, or a `Vec` that the right side must be. -/
def annotated (ty : Rs) (v : Val F) : Bool :=
  match ty, v with
  | .nil, _ => true
  | .ty "Vec" _, .list _ => true
  | _, _ => false

mutual
def eval (G : Ctx F) : Rs → Env F → Res F (Val F)
  | .int n suf, s => if suf = "" then .ok (.int .lit n) s else .stuck "suffix"
  | .flt m e, s => .ok (.flt (G.fm.lit m e)) s
  | .str t, s => .ok (.str t) s
  | .bool b, s => .ok (.bool b) s
  | .var x, s => match ScoringInputs.look x s with
    | some (.val v) => .ok v s
    | _ => .stuck x
  | .path p, s => if p = "None" then .ok .none s else ScoringInputs.need (assoc p G.consts) s p
  | .bin op a b, s => (eval G a s).bind fun x s => (eval G b s).bind fun y s => (binop G.fm op x y).res s
  | .and a b, s => (eval G a s).bind fun x s => (ScoringInputs.asBool x s).bind fun x s => if x then eval G b s else .ok (.bool false) s
  | .or a b, s => (eval G a s).bind fun x s => (ScoringInputs.asBool x s).bind fun x s => if x then .ok (.bool true) s else eval G b s
  | .not a, s => (eval G a s).bind fun x s => (ScoringInputs.asBool x s).bind fun x s => .ok (.bool !x) s
  | .addr a, s => eval G a s
  | .deref a, s => eval G a s
  -- `await` is a keyword, so no field has this name
  | .field a f, s => (eval G a s).bind fun x s => if f = "await" then .ok x s else match x with
      | .struct _ fs => ScoringInputs.need (assoc f fs) s f
      | _ => .stuck f
  | .index a i, s => (eval G a s).bind fun x s => (eval G i s).bind fun i s => (at' x i).res s
  | .cast a t, s => (eval G a s).bind fun x s => ScoringInputs.need (castTo G.fm t x) s "as"
  | .tryE a, s => (eval G a s).bind fun x s => match x with
      | .some v => .ok v s
      | .none => .ret .none s
      | .ctor k [v] => if k = "Ok" then .ok v s else if k = "Err" then .ret x s else .stuck "?"
      | _ => .stuck "?"
  | .call f as, s => match f with
      | .path p => (args G as s).bind fun as' s => match ScoringInputs.vals as' with
        | some [v] => if p = "Some" then .ok (.some v) s else if p = "Ok" ∨ p = "Err" then .ok (.ctor p [v]) s else .stuck p
        | _ => .stuck p
      | .var g =>
        if g = "task::spawn_blocking" then match as with
          | .cons (.call (.var "move") (.cons (.clos .nil b) .nil)) .nil => joined G.dropped (eval G b s) s
          | _ => .stuck g
        else if g = "impl Drop" then (if dropGuard as then .ok unit s else .stuck g)
        else if logs.contains g then .ok unit s
        else if g = "format!" then .ok (.ctor "String" []) s
        else (args G as s).bind fun as' s => match ScoringInputs.look g s, ScoringInputs.vals as' with
          | none, some vs => callItem G g vs (dests as) s
          | _, _ => .stuck g
      | _ => .stuck "call"
  | .mcall r m ts as, s =>
      if m = "sort_by" then match r, as with
        | .var x, .cons c .nil => (eval G r s).bind fun v s => match v with
          | .list vs => (G.sorts c vs).res s |>.bind fun us s => (ScoringInputs.need (ScoringInputs.store (x, []) (.list us) s) s m).bind fun s' _ => .ok unit s'
          | _ => .stuck m
        | _, _ => .stuck m
      else (eval G r s).bind fun v s => (args G as s).bind fun as s => match ts with
        | .nil => method G m v as s
        | _ => .stuck m
  | .ite c t e, s => Res.pop s.length <| (eval G c s).bind fun x s' => (ScoringInputs.asBool x s').bind fun x s' =>
      if x then eval G t s' else eval G e (s'.drop (s'.length - s.length))
  | .letc p e, s => (eval G e s).bind fun v s => match pat p v with
      | some (some bs) => .ok (.bool true) (bs ++ s)
      | some none => .ok (.bool false) s
      | none => .stuck "let"
  | .mtch e as, s => (eval G e s).bind fun v s => arms G as v s
  | .blk ss, s => Res.pop s.length (stmts G ss s)
  | .semi e, s => (eval G e s).bind fun _ s => .ok unit s
  | .ret e, s => (eval G e s).bind fun v s => .ret v s
  | .forE p it b, s => (eval G it s).bind fun v s => match v with
      -- only a loop that writes nothing
      | .list vs => if ScoringInputs.pure b then ScoringInputs.loop (fun v s => match pat p v with
            | some (some bs) => Res.pop s.length (eval G b (bs ++ s))
            | _ => .stuck "for") vs s
          else .stuck "for"
      | _ => .stuck "for"
  | .assign a b, s => (eval G b s).bind fun v s => match ScoringInputs.placeOf a with
      | some p => (ScoringInputs.need (ScoringInputs.store p v s) s "=").bind fun s' _ => .ok unit s'
      | none => .stuck "="
  | .struct n fs base, s => match base with
      | .nil => (inits G fs s).bind fun fs s => .ok (.struct n fs) s
      | _ => .stuck n
  | .tup es, s => (args G es s).bind fun as s => ScoringInputs.need ((ScoringInputs.vals as).map .tup) s "tuple"
  | .arr es, s => (args G es s).bind fun as s => ScoringInputs.need ((ScoringInputs.vals as).map .list) s "array"
  | .structDecl _ fs, s => match fs with | .nil => .ok unit s | _ => .stuck "struct"
  | _, _ => .stuck "syntax"

def args (G : Ctx F) : Rs → Env F → Res F (List (Arg F))
  | .nil, s => .ok [] s
  | .cons h t, s => match h with
    | .clos ps b => (args G t s).bind fun as s => .ok (.fn (ScoringInputs.enclose ps (eval G b)) :: as) s
    | .addrMut e => (eval G e s).bind fun v s => (args G t s).bind fun as s => .ok (.val v :: as) s
    | .var x => match ScoringInputs.look x s with
      | some (.val v) => (args G t s).bind fun as s => .ok (.val v :: as) s
      | some (.fn _) => .stuck x
      -- a function item passed by name
      | none => (args G t s).bind fun as s => .ok (.fn (fun vs s₀ => callItem G x vs (vs.map fun _ => .none) s₀) :: as) s
    | h => (eval G h s).bind fun v s => (args G t s).bind fun as s => .ok (.val v :: as) s
  | _, _ => .stuck "arguments"

def inits (G : Ctx F) : Rs → Env F → Res F (List (String × Val F))
  | .nil, s => .ok [] s
  | .cons (.init f e) t, s => (eval G e s).bind fun v s => (inits G t s).bind fun fs s => .ok ((f, v) :: fs) s
  | _, _ => .stuck "fields"

def arms (G : Ctx F) : Rs → Val F → Env F → Res F (Val F)
  | .cons (.arm p g b) t, v, s => match pat p v with
    | some (some bs) => match g with
      | .nil => Res.pop s.length (eval G b (bs ++ s))
      | g => (eval G g (bs ++ s)).bind fun c _ => (ScoringInputs.asBool c s).bind fun c _ =>
          if c then Res.pop s.length (eval G b (bs ++ s)) else arms G t v s
    | some none => arms G t v s
    | none => .stuck "match"
  | _, _, _ => .stuck "match"

def stmts (G : Ctx F) : Rs → Env F → Res F (Val F)
  | .nil, s => .ok unit s
  | .cons h t, s => match h with
    | .letS p ty i els => (eval G i s).bind fun v s => if annotated ty v then match pat p v with
        | some (some bs) => stmts G t (bs ++ s)
        | some none => (eval G els s).bind fun _ _ => .stuck "let else"
        | none => .stuck "let"
      else .stuck "type annotation"
    | h => match t with
      | .nil => eval G h s
      | t => (eval G h s).bind fun _ s => stmts G t s
  | _, _ => .stuck "statements"
end

/-! ## Functions -/

/-- The meaning of a parsed function: what it returns, and the final value of each `&mut` parameter. -/
def callFn (G : Ctx F) (self : String) (f : Rs) : Fn F := fun vs =>
  match f with
  | .fn _ ps _ body => if safe body then match ScoringInputs.frame ps vs with
      | none => .stuck "parameters"
      | some e => match eval G body e.reverse with
        | .ok v s | .ret v s => match ScoringInputs.finals ps s.reverse with
          | some outs => .ok (ScoringInputs.named self v, outs)
          | none => .stuck "parameters"
        | .panic => .panic
        | .stuck w => .stuck w
    else .stuck "a closure with an effect"
  | _ => .stuck "not a function"

/-- The first `n` statements of a function, and then `rest(&req, params, &mut scores)`: the remainder is somebody else's. -/
def cutAt (n : Nat) (rest : String) : Rs → Rs
  | .fn f ps rt (.blk ss) => .fn f ps rt (.blk (go n ss))
  | f => f
where go : Nat → Rs → Rs
  | 0, _ => .cons (.semi (.call (.var rest) (.cons (.var "req") (.cons (.var "params") (.cons (.addrMut (.var "scores")) .nil))))) .nil
  | n + 1, .cons a t => .cons a (go n t)
  | _ + 1, t => t

open ScoringInputs in
-- `at'`, `numbered` and `lookup` stay folded, so that a proof can name them.
sir_eqns ReplyPathProof.pat ReplyPathProof.pats ReplyPathProof.M.enumerate ReplyPathProof.M.andThen ReplyPathProof.M.isNoneOr ReplyPathProof.M.mapOr
  ReplyPathProof.M.mapErr ReplyPathProof.M.take ReplyPathProof.M.clamp ReplyPathProof.M.isEmpty ReplyPathProof.M.get ReplyPathProof.old ReplyPathProof.methods ReplyPathProof.method
  ReplyPathProof.binop ReplyPathProof.castTo ReplyPathProof.logs ReplyPathProof.joinError ReplyPathProof.joined ReplyPathProof.dests ReplyPathProof.writeBack ReplyPathProof.callItem ReplyPathProof.dropGuard
  ReplyPathProof.safe ReplyPathProof.annotated ReplyPathProof.eval ReplyPathProof.args ReplyPathProof.inits ReplyPathProof.arms ReplyPathProof.stmts
  ReplyPathProof.callFn ReplyPathProof.cutAt ReplyPathProof.cutAt.go
end ReplyPathProof
