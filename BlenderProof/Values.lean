import ServerProof.Services

/-!
Values and memory for the evaluator of `BlenderProof.Eval`.

**A post is either owned or seen.** In Rust a `ScoredPost` moves unless it is borrowed. So a value holds a post as `post p` if it owns it, and as
`seen p` if it looks at it through a `&`. `borrow` turns the first into the second. Nothing turns it back: `clone` on a value with a post, a
struct expression that builds one and a write into one all end a run with `forged`. `ScoredPost::default()` is `blank`, which is no post of anybody.

Other payloads are opaque: `load x` is what an item other than a post or a frame holds.
-/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

/-- A way into a value: a field, or a position in a `Vec`. -/
inductive Step
  | field (f : String)
  | at_ (n : Nat)
  deriving DecidableEq, Repr

/-- What a `&mut` points to: a variable by its place in the stack, and a way into it. -/
structure Ref where
  level : Nat
  slot : Nat
  path : List Step := []
  deriving DecidableEq, Repr

inductive Val (X : Type)
  | unit
  | bool (b : Bool)
  /-- `signed` for `i32`, `i64` and `isize`. A literal has `false` and takes the type of the other operand. -/
  | int (n : Int) (signed : Bool)
  /-- The bits of an `f64` or an `f32`. -/
  | flt (bits : Nat) (double : Bool)
  | str (s : String)
  | none
  | some (v : Val X)
  /-- A `Vec`, an array, a slice or an iterator. -/
  | list (vs : List (Val X))
  | tup (vs : List (Val X))
  | struct (name : String) (fields : List (String × Val X))
  /-- A constant, a variant without data, or the name of a function. -/
  | tag (name : String)
  | con (name : String) (args : List (Val X))
  /-- An owned post. -/
  | post (p : Entry.Post)
  /-- A borrowed post. -/
  | seen (p : Entry.Post)
  | blank
  | frame (f : Entry.Frame)
  /-- The payload of any other item. -/
  | load (x : X)
  | query (q : Query X)
  | ref (r : Ref)
  /-- A closure: where its variables are, its parameters and its body. -/
  | clo (level depth : Nat) (params body : Rs)
  /-- A variable without a value: not yet assigned, or moved out. -/
  | moved

/-- Why a run gives no value. -/
inductive Why
  | panic
  /-- Not enough fuel. -/
  | tired
  /-- Outside the fragment. -/
  | stuck
  /-- The text copied or built a post, or wrote into one. -/
  | forged
  deriving DecidableEq, Repr

abbrev Res := Except Why

variable {X : Type}

/-! ## Owned and seen -/

mutual
def Val.borrow : Val X → Val X
  | .post p => .seen p
  | .some v => .some v.borrow
  | .list vs => .list (borrows vs)
  | .tup vs => .tup (borrows vs)
  | .struct n fs => .struct n (borrowFields fs)
  | .con n vs => .con n (borrows vs)
  | v => v
def borrows : List (Val X) → List (Val X)
  | [] => []
  | v :: vs => v.borrow :: borrows vs
def borrowFields : List (String × Val X) → List (String × Val X)
  | [] => []
  | (f, v) :: r => (f, v.borrow) :: borrowFields r
end

mutual
/-- Whether some post in it satisfies `on` (owned) or `off` (seen). -/
def Val.holds (on off : Bool) : Val X → Bool
  | .post _ => on
  | .seen _ => off
  | .some v => v.holds on off
  | .list vs | .tup vs | .con _ vs => anyHolds on off vs
  | .struct _ fs => anyField on off fs
  | _ => false
def anyHolds (on off : Bool) : List (Val X) → Bool
  | [] => false
  | v :: vs => v.holds on off || anyHolds on off vs
def anyField (on off : Bool) : List (String × Val X) → Bool
  | [] => false
  | (_, v) :: r => v.holds on off || anyField on off r
end

/-- Whether a read of this variable moves it. For a value without posts it makes no difference: Rust has no read after a move. -/
def Val.owns (v : Val X) : Bool := v.holds true false
/-- What `clone` and its like do: nothing, unless there is a post in it. -/
def Val.copy (v : Val X) : Res (Val X) := if v.holds true true then .error .forged else .ok v

/-! ## Memory -/

structure Frame (X : Type) where
  env : List (String × Val X)
  /-- `Self` -/
  type : String := ""
  /-- The file that the function is in. -/
  file : String := ""

/-- One frame for each running function. The first is the current one. -/
abbrev St (X : Type) := List (Frame X)

/-- The place of a variable, counted from the end, and its value. -/
def find (x : String) : List (String × Val X) → Option (Nat × Val X)
  | [] => .none
  | (y, v) :: r => if x = y then .some (r.length, v) else find x r

section
variable {β : Type}

def inFields (f : String) (g : Val X → Res (β × Val X)) : List (String × Val X) → Res (β × List (String × Val X))
  | [] => .error .stuck
  | (h, v) :: r => if f = h then (g v).map fun p => (p.1, (h, p.2) :: r) else (inFields f g r).map fun p => (p.1, (h, v) :: p.2)

def inList (g : Val X → Res (β × Val X)) : Nat → List (Val X) → Res (β × List (Val X))
  | _, [] => .error .panic
  | 0, v :: r => (g v).map fun p => (p.1, p.2 :: r)
  | n+1, v :: r => (inList g n r).map fun p => (p.1, v :: p.2)

/-- Change what is at the end of a way into a value. -/
def walk (g : Val X → Res (β × Val X)) : List Step → Val X → Res (β × Val X)
  | [], v => g v
  | .field f :: r, .struct n fs => (inFields f (walk g r) fs).map fun p => (p.1, .struct n p.2)
  | .field _ :: _, .post _ | .field _ :: _, .seen _ => .error .forged
  | .at_ i :: r, .list vs => (inList (walk g r) i vs).map fun p => (p.1, .list p.2)
  | _, _ => .error .stuck

def inEnv (slot : Nat) (g : Val X → Res (β × Val X)) : List (String × Val X) → Res (β × List (String × Val X))
  | [] => .error .stuck
  | (x, v) :: r => if r.length = slot then (g v).map fun p => (p.1, (x, p.2) :: r) else (inEnv slot g r).map fun p => (p.1, (x, v) :: p.2)

def inStack (r : Ref) (g : Val X → Res (β × Val X)) : St X → Res (β × St X)
  | [] => .error .stuck
  | f :: fs => if fs.length = r.level then (inEnv r.slot (walk g r.path) f.env).map fun p => (p.1, { f with env := p.2 } :: fs)
    else (inStack r g fs).map fun p => (p.1, f :: p.2)
end

/-! ## Runs -/

inductive Out (X α : Type)
  | ok (a : α) (s : St X)
  /-- The function returned early. -/
  | ret (v : Val X) (s : St X)
  | brk (s : St X)
  | cont (s : St X)
  | no (w : Why)

def M (X α : Type) := St X → Out X α

namespace M
variable {α β : Type}
def pure (a : α) : M X α := fun s => .ok a s
def bind (m : M X α) (f : α → M X β) : M X β := fun s => match m s with
  | .ok a s => f a s
  | .ret v s => .ret v s
  | .brk s => .brk s
  | .cont s => .cont s
  | .no w => .no w
instance : Monad (M X) where
  pure := M.pure
  bind := M.bind
end M

def fails {α : Type} (w : Why) : M X α := fun _ => .no w
abbrev stuck {α : Type} : M X α := fails .stuck
def lift {α : Type} : Res α → M X α | .ok a => pure a | .error w => fails w

/-- Take a value out of memory. `moved` stays. -/
def takeAt (r : Ref) : M X (Val X) := fun s => match inStack r (fun v => .ok (v, .moved)) s with | .ok (v, s) => .ok v s | .error w => .no w
def putAt (r : Ref) (w : Val X) : M X Unit := fun s => match inStack r (fun _ => .ok ((), w)) s with | .ok (_, s) => .ok () s | .error w => .no w
/-- Look at a value in memory. -/
def lookAt (r : Ref) : M X (Val X) := fun s => match inStack r (fun v => .ok (v.borrow, v)) s with | .ok (v, _) => .ok v s | .error w => .no w

/-- The variable `x` of the current function: where it is, whether it owns a post, and a look at it. -/
def variable? (x : String) : M X (Option (Ref × Bool × Val X)) := fun s => .ok (match s with
  | f :: fs => (find x f.env).map fun p => (⟨fs.length, p.1, []⟩, p.2.owns, p.2.borrow)
  | [] => .none) s

def push (b : List (String × Val X)) : M X Unit := fun
  | f :: fs => .ok () ({ f with env := b ++ f.env } :: fs)
  | [] => .no .stuck

/-- How many variables the current function has. -/
def depth : St X → Nat | f :: _ => f.env.length | [] => 0
def trim (n : Nat) : St X → St X | f :: fs => { f with env := f.env.drop (f.env.length - n) } :: fs | [] => []

/-- Leave a block, whichever way: its variables go. -/
def inBlock {α : Type} (m : M X α) : M X α := fun s => match m s with
  | .ok a t => .ok a (trim (depth s) t)
  | .ret v t => .ret v (trim (depth s) t)
  | .brk t => .brk (trim (depth s) t)
  | .cont t => .cont (trim (depth s) t)
  | .no w => .no w

/-- Run the body of a function in a new frame. -/
def inFrame (f : Frame X) (m : M X (Val X)) : M X (Val X) := fun s => match m (f :: s) with
  | .ok v t | .ret v t => .ok v t.tail
  | .brk _ | .cont _ => .no .stuck
  | .no w => .no w

/-- Run the body of a closure where it was made. What was put on the stack since then waits: the frames `up`, and `above` in the frame of
the closure. -/
def inClosure (level depth : Nat) (b : List (String × Val X)) (m : M X (Val X)) : M X (Val X) := fun s =>
  let up := s.take (s.length - (level + 1))
  match s.drop (s.length - (level + 1)) with
  | [] => .no .stuck
  | f :: fs =>
    let above := f.env.take (f.env.length - depth)
    let base := f.env.drop (f.env.length - depth)
    let back (t : St X) : St X := up ++ (match trim base.length t with | g :: gs => { g with env := above ++ g.env } :: gs | [] => [])
    match m ({ f with env := b ++ base } :: fs) with
    | .ok v t | .ret v t => .ok v (back t)
    | .brk _ | .cont _ => .no .stuck
    | .no w => .no w

end BlenderProof
