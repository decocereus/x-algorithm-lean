import PartitionFilterProof.Reader

/-!
What a `Code` does with a list of posts, for any type `C` of posts.

A `World` answers whatever the text asks about something else: the condition of each `if`, whether a partition keeps the post at each place, and whether a statement panics
or never comes back. It is arbitrary. The answers can depend on the place in the text and on the place of the post in the list, and theorems hold for every world, so also
for one that was chosen for one request with its clock, its feature table, its Bloom filters and its counters. Each place runs at most once in a call, because the reader
refuses loops over posts.

This is a reading of Rust by hand. What it relies on:

* `FilterResult::partition(xs, p)` and `Iterator::partition(p)` ask `p` once for each post, in order, and give the posts with `true` and the others, both in order. For the
  first one `Partition.lean` derives this from its own text.
* `p` gets `&PostCandidate`, so it cannot write to a post. `PostCandidate` has no field with interior mutability that a filter writes to.
* A statement that does not name a variable cannot change the list in it. Rust guarantees this for an owned `Vec` in safe code. `&x` as an argument is a shared borrow.
* `block_in_place(f)` calls `f` once and gives its value.
-/
namespace PartitionFilterProof
variable {C : Type}
set_option linter.unusedVariables false

/-- The answers at one place of the text. -/
structure Answers (C : Type) where
  /-- The condition of an `if`. -/
  test : Bool
  /-- Whether the post at this place of the list is kept. -/
  keep : Nat → C → Bool
  /-- `true`: panic. `false`: never comes back. -/
  stop : Option Bool

/-- Answers for every place. A place is the path to it in the `Code`. -/
abbrev World (C : Type) := List Nat → Answers C
def World.sub (w : World C) (i : Nat) : World C := fun p => w (i :: p)

/-- The posts that are kept and the others, both in order. The number is the place of the first post. -/
def cut (keep : Nat → C → Bool) : Nat → List C → List C × List C
  | _, [] => ([], [])
  | n, x :: xs => if keep n x = true then (x :: (cut keep (n+1) xs).1, (cut keep (n+1) xs).2) else ((cut keep (n+1) xs).1, x :: (cut keep (n+1) xs).2)

/-- `()`, a list of posts, or a pair of lists. A `FilterResult` has the kept posts first. -/
inductive Held (C : Type)
  | unit
  | one (xs : List C)
  | two (xs ys : List C)

/-- The variables that hold posts, the newest first. -/
abbrev Store (C : Type) := List (String × Held C)

/-- `ret` is a `return` of the function. `wrong` means that the text has no meaning here. -/
inductive Out (C : Type)
  | ok (v : Held C) (s : Store C)
  | ret (v : Held C)
  | panic
  | never
  | wrong

def get {α : Type} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, v) :: s => if y = x then some v else get x s
def put {α : Type} (x : String) (v : α) : List (String × α) → List (String × α)
  | [] => []
  | (y, u) :: s => if y = x then (y, v) :: s else (y, u) :: put x v s

def Slot.look (s : Store C) : Slot → Option (List C)
  | .empty => some []
  | .var x => match get x s with
    | some (.one xs) => some xs
    | _ => none

/-- `o`, unless the world stops here. -/
def Answers.after (a : Answers C) (o : Out C) : Out C := match a.stop with
  | none => o
  | some true => .panic
  | some false => .never

/-- Forget the `n` newest variables. -/
def Out.drop (n : Nat) : Out C → Out C
  | .ok v s => .ok v (List.drop n s)
  | o => o

/-- **Run a `Code`.** -/
def Code.exec : Code → World C → Store C → Out C
  | .unit, _, s => .ok .unit s
  | .skip _, w, s => (w []).after (.ok .unit s)
  | .split x _, w, s => match get x s with
    | some (.one xs) => (w []).after (.ok (.two (cut (w []).keep 0 xs).1 (cut (w []).keep 0 xs).2) s)
    | _ => .wrong
  | .pair a b, _, s => match Slot.look s a, Slot.look s b with
    | some xs, some ys => .ok (.two xs ys) s
    | _, _ => .wrong
  | .held x, _, s => match get x s with
    | some v => .ok v s
    | none => .wrong
  | .ret c, w, s => match Code.exec c (w.sub 0) s with
    | .ok v _ => .ret v
    | o => o
  | .seq a k, w, s => match Code.exec a (w.sub 0) s with
    | .ok _ s => Code.exec k (w.sub 1) s
    | o => o
  | .letTwo x y e k, w, s => match Code.exec e (w.sub 0) s with
    | .ok (.two xs ys) s => (Code.exec k (w.sub 1) ((y, .one ys) :: (x, .one xs) :: s)).drop 2
    | .ok _ _ => .wrong
    | o => o
  | .letOne x e k, w, s => match Code.exec e (w.sub 0) s with
    | .ok v s => (Code.exec k (w.sub 1) ((x, v) :: s)).drop 1
    | o => o
  | .set x y, _, s => match get x s, Slot.look s y with
    | some (.one _), some ys => .ok .unit (put x (.one ys) s)
    | _, _ => .wrong
  | .extend x y, _, s => match get x s, Slot.look s y with
    | some (.one xs), some ys => .ok .unit (put x (.one (xs ++ ys)) s)
    | _, _ => .wrong
  | .ite _ t e, w, s => (w []).after (if (w []).test = true then Code.exec t (w.sub 0) s else Code.exec e (w.sub 1) s)

/-! ## The equations

Each holds by definition. They are stated because the ones that Lean makes for a recursive function split the inner `match`. -/

theorem cut_cons (keep : Nat → C → Bool) (n : Nat) (x : C) (xs : List C) : cut keep n (x :: xs) =
    if keep n x = true then (x :: (cut keep (n+1) xs).1, (cut keep (n+1) xs).2) else ((cut keep (n+1) xs).1, x :: (cut keep (n+1) xs).2) := rfl
theorem get_cons {α : Type} (x y : String) (v : α) (s : List (String × α)) : get x ((y, v) :: s) = if y = x then some v else get x s := rfl
theorem put_cons {α : Type} (x y : String) (v u : α) (s : List (String × α)) : put x v ((y, u) :: s) = if y = x then (y, v) :: s else (y, u) :: put x v s := rfl

section
variable (w : World C) (s : Store C)
theorem exec_split (x : String) (p : List Bridge.Tok) : Code.exec (.split x p) w s = match get x s with
    | some (.one xs) => (w []).after (.ok (.two (cut (w []).keep 0 xs).1 (cut (w []).keep 0 xs).2) s)
    | _ => .wrong := rfl
theorem exec_pair (a b : Slot) : Code.exec (.pair a b) w s = match Slot.look s a, Slot.look s b with
    | some xs, some ys => .ok (.two xs ys) s
    | _, _ => .wrong := rfl
theorem exec_held (x : String) : Code.exec (.held x) w s = match get x s with
    | some v => .ok v s
    | none => .wrong := rfl
theorem exec_ret (c : Code) : Code.exec (.ret c) w s = match Code.exec c (w.sub 0) s with
    | .ok v _ => .ret v
    | o => o := rfl
theorem exec_seq (a k : Code) : Code.exec (.seq a k) w s = match Code.exec a (w.sub 0) s with
    | .ok _ s => Code.exec k (w.sub 1) s
    | o => o := rfl
theorem exec_letTwo (x y : String) (e k : Code) : Code.exec (.letTwo x y e k) w s = match Code.exec e (w.sub 0) s with
    | .ok (.two xs ys) s => (Code.exec k (w.sub 1) ((y, .one ys) :: (x, .one xs) :: s)).drop 2
    | .ok _ _ => .wrong
    | o => o := rfl
theorem exec_letOne (x : String) (e k : Code) : Code.exec (.letOne x e k) w s = match Code.exec e (w.sub 0) s with
    | .ok v s => (Code.exec k (w.sub 1) ((x, v) :: s)).drop 1
    | o => o := rfl
theorem exec_set (x : String) (y : Slot) : Code.exec (.set x y) w s = match get x s, Slot.look s y with
    | some (.one _), some ys => .ok .unit (put x (.one ys) s)
    | _, _ => .wrong := rfl
theorem exec_extend (x : String) (y : Slot) : Code.exec (.extend x y) w s = match get x s, Slot.look s y with
    | some (.one xs), some ys => .ok .unit (put x (.one (xs ++ ys)) s)
    | _, _ => .wrong := rfl
theorem exec_ite (c : List Bridge.Tok) (t e : Code) : Code.exec (.ite c t e) w s =
    (w []).after (if (w []).test = true then Code.exec t (w.sub 0) s else Code.exec e (w.sub 1) s) := rfl
end

/-- The kept and the removed posts, if the call came back with a `FilterResult`. -/
def Out.lists : Out C → Option (List C × List C)
  | .ok (.two xs ys) _ => some (xs, ys)
  | .ret (.two xs ys) => some (xs, ys)
  | _ => none

/-- **Call the `filter` that was read**, with the posts `cs`. -/
def Read.exec (r : Read) (w : World C) (cs : List C) : Out C := Code.exec r.body w [(r.input, .one cs)]
end PartitionFilterProof
