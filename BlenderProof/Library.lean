import BlenderProof.Values

/-!
The part of the Rust library that the blender uses. Methods without a function argument are total Lean functions on values.

Integers are unbounded, except that a negative `usize`, a sum of 2^64 or more, and a division by zero panic, as they do with overflow
checks. Signed sums do not overflow here. Every operation on `f32` and `f64` is a parameter, so nothing below depends on rounding.
`checks/BlenderPath.py` compares all this with rustc. It is not proved to match Rust.
-/
namespace BlenderProof
open Bridge (Rs)
open ForYou

/-- **All that is outside**: arithmetic of floats, unpublished types, the tokenizer, switches, telemetry and `frames::plan`.
Each is any function. Its answer is always borrowed (`Val.borrow`), so none of them can hand out a post. -/
structure Reads (X : Type) where
  /-- What kind of item a payload belongs to, as `Item::Ad`. -/
  kind : X → String
  /-- A field of a payload, a frame or the query. -/
  field : Val X → String → Val X
  method : String → Val X → List (Val X) → Val X
  function : String → List (Val X) → Val X
  /-- `m / 10^e` as an `f64` -/
  literal : Nat → Nat → Nat
  /-- `+`, `-`, `*`, `/`, `floor`, and `of` for a cast from an integer. `true` is for `f64`. -/
  float : String → Bool → Nat → Nat → Nat
  floatOrder : Bool → Nat → Nat → Option Ordering
  /-- From `f32` to `f64` with `true`, and back with `false`. -/
  convert : Bool → Nat → Nat
  finite : Bool → Nat → Bool
  truncate : Bool → Nat → Int

variable {X : Type}

abbrev nat (n : Nat) : Val X := .int n false
def opt : Option (Val X) → Val X | .some v => .some v | .none => .none
def int? : Val X → Option Int | .int n _ => .some n | _ => .none
def strOf : Val X → Option String | .str s => .some s | _ => .none

/-- `a..b` -/
def upTo (a b : Int) : List (Val X) := (List.range' a.toNat (b.toNat - a.toNat)).map nat

/-- Anything that a `for` loop takes. -/
def items : Val X → Option (List (Val X))
  | .list vs => .some vs
  | .none => .some []
  | .some v => .some [v]
  | .con "Range" [.int a _, .int b _] => .some (upTo a b)
  | _ => .none

mutual
/-- `==`. Values of different shapes are not equal. -/
def same : Val X → Val X → Bool
  | .int a _, .int b _ => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b | .tag a, .tag b => a == b
  | .none, .none => true
  | .some a, .some b => same a b
  | .list as, .list bs | .tup as, .tup bs => sames as bs
  | .con n as, .con m bs => n == m && sames as bs
  | _, _ => false
def sames : List (Val X) → List (Val X) → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sames as bs
  | _, _ => false
end

mutual
/-- The order of integers and tuples of them. -/
def order : Val X → Val X → Option Ordering
  | .int a _, .int b _ => .some (compare a b)
  | .tup as, .tup bs => orders as bs
  | _, _ => .none
def orders : List (Val X) → List (Val X) → Option Ordering
  | [], [] => .some .eq
  | a :: as, b :: bs => match order a b with
    | .some .eq => orders as bs
    | r => r
  | _, _ => .none
end

def orderV : Option Ordering → Val X
  | .some .lt => .some (.tag "Ordering::Less")
  | .some .eq => .some (.tag "Ordering::Equal")
  | .some .gt => .some (.tag "Ordering::Greater")
  | .none => .none

/-! ## Operators -/

/-- The result of an operation on integers. Below 0 or from 2^64 on, an unsigned one is a panic. For a signed one the texts do not say here whether it is an `i32` or an `i64`.
Outside of `i32` the run is not followed: with overflow checks Rust would panic if it is one, and without them it would go on with another number. -/
def small (n : Int) (signed : Bool) : Res (Val X) :=
  if signed then (if n < -2147483648 ∨ 2147483648 ≤ n then .error .stuck else .ok (.int n true)) else if n < 0 ∨ 18446744073709551616 ≤ n then .error .panic else .ok (.int n false)

def compared (op : String) (r : Option Ordering) : Res (Val X) :=
  if op = "==" then .ok (.bool (r == .some .eq)) else if op = "!=" then .ok (.bool (r != .some .eq))
  else if op = "<" then .ok (.bool (r == .some .lt)) else if op = "<=" then .ok (.bool (r == .some .lt || r == .some .eq))
  else if op = ">" then .ok (.bool (r == .some .gt)) else if op = ">=" then .ok (.bool (r == .some .gt || r == .some .eq))
  else .error .stuck

def isOrder (op : String) : Bool := op = "==" ∨ op = "!=" ∨ op = "<" ∨ op = "<=" ∨ op = ">" ∨ op = ">="

def binary (R : Reads X) (op : String) (a b : Val X) : Res (Val X) := match a, b with
  | .int m s, .int n t =>
    if isOrder op then compared op (.some (compare m n))
    else if op = "+" then small (m + n) (s || t) else if op = "-" then small (m - n) (s || t) else if op = "*" then small (m * n) (s || t)
    else if op = "/" then (if n = 0 then .error .panic else small (m.tdiv n) (s || t))
    else if op = "%" then (if n = 0 then .error .panic else small (m.tmod n) (s || t))
    else .error .stuck
  -- A literal next to an `f32` is one.
  | .flt m d, .flt n e =>
    let single := !d || !e
    let m := if d && single then R.convert false m else m
    let n := if e && single then R.convert false n else n
    if isOrder op then compared op (R.floatOrder (!single) m n) else .ok (.flt (R.float op (!single) m n) (!single))
  | a, b => if op = "==" then .ok (.bool (same a b)) else if op = "!=" then .ok (.bool (!same a b)) else .error .stuck

def wrap (n : Int) (bits : Nat) (signed : Bool) : Int :=
  if signed then (n + 2 ^ (bits - 1)) % 2 ^ bits - 2 ^ (bits - 1) else n % 2 ^ bits

def castTo (R : Reads X) (type : String) (v : Val X) : Res (Val X) :=
  let to (bits : Nat) (signed : Bool) : Res (Val X) := match v with
    | .int n _ => .ok (.int (wrap n bits signed) signed)
    | .flt b d => .ok (.int (R.truncate d b) signed)
    | _ => .error .stuck
  if type = "usize" ∨ type = "u64" then to 64 false else if type = "u32" then to 32 false
  else if type = "i64" ∨ type = "isize" then to 64 true else if type = "i32" then to 32 true
  else if type = "f64" then match v with
    | .int n _ => .ok (.flt (R.float "of" true n.toNat 0) true)
    | .flt b false => .ok (.flt (R.convert true b) true)
    | .flt b true => .ok (.flt b true)
    | _ => .error .stuck
  else .error .stuck

/-! ## Fields and positions -/

/-- The number in `v.0` and `v.1`. -/
def place? (f : String) : Option Nat := if f = "0" then .some 0 else if f = "1" then .some 1 else .none

def fieldOf (f : String) : List (String × Val X) → Option (Val X)
  | [] => .none
  | (g, v) :: r => if f = g then .some v else fieldOf f r

def nats (ns : List Nat) : Val X := .list (ns.map nat)

/-- The fields of a post that the blender reads. -/
def postField (f : String) (p : Entry.Post) : Res (Val X) := match f with
  | "tweet_id" => .ok (nat p.tweetId)
  | "author_id" => .ok (nat p.authorId)
  | "retweeted_user_id" => .ok (nat p.retweetedUserId)
  | "quoted_user_id" => .ok (nat p.quotedUserId)
  | "ancestor_users" => .ok (nats p.ancestorUsers)
  | "tweet_text" => .ok (.str p.tweetText)
  | "score" => .ok (.flt p.score false)
  | "sfa_score" => .ok (opt (p.sfaScore.map fun b => .flt b false))
  | "predicted_dwell_sec" => .ok (opt (p.predictedDwellSec.map fun b => .flt b false))
  | _ => .error .stuck

def field (R : Reads X) (f : String) (v : Val X) : Res (Val X) := match v with
  | .struct _ fs => match fieldOf f fs with | .some v => .ok v | .none => .error .stuck
  | .tup vs => match (place? f).bind (vs[·]?) with | .some v => .ok v | .none => .error .stuck
  | .seen p | .post p => postField f p
  | .load _ | .query _ | .frame _ => .ok (R.field v f).borrow
  | _ => .error .stuck

/-- `v[i]`, `v[a..]`, `v[..b]` and `v[a..=b]` -/
def index (v i : Val X) : Res (Val X) := match v, i with
  | .list vs, .int n _ => match vs[n.toNat]? with | .some v => .ok v | .none => .error .panic
  | .list vs, .con "From" [.int a _] => if a.toNat ≤ vs.length then .ok (.list (vs.drop a.toNat)) else .error .panic
  | .list vs, .con "Range" [.int a _, .int b _] =>
    if a.toNat ≤ b.toNat ∧ b.toNat ≤ vs.length then .ok (.list ((vs.take b.toNat).drop a.toNat)) else .error .panic
  | _, _ => .error .stuck

/-! ## Methods -/

def windows (n : Nat) : List (Val X) → List (Val X)
  | [] => []
  | v :: vs => if n ≤ (v :: vs).length then .list (((v :: vs).take n).map Val.borrow) :: windows n vs else []

def chunks (n : Nat) : Nat → List (Val X) → List (Val X)
  | 0, _ => []
  | k+1, vs => if n ≤ vs.length then .list (vs.take n) :: chunks n k (vs.drop n) else []

def flat : List (Val X) → Option (List (Val X))
  | [] => .some []
  | v :: vs => match items v, flat vs with | .some a, .some b => .some (a ++ b) | _, _ => .none

def sumOf (R : Reads X) : List (Val X) → Res (Val X)
  | [] => .ok (nat 0)
  | [v] => .ok v
  | v :: w :: vs => match binary R "+" v w with | .ok a => sumOf' R a vs | .error w => .error w
where sumOf' (R : Reads X) (a : Val X) : List (Val X) → Res (Val X)
  | [] => .ok a
  | v :: vs => match binary R "+" a v with | .ok a => sumOf' R a vs | .error w => .error w

def least (better : Ordering) : List (Val X) → Option (Val X) → Res (Val X)
  | [], b => .ok (opt b)
  | v :: vs, .none => least better vs (.some v)
  | v :: vs, .some b => match order v b with
    | .some o => least better vs (.some (if o = better then v else b))
    | .none => .error .stuck

def unzipped : List (Val X) → Option (List (Val X) × List (Val X))
  | [] => .some ([], [])
  | .tup [a, b] :: r => (unzipped r).map fun p => (a :: p.1, b :: p.2)
  | _ => .none

/-- Methods of lists and iterators. An iterator is the list of what it still gives. -/
def listMethod (R : Reads X) (m : String) (l : List (Val X)) (as : List (Val X)) : Res (Val X) := match as with
  | [] =>
    if m = "iter" ∨ m = "into_iter" ∨ m = "collect" ∨ m = "as_slice" then .ok (.list l)
    else if m = "copied" ∨ m = "cloned" ∨ m = "clone" ∨ m = "to_vec" then (Val.list l).copy
    else if m = "rev" then .ok (.list l.reverse)
    else if m = "enumerate" then .ok (.list (l.zipIdx.map fun p => .tup [nat p.2, p.1]))
    else if m = "len" ∨ m = "count" then .ok (nat l.length)
    else if m = "is_empty" then .ok (.bool l.isEmpty)
    else if m = "first" then .ok (opt l.head?)
    else if m = "last" then .ok (opt l.getLast?)
    else if m = "flatten" ∨ m = "as_flattened" then match flat l with | .some l => .ok (.list l) | .none => .error .stuck
    else if m = "sum" then sumOf R l
    else if m = "min" then least .lt l .none
    else if m = "unzip" then match unzipped l with | .some p => .ok (.tup [.list p.1, .list p.2]) | .none => .error .stuck
    else if m = "as_chunks" then .ok (.tup [.list (chunks 2 l.length l), .list (l.drop (l.length / 2 * 2))])
    else .error .stuck
  | [.int n _] =>
    if m = "get" then .ok (opt l[n.toNat]?)
    else if m = "take" then .ok (.list (l.take n.toNat))
    else if m = "windows" then .ok (.list (windows n.toNat l))
    else if m = "split_at" then (if n.toNat ≤ l.length then .ok (.tup [.list (l.take n.toNat), .list (l.drop n.toNat)]) else .error .panic)
    else if m = "contains" then .ok (.bool (l.any (same (.int n false))))
    else .error .stuck
  | [v] =>
    if m = "contains" then .ok (.bool (l.any (same v)))
    else if m = "chain" then match items v with | .some r => .ok (.list (l ++ r)) | .none => .error .stuck
    else if m = "zip" then match items v with | .some r => .ok (.list ((l.zip r).map fun p => .tup [p.1, p.2])) | .none => .error .stuck
    else .error .stuck
  | _ => .error .stuck

def optMethod (m : String) (v : Option (Val X)) (as : List (Val X)) : Res (Val X) := match v, as with
  | v, [] =>
    if m = "as_ref" ∨ m = "into_iter" ∨ m = "iter" then .ok (opt v)
    else if m = "is_some" then .ok (.bool v.isSome)
    else if m = "is_none" then .ok (.bool v.isNone)
    else if m = "unwrap" then match v with | .some v => .ok v | .none => .error .panic
    else if m = "copied" ∨ m = "cloned" ∨ m = "clone" then (opt v).copy
    else .error .stuck
  | .some v, [_] => if m = "unwrap_or" then .ok v else .error .stuck
  | .none, [w] => if m = "unwrap_or" then .ok w else .error .stuck
  | _, _ => .error .stuck

def intMethod (m : String) (a : Int) (s : Bool) (as : List (Val X)) : Res (Val X) := match as with
  | [.int b t] =>
    if m = "min" then .ok (.int (min a b) (s || t)) else if m = "max" then .ok (.int (max a b) (s || t))
    else if m = "saturating_sub" then .ok (.int (max (a - b) 0) s)
    else if m = "saturating_add" ∧ !s ∧ !t then .ok (.int (min (a + b) 18446744073709551615) false)
    else if m = "checked_sub" then .ok (if a < b then .none else .some (.int (a - b) s))
    else if m = "checked_div" then .ok (if b = 0 then .none else .some (.int (a.tdiv b) s))
    else if m = "abs_diff" then .ok (nat (a - b).natAbs)
    else if m = "div_ceil" then (if b = 0 then .error .panic else .ok (.int ((a + b - 1).tdiv b) s))
    else .error .stuck
  | [.int lo _, .int hi _] => if m = "clamp" then (if hi < lo then .error .panic else .ok (.int (min (max a lo) hi) s)) else .error .stuck
  | _ => .error .stuck

def floatMethod (R : Reads X) (m : String) (a : Nat) (d : Bool) (as : List (Val X)) : Res (Val X) := match as with
  | [] => if m = "is_finite" then .ok (.bool (R.finite d a)) else if m = "floor" then .ok (.flt (R.float "floor" d a 0) d) else .error .stuck
  | [.flt b e] => if m = "partial_cmp" ∧ d = e then .ok (orderV (R.floatOrder d a b)) else .error .stuck
  | [.flt lo e, .flt hi f] => if m = "clamp" ∧ d = e ∧ d = f then match R.floatOrder d lo hi with
      | .some .gt | .none => .error .panic
      | _ => .ok (.flt (if R.floatOrder d a lo = .some .lt then lo else if R.floatOrder d a hi = .some .gt then hi else a) d)
    else .error .stuck
  | _ => .error .stuck

/-- Methods whose answer comes from outside. -/
def outsideMethod (m : String) : Bool :=
  m = "get" ∨ m = "brand_safety_verdict" ∨ m = "brand_safety_risk" ∨ m = "keywords" ∨ m = "first_match" ∨ m = "contains_keyword_sequence" ∨ m = "name" ∨ m = "is_ads_only_timeline"
/-- Methods that only count or log. None writes to what a run returns. -/
def telemetryMethod (m : String) : Bool :=
  m = "emit_serving_limitation" ∨ m = "emit_page" ∨ m = "emit_enforcement" ∨ m = "emit_slot_outcome" ∨ m = "count" ∨ m = "finish_with_input" ∨ m = "record" ∨ m = "stat" ∨ m = "observe_vm"

/-- A method that takes no function and writes nothing. -/
def method (R : Reads X) (m : String) (v : Val X) (as : List (Val X)) : Res (Val X) := match v with
  | .list l => listMethod R m l as
  | .con "Range" [.int a _, .int b _] => listMethod R m (upTo a b) as
  | .some v => optMethod m (.some v) as
  | .none => optMethod m .none as
  | .int a s => intMethod m a s as
  | .flt a d => floatMethod R m a d as
  | .bool b => match as with
    | [v] => if m = "then_some" then .ok (if b then .some v else .none) else .error .stuck
    | _ => .error .stuck
  | .str s => if as.isEmpty ∧ (m = "as_str" ∨ m = "to_string") then .ok (.str s) else if outsideMethod m then .ok (R.method m v as).borrow else .error .stuck
  | v => if telemetryMethod m then .ok .unit else if outsideMethod m then .ok (R.method m v as).borrow else .error .stuck

/-! ## Methods that write -/

def isWrite (m : String) (args : Nat) : Bool :=
  m = "push" ∨ m = "insert" ∨ m = "extend" ∨ m = "extend_from_slice" ∨ m = "truncate" ∨ m = "pop" ∨ m = "remove" ∨ m = "swap" ∨ m = "split_off" ∨ m = "drain" ∨
    m = "next" ∨ m = "sort_unstable" ∨ m = "get_or_insert" ∨ (m = "take" ∧ args = 0)

def leInt (a b : Val X) : Bool := match order a b with | .some .gt => false | _ => true
/-- Put `x` before the first item that is not less. -/
def sortIn {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: l => if le x y then x :: y :: l else y :: sortIn le x l
/-- A sort that keeps the order of equals. The kernel can run it. -/
def sorted {α : Type} (le : α → α → Bool) (l : List α) : List α := l.foldr (sortIn le) []
theorem sorted_perm {α : Type} (le : α → α → Bool) (l : List α) : (sorted le l).Perm l := by
  have one : ∀ x (l : List α), (sortIn le x l).Perm (x :: l) := by
    intro x l; induction l with
    | nil => exact .refl _
    | cons y l ih => unfold sortIn; split; exact .refl _; exact (ih.cons y).trans (.swap ..)
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact (one x _).trans (ih.cons x)

/-- The answer, and what is left in place of `v`. -/
def write (m : String) (v : Val X) (as : List (Val X)) : Res (Val X × Val X) := match v, as with
  | .list l, [] =>
    if m = "pop" then .ok (opt l.getLast?, .list l.dropLast)
    else if m = "next" then .ok (opt l.head?, .list l.tail)
    else if m = "sort_unstable" then .ok (.unit, .list (sorted leInt l))
    else .error .stuck
  | .list l, [.int n s] =>
    if m = "push" then .ok (.unit, .list (l ++ [.int n s]))
    else if m = "truncate" then .ok (.unit, .list (l.take n.toNat))
    else if m = "remove" then match l[n.toNat]? with | .some x => .ok (x, .list (l.eraseIdx n.toNat)) | .none => .error .panic
    else if m = "split_off" then (if n.toNat ≤ l.length then .ok (.list (l.drop n.toNat), .list (l.take n.toNat)) else .error .panic)
    else .error .stuck
  | .list l, [.int a _, x] =>
    if m = "insert" then (if a.toNat ≤ l.length then .ok (.unit, .list (l.insertIdx a.toNat x)) else .error .panic)
    else if m = "swap" then match x with
      | .int b _ => match l[a.toNat]?, l[b.toNat]? with
        | .some u, .some w => .ok (.unit, .list ((l.set a.toNat w).set b.toNat u))
        | _, _ => .error .panic
      | _ => .error .stuck
    else .error .stuck
  | .list l, [x] =>
    if m = "push" then .ok (.unit, .list (l ++ [x]))
    else if m = "extend" then match items x with | .some r => .ok (.unit, .list (l ++ r)) | .none => .error .stuck
    else if m = "extend_from_slice" then match items x with
      | .some r => if (Val.list r).holds true true then .error .forged else .ok (.unit, .list (l ++ r))
      | .none => .error .stuck
    else if m = "drain" then match x with
      | .con "Range" [.int a _, .int b _] => if a = 0 ∧ b.toNat ≤ l.length then .ok (.list (l.take b.toNat), .list (l.drop b.toNat)) else if a = 0 then .error .panic else .error .stuck
      | _ => .error .stuck
    else .error .stuck
  | .some v, [] => if m = "take" then .ok (.some v, .none) else .error .stuck
  | .none, [] => if m = "take" then .ok (.none, .none) else .error .stuck
  | .none, [x] => if m = "get_or_insert" then .ok (x.borrow, .some x) else .error .stuck
  | .some v, [_] => if m = "get_or_insert" then .ok (v.borrow, .some v) else .error .stuck
  | _, _ => .error .stuck

/-! ## Functions -/

/-- Functions whose answer comes from outside. -/
def outsideFunction (f : String) : Bool :=
  f = "tokenize_tweet_text" ∨ f = "tokenize_ad_keywords" ∨ f = "ad_keywords" ∨ f = "tokens_match_any_keyword" ∨ f = "UserAdLoad::for_request" ∨
    f = "unit_hash" ∨ f = "frames::plan" ∨ f = "serving_limitation" ∨ f = "dropped_ad" ∨ f = "adjacency_drop"
def telemetryFunction (f : String) : Bool :=
  f = "record_post_verdict_stats" ∨ f = "record_ad_risk_stats" ∨ f = "emit_serving_limitation" ∨ f = "emit_enforcement_metrics" ∨ f = "emit_slot_outcome_metrics" ∨
    f = "record_request" ∨ f = "record_slots" ∨ f = "ComponentStats::begin" ∨ f = "type_name_of_val" ∨ f = "Span::current" ∨ f = "OnceCell::new"

/-- Functions that no embedded text defines. -/
def libraryFunction (R : Reads X) (f : String) (as : List (Val X)) : Res (Val X) :=
  if f = "Vec::new" then .ok (.list [])
  else if f = "Vec::with_capacity" then .ok (.list [])
  else if f = "usize::from" then match as with | [.bool b] => .ok (nat b.toNat) | _ => .error .stuck
  else if f = "global_stats_receiver" then .ok .none
  else if f = "ScoredPost::default" then .ok .blank
  else if f = "SlotRejections::default" then .ok (.struct "SlotRejections" [("bsr_low", nat 0), ("handle", nat 0), ("keyword", nat 0)])
  else if f = "ClassCounts::default" then .ok (.struct "ClassCounts" [("safe", nat 0), ("low", nat 0), ("medium", nat 0)])
  else if telemetryFunction f then .ok (.tag "telemetry")
  else if outsideFunction f then .ok (R.function f as).borrow
  else .error .stuck

end BlenderProof
