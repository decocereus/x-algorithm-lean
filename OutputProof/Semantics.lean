import ServerProof.Values
import OutputProof.Syntax

/-!
What the parsed conversion code computes.

`ServerProof.eval` runs the handlers around this code, but it forgets what a closure did to the variables around it.
`make_urt_timeline` fills three variables from inside one closure, so this file has an evaluator of its own. It works on the
values of `ServerProof`, so that a feed goes in as the handler has it.

* **State.** Every step gives back the variables. A block or closure forgets its own ones when it ends, also when it ends
  by `return` or `?`. Both stop at the closure or function around them.
* **Stored closures.** `let f = |x| ..` and a later `f(a)`. The body sees the variables that existed where it was written.
* **References, `Box`, `Arc` and copies** are the value itself. `for (i, e) in xs.iter_mut().enumerate()` is the one loop
  that writes through a reference. Each element is written back after its round.
* **Integers.** Unsigned numbers and literals are `nat`, signed ones `int`. All signed sums and differences in the text have
  type `i64`. One that does not fit panics if the program has overflow checks and wraps if not. The world says which.
* **Floats** are bit patterns. `as f32` is `Entry.narrow`: to nearest, ties to even, too large to infinity. A NaN
  becomes one fixed NaN, whereas Rust leaves its payload open.
* **Iterators** are lists, so `filter(f).map(g)` runs every `f` before the first `g`. Rust alternates. No closure in such
  a chain of the text changes a variable or panics, except the only one of a `filter_map`, for which this is no difference.
* **Maps** are lists of pairs with the latest first and one pair for each key. Their order has no meaning here.
* **Patterns.** An arm or an `else` is left out only if the value certainly fails its pattern. A pattern that this file cannot
  compare with the value is `stuck`. `Refused.lean` has examples.
* `stuck` means that this file gives the program no meaning. No theorem about a run holds for a stuck one.
-/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}

abbrev Env (X : Type) := ServerProof.Env X

/-- What a called function gives. -/
inductive Ans (X : Type)
  | ok (v : V X)
  | panic
  | stuck

/-- What a step gives, with the variables after it. `ret` is an early exit by `return` or `?`. -/
inductive Res (X α : Type)
  | ok (a : α) (env : Env X)
  | ret (v : V X) (env : Env X)
  | panic
  | stuck

section
variable {α β : Type}

def Res.bind : Res X α → (α → Env X → Res X β) → Res X β
  | .ok a env, f => f a env
  | .ret v env, _ => .ret v env
  | .panic, _ => .panic
  | .stuck, _ => .stuck

def orStuck (o : Option α) (env : Env X) : Res X α :=
  match o with
  | .some a => .ok a env
  | .none => .stuck

def Ans.res (a : Ans X) (env : Env X) : Res X (V X) :=
  match a with
  | .ok v => .ok v env
  | .panic => .panic
  | .stuck => .stuck

/-- The end of a closure or function: early exits stop, and variables above height `n` go away. -/
def Res.close (n : Nat) : Res X (V X) → Res X (V X)
  | .ok v env | .ret v env => .ok v (leave n env)
  | .panic => .panic
  | .stuck => .stuck

/-- The end of a block. An early exit goes on. -/
def Res.drop (n : Nat) : Res X (V X) → Res X (V X)
  | .ok v env => .ok v (leave n env)
  | r => r
end

/-! ## Values -/

abbrev f64V (bits : Nat) : V X := .con "f64 bits" (.nat bits)
abbrev f32V (bits : Nat) : V X := .con "f32 bits" (.nat bits)
def optV {α : Type} (f : α → V X) : Option α → V X
  | .some a => .some (f a)
  | .none => .none
abbrev natsV (ns : List Nat) : V X := .list (ns.map .nat)
abbrev intsV (ns : List Int) : V X := .list (ns.map .int)
/-- A `HashMap` or `BTreeMap`. -/
abbrev mapV (ps : List (V X × V X)) : V X := .con "map" (.list (ps.map fun p => .tup [p.1, p.2]))
/-- A value of an enum with numbers. -/
abbrev enumV (name : String) (n : Int) : V X := .con name (.int n)

def headsV (h : Entry.HeadScores) : V X := .struct "pb::UnderTheHoodScores"
  [("weighted_score", optV f64V h.weightedScore), ("value_model", .str h.valueModel),
   ("top_heads", .list (h.topHeads.map fun t => .struct "pb::HeadContribution"
     [("head", .str t.name), ("contribution", f64V t.contribution), ("share", f64V t.share)]))]

/-- `pb::ScoredPost`, field by field. -/
def postV (p : Entry.Post) : V X := .struct "ScoredPost"
  [("tweet_id", .nat p.tweetId), ("author_id", .nat p.authorId), ("retweeted_tweet_id", .nat p.retweetedTweetId),
   ("retweeted_user_id", .nat p.retweetedUserId), ("in_reply_to_tweet_id", .nat p.inReplyToTweetId), ("score", f32V p.score),
   ("in_network", .bool p.inNetwork), ("served_type", .int p.servedType), ("last_scored_timestamp_ms", .nat p.lastScoredMs),
   ("prediction_request_id", .nat p.predictionRequestId), ("ancestors", natsV p.ancestors),
   ("tombstone_ancestor_ids", natsV p.tombstoneAncestorIds), ("ancestor_users", natsV p.ancestorUsers),
   ("quoted_user_id", .nat p.quotedUserId), ("screen_names", mapV (p.screenNames.map fun s => (.nat s.1, .str s.2))),
   ("visibility_reason", optV .nat p.visibilityReason), ("tweet_type_metrics", natsV p.tweetTypeMetrics),
   ("following_replied_user_ids", natsV p.followingRepliedUserIds), ("brand_safety_verdict", .int p.brandSafetyVerdict),
   ("sfa_score", optV f64V p.sfaScore), ("safety_label_types", intsV p.safetyLabelTypes), ("tweet_text", .str p.tweetText),
   ("predicted_dwell_sec", optV f32V p.predictedDwellSec), ("topic_feedback_topic", optV .str p.topicFeedbackTopic),
   ("topic_feedback_topic_id", optV .str p.topicFeedbackTopicId), ("ai_trend_name", optV .str p.aiTrendName),
   ("ai_trend_id", optV .str p.aiTrendId), ("under_the_hood", optV headsV p.underTheHood), ("nsfw_author_ads", .bool p.nsfwAuthorAds),
   ("supplementary_frame", optV ServerProof.frameV p.supplementaryFrame)]

/-- The handlers pass a post as one value. Here its fields are read. -/
def opened : V X → V X
  | .post p => postV p
  | v => v

def fieldOf (f : String) (v : V X) : Option (V X) :=
  match opened v with
  | .struct _ fs => lookup f fs
  | _ => .none

def withField (f : String) (new : V X) (v : V X) : Option (V X) :=
  match opened v with
  | .struct n fs => (replace f new fs).map (.struct n)
  | _ => .none

/-- What to do with an `Option`. -/
def elim {α : Type} (v : V X) (no : α) (yes : V X → α) (other : α) : α :=
  match v with
  | .none => no
  | .some w => yes w
  | _ => other

/-- `v?` -/
def attempt (v : V X) (env : Env X) : Res X (V X) :=
  match v with
  | .ok w => .ok w env
  | .err w => .ret (.err w) env
  | v => elim v (.ret .none env) (fun w => .ok w env) .stuck

/-! ## Patterns -/

/-- `use xai_home_mixer_proto::feed_item::Item as FeedItemKind`. -/
def alias (s : String) : String :=
  if s = "FeedItemKind::Post" then "Item::Post" else if s = "FeedItemKind::PushToHome" then "Item::PushToHome"
  else if s = "FeedItemKind::Ad" then "Item::Ad" else if s = "FeedItemKind::WhoToFollow" then "Item::WhoToFollow"
  else if s = "FeedItemKind::Prompt" then "Item::Prompt" else if s = "FeedItemKind::Frame" then "Item::Frame"
  else if s = "FeedItemKind::FeedSurvey" then "Item::FeedSurvey" else if s = "FeedItemKind::VideoCarousel" then "Item::VideoCarousel"
  else s

def number : V X → Option Int
  | .nat n => .some n
  | .int i => .some i
  | _ => .none

/-- Values of `FlipRelevanceDisplayType`, whose crate is not published. The text gives each of the first three an arm of its own.
**They are assumed to be different numbers.** `other` stands for any other number. -/
def displays : List String :=
  ["FlipRelevanceDisplayType::NORMAL", "FlipRelevanceDisplayType::COMPACT", "FlipRelevanceDisplayType::LARGE", "FlipRelevanceDisplayType::other"]

/-- `p` and `t` are certainly not the same value of one enum. -/
def different (p t : String) : Bool := ServerProof.apart p t || (displays.contains p && displays.contains t && p != t)

/-- `some (some b)`: the pattern matches and binds `b`, latest first. `some none`: the value certainly fails it. `none`: this file
cannot compare the two, such as a constant or a name imported from an enum. A `match` or `if let` is then `stuck`. -/
def matchPat : Rs → V X → Option (Option (Env X))
  | .wild, _ => .some (.some [])
  | .var x, v | .bindMut x, v => .some (.some [(x, v)])
  | .bool b, .bool c => .some (if b = c then .some [] else .none)
  | .str s, .str t => .some (if s = t then .some [] else .none)
  | .int n _, .nat m => .some (if n = m then .some [] else .none)
  | .int n _, .int i => .some (if (n : Int) = i then .some [] else .none)
  | .path p, .none => if p = "None" then .some (.some []) else .none
  | .path p, .some _ => if p = "None" then .some .none else .none
  | .path p, .tag t => if alias p = t then .some (.some []) else if different (alias p) t then .some .none else .none
  | .path p, .con n _ => if different (alias p) n then .some .none else .none
  | .call (.path c) (.cons p .nil), .some v => if c = "Some" then matchPat p v else if c = "None" then .some .none else .none
  | .call (.path c) (.cons _ .nil), .none => if c = "Some" then .some .none else .none
  | .call (.path c) (.cons p .nil), .ok v => if c = "Ok" then matchPat p v else if c = "Err" then .some .none else .none
  | .call (.path c) (.cons p .nil), .err v => if c = "Err" then matchPat p v else if c = "Ok" then .some .none else .none
  | .call (.path c) (.cons p .nil), .con n v =>
    if alias c = n then matchPat p v else if different (alias c) n then .some .none else .none
  | .call (.path c) (.cons _ .nil), .tag t => if different (alias c) t then .some .none else .none
  -- A pair fails if one of its values does.
  | .tup (.cons p (.cons q .nil)), .tup [v, w] => match matchPat p v, matchPat q w with
    | .some (.some a), .some (.some b) => .some (.some (b ++ a))
    | .some .none, _ | _, .some .none => .some .none
    | _, _ => .none
  | .alt p q, v => match matchPat p v with
    | .some .none => matchPat q v
    | r => r
  | _, _ => .none

/-- What to do with a match. -/
def onMatch (o : Option (Option (Env X))) (yes : Env X → Res X (V X)) (no : Res X (V X)) : Res X (V X) :=
  match o with
  | .some (.some b) => yes b
  | .some .none => no
  | .none => .stuck

/-! ## Library -/

/-- `==` on the types that the text compares. -/
def same : V X → V X → Option Bool
  | .str a, .str b => .some (a == b)
  | .tag a, .tag b => .some (a == b)
  | v, w => match number v, number w with
    | .some a, .some b => .some (a == b)
    | _, _ => .none

instance (bits : Nat) : Decidable (Entry.Ordered bits) := by unfold Entry.Ordered; infer_instance

/-- `a > b` for `f64`. A comparison with a NaN is false. -/
def above (a b : Nat) : Bool := Decidable.decide (Entry.Ordered a ∧ Entry.Ordered b ∧ Entry.order 63 b < Entry.order 63 a)

/-- `is_finite`. -/
def finite64 (a : Nat) : Bool := Decidable.decide (a % 2 ^ 63 < Entry.infinity64)

/-- `a > b`. -/
def greater : V X → V X → Option Bool
  | .con c (.nat a), .con d (.nat b) => if c = "f64 bits" ∧ d = "f64 bits" then .some (above a b) else .none
  | v, w => match number v, number w with
    | .some a, .some b => .some (Decidable.decide (b < a))
    | _, _ => .none

/-- An `i64` result. -/
def fits (i : Int) : Bool := Decidable.decide (-(2 ^ 63) ≤ i ∧ i < 2 ^ 63)
def i64 (checks : Bool) (i : Int) : Ans X :=
  if fits i then .ok (.int i) else if checks then .panic else .ok (.int (i.bmod (2 ^ 64)))

def plus (checks : Bool) : V X → V X → Ans X
  | .nat a, .nat b => .ok (.nat (a + b))
  | .int a, .int b => i64 checks (a + b)
  | .int a, .nat b => i64 checks (a + b)
  | _, _ => .stuck

/-- `usize` below 0 is given no meaning. -/
def minus (checks : Bool) : V X → V X → Ans X
  | .nat a, .nat b => if b ≤ a then .ok (.nat (a - b)) else .stuck
  | .int a, .int b => i64 checks (a - b)
  | .int a, .nat b => i64 checks (a - b)
  | _, _ => .stuck

def castTo (t : String) (v : V X) : Option (V X) :=
  if t = "i64" then (match v with | .nat n => .some (.int (wrap64 n)) | .int i => .some (.int i) | _ => .none)
  else if t = "u64" then (match v with | .int i => .some (.nat (i % 2 ^ 64).toNat) | .nat n => .some (.nat n) | _ => .none)
  else if t = "i32" then (match v with
    | .int i => .some (.int (i.bmod (2 ^ 32)))
    | .nat n => .some (.int ((n : Int).bmod (2 ^ 32)))
    | .con _ (.int i) => .some (.int i)
    | _ => .none)
  else if t = "i16" then (match v with | .int i => .some (.int (i.bmod (2 ^ 16))) | _ => .none)
  else if t = "f32" then (match v with
    | .con c (.nat b) => if c = "f64 bits" then .some (f32V (Entry.narrow b)) else .none
    | _ => .none)
  else .none

/-- `{}` and `{:x}`. A negative number has its two's complement in hexadecimal. -/
def display (kind : String) : V X → Option String
  | .str s => if kind = "" then .some s else .none
  | .nat n => .some (if kind = "" then toString n else String.ofList (Nat.toDigits 16 n))
  | .int i => .some (if kind = "" then toString i else String.ofList (Nat.toDigits 16 (i % 2 ^ 64).toNat))
  | _ => .none

def before (a b : V X) : Bool :=
  match number a, number b with
  | .some a, .some b => Decidable.decide (a ≤ b)
  | _, _ => true

def among (vs : List (V X)) (v : V X) : Bool := vs.any fun w => same v w == .some true

/-- `trim_start_matches(c)` and `replace(c, d)` for one character. -/
def trimStart (c : Char) (s : String) : String := String.ofList (s.toList.dropWhile (· == c))
def swapChar (c d : Char) (s : String) : String := String.ofList (s.toList.map fun x => if x = c then d else x)

/-- `chain`, on a list or an `Option`. -/
def chained (v w : V X) : Ans X :=
  match v, w with
  | .list vs, .list ws => .ok (.list (vs ++ ws))
  | v, .list ws => elim v (.ok (.list ws)) (fun u => .ok (.list (u :: ws))) .stuck
  | _, _ => .stuck

/-- Methods that only read. References and copies are the value itself. -/
def lib (m : String) (v : V X) (as : List (V X)) : Ans X :=
  match as with
  | [] =>
    if m = "clone" ∨ m = "as_ref" ∨ m = "as_deref" ∨ m = "iter" ∨ m = "into_iter" ∨ m = "copied" ∨ m = "cloned" ∨ m = "into" ∨ m = "collect" then .ok v
    else if m = "to_string" then (match v with | .str s => .ok (.str s) | _ => .stuck)
    else if m = "is_empty" then (match v with
      | .list vs => .ok (.bool vs.isEmpty)
      | .str s => .ok (.bool (s == ""))
      | .con c (.list vs) => if c = "map" then .ok (.bool vs.isEmpty) else .stuck
      | _ => .stuck)
    else if m = "len" then (match v with | .list vs => .ok (.nat vs.length) | _ => .stuck)
    else if m = "first" then (match v with | .list vs => .ok (optV id vs.head?) | _ => .stuck)
    else if m = "last" then (match v with | .list vs => .ok (optV id vs.getLast?) | _ => .stuck)
    else if m = "rev" then (match v with | .list vs => .ok (.list vs.reverse) | _ => .stuck)
    else if m = "enumerate" then (match v with
      | .list vs => .ok (.list (vs.zipIdx.map fun p => .tup [.nat p.2, p.1]))
      | _ => .stuck)
    else if m = "is_some" then elim v (.ok (.bool false)) (fun _ => .ok (.bool true)) .stuck
    else if m = "flatten" then elim v (.ok .none) .ok .stuck
    else if m = "ok" then (match v with | .ok w => .ok (.some w) | .err _ => .ok .none | _ => .stuck)
    else if m = "is_finite" then (match v with
      | .con c (.nat b) => if c = "f64 bits" then .ok (.bool (finite64 b)) else .stuck
      | _ => .stuck)
    -- The getter of a protobuf enum field.
    else if m = "context_type" then (match fieldOf m v with | .some w => .ok w | .none => .stuck)
    else .stuck
  | [w] =>
    if m = "unwrap_or" then elim v (.ok w) .ok .stuck
    else if m = "or" then elim v (.ok w) (fun u => .ok (.some u)) .stuck
    -- The message is the argument.
    else if m = "expect" then elim v .panic .ok .stuck
    else if m = "contains" then (match v with | .list vs => .ok (.bool (among vs w)) | _ => .stuck)
    else if m = "take" then (match v, w with | .list vs, .nat n => .ok (.list (vs.take n)) | _, _ => .stuck)
    else if m = "chain" then chained v w
    else if m = "trim_start_matches" then (match v, w with
      | .str s, .str p => (match p.toList with | [c] => .ok (.str (trimStart c s)) | _ => .stuck)
      | _, _ => .stuck)
    else .stuck
  | [w, u] =>
    if m = "replace" then (match v, w, u with
      | .str s, .str p, .str q => (match p.toList, q.toList with | [c], [d] => .ok (.str (swapChar c d s)) | _, _ => .stuck)
      | _, _, _ => .stuck)
    else .stuck
  | _ => .stuck

/-- `insert` into a map. -/
def insertKey (k v : V X) (ps : List (V X)) : List (V X) :=
  .tup [k, v] :: ps.filter fun p => match p with | .tup [k', _] => same k k' != .some true | _ => true

/-- Methods that change the variable they are called on: the new value and the result. -/
def change (m : String) (v : V X) (as : List (V X)) : Option (V X × V X) :=
  match v, as with
  | .list vs, [w] =>
    if m = "push" then .some (.list (vs ++ [w]), .unit)
    else if m = "extend" then (match w with
      | .list ws => .some (.list (vs ++ ws), .unit)
      | w => elim w (.some (.list vs, .unit)) (fun u => .some (.list (vs ++ [u]), .unit)) .none)
    else .none
  | .con c (.list ps), [.con d (.list qs)] =>
    if m = "extend" ∧ c = "map" ∧ d = "map" then
      .some (.con c (.list (qs.foldr (fun p ps => match p with | .tup [k, v] => insertKey k v ps | _ => ps) ps)), .unit)
    else .none
  | .con c (.list ps), [k, w] => if m = "insert" ∧ c = "map" then .some (.con c (.list (insertKey k w ps)), .unit) else .none
  | .list vs, [] =>
    if m = "sort_unstable" then .some (.list (vs.mergeSort before), .unit)
    else if m = "reverse" then .some (.list vs.reverse, .unit)
    else if m = "next" then .some (.list vs.tail, optV id vs.head?)
    else if m = "next_back" then .some (.list vs.dropLast, optV id vs.getLast?)
    else .none
  | _, _ => .none

def changes (m : String) : Bool :=
  m == "push" || m == "extend" || m == "insert" || m == "sort_unstable" || m == "reverse" || m == "next" || m == "next_back"

/-- An `Option<i64>` whose number may be a literal. -/
def signedOption (v : V X) : Option (V X) :=
  elim v (.some .none) (fun w => (number w).map fun i => .some (.int i)) .none

/-- Library functions, and constructors of unpublished crates. `UrtOrderedCursor::new` fills the fields in the order of its
arguments. Of the other constructors only the name and the arguments are kept. -/
def func (f : String) (as : List (V X)) : Option (V X) :=
  match as with
  | [] => if f = "Vec::new" then .some (.list []) else if f = "BTreeMap::new" ∨ f = "HashMap::new" then .some (mapV []) else .none
  | [v] =>
    if f = "Vec::with_capacity" then .some (.list [])
    else if f = "Bytes::from" ∨ f = "BTreeSet::from" ∨ f = "Box::new" then .some v
    else if f = "iter::once" then .some (.list [v])
    else if f = "DspId::from" then .some (.con f v) else .none
  | [a, b, c, d] =>
    if f = "UrtOrderedCursor::new" then (number a).bind fun s => (signedOption b).bind fun i => (signedOption d).bind fun g =>
      .some (.struct "UrtOrderedCursor" [("initial_sort_index", .int s), ("id", i), ("cursor_type", c), ("gap_boundary_id", g)])
    else if f = "Frame::new" then .some (.struct f [("payload", a), ("height", b), ("is_dismissible", c), ("placement_id", d)]) else .none
  | as => if f = "TweetFacepile::new" ∨ f = "BoostCta::new" ∨ f = "TweetImageKey::new" then .some (.con f (.tup as)) else .none

/-- What is outside one function: whether signed arithmetic is checked, constants, and calls of other functions. -/
structure World (X : Type) where
  checks : Bool
  const : String → Option (V X)
  call : String → List (V X) → Ans X

/-! ## Closures -/

/-- Something that can be called with arguments, on the variables of that moment. -/
abbrev Fn (X : Type) := List (V X) → Env X → Res X (V X)

def each (f : V X → Env X → Res X (V X)) : List (V X) → Env X → Res X (List (V X))
  | [], env => .ok [] env
  | v :: vs, env => (f v env).bind fun w env => (each f vs env).bind fun ws env => .ok (w :: ws) env

def eachKept (f : V X → Env X → Res X (V X)) : List (V X) → Env X → Res X (List (V X))
  | [], env => .ok [] env
  | v :: vs, env => (f v env).bind fun w env => (eachKept f vs env).bind fun ws env =>
    match w with | .bool b => .ok (if b then v :: ws else ws) env | _ => .stuck

def eachSome (f : V X → Env X → Res X (V X)) : List (V X) → Env X → Res X (List (V X))
  | [], env => .ok [] env
  | v :: vs, env => (f v env).bind fun w env => (eachSome f vs env).bind fun ws env =>
    elim w (.ok ws env) (fun u => .ok (u :: ws) env) .stuck

/-- Methods that take a function. -/
def withFn (m : String) (v : V X) (k : Fn X) (env : Env X) : Res X (V X) :=
  if m = "map" then (match v with
    | .list vs => (each (fun w => k [w]) vs env).bind fun ws env => .ok (.list ws) env
    | v => elim v (.ok .none env) (fun w => (k [w] env).bind fun u env => .ok (.some u) env) .stuck)
  else if m = "filter" then (match v with
    | .list vs => (eachKept (fun w => k [w]) vs env).bind fun ws env => .ok (.list ws) env
    | v => elim v (.ok .none env) (fun w => (k [w] env).bind fun u env =>
        match u with | .bool b => .ok (if b then .some w else .none) env | _ => .stuck) .stuck)
  else if m = "filter_map" then (match v with
    | .list vs => (eachSome (fun w => k [w]) vs env).bind fun ws env => .ok (.list ws) env
    | _ => .stuck)
  else if m = "and_then" then elim v (.ok .none env) (fun w => k [w] env) .stuck
  else if m = "is_some_and" then elim v (.ok (.bool false) env) (fun w => k [w] env) .stuck
  else if m = "unwrap_or_else" then elim v (k [] env) (fun w => .ok w env) .stuck
  else if m = "then" then (match v with | .bool b => if b then (k [] env).bind fun u env => .ok (.some u) env else .ok .none env | _ => .stuck)
  else if m = "map_err" then (match v with
    | .ok w => .ok (.ok w) env
    | .err w => (k [w] env).bind fun u env => .ok (.err u) env
    | _ => .stuck)
  else .stuck

def takesFn (m : String) : Bool :=
  m == "map" || m == "filter" || m == "filter_map" || m == "and_then" || m == "is_some_and" || m == "unwrap_or_else" || m == "then" || m == "map_err"

def bindParams : Rs → List (V X) → Option (Env X)
  | .nil, [] => .some []
  | .cons p ps, v :: vs => match (matchPat p v).join, bindParams ps vs with
    | .some b, .some c => .some (c ++ b)
    | _, _ => .none
  | _, _ => .none

/-- A variable, and the variables that existed when it was made. -/
def found (x : String) : Env X → Option (V X × Env X)
  | [] => .none
  | (y, v) :: r => if y = x then .some (v, r) else found x r

/-- A constructor. -/
def construct (c : String) (v : V X) : V X :=
  if c = "Some" then .some v else if c = "Ok" then .ok v else if c = "Err" then .err v else .con c v

/-- `for (i, e) in xs.iter_mut().enumerate()`: the elements after their rounds. -/
def rounds (i e : String) (body : Env X → Res X (V X)) : Nat → List (V X) → Env X → Res X (List (V X))
  | _, [], env => .ok [] env
  | n, v :: vs, env => (body ((e, v) :: (i, .nat n) :: env)).bind fun _ env' =>
    let inner := leave (env.length + 2) env'
    (orStuck (lookup e inner) (leave env.length env')).bind fun w env => (rounds i e body (n + 1) vs env).bind fun ws env => .ok (w :: ws) env

/-! ## The evaluator -/

/-- Call a function by its name. `deep` runs the body of a stored closure. -/
def named (W : World X) (deep : Rs → Env X → Res X (V X)) (f : String) : Fn X := fun vs env =>
  match found f env with
  | .some (.clos ps b, there) => match bindParams ps vs with
    | .some bs => ((deep b (bs ++ there)).close there.length).bind fun v there' => .ok v (env.take (env.length - there.length) ++ there')
    | .none => .stuck
  | .some _ => .stuck
  | .none => match func f vs with
    | .some v => .ok v env
    | .none => (W.call f vs).res env

mutual
/-- An expression or statement. `let` extends the variables. -/
def eval (W : World X) (deep : Rs → Env X → Res X (V X)) : Rs → Env X → Res X (V X)
  | .var x, env => orStuck (lookup x env) env
  | .path p, env => match W.const p with
    | .some v => .ok v env
    | .none => .ok (if p = "None" then .none else .tag p) env
  | .str s, env => .ok (.str s) env
  | .bool b, env => .ok (.bool b) env
  | .int n _, env => .ok (.nat n) env
  -- The only float literal of the text is `0.0`.
  | .flt m _, env => if m = 0 then .ok (f64V 0) env else .stuck
  | .addr a, env | .deref a, env => eval W deep a env
  | .semi a, env => (eval W deep a env).bind fun _ env => .ok .unit env
  | .tup as, env => (args W deep as env).bind fun vs env => .ok (match vs with | [] => .unit | vs => .tup vs) env
  | .arr as, env => (args W deep as env).bind fun vs env => .ok (.list vs) env
  | .field a f, env => (eval W deep a env).bind fun v env => orStuck (fieldOf f v) env
  | .index a (.range .nil hi), env => (eval W deep a env).bind fun v env => (eval W deep hi env).bind fun n env =>
    match v, n with
    | .list vs, .nat n => if n ≤ vs.length then .ok (.list (vs.take n)) env else .panic
    | _, _ => .stuck
  | .not a, env => (eval W deep a env).bind fun v env => match v with | .bool b => .ok (.bool (!b)) env | _ => .stuck
  | .and a b, env => (eval W deep a env).bind fun v env =>
    match v with | .bool x => if x then eval W deep b env else .ok (.bool false) env | _ => .stuck
  | .or a b, env => (eval W deep a env).bind fun v env =>
    match v with | .bool x => if x then .ok (.bool true) env else eval W deep b env | _ => .stuck
  | .bin op a b, env => (eval W deep a env).bind fun v env => (eval W deep b env).bind fun w env =>
    if op = "==" then (orStuck (same v w) env).bind fun b env => .ok (.bool b) env
    else if op = "!=" then (orStuck (same v w) env).bind fun b env => .ok (.bool (!b)) env
    else if op = ">" then (orStuck (greater v w) env).bind fun b env => .ok (.bool b) env
    else if op = "+" then (plus W.checks v w).res env
    else if op = "-" then (minus W.checks v w).res env
    else .stuck
  | .cast a (.ty t .nil), env => (eval W deep a env).bind fun v env => orStuck (castTo t v) env
  | .struct n fs base, env => (inits W deep fs env).bind fun vs env =>
    if base = .nil then .ok (.struct n vs) env
    else (eval W deep base env).bind fun b env => match opened b with
      | .struct m gs => if m = n then (orStuck (vs.foldl (fun gs p => gs.bind (replace p.1 p.2)) (.some gs)) env).bind fun gs env => .ok (.struct n gs) env
        else .stuck
      | _ => .stuck
  | .ite (.letc p e) t f, env => (eval W deep e env).bind fun v env =>
    onMatch (matchPat p v) (fun b => (eval W deep t (b ++ env)).drop env.length) (eval W deep f env)
  | .ite c t f, env => (eval W deep c env).bind fun v env =>
    match v with | .bool x => if x then eval W deep t env else eval W deep f env | _ => .stuck
  | .mtch e as, env => (eval W deep e env).bind fun v env => arms W deep v as env
  | .tryE a, env => (eval W deep a env).bind attempt
  | .ret a, env => (eval W deep a env).bind fun v env => .ret v env
  | .assign (.var x) e, env => (eval W deep e env).bind fun v env => (orStuck (replace x v env) .nil).bind fun env _ => .ok .unit env
  | .assign (.field (.var x) f) e, env => (eval W deep e env).bind fun v env =>
    (orStuck ((lookup x env).bind fun w => (withField f v w).bind fun w => replace x w env) .nil).bind fun env _ => .ok .unit env
  | .letS p _ i .nil, env => (eval W deep i env).bind fun v env => (orStuck (matchPat p v).join env).bind fun b env => .ok .unit (b ++ env)
  | .blk ss, env => (seq W deep ss env).drop env.length
  | .forE (.tup (.cons (.var i) (.cons (.var e) .nil))) (.mcall (.mcall (.var x) "iter_mut" .nil .nil) "enumerate" .nil .nil) b, env =>
    match lookup x env with
    | .some (.list vs) => (rounds i e (eval W deep b) 0 vs env).bind fun ws env =>
      (orStuck (replace x (.list ws) env) .nil).bind fun env _ => .ok .unit env
    | _ => .stuck
  | .clos ps b, env => .ok (.clos ps b) env
  | .call (.path c) (.cons a .nil), env => (eval W deep a env).bind fun v env => .ok (construct c v) env
  | .call (.var f) as, env =>
    if f = "warn!" then .ok .unit env
    else if f = "format!" then text W deep as env
    else (args W deep as env).bind (named W deep f)
  | .mcall r m .nil (.cons (.clos ps b) .nil), env => (eval W deep r env).bind fun v env =>
    withFn m v (fun vs env => match bindParams ps vs with
      | .some bs => (eval W deep b (bs ++ env)).close env.length
      | .none => .stuck) env
  | .mcall (.var x) "append" .nil (.cons (.addrMut (.var y)) .nil), env => match lookup x env, lookup y env with
    | .some (.list vs), .some (.list ws) =>
      (orStuck ((replace x (.list (vs ++ ws)) env).bind (replace y (.list []))) .nil).bind fun env _ => .ok .unit env
    | _, _ => .stuck
  | .mcall r "unwrap_or_default" .nil .nil, env => (eval W deep r env).bind fun v env =>
    elim v (orStuck (defaultOf r) env) (fun w => .ok w env) .stuck
  | .mcall r m .nil as, env =>
    if takesFn m then (eval W deep r env).bind fun v env => match as with
      | .cons (.var f) .nil => withFn m v (named W deep f) env
      | .cons (.path c) .nil => withFn m v (fun vs env => match vs with | [v] => .ok (construct c v) env | _ => .stuck) env
      | _ => .stuck
    else if changes m then match r with
      | .var x => (args W deep as env).bind fun vs env => match (lookup x env).bind fun v => change m v vs with
        | .some (v, u) => (orStuck (replace x v env) .nil).bind fun env _ => .ok u env
        | .none => .stuck
      | _ => .stuck
    -- The one method of the crate itself.
    else if m = "get_screen_names" then (eval W deep r env).bind fun v env => (W.call m [v]).res env
    else (eval W deep r env).bind fun v env => (args W deep as env).bind fun vs env => (lib m v vs).res env
  | _, _ => .stuck
/-- The default of the field that a chain of methods starts from. The text needs two. -/
def defaultOf : Rs → Option (V X)
  | .field _ f => if f = "tweet_type_metrics" then .some (.list []) else if f = "served_type" then .some (.int 0) else .none
  | .mcall r _ _ _ => defaultOf r
  | _ => .none
/-- The statements of a block. The value is that of the last one. -/
def seq (W : World X) (deep : Rs → Env X → Res X (V X)) : Rs → Env X → Res X (V X)
  | .nil, env => .ok .unit env
  | .cons s r, env => (eval W deep s env).bind fun v env => if r = .nil then .ok v env else seq W deep r env
  | _, _ => .stuck
def args (W : World X) (deep : Rs → Env X → Res X (V X)) : Rs → Env X → Res X (List (V X))
  | .nil, env => .ok [] env
  | .cons a r, env => (eval W deep a env).bind fun v env => (args W deep r env).bind fun vs env => .ok (v :: vs) env
  | _, _ => .stuck
/-- The fields of a struct expression, in the order they are written. -/
def inits (W : World X) (deep : Rs → Env X → Res X (V X)) : Rs → Env X → Res X (List (String × V X))
  | .nil, env => .ok [] env
  | .cons (.init f e) r, env => (eval W deep e env).bind fun v env => (inits W deep r env).bind fun vs env => .ok ((f, v) :: vs) env
  | _, _ => .stuck
def arms (W : World X) (deep : Rs → Env X → Res X (V X)) (v : V X) : Rs → Env X → Res X (V X)
  | .cons (.arm p g b) r, env => onMatch (matchPat p v)
    (fun b' =>
      if g = .nil then (eval W deep b (b' ++ env)).drop env.length
      else (eval W deep g (b' ++ env)).bind fun c env' => match c with
        | .bool x => if x then (eval W deep b env').drop env.length else arms W deep v r (leave env.length env')
        | _ => .stuck)
    (arms W deep v r env)
  | _, _ => .stuck
/-- The pieces of a format string. A hole has a variable or constant, or an argument. -/
def text (W : World X) (deep : Rs → Env X → Res X (V X)) : Rs → Env X → Res X (V X)
  | .nil, env => .ok (.str "") env
  | .cons (.str s) r, env => (text W deep r env).bind fun t env => match t with | .str t => .ok (.str (s ++ t)) env | _ => .stuck
  | .cons (.init k e) r, env => (eval W deep e env).bind fun v env => (orStuck (display k v) env).bind fun s env =>
    (text W deep r env).bind fun t env => match t with | .str t => .ok (.str (s ++ t)) env | _ => .stuck
  | _, _ => .stuck
end

/-- `n` bounds how deep stored closures call each other. -/
def evalN (W : World X) : Nat → Rs → Env X → Res X (V X)
  | 0 => fun _ _ => .stuck
  | n+1 => eval W (evalN W n)

/-! ## Functions -/

def params : Rs → List (V X) → Option (Env X)
  | .nil, [] => .some []
  | .cons (.param p _) r, v :: vs => match (matchPat p v).join, params r vs with
    | .some b, .some c => .some (b ++ c)
    | _, _ => .none
  | _, _ => .none

/-- Call a parsed function. -/
def run (W : World X) (f : Rs) (as : List (V X)) : Ans X :=
  match f with
  | .fn _ ps _ b => match params ps as with
    | .some env => match (evalN W 3 b env).close 0 with
      | .ok v _ => .ok v
      | .panic => .panic
      | _ => .stuck
    | .none => .stuck
  | _ => .stuck

/-- The value of a parsed constant. -/
def constant (c : Rs) : Option (V X) :=
  match c with
  | .const _ _ e => match evalN ⟨true, fun _ => .none, fun _ _ => .stuck⟩ 1 e [] with
    | .ok v _ => .some v
    | _ => .none
  | _ => .none

end OutputProof
