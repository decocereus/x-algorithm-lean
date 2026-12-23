import ServerProof.Laws
import ServerProof.Values
import FollowingProof.Source

/-!
How the text of `FollowingProof/Source.lean` runs.

`ServerProof.eval` has no `>=`, no `f32`, no `filter` on a list and no `HashMap::insert`, so this is a second, smaller
evaluator over the same values. It has two layers.

* `ev` evaluates expressions. It gives `none` for whatever it does not know. It makes no calls.
* `exec` runs the statements of a body. Two of them reach the outside: `let p = f.m(..).await;` and `cell.set(v)`. Each
  is recorded and answered by the outside. An `.await` anywhere else is `none` in `ev`, and `exec` is then `stuck`.

`&x`, `*x`, `Arc` and `x.clone()` are `x`. A `OnceLock` is not its content but a reference, `con "OnceLock" (nat a)`. So a
clone of the query has the same cell, and what is in the cell is known from the calls of `set` before.

* An `f64` is `con "f64"` of its bits and an `f32` is `con "f32"` of its bits. `as f32` is `Entry.narrow`.
* `ServedType` and `BrandSafetyVerdict` are `con` of their number, which `as i32` gives.
* `ScoredPost { .., ..Default::default() }` is an `Entry.Post`. A field that is unknown or has a value of another type
  gives `none`.
-/
namespace FollowingProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X : Type}

/-- What the text uses and this release or this file does not define. -/
structure Facts (X : Type) where
  /-- `safety_label_to_proto`, on the numbers of both enums. -/
  label : Int → Option Int
  /-- `FilteredReason::into`, on codes. -/
  reason : Nat → Nat
  /-- The switches `EnableAdsOnlyTimeline`, `AdsOnlyTimelineViewerIds` and `EnableUrtMigrationComponents`. -/
  adsOnly : X → Bool
  viewers : X → List Nat
  migration : X → Bool

/-! ## Values -/

def f64V (bits : Nat) : V X := .con "f64" (.nat bits)
def f32V (bits : Nat) : V X := .con "f32" (.nat bits)
def enumV (n : String) (i : Int) : V X := .con n (.int i)
def optV {α : Type} (f : α → V X) : Option α → V X
  | some a => .some (f a)
  | none => .none
def natsV (ns : List Nat) : V X := .list (ns.map .nat)

/-- A `HashMap<u64, String>`, as the pairs of `Entry.Post.screenNames`. The order has no meaning. -/
def mapV (m : List (Nat × String)) : V X := .con "HashMap" (.list (m.map fun p => .tup [.nat p.1, .str p.2]))

def asNats : V X → Option (List Nat)
  | .list vs => vs.mapM fun | .nat n => some n | _ => none
  | _ => none
def asInts : V X → Option (List Int)
  | .list vs => vs.mapM fun | .int n => some n | _ => none
  | _ => none
def asMap : V X → Option (List (Nat × String))
  | .con n (.list vs) => if n = "HashMap" then vs.mapM fun | .tup [.nat k, .str s] => some (k, s) | _ => none else none
  | _ => none

theorem mapM_map {α : Type} {f : α → V X} {g : V X → Option α} (h : ∀ a, g (f a) = some a) (as : List α) :
    (as.map f).mapM g = some as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [h, ih]

@[simp] theorem asNats_enc (ns : List Nat) : asNats (natsV (X := X) ns) = some ns := mapM_map (f := V.nat) (fun _ => rfl) ns
@[simp] theorem asInts_enc (ns : List Int) : asInts (.list (ns.map .int) : V X) = some ns := mapM_map (f := V.int) (fun _ => rfl) ns
@[simp] theorem asMap_enc (m : List (Nat × String)) : asMap (mapV (X := X) m) = some m :=
  mapM_map (f := fun p : Nat × String => V.tup [.nat p.1, .str p.2]) (fun _ => rfl) m

/-- One field of a `ScoredPost`. -/
def setPost (p : Entry.Post) (f : String) (v : V X) : Option Entry.Post :=
  if f = "tweet_id" then (match v with | .nat n => some { p with tweetId := n } | _ => none)
  else if f = "author_id" then (match v with | .nat n => some { p with authorId := n } | _ => none)
  else if f = "retweeted_tweet_id" then (match v with | .nat n => some { p with retweetedTweetId := n } | _ => none)
  else if f = "retweeted_user_id" then (match v with | .nat n => some { p with retweetedUserId := n } | _ => none)
  else if f = "in_reply_to_tweet_id" then (match v with | .nat n => some { p with inReplyToTweetId := n } | _ => none)
  else if f = "score" then (match v with | .con t (.nat b) => if t = "f32" then some { p with score := b } else none | _ => none)
  else if f = "in_network" then (match v with | .bool b => some { p with inNetwork := b } | _ => none)
  else if f = "served_type" then (match v with | .int i => some { p with servedType := i } | _ => none)
  else if f = "last_scored_timestamp_ms" then (match v with | .nat n => some { p with lastScoredMs := n } | _ => none)
  else if f = "prediction_request_id" then (match v with | .nat n => some { p with predictionRequestId := n } | _ => none)
  else if f = "ancestors" then (asNats v).map fun ns => { p with ancestors := ns }
  else if f = "tombstone_ancestor_ids" then (asNats v).map fun ns => { p with tombstoneAncestorIds := ns }
  else if f = "ancestor_users" then (asNats v).map fun ns => { p with ancestorUsers := ns }
  else if f = "quoted_user_id" then (match v with | .nat n => some { p with quotedUserId := n } | _ => none)
  else if f = "screen_names" then (asMap v).map fun m => { p with screenNames := m }
  else if f = "visibility_reason" then (match v with
    | .none => some { p with visibilityReason := none }
    | .some (.con t (.nat r)) => if t = "FilteredReason" then some { p with visibilityReason := some r } else none | _ => none)
  else if f = "tweet_type_metrics" then (asNats v).map fun ns => { p with tweetTypeMetrics := ns }
  else if f = "following_replied_user_ids" then (asNats v).map fun ns => { p with followingRepliedUserIds := ns }
  else if f = "brand_safety_verdict" then (match v with | .int i => some { p with brandSafetyVerdict := i } | _ => none)
  else if f = "sfa_score" then (match v with
    | .none => some { p with sfaScore := none }
    | .some (.con t (.nat b)) => if t = "f64" then some { p with sfaScore := some b } else none | _ => none)
  else if f = "safety_label_types" then (asInts v).map fun is => { p with safetyLabelTypes := is }
  else if f = "tweet_text" then (match v with | .str s => some { p with tweetText := s } | _ => none)
  else none

def buildPost (p : Entry.Post) : List (String × V X) → Option Entry.Post
  | [] => some p
  | (f, v) :: r => (setPost p f v).bind (buildPost · r)

/-- `PostCandidate`, with the fields that the text reads and `weighted_score`, which an edited text reads. -/
def candV (c : Entry.Candidate) : V X := .struct "PostCandidate"
  [("tweet_id", .nat c.tweetId), ("author_id", .nat c.authorId), ("retweeted_tweet_id", optV .nat c.retweetedTweetId),
   ("retweeted_user_id", optV .nat c.retweetedUserId), ("in_reply_to_tweet_id", optV .nat c.inReplyToTweetId),
   ("score", optV f64V c.score), ("weighted_score", optV f64V c.weightedScore), ("in_network", optV .bool c.inNetwork),
   ("served_type", optV (enumV "ServedType") c.servedType), ("last_scored_at_ms", optV .nat c.lastScoredAtMs),
   ("prediction_request_id", optV .nat c.predictionRequestId), ("ancestors", natsV c.ancestors),
   ("tombstone_ancestor_ids", natsV c.tombstoneAncestorIds), ("ancestor_users", natsV c.ancestorUsers),
   ("quoted_user_id", optV .nat c.quotedUserId), ("author_screen_name", optV .str c.authorScreenName),
   ("retweeted_screen_name", optV .str c.retweetedScreenName),
   ("visibility_reason", optV (fun r => .con "vf::FilteredReason" (.nat r)) c.visibilityReason),
   ("tweet_type_metrics", optV natsV c.tweetTypeMetrics), ("following_replied_user_ids", natsV c.followingRepliedUserIds),
   ("brand_safety_verdict", optV (enumV "BrandSafetyVerdict") c.brandSafetyVerdict), ("sfa_score", optV f64V c.sfaScore),
   ("safety_labels", .list (c.safetyLabels.map fun l => .struct "SafetyLabelInfo" [("label_type", .int l)])),
   ("tweet_text", .str c.tweetText)]

/-! ## Library -/

def natOp (op : String) (m n : Nat) : Option (V X) :=
  if op = ">=" then some (.bool (decide (m ≥ n))) else if op = ">" then some (.bool (decide (m > n)))
  else if op = "+" then some (.nat (m + n))
  -- `usize` subtraction panics below 0, and in a constant it does not compile.
  else if op = "-" then (if n ≤ m then some (.nat (m - n)) else none) else none

def castTo (t : String) : V X → Option (V X)
  | .con n (.nat b) => if t = "f32" ∧ n = "f64" then some (f32V (Entry.narrow b)) else none
  | .con n (.int i) => if t = "i32" ∧ (n = "ServedType" ∨ n = "BrandSafetyVerdict") then some (.int i) else none
  | _ => none

def unwrapOr : V X → V X → Option (V X)
  | .some v, _ => some v
  | .none, d => some d
  | _, _ => none

/-- `min` of an iterator over `u64`. -/
def minOf (vs : List (V X)) : Option (V X) := (asNats (.list vs)).map fun ns => optV .nat ns.min?
def maxOf (vs : List (V X)) : Option (V X) := (asNats (.list vs)).map fun ns => optV .nat ns.max?

/-- The field that `x.clone()` or `x.map(..)` reads from. It says what type `unwrap_or_default()` has. -/
def fromField : Rs → String
  | .field _ f => f
  | .mcall r m _ _ => if m = "clone" ∨ m = "map" then fromField r else ""
  | _ => ""

def defaultOf (f : String) : Option (V X) :=
  if f = "served_type" then some (.int 0) else if f = "tweet_type_metrics" then some (.list []) else none

def orDefault (f : String) : V X → Option (V X)
  | .some v => some v
  | .none => defaultOf f
  | _ => none

/-- Methods that take a closure. An iterator is the list of what it gives. -/
def higher (m : String) (v : V X) (k : V X → Option (V X)) : Option (V X) :=
  if m = "map" then (match v with
    | .list vs => (vs.mapM k).map .list
    | .some w => (k w).map .some
    | .none => some .none
    | _ => none)
  else if m = "filter" then (match v with
    | .list vs => (vs.mapM fun w => (k w).bind fun | .bool b => some (w, b) | _ => none).map fun ps => .list ((ps.filter (·.2)).map (·.1))
    | _ => none)
  else if m = "filter_map" then (match v with
    | .list vs => (vs.mapM fun w => (k w).bind fun | .some u => some (some u) | .none => some none | _ => none).map fun us => .list (us.filterMap id)
    | _ => none)
  else none

variable (F : Facts X)

/-- Methods of the standard library, of `Params` and of the enum of `vf`. -/
def lib (m : String) (v : V X) (as : List (V X)) : Option (V X) :=
  match as with
  | [] =>
    if m = "clone" ∨ m = "iter" ∨ m = "into_iter" ∨ m = "collect" then some v
    else if m = "len" then (match v with | .list vs => some (.nat vs.length) | _ => none)
    else if m = "is_empty" then (match v with | .list vs => some (.bool vs.isEmpty) | _ => none)
    else if m = "min" then (match v with | .list vs => minOf vs | _ => none)
    else if m = "max" then (match v with | .list vs => maxOf vs | _ => none)
    else if m = "into" then (match v with
      | .con n (.nat r) => if n = "vf::FilteredReason" then some (.con "FilteredReason" (.nat (F.reason r))) else none | _ => none)
    else none
  | [a] =>
    if m = "unwrap_or" then unwrapOr v a
    else if m = "contains" then (match v, a with | .list vs, .nat n => some (.bool (vs.any (isNat n))) | _, _ => none)
    else if m = "get" then (match v, a with
      | .ext x, .tag s => if s = "EnableAdsOnlyTimeline" then some (.bool (F.adsOnly x))
        else if s = "AdsOnlyTimelineViewerIds" then some (natsV (F.viewers x))
        else if s = "EnableUrtMigrationComponents" then some (.bool (F.migration x)) else none
      | _, _ => none)
    else none
  | _ => none

/-- `HashMap::insert`. A key that is there gets the new value. -/
def inserted (v : V X) (as : List (V X)) : Option (V X) :=
  match as with
  | [.nat k, .str s] => (asMap v).map fun m => mapV ((k, s) :: m.filter (·.1 != k))
  | _ => none

def structOf (n : String) (base : Rs) (fs : List (String × V X)) : Option (V X) :=
  if n = "ScoredPost" then (if base = .call (.var "Default::default") .nil then (buildPost {} fs).map .post else none)
  else if base = .nil then some (.struct n fs) else none

/-! ## Expressions -/

abbrev R (X : Type) := Option (V X × Env X)

/-- `fns` answers the calls of other parsed functions and constants. A constant is called with no argument. -/
abbrev Fns (X : Type) := String → List (V X) → Option (V X)

section
variable (fns : Fns X)

mutual
def ev : Rs → Env X → R X
  | .var x, env => (lookup x env).map (·, env)
  | .path p, env =>
    if p = "None" then some (.none, env)
    else if p = "BrandSafetyVerdict::MediumRisk" then some (enumV "BrandSafetyVerdict" 3, env)
    else if p = "EnableAdsOnlyTimeline" ∨ p = "AdsOnlyTimelineViewerIds" ∨ p = "EnableUrtMigrationComponents" then some (.tag p, env)
    else (fns p []).map (·, env)
  | .int n _, env => some (.nat n, env)
  | .flt m _, env => if m = 0 then some (f64V 0, env) else none
  | .bool b, env => some (.bool b, env)
  | .addr a, env => ev a env
  | .semi a, env => (ev a env).map fun r => (.unit, r.2)
  | .not a, env => (ev a env).bind fun (v, env) => match v with | .bool b => some (.bool (!b), env) | _ => none
  | .and a b, env => (ev a env).bind fun (v, env) => match v with
    | .bool x => if x then ev b env else some (.bool false, env)
    | _ => none
  | .bin op a b, env => (ev a env).bind fun (v, env) => (ev b env).bind fun (w, env) => match v, w with
    | .nat m, .nat n => (natOp op m n).map (·, env)
    | _, _ => none
  | .field a f, env => if f = "await" then none else (ev a env).bind fun (v, env) => (fieldOf f v).map (·, env)
  | .cast a (.ty t .nil), env => (ev a env).bind fun (v, env) => (castTo t v).map (·, env)
  | .tup as, env => (evs as env).map fun (vs, env) => (match vs with | [] => .unit | vs => .tup vs, env)
  | .call (.path c) (.cons a .nil), env => (ev a env).map fun (v, env) =>
    (if c = "Some" then .some v else if c = "Ok" then .ok v else if c = "Err" then .err v else .con c v, env)
  | .call (.var f) as, env => if (lookup f env).isSome then none else (evs as env).bind fun (vs, env) =>
    if f = "HashMap::new" then (match vs with | [] => some (mapV [], env) | _ => none)
    else if f = "Bytes::from" then (match vs with | [v] => some (v, env) | _ => none)
    else if f = "safety_label_to_proto" then (match vs with | [.int l] => some (optV .int (F.label l), env) | _ => none)
    else (fns f vs).map (·, env)
  | .struct n fs base, env => (inits fs env).bind fun (vs, env) => (structOf n base vs).map (·, env)
  | .mcall r m .nil (.cons (.clos ps b) .nil), env => (ev r env).bind fun (v, env) =>
    (higher m v fun w => (bindParams ps [w]).bind fun b' => (ev b (b' ++ env)).map (·.1)).map (·, env)
  | .mcall r m .nil as, env =>
    if m = "insert" then (evs as env).bind fun (vs, env) => match r with
      | .var x => ((lookup x env).bind (inserted · vs)).bind fun v => (replace x v env).map (.unit, ·)
      | _ => none
    else (ev r env).bind fun (v, env) =>
      if m = "unwrap_or_default" ∧ as = .nil then (orDefault (fromField r) v).map (·, env)
      else (evs as env).bind fun (vs, env) => ((lib F m v vs).or (fns m (v :: vs))).map (·, env)
  | .ite (.letc p e) t f, env => (ev e env).bind fun (v, env) => match matchPat p v .none with
    | some b => (ev t (b ++ env)).map fun (w, env') => (w, leave env.length env')
    | none => (matchPat p v (some .fails)).bind fun _ => ev f env
  | .assign a e, env => (ev e env).bind fun (v, env) => (placeOf env a).bind fun (x, path) =>
    ((lookup x env).bind (writeAt path v)).bind fun w => (replace x w env).map (.unit, ·)
  | .letS p _ i .nil, env => (ev i env).bind fun (v, env) => (matchPat p v .none).map fun b => (.unit, b ++ env)
  | .blk ss, env => (stmts ss env).map fun (v, env') => (v, leave env.length env')
  | _, _ => none
def stmts : Rs → Env X → R X
  | .nil, env => some (.unit, env)
  | .cons s r, env => (ev s env).bind fun (v, env) => if r = .nil then some (v, env) else stmts r env
  | _, _ => none
def evs : Rs → Env X → Option (List (V X) × Env X)
  | .nil, env => some ([], env)
  | .cons a r, env => (ev a env).bind fun (v, env) => (evs r env).map fun (vs, env) => (v :: vs, env)
  | _, _ => none
def inits : Rs → Env X → Option (List (String × V X) × Env X)
  | .nil, env => some ([], env)
  | .cons (.init f e) r, env => (ev e env).bind fun (v, env) => (inits r env).map fun (vs, env) => ((f, signed f v) :: vs, env)
  | _, _ => none
end

/-- Call a function without effects: the result, and the new values of its `&mut` arguments. -/
def fnRun (f : Rs) (as : List (V X)) : Option (V X × List (V X)) :=
  match f with
  | .fn _ ps _ b => (params ps as).bind fun env => (ev F fns b env).bind fun (v, env') =>
    ((mutParams ps).mapM fun x => lookup x (leave env.length env')).map (v, ·)
  | .const _ _ e => if as = [] then (ev F fns e []).map fun r => (r.1, []) else none
  | _ => none

end

/-! ## The program -/

/-- The parsed function or constant with this name. `post` is the text of `post_candidate_to_scored_post`. It is
`Src.toScoredPost`, except in the negative controls. -/
def named (post : Rs) (f : String) : Option Rs :=
  if f = "FOLLOWING_POST_FETCH_SIZE" then some Src.postFetchSize
  else if f = "FOLLOWING_MAX_RESULT_SIZE" then some Src.maxResultSize
  else if f = "FOLLOWING_ADS_TOP_K" then some Src.adsTopK
  else if f = "post_candidate_to_scored_post" then some post
  else if f = "get_screen_names" then some Src.screenNames
  else if f = "is_ads_only_timeline" then some Src.isAdsOnly else none

/-- Calls that reach parsed functions, `n` levels deep. -/
def level (post : Rs) : Nat → Fns X
  | 0 => fun _ _ => none
  | n+1 => fun f as => (named post f).bind fun t => (fnRun F (level post n) t as).bind fun r => if r.2 = [] then some r.1 else none

/-! ## Statements -/

variable {K : Type}

/-- The address of a `OnceLock`. -/
def asCell : V X → Option Nat
  | .con n (.nat a) => if n = "OnceLock" then some a else none
  | _ => none

/-- `OnceLock::set` on the cell `a`. Whether the cell was empty is known from the calls before. The text drops the result. -/
abbrev setCall (a : Nat) (v : V X) : Call X := ⟨.con "OnceLock" (.nat a), "set", [v]⟩

/-- A statement: a call that is awaited, a write to a cell whose result is dropped, or one without calls. -/
inductive Stmt
  | await (p r : Rs) (m : String) (as : Rs)
  | set (r a : Rs)
  | plain

def kindOf : Rs → Stmt
  | .letS p _ (.field (.mcall r m .nil as) f) .nil => if f = "await" then .await p r m as else .plain
  | .letS .wild _ (.mcall r m .nil (.cons a .nil)) .nil => if m = "set" then .set r a else .plain
  | _ => .plain

/-- The statements of a body. `ask` answers a call that is awaited. -/
def exec (fns : Fns X) (ask : Call X → M (Event X K) Empty (V X)) : Rs → Env X → M (Event X K) Empty (V X)
  | .cons s rest, env => match kindOf s with
    | .await p r m as => do
      let (who, env) ← orStuck (ev F fns r env)
      let (vs, env) ← orStuck (evs F fns as env)
      let v ← ask ⟨who, m, vs⟩
      let b ← orStuck (matchPat p v .none)
      exec fns ask rest (b ++ env)
    | .set r a => do
      let (cell, env) ← orStuck (ev F fns r env)
      let (v, env) ← orStuck (ev F fns a env)
      let a ← orStuck (asCell cell)
      record (.call (setCall a v)) (exec fns ask rest env)
    | .plain => do
      let (v, env) ← orStuck (ev F fns s env)
      if rest = .nil then pure v else exec fns ask rest env
  | _, _ => stuck

/-- Call a method with effects. Its body must not leave early, and none here does. -/
def runText (post : Rs) (ask : Call X → M (Event X K) Empty (V X)) (f : Rs) (as : List (V X)) : M (Event X K) Empty (V X) :=
  match f with
  | .fn _ ps _ (.blk ss) => match params ps as with
    | some env => exec F (level F post 3) ask ss env
    | none => stuck
  | _ => stuck

end FollowingProof
