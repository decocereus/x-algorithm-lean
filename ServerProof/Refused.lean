import ServerProof.Example

/-!
Rust next to what the parser and the evaluator know, which they must not take for something else. The parser refuses it,
or a run of it is `stuck`. No theorem about a finished run then speaks of it.
-/
namespace ServerProof.Refused
open Bridge (Rs)
open Example (got services)

/-- **The parser.** `async move`, a struct pattern with `..`, other macros, an attribute inside a function, and text after
the item have no tree. The text beside each of the first three has one. -/
theorem parser_refuses :
    (parseItem "fn f() { let x = async { 1 }; }").isSome = true ∧
    parseItem "fn f() { let x = async move { 1 }; }" = none ∧
    (parseItem "fn f() { match x { S { a: b } => 1, _ => 2 } }").isSome = true ∧
    parseItem "fn f() { match x { S { a: b, .. } => 1, _ => 2 } }" = none ∧
    (parseItem "fn f() { tokio::join!(a, b) }").isSome = true ∧
    parseItem "fn f() { tokio::try_join!(a, b) }" = none ∧
    parseItem "fn f() { tokio::select!(a, b) }" = none ∧
    parseItem "fn f() { #[cfg(test)] return 1; }" = none ∧
    parseItem "fn f() { 1 } fn g() { 2 }" = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- The tree of an `async fn` says so in its return type. That of the `fn` does not. -/
theorem async_marked :
    let returns := fun s => (parseItem s).map fun | .fn _ _ t _ => t | t => t
    returns "async fn f() -> u64 { 1 }" = some (.ty "async" (.cons (.ty "u64" .nil) .nil)) ∧
    returns "fn f() -> u64 { 1 }" = some (.ty "u64" .nil) := by
  constructor <;> rfl

/-- Run a text without arguments. -/
def outcome (s : String) : Option Example.Got := (parseItem s).map fun f => (got (run ((services {}).world 2) f [] [])).1

/-- **The evaluator.** A `join!` of three, of a value that is no future, a function without a meaning, an unknown name, a
local that hides a macro and a sum of unlike values are `stuck`. -/
theorem evaluator_refuses :
    outcome "fn f() { tokio::join!(async { 1 }, async { 2 }) }" = some .value ∧
    outcome "fn f() { tokio::join!(async { 1 }, async { 2 }, async { 3 }) }" = some .stuck ∧
    outcome "fn f() { tokio::join!(1, async { 2 }) }" = some .stuck ∧
    outcome "fn f() { invented(1) }" = some .stuck ∧
    outcome "fn f() { missing }" = some .stuck ∧
    outcome "fn f() { let mut n = 0; n += true; n }" = some .stuck := by decide +kernel

/-! ## Patterns -/

/-- Run a function of one argument, in a world that answers nothing. The answer is the name or number that it returns. -/
def answer (s : String) (v : V Unit) : Option String := (parseItem s).bind fun f =>
  match run (E := Unit) ⟨fun _ => stuck, fun _ => none, fun _ _ _ => none, fun _ _ _ => none, fun _ => none, fun _ => none⟩ f [v] [] with
  | .ok (.tag t, _) _ => some t
  | .ok (.nat n, _) _ => some (toString n)
  | .stuck => some "stuck"
  | _ => some "other"

/-- `TimelineType::for_request` in `home-mixer/clients/served_history_client.rs`, byte for byte. -/
def forRequest : String := "    pub fn for_request(request_type: RequestType) -> Self {
        match request_type {
            RequestType::RankedFollowing => TimelineType::RankedFollowing,
            RequestType::Following => TimelineType::HomeLatest,
            _ => TimelineType::Home,
        }
    }"

/-- **Variants of an enum are told apart**, here by a `match` of the release. Before 2026-12-23 the evaluator took every
variant for a mismatch, and this function gave `Home` for all five. -/
theorem for_request (t : ForYou.Entry.RequestType) : answer forRequest (enc t) = some (match t with
    | .rankedFollowing => "TimelineType::RankedFollowing"
    | .following => "TimelineType::HomeLatest"
    | .forYou | .scoredPosts | .phoenixScores => "TimelineType::Home") := by cases t <;> decide +kernel

/-- A copy without the second arm, which is not X's code. `Following` then shares the history of For You. -/
theorem for_request_edited :
    let text := "    pub fn for_request(request_type: RequestType) -> Self {
        match request_type {
            RequestType::RankedFollowing => TimelineType::RankedFollowing,
            _ => TimelineType::Home,
        }
    }"
    answer text (.tag "RequestType::Following") = some "TimelineType::Home" ∧
    answer text (.tag "RequestType::RankedFollowing") = some "TimelineType::RankedFollowing" := by decide +kernel

/-- A name is not another variant than itself. -/
theorem apart_ne {p q : String} (h : apart p q = true) : p ≠ q := by
  rintro rfl
  unfold apart at h
  split at h <;> simp_all

set_option maxHeartbeats 1000000 in
private theorem sound {X : Type} (p : Rs) :
    (∀ (v : V X) a, a ≠ some .fails → (matchPat p v (some .fails)).isSome → matchPat p v a = none) ∧
    (∀ vs : List (V X), (matchPat.matchAll p vs (some .fails)).isSome → matchPat.matchAll p vs none = none) ∧
    (∀ (vs : List (String × V X)) n, (matchPat.matchFields p vs n (some .fails)).isSome → matchPat.matchFields p vs n none = none) ∧
    (∀ q, (p = .cons q .nil ∨ ∃ f, p = .init f q) →
      ∀ (v : V X) a, a ≠ some .fails → (matchPat q v (some .fails)).isSome → matchPat q v a = none) := by
  have deep : ∀ a s, a ≠ some PatAsk.fails → deeper a s ≠ some .fails := by
    intro a s ha
    rcases a with _ | ⟨_, _⟩ | _ <;> simp_all [deeper]
  have same : ∀ s, deeper (some .fails) s = some .fails := fun _ => rfl
  induction p with
  | cons p r hp hr =>
    refine ⟨by intro v a _ h; simp [matchPat] at h, ?_, ?_, ?_⟩
    · intro vs h
      cases vs with
      | nil => simp [matchPat.matchAll] at h
      | cons v vs =>
        simp only [matchPat.matchAll] at h ⊢
        cases e : matchPat p v (some .fails) with
        | some b => rw [hp.1 v none (by simp) (by simp [e])]
        | none => rw [e] at h; rw [hr.2.1 vs h]; cases matchPat p v none <;> rfl
    · intro vs n h
      cases p with
      | init f p =>
        cases n with
        | zero => simp [matchPat.matchFields] at h
        | succ n =>
          simp only [matchPat.matchFields] at h ⊢
          cases l : lookup f vs with
          | none => rfl
          | some v =>
            simp only [l] at h ⊢
            cases e : matchPat p v (some .fails) with
            | some b => rw [hp.2.2.2 p (.inr ⟨f, rfl⟩) v none (by simp) (by simp [e])]
            | none => rw [e] at h; rw [hr.2.2.1 vs n h]; cases matchPat p v none <;> rfl
      | _ => simp [matchPat.matchFields] at h
    · rintro q (h | ⟨f, h⟩)
      · cases h; exact hp.1
      · cases h
  | call f as _ has =>
    refine ⟨?_, by intro vs h; cases vs <;> simp [matchPat.matchAll] at h, by intro vs n h; simp [matchPat.matchFields] at h, by simp⟩
    intro v a ha h
    cases f with
    | path c =>
      by_cases one : ∃ p, as = .cons p .nil
      · obtain ⟨p, rfl⟩ := one
        have hp := has.2.2.2 p (.inl rfl)
        unfold matchPat at h ⊢
        cases e : payload c v with
        | some w => simp only [e, same] at h ⊢; exact hp w _ (deep a _ ha) h
        | none => simp only [e] at h ⊢; cases v <;> rcases a with _ | ⟨_, _⟩ | _ <;> simp_all
      · unfold matchPat at h ⊢
        split at h <;> simp_all <;> rcases a with _ | ⟨_, _⟩ | _ <;> simp_all
    | _ => simp [matchPat] at h
  | alt p q hp hq =>
    refine ⟨?_, by intro vs h; cases vs <;> simp [matchPat.matchAll] at h, by intro vs n h; simp [matchPat.matchFields] at h, by simp⟩
    intro v a ha h
    simp only [matchPat] at h
    cases e : matchPat p v (some .fails) with
    | none => simp [e] at h
    | some b => cases g : matchPat q v (some .fails) with
      | none => simp [e, g] at h
      | some c =>
        have l := hp.1 v a ha (by simp [e])
        have r := hq.1 v a ha (by simp [g])
        rcases a with _ | ⟨_, _⟩ | _ <;> simp_all [matchPat]
  | tup ps hp =>
    refine ⟨?_, by intro vs h; cases vs <;> simp [matchPat.matchAll] at h, by intro vs n h; simp [matchPat.matchFields] at h, by simp⟩
    intro v a ha h
    cases v with
    | tup vs =>
      simp only [matchPat] at h
      split at h
      · rcases a with _ | ⟨_, _⟩ | _
        · simp only [matchPat]; exact hp.2.1 vs h
        · simp only [matchPat]
        · exact absurd rfl ha
      · cases h
    | unit => cases ps <;> simp [matchPat] at h
    | _ => simp [matchPat] at h
  | struct n fs base hf =>
    refine ⟨?_, by intro vs h; cases vs <;> simp [matchPat.matchAll] at h, by intro vs n h; simp [matchPat.matchFields] at h, by simp⟩
    intro v a ha h
    cases base with
    | nil => cases v with
      | struct m vs =>
        simp only [matchPat] at h ⊢
        by_cases e : n = m
        · simp only [e, ite_true] at h ⊢
          split at h
          · rcases a with _ | ⟨_, _⟩ | _
            · exact hf.2.2.1 vs _ h
            · rfl
            · exact absurd rfl ha
          · cases h
        · simp only [e, ite_false]
      | tag | con =>
        rcases a with _ | ⟨_, _⟩ | _
        · simp [matchPat]
        · simp [matchPat]
        · exact absurd rfl ha
      | _ => simp [matchPat] at h
    | _ => simp [matchPat] at h
  | path p =>
    refine ⟨?_, by intro vs h; cases vs <;> simp [matchPat.matchAll] at h, by intro vs n h; simp [matchPat.matchFields] at h, by simp⟩
    intro v a ha h
    cases v <;> rcases a with _ | ⟨_, _⟩ | _ <;> simp_all [matchPat] <;> exact apart_ne h
  | init f p hp =>
    refine ⟨by intro v a _ h; simp [matchPat] at h, by intro vs h; cases vs <;> simp [matchPat.matchAll] at h,
      by intro vs n h; simp [matchPat.matchFields] at h, ?_⟩
    rintro q (h | ⟨f, h⟩)
    · cases h
    · cases h; exact hp.1
  | nil =>
    refine ⟨by intro v a _ h; simp [matchPat] at h, by intro vs h; cases vs <;> simp [matchPat.matchAll] at h,
      by intro vs n h; cases n <;> simp [matchPat.matchFields] at h, by simp⟩
  | _ =>
    refine ⟨?_, by intro vs h; cases vs <;> simp [matchPat.matchAll] at h, by intro vs n h; simp [matchPat.matchFields] at h, by simp⟩
    intro v a ha h
    first
      | (simp [matchPat] at h; done)
      | (cases v <;> first
          | (simp [matchPat] at h; done)
          | (rcases a with _ | ⟨_, _⟩ | _ <;> simp_all [matchPat]))

/-- **An arm is left out only if the value certainly fails its pattern.** Whatever `.fails` confirms does not match, as a
value or in place. -/
theorem fails_sound {X : Type} {p : Rs} {v : V X} (no : (matchPat p v (some .fails)).isSome) {a : Option PatAsk} (ask : a ≠ some .fails) :
    matchPat p v a = none := (sound p).1 v a ask no

/-- If a pattern neither matches nor certainly fails, a `match` is `stuck`. It does not reach the next arm. -/
theorem arm_unread {X E : Type} (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) (v : V X) (p b r : Rs) (env : Env X)
    (none_ : matchPat p v none = none) (unread : matchPat p v (some .fails) = none) :
    arms G deep v (.cons (.arm p .nil b) r) env = stuck := by
  simp only [arms, none_, unread, orStuck]; rfl

/-- The same for `if let`. It does not reach `else`. -/
theorem if_let_unread {X E : Type} (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) (v : V X) (x : String) (p t f : Rs)
    (env : Env X) (is : lookup x env = some v) (none_ : matchPat p v none = none) (unread : matchPat p v (some .fails) = none) :
    eval G deep (.ite (.letc p (.var x)) t f) env = stuck := by
  simp only [eval, is, orStuck, pure_bind, none_, unread]; rfl

/-- What the patterns that have a meaning give, in the order of the values. Compiled Rust gives the same in
`checks/ServerPath.py`. -/
theorem patterns_read :
    let one := fun (s : String) vs => vs.map fun v => answer s v
    -- A literal, also below a constructor and as one of several.
    one "fn f(x: bool) -> u8 { match x { true => 1, _ => 2 } }" [.bool true, .bool false] = [some "1", some "2"] ∧
    one "fn f(x: u8) -> u8 { match x { 3 | 4 => 1, _ => 2 } }" [.nat 3, .nat 4, .nat 5] = [some "1", some "1", some "2"] ∧
    one "fn f(x: i64) -> u8 { match x { 3 => 1, _ => 2 } }" [.int 3, .int (-3)] = [some "1", some "2"] ∧
    one "fn f(x: &str) -> u8 { match x { \"a\" => 1, _ => 2 } }" [.str "a", .str "b"] = [some "1", some "2"] ∧
    -- A variant below `Some`, with data, in a pair and after `|`.
    one "fn f(x: Option<Kind>) -> u8 { match x { Some(Kind::Ab) => 1, None => 3, _ => 2 } }"
      [.some (.tag "Kind::Ab"), .some (.tag "Kind::Cd"), .none] = [some "1", some "2", some "3"] ∧
    one "fn f(x: Kind) -> u8 { match x { Kind::Ef(3) => 1, Kind::Ef(n) => n, Kind::Ab => 7, _ => 2 } }"
      [.con "Kind::Ef" (.nat 3), .con "Kind::Ef" (.nat 5), .tag "Kind::Ab", .tag "Kind::Cd"] = [some "1", some "5", some "7", some "2"] ∧
    one "fn f(x: (Kind, bool)) -> u8 { match x { (Kind::Ab, true) => 1, (_, false) => 3, _ => 2 } }"
      [.tup [.tag "Kind::Ab", .bool true], .tup [.tag "Kind::Ab", .bool false], .tup [.tag "Kind::Cd", .bool true]] =
      [some "1", some "3", some "2"] ∧
    one "fn f(x: Kind) -> u8 { if let Kind::Ab | Kind::Cd = x { 1 } else { 2 } }"
      [.tag "Kind::Ab", .tag "Kind::Cd", .con "Kind::Ef" (.nat 1)] = [some "1", some "1", some "2"] ∧
    one "fn f(x: Result<Kind, u8>) -> u8 { match x { Ok(Kind::Ab) => 1, Err(n) => n, Ok(_) => 2 } }"
      [.ok (.tag "Kind::Ab"), .ok (.tag "Kind::Cd"), .err (.nat 9)] = [some "1", some "2", some "9"] ∧
    one "fn f(x: Point) -> u8 { match x { Point { a: 1, b } => b, Point { a, b: _ } => a } }"
      [.struct "Point" [("a", .nat 1), ("b", .nat 8)], .struct "Point" [("a", .nat 6), ("b", .nat 8)]] = [some "8", some "6"] ∧
    -- A variant with a small letter is no variable.
    one "fn f(x: Kind) -> u8 { match x { Kind::low => 1, Kind::with(n) => n, _ => 2 } }"
      [.tag "Kind::low", .con "Kind::with" (.nat 4), .tag "Kind::Ab"] = [some "1", some "4", some "2"] := by decide +kernel

/-- **Patterns that this file cannot compare with the value are `stuck`**, although a later arm would match: a constant,
an imported variant, `Self` beside the full name, a slice, a value that only other code can read, and each of them
below a constructor, in a pair or before `|`. -/
theorem patterns_refused :
    let one := fun s v => answer ("fn f(x: T) -> u8 { match x { " ++ s ++ " => 1, _ => 2 } }") v
    one "LIMIT" (.nat 3) = some "stuck" ∧
    one "params::LIMIT" (.nat 3) = some "stuck" ∧
    one "Kind::FIRST" (.tag "Kind::DEFAULT") = some "stuck" ∧
    one "Following" (.tag "RequestType::Following") = some "stuck" ∧
    one "Self::Following" (.tag "RequestType::Following") = some "stuck" ∧
    one "Alias::Following" (.tag "RequestType::Following") = some "stuck" ∧
    one "[a, b]" (.list [.nat 1, .nat 2]) = some "stuck" ∧
    one "Some(y)" (.ext ()) = some "stuck" ∧
    one "Kind::Ef(a, b)" (.con "Kind::Ef" (.nat 1)) = some "stuck" ∧
    one "Some(LIMIT)" (.some (.nat 3)) = some "stuck" ∧
    one "Some(LIMIT)" .none = some "2" ∧
    one "(true, LIMIT)" (.tup [.bool true, .nat 3]) = some "stuck" ∧
    one "(true, LIMIT)" (.tup [.bool false, .nat 3]) = some "2" ∧
    one "LIMIT | 3" (.nat 3) = some "stuck" ∧
    one "3 | LIMIT" (.nat 3) = some "1" ∧
    answer "fn f(x: T) -> u8 { if let LIMIT = x { 1 } else { 2 } }" (.nat 3) = some "stuck" ∧
    -- These have no tree.
    parseItem "fn f(x: T) -> u8 { match x { 1..=5 => 1, _ => 2 } }" = none ∧
    parseItem "fn f(x: T) -> u8 { match x { y @ 5 => 1, _ => 2 } }" = none := by decide +kernel

end ServerProof.Refused
