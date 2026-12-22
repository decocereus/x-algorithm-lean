import Bridge.Syntax

/-!
Which Home Mixer components run at the published parameter defaults.

Every wired component has an `enable` method. This file holds the exact upstream text
of those methods, of the helpers they call and of the `param!` declarations they read.
The Lean kernel parses that text. `wiring_holds` then gives each component one of three states:

* `on`       `enable` returns `true` whatever the unread conditions evaluate to,
* `off`      `enable` returns `false` whatever they evaluate to,
* `request`  the defaults do not decide it. Some values give `true` and some give `false`.

`eval` is a small reading of Rust Booleans. It follows `&&`, `||`, `!`, `if`, `let`,
`return`, calls to embedded helpers and parameter reads. Anything else, such as a query
field, a decider or `is_prod()`, takes its value from an oracle `ρ`. The oracle is
asked separately at each place in the program, so `on` and `off` make no assumption
about requests, hydrated data or the environment.

What this does not show is listed in `Inventory/claims/Activation.json`.
-/
namespace Activation
open Bridge (Rs)

/-! ## Values and outcomes -/

inductive V
  | query
  /-- `query.params` -/
  | params
  | lit (r : Rs)
  | other
  deriving DecidableEq

abbrev V.ofBool (b : Bool) : V := .lit (.bool b)
/-- An empty vector or iterator. -/
abbrev V.empty : V := .lit (.arr .nil)
def V.truth (v : V) : Bool := v = .ofBool true

inductive O
  | val (v : V)
  /-- `return` -/
  | ret (v : V)
  /-- The text leaves the fragment described here. -/
  | stuck

def O.bind : O → (V → O) → O
  | .val v, f => f v
  | .ret v, _ => .ret v
  | .stuck, _ => .stuck

/-- The result of a finished function body. -/
def O.finish : O → O
  | .ret v => .val v
  | o => o

/-! ## Reading syntax -/

/-- `e` could leave the enclosing function, or a loop, from inside. -/
def escapes : Rs → Bool
  | .ret _ | .tryE _ | .brk | .cont => true
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .clos a b
  | .cast a b | .letc a b | .mtch a b | .assign a b | .opAssign _ a b | .struct _ a b
  | .range a b | .rep a b | .alt a b => escapes a || escapes b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .blk a
  | .semi a | .init _ a | .tup a | .arr a => escapes a
  | .mcall a _ b d | .ite a b d | .arm a b d | .forE a b d => escapes a || escapes b || escapes d
  | .letS a b d e => escapes a || escapes b || escapes d || escapes e
  | _ => false

inductive View
  | known (v : V)
  | var (x : String)
  | and (a b : Rs)
  | or (a b : Rs)
  | not (a : Rs)
  | ite (c t e : Rs)
  | same (a : Rs)
  | ret (a : Rs)
  | letS (x : String) (a rest : Rs)
  | seq (a rest : Rs)
  /-- `x.m();`, which may change `x`. -/
  | touch (x m : String) (rest : Rs)
  /-- `f a`, where `f` may leave the value open. -/
  | via (f : V → Option V) (a : Rs)
  | filter (a : Rs) (x : String) (body : Rs)
  | call (f : String) (arg : Rs)
  | method (a : Rs) (m : String)
  | free
  | stuck

def onEmpty (r : V) (v : V) : Option V := if v = .empty then some r else none

def isEmptyV : V → Option V
  | .lit (.arr .nil) => some (.ofBool true)
  | .lit (.arr (.cons _ _)) => some (.ofBool false)
  | .lit (.str s) => some (.ofBool (s = ""))
  | _ => none

def positiveV : V → Option V
  | .lit (.int n _) => some (.ofBool (0 < n))
  | .lit (.flt m _) => some (.ofBool (0 < m))
  | _ => none

/-- Iterator steps that give nothing from nothing. -/
def keepsEmpty : List String :=
  ["iter", "into_iter", "filter_map", "flat_map", "map", "collect"]

def lastArg : Rs → Option Rs
  | .cons a .nil => some a
  | .cons _ r => lastArg r
  | _ => none

/-- `defaults` maps a parameter to its published default. -/
def view (defaults : String → Option V) : Rs → View
  | .bool b => .known (.ofBool b)
  | .var x => .var x
  | .and a b => .and a b
  | .or a b => .or a b
  | .not a => .not a
  | .ite c t e => .ite c t e
  | .addr a => .same a
  | .blk ss => .same ss
  | .ret a => .ret a
  | .semi (.ret a) => .ret a
  | .cons a .nil => .same a
  | .cons (.letS (.var x) _ a .nil) rest => .letS x a rest
  | .cons (.letS (.bindMut x) _ a .nil) rest => .letS x a rest
  | .cons (.semi (.mcall (.var x) m .nil .nil)) rest => .touch x m rest
  | .cons (.ite c t e) rest => .seq (.ite c t e) rest
  | .field a "params" => .via (fun v => if v = .query then some .params else none) a
  | .bin ">" a (.int 0 _) => .via positiveV a
  | .mcall a m .nil .nil =>
    if m = "is_empty" then .via isEmptyV a
    else if keepsEmpty.contains m then .via (onEmpty .empty) a
    else .method a m
  | .mcall a "get" .nil (.cons (.path p) .nil) =>
    .via (fun v => if v = .params then defaults p else none) a
  | .mcall a "filter" .nil (.cons (.clos (.cons (.var x) .nil) b) .nil) => .filter a x b
  | .mcall a m .nil (.cons b .nil) =>
    if escapes b then .stuck
    else if m = "contains" ∨ m = "any" then .via (onEmpty (.ofBool false)) a
    else if keepsEmpty.contains m then .via (onEmpty .empty) a
    else if escapes a then .stuck else .free
  | .call (.var f) args =>
    if escapes args then .stuck
    else match lastArg args with
      | some a => .call f a
      | none => .free
  | e => if escapes e then .stuck else .free

/-- What a program refers to. -/
structure Ctx where
  defaults : String → Option V
  /-- File, name as written at the call, then the file and body of the helper. -/
  helper : String → String → Option (String × Rs)
  /-- Methods of the query. -/
  method : String → Option Rs
  /-- Calls taken to return an empty collection. Only `frames_off` uses this. -/
  given : String → Bool

/-- Statements `x.m();` that leave an empty vector empty. -/
def keepsInPlace (m : String) : Bool := m = "sort_unstable" || m = "dedup"

/-! ## Meaning -/

abbrev Env := List (String × V)

def find (x : String) : Env → Option V
  | [] => none
  | (y, v) :: s => if y = x then some v else find x s

/-- `e` evaluated in file `φ` at place `π`. The first argument bounds nesting. -/
def eval (C : Ctx) (ρ : List Nat → V) : Nat → String → List Nat → Env → Rs → O
  | 0, _, _, _, _ => .stuck
  | n+1, φ, π, σ, e =>
    match view C.defaults e with
    | .known v => .val v
    | .var x => .val ((find x σ).getD (ρ π))
    | .and a b => (eval C ρ n φ (0 :: π) σ a).bind fun v =>
        if v.truth then eval C ρ n φ (1 :: π) σ b else .val (.ofBool false)
    | .or a b => (eval C ρ n φ (0 :: π) σ a).bind fun v =>
        if v.truth then .val (.ofBool true) else eval C ρ n φ (1 :: π) σ b
    | .not a => (eval C ρ n φ (0 :: π) σ a).bind fun v => .val (.ofBool !v.truth)
    | .ite c t f => (eval C ρ n φ (0 :: π) σ c).bind fun v =>
        if v.truth then eval C ρ n φ (1 :: π) σ t else eval C ρ n φ (2 :: π) σ f
    | .same a => eval C ρ n φ (0 :: π) σ a
    | .ret a => (eval C ρ n φ (0 :: π) σ a).bind .ret
    | .letS x a r => (eval C ρ n φ (0 :: π) σ a).bind fun v => eval C ρ n φ (1 :: π) ((x, v) :: σ) r
    | .seq a r => (eval C ρ n φ (0 :: π) σ a).bind fun _ => eval C ρ n φ (1 :: π) σ r
    | .touch x m r =>
        eval C ρ n φ (1 :: π)
          ((x, if keepsInPlace m = true ∧ find x σ = some .empty then .empty else ρ π) :: σ) r
    | .via f a => (eval C ρ n φ (0 :: π) σ a).bind fun v => .val ((f v).getD (ρ π))
    | .filter a x b => (eval C ρ n φ (0 :: π) σ a).bind fun v =>
        if v = .empty then .val .empty else
          -- One representative element, with an arbitrary value.
          (eval C ρ n φ (1 :: π) ((x, ρ (2 :: π)) :: σ) b).bind fun k =>
            if k.truth then .val (ρ π) else .val .empty
    | .call f a => (eval C ρ n φ (0 :: π) σ a).bind fun v =>
        if C.given f then .val .empty
        else match C.helper φ f with
          | none => .val (ρ π)
          | some (ψ, b) => if v = .query then (eval C ρ n ψ (1 :: π) [("query", .query)] b).finish
                           else .val (ρ π)
    | .method a m => (eval C ρ n φ (0 :: π) σ a).bind fun v =>
        match C.method m with
          | none => .val (ρ π)
          | some b => if v = .query then (eval C ρ n "query" (1 :: π) [("self", .query)] b).finish
                      else .val (ρ π)
    | .free => .val (ρ π)
    | .stuck => .stuck

/-! ## The same reading without an oracle -/

/-- A set of values: none, one or all. -/
inductive Abs
  | bot
  | one (v : V)
  | top
  deriving DecidableEq

def Abs.has : Abs → V → Prop
  | .bot, _ => False
  | .one w, v => v = w
  | .top, _ => True

def Abs.join : Abs → Abs → Abs
  | .bot, b => b
  | a, .bot => a
  | .one v, .one w => if v = w then .one v else .top
  | _, _ => .top

structure AO where
  val : Abs
  ret : Abs
  stuck : Bool
  deriving DecidableEq

def AO.has (a : AO) : O → Prop
  | .val v => a.val.has v
  | .ret v => a.ret.has v
  | .stuck => a.stuck = true

abbrev AO.pure (a : Abs) : AO := ⟨a, .bot, false⟩
def AO.join (a b : AO) : AO := ⟨a.val.join b.val, a.ret.join b.ret, a.stuck || b.stuck⟩
def AO.bind (a : AO) (f : Abs → AO) : AO :=
  match a.val with
  | .bot => ⟨.bot, a.ret, a.stuck⟩
  | x => ⟨(f x).val, a.ret.join (f x).ret, a.stuck || (f x).stuck⟩
def AO.finish (a : AO) : AO := ⟨a.val.join a.ret, .bot, a.stuck⟩

/-- Follow the branches that `p` allows. -/
def Abs.branch (a : Abs) (p : V → Bool) (x y : AO) : AO :=
  match a with
  | .bot => ⟨.bot, .bot, false⟩
  | .one v => if p v then x else y
  | .top => x.join y

def Abs.via (f : V → Option V) : Abs → Abs
  | .bot => .bot
  | .one v => match f v with | some w => .one w | none => .top
  | .top => .top

abbrev AEnv := List (String × Abs)

def findA (x : String) : AEnv → Abs
  | [] => .top
  | (y, v) :: s => if y = x then v else findA x s

def poss (C : Ctx) : Nat → String → AEnv → Rs → AO
  | 0, _, _, _ => ⟨.bot, .bot, true⟩
  | n+1, φ, σ, e =>
    match view C.defaults e with
    | .known v => .pure (.one v)
    | .var x => .pure (findA x σ)
    | .and a b => (poss C n φ σ a).bind fun v =>
        v.branch V.truth (poss C n φ σ b) (.pure (.one (.ofBool false)))
    | .or a b => (poss C n φ σ a).bind fun v =>
        v.branch V.truth (.pure (.one (.ofBool true))) (poss C n φ σ b)
    | .not a => (poss C n φ σ a).bind fun v =>
        v.branch V.truth (.pure (.one (.ofBool false))) (.pure (.one (.ofBool true)))
    | .ite c t f => (poss C n φ σ c).bind fun v => v.branch V.truth (poss C n φ σ t) (poss C n φ σ f)
    | .same a => poss C n φ σ a
    | .ret a => (poss C n φ σ a).bind fun v => ⟨.bot, v, false⟩
    | .letS x a r => (poss C n φ σ a).bind fun v => poss C n φ ((x, v) :: σ) r
    | .seq a r => (poss C n φ σ a).bind fun _ => poss C n φ σ r
    | .touch x m r =>
        poss C n φ ((x, if keepsInPlace m = true ∧ findA x σ = .one .empty then .one .empty else .top) :: σ) r
    | .via f a => (poss C n φ σ a).bind fun v => .pure (v.via f)
    | .filter a x b => (poss C n φ σ a).bind fun v =>
        v.branch (· = .empty) (.pure (.one .empty))
          ((poss C n φ ((x, .top) :: σ) b).bind fun k =>
            k.branch V.truth (.pure .top) (.pure (.one .empty)))
    | .call f a => (poss C n φ σ a).bind fun v =>
        if C.given f then .pure (.one .empty)
        else match C.helper φ f with
          | none => .pure .top
          | some (ψ, b) =>
            v.branch (· = .query) (poss C n ψ [("query", .one .query)] b).finish (.pure .top)
    | .method a m => (poss C n φ σ a).bind fun v =>
        match C.method m with
          | none => .pure .top
          | some b => v.branch (· = .query) (poss C n "query" [("self", .one .query)] b).finish (.pure .top)
    | .free => .pure .top
    | .stuck => ⟨.bot, .bot, true⟩

/-! ## Soundness -/

theorem Abs.join_left {a b : Abs} {v : V} (h : a.has v) : (a.join b).has v := by
  cases a <;> cases b <;>
    first | exact h.elim | exact h | trivial | (simp only [join]; split <;> first | exact h | trivial)

theorem Abs.join_right {a b : Abs} {v : V} (h : b.has v) : (a.join b).has v := by
  cases a <;> cases b <;>
    first
    | exact h.elim | exact h | trivial
    | (simp only [join]; split
       · rename_i e; exact e ▸ h
       · trivial)

theorem AO.join_left {a b : AO} {o : O} (h : a.has o) : (a.join b).has o := by
  cases o <;> simp_all [join, has, Abs.join_left]

theorem AO.join_right {a b : AO} {o : O} (h : b.has o) : (a.join b).has o := by
  cases o <;> simp_all [join, has, Abs.join_right]

theorem AO.bind_has {a : AO} {o : O} {f : Abs → AO} {g : V → O} (h : a.has o)
    (hf : ∀ v, a.val.has v → (f a.val).has (g v)) : (a.bind f).has (o.bind g) := by
  obtain ⟨x, r, s⟩ := a
  cases o with
  | val v =>
    have hv := hf v h
    simp only [has] at h
    simp only [O.bind]
    cases x with
    | bot => exact h.elim
    | _ =>
      cases hg : g v <;> simp_all [bind, has]
      exact Abs.join_right hv
  | ret v =>
    simp only [has] at h
    cases x <;> simp [O.bind, bind, has, h, Abs.join_left]
  | stuck =>
    simp only [has] at h
    cases x <;> simp [O.bind, bind, has, h]

theorem AO.finish_has {a : AO} {o : O} (h : a.has o) : a.finish.has o.finish := by
  cases o <;> simp_all [finish, O.finish, has, Abs.join_left, Abs.join_right]

theorem Abs.branch_has {a : Abs} {v : V} {p : V → Bool} {x y : AO} {s t : O} (h : a.has v)
    (hx : p v = true → x.has s) (hy : p v = false → y.has t) :
    (a.branch p x y).has (if p v then s else t) := by
  cases a with
  | bot => exact h.elim
  | one w => cases h; cases hp : p v <;> simp_all [branch]
  | top =>
    cases hp : p v
    · simpa [branch] using AO.join_right (hy hp)
    · simpa [branch] using AO.join_left (hx hp)

theorem Abs.via_has {a : Abs} {v d : V} {f : V → Option V} (h : a.has v) :
    (a.via f).has ((f v).getD d) := by
  cases a with
  | bot => exact h.elim
  | one w => cases h; cases hf : f v <;> simp [via, hf, has]
  | top => trivial

/-- The abstract environment covers the concrete one. -/
def Covers : AEnv → Env → Prop
  | [], [] => True
  | (x, a) :: s, (y, v) :: t => x = y ∧ a.has v ∧ Covers s t
  | _, _ => False

theorem Covers.find {s : AEnv} {t : Env} (h : Covers s t) (x : String) (d : V) :
    (findA x s).has ((find x t).getD d) := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [Covers, findA, Abs.has]
  | cons p s ih =>
    match t, h with
    | (y, v) :: t, ⟨hy, hv, hs⟩ =>
      simp only [findA, Activation.find, hy]
      split
      · simpa using hv
      · exact ih hs

theorem Covers.find_empty {s : AEnv} {t : Env} (h : Covers s t) {x : String}
    (hx : findA x s = .one .empty) : Activation.find x t = some .empty := by
  induction s generalizing t with
  | nil => simp [findA] at hx
  | cons p s ih =>
    match t, h with
    | (y, v) :: t, ⟨hy, hv, hs⟩ =>
      simp only [findA, Activation.find, hy] at hx ⊢
      split at hx
      · rename_i e; rw [hx] at hv; simp [e, show v = .empty from hv]
      · rename_i e; simpa [e] using ih hs hx

theorem ite_decide {p : Prop} [Decidable p] {α} (x y : α) :
    (if p then x else y) = if decide p = true then x else y := by simp

/-- Whatever the oracle answers, `eval` ends in an outcome that `poss` allows. -/
theorem poss_sound (C : Ctx) (ρ : List Nat → V) : ∀ (n : Nat) (φ : String) (π : List Nat)
    (s : AEnv) (σ : Env) (e : Rs), Covers s σ → (poss C n φ s e).has (eval C ρ n φ π σ e) := by
  intro n
  induction n with
  | zero => intros; simp [poss, eval, AO.has]
  | succ n ih =>
    intro φ π s σ e hs
    simp only [poss, eval]
    cases view C.defaults e with
    | known v => rfl
    | var x => exact hs.find x _
    | and a b =>
      exact AO.bind_has (ih φ _ s σ a hs) fun v hv =>
        Abs.branch_has hv (fun _ => ih φ _ s σ b hs) fun _ => rfl
    | or a b =>
      exact AO.bind_has (ih φ _ s σ a hs) fun v hv =>
        Abs.branch_has hv (fun _ => rfl) fun _ => ih φ _ s σ b hs
    | not a =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      have := Abs.branch_has (p := V.truth) (s := .val (.ofBool false)) (t := .val (.ofBool true))
        (x := .pure (.one (.ofBool false))) (y := .pure (.one (.ofBool true))) hv
        (fun _ => rfl) (fun _ => rfl)
      cases h : v.truth <;> simpa [h] using this
    | ite c t f =>
      exact AO.bind_has (ih φ _ s σ c hs) fun v hv =>
        Abs.branch_has hv (fun _ => ih φ _ s σ t hs) fun _ => ih φ _ s σ f hs
    | same a => exact ih φ _ s σ a hs
    | ret a => exact AO.bind_has (ih φ _ s σ a hs) fun v hv => hv
    | letS x a r =>
      exact AO.bind_has (ih φ _ s σ a hs) fun v hv => ih φ _ _ _ r ⟨rfl, hv, hs⟩
    | seq a r => exact AO.bind_has (ih φ _ s σ a hs) fun v _ => ih φ _ s σ r hs
    | touch x m r =>
      refine ih φ _ _ _ r ⟨rfl, ?_, hs⟩
      by_cases h : keepsInPlace m = true ∧ findA x s = .one .empty
      · have := hs.find_empty h.2
        simp [h, this, Abs.has]
      · rw [ite_eq_right h]; trivial
    | via f a => exact AO.bind_has (ih φ _ s σ a hs) fun v hv => Abs.via_has hv
    | filter a x b =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      rw [ite_decide]
      refine Abs.branch_has (p := fun v => decide (v = .empty)) hv (fun _ => rfl) fun _ => ?_
      exact AO.bind_has (ih φ _ _ _ b ⟨rfl, trivial, hs⟩) fun k hk =>
        Abs.branch_has hk (fun _ => trivial) fun _ => rfl
    | call f a =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      split
      · rfl
      · split
        · trivial
        · rename_i ψ b _
          rw [ite_decide]
          exact Abs.branch_has (p := fun v => decide (v = .query)) hv
            (fun _ => AO.finish_has (ih ψ _ _ _ b ⟨rfl, rfl, trivial⟩)) fun _ => trivial
    | method a m =>
      refine AO.bind_has (ih φ _ s σ a hs) fun v hv => ?_
      split
      · trivial
      · rename_i b _
        rw [ite_decide]
        exact Abs.branch_has (p := fun v => decide (v = .query)) hv
          (fun _ => AO.finish_has (ih "query" _ _ _ b ⟨rfl, rfl, trivial⟩)) fun _ => trivial
    | free => trivial
    | stuck => rfl

/-! ## The published program -/

/-- `at_defaults` in Inventory/pipelines.json, where both kinds of `off` read `off`. -/
inductive State
  | on
  | off
  | request
  /-- `off`, given that the frame catalog returns nothing. -/
  | offWithoutFrames
  deriving DecidableEq

structure Component where
  name : String
  state : State
  /-- The file that defines `enable`. -/
  file : String
  enable : Rs
  /-- Places where the oracle says `true` to turn the component on. -/
  yes : List (List Nat)
  /-- The same, to turn it off. -/
  no : List (List Nat)

-- BEGIN GENERATED by checks/Activation.py --write. Do not edit.
-- Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0).
namespace Src
open Bridge
set_option maxRecDepth 100000

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
rust_item ServedHistoryQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableUrtMigrationComponents)
    }"##

-- home-mixer/query_hydrators/past_request_timestamps_query_hydrator.rs
rust_item PastRequestTimestampsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableUrtMigrationComponents)
    }"##

-- home-mixer/query_hydrators/frame_dismissal_query_hydrator.rs
rust_item FrameDismissalQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !frames::fatigue_keys(query).is_empty()
    }"##

-- home-mixer/frames/catalog.rs
rust_item catalog_fatigue_keys r##"pub fn fatigue_keys(query: &ScoredPostsQuery) -> Vec<&'static str> {
    let mut keys: Vec<&'static str> = candidates_in(TIMELINES, query)
        .filter_map(|frame| frame.fatigue)
        .flat_map(|fatigue| {
            if fatigue.window_ms(query).is_some() {
                vec![fatigue.served_key, fatigue.dismissal_key]
            } else {
                vec![fatigue.dismissal_key]
            }
        })
        .collect();
    keys.sort_unstable();
    keys.dedup();
    keys
}"##

-- home-mixer/frames/catalog.rs
rust_item catalog_should_emit r##"    fn should_emit(self, query: &ScoredPostsQuery) -> bool {
        match self {
            Cadence::FirstResponseOnly => !query.is_bottom_request,
            Cadence::FirstResponseExceptPolling => !query.is_bottom_request && !query.is_polling,
            Cadence::EveryResponse => true,
        }
    }"##

-- home-mixer/frames/catalog.rs
rust_item catalog_matches r##"    fn matches(self, query: &ScoredPostsQuery) -> bool {
        match self {
            Surface::Topic(topic_id) => query.topic_ids.contains(&topic_id),
            Surface::ForYouHome => !query.is_topic_request() && !query.in_network_only,
        }
    }"##

-- home-mixer/query_hydrators/under_the_hood_setting_query_hydrator.rs
rust_item UnderTheHoodSettingQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableUnderTheHood)
            && query.params.get(EnableUnderTheHoodSetting)
            && (may_show_trace_frame(query) || heads_card::eligible(query))
    }"##

-- home-mixer/query_hydrators/under_the_hood_setting_query_hydrator.rs
rust_item under_the_hood_setting_query_hydrator_may_show_trace_frame r##"fn may_show_trace_frame(query: &ScoredPostsQuery) -> bool {
    query.params.get(EnableUnderTheHoodFrame) && under_the_hood::is_viewer_visible_request(query)
}"##

-- home-mixer/util/under_the_hood.rs
rust_item under_the_hood_is_viewer_visible_request r##"pub fn is_viewer_visible_request(query: &ScoredPostsQuery) -> bool {
    !query.is_polling
        && RequestContext::parse(&query.request_context) != RequestContext::BackgroundFetch
}"##

-- home-mixer/util/heads_card.rs
rust_item heads_card_eligible r##"pub fn eligible(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && !query.is_under_the_hood_request
        && query.user_id != 0
        && query.params.get(EnableUnderTheHood)
        && query.params.get(EnableUnderTheHoodFrame)
        && query.params.get(EnablePostHeadsCard)
        && query.params.get(EnableRanking)
}"##

-- home-mixer/query_hydrators/ads_user_state_query_hydrator.rs
rust_item AdsUserStateQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        user_load::is_enabled(query)
    }"##

-- home-mixer/ads/user_load.rs
rust_item user_load_is_enabled r##"pub(crate) fn is_enabled(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && (!query.params.get(AdsUserStateKeepPct).is_empty()
            || !query.params.get(AdsUserStateSpacing).is_empty()
            || !query.params.get(AdsUserStateFirstAdAfterPosts).is_empty())
}"##

-- home-mixer/query_hydrators/video_carousel_tapper_query_hydrator.rs
rust_item VideoCarouselTapperQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_wanted(query)
            && !query.video_carousel_eligible
            && query.params.get(VideoCarouselTapperFatigueMinutes) > 0
    }"##

-- home-mixer/util/video_carousel.rs
rust_item video_carousel_is_wanted r##"pub(crate) fn is_wanted(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && query.params.get(EnableVideoCarousel)
        && !query.video_carousel_hidden
        && !query.is_bottom_request
}"##

-- home-mixer/sources/scored_posts_source.rs
rust_item ScoredPostsSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.is_ads_only_timeline()
    }"##

-- home-mixer/models/query.rs
rust_item query_is_ads_only_timeline r##"    pub fn is_ads_only_timeline(&self) -> bool {
        self.params.get(EnableAdsOnlyTimeline)
            && self
                .params
                .get(AdsOnlyTimelineViewerIds)
                .contains(&self.user_id)
    }"##

-- home-mixer/sources/ads_source.rs
rust_item AdsSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableAdsSource) && !query.is_preview
    }"##

-- home-mixer/sources/who_to_follow_source.rs
rust_item WhoToFollowSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableWhoToFollowModule) && query.who_to_follow_eligible
    }"##

-- home-mixer/sources/prompts_source.rs
rust_item PromptsSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnablePrompts)
    }"##

-- home-mixer/sources/push_to_home_source.rs
rust_item PushToHomeSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.push_to_home_post_id.is_some()
    }"##

-- home-mixer/sources/jetfuel_frame_source.rs
rust_item JetfuelFrameSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        frames::eligible(query).any(via_strato)
    }"##

-- home-mixer/sources/jetfuel_direct_frame_source.rs
rust_item JetfuelDirectFrameSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        frames::eligible(query).any(via_jetfuel)
    }"##

-- home-mixer/sources/feed_survey_source.rs
rust_item FeedSurveySource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableFeedSurvey) && query.feed_survey_eligible
    }"##

-- home-mixer/filters/organic_same_author_ad_filter.rs
rust_item OrganicSameAuthorAdFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableOrganicSameAuthorAdFilter)
    }"##

-- home-mixer/filters/push_to_home_dedup_filter.rs
rust_item PushToHomeDedupFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.push_to_home_post_id.is_some()
    }"##

-- candidate-pipeline/selector.rs
rust_item defaultSelector r##"    fn enable(&self, _query: &Q) -> bool {
        true
    }"##

-- home-mixer/filters/ad_adjacent_served_filter.rs
rust_item AdAdjacentServedFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        if !query.params.get(EnableAdAdjacentServedFilter) {
            return false;
        }
        if query.is_bottom_request {
            return false;
        }
        let ctx = RequestContext::parse(&query.request_context);
        !matches!(
            ctx,
            RequestContext::PullToRefresh
                | RequestContext::Launch
                | RequestContext::Signup
                | RequestContext::ForegroundTruncate
                | RequestContext::Gap
        )
    }"##

-- home-mixer/side_effects/ads_injection_logging_side_effect.rs
rust_item AdsInjectionLoggingSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && query.params.get(EnableAdsInjectionLogging)
    }"##

-- home-mixer/side_effects/funnel_trace_side_effect.rs
rust_item FunnelTraceSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && query.params.get(EnableAdsFunnelTrace)
    }"##

-- home-mixer/side_effects/served_ad_history_cache_side_effect.rs
rust_item ServedAdHistoryCacheSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && !query.is_preview
    }"##

-- home-mixer/side_effects/publish_seen_ids_to_kafka_side_effect.rs
rust_item PublishSeenIdsToKafkaSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && !query.seen_ids.is_empty() && query.params.get(EnablePublishSeenIdsToKafka)
    }"##

-- home-mixer/side_effects/served_candidates_kafka_side_effect.rs
rust_item ServedCandidatesKafkaSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && query.is_shadow_traffic && query.params.get(EnableUrtMigrationComponents)
    }"##

-- home-mixer/side_effects/client_events_kafka_side_effect.rs
rust_item ClientEventsKafkaSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && query.params.get(EnableUrtMigrationComponents)
    }"##

-- home-mixer/side_effects/served_event_kafka_side_effect.rs
rust_item ServedEventKafkaSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod()
            && query.params.get(EnableUrtMigrationComponents)
            && query
                .decider
                .as_ref()
                .is_some_and(|d| d.enabled(ENABLE_HOME_SERVED_EVENT_KAFKA))
    }"##

-- home-mixer/side_effects/video_carousel_candidates_kafka_side_effect.rs
rust_item VideoCarouselCandidatesKafkaSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && query.params.get(EnableVideoCarouselCandidatesLogging)
    }"##

-- candidate-pipeline/side_effect.rs
rust_item defaultSideEffect r##"    fn enable(&self, _query: Arc<Q>) -> bool {
        true
    }"##

-- home-mixer/side_effects/update_past_request_timestamps_side_effect.rs
rust_item UpdatePastRequestTimestampsSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        let is_background_fetch =
            RequestContext::parse(&query.request_context) == RequestContext::BackgroundFetch;
        is_prod()
            && query.params.get(EnableUrtMigrationComponents)
            && !query.is_polling
            && !is_background_fetch
    }"##

-- home-mixer/side_effects/update_served_history_side_effect.rs
rust_item UpdateServedHistorySideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && query.params.get(EnableUrtMigrationComponents)
    }"##

-- home-mixer/side_effects/truncate_served_history_side_effect.rs
rust_item TruncateServedHistorySideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod()
            && query.params.get(EnableUrtMigrationComponents)
            && query.served_history.len() > MAX_RESPONSES
    }"##

-- home-mixer/side_effects/phoenix_request_cache_side_effect.rs
rust_item ServedSlateCacheSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && query.params.get(EnablePageLogging)
    }"##

-- home-mixer/side_effects/frame_dismissal_side_effect.rs
rust_item FrameDismissalSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && !frames::fatigue_keys(&query).is_empty()
    }"##

-- home-mixer/query_hydrators/scoring_sequence_query_hydrator.rs
rust_item ScoringSequenceQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableScoringSequenceHydration)
    }"##

-- home-mixer/query_hydrators/immersive_scoring_sequence_query_hydrator.rs
rust_item ImmersiveScoringSequenceQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::ranks_by_immersive_scores(query)
    }"##

-- home-mixer/util/video_carousel.rs
rust_item video_carousel_ranks_by_immersive_scores r##"pub(crate) fn ranks_by_immersive_scores(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && query.params.get(EnableVideoCarousel)
        && CarouselScoring::from_query(query).needs_immersive_scores()
        && !query.is_bottom_request
}"##

-- home-mixer/query_hydrators/retrieval_sequence_query_hydrator.rs
rust_item RetrievalSequenceQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableRetrievalSequenceHydration)
    }"##

-- home-mixer/query_hydrators/recent_views_query_hydrator.rs
rust_item RecentViewsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(VMRankerSendPostTopics)
            && !query.in_network_only
            && !query.is_topic_request()
    }"##

-- home-mixer/models/query.rs
rust_item query_is_topic_request r##"    pub fn is_topic_request(&self) -> bool {
        !self.topic_ids.is_empty()
    }"##

-- candidate-pipeline/query_hydrator.rs
rust_item defaultQueryHydrator r##"    fn enable(&self, _query: &Q) -> bool {
        true
    }"##

-- home-mixer/query_hydrators/followed_user_ids_query_hydrator.rs
rust_item FollowedUserIdsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.user_features.followed_user_ids.is_empty()
    }"##

-- home-mixer/query_hydrators/cached_posts_query_hydrator.rs
rust_item CachedPostsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableCachedPosts)
            && !(query.params.get(SkipCachedPostsOnExplicitRefresh) && is_explicit_refresh(query))
    }"##

-- home-mixer/query_hydrators/cached_posts_query_hydrator.rs
rust_item cached_posts_query_hydrator_is_explicit_refresh r##"fn is_explicit_refresh(query: &ScoredPostsQuery) -> bool {
    matches!(
        RequestContext::parse(&query.request_context),
        RequestContext::PullToRefresh | RequestContext::ManualRefresh
    )
}"##

-- home-mixer/query_hydrators/mutual_follow_query_hydrator.rs
rust_item MutualFollowQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableMutualFollowJaccardHydration)
    }"##

-- home-mixer/query_hydrators/understood_languages_query_hydrator.rs
rust_item UnderstoodLanguagesQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableViewerColdStart)
    }"##

-- home-mixer/query_hydrators/user_demographics_query_hydrator.rs
rust_item UserDemographicsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableContextFeatures) || query.is_shadow_traffic
    }"##

-- home-mixer/query_hydrators/followed_grok_topics_query_hydrator.rs
rust_item FollowedGrokTopicsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableContextFeatures) || query.is_shadow_traffic
    }"##

-- home-mixer/query_hydrators/followed_starter_packs_query_hydrator.rs
rust_item FollowedStarterPacksQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableContextFeatures) || query.is_shadow_traffic
    }"##

-- home-mixer/query_hydrators/user_installed_apps_query_hydrator.rs
rust_item UserInstalledAppsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableUserInstalledAppsHydration) || query.is_shadow_traffic
    }"##

-- home-mixer/query_hydrators/video_carousel_ctr_model_query_hydrator.rs
rust_item VideoCarouselCtrModelQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query) && query.params.get(EnableVideoCarouselCtrModel)
    }"##

-- home-mixer/util/video_carousel.rs
rust_item video_carousel_is_enabled r##"pub(crate) fn is_enabled(query: &ScoredPostsQuery) -> bool {
    is_wanted(query) && query.video_carousel_eligible
}"##

-- home-mixer/query_hydrators/recent_search_queries_query_hydrator.rs
rust_item RecentSearchQueriesQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        (query.params.get(EnableRecentSearchQueriesHydration) || query.is_shadow_traffic)
            && query.user_id != 0
    }"##

-- home-mixer/query_hydrators/explicit_engagement_signals_query_hydrator.rs
rust_item ExplicitEngagementSignalsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableExplicitEngagementSignals)
    }"##

-- home-mixer/query_hydrators/implicit_engagement_signals_query_hydrator.rs
rust_item ImplicitEngagementSignalsQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableImplicitEngagementSignals)
    }"##

-- home-mixer/query_hydrators/impression_bloom_filter_query_hydrator.rs
rust_item ImpressionBloomFilterQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.bloom_filter_entries.is_empty()
    }"##

-- home-mixer/query_hydrators/cross_account_seen_query_hydrator.rs
rust_item CrossAccountSeenQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.cross_account_bloom_filter_entries.is_empty() && device_accounts_key(query).is_some()
    }"##

-- home-mixer/query_hydrators/ip_query_hydrator.rs
rust_item IpQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableIpFeature) && !query.ip_address.is_empty()
    }"##

-- home-mixer/query_hydrators/video_carousel_see_less_often_query_hydrator.rs
rust_item VideoCarouselSeeLessOftenQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query) && query.params.get(EnableVideoCarouselSeeLessOften)
    }"##

-- home-mixer/query_hydrators/video_carousel_backoff_query_hydrator.rs
rust_item VideoCarouselBackoffQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query) && query.params.get(VideoCarouselBackoffIgnoredCount) > 0
    }"##

-- home-mixer/query_hydrators/video_carousel_backoff_schedule_query_hydrator.rs
rust_item VideoCarouselBackoffScheduleQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query)
            && !query
                .params
                .get(VideoCarouselBackoffScheduleMinutes)
                .is_empty()
    }"##

-- home-mixer/query_hydrators/video_carousel_seen_query_hydrator.rs
rust_item VideoCarouselSeenQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query) && query.params.get(EnableVideoCarouselSeenFilter)
    }"##

-- home-mixer/query_hydrators/user_inferred_gender_query_hydrator.rs
rust_item UserInferredGenderQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableInferredGenderHydration) || query.is_shadow_traffic
    }"##

-- home-mixer/query_hydrators/user_nsfw_consumption_query_hydrator.rs
rust_item UserNsfwConsumptionQueryHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        non_nsfw_consumer_soft_nsfw_filter_requested(query)
    }"##

-- home-mixer/filters/non_nsfw_consumer_soft_nsfw_filter.rs
rust_item non_nsfw_consumer_soft_nsfw_filter_non_nsfw_consumer_soft_nsfw_filter_requested r##"pub(crate) fn non_nsfw_consumer_soft_nsfw_filter_requested(query: &ScoredPostsQuery) -> bool {
    query.params.get(EnableNonNsfwConsumerSoftNsfwFilter)
        && query.request_type == RequestType::ForYou
        && !query.is_topic_request()
}"##

-- home-mixer/sources/thunder_source.rs
rust_item ThunderSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- home-mixer/sources/popular_posts_source.rs
rust_item PopularPostsSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
            && !query.in_network_only
            && query.params.get(EnablePopularPostsSource)
    }"##

-- home-mixer/sources/tweet_mixer_source.rs
rust_item TweetMixerSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableTweetMixerSource)
            && !query.in_network_only
            && !query.has_cached_posts
    }"##

-- home-mixer/sources/simclusters_source.rs
rust_item SimclustersSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableSimclustersSource)
            && !query.in_network_only
            && !query.has_cached_posts
            && has_post_signals(query)
    }"##

-- home-mixer/sources/simclusters_source.rs
rust_item simclusters_source_has_post_signals r##"pub(crate) fn has_post_signals(query: &ScoredPostsQuery) -> bool {
    [
        query.explicit_engagement_signals.as_ref(),
        query.implicit_engagement_signals.as_ref(),
    ]
    .into_iter()
    .flatten()
    .any(|by_type| by_type.values().any(|list| !list.is_empty()))
}"##

-- home-mixer/sources/phoenix_source.rs
rust_item PhoenixSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnablePhoenixSource)
            && (!query.is_topic_request() || query.is_bulk_topic_request())
            && !query.in_network_only
            && !query.has_cached_posts
    }"##

-- home-mixer/models/query.rs
rust_item query_is_bulk_topic_request r##"    pub fn is_bulk_topic_request(&self) -> bool {
        self.topic_ids.len() > 6
    }"##

-- home-mixer/sources/phoenix_topics_source.rs
rust_item PhoenixTopicsSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.is_topic_request()
            && !query.is_bulk_topic_request()
            && !query.in_network_only
            && !query.has_cached_posts
    }"##

-- home-mixer/sources/phoenix_moe_source.rs
rust_item PhoenixMOESource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        (query.params.get(EnablePhoenixMOESource)
            || (query.params.get(EnableVideoCarouselMoeSource)
                && video_carousel::is_enabled(query)))
            && !sid_source_enabled(query)
            && (!query.is_topic_request() || query.is_bulk_topic_request())
            && !query.in_network_only
            && !query.has_cached_posts
            && !query
                .decider
                .as_ref()
                .is_some_and(|d| d.enabled(PHOENIX_MOE_SOURCE_KILL_SWITCH_DECIDER))
    }"##

-- home-mixer/sources/sid_source.rs
rust_item sid_source_sid_source_enabled r##"pub fn sid_source_enabled(query: &ScoredPostsQuery) -> bool {
    query.params.get(EnableSidSource)
}"##

-- home-mixer/sources/popular_video_source.rs
rust_item PopularVideoSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableVideoCarouselPopularVideoSource)
            && video_carousel::is_enabled(query)
            && !query.in_network_only
            && !query.has_cached_posts
    }"##

-- home-mixer/sources/sid_source.rs
rust_item SidSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        sid_source_enabled(query)
            && !query.is_topic_request()
            && !query.in_network_only
            && !query.has_cached_posts
            && has_post_signals(query)
    }"##

-- home-mixer/sources/cached_posts_source.rs
rust_item CachedPostsSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/quote_hydrator.rs
rust_item QuoteHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs
rust_item CoreDataCandidateHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs
rust_item PhoenixReplyAncestorsHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts && query.params.get(EnablePhoenixOonReplies)
    }"##

-- home-mixer/candidate_hydrators/bidirectional_follow_hydrator.rs
rust_item BidirectionalFollowHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableBidirectionalFollowHydration) && !query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/subscription_hydrator.rs
rust_item SubscriptionHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/media_info_hydrator.rs
rust_item MediaInfoHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/blocked_by_hydrator.rs
rust_item BlockedByHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/filtered_topics_hydrator.rs
rust_item FilteredTopicsHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.is_topic_request() || query.has_excluded_topics()
    }"##

-- home-mixer/models/query.rs
rust_item query_has_excluded_topics r##"    pub fn has_excluded_topics(&self) -> bool {
        !self.excluded_topic_ids.is_empty()
    }"##

-- home-mixer/candidate_hydrators/gizmoduck_hydrator.rs
rust_item GizmoduckCandidateHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/language_code_hydrator.rs
rust_item LanguageCodeHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- home-mixer/candidate_hydrators/engagement_counts_hydrator.rs
rust_item EngagementCountsHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableEngagementCountsHydration) || query.is_shadow_traffic
    }"##

-- home-mixer/candidate_hydrators/author_engagement_counts_hydrator.rs
rust_item AuthorEngagementCountsHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableAuthorEngagementCountsHydration)
    }"##

-- home-mixer/candidate_hydrators/semantic_id_hydrator.rs
rust_item SemanticIdHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
            && query.params.get(EnableSemanticIdHydration)
            && !query.params.get(SidServerEndpoint).is_empty()
    }"##

-- home-mixer/candidate_hydrators/post_engagers_hydrator.rs
rust_item PostEngagersHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        (query.params.get(EnablePostEngagers) || query.is_shadow_traffic)
            && !query.reuses_cached_scores()
    }"##

-- home-mixer/models/query.rs
rust_item query_reuses_cached_scores r##"    pub fn reuses_cached_scores(&self) -> bool {
        self.has_cached_posts && !self.rescore_cached_posts
    }"##

-- home-mixer/candidate_hydrators/soft_nsfw_label_hydrator.rs
rust_item SoftNsfwLabelHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        new_user_soft_nsfw_filter_enabled(query)
            || non_nsfw_consumer_soft_nsfw_filter_enabled(query)
    }"##

-- home-mixer/filters/new_user_soft_nsfw_filter.rs
rust_item new_user_soft_nsfw_filter_new_user_soft_nsfw_filter_enabled r##"pub(crate) fn new_user_soft_nsfw_filter_enabled(query: &ScoredPostsQuery) -> bool {
    let for_you_without_topics =
        query.request_type == RequestType::ForYou && !query.is_topic_request();
    if !for_you_without_topics || !query.params.get(EnableNewUserSoftNsfwFilter) {
        return false;
    }
    let max_age = Duration::from_secs(query.params.get(NewUserSoftNsfwFilterMaxAccountAgeSecs));
    duration_since_creation_opt(query.user_id).is_some_and(|age| age < max_age)
        && below_max_scoring_seq_length(query)
}"##

-- home-mixer/filters/new_user_soft_nsfw_filter.rs
rust_item new_user_soft_nsfw_filter_below_max_scoring_seq_length r##"fn below_max_scoring_seq_length(query: &ScoredPostsQuery) -> bool {
    let max_length = query.params.get(NewUserSoftNsfwFilterMaxScoringSeqLength);
    max_length == 0 || scoring_sequence_length(query).is_none_or(|length| length < max_length)
}"##

-- home-mixer/filters/new_user_soft_nsfw_filter.rs
rust_item new_user_soft_nsfw_filter_scoring_sequence_length r##"fn scoring_sequence_length(query: &ScoredPostsQuery) -> Option<u64> {
    query
        .scoring_sequence
        .as_ref()?
        .metadata
        .as_ref()
        .map(|metadata| metadata.length)
}"##

-- home-mixer/filters/non_nsfw_consumer_soft_nsfw_filter.rs
rust_item non_nsfw_consumer_soft_nsfw_filter_non_nsfw_consumer_soft_nsfw_filter_enabled r##"pub(crate) fn non_nsfw_consumer_soft_nsfw_filter_enabled(query: &ScoredPostsQuery) -> bool {
    non_nsfw_consumer_soft_nsfw_filter_requested(query)
        && !matches!(
            query.viewer_nsfw_consumption,
            Some(NsfwConsumptionLevel::SOME_CONSUMER | NsfwConsumptionLevel::HEAVY_CONSUMER)
        )
}"##

-- home-mixer/candidate_hydrators/in_network_candidate_hydrator.rs
rust_item InNetworkCandidateHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.has_cached_posts
    }"##

-- candidate-pipeline/filter.rs
rust_item defaultFilter r##"    fn enable(&self, _query: &Q) -> bool {
        true
    }"##

-- home-mixer/filters/zero_fav_codivert_filter.rs
rust_item ZeroFavCodivertFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(ViewerZeroFavCodivertIsTreatment)
    }"##

-- home-mixer/filters/new_user_soft_nsfw_filter.rs
rust_item NewUserSoftNsfwFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        new_user_soft_nsfw_filter_enabled(query)
    }"##

-- home-mixer/filters/non_nsfw_consumer_soft_nsfw_filter.rs
rust_item NonNsfwConsumerSoftNsfwFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        non_nsfw_consumer_soft_nsfw_filter_enabled(query)
    }"##

-- home-mixer/filters/oon_nsfw_simclusters_filter.rs
rust_item OONNsfwSimclustersFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableSimclustersSource)
    }"##

-- home-mixer/filters/previously_served_posts_filter.rs
rust_item PreviouslyServedPostsFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        let req_context = RequestContext::parse(&query.request_context);
        let enable_all = query.params.get(EnableServedFilterAllRequests);

        enable_all || (query.is_bottom_request && req_context != ForegroundTruncate)
    }"##

-- home-mixer/filters/video_filter.rs
rust_item VideoFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.exclude_videos
    }"##

-- home-mixer/filters/topic_ids_filter.rs
rust_item TopicIdsFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.is_topic_request() || query.has_excluded_topics()
    }"##

-- home-mixer/filters/new_user_min_engagement_filter.rs
rust_item NewUserMinEngagementFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableNewUserMinEngagementFilter)
            && (within_account_age(query) || within_resurrection_window(query))
    }"##

-- home-mixer/filters/new_user_min_engagement_filter.rs
rust_item new_user_min_engagement_filter_within_account_age r##"fn within_account_age(query: &ScoredPostsQuery) -> bool {
    let max_age_secs = query
        .params
        .get(NewUserMinEngagementFilterMaxAccountAgeSecs);
    duration_since_creation_opt(query.user_id)
        .map(|age| age < Duration::from_secs(max_age_secs))
        .unwrap_or(false)
}"##

-- home-mixer/filters/new_user_min_engagement_filter.rs
rust_item new_user_min_engagement_filter_within_resurrection_window r##"fn within_resurrection_window(query: &ScoredPostsQuery) -> bool {
    let max_age_secs = query
        .params
        .get(NewUserMinEngagementFilterMaxResurrectionAgeSecs);
    match query.resurrection_time_ms {
        Some(ts_ms) => {
            let age_ms = query.request_time_ms - ts_ms;
            age_ms >= 0 && age_ms < (max_age_secs as i64) * 1000
        }
        None => false,
    }
}"##

-- home-mixer/filters/inventory_holdout_filter.rs
rust_item InventoryHoldoutFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableInventoryHoldout)
            && (query.params.get(InventoryHoldoutOriginalsPercent) > 0
                || query.params.get(InventoryHoldoutRepliesPercent) > 0
                || query.params.get(InventoryHoldoutRetweetsPercent) > 0)
    }"##

-- home-mixer/filters/fav_holdout_filter.rs
rust_item FavHoldoutFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableFavHoldout)
    }"##

-- home-mixer/filters/fair_share_ranking_filter.rs
rust_item FairShareRankingFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        if !query.params.get(EnableFairShareRanking)
            || query.has_cached_posts
            || query.scoring_sequence.is_none()
        {
            return false;
        }
        !query
            .decider
            .as_ref()
            .is_some_and(|decider| decider.enabled(PHOENIX_RANKER_KILL_SWITCH_DECIDER))
    }"##

-- home-mixer/scorers/phoenix_scorer.rs
rust_item PhoenixScorer r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        if query.reuses_cached_scores() {
            return false;
        }
        let killed = query
            .decider
            .as_ref()
            .is_some_and(|d| d.enabled(PHOENIX_RANKER_KILL_SWITCH_DECIDER));
        !killed
    }"##

-- home-mixer/scorers/immersive_video_scorer.rs
rust_item ImmersiveVideoScorer r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query)
            && video_carousel::ranks_by_immersive_scores(query)
            && query.immersive_columnar_scoring_sequence.is_some()
    }"##

-- home-mixer/scorers/vm_ranker.rs
rust_item VMRanker r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableRanking)
    }"##

-- home-mixer/scorers/page_decode_rerank_scorer.rs
rust_item PageDecodeRerankScorer r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnablePageDecodeRerank)
    }"##

-- home-mixer/scorers/page_rl_exploration_scorer.rs
rust_item PageRlExplorationScorer r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnablePageRlExploration)
    }"##

-- candidate-pipeline/hydrator.rs
rust_item defaultHydrator r##"        fn enable(&self, _query: &Q) -> bool {
        true
    }"##

-- home-mixer/candidate_hydrators/following_replied_users_hydrator.rs
rust_item FollowingRepliedUsersHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        let has_enough_followers = query
            .user_features
            .follower_count
            .is_some_and(|c| c >= VIEWER_FOLLOWERS_THRESHOLD);

        has_enough_followers && query.params.get(EnableFollowingRepliedUsersFacepile)
    }"##

-- home-mixer/candidate_hydrators/mutual_follow_jaccard_hydrator.rs
rust_item MutualFollowJaccardHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableMutualFollowJaccardHydration) && query.viewer_minhash.is_some()
    }"##

-- home-mixer/candidate_hydrators/topic_feedback_context_hydrator.rs
rust_item TopicFeedbackContextHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableTopicFeedbackContext)
            && !query.is_topic_request()
            && !query.in_network_only
    }"##

-- home-mixer/candidate_hydrators/ai_trend_feedback_context_hydrator.rs
rust_item AiTrendFeedbackContextHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableAiTrendFeedbackContext)
            && !query.is_topic_request()
            && !query.in_network_only
    }"##

-- home-mixer/candidate_hydrators/video_media_hydrator.rs
rust_item VideoMediaHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query)
    }"##

-- home-mixer/candidate_hydrators/video_embedding_hydrator.rs
rust_item VideoEmbeddingHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query)
            && (query.params.get(EnableVideoCarouselEmbeddingDedupe)
                || query.params.get(EnableVideoCarouselCtrModel))
    }"##

-- home-mixer/candidate_hydrators/ancestor_video_hydrator.rs
rust_item AncestorVideoHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.exclude_videos
    }"##

-- home-mixer/candidate_hydrators/immersive_author_engagement_counts_hydrator.rs
rust_item ImmersiveAuthorEngagementCountsHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableImmersiveEngagementCounts)
    }"##

-- home-mixer/candidate_hydrators/immersive_post_engagement_counts_hydrator.rs
rust_item ImmersivePostEngagementCountsHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableImmersiveEngagementCounts)
    }"##

-- home-mixer/filters/ancestor_video_filter.rs
rust_item AncestorVideoFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.exclude_videos
    }"##

-- home-mixer/filters/video_carousel_filter.rs
rust_item VideoCarouselFilter r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query)
    }"##

-- home-mixer/side_effects/phoenix_experiments_side_effect.rs
rust_item PhoenixExperimentsSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        query.is_shadow_traffic || query.reuses_cached_scores()
    }"##

-- home-mixer/side_effects/reranking_kafka_side_effect.rs
rust_item RerankingKafkaSideEffect r##"    fn enable(&self, _query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && random::<f64>() < 0.05
    }"##

-- home-mixer/side_effects/retrieval_candidates_kafka_side_effect.rs
rust_item RetrievalCandidatesKafkaSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod()
            && !query.in_network_only
            && !query.has_cached_posts
            && is_sampled(
                query.request_id,
                query.params.get(RetrievalCandidatesKafkaSamplePercent),
            )
    }"##

-- home-mixer/side_effects/redis_post_candidate_cache_side_effect.rs
rust_item RedisPostCandidateCacheSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && !query.has_cached_posts
    }"##

-- home-mixer/side_effects/scored_stats_side_effect.rs
rust_item ScoredStatsSideEffect r##"    fn enable(&self, _query: Arc<ScoredPostsQuery>) -> bool {
        true
    }"##

-- home-mixer/side_effects/mutual_follow_stats_side_effect.rs
rust_item MutualFollowStatsSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        query.params.get(EnableMutualFollowJaccardHydration)
    }"##

-- home-mixer/side_effects/phoenix_request_cache_side_effect.rs
rust_item PhoenixRequestCacheSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod() && query.params.get(EnablePhoenixRequestCacheSideEffect)
    }"##

-- home-mixer/side_effects/teacher_score_side_effect.rs
rust_item TeacherScoreSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        let params = &query.params;
        is_prod()
            && params.get(EnableTeacherScoreSideEffect)
            && params.get(EnablePhoenixRequestCacheSideEffect)
            && !teacher_action_indices(params).is_empty()
            && (query.reuses_cached_scores()
                || (query.scoring_sequence.is_some()
                    && is_prod_cluster(&PhoenixScorer::resolve_cluster(&query))))
    }"##

-- home-mixer/side_effects/teacher_score_side_effect.rs
rust_item teacher_score_side_effect_teacher_action_indices r##"fn teacher_action_indices(params: &Params) -> Vec<u32> {
    params
        .get(TeacherActionIndices)
        .into_iter()
        .filter_map(|index| u32::try_from(index).ok())
        .collect()
}"##

-- home-mixer/side_effects/record_device_account_side_effect.rs
rust_item RecordDeviceAccountSideEffect r##"    fn enable(&self, query: Arc<ScoredPostsQuery>) -> bool {
        is_prod()
            && query.device_accounts_read
            && device_accounts_key(&query).is_some()
            && !query
                .device_account_seen_ms
                .is_some_and(|seen_ms| query.request_time_ms - seen_ms < DEVICE_ACCOUNT_REFRESH_MS)
    }"##

-- home-mixer/sources/reverse_chron_posts_source.rs
rust_item ReverseChronPostsSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.user_features.followed_user_ids.is_empty() && !query.is_ads_only_timeline()
    }"##

-- home-mixer/sources/following_night_owl_source.rs
rust_item FollowingNightOwlSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.user_features.followed_user_ids.is_empty()
    }"##

-- home-mixer/candidate_hydrators/quoted_post_text_hydrator.rs
rust_item QuotedPostTextHydrator r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.user_features.muted_keywords.is_empty()
    }"##

-- candidate-pipeline/hydrator.rs
rust_item defaultTwoPhaseHydrator r##"    fn enable(&self, _query: &Q) -> bool {
        true
    }"##

-- home-mixer/sources/seed_candidates_source.rs
rust_item SeedCandidatesSource r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.seed_candidate_post_ids.is_empty()
    }"##

-- home-mixer/scorers/phoenix_scores_ranking_scorer.rs
rust_item PhoenixScoresRankingScorer r##"    fn enable(&self, _query: &ScoredPostsQuery) -> bool {
        true
    }"##

-- home-mixer/params/param.rs, every declaration that a condition reads
rust_items readParams r##"param!(
    EnablePhoenixSource,
    bool,
    "rust_home_mixer_enable_phoenix_source",
    true
);
param!(
    EnableTweetMixerSource,
    bool,
    "rust_home_mixer_enable_tweet_mixer_source",
    false
);
param!(
    EnableSimclustersSource,
    bool,
    "rust_home_mixer_enable_simclusters_source",
    true
);
param!(
    EnablePhoenixOonReplies,
    bool,
    "rust_home_mixer_enable_phoenix_oon_replies",
    false
);
param!(
    RetrievalCandidatesKafkaSamplePercent,
    f64,
    "rust_home_mixer_retrieval_candidates_kafka_sample_percent",
    5.0
);
param!(
    EnablePhoenixMOESource,
    bool,
    "rust_home_mixer_enable_phoenix_moe_source",
    false
);
param!(
    ViewerZeroFavCodivertIsTreatment,
    bool,
    "rust_home_mixer_viewer_zero_fav_codivert_is_treatment",
    false
);
param!(EnableRanking, bool, "rust_home_mixer_enable_ranking", true);
param!(
    EnablePageLogging,
    bool,
    "rust_home_mixer_enable_page_logging",
    true
);
param!(
    EnablePageDecodeRerank,
    bool,
    "rust_home_mixer_enable_page_decode_rerank",
    false
);
param!(
    EnablePageRlExploration,
    bool,
    "rust_home_mixer_enable_page_rl_exploration",
    false
);
param!(
    VMRankerSendPostTopics,
    bool,
    "rust_home_mixer_vm_ranker_send_post_topics",
    false
);
param!(
    EnableFollowingRepliedUsersFacepile,
    bool,
    "rust_home_mixer_enable_following_replied_users_facepile",
    false
);
param!(
    EnableViewerColdStart,
    bool,
    "rust_home_mixer_enable_viewer_cold_start_boost",
    true
);
param!(
    EnableCachedPosts,
    bool,
    "rust_home_mixer_enable_cached_posts",
    true
);
param!(
    SkipCachedPostsOnExplicitRefresh,
    bool,
    "rust_home_mixer_skip_cached_posts_on_explicit_refresh",
    false
);
param!(
    EnableUnderTheHood,
    bool,
    "rust_home_mixer_enable_under_the_hood",
    false
);
param!(
    EnableUnderTheHoodFrame,
    bool,
    "rust_home_mixer_enable_under_the_hood_frame",
    false
);
param!(
    EnableUnderTheHoodSetting,
    bool,
    "rust_home_mixer_enable_under_the_hood_setting",
    false
);
param!(
    EnablePostHeadsCard,
    bool,
    "rust_home_mixer_enable_post_heads_card",
    false
);
param!(
    EnableContextFeatures,
    bool,
    "rust_home_mixer_enable_context_features",
    true
);
param!(
    EnableIpFeature,
    bool,
    "rust_home_mixer_enable_geo_features",
    true
);
param!(
    EnableExplicitEngagementSignals,
    bool,
    "rust_home_mixer_enable_explicit_engagement_signals",
    true
);
param!(
    EnableImplicitEngagementSignals,
    bool,
    "rust_home_mixer_enable_implicit_engagement_signals",
    true
);
param!(
    EnableSidSource,
    bool,
    "rust_home_mixer_enable_sid_source",
    false
);
param!(
    EnableUserInstalledAppsHydration,
    bool,
    "rust_home_mixer_enable_user_installed_apps_hydration",
    true
);
param!(
    EnableRecentSearchQueriesHydration,
    bool,
    "rust_home_mixer_enable_recent_search_queries_hydration",
    false
);
param!(
    EnableInferredGenderHydration,
    bool,
    "rust_home_mixer_enable_inferred_gender_hydration",
    true
);
param!(
    EnableRetrievalSequenceHydration,
    bool,
    "rust_home_mixer_enable_retrieval_sequence_hydration",
    true
);
param!(
    EnableScoringSequenceHydration,
    bool,
    "rust_home_mixer_enable_scoring_sequence_hydration",
    true
);
param!(
    EnableMutualFollowJaccardHydration,
    bool,
    "rust_home_mixer_enable_mutual_follow_jaccard_hydration",
    false
);
param!(
    EnableBidirectionalFollowHydration,
    bool,
    "rust_home_mixer_enable_bidirectional_follow_hydration",
    true
);
param!(
    EnableNewUserMinEngagementFilter,
    bool,
    "rust_home_mixer_enable_new_user_min_engagement_filter",
    false
);
param!(
    NewUserMinEngagementFilterMaxAccountAgeSecs,
    u64,
    "rust_home_mixer_new_user_min_engagement_filter_max_account_age_secs",
    1800
);
param!(
    EnableNewUserSoftNsfwFilter,
    bool,
    "rust_home_mixer_enable_new_user_soft_nsfw_filter",
    false
);
param!(
    NewUserSoftNsfwFilterMaxAccountAgeSecs,
    u64,
    "rust_home_mixer_new_user_soft_nsfw_filter_max_account_age_secs",
    604800
);
param!(
    NewUserSoftNsfwFilterMaxScoringSeqLength,
    u64,
    "rust_home_mixer_new_user_soft_nsfw_filter_max_scoring_seq_length",
    100
);
param!(
    EnableNonNsfwConsumerSoftNsfwFilter,
    bool,
    "rust_home_mixer_enable_non_nsfw_consumer_soft_nsfw_filter",
    false
);
param!(
    NewUserMinEngagementFilterMaxResurrectionAgeSecs,
    u64,
    "rust_home_mixer_new_user_min_engagement_filter_max_resurrection_age_secs",
    1800
);
param!(
    EnableEngagementCountsHydration,
    bool,
    "rust_home_mixer_enable_engagement_counts_hydration",
    true
);
param!(
    EnableAuthorEngagementCountsHydration,
    bool,
    "rust_home_mixer_enable_author_engagement_counts_hydration",
    true
);
param!(
    EnablePostEngagers,
    bool,
    "rust_home_mixer_enable_post_engagers",
    false
);
param!(
    EnableImmersiveEngagementCounts,
    bool,
    "rust_home_mixer_enable_immersive_engagement_counts",
    true
);
param!(
    EnableSemanticIdHydration,
    bool,
    "rust_home_mixer_enable_semantic_id_hydration",
    true
);
param!(
    SidServerEndpoint,
    String,
    "rust_home_mixer_sid_server_endpoint",
    "xds://xai-recsys-sid-v8-search-root.prod.recsys-infra:grpc"
);
param!(
    EnableAdsSource,
    bool,
    "rust_home_mixer_enable_ads_source",
    true
);
param!(
    EnableAdsInjectionLogging,
    bool,
    "rust_home_mixer_enable_ads_injection_logging",
    true
);
param!(
    EnableAdsFunnelTrace,
    bool,
    "rust_home_mixer_enable_ads_funnel_trace",
    true
);
param!(
    AdsUserStateKeepPct,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_keep_pct",
    vec![]
);
param!(
    AdsUserStateSpacing,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_spacing",
    vec![]
);
param!(
    AdsUserStateFirstAdAfterPosts,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_first_ad_after_posts",
    vec![]
);
param!(
    EnableAdsOnlyTimeline,
    bool,
    "rust_home_mixer_enable_ads_only_timeline",
    false
);
param!(
    AdsOnlyTimelineViewerIds,
    Vec<u64>,
    "rust_home_mixer_ads_only_timeline_viewer_ids",
    vec![]
);
param!(
    EnableAdAdjacentServedFilter,
    bool,
    "rust_home_mixer_enable_ad_adjacent_served_filter",
    false
);
param!(
    EnableOrganicSameAuthorAdFilter,
    bool,
    "rust_home_mixer_enable_organic_same_author_ad_filter",
    true
);
param!(
    EnableServedFilterAllRequests,
    bool,
    "rust_home_mixer_enable_served_filter_all_requests",
    true
);
param!(
    EnableInventoryHoldout,
    bool,
    "rust_home_mixer_enable_inventory_holdout",
    false
);
param!(
    InventoryHoldoutOriginalsPercent,
    u32,
    "rust_home_mixer_inventory_holdout_originals_percent",
    0
);
param!(
    InventoryHoldoutRepliesPercent,
    u32,
    "rust_home_mixer_inventory_holdout_replies_percent",
    0
);
param!(
    InventoryHoldoutRetweetsPercent,
    u32,
    "rust_home_mixer_inventory_holdout_retweets_percent",
    0
);
param!(
    EnableFavHoldout,
    bool,
    "rust_home_mixer_enable_fav_holdout",
    false
);
param!(
    EnableTopicFeedbackContext,
    bool,
    "rust_home_mixer_enable_topic_feedback_context",
    false
);
param!(
    EnableAiTrendFeedbackContext,
    bool,
    "rust_home_mixer_enable_ai_trend_feedback_context",
    false
);
param!(
    EnablePhoenixRequestCacheSideEffect,
    bool,
    "rust_home_mixer_enable_phoenix_request_cache_side_effect",
    true
);
param!(
    EnableTeacherScoreSideEffect,
    bool,
    "rust_home_mixer_enable_teacher_score_side_effect",
    true
);
param!(
    EnableUrtMigrationComponents,
    bool,
    "rust_home_mixer_enable_urt_migration_components",
    true
);
param!(
    EnablePopularPostsSource,
    bool,
    "rust_home_mixer_enable_popular_posts_source",
    true
);
param!(
    EnablePublishSeenIdsToKafka,
    bool,
    "rust_home_mixer_enable_publish_seen_ids_kafka",
    true
);
param!(
    EnableWhoToFollowModule,
    bool,
    "rust_home_mixer_enable_who_to_follow_module",
    true
);
param!(EnablePrompts, bool, "rust_home_mixer_enable_prompts", true);
param!(
    EnableJetfuelFrames,
    bool,
    "rust_home_mixer_enable_jetfuel_frames",
    false
);
param!(
    EnableFeedSurvey,
    bool,
    "rust_home_mixer_enable_feed_survey",
    false
);
param!(
    EnableVideoCarousel,
    bool,
    "rust_home_mixer_enable_video_carousel",
    false
);
param!(
    EnableVideoCarouselSeeLessOften,
    bool,
    "rust_home_mixer_enable_video_carousel_see_less_often",
    false
);
param!(
    VideoCarouselBackoffIgnoredCount,
    u32,
    "rust_home_mixer_video_carousel_backoff_ignored_count",
    0
);
param!(
    VideoCarouselTapperFatigueMinutes,
    u32,
    "rust_home_mixer_video_carousel_tapper_fatigue_minutes",
    0
);
param!(
    VideoCarouselBackoffScheduleMinutes,
    Vec<u64>,
    "rust_home_mixer_video_carousel_backoff_schedule_minutes",
    vec![]
);
param!(
    EnableVideoCarouselEmbeddingDedupe,
    bool,
    "rust_home_mixer_enable_video_carousel_embedding_dedupe",
    true
);
param!(
    EnableVideoCarouselCtrModel,
    bool,
    "rust_home_mixer_enable_video_carousel_ctr_model",
    false
);
param!(
    EnableVideoCarouselSeenFilter,
    bool,
    "rust_home_mixer_enable_video_carousel_seen_filter",
    true
);
param!(
    EnableVideoCarouselMoeSource,
    bool,
    "rust_home_mixer_enable_video_carousel_moe_source",
    false
);
param!(
    EnableVideoCarouselPopularVideoSource,
    bool,
    "rust_home_mixer_enable_video_carousel_popular_video_source",
    false
);
param!(
    EnableVideoCarouselCandidatesLogging,
    bool,
    "rust_home_mixer_enable_video_carousel_candidates_logging",
    true
);
param!(
    EnableFairShareRanking,
    bool,
    "rust_home_mixer_enable_fair_share_ranking",
    true
);
"##

end Src

/-- Calling file, name at the call, defining file and helper. -/
def helpers : List (String × String × String × Rs) := [
  ("frame_dismissal_query_hydrator", "frames::fatigue_keys", "catalog", Src.catalog_fatigue_keys),
  ("catalog", "should_emit", "catalog", Src.catalog_should_emit),
  ("catalog", "matches", "catalog", Src.catalog_matches),
  ("under_the_hood_setting_query_hydrator", "may_show_trace_frame", "under_the_hood_setting_query_hydrator", Src.under_the_hood_setting_query_hydrator_may_show_trace_frame),
  ("under_the_hood_setting_query_hydrator", "under_the_hood::is_viewer_visible_request", "under_the_hood", Src.under_the_hood_is_viewer_visible_request),
  ("under_the_hood_setting_query_hydrator", "heads_card::eligible", "heads_card", Src.heads_card_eligible),
  ("ads_user_state_query_hydrator", "user_load::is_enabled", "user_load", Src.user_load_is_enabled),
  ("video_carousel_tapper_query_hydrator", "video_carousel::is_wanted", "video_carousel", Src.video_carousel_is_wanted),
  ("frame_dismissal_side_effect", "frames::fatigue_keys", "catalog", Src.catalog_fatigue_keys),
  ("immersive_scoring_sequence_query_hydrator", "video_carousel::ranks_by_immersive_scores", "video_carousel", Src.video_carousel_ranks_by_immersive_scores),
  ("cached_posts_query_hydrator", "is_explicit_refresh", "cached_posts_query_hydrator", Src.cached_posts_query_hydrator_is_explicit_refresh),
  ("video_carousel_ctr_model_query_hydrator", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("video_carousel", "is_wanted", "video_carousel", Src.video_carousel_is_wanted),
  ("video_carousel_see_less_often_query_hydrator", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("video_carousel_backoff_query_hydrator", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("video_carousel_backoff_schedule_query_hydrator", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("video_carousel_seen_query_hydrator", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("user_nsfw_consumption_query_hydrator", "non_nsfw_consumer_soft_nsfw_filter_requested", "non_nsfw_consumer_soft_nsfw_filter", Src.non_nsfw_consumer_soft_nsfw_filter_non_nsfw_consumer_soft_nsfw_filter_requested),
  ("simclusters_source", "has_post_signals", "simclusters_source", Src.simclusters_source_has_post_signals),
  ("phoenix_moe_source", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("phoenix_moe_source", "sid_source_enabled", "sid_source", Src.sid_source_sid_source_enabled),
  ("popular_video_source", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("sid_source", "sid_source_enabled", "sid_source", Src.sid_source_sid_source_enabled),
  ("sid_source", "has_post_signals", "simclusters_source", Src.simclusters_source_has_post_signals),
  ("soft_nsfw_label_hydrator", "new_user_soft_nsfw_filter_enabled", "new_user_soft_nsfw_filter", Src.new_user_soft_nsfw_filter_new_user_soft_nsfw_filter_enabled),
  ("new_user_soft_nsfw_filter", "below_max_scoring_seq_length", "new_user_soft_nsfw_filter", Src.new_user_soft_nsfw_filter_below_max_scoring_seq_length),
  ("new_user_soft_nsfw_filter", "scoring_sequence_length", "new_user_soft_nsfw_filter", Src.new_user_soft_nsfw_filter_scoring_sequence_length),
  ("soft_nsfw_label_hydrator", "non_nsfw_consumer_soft_nsfw_filter_enabled", "non_nsfw_consumer_soft_nsfw_filter", Src.non_nsfw_consumer_soft_nsfw_filter_non_nsfw_consumer_soft_nsfw_filter_enabled),
  ("non_nsfw_consumer_soft_nsfw_filter", "non_nsfw_consumer_soft_nsfw_filter_requested", "non_nsfw_consumer_soft_nsfw_filter", Src.non_nsfw_consumer_soft_nsfw_filter_non_nsfw_consumer_soft_nsfw_filter_requested),
  ("new_user_soft_nsfw_filter", "new_user_soft_nsfw_filter_enabled", "new_user_soft_nsfw_filter", Src.new_user_soft_nsfw_filter_new_user_soft_nsfw_filter_enabled),
  ("non_nsfw_consumer_soft_nsfw_filter", "non_nsfw_consumer_soft_nsfw_filter_enabled", "non_nsfw_consumer_soft_nsfw_filter", Src.non_nsfw_consumer_soft_nsfw_filter_non_nsfw_consumer_soft_nsfw_filter_enabled),
  ("new_user_min_engagement_filter", "within_account_age", "new_user_min_engagement_filter", Src.new_user_min_engagement_filter_within_account_age),
  ("new_user_min_engagement_filter", "within_resurrection_window", "new_user_min_engagement_filter", Src.new_user_min_engagement_filter_within_resurrection_window),
  ("immersive_video_scorer", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("immersive_video_scorer", "video_carousel::ranks_by_immersive_scores", "video_carousel", Src.video_carousel_ranks_by_immersive_scores),
  ("video_media_hydrator", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("video_embedding_hydrator", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("video_carousel_filter", "video_carousel::is_enabled", "video_carousel", Src.video_carousel_is_enabled),
  ("teacher_score_side_effect", "teacher_action_indices", "teacher_score_side_effect", Src.teacher_score_side_effect_teacher_action_indices)]

/-- Methods of the query. -/
def methods : List (String × Rs) := [
  ("has_excluded_topics", Src.query_has_excluded_topics),
  ("is_ads_only_timeline", Src.query_is_ads_only_timeline),
  ("is_bulk_topic_request", Src.query_is_bulk_topic_request),
  ("is_topic_request", Src.query_is_topic_request),
  ("reuses_cached_scores", Src.query_reuses_cached_scores)]

namespace Component
def ServedHistoryQueryHydrator : Component :=
  ⟨"ServedHistoryQueryHydrator", .on, "served_history_query_hydrator", Src.ServedHistoryQueryHydrator, [], []⟩
def PastRequestTimestampsQueryHydrator : Component :=
  ⟨"PastRequestTimestampsQueryHydrator", .on, "past_request_timestamps_query_hydrator", Src.PastRequestTimestampsQueryHydrator, [], []⟩
def FrameDismissalQueryHydrator : Component :=
  ⟨"FrameDismissalQueryHydrator", .offWithoutFrames, "frame_dismissal_query_hydrator", Src.FrameDismissalQueryHydrator, [], []⟩
def UnderTheHoodSettingQueryHydrator : Component :=
  ⟨"UnderTheHoodSettingQueryHydrator", .off, "under_the_hood_setting_query_hydrator", Src.UnderTheHoodSettingQueryHydrator, [], []⟩
def AdsUserStateQueryHydrator : Component :=
  ⟨"AdsUserStateQueryHydrator", .off, "ads_user_state_query_hydrator", Src.AdsUserStateQueryHydrator, [], []⟩
def VideoCarouselTapperQueryHydrator : Component :=
  ⟨"VideoCarouselTapperQueryHydrator", .off, "video_carousel_tapper_query_hydrator", Src.VideoCarouselTapperQueryHydrator, [], []⟩
def ScoredPostsSource : Component :=
  ⟨"ScoredPostsSource", .on, "scored_posts_source", Src.ScoredPostsSource, [], []⟩
def AdsSource : Component :=
  ⟨"AdsSource", .request, "ads_source", Src.AdsSource, [], [[0, 1, 0, 0]]⟩
def WhoToFollowSource : Component :=
  ⟨"WhoToFollowSource", .request, "who_to_follow_source", Src.WhoToFollowSource, [[1, 0, 0]], []⟩
def PromptsSource : Component :=
  ⟨"PromptsSource", .on, "prompts_source", Src.PromptsSource, [], []⟩
def PushToHomeSource : Component :=
  ⟨"PushToHomeSource", .request, "push_to_home_source", Src.PushToHomeSource, [[0, 0], [0, 0, 0]], []⟩
def JetfuelFrameSource : Component :=
  ⟨"JetfuelFrameSource", .offWithoutFrames, "jetfuel_frame_source", Src.JetfuelFrameSource, [], []⟩
def JetfuelDirectFrameSource : Component :=
  ⟨"JetfuelDirectFrameSource", .offWithoutFrames, "jetfuel_direct_frame_source", Src.JetfuelDirectFrameSource, [], []⟩
def FeedSurveySource : Component :=
  ⟨"FeedSurveySource", .off, "feed_survey_source", Src.FeedSurveySource, [], []⟩
def OrganicSameAuthorAdFilter : Component :=
  ⟨"OrganicSameAuthorAdFilter", .on, "organic_same_author_ad_filter", Src.OrganicSameAuthorAdFilter, [], []⟩
def PushToHomeDedupFilter : Component :=
  ⟨"PushToHomeDedupFilter", .request, "push_to_home_dedup_filter", Src.PushToHomeDedupFilter, [[0, 0], [0, 0, 0]], []⟩
def BlenderSelector : Component :=
  ⟨"BlenderSelector", .on, "selector", Src.defaultSelector, [], []⟩
def AdAdjacentServedFilter : Component :=
  ⟨"AdAdjacentServedFilter", .off, "ad_adjacent_served_filter", Src.AdAdjacentServedFilter, [], []⟩
def AdsInjectionLoggingSideEffect : Component :=
  ⟨"AdsInjectionLoggingSideEffect", .request, "ads_injection_logging_side_effect", Src.AdsInjectionLoggingSideEffect, [[0, 0, 0]], []⟩
def FunnelTraceSideEffect : Component :=
  ⟨"FunnelTraceSideEffect", .request, "funnel_trace_side_effect", Src.FunnelTraceSideEffect, [[0, 0, 0]], []⟩
def ServedAdHistoryCacheSideEffect : Component :=
  ⟨"ServedAdHistoryCacheSideEffect", .request, "served_ad_history_cache_side_effect", Src.ServedAdHistoryCacheSideEffect, [[0, 0, 0]], []⟩
def PublishSeenIdsToKafkaSideEffect : Component :=
  ⟨"PublishSeenIdsToKafkaSideEffect", .request, "publish_seen_ids_to_kafka_side_effect", Src.PublishSeenIdsToKafkaSideEffect, [[0, 0, 0, 0]], []⟩
def ServedCandidatesKafkaSideEffect : Component :=
  ⟨"ServedCandidatesKafkaSideEffect", .request, "served_candidates_kafka_side_effect", Src.ServedCandidatesKafkaSideEffect, [[1, 0, 0, 0], [0, 0, 0, 0]], []⟩
def ClientEventsKafkaSideEffect : Component :=
  ⟨"ClientEventsKafkaSideEffect", .request, "client_events_kafka_side_effect", Src.ClientEventsKafkaSideEffect, [[0, 0, 0]], []⟩
def ServedEventKafkaSideEffect : Component :=
  ⟨"ServedEventKafkaSideEffect", .request, "served_event_kafka_side_effect", Src.ServedEventKafkaSideEffect, [[1, 0, 0], [0, 0, 0, 0]], []⟩
def VideoCarouselCandidatesKafkaSideEffect : Component :=
  ⟨"VideoCarouselCandidatesKafkaSideEffect", .request, "video_carousel_candidates_kafka_side_effect", Src.VideoCarouselCandidatesKafkaSideEffect, [[0, 0, 0]], []⟩
def ResponseStatsSideEffect : Component :=
  ⟨"ResponseStatsSideEffect", .on, "side_effect", Src.defaultSideEffect, [], []⟩
def UpdatePastRequestTimestampsSideEffect : Component :=
  ⟨"UpdatePastRequestTimestampsSideEffect", .request, "update_past_request_timestamps_side_effect", Src.UpdatePastRequestTimestampsSideEffect, [[0, 0, 0, 0, 1, 0]], []⟩
def UpdateServedHistorySideEffect : Component :=
  ⟨"UpdateServedHistorySideEffect", .request, "update_served_history_side_effect", Src.UpdateServedHistorySideEffect, [[0, 0, 0]], []⟩
def TruncateServedHistorySideEffect : Component :=
  ⟨"TruncateServedHistorySideEffect", .request, "truncate_served_history_side_effect", Src.TruncateServedHistorySideEffect, [[1, 0, 0], [0, 0, 0, 0]], []⟩
def ServedSlateCacheSideEffect : Component :=
  ⟨"ServedSlateCacheSideEffect", .request, "phoenix_request_cache_side_effect", Src.ServedSlateCacheSideEffect, [[0, 0, 0]], []⟩
def FrameDismissalSideEffect : Component :=
  ⟨"FrameDismissalSideEffect", .offWithoutFrames, "frame_dismissal_side_effect", Src.FrameDismissalSideEffect, [], []⟩
def ScoringSequenceQueryHydrator : Component :=
  ⟨"ScoringSequenceQueryHydrator", .on, "scoring_sequence_query_hydrator", Src.ScoringSequenceQueryHydrator, [], []⟩
def ImmersiveScoringSequenceQueryHydrator : Component :=
  ⟨"ImmersiveScoringSequenceQueryHydrator", .off, "immersive_scoring_sequence_query_hydrator", Src.ImmersiveScoringSequenceQueryHydrator, [], []⟩
def RetrievalSequenceQueryHydrator : Component :=
  ⟨"RetrievalSequenceQueryHydrator", .on, "retrieval_sequence_query_hydrator", Src.RetrievalSequenceQueryHydrator, [], []⟩
def RecentViewsQueryHydrator : Component :=
  ⟨"RecentViewsQueryHydrator", .off, "recent_views_query_hydrator", Src.RecentViewsQueryHydrator, [], []⟩
def BlockedUserIdsQueryHydrator : Component :=
  ⟨"BlockedUserIdsQueryHydrator", .on, "query_hydrator", Src.defaultQueryHydrator, [], []⟩
def MutedUserIdsQueryHydrator : Component :=
  ⟨"MutedUserIdsQueryHydrator", .on, "query_hydrator", Src.defaultQueryHydrator, [], []⟩
def FollowedUserIdsQueryHydrator : Component :=
  ⟨"FollowedUserIdsQueryHydrator", .request, "followed_user_ids_query_hydrator", Src.FollowedUserIdsQueryHydrator, [[0, 0], [0, 0, 0]], []⟩
def SubscribedUserIdsQueryHydrator : Component :=
  ⟨"SubscribedUserIdsQueryHydrator", .on, "query_hydrator", Src.defaultQueryHydrator, [], []⟩
def CachedPostsQueryHydrator : Component :=
  ⟨"CachedPostsQueryHydrator", .on, "cached_posts_query_hydrator", Src.CachedPostsQueryHydrator, [], []⟩
def MutualFollowQueryHydrator : Component :=
  ⟨"MutualFollowQueryHydrator", .off, "mutual_follow_query_hydrator", Src.MutualFollowQueryHydrator, [], []⟩
def UnderstoodLanguagesQueryHydrator : Component :=
  ⟨"UnderstoodLanguagesQueryHydrator", .on, "understood_languages_query_hydrator", Src.UnderstoodLanguagesQueryHydrator, [], []⟩
def UserDemographicsQueryHydrator : Component :=
  ⟨"UserDemographicsQueryHydrator", .on, "user_demographics_query_hydrator", Src.UserDemographicsQueryHydrator, [], []⟩
def FollowedGrokTopicsQueryHydrator : Component :=
  ⟨"FollowedGrokTopicsQueryHydrator", .on, "followed_grok_topics_query_hydrator", Src.FollowedGrokTopicsQueryHydrator, [], []⟩
def FollowedStarterPacksQueryHydrator : Component :=
  ⟨"FollowedStarterPacksQueryHydrator", .on, "followed_starter_packs_query_hydrator", Src.FollowedStarterPacksQueryHydrator, [], []⟩
def UserInstalledAppsQueryHydrator : Component :=
  ⟨"UserInstalledAppsQueryHydrator", .on, "user_installed_apps_query_hydrator", Src.UserInstalledAppsQueryHydrator, [], []⟩
def VideoCarouselCtrModelQueryHydrator : Component :=
  ⟨"VideoCarouselCtrModelQueryHydrator", .off, "video_carousel_ctr_model_query_hydrator", Src.VideoCarouselCtrModelQueryHydrator, [], []⟩
def RecentSearchQueriesQueryHydrator : Component :=
  ⟨"RecentSearchQueriesQueryHydrator", .request, "recent_search_queries_query_hydrator", Src.RecentSearchQueriesQueryHydrator, [[1, 0, 0], [1, 0, 0, 0]], []⟩
def ExplicitEngagementSignalsQueryHydrator : Component :=
  ⟨"ExplicitEngagementSignalsQueryHydrator", .on, "explicit_engagement_signals_query_hydrator", Src.ExplicitEngagementSignalsQueryHydrator, [], []⟩
def ImplicitEngagementSignalsQueryHydrator : Component :=
  ⟨"ImplicitEngagementSignalsQueryHydrator", .on, "implicit_engagement_signals_query_hydrator", Src.ImplicitEngagementSignalsQueryHydrator, [], []⟩
def ImpressionBloomFilterQueryHydrator : Component :=
  ⟨"ImpressionBloomFilterQueryHydrator", .request, "impression_bloom_filter_query_hydrator", Src.ImpressionBloomFilterQueryHydrator, [[0, 0], [0, 0, 0]], []⟩
def CrossAccountSeenQueryHydrator : Component :=
  ⟨"CrossAccountSeenQueryHydrator", .request, "cross_account_seen_query_hydrator", Src.CrossAccountSeenQueryHydrator, [[1, 0, 0], [0, 1, 0, 0], [0, 0, 0], [0, 0, 0, 0]], []⟩
def IpQueryHydrator : Component :=
  ⟨"IpQueryHydrator", .request, "ip_query_hydrator", Src.IpQueryHydrator, [], [[0, 1, 0, 0], [0, 0, 1, 0, 0]]⟩
def VideoCarouselSeeLessOftenQueryHydrator : Component :=
  ⟨"VideoCarouselSeeLessOftenQueryHydrator", .off, "video_carousel_see_less_often_query_hydrator", Src.VideoCarouselSeeLessOftenQueryHydrator, [], []⟩
def VideoCarouselBackoffQueryHydrator : Component :=
  ⟨"VideoCarouselBackoffQueryHydrator", .off, "video_carousel_backoff_query_hydrator", Src.VideoCarouselBackoffQueryHydrator, [], []⟩
def VideoCarouselBackoffScheduleQueryHydrator : Component :=
  ⟨"VideoCarouselBackoffScheduleQueryHydrator", .off, "video_carousel_backoff_schedule_query_hydrator", Src.VideoCarouselBackoffScheduleQueryHydrator, [], []⟩
def VideoCarouselSeenQueryHydrator : Component :=
  ⟨"VideoCarouselSeenQueryHydrator", .off, "video_carousel_seen_query_hydrator", Src.VideoCarouselSeenQueryHydrator, [], []⟩
def UserInferredGenderQueryHydrator : Component :=
  ⟨"UserInferredGenderQueryHydrator", .on, "user_inferred_gender_query_hydrator", Src.UserInferredGenderQueryHydrator, [], []⟩
def UserNsfwConsumptionQueryHydrator : Component :=
  ⟨"UserNsfwConsumptionQueryHydrator", .off, "user_nsfw_consumption_query_hydrator", Src.UserNsfwConsumptionQueryHydrator, [], []⟩
def ThunderSource : Component :=
  ⟨"ThunderSource", .request, "thunder_source", Src.ThunderSource, [], [[0, 0, 0]]⟩
def PopularPostsSource : Component :=
  ⟨"PopularPostsSource", .request, "popular_posts_source", Src.PopularPostsSource, [], [[0, 0, 0, 0, 0]]⟩
def TweetMixerSource : Component :=
  ⟨"TweetMixerSource", .off, "tweet_mixer_source", Src.TweetMixerSource, [], []⟩
def SimclustersSource : Component :=
  ⟨"SimclustersSource", .request, "simclusters_source", Src.SimclustersSource, [[0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0]], []⟩
def PhoenixSource : Component :=
  ⟨"PhoenixSource", .request, "phoenix_source", Src.PhoenixSource, [[0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0]], []⟩
def PhoenixTopicsSource : Component :=
  ⟨"PhoenixTopicsSource", .request, "phoenix_topics_source", Src.PhoenixTopicsSource, [], [[0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]⟩
def PhoenixMOESource : Component :=
  ⟨"PhoenixMOESource", .off, "phoenix_moe_source", Src.PhoenixMOESource, [], []⟩
def PopularVideoSource : Component :=
  ⟨"PopularVideoSource", .off, "popular_video_source", Src.PopularVideoSource, [], []⟩
def SidSource : Component :=
  ⟨"SidSource", .off, "sid_source", Src.SidSource, [], []⟩
def CachedPostsSource : Component :=
  ⟨"CachedPostsSource", .request, "cached_posts_source", Src.CachedPostsSource, [[0, 0]], []⟩
def QuoteHydrator : Component :=
  ⟨"QuoteHydrator", .request, "quote_hydrator", Src.QuoteHydrator, [], [[0, 0, 0]]⟩
def CoreDataCandidateHydrator : Component :=
  ⟨"CoreDataCandidateHydrator", .request, "core_data_candidate_hydrator", Src.CoreDataCandidateHydrator, [], [[0, 0, 0]]⟩
def PhoenixReplyAncestorsHydrator : Component :=
  ⟨"PhoenixReplyAncestorsHydrator", .off, "phoenix_reply_ancestors_hydrator", Src.PhoenixReplyAncestorsHydrator, [], []⟩
def BidirectionalFollowHydrator : Component :=
  ⟨"BidirectionalFollowHydrator", .request, "bidirectional_follow_hydrator", Src.BidirectionalFollowHydrator, [], [[0, 1, 0, 0]]⟩
def SubscriptionHydrator : Component :=
  ⟨"SubscriptionHydrator", .request, "subscription_hydrator", Src.SubscriptionHydrator, [], [[0, 0, 0]]⟩
def MediaInfoHydrator : Component :=
  ⟨"MediaInfoHydrator", .request, "media_info_hydrator", Src.MediaInfoHydrator, [], [[0, 0, 0]]⟩
def BlockedByHydrator : Component :=
  ⟨"BlockedByHydrator", .request, "blocked_by_hydrator", Src.BlockedByHydrator, [], [[0, 0, 0]]⟩
def FilteredTopicsHydrator : Component :=
  ⟨"FilteredTopicsHydrator", .request, "filtered_topics_hydrator", Src.FilteredTopicsHydrator, [], [[0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩
def GizmoduckCandidateHydrator : Component :=
  ⟨"GizmoduckCandidateHydrator", .request, "gizmoduck_hydrator", Src.GizmoduckCandidateHydrator, [], [[0, 0, 0]]⟩
def LanguageCodeHydrator : Component :=
  ⟨"LanguageCodeHydrator", .request, "language_code_hydrator", Src.LanguageCodeHydrator, [], [[0, 0, 0]]⟩
def EngagementCountsHydrator : Component :=
  ⟨"EngagementCountsHydrator", .on, "engagement_counts_hydrator", Src.EngagementCountsHydrator, [], []⟩
def AuthorEngagementCountsHydrator : Component :=
  ⟨"AuthorEngagementCountsHydrator", .on, "author_engagement_counts_hydrator", Src.AuthorEngagementCountsHydrator, [], []⟩
def SemanticIdHydrator : Component :=
  ⟨"SemanticIdHydrator", .request, "semantic_id_hydrator", Src.SemanticIdHydrator, [], [[0, 0, 0, 0, 0]]⟩
def PostEngagersHydrator : Component :=
  ⟨"PostEngagersHydrator", .request, "post_engagers_hydrator", Src.PostEngagersHydrator, [[1, 0, 0, 0]], []⟩
def SoftNsfwLabelHydrator : Component :=
  ⟨"SoftNsfwLabelHydrator", .off, "soft_nsfw_label_hydrator", Src.SoftNsfwLabelHydrator, [], []⟩
def InNetworkCandidateHydrator : Component :=
  ⟨"InNetworkCandidateHydrator", .request, "in_network_candidate_hydrator", Src.InNetworkCandidateHydrator, [], [[0, 0, 0]]⟩
def DropDuplicatesFilter : Component :=
  ⟨"DropDuplicatesFilter", .on, "filter", Src.defaultFilter, [], []⟩
def ZeroFavCodivertFilter : Component :=
  ⟨"ZeroFavCodivertFilter", .off, "zero_fav_codivert_filter", Src.ZeroFavCodivertFilter, [], []⟩
def CoreDataHydrationFilter : Component :=
  ⟨"CoreDataHydrationFilter", .on, "filter", Src.defaultFilter, [], []⟩
def NewUserSoftNsfwFilter : Component :=
  ⟨"NewUserSoftNsfwFilter", .off, "new_user_soft_nsfw_filter", Src.NewUserSoftNsfwFilter, [[0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0, 0], [2, 0, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0]], []⟩
def NonNsfwConsumerSoftNsfwFilter : Component :=
  ⟨"NonNsfwConsumerSoftNsfwFilter", .off, "non_nsfw_consumer_soft_nsfw_filter", Src.NonNsfwConsumerSoftNsfwFilter, [], []⟩
def AgeFilter : Component :=
  ⟨"AgeFilter", .on, "filter", Src.defaultFilter, [], []⟩
def SelfTweetFilter : Component :=
  ⟨"SelfTweetFilter", .on, "filter", Src.defaultFilter, [], []⟩
def OONRetweetReplyFilter : Component :=
  ⟨"OONRetweetReplyFilter", .on, "filter", Src.defaultFilter, [], []⟩
def OONNsfwSimclustersFilter : Component :=
  ⟨"OONNsfwSimclustersFilter", .on, "oon_nsfw_simclusters_filter", Src.OONNsfwSimclustersFilter, [], []⟩
def RetweetDeduplicationFilter : Component :=
  ⟨"RetweetDeduplicationFilter", .on, "filter", Src.defaultFilter, [], []⟩
def IneligibleSubscriptionFilter : Component :=
  ⟨"IneligibleSubscriptionFilter", .on, "filter", Src.defaultFilter, [], []⟩
def PreviouslySeenPostsFilter : Component :=
  ⟨"PreviouslySeenPostsFilter", .on, "filter", Src.defaultFilter, [], []⟩
def PreviouslySeenPostsBackupFilter : Component :=
  ⟨"PreviouslySeenPostsBackupFilter", .on, "filter", Src.defaultFilter, [], []⟩
def PreviouslyServedPostsFilter : Component :=
  ⟨"PreviouslyServedPostsFilter", .on, "previously_served_posts_filter", Src.PreviouslyServedPostsFilter, [], []⟩
def ViewerMutedKeywordFilter : Component :=
  ⟨"ViewerMutedKeywordFilter", .on, "filter", Src.defaultFilter, [], []⟩
def AuthorSocialgraphFilter : Component :=
  ⟨"AuthorSocialgraphFilter", .on, "filter", Src.defaultFilter, [], []⟩
def VideoFilter : Component :=
  ⟨"VideoFilter", .request, "video_filter", Src.VideoFilter, [[0, 0]], []⟩
def TopicIdsFilter : Component :=
  ⟨"TopicIdsFilter", .request, "topic_ids_filter", Src.TopicIdsFilter, [], [[0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩
def NewUserMinEngagementFilter : Component :=
  ⟨"NewUserMinEngagementFilter", .off, "new_user_min_engagement_filter", Src.NewUserMinEngagementFilter, [], []⟩
def InventoryHoldoutFilter : Component :=
  ⟨"InventoryHoldoutFilter", .off, "inventory_holdout_filter", Src.InventoryHoldoutFilter, [], []⟩
def FavHoldoutFilter : Component :=
  ⟨"FavHoldoutFilter", .off, "fav_holdout_filter", Src.FavHoldoutFilter, [], []⟩
def FairShareRankingFilter : Component :=
  ⟨"FairShareRankingFilter", .request, "fair_share_ranking_filter", Src.FairShareRankingFilter, [], [[1, 0, 0, 0, 0]]⟩
def PhoenixScorer : Component :=
  ⟨"PhoenixScorer", .request, "phoenix_scorer", Src.PhoenixScorer, [], [[0, 0, 0, 1, 0, 0, 0]]⟩
def ImmersiveVideoScorer : Component :=
  ⟨"ImmersiveVideoScorer", .off, "immersive_video_scorer", Src.ImmersiveVideoScorer, [], []⟩
def VMRanker : Component :=
  ⟨"VMRanker", .on, "vm_ranker", Src.VMRanker, [], []⟩
def PageDecodeRerankScorer : Component :=
  ⟨"PageDecodeRerankScorer", .off, "page_decode_rerank_scorer", Src.PageDecodeRerankScorer, [], []⟩
def PageRlExplorationScorer : Component :=
  ⟨"PageRlExplorationScorer", .off, "page_rl_exploration_scorer", Src.PageRlExplorationScorer, [], []⟩
def TopKScoreSelector : Component :=
  ⟨"TopKScoreSelector", .on, "selector", Src.defaultSelector, [], []⟩
def VFCandidateHydrator : Component :=
  ⟨"VFCandidateHydrator", .on, "hydrator", Src.defaultHydrator, [], []⟩
def AdsBrandSafetyVfHydrator : Component :=
  ⟨"AdsBrandSafetyVfHydrator", .on, "hydrator", Src.defaultHydrator, [], []⟩
def TweetTypeMetricsHydrator : Component :=
  ⟨"TweetTypeMetricsHydrator", .on, "hydrator", Src.defaultHydrator, [], []⟩
def FollowingRepliedUsersHydrator : Component :=
  ⟨"FollowingRepliedUsersHydrator", .off, "following_replied_users_hydrator", Src.FollowingRepliedUsersHydrator, [], []⟩
def MutualFollowJaccardHydrator : Component :=
  ⟨"MutualFollowJaccardHydrator", .off, "mutual_follow_jaccard_hydrator", Src.MutualFollowJaccardHydrator, [], []⟩
def TopicFeedbackContextHydrator : Component :=
  ⟨"TopicFeedbackContextHydrator", .off, "topic_feedback_context_hydrator", Src.TopicFeedbackContextHydrator, [], []⟩
def AiTrendFeedbackContextHydrator : Component :=
  ⟨"AiTrendFeedbackContextHydrator", .off, "ai_trend_feedback_context_hydrator", Src.AiTrendFeedbackContextHydrator, [], []⟩
def VideoMediaHydrator : Component :=
  ⟨"VideoMediaHydrator", .off, "video_media_hydrator", Src.VideoMediaHydrator, [], []⟩
def VideoEmbeddingHydrator : Component :=
  ⟨"VideoEmbeddingHydrator", .off, "video_embedding_hydrator", Src.VideoEmbeddingHydrator, [], []⟩
def AncestorVideoHydrator : Component :=
  ⟨"AncestorVideoHydrator", .request, "ancestor_video_hydrator", Src.AncestorVideoHydrator, [[0, 0]], []⟩
def ImmersiveAuthorEngagementCountsHydrator : Component :=
  ⟨"ImmersiveAuthorEngagementCountsHydrator", .on, "immersive_author_engagement_counts_hydrator", Src.ImmersiveAuthorEngagementCountsHydrator, [], []⟩
def ImmersivePostEngagementCountsHydrator : Component :=
  ⟨"ImmersivePostEngagementCountsHydrator", .on, "immersive_post_engagement_counts_hydrator", Src.ImmersivePostEngagementCountsHydrator, [], []⟩
def VFFilter : Component :=
  ⟨"VFFilter", .on, "filter", Src.defaultFilter, [], []⟩
def AncillaryVFFilter : Component :=
  ⟨"AncillaryVFFilter", .on, "filter", Src.defaultFilter, [], []⟩
def AncestorVideoFilter : Component :=
  ⟨"AncestorVideoFilter", .request, "ancestor_video_filter", Src.AncestorVideoFilter, [[0, 0]], []⟩
def DedupConversationFilter : Component :=
  ⟨"DedupConversationFilter", .on, "filter", Src.defaultFilter, [], []⟩
def VideoCarouselFilter : Component :=
  ⟨"VideoCarouselFilter", .off, "video_carousel_filter", Src.VideoCarouselFilter, [], []⟩
def PhoenixExperimentsSideEffect : Component :=
  ⟨"PhoenixExperimentsSideEffect", .request, "phoenix_experiments_side_effect", Src.PhoenixExperimentsSideEffect, [[0, 0, 0]], []⟩
def RerankingKafkaSideEffect : Component :=
  ⟨"RerankingKafkaSideEffect", .request, "reranking_kafka_side_effect", Src.RerankingKafkaSideEffect, [[1, 0, 0], [0, 0, 0]], []⟩
def RetrievalCandidatesKafkaSideEffect : Component :=
  ⟨"RetrievalCandidatesKafkaSideEffect", .request, "retrieval_candidates_kafka_side_effect", Src.RetrievalCandidatesKafkaSideEffect, [[1, 0, 0], [0, 0, 0, 0, 0]], []⟩
def RedisPostCandidateCacheSideEffect : Component :=
  ⟨"RedisPostCandidateCacheSideEffect", .request, "redis_post_candidate_cache_side_effect", Src.RedisPostCandidateCacheSideEffect, [[0, 0, 0]], []⟩
def ScoredStatsSideEffect : Component :=
  ⟨"ScoredStatsSideEffect", .on, "scored_stats_side_effect", Src.ScoredStatsSideEffect, [], []⟩
def ResponseDiversityStatsSideEffect : Component :=
  ⟨"ResponseDiversityStatsSideEffect", .on, "side_effect", Src.defaultSideEffect, [], []⟩
def SerendipityStatsSideEffect : Component :=
  ⟨"SerendipityStatsSideEffect", .on, "side_effect", Src.defaultSideEffect, [], []⟩
def AuthorServedMetricsSideEffect : Component :=
  ⟨"AuthorServedMetricsSideEffect", .on, "side_effect", Src.defaultSideEffect, [], []⟩
def MutualFollowStatsSideEffect : Component :=
  ⟨"MutualFollowStatsSideEffect", .off, "mutual_follow_stats_side_effect", Src.MutualFollowStatsSideEffect, [], []⟩
def DebugSideEffect : Component :=
  ⟨"DebugSideEffect", .on, "side_effect", Src.defaultSideEffect, [], []⟩
def PhoenixRequestCacheSideEffect : Component :=
  ⟨"PhoenixRequestCacheSideEffect", .request, "phoenix_request_cache_side_effect", Src.PhoenixRequestCacheSideEffect, [[0, 0, 0]], []⟩
def TeacherScoreSideEffect : Component :=
  ⟨"TeacherScoreSideEffect", .request, "teacher_score_side_effect", Src.TeacherScoreSideEffect, [[0, 0, 0, 1, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0]], []⟩
def RecordDeviceAccountSideEffect : Component :=
  ⟨"RecordDeviceAccountSideEffect", .request, "record_device_account_side_effect", Src.RecordDeviceAccountSideEffect, [[1, 0, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0]], []⟩
def ReverseChronPostsSource : Component :=
  ⟨"ReverseChronPostsSource", .request, "reverse_chron_posts_source", Src.ReverseChronPostsSource, [], [[0, 0, 0, 0], [0, 0, 0, 0, 0]]⟩
def InvalidConversationModuleFilter : Component :=
  ⟨"InvalidConversationModuleFilter", .on, "filter", Src.defaultFilter, [], []⟩
def FollowingBlenderSelector : Component :=
  ⟨"FollowingBlenderSelector", .on, "selector", Src.defaultSelector, [], []⟩
def FollowingNightOwlSource : Component :=
  ⟨"FollowingNightOwlSource", .request, "following_night_owl_source", Src.FollowingNightOwlSource, [], [[0, 0, 0], [0, 0, 0, 0]]⟩
def ConversationGapAncestorHydrator : Component :=
  ⟨"ConversationGapAncestorHydrator", .on, "hydrator", Src.defaultHydrator, [], []⟩
def QuotedPostTextHydrator : Component :=
  ⟨"QuotedPostTextHydrator", .request, "quoted_post_text_hydrator", Src.QuotedPostTextHydrator, [], [[0, 0, 0], [0, 0, 0, 0]]⟩
def FollowingRetweetDeduplicationFilter : Component :=
  ⟨"FollowingRetweetDeduplicationFilter", .on, "filter", Src.defaultFilter, [], []⟩
def FollowingViewerMutedKeywordFilter : Component :=
  ⟨"FollowingViewerMutedKeywordFilter", .on, "filter", Src.defaultFilter, [], []⟩
def SelfReplyChainFilter : Component :=
  ⟨"SelfReplyChainFilter", .on, "filter", Src.defaultFilter, [], []⟩
def PassthroughSelector : Component :=
  ⟨"PassthroughSelector", .on, "selector", Src.defaultSelector, [], []⟩
def FollowingBlockedByHydrator : Component :=
  ⟨"FollowingBlockedByHydrator", .on, "hydrator", Src.defaultTwoPhaseHydrator, [], []⟩
def VFFollowingCandidateHydrator : Component :=
  ⟨"VFFollowingCandidateHydrator", .on, "hydrator", Src.defaultTwoPhaseHydrator, [], []⟩
def SeedCandidatesSource : Component :=
  ⟨"SeedCandidatesSource", .request, "seed_candidates_source", Src.SeedCandidatesSource, [], [[0, 0, 0], [0, 0, 0, 0]]⟩
def PhoenixScoresRankingScorer : Component :=
  ⟨"PhoenixScoresRankingScorer", .on, "phoenix_scores_ranking_scorer", Src.PhoenixScoresRankingScorer, [], []⟩
def ResultSizeFilter : Component :=
  ⟨"ResultSizeFilter", .on, "filter", Src.defaultFilter, [], []⟩
end Component

open Component in
/-- Pipeline, stage and components, in order. -/
def wiring : List (String × List (String × List Component)) := [
  ("ForYouCandidatePipeline", [
    ("query_hydrators", [
      ServedHistoryQueryHydrator, PastRequestTimestampsQueryHydrator, FrameDismissalQueryHydrator,
      UnderTheHoodSettingQueryHydrator, AdsUserStateQueryHydrator]),
    ("dependent_query_hydrators", [
      VideoCarouselTapperQueryHydrator]),
    ("sources", [
      ScoredPostsSource, AdsSource, WhoToFollowSource, PromptsSource, PushToHomeSource,
      JetfuelFrameSource, JetfuelDirectFrameSource, FeedSurveySource]),
    ("filters", [
      OrganicSameAuthorAdFilter, PushToHomeDedupFilter]),
    ("selector", [
      BlenderSelector]),
    ("post_selection_filters", [
      AdAdjacentServedFilter]),
    ("side_effects", [
      AdsInjectionLoggingSideEffect, FunnelTraceSideEffect, ServedAdHistoryCacheSideEffect,
      PublishSeenIdsToKafkaSideEffect, ServedCandidatesKafkaSideEffect, ClientEventsKafkaSideEffect,
      ServedEventKafkaSideEffect, VideoCarouselCandidatesKafkaSideEffect, ResponseStatsSideEffect,
      UpdatePastRequestTimestampsSideEffect, UpdateServedHistorySideEffect,
      TruncateServedHistorySideEffect, ServedSlateCacheSideEffect, FrameDismissalSideEffect])]),
  ("PhoenixCandidatePipeline", [
    ("query_hydrators", [
      ScoringSequenceQueryHydrator, ImmersiveScoringSequenceQueryHydrator,
      RetrievalSequenceQueryHydrator, RecentViewsQueryHydrator, BlockedUserIdsQueryHydrator,
      MutedUserIdsQueryHydrator, FollowedUserIdsQueryHydrator, SubscribedUserIdsQueryHydrator,
      CachedPostsQueryHydrator, MutualFollowQueryHydrator, UnderstoodLanguagesQueryHydrator,
      UserDemographicsQueryHydrator, FollowedGrokTopicsQueryHydrator,
      FollowedStarterPacksQueryHydrator, UserInstalledAppsQueryHydrator,
      VideoCarouselCtrModelQueryHydrator, RecentSearchQueriesQueryHydrator,
      ExplicitEngagementSignalsQueryHydrator, ImplicitEngagementSignalsQueryHydrator,
      ImpressionBloomFilterQueryHydrator, CrossAccountSeenQueryHydrator, IpQueryHydrator,
      VideoCarouselSeeLessOftenQueryHydrator, VideoCarouselBackoffQueryHydrator,
      VideoCarouselBackoffScheduleQueryHydrator, VideoCarouselSeenQueryHydrator,
      UserInferredGenderQueryHydrator, UserNsfwConsumptionQueryHydrator]),
    ("sources", [
      ThunderSource, PopularPostsSource, TweetMixerSource, SimclustersSource, PhoenixSource,
      PhoenixTopicsSource, PhoenixMOESource, PopularVideoSource, SidSource, CachedPostsSource]),
    ("hydrators", [
      QuoteHydrator, CoreDataCandidateHydrator, PhoenixReplyAncestorsHydrator,
      BidirectionalFollowHydrator, SubscriptionHydrator, MediaInfoHydrator, BlockedByHydrator,
      FilteredTopicsHydrator, GizmoduckCandidateHydrator, LanguageCodeHydrator,
      EngagementCountsHydrator, AuthorEngagementCountsHydrator, SemanticIdHydrator,
      PostEngagersHydrator, SoftNsfwLabelHydrator, InNetworkCandidateHydrator]),
    ("filters", [
      DropDuplicatesFilter, ZeroFavCodivertFilter, CoreDataHydrationFilter, NewUserSoftNsfwFilter,
      NonNsfwConsumerSoftNsfwFilter, AgeFilter, SelfTweetFilter, OONRetweetReplyFilter,
      OONNsfwSimclustersFilter, RetweetDeduplicationFilter, IneligibleSubscriptionFilter,
      PreviouslySeenPostsFilter, PreviouslySeenPostsBackupFilter, PreviouslyServedPostsFilter,
      ViewerMutedKeywordFilter, AuthorSocialgraphFilter, VideoFilter, TopicIdsFilter,
      NewUserMinEngagementFilter, InventoryHoldoutFilter, FavHoldoutFilter, FairShareRankingFilter]),
    ("scorers", [
      PhoenixScorer, ImmersiveVideoScorer, VMRanker, PageDecodeRerankScorer, PageRlExplorationScorer]),
    ("selector", [
      TopKScoreSelector]),
    ("post_selection_hydrators", [
      VFCandidateHydrator, AdsBrandSafetyVfHydrator, TweetTypeMetricsHydrator,
      FollowingRepliedUsersHydrator, MutualFollowJaccardHydrator, TopicFeedbackContextHydrator,
      AiTrendFeedbackContextHydrator, VideoMediaHydrator, VideoEmbeddingHydrator,
      AncestorVideoHydrator, ImmersiveAuthorEngagementCountsHydrator,
      ImmersivePostEngagementCountsHydrator]),
    ("post_selection_filters", [
      VFFilter, AncillaryVFFilter, AncestorVideoFilter, DedupConversationFilter, VideoCarouselFilter]),
    ("side_effects", [
      PhoenixExperimentsSideEffect, RerankingKafkaSideEffect, RetrievalCandidatesKafkaSideEffect,
      RedisPostCandidateCacheSideEffect, ScoredStatsSideEffect, ResponseDiversityStatsSideEffect,
      SerendipityStatsSideEffect, AuthorServedMetricsSideEffect, MutualFollowStatsSideEffect,
      DebugSideEffect, PhoenixRequestCacheSideEffect, TeacherScoreSideEffect,
      RecordDeviceAccountSideEffect])]),
  ("RankedFollowingCandidatePipeline", [
    ("query_hydrators", [
      ServedHistoryQueryHydrator, PastRequestTimestampsQueryHydrator]),
    ("sources", [
      ScoredPostsSource, AdsSource]),
    ("filters", [
      OrganicSameAuthorAdFilter]),
    ("selector", [
      BlenderSelector]),
    ("side_effects", [
      AdsInjectionLoggingSideEffect, FunnelTraceSideEffect, ServedAdHistoryCacheSideEffect,
      PublishSeenIdsToKafkaSideEffect, ServedCandidatesKafkaSideEffect, ClientEventsKafkaSideEffect,
      ServedEventKafkaSideEffect, ResponseStatsSideEffect, UpdatePastRequestTimestampsSideEffect,
      UpdateServedHistorySideEffect, TruncateServedHistorySideEffect, ServedSlateCacheSideEffect])]),
  ("FollowingCandidatePipeline", [
    ("query_hydrators", [
      ServedHistoryQueryHydrator, PastRequestTimestampsQueryHydrator, FollowedUserIdsQueryHydrator]),
    ("sources", [
      ReverseChronPostsSource, AdsSource, WhoToFollowSource, PromptsSource]),
    ("filters", [
      OrganicSameAuthorAdFilter, InvalidConversationModuleFilter]),
    ("selector", [
      FollowingBlenderSelector]),
    ("side_effects", [
      AdsInjectionLoggingSideEffect, FunnelTraceSideEffect, ServedAdHistoryCacheSideEffect,
      PublishSeenIdsToKafkaSideEffect, ServedCandidatesKafkaSideEffect, ClientEventsKafkaSideEffect,
      ServedEventKafkaSideEffect, ResponseStatsSideEffect, UpdatePastRequestTimestampsSideEffect,
      UpdateServedHistorySideEffect, TruncateServedHistorySideEffect])]),
  ("ReverseChronPostsPipeline", [
    ("sources", [
      FollowingNightOwlSource]),
    ("hydrators", [
      CoreDataCandidateHydrator, ConversationGapAncestorHydrator, QuotedPostTextHydrator]),
    ("filters", [
      FollowingRetweetDeduplicationFilter, FollowingViewerMutedKeywordFilter, SelfReplyChainFilter]),
    ("selector", [
      PassthroughSelector]),
    ("post_selection_hydrators", [
      FollowingBlockedByHydrator, VFFollowingCandidateHydrator, AdsBrandSafetyVfHydrator,
      TweetTypeMetricsHydrator]),
    ("post_selection_filters", [
      AuthorSocialgraphFilter, VFFilter, AncillaryVFFilter])]),
  ("PhoenixScoresPipeline", [
    ("query_hydrators", [
      ScoringSequenceQueryHydrator, FollowedUserIdsQueryHydrator, UserDemographicsQueryHydrator,
      UserInferredGenderQueryHydrator, FollowedGrokTopicsQueryHydrator,
      FollowedStarterPacksQueryHydrator, UserInstalledAppsQueryHydrator,
      RecentSearchQueriesQueryHydrator, IpQueryHydrator]),
    ("sources", [
      SeedCandidatesSource]),
    ("hydrators", [
      CoreDataCandidateHydrator, InNetworkCandidateHydrator, GizmoduckCandidateHydrator,
      MediaInfoHydrator, LanguageCodeHydrator, QuoteHydrator, SemanticIdHydrator]),
    ("filters", [
      CoreDataHydrationFilter, FairShareRankingFilter]),
    ("scorers", [
      PhoenixScorer, PhoenixScoresRankingScorer]),
    ("selector", [
      PassthroughSelector]),
    ("post_selection_filters", [
      ResultSizeFilter]),
    ("side_effects", [
      ScoredStatsSideEffect])])]

/-- On, request and off in each pipeline, counted from Inventory/pipelines.json. -/
def totals : List (String × Nat × Nat × Nat) := [
  ("ForYouCandidatePipeline", 7, 16, 9), ("PhoenixCandidatePipeline", 44, 36, 32),
  ("RankedFollowingCandidatePipeline", 6, 12, 0), ("FollowingCandidatePipeline", 7, 14, 0),
  ("ReverseChronPostsPipeline", 12, 3, 0), ("PhoenixScoresPipeline", 11, 13, 0)]
-- END GENERATED

def bodyOf : Rs → Rs
  | .fn _ _ _ b => b
  | _ => .brk

def look {α} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, v) :: s => if y = x then some v else look x s

/-- The default in the `param!` list that `p` names. -/
def defaultIn (p : String) : Rs → Option V
  | .cons (.feature x _ d) r => if x = p then some (.lit d) else defaultIn p r
  | _ => none

def published (p : String) : Option V :=
  let cs := p.toList
  defaultIn (if cs.take 8 = "params::".toList then String.ofList (cs.drop 8) else p) Src.readParams

def helperIn (φ f : String) : List (String × String × String × Rs) → Option (String × Rs)
  | [] => none
  | (χ, g, ψ, e) :: r => if g = f ∧ χ = φ then some (ψ, bodyOf e) else helperIn φ f r

def ctx : Ctx where
  defaults := published
  helper φ f := helperIn φ f helpers
  method m := (look m methods).map bodyOf
  given _ := false

/-- The published program, given that no frame passes `candidates_in`. -/
def noFrames : Ctx :=
  { ctx with given := fun f => f = "candidates_in" || f = "frames::eligible" }

/-- The published program with one switch changed. -/
def flip (x : String) (b : Bool) : Ctx :=
  { ctx with defaults := fun p => if p = x then some (.ofBool b) else ctx.defaults p }

def depth : Nat := 60

/-- What `enable` returns when the oracle answers `ρ`. `none` means that its text leaves
the fragment. -/
def enabled (C : Ctx) (ρ : List Nat → V) (c : Component) : Option Bool :=
  match (eval C ρ depth c.file [] [("query", .query)] (bodyOf c.enable)).finish with
  | .val (.lit (.bool b)) => some b
  | _ => none

/-- The claim that `at_defaults` makes. -/
def Holds (c : Component) : Prop :=
  match c.state with
  | .on => ∀ ρ, enabled ctx ρ c = some true
  | .off => ∀ ρ, enabled ctx ρ c = some false
  | .request => (∃ ρ, enabled ctx ρ c = some true) ∧ ∃ ρ, enabled ctx ρ c = some false
  | .offWithoutFrames => ∀ ρ, enabled noFrames ρ c = some false

/-- The answer that every oracle gives, if `poss` finds one. -/
def settled (C : Ctx) (c : Component) : Option Bool :=
  match (poss C depth c.file [("query", .one .query)] (bodyOf c.enable)).finish with
  | ⟨.one (.lit (.bool b)), _, false⟩ => some b
  | _ => none

theorem settled_sound {C : Ctx} {c : Component} {b : Bool} (h : settled C c = some b)
    (ρ : List Nat → V) : enabled C ρ c = some b := by
  have key := AO.finish_has (poss_sound C ρ depth c.file [] [("query", .one .query)]
    [("query", .query)] (bodyOf c.enable) ⟨rfl, rfl, trivial⟩)
  unfold settled at h
  unfold enabled
  split at h
  · rename_i r _ hp
    rw [hp] at key
    cases h
    generalize eval C ρ depth c.file [] [("query", .query)] (bodyOf c.enable) = o at key ⊢
    cases o with
    | val v => rw [show v = _ from key]; rfl
    | ret v => rw [show v = _ from key]; rfl
    | stuck => simp [O.finish, AO.has] at key
  · simp at h

/-- The oracle that answers `true` at the listed places and `false` elsewhere. -/
def trueAt (ps : List (List Nat)) (π : List Nat) : V := .ofBool (ps.contains π)

def check (c : Component) : Bool :=
  match c.state with
  | .on => settled ctx c = some true
  | .off => settled ctx c = some false
  | .request => enabled ctx (trueAt c.yes) c = some true && enabled ctx (trueAt c.no) c = some false
  | .offWithoutFrames => settled noFrames c = some false

theorem check_sound {c : Component} (h : check c = true) : Holds c := by
  unfold check at h
  unfold Holds
  split at h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · exact settled_sound h
  · exact settled_sound h
  · exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩
  · exact settled_sound h

/-- Every component of every pipeline has the state that the manifest gives it. -/
theorem wiring_holds : ∀ p ∈ wiring, ∀ s ∈ p.2, ∀ c ∈ s.2, Holds c := by
  have h : (wiring.all fun p => p.2.all fun s => s.2.all check) = true := by decide +kernel
  simp only [List.all_eq_true] at h
  exact fun p hp s hs c hc => check_sound (h p hp s hs c hc)

/-! ## Named cases -/

theorem new_user_soft_nsfw_off (ρ : List Nat → V) :
    enabled ctx ρ .NewUserSoftNsfwFilter = some false :=
  settled_sound (by decide +kernel) ρ

theorem previously_served_on (ρ : List Nat → V) :
    enabled ctx ρ .PreviouslyServedPostsFilter = some true :=
  settled_sound (by decide +kernel) ρ

-- The switches matter. Changing one default undoes each result.
theorem new_user_needs_switch :
    ∃ ρ, enabled (flip "EnableNewUserSoftNsfwFilter" true) ρ .NewUserSoftNsfwFilter = some true :=
  ⟨trueAt Component.NewUserSoftNsfwFilter.yes, by decide +kernel⟩

theorem previously_served_needs_switch :
    ∃ ρ, enabled (flip "EnableServedFilterAllRequests" false) ρ .PreviouslyServedPostsFilter =
      some false :=
  ⟨trueAt [], by decide +kernel⟩

/-! ## Jetfuel frames

`frames::candidates_in` uses `impl Trait + 'a` and `move`, which the parser does not read.
The four components that depend on it are off if it returns nothing. That it returns
nothing at the defaults is a theorem about a transcription. `checks/Activation.py`
compiles the upstream catalog and compares. -/

theorem master_switch_off : published "EnableJetfuelFrames" = some (.ofBool false) := by decide +kernel

theorem frames_off (ρ : List Nat → V) :
    enabled noFrames ρ .JetfuelFrameSource = some false ∧
    enabled noFrames ρ .JetfuelDirectFrameSource = some false ∧
    enabled noFrames ρ .FrameDismissalQueryHydrator = some false ∧
    enabled noFrames ρ .FrameDismissalSideEffect = some false :=
  ⟨settled_sound (by decide +kernel) ρ, settled_sound (by decide +kernel) ρ,
   settled_sound (by decide +kernel) ρ, settled_sound (by decide +kernel) ρ⟩

section
variable {Timeline Frame : Type} (jetfuelEnabled : Bool) (surfaceMatches enabledFor : Timeline → Bool)
  (frames : Timeline → List Frame) (emits frameEnabled fatigued : Frame → Bool)

/-- `candidates_in`, with the query applied to each test. -/
def candidatesIn (timelines : List Timeline) : List Frame :=
  ((timelines.filter fun t => jetfuelEnabled && surfaceMatches t && enabledFor t).flatMap frames).filter
    fun f => emits f && frameEnabled f

/-- `eligible_in` -/
def eligibleIn (timelines : List Timeline) : List Frame :=
  (candidatesIn jetfuelEnabled surfaceMatches enabledFor frames emits frameEnabled timelines).filter
    (!fatigued ·)

theorem no_frames_without_master_switch (h : jetfuelEnabled = false) (timelines : List Timeline) :
    candidatesIn jetfuelEnabled surfaceMatches enabledFor frames emits frameEnabled timelines = [] ∧
    eligibleIn jetfuelEnabled surfaceMatches enabledFor frames emits frameEnabled fatigued timelines = [] := by
  simp [candidatesIn, eligibleIn, h]
end

/-! ## Counts -/

/-- How many components are on, left to the request, and off. -/
def tally (cs : List Component) : Nat × Nat × Nat :=
  let ss := cs.map (·.state)
  (ss.count .on, ss.count .request, ss.count .off + ss.count .offWithoutFrames)

def phoenix (stage : String) : List Component :=
  ((look "PhoenixCandidatePipeline" wiring).bind (look stage)).getD []

def named (s : State) (cs : List Component) : List String :=
  (cs.filter (·.state = s)).map (·.name)

/-- The 22 filters before scoring: thirteen on, three left to the request, six off. -/
theorem phoenix_filters :
    tally (phoenix "filters") = (13, 3, 6) ∧
    named .off (phoenix "filters") =
      ["ZeroFavCodivertFilter", "NewUserSoftNsfwFilter", "NonNsfwConsumerSoftNsfwFilter",
       "NewUserMinEngagementFilter", "InventoryHoldoutFilter", "FavHoldoutFilter"] ∧
    named .request (phoenix "filters") = ["VideoFilter", "TopicIdsFilter", "FairShareRankingFilter"] := by
  decide +kernel

/-- The ten retrieval sources: none always on, six left to the request, four off. -/
theorem phoenix_sources : tally (phoenix "sources") = (0, 6, 4) := by decide +kernel

/-- Totals for each pipeline: on, request, off. -/
theorem pipeline_totals : (wiring.map fun p => (p.1, tally (p.2.flatMap (·.2)))) = totals := by
  decide +kernel

end Activation
