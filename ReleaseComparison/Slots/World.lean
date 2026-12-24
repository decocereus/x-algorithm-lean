import ReleaseComparison.Ads.Load

/-!
**One request in two releases.** `paired ds c` is an outside world for the text of `BlenderSelector`. The request is `c`, and each switch answers what the declarations `ds` say. The load of the ads is not written down:
`UserAdLoad::for_request` is run from its text (`withLoad`). So `paired dec18 c` and `paired dec23 c` have the same request, the same request ID, the same rule for neighbours and the same hash. Only the declared defaults differ
(`same_world`, `three_switches`).

Posts and ads are those of `BlenderProof.Small`. Here the floats are not made up. A number `x` is counted as `x * 2^53`. That is exact for every float of this path: whole numbers, the hash, and `86 as f64 / 100.0`, which lies between
1/2 and 1, where the floats of 64 bits are exactly the multiples of `2^-53`. `unitHash` is `unit_hash` of `user_load.rs`, written again in Lean. The text of that function is not run here. `check.py` compares the lists with the compiled Rust.
-/
namespace ReleaseComparison.Slots
open Bridge (Rs)
open ServerProof (Query)
open BlenderProof (Val Reads Res nat opt runSelector published)
open BlenderProof.Small (Thing I line)
open LoadProof (withLoad loadOf Viewer)
open ReleaseComparison.Ads (dec18 dec23 declaredBy names23 names_same same_defaults Case Configured Shows)

/-- `unit_hash(seed, slot)` of `user_load.rs`, times `2^53`. Products and the sum wrap at `2^64`. -/
def unitHash (seed slot : Nat) : Nat :=
  let a := seed ^^^ ((slot + 1) * 0x9E3779B97F4A7C15 % 2 ^ 64)
  let b := (a ^^^ (a >>> 30)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
  let c := (b ^^^ (b >>> 27)) * 0x94D049BB133111EB % 2 ^ 64
  (c ^^^ (c >>> 31)) >>> 11

/-- The fields of the request `c`. -/
def asked (c : Case) (f : String) : Val Thing := match f with
  | "params" => .struct "Params" []
  | "request_type" => .tag (ServerProof.typeTag c.type)
  | "is_bottom_request" => .bool c.bottom
  | "request_id" => nat c.id
  | "user_id" => nat 0
  | "subscription_level" => opt (c.level.map .tag)
  | "user_demographics" => opt (c.state.map fun n => .struct "UserDemographics" [("user_state", .int n true)])
  | _ => .unit

/-- **What both releases have in common**: the request, the fields of the ads, the rules that are outside of the texts, the hash, and the floats. Of the float operations only the two that the load needs are
written out. -/
def shared (c : Case) : Reads Thing := { BlenderProof.Small.reads {} with
  field := fun v f => match v with
    | .query _ => asked c f
    | _ => BlenderProof.Small.field v f
  function := fun f as => match f, as with
    | "unit_hash", [.int a _, .int b _] => .flt (unitHash a.toNat b.toNat) true
    | _, _ => (BlenderProof.Small.reads {}).function f as
  literal := fun m e => m * 2 ^ 53 / 10 ^ e
  float := fun op _ a b => if op = "of" then a * 2 ^ 53 else if op = "/" then (2 * (a * 2 ^ 53) + b) / (2 * b) else 0 }

/-- The same with the switches at their declared defaults. -/
def switched (ds : Rs) (c : Case) : Reads Thing := { shared c with
  method := fun m v as => match m, v, as with
    | "get", .struct "Params" _, [.tag p] => match declaredBy ds (shared c) p with | .ok v => v | .error _ => .unit
    | _, _, _ => BlenderProof.Small.method {} m v as }

/-- **The world of the selector in a release**, with the load from the text of `for_request`. -/
def paired (ds : Rs) (c : Case) : Reads Thing := withLoad (switched ds c)

/-- **Before the load is run, the two worlds differ in the answers of the switches alone.** -/
theorem same_world (c : Case) : switched dec18 c = { switched dec23 c with method := (switched dec18 c).method } := rfl

/-- **And only in three of them.** -/
theorem three_switches (c : Case) (p : String) (m : p ∈ LoadProof.names dec18) (h : p ∉ ["AdsUserStateKeepPct", "AdsUserStateSpacing", "AdsUserStateFirstAdAfterPosts"]) (fs : List (String × Val Thing)) :
    (switched dec23 c).method "get" (.struct "Params" fs) [.tag p] = (switched dec18 c).method "get" (.struct "Params" fs) [.tag p] := by
  show (match declaredBy dec23 (shared c) p with | .ok v => v | .error _ => .unit : Val Thing) = match declaredBy dec18 (shared c) p with | .ok v => v | .error _ => .unit
  rw [same_defaults (shared c) p m h]

/-! ## The assumptions of the theorems hold -/

/-- A viewer state is an `i32`. -/
def InRange (c : Case) : Prop := ∀ n, c.state = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31

theorem shows {R : Reads Thing} {c : Case} (same : R.field = (shared c).field) (small : InRange c) (q : Query Thing) : Shows R q [] c where
  params := by rw [same]; rfl
  type := by rw [same]; rfl
  bottom := by rw [same]; rfl
  id := by rw [same]; rfl
  level := by rw [same]; show (opt (c.level.map (Val.tag : String → Val Thing))).borrow = _; cases c.level <;> rfl
  state := by rw [same]; show (opt (c.state.map fun n => (Val.struct "UserDemographics" [("user_state", .int n true)] : Val Thing))).borrow = _; cases c.state <;> rfl
  small := small

theorem viewer {R : Reads Thing} {c : Case} (same : R.field = (shared c).field) (small : InRange c) (q : Query Thing) : Viewer R q [] :=
  have S := shows same small q
  { params := S.params, type := ⟨_, S.type⟩, bottom := ⟨_, S.bottom⟩, id := ⟨_, S.id⟩, level := ⟨_, S.level⟩, state := ⟨_, S.state, S.small⟩, user := ⟨0, by rw [same]; rfl⟩ }

theorem configured18 {c : Case} (small : InRange c) (q : Query Thing) : Configured dec18 (switched dec18 c) q [] ∧ Configured dec18 (paired dec18 c) q [] := by
  refine ⟨⟨viewer (R := switched dec18 c) rfl small q, fun p m _ => ?_⟩, ⟨viewer (R := paired dec18 c) rfl small q, fun p m _ => ?_⟩⟩
  all_goals
    rw [names_same, names23] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem configured23 {c : Case} (small : InRange c) (q : Query Thing) : Configured dec23 (switched dec23 c) q [] ∧ Configured dec23 (paired dec23 c) q [] := by
  refine ⟨⟨viewer (R := switched dec23 c) rfl small q, fun p m _ => ?_⟩, ⟨viewer (R := paired dec23 c) rfl small q, fun p m _ => ?_⟩⟩
  all_goals
    rw [names23] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## A run -/

/-- **What the text of the selector gives for the items `cs` of the request `c`**, at the declared defaults `ds`: position, kind and ID of each item, and how many posts and ads are left out. -/
def run (ds : Rs) (c : Case) (cs : List I) : Res (List (Int × String × Int) × Nat) :=
  (runSelector published (paired ds c) 1000 BlenderProof.Small.query cs).map fun r => (r.items.map line, r.left.length)

end ReleaseComparison.Slots
