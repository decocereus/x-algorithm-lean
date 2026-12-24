import ReleaseComparison.Ads.Load
import OuterFilterProof.Model

/-!
**The counterexample.** One request, two releases, the same text of `for_request`. With the defaults of 2026-12-18 the answer is `UserAdLoad::default()`. With those of 2026-12-23 it is not.

`world ds c` is a request with the fields of `c`, in which each switch answers what the declarations `ds` say. It meets every assumption of the theorems (`configured`, `shows`), so these are not empty.
Floats are made up: a number is counted in thousandths. The Rust with real `f64` is run by `check.py`.
-/
namespace ReleaseComparison.Ads
open Bridge (Rs)
open ServerProof (Query)
open BlenderProof (Val Reads nat opt)
open SlotProof (Load defaultLoad)
open LoadProof

/-- Numbers in thousandths, and nothing else. -/
def bare : Reads Unit where
  kind _ := ""
  field _ _ := .unit
  method _ _ _ := .unit
  function _ _ := .unit
  literal m e := m * 1000 / 10 ^ e
  float op _ a b := if op = "of" then a * 1000 else if op = "/" then a * 1000 / b else 0
  floatOrder _ a b := some (compare a b)
  convert _ a := a
  finite _ _ := true
  truncate _ a := (a / 1000 : Nat)

/-- The request `c` where nobody set a switch, in a release with the declarations `ds`. -/
def world (ds : Rs) (c : Case) : Reads Unit := { bare with
  field := fun _ f => match f with
    | "params" => .struct "Params" []
    | "request_type" => .tag (ServerProof.typeTag c.type)
    | "is_bottom_request" => .bool c.bottom
    | "request_id" => nat c.id
    | "user_id" => nat 0
    | "subscription_level" => opt (c.level.map .tag)
    | "user_demographics" => opt (c.state.map fun n => .struct "UserDemographics" [("user_state", .int n true)])
    | _ => .unit
  method := fun m _ as => match m, as with
    | "get", [.tag p] => match declaredBy ds bare p with | .ok v => v | .error _ => .unit
    | _, _ => .unit }

/-- `world` does not look into the query, so any will do. -/
def query : Query Unit := OuterFilter.Small.queryOf () []

/-- A viewer state is an `i32`. -/
def Case.Small (c : Case) : Prop := ∀ n, c.state = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31

/-- **The two worlds differ in the defaults alone.** -/
theorem same_request (c : Case) : (world dec18 c).field = (world dec23 c).field := rfl

theorem shows (ds : Rs) {c : Case} (small : c.Small) (q : Query Unit) : Shows (world ds c) q [] c where
  params := rfl
  type := rfl
  bottom := rfl
  id := rfl
  level := by show (opt (c.level.map (Val.tag : String → Val Unit))).borrow = _; cases c.level <;> rfl
  state := by show (opt (c.state.map fun n => (Val.struct "UserDemographics" [("user_state", .int n true)] : Val Unit))).borrow = _; cases c.state <;> rfl
  small := small

theorem viewer (ds : Rs) {c : Case} (small : c.Small) (q : Query Unit) : Viewer (world ds c) q [] :=
  have S := shows ds small q
  { params := S.params, type := ⟨_, S.type⟩, bottom := ⟨_, S.bottom⟩, id := ⟨_, S.id⟩, level := ⟨_, S.level⟩, state := ⟨_, S.state, S.small⟩, user := ⟨0, rfl⟩ }

theorem configured18 {c : Case} (small : c.Small) (q : Query Unit) : Configured dec18 (world dec18 c) q [] := by
  refine ⟨viewer dec18 small q, fun p m _ => ?_⟩
  rw [names_same, names23] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem configured23 {c : Case} (small : c.Small) (q : Query Unit) : Configured dec23 (world dec23 c) q [] := by
  refine ⟨viewer dec23 small q, fun p m _ => ?_⟩
  rw [names23] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `neutral_iff` asks for this, and the worlds have it. -/
theorem hundred (ds : Rs) (c : Case) : percent (world ds c) 100 = (world ds c).literal 10 1 := (by decide : percent bare 100 = bare.literal 10 1)

/-- **Every `Moved` request separates the releases**: all assumptions hold on both sides, and the conclusion of `LoadProof.default_load` holds at the older defaults and fails at the newer ones. -/
theorem releases_differ {c : Case} (small : c.Small) (m : c.Moved) :
    (Configured dec18 (world dec18 c) query [] ∧ loadOf (world dec18 c) query = .ok (defaultLoad (world dec18 c)).val) ∧
    Configured dec23 (world dec23 c) query [] ∧ loadOf (world dec23 c) query ≠ .ok (defaultLoad (world dec23 c)).val :=
  ⟨⟨configured18 small query, dec18_load (configured18 small query)⟩, configured23 small query, not_default (configured23 small query) (shows dec23 small query) m⟩

/-! ## Two requests -/

/-- The first page of For You for a viewer with state 1 and no subscription. The request has ID 0, so the seed is that of the default. -/
def lightFirstPage : Case := ⟨.forYou, false, 0, none, some 1⟩
/-- A later page for a viewer with state 6. -/
def heavyLaterPage : Case := ⟨.forYou, true, 0, none, some 6⟩

theorem light_small : lightFirstPage.Small := fun n e => by obtain rfl : (1 : Int) = n := Option.some.inj e; omega
theorem heavy_small : heavyLaterPage.Small := fun n e => by obtain rfl : (6 : Int) = n := Option.some.inj e; omega
theorem light_moved : lightFirstPage.Moved := ⟨rfl, rfl, 1, rfl, .inr ⟨rfl, by decide⟩⟩
theorem heavy_moved : heavyLaterPage.Moved := ⟨rfl, rfl, 6, rfl, .inl (.inl rfl)⟩

/-- Keep rate 1000 thousandths and **first slot 4**. The default has first slot 0. -/
theorem light_load : loadOf (world dec23 lightFirstPage) query = .ok (⟨1000, none, false, 4, false, 0, some "near_zero"⟩ : Load).val := by
  rw [first_slot_four (configured23 light_small query) (shows dec23 light_small query) rfl rfl (u := 1) rfl (by decide) rfl] <;> rfl
/-- **Keep rate 860 thousandths and spacing 3**. The default has 1000 and none. -/
theorem heavy_load : loadOf (world dec23 heavyLaterPage) query = .ok (⟨860, some 3, false, 0, false, 0, some "heavy_non_tweeter"⟩ : Load).val := by
  rw [heavy_state (configured23 heavy_small query) (shows dec23 heavy_small query) rfl rfl (u := 6) rfl (.inl rfl)] <;> rfl

/-- **`LoadProof.default_load` cannot be carried over to the release of 2026-12-23.** Its statement, with the declarations of that release in place of the older ones, is false. -/
theorem not_carried : ¬ ∀ (X : Type) (R : Reads X) (q : Query X) (fs : List (String × Val X)), Configured dec23 R q fs → loadOf R q = .ok (defaultLoad R).val := fun h =>
  (releases_differ light_small light_moved).2.2 (h Unit _ query [] (configured23 light_small query))

end ReleaseComparison.Ads
