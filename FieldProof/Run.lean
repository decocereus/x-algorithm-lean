import FieldProof.Source
import ServerProof.Laws

/-!
Four `hydrate` texts, run on every answer of their services.

`ServerProof.eval` runs the texts. `world` gives the answer of each service method, the Booleans that a text asks for, and `d`, which stands for
`ScoredPostsQuery::default()`. A service returns, panics or never answers, and `late` says that an answer after the limit is still picked up.

* `UserDemographicsQueryHydrator`: the plain form, without a limit of time. Most of the 35 are like it.
* `FollowedUserIdsQueryHydrator`: the same with a second field, which says that the first one is known.
* `FollowedStarterPacksQueryHydrator`: with a limit.
* `UnderTheHoodSettingQueryHydrator`: with a failure that it does not report.
-/
namespace FieldProof
open ServerProof
variable {X : Type}

/-- `is_prod()`, a switch or a function that gives a Boolean, by name. -/
def world (d : Query X) (reply : String → Option (Remote (V X))) (yes : String → Bool) (plain : List (V X) → V X) (limit : Nat) : World X Unit where
  call _ := stuck
  remote c := (reply c.name).map pure
  pure v m as := match v, as with
    | .handle _, _ => some (.fut v m as [])
    | .ext _, [.tag t] => if m = "get" then some (.bool (yes t)) else none
    | .unit, as => some (if m = "ids_to_bool_array" then plain as else .bool (yes m))
    | _, _ => none
  mutating _ _ _ := none
  default t := if t = "ScoredPostsQuery" then some (queryV d) else if t = "UserFeatures" then fieldOf "user_features" (queryV d) else none
  const c := if c = "MH_GET_TIMEOUT" then some (.dur limit) else if c = "PACK_IDS" then some (.handle c) else none

/-- `hydrate` of a component whose client is the field `client`. -/
def hydrated (G : World X Unit) (text : Bridge.Rs) (client : String) (q : Query X) : Out Unit Empty (V X × List (V X)) :=
  run G text [.struct "Self" [(client, .handle client)], queryV q] []

variable (d q : Query X) (yes : String → Bool) (plain : List (V X) → V X) (limit : Nat)

/-- A service with one method. -/
def only (m : String) (r : Remote (V X)) : String → Option (Remote (V X)) := fun m' => if m' = m then some r else none

section
set_option maxRecDepth 100000

/-! ## The plain form -/

theorem demographics_runs (ms : Nat) (late : Bool) (v e : V X) :
    let now r := hydrated (world d (only "fetch" r) yes plain limit) Src.userDemographicsQueryHydrator "client" q
    now (.returns ms late (.ok v)) = .ok (.ok (queryV { d with hidden.userDemographics := v }), []) [] ∧
    now (.returns ms late (.err e)) = .ok (.err e, []) [] ∧
    now (.panics ms late) = .panic [] ∧ now .hangs = .never [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> computes

/-- **`followed_user_ids_hydrated` tells an empty list from a failure.** An `Ok` sets it, whatever the list is. -/
theorem followed_runs (ms : Nat) (late : Bool) (v : V X) (e : String) :
    let now r := hydrated (world d (only "get_followed_user_ids" r) yes plain limit) Src.followedUserIdsQueryHydrator "socialgraph_client" q
    now (.returns ms late (.ok v)) =
      .ok (.ok (queryV { d with userFeatures.followedUserIds := v, hidden.followedUserIdsHydrated := .bool true }), []) [] ∧
    now (.returns ms late (.err (.str e))) = .ok (.err (.str e), []) [] ∧
    now (.panics ms late) = .panic [] ∧ now .hangs = .never [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> computes

/-! ## With a limit of time -/

/-- **After the limit it is an `Err`**, and so is a service that never answers. An answer in time with no row is an `Ok` with `None`. -/
theorem packs_runs (ms : Nat) (late : Bool) (v e : V X) :
    let now r := hydrated (world d (only "fetch" r) yes plain limit) Src.followedStarterPacksQueryHydrator "client" q
    let timedOut := Out.ok (V.err (.str "FollowedStarterPacks MH get timed out"), []) []
    (ms < limit ∨ late = true →
      now (.returns ms late (.ok (.some v))) =
        .ok (.ok (queryV { d with hidden.followedStarterPacks := .some (plain [v, .handle "PACK_IDS"]) }), []) [] ∧
      now (.returns ms late (.ok .none)) = .ok (.ok (queryV { d with hidden.followedStarterPacks := .none }), []) [] ∧
      now (.returns ms late (.err e)) = .ok (.err e, []) [] ∧ now (.panics ms late) = .panic []) ∧
    (¬(ms < limit ∨ late = true) → (∀ w, now (.returns ms late w) = timedOut) ∧ now (.panics ms late) = timedOut) ∧ now .hangs = timedOut := by
  intro now timedOut
  refine ⟨fun h => ⟨?_, ?_, ?_, ?_⟩, fun h => ⟨fun w => ?_, ?_⟩, by computes⟩
  all_goals
    simp only [now, timedOut, hydrated, Src.followedStarterPacksQueryHydrator]
    runs [h, world, only]
    try computes

/-! ## A failure that is not reported -/

/-- The service of `UnderTheHoodSettingQueryHydrator`: the gate, and the setting. -/
def hood (gate setting : Remote (V X)) : String → Option (Remote (V X)) := fun m =>
  if m = "get_under_the_hood_trace_gate" then some gate else if m = "get_under_the_hood_home_enabled" then some setting else none

/-- The three conditions for asking the gate. -/
def asks (prod limit frame : Bool) : String → Bool := fun n =>
  if n = "is_prod" then prod else if n = "EnableUnderTheHoodLimit" then limit else if n = "may_show_trace_frame" then frame else false

/-- **The setting alone.** It is what a query gets if the gate is not asked, and also if the gate **fails**: that failure is only logged.
`under_the_hood_trace_limited` is then the default and not what the gate would have said. -/
theorem hood_setting (prod switch frame : Bool) (gate : Remote (V X)) (ms ms' : Nat) (late late' : Bool) (b : Bool) (e : String) (e' : V X)
    (skipped : (prod && switch && frame) = false ∨ gate = .returns ms' late' (.err e')) :
    let now r := hydrated (world d (hood gate r) (asks prod switch frame) plain limit) Src.underTheHoodSettingQueryHydrator "strato_client" q
    now (.returns ms late (.ok (.bool b))) = .ok (.ok (queryV { d with underTheHoodSettingEnabled := b }), []) [] ∧
    now (.returns ms late (.err (.str e))) = .ok (.err (.str e), []) [] ∧ now .hangs = .never [] := by
  rcases skipped with h | rfl
  · cases prod <;> cases switch <;> cases frame <;> first | exact absurd h (by decide) | (refine ⟨?_, ?_, ?_⟩ <;> computes)
  · cases prod <;> cases switch <;> cases frame <;> refine ⟨?_, ?_, ?_⟩ <;> computes

/-- **The gate.** If it answers, the setting is not read. If it hangs, so does the whole stage. -/
theorem hood_gate (setting : Remote (V X)) (ms : Nat) (late a b : Bool) :
    let now r := hydrated (world d (hood r setting) (asks true true true) plain limit) Src.underTheHoodSettingQueryHydrator "strato_client" q
    now (.returns ms late (.ok (.tup [.bool a, .bool b]))) =
      .ok (.ok (queryV { d with underTheHoodSettingEnabled := a, underTheHoodTraceLimited := b }), []) [] ∧ now .hangs = .never [] := by
  refine ⟨?_, ?_⟩ <;> computes

end
end FieldProof
