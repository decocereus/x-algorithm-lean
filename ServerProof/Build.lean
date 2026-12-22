import ServerProof.Laws

/-!
`QueryBuilder::build` and the functions it calls, run from their text.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-! ## Constants -/

theorem test_users : (Services.valueOf Src.testUsers : Option (V X)) = .some (.list [.nat 123, .nat 234]) := rfl
theorem trace_users : (Services.valueOf Src.traceUsers : Option (V X)) = .some (.list []) := rfl
theorem viewer_timeout : (Services.valueOf Src.viewerTimeout : Option (V X)) = .some (.nat 200) := rfl
theorem card_budget : (Services.valueOf Src.budget : Option (V X)) = .some (.dur 300) := rfl
theorem card_route : (Services.valueOf Src.cardRoute : Option (V X)) = .some (.str Entry.headsRoute) := rfl
theorem trace_route : (Services.valueOf Src.traceRoute : Option (V X)) = .some (.str Entry.traceRoute) := rfl

namespace Services
variable (S : Services X K)

theorem reach_text (n : Nat) (who : V X) (m : String) (as : List (V X)) (f : Rs) (p : program who m = .some f) :
    S.reach (n + 1) ⟨who, m, as⟩ = run (S.world n) f (withSelf who as) := by
  simp only [reach, p]

theorem reach_outside (n : Nat) (who : V X) (m : String) (as : List (V X)) (p : program who m = .none) :
    S.reach (n + 1) ⟨who, m, as⟩ = S.outside ⟨who, m, as⟩ := by
  simp only [reach, p]

/-! ## The two joined calls -/

/-- What `timeout(limit, call)` and the `match` after it make of a reply. -/
def settle {α : Type} (limit : Nat) (default : α) : Remote (Option α) → M (Event X K) Empty α
  | .returns ms late a => pure (if ms < limit ∨ late = true then a.getD default else default)
  | .panics ms late => if ms < limit ∨ late = true then panic else pure default
  | .hangs => pure default

abbrev viewerCall (id : Nat) : Call X := ⟨.obj "GizmoduckClient", "get_viewer_data_with_fields",
  [.nat id, .list [.tag "QueryFields::ROLES", .tag "QueryFields::MUTE_SETTINGS", .tag "QueryFields::COUNTS",
    .tag "QueryFields::SAFETY", .tag "QueryFields::EXTENDED_PROFILE", .tag "QueryFields::ACCOUNT",
    .tag "QueryFields::DEVICES", .tag "QueryFields::EXTENDED_ACCOUNT"]]⟩
abbrev revivedCall (id : Nat) : Call X := ⟨.obj "ResurrectionDateClient", "fetch", [.nat id]⟩

/-- `fetch_viewer_data`. -/
def fetchViewer (id : Nat) : M (Event X K) Empty Entry.ViewerData :=
  observed (viewerCall id) _root_.id (S.viewer id) >>= settle 200 S.viewerDefault

/-- `fetch_resurrection_time`. -/
def fetchRevived (id : Nat) : M (Event X K) Empty (Option Int) :=
  observed (revivedCall id) _root_.id (S.revived id) >>= settle 200 none

theorem settle_ends {α : Type} (limit : Nat) (default : α) (r : Remote (Option α)) (h t : History X K) :
    (settle limit default r : M (Event X K) Empty α) h ≠ .never t := by
  cases r with
  | returns => simp [settle, pure_def]
  | panics ms late => by_cases c : ms < limit ∨ late = true <;> simp [settle, c, pure_def, panic]
  | hangs => simp [settle, pure_def]

/-- `fetch_viewer_data` has a limit, so joining it with another future is running it first. -/
theorem fetchViewer_ends (id : Nat) (h t : History X K) : S.fetchViewer id h ≠ .never t := by
  simp only [fetchViewer, bind_def, M.bind, observed, record, Out.after]
  generalize e : (settle _ _ _ : M (Event X K) Empty Entry.ViewerData) _ = o
  cases o with
  | never u => exact absurd e (settle_ends _ _ _ _ _)
  | _ => simp

/-- **`fetch_viewer_data`**: the profile if it is there in time, and the default after an error or 200 ms. -/
theorem fetch_viewer_source (n : Nat) (id : Nat) :
    run (S.world n) Src.fetchViewerData [S.builder, .nat id] = gives viewerV (S.fetchViewer id) := by
  runs [Src.fetchViewerData, builder, remote, viewer_timeout, fetchViewer, gives]
  refine observed_congr fun r => ?_
  cases r with
  | returns ms late a =>
    by_cases h : ms < 200 ∨ late = true <;> cases a <;>
      runs [Remote.map, replyV, h, settle, pureCall, Option.getD_some, Option.getD_none]
  | panics ms late => by_cases h : ms < 200 ∨ late = true <;> runs [Remote.map, h, settle, pureCall]
  | hangs => runs [Remote.map, settle, pureCall]

/-- **`fetch_resurrection_time`**: the date if it is there in time, and none after an error or 200 ms. -/
theorem fetch_revived_source (n : Nat) (id : Nat) :
    run (S.world n) Src.fetchResurrectionTime [S.builder, .nat id] = gives enc (S.fetchRevived id) := by
  runs [Src.fetchResurrectionTime, builder, remote, viewer_timeout, fetchRevived, gives]
  refine observed_congr fun r => ?_
  cases r with
  | returns ms late a =>
    by_cases h : ms < 200 ∨ late = true <;> cases a <;>
      runs [Remote.map, replyV, h, settle, pureCall, Option.getD_some, Option.getD_none]
  | panics ms late => by_cases h : ms < 200 ∨ late = true <;> runs [Remote.map, h, settle, pureCall]
  | hangs => runs [Remote.map, settle, pureCall]

/-! ## Clocks and switches -/

abbrev clockCall : Call X := ⟨.unit, "SystemTime::now", []⟩

/-- The clock in milliseconds, as an `i64`. A clock before 1970 reads as 0. -/
def nowMs : M (Event X K) Empty Int := observed clockCall _root_.id S.clock >>= fun t => pure (wrap64 (t.getD 0))

theorem current_time_source (n : Nat) : run (S.world (n + 1)) Src.currentTimeMs [] = gives enc S.nowMs := by
  runs [Src.currentTimeMs, S.reach_outside, program, outside, pureCall, nowMs, gives, remote]
  refine observed_congr fun t => ?_
  cases t <;> runs [Option.getD_some, Option.getD_none, _root_.id, pureCall, Services.default]

end Services
end ServerProof
