import HistoryProof.Recent

/-! `is_module_eligible`, run on every history. The run panics exactly if the age of the last such response is not an `i64`. -/
namespace HistoryProof
open Bridge hiding asU64
variable {F : Type}

def ofKind : Rs := .bin "==" (.field (.var "e") "entity_type") (.var "entity_type")
def hasKind : Rs := .mcall (.mcall (.field (.var "sh") "entries") "iter" .nil .nil) "any" .nil (.cons (.clos (.cons (.var "e") .nil) ofKind) .nil)
def lastServed : Rs := .mcall (.mcall (.mcall (.mcall (.var "history") "iter" .nil .nil) "filter" .nil (.cons (.clos (.cons (.var "sh") .nil) hasKind) .nil))
  "filter_map" .nil (.cons (.clos (.cons (.var "sh") .nil) (.field (.var "sh") "served_time_ms")) .nil)) "max" .nil .nil
def verdict : Rs := .mtch (.var "last_served_ms") (.cons (.arm (.call (.path "Some") (.cons (.var "ts") .nil)) .nil
  (.bin ">=" (.bin "-" (.var "now_ms") (.var "ts")) (.var "fatigue_interval_ms"))) (.cons (.arm (.path "None") .nil (.bool true)) .nil))
def eligibleParams : Rs := .cons (.param (.var "history") (.addr (.arr (.cons (.ty "ServedHistory" .nil) .nil)))) (.cons (.param (.var "entity_type") (.ty "EntityIdType" .nil))
  (.cons (.param (.var "fatigue_interval_ms") (.ty "i64" .nil)) (.cons (.param (.var "now_ms") (.ty "i64" .nil)) .nil)))
theorem eligible_shape : link Src.isModuleEligible = .fn "is_module_eligible" eligibleParams (.ty "bool" .nil)
    (.blk (.cons (.letS (.var "last_served_ms") .nil lastServed .nil) (.cons verdict .nil))) := by with_unfolding_all kernel_rfl

/-- When this kind was last served, in the history given. -/
def lastTime (h : List Response) (kind : String) : Option Int := ((h.filter fun r => r.entries.any (·.kind == kind)).filterMap (·.time)).max?

def eligibleOutcome (fm : FloatModel F) (text : Rs) (h : List Response) (kind : String) (gap now : Int) : Res F (Val F) :=
  callFn (G fm) "Self" (link text) [.val (listV Response.enc h), .val (.ctor kind []), .val (i64V gap), .val (i64V now)] []

theorem last_served (fm : FloatModel F) (h : List Response) (kind : String) (gap now : Int) :
    let s := [("now_ms", i64V now), ("fatigue_interval_ms", i64V gap), ("entity_type", .ctor kind []), ("history", listV Response.enc h)]
    eval (G fm) lastServed s = .ok (optV i64V (lastTime h kind)) s := by
  intro s
  have times := eval_filterMap (C := G fm) (x := "sh") (t := .nil) (body := .field (.var "sh") "served_time_ms") (g := Response.time) (e := i64V) (by kernel_rfl) (by kernel_rfl)
    (eval_filter (C := G fm) (x := "sh") (t := .nil) (body := hasKind) (q := fun r : Response => r.entries.any (·.kind == kind)) (by kernel_rfl) (by kernel_rfl)
      (eval_iter (r := .var "history") (t := .nil) (s := s) (by kernel_rfl) (by simp [s, eval, find]; rfl))
      (fun r _ => eval_any (C := G fm) (x := "e") (t := .nil) (body := ofKind) (l := r.entries) (s := ("sh", r.enc) :: s) (q := fun e : Entry => e.kind == kind) (d := Entry.enc) (by kernel_rfl) (by kernel_rfl) (by simp [G, rust, Response.enc, listV])
        (fun e _ => by by_cases c : e.kind = kind <;> simp [ofKind, s, G, rust, Entry.enc, c])))
    (fun r _ => by simp [G, rust, Response.enc])
  rw [lastServed, call_linked (f := maxI64) (by kernel_rfl) times args_nil]
  simp only [maxI64, mapM_asI64]; rfl

theorem eligible_outcome (fm : FloatModel F) (h : List Response) (kind : String) (gap now : Int) :
    eligibleOutcome fm Src.isModuleEligible h kind gap now = match lastTime h kind with
      | .none => .ok (.bool true) []
      | .some t => if -2 ^ 63 ≤ now - t ∧ now - t < 2 ^ 63 then .ok (.bool (decide (gap ≤ now - t))) [] else .panic := by
  rw [eligibleOutcome, eligible_shape]
  have fr : frame (G fm).fm [] eligibleParams [.val (listV Response.enc h), .val (.ctor kind []), .val (i64V gap), .val (i64V now)] =
      .some ([("history", listV Response.enc h), ("entity_type", .ctor kind []), ("fatigue_interval_ms", i64V gap), ("now_ms", i64V now)], []) := by
    simp [eligibleParams, rust, listV, i64V]
  have ok : argsOk [.val (listV (F := F) Response.enc h), .val (.ctor kind []), .val (i64V gap), .val (i64V now)] = true := by simp [argsOk]
  simp only [callFn, fr, ok, Bool.not_true, Bool.false_eq_true, ite_false, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have G' : ({ G fm with clos := [], self := "Self" } : Ctx F) = G fm := rfl
  have l := last_served fm h kind gap now
  dsimp only at l
  rw [G', eval, stmts, l]
  cases lastTime h kind with
  | none => simp [verdict, rust, eligibleParams]
  | some t =>
    by_cases fit : -2 ^ 63 ≤ now - t ∧ now - t < 2 ^ 63
    · have m := fits_i64 (F := F) fit
      dsimp only; rw [ite_eq_left fit]
      simp [verdict, rust, eligibleParams, i64V, m]
    · have m : (mkInt .i64 (now - t) : Option (Val F)) = .none := by unfold mkInt; rw [ite_eq_right]; simpa [IntTy.lo, IntTy.hi] using fit
      dsimp only; rw [ite_eq_right fit]
      simp [verdict, rust, i64V, m]

end HistoryProof
