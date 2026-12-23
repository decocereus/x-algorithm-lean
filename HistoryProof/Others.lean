import HistoryProof.Eligible

/-!
`other_platform_recent`, run on every answer of the other platforms.

A scan either returns a history or fails. **A failed scan counts as an empty history, and nothing reports it to the caller.** The text also counts failures for a
metric. A scan that panics or never ends is not covered: `FieldProof.served_runs` says what `hydrate` does then.
-/
namespace HistoryProof
open Bridge hiding asU64
variable {F : Type}

/-- What a scan of one platform gave. -/
abbrev Scan := Except String (List Response)

def Scan.enc : Scan → Val F
  | .ok h => .ctor "Ok" [listV Response.enc h]
  | .error e => .ctor "Err" [.str e]

/-- `app_id_to_served_history_id`, which is not in the release. -/
def platformOf (platform : Int → Int) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.int .i32 n)], s => .ok (.int .i32 (platform n)) s
  | _, _ => .stuck "app_id_to_served_history_id"

/-- `get_since` of the client: the answer to a user, a timeline, a platform and a time. -/
def getSince (scan : Nat → String → Int → Int → Scan) : List (Arg F) → Env F → Res F (Val F)
  | [.val _, .val (.int .u64 user), .val (.ctor timeline []), .val (.int .i32 platform), .val (.int .i64 since)], s => .ok (scan user.toNat timeline platform since).enc s
  | _, _ => .stuck "get_since"

/-- A function that gives back its argument: `join_all` keeps the order of the futures, and `.await` waits for all of them. -/
def same : List (Arg F) → Env F → Res F (Val F)
  | [.val v], s => .ok v s
  | _, _ => .stuck "same"

/-- The apps whose platforms are read, by the constants of the file. `apps_text` runs their text. -/
def apps : List Int := [258901, 129032, 3033300]

/-- The context for the third helper. `receiver` says whether there is one for statistics. -/
def GO (fm : FloatModel F) (platform : Int → Int) (scan : Nat → String → Int → Int → Scan) (receiver : Bool) : Ctx F where
  fm := fm
  consts := [("CROSS_PLATFORM_APP_IDS", listV (.int .i32) apps), ("CROSS_PLATFORM_SCAN_FAILURES_METRIC", .str "ServedHistory.cross_platform_scan_failures")]
  fns := [("app_id_to_served_history_id", platformOf platform), ("join_all", same), (".await", same), ("Result::ok", resultOk),
    ("global_stats_receiver", fun _ s => .ok (if receiver then .some (.ctor "receiver" []) else .none) s)]
  meths := [("flatten", false, flatten fm), ("count", false, count), ("is_err", false, isErr), ("get_since", false, getSince scan), ("incr", false, fun _ s => .ok .unit s)]

/-- The value of a constant of the file. -/
def constant (fm : FloatModel F) (consts : List (String × Val F)) : Rs → Option (Val F)
  | .const _ t e => match eval { fm, consts } e [] with
    | .ok v _ => .some (match t, v with
      | .rep t _, .list vs => .list (vs.map (coerce t))
      | t, v => coerce t v)
    | _ => .none
  | _ => .none

/-- The constants, from their text. -/
theorem apps_text (fm : FloatModel F) :
    constant fm [("ANDROID_APP_ID", .int .i32 258901), ("IPHONE_APP_ID", .int .i32 129032), ("RWEB_APP_ID", .int .i32 3033300)] Src.crossPlatformAppIds = .some (listV (.int .i32) apps) ∧
    constant fm [] Src.androidAppId = .some (.int .i32 258901) ∧ constant fm [] Src.iphoneAppId = .some (.int .i32 129032) ∧ constant fm [] Src.rwebAppId = .some (.int .i32 3033300) ∧
    constant fm [] Src.scanFailuresMetric = .some (.str "ServedHistory.cross_platform_scan_failures") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- `self` and `query`, as far as this text reads them. -/
def selfV : Val F := .struct "Self" [("client", .ctor "client" [])]
def queryV (cross : Bool) (user : Nat) (now : Int) : Val F :=
  .struct "ScoredPostsQuery" [("params", .struct "Params" [("EnableCrossPlatformServedIds", .bool cross)]), ("user_id", u64 user), ("request_time_ms", i64V now)]

def otherOutcome (fm : FloatModel F) (platform : Int → Int) (scan : Nat → String → Int → Int → Scan) (receiver cross : Bool) (text : Rs) (user : Nat) (now : Int) (timeline : String)
    (own : Int) (minutes : Nat) : Res F (Val F) :=
  callFn (GO fm platform scan receiver) "Self" (link text) [.val selfV, .val (queryV cross user now), .val (.ctor timeline []), .val (.int .i32 own), .val (.int .u32 minutes)] []

/-- **What it gives**: the histories of the three apps whose platform is another one, in the order of the constant. A failed scan gives nothing. -/
def otherList (platform : Int → Int) (scan : Int → Scan) (own : Int) : List Response :=
  ((apps.map platform).filter (· != own)).flatMap fun p => (scan p).toOption.getD []

/-! ## The parts of the text -/

def mcall0 (r : Rs) (m : String) : Rs := .mcall r m .nil .nil
def mcall1 (r : Rs) (m : String) (a : Rs) : Rs := .mcall r m .nil (.cons a .nil)
def fn1 (x : String) (b : Rs) : Rs := .clos (.cons (.var x) .nil) b

def gate : Rs := .ite (.not (mcall1 (.field (.var "query") "params") "get" (.path "EnableCrossPlatformServedIds")))
  (.blk (.cons (.semi (.ret (.call (.var "Vec::new") .nil))) .nil)) (.tup .nil)
def sinceStmt : Rs := .bin "-" (.field (.var "query") "request_time_ms") (.bin "*" (.cast (.var "duration_minutes") (.ty "i64" .nil)) (.int 60000 ""))
def scanBody : Rs := .mcall (.field (.var "self") "client") "get_since" .nil
  (.cons (.field (.var "query") "user_id") (.cons (.var "timeline_type") (.cons (.var "other") (.cons (.var "since_ms") .nil))))
def scans : Rs := mcall1 (mcall1 (mcall1 (mcall0 (.path "CROSS_PLATFORM_APP_IDS") "into_iter") "map" (.var "app_id_to_served_history_id"))
  "filter" (fn1 "other" (.bin "!=" (.var "other") (.var "platform")))) "map" (fn1 "other" (.blk (.cons scanBody .nil)))
def resultsStmt : Rs := .call (.var ".await") (.cons (.call (.var "join_all") (.cons scans .nil)) .nil)
def failuresStmt : Rs := mcall0 (mcall1 (mcall0 (.var "results") "iter") "filter" (fn1 "r" (mcall0 (.var "r") "is_err"))) "count"
def report : Rs := .ite (.and (.bin ">" (.var "failures") (.int 0 "")) (.letc (.call (.path "Some") (.cons (.var "receiver") .nil)) (.call (.var "global_stats_receiver") .nil)))
  (.blk (.cons (.semi (.mcall (.var "receiver") "incr" .nil (.cons (.path "CROSS_PLATFORM_SCAN_FAILURES_METRIC") (.cons (.addr (.arr .nil))
    (.cons (.cast (.var "failures") (.ty "u64" .nil)) .nil))))) .nil)) (.tup .nil)
def gather : Rs := mcall0 (mcall0 (mcall1 (mcall0 (.var "results") "into_iter") "filter_map" (.var "Result::ok")) "flatten") "collect"
def otherParams : Rs := .cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "query") (.addr (.ty "ScoredPostsQuery" .nil)))
  (.cons (.param (.var "timeline_type") (.ty "TimelineType" .nil)) (.cons (.param (.var "platform") (.ty "i32" .nil)) (.cons (.param (.var "duration_minutes") (.ty "u32" .nil)) .nil))))
def otherType : Rs := .ty "async" (.cons (.ty "Vec" (.cons (.ty "ServedHistory" .nil) .nil)) .nil)

theorem other_shape : link Src.otherPlatformRecent = .fn "other_platform_recent" otherParams otherType
    (.blk (.cons gate (.cons (.letS (.var "since_ms") .nil sinceStmt .nil) (.cons (.letS (.var "results") .nil resultsStmt .nil)
      (.cons (.letS (.var "failures") .nil failuresStmt .nil) (.cons report (.cons gather .nil))))))) := by with_unfolding_all kernel_rfl

/-! ## Functions passed by name -/

section
variable {α β : Type} {C : Ctx F} {r t : Rs} {s : Env F} {d : α → Val F} {l : List α} {n : String}

theorem args_name {f : List (Arg F) → Env F → Res F (Val F)} (free : find n s = .none) (k : assoc n C.fns = .some f) :
    args C (.cons (.var n) .nil) s = .ok [.fn true fun vs s₀ => f (vs.map .val) s₀] s := by
  simp only [args, free, k, bind_ok]

theorem map_name {f : List (Arg F) → Env F → Res F (Val F)} {e : β → Val F} {g : α → β} (link : assoc "map" C.meths = .none) (free : find n s = .none)
    (k : assoc n C.fns = .some f) (hr : eval C r s = .ok (listV d l) s) (h : ∀ a ∈ l, f [.val (d a)] s = .ok (e (g a)) s) :
    eval C (.mcall r "map" t (.cons (.var n) .nil)) s = .ok (listV e (l.map g)) s := by
  rw [call_lib (f := M.map) link (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_name free k)]
  simp only [M.map, mapF_eq (fun vs s₀ => f (vs.map .val) s₀) d g e s l fun a m => h a m, Res.lazy, bind_ok]; rfl

theorem filterMap_name {f : List (Arg F) → Env F → Res F (Val F)} {e : β → Val F} {g : α → Option β} (link : assoc "filter_map" C.meths = .none)
    (free : find n s = .none) (k : assoc n C.fns = .some f) (hr : eval C r s = .ok (listV d l) s) (h : ∀ a ∈ l, f [.val (d a)] s = .ok (optV e (g a)) s) :
    eval C (.mcall r "filter_map" t (.cons (.var n) .nil)) s = .ok (listV e (l.filterMap g)) s := by
  rw [call_lib (f := M.filterMap) link (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) hr (args_name free k)]
  simp only [M.filterMap, mapF_eq (fun vs s₀ => f (vs.map .val) s₀) d g (optV e) s l fun a m => h a m, Res.lazy, bind_ok, cat_optV, need, Option.map_some,
    List.filterMap_map]; rfl
end

/-! ## The function -/

section
variable (fm : FloatModel F) (platform : Int → Int) (scan : Nat → String → Int → Int → Scan) (receiver : Bool)

/-- What the parameters are bound to. -/
def start (cross : Bool) (user : Nat) (now : Int) (timeline : String) (own : Int) (minutes : Nat) : Env F :=
  [("duration_minutes", .int .u32 minutes), ("platform", .int .i32 own), ("timeline_type", .ctor timeline []), ("query", queryV cross user now), ("self", selfV)]

/-- The answers of the scans, in order. -/
def answers (user : Nat) (timeline : String) (since own : Int) : List Scan := ((apps.map platform).filter (· != own)).map fun p => scan user timeline p since

theorem results_run (cross : Bool) (user : Nat) (now since : Int) (timeline : String) (own : Int) (minutes : Nat) :
    let s := ("since_ms", i64V since) :: start cross user now timeline own minutes
    eval (GO fm platform scan receiver) resultsStmt s = .ok (listV Scan.enc (answers platform scan user timeline since own)) s := by
  intro s
  have ids : eval (GO fm platform scan receiver) (mcall0 (.path "CROSS_PLATFORM_APP_IDS") "into_iter") s = .ok (listV (.int .i32) apps) s :=
    eval_intoIter (by kernel_rfl) (by kernel_rfl)
  have named := map_name (C := GO fm platform scan receiver) (t := .nil) (n := "app_id_to_served_history_id") (f := platformOf platform) (d := .int .i32) (l := apps) (e := .int .i32) (g := platform)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ids (fun _ _ => rfl)
  have others := eval_filter (C := GO fm platform scan receiver) (x := "other") (t := .nil) (body := .bin "!=" (.var "other") (.var "platform")) (q := (· != own)) (by kernel_rfl) (by kernel_rfl)
    named (fun p _ => by by_cases c : p = own <;> simp [s, start, rust, c])
  have done := eval_map (C := GO fm platform scan receiver) (x := "other") (t := .nil) (body := .blk (.cons scanBody .nil)) (g := fun p => scan user timeline p since) (e := Scan.enc)
    (by kernel_rfl) (by kernel_rfl) others (fun p _ => by kernel_rfl)
  have wait : ∀ n a v, n = ".await" ∨ n = "join_all" → eval (GO fm platform scan receiver) a s = .ok (.list v) s →
      (∀ x, a ≠ .var x) → (∀ p b, a ≠ .clos p b) → eval (GO fm platform scan receiver) (.call (.var n) (.cons a .nil)) s = .ok (.list v) s := by
    intro n a v is h nv nc
    have : args (GO fm platform scan receiver) (.cons a .nil) s = .ok [.val (.list v)] s := by
      rw [args, h, bind_ok, args_nil]
      · rfl
      · exact nc
      · exact nv
    rcases is with rfl | rfl <;> rw [eval, this] <;> rfl
  exact wait _ _ _ (.inl rfl) (wait _ _ _ (.inr rfl) done (fun _ e => Rs.noConfusion e) fun _ _ e => Rs.noConfusion e) (fun _ e => Rs.noConfusion e) fun _ _ e => Rs.noConfusion e

def Scan.failed : Scan → Bool
  | .ok _ => false
  | .error _ => true

theorem failures_run (rs : List Scan) (s : Env F) :
    eval (GO fm platform scan receiver) failuresStmt (("results", listV Scan.enc rs) :: s) = .ok (usz (rs.filter Scan.failed).length) (("results", listV Scan.enc rs) :: s) := by
  have bad := eval_filter (C := GO fm platform scan receiver) (x := "r") (t := .nil) (body := mcall0 (.var "r") "is_err") (q := Scan.failed) (d := Scan.enc) (l := rs) (by kernel_rfl) (by kernel_rfl)
    (eval_iter (r := .var "results") (t := .nil) (s := ("results", listV Scan.enc rs) :: s) (by kernel_rfl) (by kernel_rfl)) (fun r _ => by cases r <;> kernel_rfl)
  refine (call_linked (f := count) (by kernel_rfl) bad args_nil).trans ?_
  simp [count, usz]

theorem report_run (n : Nat) (s : Env F) : eval (GO fm platform scan receiver) report (("failures", usz n) :: s) = .ok .unit (("failures", usz n) :: s) := by
  by_cases h : 0 < n <;> cases receiver <;> simp [report, GO, rust, usz, h]

theorem gather_run (rs : List Scan) (n : Val F) (s : Env F) (free : find "Result::ok" s = .none) :
    eval (GO fm platform scan receiver) gather (("failures", n) :: ("results", listV Scan.enc rs) :: s) =
      .ok (listV Response.enc (rs.flatMap fun r => r.toOption.getD [])) (("failures", n) :: ("results", listV Scan.enc rs) :: s) := by
  have oks := filterMap_name (C := GO fm platform scan receiver) (t := .nil) (n := "Result::ok") (f := resultOk) (d := Scan.enc) (l := rs) (e := listV Response.enc) (g := Except.toOption)
    (by kernel_rfl) (by simp [find, free]) (by kernel_rfl)
    (eval_intoIter (r := .var "results") (t := .nil) (s := ("failures", n) :: ("results", listV Scan.enc rs) :: s) (by kernel_rfl) (by kernel_rfl)) (fun r _ => by cases r <;> kernel_rfl)
  have all := eval_collect (t := .nil) (by kernel_rfl) (eval_flatten (C := GO fm platform scan receiver) (t := .nil) (by kernel_rfl) oks)
  have : (rs.filterMap Except.toOption).flatten = rs.flatMap fun r => r.toOption.getD [] := by
    clear oks all
    induction rs with
    | nil => rfl
    | cons r rs ih => cases r <;> simp [List.filterMap_cons, Except.toOption, ih]
  rw [this] at all
  exact all
/-- **The whole function**, on every answer of the scans:

* With the switch at `false` it gives the empty list at once. No scan is made, and the time is not looked at.
* With `true` it gives `otherList`. It panics exactly if the start of the window is not an `i64`. -/
theorem other_outcome (user : Nat) (now : Int) (timeline : String) (own : Int) (minutes : Nat) (u : minutes < 2 ^ 32) :
    let run := fun cross => otherOutcome fm platform scan receiver cross Src.otherPlatformRecent user now timeline own minutes
    let since := now - minutes * 60000
    run false = .ok (.list []) [] ∧
    (-2 ^ 63 ≤ since ∧ since < 2 ^ 63 → run true = .ok (listV Response.enc (otherList platform (fun p => scan user timeline p since) own)) []) ∧
    (¬(-2 ^ 63 ≤ since ∧ since < 2 ^ 63) → run true = .panic) := by
  intro run since
  refine ⟨by kernel_rfl, ?_⟩
  have shape := other_shape
  have same_context : ({ GO fm platform scan receiver with clos := [], self := "Self" } : Ctx F) = GO fm platform scan receiver := rfl
  have fr : ∀ cross, frame (GO fm platform scan receiver).fm [] otherParams [.val selfV, .val (queryV cross user now), .val (.ctor timeline []), .val (.int .i32 own), .val (.int .u32 minutes)] =
    .some ((start (F := F) cross user now timeline own minutes).reverse, []) := fun _ => by kernel_rfl
  have ok : argsOk [.val (selfV (F := F)), .val (queryV true user now), .val (.ctor timeline []), .val (.int .i32 own), .val (.int .u32 minutes)] = true := by kernel_rfl
  have open_ : eval (GO fm platform scan receiver) gate (start true user now timeline own minutes) = .ok .unit (start true user now timeline own minutes) := by kernel_rfl
  have first := window_start (GO fm platform scan receiver) now minutes u (start true user now timeline own minutes) (a := .field (.var "query") "request_time_ms") (b := .var "duration_minutes")
    (by kernel_rfl) (by kernel_rfl)
  have ne : ∀ (p ty i els : Rs), gate = Rs.letS p ty i els → False := fun _ _ _ _ e => Rs.noConfusion e
  have ne' : ∀ (p ty i els : Rs), report = Rs.letS p ty i els → False := fun _ _ _ _ e => Rs.noConfusion e
  have ne'' : ∀ (p ty i els : Rs), gather = Rs.letS p ty i els → False := fun _ _ _ _ e => Rs.noConfusion e
  constructor
  · intro fit
    rw [fits_i64 fit] at first
    have r := results_run fm platform scan receiver true user now since timeline own minutes
    dsimp only at r
    have f := failures_run fm platform scan receiver (answers platform scan user timeline since own) (("since_ms", i64V since) :: start true user now timeline own minutes)
    have p := report_run fm platform scan receiver ((answers platform scan user timeline since own).filter Scan.failed).length
      (("results", listV Scan.enc (answers platform scan user timeline since own)) :: ("since_ms", i64V since) :: start true user now timeline own minutes)
    have g := gather_run fm platform scan receiver (answers platform scan user timeline since own) (usz ((answers platform scan user timeline since own).filter Scan.failed).length)
      (("since_ms", i64V since) :: start true user now timeline own minutes) (by kernel_rfl)
    have same : otherList platform (fun p => scan user timeline p since) own = (answers platform scan user timeline since own).flatMap fun r => r.toOption.getD [] := by
      rw [otherList, answers, List.flatMap_map]
    rw [same]
    simp only [i64V, listV, usz] at r f p g
    refine (congrArg (callFn (GO fm platform scan receiver) "Self" · _ []) shape).trans ((call_ok ok (fr true) (e' := start true user now timeline own minutes)
      (v := listV Response.enc ((answers platform scan user timeline since own).flatMap fun r => r.toOption.getD [])) ?_ (by kernel_rfl)).trans (by kernel_rfl))
    rw [List.reverse_reverse, same_context, eval, stmts, open_, bind_ok, stmts, sinceStmt, first]
    · simp only [orPanic, listV, bind_ok, coerceF, coerce, bindPat, List.cons_append, List.nil_append]
      rw [stmts, r, bind_ok]
      simp only [coerceF, coerce, bindPat, List.cons_append, List.nil_append]
      rw [stmts, f, bind_ok]
      simp only [coerceF, coerce, bindPat, List.cons_append, List.nil_append]
      rw [stmts, p, bind_ok, stmts, g]
      · rfl
      all_goals first | exact ne'' | exact ne' | exact fun e => Rs.noConfusion e
    all_goals first | exact ne | exact fun e => Rs.noConfusion e
  · intro fit
    have none : (mkInt .i64 (now - (minutes : Int) * 60000) : Option (Val F)) = .none := ite_eq_right fit
    rw [none] at first
    refine (congrArg (callFn (GO fm platform scan receiver) "Self" · _ []) shape).trans (call_panic ok (fr true) ?_)
    rw [List.reverse_reverse, same_context, eval, stmts, open_, bind_ok, stmts, sinceStmt, first]
    · rfl
    all_goals first | exact ne | exact fun e => Rs.noConfusion e
end

/-- A failed scan and an empty one give the same. -/
theorem other_failure (platform : Int → Int) (scan : Int → Scan) (own : Int) :
    otherList platform scan own = otherList platform (fun p => .ok ((scan p).toOption.getD [])) own := rfl

end HistoryProof
