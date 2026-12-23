import HistoryProof.Rules

/-!
`recently_served_ids`, run on every history.

`recentList` is what it gives. `recent_outcome` says so for the published text, for every history, time, length of the window and limit. The run panics exactly
if the start of the window is not an `i64`.
-/
namespace HistoryProof
open Bridge hiding asU64
variable {F : Type}

/-! ## What it computes -/

/-- The IDs of one item: of the post, then of the original if it is a repost. `asU64` is `id as u64`. -/
def Ids.list (i : Ids) : List Nat := (i.tweet.toList ++ i.source.toList).map asU64
def Entry.list (e : Entry) : List Nat := (e.ids.getD []).flatMap Ids.list
def Response.list (r : Response) : List Nat := (r.entries.filter (·.kind != "EntityIdType::VIDEO_CAROUSEL_MODULE")).flatMap Entry.list
def inWindow (now : Int) (minutes : Nat) (r : Response) : Bool := r.time.any fun t => decide (now - minutes * 60000 ≤ t)

/-! ## The parts of the text

`recent_shape` says that the parsed text consists of these. -/

def idsBody : Rs := .blk (.cons (.mcall (.mcall (.mcall (.arr (.cons (.field (.var "ids") "tweet_id") (.cons (.field (.var "ids") "source_tweet_id") .nil)))
  "into_iter" .nil .nil) "flatten" .nil .nil) "map" .nil (.cons (.clos (.cons (.var "id") .nil) (.cast (.var "id") (.ty "u64" .nil))) .nil)) .nil)
def entryBody : Rs := .blk (.cons (.mcall (.mcall (.mcall (.field (.var "entry") "item_ids") "iter" .nil .nil) "flatten" .nil .nil) "flat_map" .nil
  (.cons (.clos (.cons (.var "ids") .nil) idsBody) .nil)) .nil)
def notCarousel : Rs := .bin "!=" (.field (.var "entry") "entity_type") (.path "EntityIdType::VIDEO_CAROUSEL_MODULE")
def responseBody : Rs := .blk (.cons (.mcall (.mcall (.mcall (.field (.var "sh") "entries") "iter" .nil .nil) "filter" .nil
  (.cons (.clos (.cons (.var "entry") .nil) notCarousel) .nil)) "flat_map" .nil (.cons (.clos (.cons (.var "entry") .nil) entryBody) .nil)) .nil)
def windowBody : Rs := .mcall (.field (.var "sh") "served_time_ms") "is_some_and" .nil (.cons (.clos (.cons (.var "t") .nil) (.bin ">=" (.var "t") (.var "min_time_ms"))) .nil)
def keyBody : Rs := .call (.var "Reverse") (.cons (.field (.var "sh") "served_time_ms") .nil)
def minStmt : Rs := .bin "-" (.var "now_ms") (.bin "*" (.cast (.var "duration_minutes") (.ty "i64" .nil)) (.int 60000 ""))
def keep : Rs := .mcall (.mcall (.mcall (.var "history") "into_iter" .nil .nil) "filter" .nil (.cons (.clos (.cons (.var "sh") .nil) windowBody) .nil)) "collect" .nil .nil
def sortStmt : Rs := .mcall (.var "recent") "sort_by_key" .nil (.cons (.clos (.cons (.var "sh") .nil) keyBody) .nil)
def last : Rs := .mcall (.mcall (.mcall (.mcall (.var "recent") "into_iter" .nil .nil) "flat_map" .nil (.cons (.clos (.cons (.var "sh") .nil) responseBody) .nil))
  "take" .nil (.cons (.var "max_items") .nil)) "collect" .nil .nil

theorem eval_block {C : Ctx F} {r t as : Rs} {m : String} {v : Val F} {s : Env F} (h : eval C (.mcall r m t as) s = .ok v s) :
    eval C (.blk (.cons (.mcall r m t as) .nil)) s = .ok v s := by
  rw [eval, stmts, h]
  · exact congrArg (Res.ok _) (popTo_self _)
  · intros; contradiction

theorem recent_shape : ∃ h r, link Src.recentlyServedIds = .fn "recently_served_ids"
    (.cons (.param (.var "history") (.ty "impl" h)) (.cons (.param (.var "now_ms") (.ty "i64" .nil)) (.cons (.param (.var "duration_minutes") (.ty "u32" .nil))
      (.cons (.param (.var "max_items") (.ty "usize" .nil)) .nil)))) (.ty "Vec" (.cons (.ty "u64" .nil) .nil))
    (.blk (.cons (.letS (.var "min_time_ms") .nil minStmt .nil) (.cons (.letS (.bindMut "recent") (.ty "Vec" r) keep .nil) (.cons (.semi sortStmt) (.cons last .nil))))) := by
  exact ⟨_, _, by with_unfolding_all exact (by kernel_rfl)⟩

theorem ids_run (fm : FloatModel F) (i : Ids) (s : Env F) : eval (G fm) idsBody (("ids", i.enc) :: s) = .ok (listV u64 i.list) (("ids", i.enc) :: s) := by
  have one : eval (G fm) (.mcall (.mcall (.arr (.cons (.field (.var "ids") "tweet_id") (.cons (.field (.var "ids") "source_tweet_id") .nil)))
      "into_iter" .nil .nil) "flatten" .nil .nil) (("ids", i.enc) :: s) = .ok (listV i64V (i.tweet.toList ++ i.source.toList)) (("ids", i.enc) :: s) := by
    obtain ⟨a, b⟩ := i
    cases a <;> cases b <;> simp [G, rust, Ids.enc, flatten, flat, listV, i64V]
  have two := eval_map (C := G fm) (x := "id") (t := .nil) (body := .cast (.var "id") (.ty "u64" .nil)) (d := i64V) (e := u64) (g := asU64) (by kernel_rfl) (by kernel_rfl) one
    (fun a _ => by simp [G, rust, i64V, wrap_u64, u64])
  exact eval_block two

theorem entry_run (fm : FloatModel F) (e : Entry) (s : Env F) : eval (G fm) entryBody (("entry", e.enc) :: s) = .ok (listV u64 e.list) (("entry", e.enc) :: s) := by
  obtain ⟨k, is⟩ := e
  have one : eval (G fm) (.mcall (.field (.var "entry") "item_ids") "iter" .nil .nil) (("entry", (⟨k, is⟩ : Entry).enc) :: s) =
      .ok (listV (listV Ids.enc) is.toList) (("entry", (⟨k, is⟩ : Entry).enc) :: s) := by
    cases is <;> simp [G, rust, Entry.enc, listV]
  have two := eval_flatMap (C := G fm) (x := "ids") (t := .nil) (body := idsBody) (g := Ids.list) (e := u64) (by kernel_rfl) (by kernel_rfl)
    (eval_flatten (t := .nil) (by kernel_rfl) one) (fun a _ => ids_run fm a _)
  rw [entryBody, eval_block two]
  cases is <;> simp [Entry.list]

theorem response_run (fm : FloatModel F) (r : Response) (s : Env F) :
    eval (G fm) responseBody (("sh", r.enc) :: s) = .ok (listV u64 r.list) (("sh", r.enc) :: s) := by
  have one : eval (G fm) (.mcall (.field (.var "sh") "entries") "iter" .nil .nil) (("sh", r.enc) :: s) = .ok (listV Entry.enc r.entries) (("sh", r.enc) :: s) := by
    simp [G, rust, Response.enc, listV]
  have two := eval_flatMap (C := G fm) (x := "entry") (t := .nil) (body := entryBody) (g := Entry.list) (e := u64) (by kernel_rfl) (by kernel_rfl)
    (eval_filter (x := "entry") (t := .nil) (body := notCarousel) (q := (·.kind != "EntityIdType::VIDEO_CAROUSEL_MODULE")) (by kernel_rfl) (by kernel_rfl) one
      (fun a _ => by by_cases h : a.kind = "EntityIdType::VIDEO_CAROUSEL_MODULE" <;> simp [notCarousel, G, kinds, rust, Entry.enc, h])) (fun a _ => entry_run fm a _)
  exact eval_block two

/-! ## The order -/

def newer (a b : Response) : Bool := optLe b.time a.time

theorem sortDown_map {α β : Type} (k : α → Option Int) (e : α → β) (l : List α) :
    sortDown ((l.map k).zip (l.map e)) = (l.mergeSort fun a b => optLe (k b) (k a)).map e := by
  have : (l.map k).zip (l.map e) = l.map fun a => (k a, e a) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [sortDown, this, ← List.map_mergeSort (r := fun a b => optLe (k b) (k a)) (fun _ _ _ _ => rfl), List.map_map]; rfl

theorem mapM_key (l : List Response) : (l.map fun r => (.ctor "Reverse" [optV i64V r.time] : Val F)).mapM revKey = .some (l.map (·.time)) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.map_cons, List.mapM_cons, ih]
    obtain ⟨t, es⟩ := r
    cases t <;> rfl

theorem sort_run (fm : FloatModel F) (l : List Response) (s : Env F) :
    eval (G fm) sortStmt (("recent", listV Response.enc l) :: s) = .ok .unit (("recent", listV Response.enc (l.mergeSort newer)) :: s) := by
  have key := mapF_eq (clo (G fm) "sh" keyBody) (Response.enc (F := F)) (fun r => (.ctor "Reverse" [optV i64V r.time] : Val F)) (fun v => v)
    (("recent", listV Response.enc l) :: s) l (fun r _ => clo_run (by simp [keyBody, G, rust, tuple, Response.enc]))
  have a := args_clo (C := G fm) (x := "sh") (body := keyBody) (s := ("recent", listV Response.enc l) :: s) (by kernel_rfl)
  have link : assoc "sort_by_key" (G fm).meths = .some (true, sortByKey fm) := by kernel_rfl
  have rn : readNames.contains "sort_by_key" = false := by kernel_rfl
  rw [sortStmt, eval, link]
  simp only [rn, place, find, varPlace, listV, bind_ok, Bool.false_eq_true, ite_false, ite_true]
  simp only [listV] at a
  rw [a]
  simp only [listV, List.map_map] at key
  simp only [bind_ok, sortByKey, readPl, atLevel, readP, ite_true, Option.bind_some, key, Function.comp_def]
  have := mapM_key (F := F) l
  simp only [this, sortDown_map, writePl, atLevel, writeP, setLevel, ite_true, Option.bind_some, Option.map_some, need, bind_ok]
  rfl

theorem window_run (fm : FloatModel F) (now : Int) (minutes : Nat) (h : List Response) (s : Env F) (start : find "history" s = .some (0, listV Response.enc h)) :
    eval (G fm) keep (("min_time_ms", i64V (now - minutes * 60000)) :: s) =
      .ok (listV Response.enc (h.filter (inWindow now minutes))) (("min_time_ms", i64V (now - minutes * 60000)) :: s) := by
  refine eval_collect (by kernel_rfl) (eval_filter (q := inWindow now minutes) (by kernel_rfl) (by kernel_rfl) (eval_intoIter (by kernel_rfl) ?_) ?_)
  · rw [eval, find]; simp [start, listV]
  · intro r _
    obtain ⟨t, es⟩ := r
    cases t <;> simp [windowBody, G, rust, Response.enc, i64V, inWindow]

/-! ## The function -/

/-- **What `recently_served_ids` gives**, read off its text: the responses in the window, newest first and otherwise in the order given, their IDs in order, at
most `max` of them. -/
def recentList (h : List Response) (now : Int) (minutes max : Nat) : List Nat :=
  (((h.filter (inWindow now minutes)).mergeSort newer).flatMap Response.list).take max

/-- The run itself, with panics. -/
def recentOutcome (fm : FloatModel F) (text : Rs) (h : List Response) (now : Int) (minutes max : Nat) : Res F (Val F) :=
  callFn (G fm) "Self" (link text) [.val (listV Response.enc h), .val (i64V now), .val (.int .u32 minutes), .val (usz max)] []

theorem mul_run (fm : FloatModel F) (a : Int) (n : Int) (s : Env F) : binop fm "*" (.int .i64 a) (.int .lit n) s = orPanic (mkInt .i64 (a * n)) s := by
  have h : ("*" = "%") = False := by simp
  simp only [binop, arithL, arith, unify, h, false_and, ite_false, ite_true, String.reduceEq, reduceCtorEq]
theorem sub_run (fm : FloatModel F) (a b : Int) (s : Env F) : binop fm "-" (.int .i64 a) (.int .i64 b) s = orPanic (mkInt .i64 (a - b)) s := by
  have h : ("-" = "%") = False := by simp
  simp only [binop, arithL, arith, unify, h, false_and, ite_false, ite_true, String.reduceEq]
theorem window_start (C : Ctx F) (now : Int) (minutes : Nat) (u : minutes < 2 ^ 32) (s : Env F) {a b : Rs} (h : eval C b s = .ok (.int .u32 minutes) s)
    (k : eval C a s = .ok (i64V now) s) :
    eval C (.bin "-" a (.bin "*" (.cast b (.ty "i64" .nil)) (.int 60000 ""))) s = orPanic (mkInt .i64 (now - minutes * 60000)) s := by
  have c : eval C (.cast b (.ty "i64" .nil)) s = .ok (.int .i64 minutes) s := by
    have : castV C.fm "i64" (.int .u32 minutes) = .some (.int .i64 (wrap .i64 minutes)) := by kernel_rfl
    rw [eval, h, bind_ok]
    show need (castV C.fm "i64" (.int .u32 minutes)) s "as" = _
    rw [this, wrap_small u]; rfl
  have lit : eval C (.int 60000 "") s = .ok (.int .lit (60000 : Nat)) s := by rw [eval]; kernel_rfl
  have p : eval C (.bin "*" (.cast b (.ty "i64" .nil)) (.int 60000 "")) s = .ok (.int .i64 (minutes * 60000)) s := by
    rw [eval, c, bind_ok, lit, bind_ok]
    show binop C.fm "*" (.int .i64 minutes) (.int .lit (60000 : Nat)) s = _
    rw [mul_run, show ((60000 : Nat) : Int) = 60000 from rfl, fits_i64 (by omega)]; rfl
  rw [eval, k, bind_ok, p, bind_ok]
  exact sub_run C.fm now (minutes * 60000) s
theorem min_run (fm : FloatModel F) (now : Int) (minutes : Nat) (u : minutes < 2 ^ 32) (a b : Val F) :
    eval (G fm) minStmt [("max_items", a), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", b)] =
      orPanic (mkInt .i64 (now - minutes * 60000)) [("max_items", a), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", b)] :=
  window_start (G fm) now minutes u _ (by simp [eval, find]) (by simp [eval, find])

theorem last_run (fm : FloatModel F) (l : List Response) (max : Nat) (v : Val F) (d n b : String × Val F) :
    let s := [("recent", listV Response.enc l), ("min_time_ms", v), ("max_items", usz max), d, n, b]
    eval (G fm) last s = .ok (listV u64 ((l.flatMap Response.list).take max)) s := by
  intro s
  refine eval_collect (by kernel_rfl) ?_
  have ids := eval_flatMap (C := G fm) (x := "sh") (t := .nil) (body := responseBody) (d := Response.enc) (l := l) (s := s) (g := Response.list) (e := u64) (by kernel_rfl) (by kernel_rfl)
    (eval_intoIter (r := .var "recent") (t := .nil) (by kernel_rfl) (by simp [s, eval, find, listV])) (fun r _ => response_run fm r _)
  rw [call_lib (f := M.take) (bs := [.val (usz max)]) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl) ids (by simp [s, args, find])]
  simp [M.take, usz]

/-- The four statements, once the start of the window is known. -/
theorem body_run (fm : FloatModel F) (h : List Response) (now start : Int) (minutes max : Nat) (r : Rs) (is : start = now - minutes * 60000)
    (first : eval (G fm) minStmt [("max_items", usz max), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", listV Response.enc h)] =
      .ok (i64V start) [("max_items", usz max), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", listV Response.enc h)]) :
    eval (G fm) (.blk (.cons (.letS (.var "min_time_ms") .nil minStmt .nil) (.cons (.letS (.bindMut "recent") (.ty "Vec" r) keep .nil) (.cons (.semi sortStmt) (.cons last .nil)))))
      [("max_items", usz max), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", listV Response.enc h)] =
      .ok (listV u64 (recentList h now minutes max)) [("max_items", usz max), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", listV Response.enc h)] := by
  have w := window_run fm now minutes h [("max_items", usz max), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", listV Response.enc h)] (by simp [find])
  rw [← is] at w
  have sorted := sort_run fm (h.filter (inWindow now minutes))
    [("min_time_ms", i64V start), ("max_items", usz max), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", listV Response.enc h)]
  have done := last_run fm ((h.filter (inWindow now minutes)).mergeSort newer) max (i64V start) ("duration_minutes", .int .u32 minutes) ("now_ms", i64V now) ("history", listV Response.enc h)
  dsimp only at done
  have co : coerceF (G fm).fm (.ty "Vec" r) (listV Response.enc (h.filter (inWindow now minutes))) = listV Response.enc (h.filter (inWindow now minutes)) := by simp [rust, listV]
  have ne : ∀ (p ty i els : Rs), Rs.semi sortStmt = Rs.letS p ty i els → False := fun _ _ _ _ e => Rs.noConfusion e
  have ne' : ∀ (p ty i els : Rs), last = Rs.letS p ty i els → False := by unfold last; exact fun _ _ _ _ e => Rs.noConfusion e
  rw [eval, stmts, first, bind_ok]
  simp only [coerceF, coerce, bindPat, List.cons_append, List.nil_append]
  rw [stmts, w, bind_ok, co]
  simp only [bindPat, List.cons_append, List.nil_append]
  rw [stmts, eval, sorted, bind_ok, bind_ok, stmts, done]
  · rfl
  all_goals first | exact ne' | exact ne | exact fun e => Rs.noConfusion e

/-- A call whose body ends well, or panics. -/
theorem call_ok {C : Ctx F} {n : String} {ps rt b : Rs} {as : List (Arg F)} {e e' s : Env F} {v : Val F} (ok : argsOk as = true) (fr : frame C.fm s ps as = .some (e, []))
    (run : eval { C with clos := [], self := "Self" } b e.reverse = .ok v e') (out : copyOut C.fm e' 0 ps as s = .some s) :
    callFn C "Self" (.fn n ps rt b) as s = .ok (coerceF C.fm rt v) s := by
  simp only [callFn, ok, fr, run, out, need, bind_ok, Bool.not_true, Bool.false_eq_true, ite_false]
theorem call_panic {C : Ctx F} {n : String} {ps rt b : Rs} {as : List (Arg F)} {e s : Env F} (ok : argsOk as = true) (fr : frame C.fm s ps as = .some (e, []))
    (run : eval { C with clos := [], self := "Self" } b e.reverse = .panic) : callFn C "Self" (.fn n ps rt b) as s = .panic := by
  simp only [callFn, ok, fr, run, Bool.not_true, Bool.false_eq_true, ite_false]

/-- The call of the function: its outcome is that of its body. -/
theorem recent_call (fm : FloatModel F) (h : List Response) (now : Int) (minutes max : Nat) : ∃ r, let s := [("max_items", usz max), ("duration_minutes", .int .u32 minutes), ("now_ms", i64V now), ("history", listV Response.enc h)]
    let e := eval (G fm) (.blk (.cons (.letS (.var "min_time_ms") .nil minStmt .nil) (.cons (.letS (.bindMut "recent") (.ty "Vec" r) keep .nil) (.cons (.semi sortStmt) (.cons last .nil))))) s
    (∀ vs, e = .ok (.list vs) s → recentOutcome fm Src.recentlyServedIds h now minutes max = .ok (.list vs) []) ∧
    (e = .panic → recentOutcome fm Src.recentlyServedIds h now minutes max = .panic) := by
  obtain ⟨p, r, shape⟩ := recent_shape
  refine ⟨r, ?_⟩
  have fr : frame (G fm).fm [] (.cons (.param (.var "history") (.ty "impl" p)) (.cons (.param (.var "now_ms") (.ty "i64" .nil)) (.cons (.param (.var "duration_minutes") (.ty "u32" .nil))
      (.cons (.param (.var "max_items") (.ty "usize" .nil)) .nil)))) [.val (listV Response.enc h), .val (i64V now), .val (.int .u32 minutes), .val (usz max)] =
      .some ([("history", listV Response.enc h), ("now_ms", i64V now), ("duration_minutes", .int .u32 minutes), ("max_items", usz max)], []) := by kernel_rfl
  have ok : argsOk [.val (listV (F := F) Response.enc h), .val (i64V now), .val (.int .u32 minutes), .val (usz max)] = true := by kernel_rfl
  rw [recentOutcome, shape]
  exact ⟨fun vs e => call_ok ok fr e (by kernel_rfl), fun e => call_panic ok fr e⟩

/-- **The whole function on every history**: `recentList`, and a panic exactly if the start of the window is not an `i64`. -/
theorem recent_outcome (fm : FloatModel F) (h : List Response) (now : Int) (minutes max : Nat) (u : minutes < 2 ^ 32) :
    (-2 ^ 63 ≤ now - minutes * 60000 ∧ now - minutes * 60000 < 2 ^ 63 →
      recentOutcome fm Src.recentlyServedIds h now minutes max = .ok (listV u64 (recentList h now minutes max)) []) ∧
    (¬(-2 ^ 63 ≤ now - minutes * 60000 ∧ now - minutes * 60000 < 2 ^ 63) → recentOutcome fm Src.recentlyServedIds h now minutes max = .panic) := by
  obtain ⟨r, good, bad⟩ := recent_call fm h now minutes max
  have first := min_run fm now minutes u (usz max) (listV Response.enc h)
  refine ⟨fun fit => good _ ?_, fun fit => bad ?_⟩
  · rw [fits_i64 fit] at first
    exact body_run fm h now _ minutes max r rfl first
  · have : (mkInt .i64 (now - (minutes : Int) * 60000) : Option (Val F)) = .none := ite_eq_right fit
    rw [this] at first
    rw [eval, stmts, first]; rfl

end HistoryProof
