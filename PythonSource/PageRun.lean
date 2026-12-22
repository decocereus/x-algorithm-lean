import PythonSource.PageRun1
import PythonSource.PageRun2
import PythonSource.PageRun3
import PythonSource.PageRun4
import PythonSource.PageRun5

/-! `page_serve_weighted_score`: all statements together. -/
namespace PythonBridge.Page
variable (c : Call) (m : Nat)

theorem assign_step (C : Ctx) (N : Nat) (env : Env) (x : String) (e ss : Py) (v : Val) (he : eval C N env e = .ok v)
    (hs : storable v = true) : exec C (N+2) env (.cons (.assign (.name x) e) ss) = exec C (N+1) ((x, v) :: env) ss := by
  rw [exec_cons, stmt_name, he, ok_bind, store_name, ite_eq_left hs]; rfl
theorem stmt_def (C : Ctx) (n env f ps r b) (h : ps.toList.all (fun | .param _ _ d => d == .nil | _ => false) = true) :
    stmt C (n+1) env (.fn f ps r b) = .ok (.go ((f, .fn ps b env) :: env)) :=
  (stmt_fn C n env f ps r b).trans (ite_eq_left h)
theorem start : exec (ctx c.L) (m+150) (env0 c) (rest 0) = exec (ctx c.L) (m+147) (env3 c) (rest 3) := by
  rw [show rest 0 = .cons (reduced% (body.toList.getD 0 .nil)) (.cons (reduced% (body.toList.getD 1 .nil))
    (.cons (reduced% (body.toList.getD 2 .nil)) (rest 3))) from rfl]
  rw [exec_cons, show stmt (ctx c.L) (m+149) (env0 c) _ = .ok (.go (env1 c)) from ?_, ok_bind, next_go,
    exec_cons, stmt_def _ _ _ _ _ _ _ rfl, ok_bind, next_go, exec_cons, stmt_def _ _ _ _ _ _ _ rfl, ok_bind, next_go]
  · rfl
  · have g : get "recsys_pb2" (env0 c) = none := rfl
    py_run [g, g_pb]
    rfl
theorem par_storable (B p) : storable (par B p) = true := st_par B p

/-- Every row and column of the source's result is the model's score. -/
theorem page_score (h : InRange c) : apply (ctx c.L) (m+152) (.glob "page_serve_weighted_score") (args c) [] =
    .ok (mat c.B c.K fun i j => .q (score c.L.rpow (weights c i) (post c i j) (options c i) c.offset)) := by
  have bound : bindArgs (eval (ctx c.L) (m+151) []) false (reduced% (((fnOf (ctx default) "page_serve_weighted_score").getD default).1)).toList
      (args c) [] = .ok (params.zip (args c)) := by
    py_run [args, st_opt, config, params, st_mat, st_cube, show ∀ B r, storable (requestV B r) = true from fun B r => by cases r <;> rfl]
    rfl
  rw [apply_def _ _ (d_page c.L)]
  refine (bind_first _ bound).trans ?_
  rw [ok_bind, run_eq]
  refine (bind_first _ (show exec (ctx c.L) (m+150) _ _ = .ok (.ret _) from ?_)).trans (ok_bind ..)
  refine (show exec (ctx c.L) (m+150) _ _ = exec (ctx c.L) (m+150) (env0 c) (rest 0) from rfl).trans ?_
  refine (start c m).trans ?_
  refine (assign_step (ctx c.L) (m+145) (env3 c) "favorite" (rhs 3) (rest 4) _ (s3 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+144) (env4 c) "reply" (rhs 4) (rest 5) _ (s4 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+143) (env5 c) "retweet" (rhs 5) (rest 6) _ (s5 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+142) (env6 c) "click" (rhs 6) (rest 7) _ (s6 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+141) (env7 c) "profile_click" (rhs 7) (rest 8) _ (s7 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+140) (env8 c) "vqv" (rhs 8) (rest 9) _ (s8 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+139) (env9 c) "share" (rhs 9) (rest 10) _ (s9 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+138) (env10 c) "share_via_dm" (rhs 10) (rest 11) _ (s10 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+137) (env11 c) "share_via_copy_link" (rhs 11) (rest 12) _ (s11 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+136) (env12 c) "quote" (rhs 12) (rest 13) _ (s12 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+135) (env13 c) "completion" (rhs 13) (rest 14) _ (s13 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+134) (env14 c) "cont_dwell_time" (rhs 14) (rest 15) _ (s14 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+133) (env15 c) "not_interested" (rhs 15) (rest 16) _ (s15 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+132) (env16 c) "report" (rhs 16) (rest 17) _ (s16 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+131) (env17 c) "not_dwelled" (rhs 17) (rest 18) _ (s17 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+130) (env18 c) "vqv_w" (rhs 18) (rest 19) _ (s18 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+129) (env19 c) "vqv_term" (rhs 19) (rest 20) _ (s19 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+128) (env20 c) "completion_w" (rhs 20) (rest 21) _ (s20 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+127) (env21 c) "completion_term" (rhs 21) (rest 22) _ (s21 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+126) (env22 c) "engage" (rhs 22) (rest 23) _ (s22 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+125) (env23 c) "dwell_term" (rhs 23) (rest 24) _ (s23 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+124) (env24 c) "not_dwelled_p" (rhs 24) (rest 25) _ (s24 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+123) (env25 c) "raw_add" (rhs 25) (rest 26) _ (s25 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+122) (env26 c) "use_mult" (rhs 26) (rest 27) _ (s26 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+121) (env27 c) "exp" (rhs 27) (rest 28) _ (s27 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+120) (env28 c) "off" (rhs 28) (rest 29) _ (s28 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+119) (env29 c) "skip" (rhs 29) (rest 30) _ (s29 c m h) rfl).trans ?_
  refine (s30 c m h).trans ?_
  refine (assign_step (ctx c.L) (m+117) (env31 c) "engage_b" (rhs 31) (rest 32) _ (s31 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+116) (env32 c) "exp_w" (rhs 32) (rest 33) _ (s32 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+115) (env33 c) "cap" (rhs 33) (rest 34) _ (s33 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+114) (env34 c) "cap" (rhs 34) (rest 35) _ (s34 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+113) (env35 c) "duration_secs" (rhs 35) (rest 36) _ (s35 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+112) (env36 c) "eligible" (rhs 36) (rest 37) _ (s36 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+111) (env37 c) "expected_term" (rhs 37) (rest 38) _ (s37 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+110) (env38 c) "expected_term" (rhs 38) (rest 39) _ (s38 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+109) (env39 c) "vqv_or_expected" (rhs 39) (rest 40) _ (s39 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+108) (env40 c) "time" (rhs 40) (rest 41) _ (s40 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+107) (env41 c) "raw_mul" (rhs 41) (rest 42) _ (s41 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+106) (env42 c) "raw" (rhs 42) (rest 43) _ (s42 c m h) rfl).trans ?_
  refine (assign_step (ctx c.L) (m+105) (env43 c) "add_positive" (rhs 43) (rest 44) _ (s43 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+104) (env44 c) "add_negative" (rhs 44) (rest 45) _ (s44 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+103) (env45 c) "mul_positive" (rhs 45) (rest 46) _ (s45 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+102) (env46 c) "mul_negative" (rhs 46) (rest 47) _ (s46 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+101) (env47 c) "positive_sum" (rhs 47) (rest 48) _ (s47 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+100) (env48 c) "negative_sum" (rhs 48) (rest 49) _ (s48 c m h) (par_storable ..)).trans ?_
  refine (assign_step (ctx c.L) (m+99) (env49 c) "total_sum" (rhs 49) (rest 50) _ (s49 c m h) (par_storable ..)).trans ?_
  exact s50 c m h
end PythonBridge.Page
