import PythonSource.Arrays
import PythonSource.Text
import PythonSource.PageModel

/-! `phoenix/xrex/models/page_rl.py`: `_row_or_default` and `page_serve_weighted_score`. -/
namespace PythonBridge.Page
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (L : Lib) (n : Nat)

/-- Every excerpt of page_rl.py that the function reads. -/
def ctx (L : Lib) : Ctx := { lib := L, mod := Src.pageImports.toList ++ Src.pageCompleted.toList ++
  Src.pageConfig.toList ++ Src.pageFields.toList ++ Src.pageMinDuration.toList ++ Src.pageRowOrDefault.toList ++
  Src.pageScore.toList }

/-- `none` is NaN, which asks for the default. -/
def num : Option Rat → E
  | some r => .q r
  | none => .nan
/-- An optional argument with one number for each row. -/
def optV (B : Nat) : Option (Nat → Option Rat) → Val
  | none => .none
  | some f => line B fun i => num (f i)
/-- The value used in row `i`. -/
def given (v : Option (Nat → Option Rat)) (default : Rat) (i : Nat) : Rat := match v with
  | none => default
  | some f => (f i).getD default
def rowP (v : Option (Nat → Option Rat)) (d : Rat) : Par := match v with
  | none => .of (.q d)
  | some f => .col fun i => .q ((f i).getD d)
theorem rowP_f (v d i) : (rowP v d).f i = .q (given v d i) := by cases v <;> rfl

theorem g_jnp : look (ctx L) n "jnp" none = .ok (.lib ["numpy", "jax"]) := look_val _ _ rfl
theorem g_jax : look (ctx L) n "jax" none = .ok (.lib ["jax"]) := look_val _ _ rfl
theorem g_pb : look (ctx L) n "recsys_pb2" none = .ok (.lib ["recsys_pb2", "xai_proto"]) := look_val _ _ rfl
theorem g_row : look (ctx L) n "_row_or_default" none = .ok (.glob "_row_or_default") := look_val _ _ rfl
theorem d_row : fnOf (ctx L) "_row_or_default" =
    some (reduced% ((fnOf (ctx default) "_row_or_default").getD default)) := rfl
theorem st_opt (B v) : storable (optV B v) = true := by cases v <;> rfl

theorem fill (B : Nat) (d : Rat) (f : Nat → Option Rat) :
    where3 (col1 B fun i => (num (f i)).isnan) (.e (.q d)) (col1 B fun i => num (f i)) =
    .ok (par B (.col fun i => .q ((f i).getD d))) := by
  refine (w_ppp B (.col fun i => (num (f i)).isnan) (.of (.q d)) (.col fun i => num (f i))).trans ?_
  show Except.ok (col1 B _) = _
  refine congrArg Except.ok (congrArg (col1 B) (funext fun i => ?_))
  show E.sel (num (f i)).isnan (.q d) (num (f i)) = _
  cases h : f i <;> simp [Par.col, h] <;> rfl
theorem num_num (x) : (num x).num = num x := by cases x <;> rfl

/-- `_row_or_default`: absent arguments and NaN entries both give the default. -/
theorem row_or_default (B : Nat) (v : Option (Nat → Option Rat)) (d : Rat) :
    apply (ctx L) (n+30) (.glob "_row_or_default") [optV B v, .e (.q d)] [] = .ok (par B (rowP v d)) := by
  rw [apply_def _ _ (d_row L)]
  cases v with
  | none => py_run [optV, g_jnp]; rfl
  | some f => py_run [optV, g_jnp, num_num, fill]; rfl

/-! ## Inputs -/

/-- `PageServeScoreConfig` with any numbers in it. -/
def config (w : Weights) (offset : Rat) : Val := .obj "PageServeScoreConfig" [
  ("favorite_weight", .e (.q w.favorite)), ("reply_weight", .e (.q w.reply)), ("retweet_weight", .e (.q w.retweet)),
  ("click_weight", .e (.q w.click)), ("profile_click_weight", .e (.q w.profileClick)), ("vqv_weight", .e (.q w.vqv)),
  ("share_weight", .e (.q w.share)), ("share_via_dm_weight", .e (.q w.shareDm)),
  ("share_via_copy_link_weight", .e (.q w.shareLink)), ("quote_weight", .e (.q w.quot)),
  ("completion_weight", .e (.q w.completion)), ("cont_dwell_time_weight", .e (.q w.dwell)),
  ("not_interested_weight", .e (.q w.notInterested)), ("report_weight", .e (.q w.report)),
  ("not_dwelled_weight", .e (.q w.notDwelled)), ("min_video_duration_ms", .e (.q w.minVideo)),
  ("negative_offset", .e (.q offset))]

/-- `request_weights`: absent, or one row of 16 numbers for each request, where NaN asks for the default. -/
abbrev Request := Option (Nat → Nat → Option Rat)
def requestV (B : Nat) : Request → Val
  | none => .none
  | some f => mat B 16 fun i k => num (f i k)
def column (r : Request) (k : Nat) : Option (Nat → Option Rat) := r.map fun f i => f i k

/-- One call: array sizes, configuration and arguments. Every optional argument may be absent, and
every number in it may be NaN. -/
structure Call where
  L : Lib
  B : Nat
  K : Nat
  /-- Number of action logits, and of continuous predictions, for each post. -/
  A : Nat
  D : Nat
  w : Weights
  offset : Rat
  logit : Nat → Nat → Nat → Rat
  cont : Nat → Nat → Nat → Rat
  dur : Nat → Nat → Rat
  request : Request
  exponent : Option (Nat → Option Rat)
  powerOffset : Option (Nat → Option Rat)
  bias : Option (Nat → Option Rat)
  mult : Option (Nat → Option Rat)
  watch : Option (Nat → Option Rat)
  cap : Option (Nat → Option Rat)
  linear : Option (Nat → Option Rat)

/-- The arguments of `page_serve_weighted_score`, in order. -/
def args (c : Call) : List Val := [
  config c.w c.offset, cube c.B c.K c.A fun i j a => .q (c.logit i j a), cube c.B c.K c.D fun i j a => .q (c.cont i j a),
  mat c.B c.K fun i j => .q (c.dur i j), requestV c.B c.request, optV c.B c.exponent, optV c.B c.powerOffset,
  optV c.B c.bias, optV c.B c.mult, optV c.B c.watch, optV c.B c.cap, optV c.B c.linear]

theorem d_page : fnOf (ctx L) "page_serve_weighted_score" =
    some (reduced% ((fnOf (ctx default) "page_serve_weighted_score").getD default)) := rfl
def params : List String := ["cfg", "logits", "cont_preds", "video_duration_ms", "request_weights", "power_exponent",
  "power_offset", "engage_bias", "multiplicative", "expected_watch_weight", "expected_watch_cap_secs",
  "not_dwelled_linear_weight"]
def body : Py := ((fnOf (ctx default) "page_serve_weighted_score").getD default).2
/-- Parameters and body of a function defined in the body. -/
def inner (f : String) : Py × Py :=
  match body.toList.find? (fun s => match s with | .fn g _ _ _ => g == f | _ => false) with
  | some (.fn _ ps _ b) => (ps, b)
  | _ => default
def headF (env : Env) : Val := .fn (inner "head").1 (inner "head").2 env
def weightF (env : Env) : Val := .fn (inner "weight").1 (inner "weight").2 env
theorem inner_head : inner "head" = reduced% (inner "head") := rfl
theorem inner_weight : inner "weight" = reduced% (inner "weight") := rfl

/-- `head(idx)`: the sigmoid of one logit of every post. -/
theorem head_eq (env : Env) (B K A : Nat) (l : Nat → Nat → Nat → Rat) (a : Nat) (h : a < A)
    (e1 : get "logits" env = some (cube B K A fun i j a => .q (l i j a))) (e2 : get "jax" env = none)
    (e3 : get "jnp" env = none) :
    apply (ctx L) (n+20) (headF env) [.e (.q (a : Rat))] [] = .ok (mat B K fun i j => .q (L.sigmoid (l i j a))) := by
  unfold headF
  rw [inner_head]
  py_run [e1, e2, e3, g_jax, g_jnp, index_last B K A _ a h]
  rfl

def names : List String := ["favorite_weight", "reply_weight", "retweet_weight", "click_weight", "profile_click_weight",
  "vqv_weight", "share_weight", "quote_weight", "cont_dwell_time_weight", "not_interested_weight", "report_weight",
  "not_dwelled_weight", "min_video_duration_ms", "share_via_dm_weight", "share_via_copy_link_weight", "completion_weight"]
theorem g_names : look (ctx L) (n+20) "RANKING_SCORE_WEIGHT_FIELDS" none = .ok (.tup (names.map .str)) := rfl
theorem g_getattr : look (ctx L) n "getattr" none = .ok (.lib ["getattr", "builtins"]) := look_val _ _ rfl

/-- `weight(name)`: the request's number for this weight, or the configured one. -/
theorem weight_eq (env : Env) (B : Nat) (w : Weights) (offset : Rat) (r : Request) (name : String) (k : Nat) (d : Rat)
    (hk : k < 16) (h1 : strIndex name 0 (names.map .str) = .ok (.e (.q (k : Nat))))
    (h2 : ∀ m, apply (ctx L) (m+1) (.lib ["getattr", "builtins"]) [config w offset, .str name] [] = .ok (.e (.q d)))
    (e1 : get "request_weights" env = some (requestV B r)) (e2 : get "cfg" env = some (config w offset))
    (e3 : get "jnp" env = none) (e4 : get "getattr" env = none) (e5 : get "RANKING_SCORE_WEIGHT_FIELDS" env = none) :
    apply (ctx L) (n+60) (weightF env) [.str name] [] = .ok (par B (rowP (column r k) d)) := by
  have lc (n x) : look (ctx L) n x (some (config w offset)) = .ok (config w offset) := rfl
  unfold weightF
  rw [inner_weight]
  cases r with
  | none => py_run [e1, e2, e3, e4, e5, lc, g_getattr, h2, requestV]; rfl
  | some f =>
    py_run [e1, e2, e3, e4, e5, lc, g_getattr, h2, requestV, g_jnp, g_names, h1,
      show ∀ p, method (ctx L) (.tup (names.map .str)) "index" [.str p] [] = strIndex p 0 (names.map .str) from
        fun _ => rfl, index_column B 16 _ k hk, num_num, fill]
    rfl

/-! ## The body, split at its statements -/

/-- `py_run` with lemmas that need enough fuel. -/
macro "py_deep" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (maxSteps := 1000000) (disch := omega) only [py, String.reduceEq, String.reduceBEq, reduceIte, $ls,*])

/-- Names the body assigns, before their first assignment. -/
def unset : Env := reduced% ((assigned body).map (·, Val.unbound))
theorem unset_eq : (assigned body).map (·, Val.unbound) = unset := rfl
/-- Variables when the body starts, when `head` is defined, and when `weight` is. -/
def env0 (c : Call) : Env := params.zip (args c) ++ unset
def env1 (c : Call) : Env := ("an", .lib ["ActionName", "recsys_pb2", "xai_proto"]) :: env0 c
def env2 (c : Call) : Env := ("head", headF (env1 c)) :: env1 c
/-- Statements `a` to `a + len` of the body, then `tail`. -/
def seg (a len : Nat) (tail : Py) : Py := ((body.toList.drop a).take len).foldr .cons tail
end PythonBridge.Page
