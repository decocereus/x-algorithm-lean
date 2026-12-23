import TopKProof.Syntax
import ReplyPathProof.Source
import Bridge.Stateful
import ReplyPathProof.Model

/-!
What the parsed `content_dedup::apply` is linked against.

The text is `ReplyPathProof.Src.dedupApply`, parsed by the kernel there. It is run here **from the first line to the last** by `Bridge.eval`,
whose meaning is audited in `notes/SemanticsAudit.md`. `Bridge.accepts` holds of the tree (`accepted`), so the evaluator is used as it is meant to be.

Two things are added.

* `x[..]` is `x`. `Bridge` has no meaning for an index by the full range. In this text it occurs three times, as `&[][..]`, the empty slice.
  `whole` removes it. `three_ranges` says that nothing else changes.
* The functions of `library`, each with the meaning that its Rust documentation gives. They are assumptions:
  * `sort_unstable_by` is a sort. It is `stuck` unless the comparison is a total order. In this text two elements never compare as equal, because the
    indices differ, so the order is unique and "unstable" does not matter (`Model.lean`, `sort_run`).
  * `CandidatePayload::decode` undoes the encoding. A byte string is the pair of "has no bytes" and what `decode` returns.
  * A metric counts and does nothing else.
-/
namespace ContentProof
open Bridge
set_option autoImplicit false
variable {F : Type}

/-! ## The text -/

/-- `x[..]` is `x`. -/
def fullRange : Rs → Rs
  | .index a (.range .nil .nil) => a
  | r => r
def whole : Rs → Rs := TopKProof.rewrite fullRange
/-- **The function that is run**: the parsed `apply`, where `x[..]` is `x`. -/
def text : Rs := whole ReplyPathProof.Src.dedupApply

theorem accepted : accepts ReplyPathProof.Src.dedupApply = true := by decide +kernel
/-- The parser of `Bridge` reads the same tree from the same source. -/
theorem same_tree : Bridge.parseItem ReplyPathProof.Src.dedupApply.src = some ReplyPathProof.Src.dedupApply := by decide +kernel

/-- The places with a full range. -/
def ranges : Rs → List Rs := gather fun
  | .index a (.range .nil .nil) => [a]
  | _ => []
def bodyOf : Rs → Rs
  | .fn _ _ _ b => b
  | _ => .nil
/-- `[]` three times, and no full range is left. -/
theorem three_ranges : ranges (bodyOf ReplyPathProof.Src.dedupApply) = [.arr .nil, .arr .nil, .arr .nil] ∧ ranges (bodyOf text) = [] := by decide +kernel
/-- On a text without a full range `whole` does nothing. Here: the tree with `[]` for `[][..]` is a fixed point. -/
theorem whole_twice : whole text = text := by decide +kernel

/-! ## The library -/

abbrev Fn (F : Type) := List (Arg F) → Env F → Res F (Val F)

/-- `is_empty` of a slice, a string and a byte string. -/
def isEmpty : Fn F
  | [.val (.list vs)], s => .ok (.bool vs.isEmpty) s
  | [.val (.str t)], s => .ok (.bool (t == "")) s
  | [.val (.ctor _ [.bool b, _])], s => .ok (.bool b) s
  | _, _ => .stuck "is_empty"
def decode : Fn F
  | [.val (.ctor _ [_, d])], s => .ok d s
  | _, _ => .stuck "decode"
def sortUnstable (fm : FloatModel F) : Fn F
  | [.val (.ref l p), .fn true f], s => match readPl fm (l, p) s with
    | .some (.list vs) => match sortV (cmpOf f s) vs with
      | .some us => need (writePl fm (l, p) (.list us) s) s "sort_unstable_by" |>.bind fun s' _ => .ok .unit s'
      | .none => .stuck "sort_unstable_by"
    | _ => .stuck "sort_unstable_by"
  | _, _ => .stuck "sort_unstable_by"
/-- `Ordering::then_with` runs its closure only on a tie. -/
def thenWith : Fn F
  | [.val v, .fn _ f], s => match toOrd v with
    | .some .eq => f [] s
    | .some _ => .ok v s
    | .none => .stuck "then_with"
  | _, _ => .stuck "then_with"
/-- `Result::ok` -/
def resultOk : Fn F
  | [.val (.ctor n [v])], s => if n = "Ok" then .ok (.some v) s else if n = "Err" then .ok .none s else .stuck "ok"
  | _, _ => .stuck "ok"
def asSlice : Fn F
  | [.val (.list v)], s => .ok (.list v) s
  | _, _ => .stuck "as_slice"
def metric : Val F := .ctor "metric" []
/-- `with_label_values(&[label])` gives a metric again. -/
def labelled : Fn F
  | [.val v, .val (.list [.str _])], s => .ok v s
  | _, _ => .stuck "with_label_values"
/-- `inc_by` takes a `u64`, `observe` an `f64`, `inc` nothing. -/
def incBy : Fn F
  | [.val _, .val (.int .u64 _)], s => .ok .unit s
  | _, _ => .stuck "inc_by"
def observe : Fn F
  | [.val _, .val (.flt _)], s => .ok .unit s
  | _, _ => .stuck "observe"
def inc : Fn F
  | [.val _], s => .ok .unit s
  | _, _ => .stuck "inc"

def library (fm : FloatModel F) : Ctx F where
  fm
  consts := ["CONTENT_DEDUP_CANDIDATES_WITH_MEDIA", "CONTENT_DEDUP_DROPPED", "CONTENT_DEDUP_DROPPED_IN_TOP_K", "CONTENT_DEDUP_REQUESTS"].map (·, metric)
  fns := [("CandidatePayload::decode", decode)]
  meths := [("is_empty", false, isEmpty), ("sort_unstable_by", true, sortUnstable fm), ("then_with", false, thenWith), ("ok", false, resultOk),
    ("as_slice", false, asSlice), ("with_label_values", false, labelled), ("inc_by", false, incBy), ("observe", false, observe), ("inc", false, inc)]

/-- A call of a text with the signature of `apply`: the request, the parameters, and the scores, which the caller owns. The new scores are the last
of the values that a call writes back, as in `ScoringInputs`. -/
def callWith (fm : FloatModel F) (t : Rs) : ScoringInputs.Fn F
  | [q, p, scores] => match callFn (library fm) "Self" t [.val q, .val p, .val (.ref 0 [])] [("scores", scores)] with
    | .ok v [(_, l)] => .ok (v, [none, none, some l])
    | .panic => .panic
    | .stuck w => .stuck w
    | _ => .stuck "caller"
  | _ => .stuck "arguments"
/-- **The parsed `content_dedup::apply`.** -/
def applyFn (fm : FloatModel F) : ScoringInputs.Fn F := callWith fm text

end ContentProof
