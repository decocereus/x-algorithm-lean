import TopKProof.Leaves

/-!
`Selector::run` and `Selector::stat`: the calls around `select` that record statistics.

What these calls do outside the program is unknown, so each is a parameter that may panic and may return
anything. The theorems are equations that hold for all of them. So they say which calls are made, with what
arguments, in what order, and that nothing they return reaches the result.
-/
namespace TopKProof
open Bridge SelectorProof
variable {F : Type}

/-- The instrumentation. `none` is a panic. A list is the unknown content of a handle. -/
structure Probes (F : Type) where
  /-- `Selector::name` -/
  name : List (Val F) → Option String
  /-- `std::any::type_name_of_val` -/
  typeName : List (Val F) → Option String
  /-- `ComponentStats::begin` -/
  begin : List (Val F) → Option (List (Val F))
  /-- `ComponentStats::finish_with_input` -/
  finish : List (Val F) → Option Unit
  /-- `Span::current` -/
  current : List (Val F) → Option (List (Val F))
  /-- `Span::record` -/
  record : List (Val F) → Option Unit
  /-- `global_stats_receiver`. The inner `none` means that there is no receiver. -/
  receiver : List (Val F) → Option (Option (List (Val F)))
  /-- `PipelineStage::stat_labels` -/
  labels : List (Val F) → Option (List (Val F))
  /-- `observe` and `incr` of the receiver -/
  observe : List (Val F) → Option Unit
  incr : List (Val F) → Option Unit

/-- An unknown function as a callable. -/
def call {α : Type} (f : List (Val F) → Option α) (e : α → Val F) : List (Arg F) → Env F → Res F (Val F) :=
  fun as s => match vArgs as with
    | .some vs => orPanic ((f vs).map e) s
    | .none => .stuck "arguments"

def unitV : Unit → Val F := fun _ => .unit
def handle (n : String) (vs : List (Val F)) : Val F := .ctor n vs

/-- `format!("{}.run", x)` for a string `x`. No other template has a meaning here. -/
def formatFn : List (Arg F) → Env F → Res F (Val F)
  | [.val (.str t), .val (.str x)], s => if t = "{}.run" then .ok (.str (x ++ ".run")) s else .stuck "format!"
  | _, _ => .stuck "format!"

def asStr : List (Arg F) → Env F → Res F (Val F)
  | [.val (.str x)], s => .ok (.str x) s
  | _, _ => .stuck "as_str"

def bucket : Val F := ctorV "HistogramBuckets::Bucket0To50"

/-- The parsed `SelectResult::len` and `SelectResult::is_empty`. -/
def lenFn (fm : FloatModel F) := callFn { fm } "SelectResult" Src.resultLen
def isEmptyFn (fm : FloatModel F) := callFn { fm } "SelectResult" Src.resultIsEmpty

/-- The parsed `Selector::stat`. -/
def Probes.stat (P : Probes F) (fm : FloatModel F) := callFn
  { fm := fm, consts := [("HistogramBuckets::Bucket0To50", bucket)]
    fns := [("global_stats_receiver", call P.receiver (optV (handle "StatsReceiver"))), ("format!", formatFn)]
    meths := [("name", false, call P.name .str), ("len", false, lenFn fm), ("as_str", false, asStr),
          ("stat_labels", false, call P.labels .list), ("observe", false, call P.observe unitV),
          ("incr", false, call P.incr unitV)] }
  "Self" Src.stat

/-- The parsed `Selector::run` around a `select`. -/
def Probes.run (P : Probes F) (fm : FloatModel F) (select : List (Arg F) → Env F → Res F (Val F)) := callFn
  { fm := fm
    fns := [("ComponentStats::begin", call P.begin (handle "ComponentStats")),
      ("type_name_of_val", call P.typeName .str), ("Span::current", call P.current (handle "Span"))]
    meths := [("name", false, call P.name .str), ("select", false, select),
          ("finish_with_input", false, call P.finish unitV), ("record", false, call P.record unitV),
          ("stat", false, P.stat fm)] }
  "Self" Src.run

def resultV (selected rest : List (Val F)) : Val F :=
  .struct "SelectResult" [("selected", .list selected), ("non_selected", .list rest)]

theorem len_eq (fm : FloatModel F) (a b : List (Val F)) (s : Env F) :
    lenFn fm [.val (resultV a b)] s = .ok (usz a.length) s := by
  simp [lenFn, Src.resultLen, rust, resultV]

theorem isEmpty_eq (fm : FloatModel F) (a b : List (Val F)) (s : Env F) :
    isEmptyFn fm [.val (resultV a b)] s = .ok (.bool (a.isEmpty && b.isEmpty)) s := by
  cases a <;> cases b <;> simp [isEmptyFn, Src.resultIsEmpty, rust, resultV]

/-- The calls that `stat` makes for `n` selected posts. -/
def Probes.stats (P : Probes F) (fm : FloatModel F) (stage : String) (n : Nat) : Option Unit := do
  let some r ← P.receiver [] | return ()
  let name ← P.name [me]
  let k ← P.name [me]
  let labels ← P.labels [ctorV stage, .str k, .str "result_size"]
  P.observe [handle "StatsReceiver" r, .str (name ++ ".run"), .list labels, .flt (fm.ofInt n), bucket]
  if n = 0 then
    let k ← P.name [me]
    let labels ← P.labels [ctorV stage, .str k, .str "result_empty"]
    P.incr [handle "StatsReceiver" r, .str (name ++ ".run"), .list labels, .int .u64 1]

/-- A length converted to `f64` is zero exactly when the length is. -/
def CountLaw (fm : FloatModel F) (n : Nat) : Prop := fm.eq (fm.ofInt n) (fm.lit 0 1) = decide (n = 0)

theorem stat_eq (P : Probes F) (fm : FloatModel F) (stage : String) (a b : List (Val F)) (s : Env F)
    (hc : CountLaw fm a.length) :
    P.stat fm [.val me, .val (resultV a b), .val (ctorV stage)] s =
      orPanic ((P.stats fm stage a.length).map unitV) s := by
  have hl := len_eq fm a b
  have hf : castV fm "f64" (usz a.length) = some (.flt (fm.ofInt a.length)) := rfl
  simp only [resultV] at hl ⊢
  simp only [CountLaw] at hc
  simp only [Probes.stats, me]
  cases h1 : P.receiver [] with
  | none => simp [Probes.stat, Src.stat, rust, call, h1]
  | some r => cases r with
    | none => simp [Probes.stat, Src.stat, rust, call, h1, unitV]
    | some r =>
      cases h2 : P.name [.ctor "Self" []] with
      | none => simp [Probes.stat, Src.stat, rust, call, h1, h2]
      | some name =>
        cases h3 : P.labels [.ctor stage [], .str name, .str "result_size"] with
        | none => simp [Probes.stat, Src.stat, rust, call, h1, h2, h3, handle, formatFn, asStr, hl, hf]
        | some labels =>
          cases h4 : P.observe [.ctor "StatsReceiver" r, .str (name ++ ".run"), .list labels,
            .flt (fm.ofInt a.length), .ctor "HistogramBuckets::Bucket0To50" []] with
          | none => simp [Probes.stat, Src.stat, rust, call, h1, h2, h3, h4, handle, formatFn, asStr, hl, hf, bucket]
          | some u =>
            simp [Probes.stat, Src.stat, rust, call, h1, h2, h3, h4, handle, formatFn, asStr, hl, hf, bucket, hc]
            by_cases ha : a = []
            · rw [ite_eq_left ha, ite_eq_left ha]
              cases h5 : P.labels [.ctor stage [], .str name, .str "result_empty"] with
              | none => simp [rust]
              | some labels' =>
                simp [rust]
                generalize P.incr _ = o
                cases o <;> simp [rust, unitV]
            · rw [ite_eq_right ha, ite_eq_right ha]
              simp [rust, unitV]

/-- The calls that `run` makes around a `select` that returns `a` and `b`, given `n` posts. -/
def Probes.before (P : Probes F) (stage : String) : Option (List (Val F)) := do
  let name ← P.name [me]
  let ty ← P.typeName [me]
  P.begin [ctorV stage, .str name, .str ty]

def Probes.after (P : Probes F) (fm : FloatModel F) (stage : String) (stats : List (Val F)) (n a b : Nat) :
    Option Unit := do
  P.finish [handle "ComponentStats" stats, usz n]
  let span ← P.current []
  P.record [handle "Span" span, .str "selected_count", usz a]
  P.record [handle "Span" span, .str "non_selected_count", usz b]
  P.stats fm stage a

theorem run_eq (P : Probes F) (fm : FloatModel F) (stage : String)
    (select : List (Arg F) → Env F → Res F (Val F)) (qf : List (String × Val F)) (cs a b : List (Val F)) (s : Env F)
    (hc : CountLaw fm a.length)
    (hs : ∀ s, select [.val me, .val (.struct "ScoredPostsQuery" qf), .val (.list cs)] s = .ok (resultV a b) s) :
    P.run fm select [.val me, .val (.struct "ScoredPostsQuery" qf), .val (.list cs), .val (ctorV stage)] s =
      orPanic ((do let st ← P.before stage; P.after fm stage st cs.length a.length b.length).map
        fun _ => resultV a b) s := by
  have ht := fun s => stat_eq P fm stage a b s hc
  simp only [resultV, me, ctorV] at hs ht ⊢
  simp only [Probes.before, Probes.after, me, handle, ctorV]
  cases h1 : P.name [.ctor "Self" []] with
  | none => simp [Probes.run, Src.run, rust, call, h1]
  | some name =>
  cases h2 : P.typeName [.ctor "Self" []] with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2]
  | some ty =>
  cases h3 : P.begin [.ctor stage [], .str name, .str ty] with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2, h3]
  | some st =>
  cases h4 : P.finish [.ctor "ComponentStats" st, usz cs.length] with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2, h3, h4, handle, hs]
  | some _ =>
  cases h5 : P.current [] with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2, h3, h4, h5, handle, hs, unitV]
  | some sp =>
  cases h6 : P.record [.ctor "Span" sp, .str "selected_count", usz a.length] with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2, h3, h4, h5, h6, handle, hs, unitV]
  | some _ =>
  cases h7 : P.record [.ctor "Span" sp, .str "non_selected_count", usz b.length] with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2, h3, h4, h5, h6, h7, handle, hs, unitV]
  | some _ =>
  cases h8 : P.stats fm stage a.length with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2, h3, h4, h5, h6, h7, h8, handle, hs, unitV, ht]
  | some _ => simp [Probes.run, Src.run, rust, call, h1, h2, h3, h4, h5, h6, h7, h8, handle, hs, unitV, ht]

/-- If `select` panics, so does `run`. -/
theorem run_panic (P : Probes F) (fm : FloatModel F) (stage : String)
    (select : List (Arg F) → Env F → Res F (Val F)) (qf : List (String × Val F)) (cs : List (Val F)) (s : Env F)
    (hs : ∀ s, select [.val me, .val (.struct "ScoredPostsQuery" qf), .val (.list cs)] s = .panic) :
    P.run fm select [.val me, .val (.struct "ScoredPostsQuery" qf), .val (.list cs), .val (ctorV stage)] s =
      .panic := by
  simp only [me, ctorV] at hs ⊢
  cases h1 : P.name [.ctor "Self" []] with
  | none => simp [Probes.run, Src.run, rust, call, h1]
  | some name =>
  cases h2 : P.typeName [.ctor "Self" []] with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2]
  | some ty =>
  cases h3 : P.begin [.ctor stage [], .str name, .str ty] with
  | none => simp [Probes.run, Src.run, rust, call, h1, h2, h3]
  | some st => simp [Probes.run, Src.run, rust, call, h1, h2, h3, handle, hs]

end TopKProof
