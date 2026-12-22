import FollowingProof.Body
import FollowingProof.Hydrate
import HandlerProof.Methods
import PathProof.Source

/-!
From `Source::run`, which the runner of Following calls, down to `execute_stages` of the reverse chronological pipeline.

`Source::run`, `execute`, `execute_traced`, `execute_instrumented` and `scope` run in `ServerProof.eval`. `source` runs in the
evaluator of this folder. Each reaches the next by a call.
-/
namespace FollowingProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

abbrev chronName : String := "ReverseChronPostsPipeline"

/-- **The call site.** Here the reverse chronological pipeline receives the query `q`. -/
abbrev chronCall (q : Query X) : Call X := ⟨.obj chronName, "execute_stages", [queryV q]⟩

/-- What surrounds the source. -/
structure Around (X K : Type) where
  /-- Clocks, services and the trace. Only the trace is used here. -/
  base : Services X K
  facts : Facts X
  /-- `execute_stages` of `ReverseChronPostsPipeline`. -/
  chron : Query X → M (Event X K) Empty (Chron X)
  /-- The text of `source`. It is `Src.source`, except in the negative controls. -/
  source : Rs := Src.source
  post : Rs := Src.toScoredPost

namespace Around
variable (A : Around X K)

def pureCall (who : V X) (m : String) (as : List (V X)) : Option (V X) :=
  match who, as with
  | .obj n, as => if n = chronName then
      (if m = "execute" ∨ m = "execute_traced" ∨ m = "execute_instrumented" ∨ m = "execute_stages" then some (.fut who m as [])
        else if m = "name" then some (.handle m) else none)
    else A.base.pureCall who m as
  | .struct n _, as => if n = "ReverseChronPostsSource" then
      (if m = "source" then some (.fut who m as []) else if m = "name" then some (.handle m) else none)
    else A.base.pureCall who m as
  | .unit, [_, _, _] => if m = "ComponentStats::begin" ∨ m = "tracing::error!" then some (.handle m) else A.base.pureCall who m as
  | .tup [a, _], [] => if m = "0" then some a else A.base.pureCall who m as
  | _, _ => A.base.pureCall who m as

/-- The parsed function that a call reaches. -/
def text (who : V X) (m : String) : Option Rs :=
  match who with
  | .obj n => if n = chronName then
      (if m = "execute" then some HandlerProof.Src.execute
        else if m = "execute_traced" then some ServerProof.Src.executeTraced
        else if m = "execute_instrumented" then some ServerProof.Src.executeInstrumented else none) else none
  | .unit => if m = "pipeline_summary::scope" then some ServerProof.Src.scope else none
  | _ => none

/-- The world whose calls `f` answers. -/
def worldOf (f : Call X → M (Event X K) Empty (V X × List (V X))) : World X (Event X K) :=
  ⟨f, A.base.remote, A.pureCall, A.base.mutating, Services.default, Services.const⟩

/-- `n` bounds how deep parsed functions call each other. -/
def reach : Nat → Call X → M (Event X K) Empty (V X × List (V X))
  | 0, _ => stuck
  | n+1, c => match text c.who c.name with
    | some t => run (A.worldOf (reach n)) t (Services.withSelf c.who c.args)
    | none => match c.who, c.args with
      | .obj m, [q] => if m = chronName ∧ c.name = "execute_stages" then
          (match asQuery q with | some q => gives resultV (record (.call (chronCall q)) (A.chron q)) | none => stuck) else stuck
      | .struct m _, [_] => if m = "ReverseChronPostsSource" ∧ c.name = "source" then
          gives id (runText A.facts A.post (fun c => reach n c >>= fun r => pure r.1) A.source (c.who :: c.args)) else stuck
      | _, _ => A.base.outside c

abbrev world (n : Nat) : World X (Event X K) := A.worldOf (A.reach n)

/-! ## `execute` -/

/-- The inner pipeline: it receives `q` and runs. Then the trace of the run is taken and dropped. -/
def ran (q : Query X) : M (Event X K) Empty (Chron X) :=
  record (.call (chronCall q)) (A.chron q) >>= fun r => observed Services.summaryCall _root_.id A.base.summary >>= fun _ => pure r

def traced (q : Query X) : M (Event X K) Empty (Chron X × Option X) :=
  record (.call (chronCall q)) (A.chron q) >>= fun r => observed Services.summaryCall _root_.id A.base.summary >>= fun s =>
    pure (r, s.map A.base.finishTrace)

def tracedV (r : Chron X × Option X) : V X := .tup [resultV r.1, traceV r.2]

theorem instrumented_text (n : Nat) (q : Query X) : run (A.world (n + 1)) ServerProof.Src.executeInstrumented [.obj chronName, queryV q] =
    gives resultV (record (.call (chronCall q)) (A.chron q)) := by
  have stages : A.reach (n + 1) (chronCall q) = gives resultV (record (.call (chronCall q)) (A.chron q)) := by
    simp (decide := true) only [reach, text, ite_true, ite_false, asQuery_enc]
  obtain ⟨fs, h⟩ := opened q
  unfold chronCall at stages ⊢
  rw [h.eq] at stages ⊢
  runs [ServerProof.Src.executeInstrumented, worldOf, pureCall, Services.remote, show A.reach (n + 1) _ = _ from stages, gives]

theorem scope_text (n : Nat) (q : Query X) :
    run (A.world (n + 2)) ServerProof.Src.scope [.handle "name", .handle "type_name_of_val", .fut (.obj chronName) "execute_instrumented" [queryV q] []] =
      gives tracedV (A.traced q) := by
  have call : A.reach (n + 2) ⟨.obj chronName, "execute_instrumented", [queryV q]⟩ = _ := A.instrumented_text n q
  have summary : A.reach (n + 2) Services.summaryCall = A.base.outside Services.summaryCall := rfl
  unfold traced
  obtain ⟨fs, h⟩ := opened q
  unfold chronCall at call ⊢
  rw [h.eq] at call ⊢
  runs [ServerProof.Src.scope, worldOf, pureCall, Services.pureCall, Services.remote, show A.reach (n + 2) _ = _ from call, gives,
    show A.reach (n + 2) _ = _ from summary, Services.outside]
  refine step_congr rfl fun r => observed_congr fun t => ?_
  cases t <;> runs [id_eq, worldOf, pureCall, Services.pureCall, tracedV, traceV]

theorem traced_text (n : Nat) (q : Query X) : run (A.world (n + 3)) ServerProof.Src.executeTraced [.obj chronName, queryV q] = gives tracedV (A.traced q) := by
  have call : A.reach (n + 3) ⟨.unit, "pipeline_summary::scope", [.handle "name", .handle "type_name_of_val",
    .fut (.obj chronName) "execute_instrumented" [queryV q] []]⟩ = _ := A.scope_text n q
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call ⊢
  runs [ServerProof.Src.executeTraced, worldOf, pureCall, Services.pureCall, Services.remote, show A.reach (n + 3) _ = _ from call, gives]

theorem execute_text (n : Nat) (q : Query X) : run (A.world (n + 4)) HandlerProof.Src.execute [.obj chronName, queryV q] = gives resultV (A.ran q) := by
  have call : A.reach (n + 4) ⟨.obj chronName, "execute_traced", [queryV q]⟩ = _ := A.traced_text n q
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call ⊢
  runs [HandlerProof.Src.execute, worldOf, pureCall, Services.pureCall, Services.remote, show A.reach (n + 4) _ = _ from call, gives, ran, traced, tracedV]

/-! ## `Source::run` -/

/-- What the source does on `q`: the inner pipeline on the same query, then the write to the cell `a`, then the items. -/
def answers (a : Nat) (q : Query X) : M (Event X K) Empty (List (FeedItem X)) :=
  A.ran q >>= fun r => record (.call (setCall a (metaV (pageOf r)))) (pure (r.selected.map (itemOf A.facts)))

/-- **What the runner of Following gets from the source**, from the exact text of `Source::run`, `source` and all that they call down to
`execute_stages`. It is never an `Err`. -/
theorem run_text (as_published : A.source = Src.source ∧ A.post = Src.toScoredPost) (n : Nat) {q : Query X} {a : Nat} (cell : CellAt q a) :
    run (A.world (n + 6)) PathProof.Src.sourceRun [self, queryV q, .tag "PipelineStage::Source"] = gives (fun is => .ok (itemsV is)) (A.answers a q) := by
  have inner : (A.reach (n + 5) (executeCall q) >>= fun r => pure r.1) = A.ran q >>= fun r => pure (resultV r) := by
    show (run (A.world (n + 4)) HandlerProof.Src.execute [.obj chronName, queryV q] >>= _) = _
    rw [execute_text, gives, bind_assoc]
    simp only [pure_bind]
  have call : A.reach (n + 6) ⟨self, "source", [queryV q]⟩ = gives (fun is => .ok (itemsV is)) (A.answers a q) := by
    show gives _ (runText A.facts A.post (fun c => A.reach (n + 5) c >>= fun r => pure r.1) A.source [self, queryV q]) = _
    rw [as_published.1, as_published.2, source_text A.facts cell inner]
    simp only [gives, answers, bind_assoc, ← record_bind, pure_bind, _root_.id]
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call ⊢
  unfold self at call ⊢
  runs [PathProof.Src.sourceRun, worldOf, pureCall, Services.pureCall, Services.remote, show A.reach (n + 6) _ = _ from call, gives]

end Around
end FollowingProof
