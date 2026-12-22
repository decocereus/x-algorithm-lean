import HandlerProof.World

/-! `execute` and the traced run of the four other pipelines, from their text down to `execute_stages`. -/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

theorem received_bind {α β : Type} (p : Pipe) (q : Query X) (m : M (Event X K) Empty α) (f : α → M (Event X K) Empty β) :
    Servers.received p q (m >>= f) = Servers.received p q m >>= f := record_bind _ _ _

namespace Servers
variable (T : Servers X K)

/-- The pipelines that `T.stages` answers. The For You pipeline is in `T.S`. -/
def Other (p : Pipe) : Prop := pipeNamed p.name = some p

/-- What `p` does with the query that it receives. -/
def ask (p : Pipe) (q : Query X) : M (Event X K) Empty (Found X) := received p q (T.stages p q)

/-- `execute_traced`. -/
def traced (p : Pipe) (q : Query X) : M (Event X K) Empty (Found X × Option X) := do
  let r ← T.ask p q
  let s ← observed Services.summaryCall _root_.id T.base.summary
  return (r, s.map T.base.finishTrace)

def tracedV (r : Found X × Option X) : V X := .tup [foundV r.1, traceV r.2]

/-- `execute`: the same without the trace. -/
def executed (p : Pipe) (q : Query X) : M (Event X K) Empty (Found X) := T.traced p q >>= fun r => pure r.1

/-- What the evaluator asks about the name of one of these pipelines. -/
structure Named (N : String) (p : Pipe) : Prop where
  pipe : pipeNamed N = some p
  gizmoduck : (N = "GizmoduckClient") = False
  revived : (N = "ResurrectionDateClient") = False
  jetfuel : (N = "JetfuelClient") = False
  other : (N = "ForYouCandidatePipeline") = False
  other' : (N == "ForYouCandidatePipeline") = false

theorem Other.named {p : Pipe} (o : Other p) : Named p.name p := by
  cases p <;> first | (cases o; done) | exact ⟨rfl, by simp [Pipe.name], by simp [Pipe.name], by simp [Pipe.name], by simp [Pipe.name], by decide⟩

variable (d : V X) {p : Pipe} (o : Other p)
include o

theorem stages_reach (n : Nat) (q : Query X) : T.reach (n + 1) ⟨.obj p.name, "execute_stages", [queryV q]⟩ = gives foundV (T.ask p q) := by
  refine T.reach_outside n _ _ ?_ ?_
  · simp (decide := true) [text]
  · simp only [Servers.outside, show pipeNamed p.name = some p from o, Option.bind_some, ite_true, asQuery_enc, Option.map_some, ask]

theorem instrumented_source (n : Nat) (q : Query X) :
    run (T.world d (n + 1)) ServerProof.Src.executeInstrumented [.obj p.name, queryV q] = gives foundV (T.ask p q) := by
  have s := T.stages_reach o n q
  have N := o.named
  generalize p.name = name at s N ⊢
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at s ⊢
  runs [ServerProof.Src.executeInstrumented, worldOf, pureCall, future, N.pipe, N.gizmoduck, N.revived, N.jetfuel, N.other, N.other', Services.remote, show T.reach (n + 1) _ = _ from s, gives]

theorem scope_source (n : Nat) (q : Query X) :
    run (T.world d (n + 2)) ServerProof.Src.scope [.handle "name", .handle "type_name_of_val", .fut (.obj p.name) "execute_instrumented" [queryV q] []] =
      gives tracedV (T.traced p q) := by
  have summary : T.reach (n + 2) Services.summaryCall = _ :=
    (T.reach_base (n + 1) Services.summaryCall rfl rfl).trans (T.S.reach_outside (n + 1) _ _ _ rfl)
  have call : ∀ t, text (.obj p.name) "execute_instrumented" = some t → T.reach (n + 2) ⟨.obj p.name, "execute_instrumented", [queryV q]⟩ =
      run (T.world (protoV {}) (n + 1)) t [.obj p.name, queryV q] := fun t h => T.reach_text (n + 1) _ _ _ t h
  have call := (call ServerProof.Src.executeInstrumented (by simp (decide := true) [text, show pipeNamed p.name = some p from o])).trans
    (T.instrumented_source (protoV {}) o n q)
  have N := o.named
  generalize p.name = name at call N ⊢
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call ⊢
  runs [ServerProof.Src.scope, worldOf, pureCall, future, N.pipe, N.gizmoduck, N.revived, N.jetfuel, N.other, N.other', Services.pureCall, Services.remote, show T.reach (n + 2) _ = _ from call, gives,
      show T.reach (n + 2) _ = _ from summary, Services.outside, traced]
  refine step_congr rfl fun r => observed_congr fun t => ?_
  cases t <;> runs [id_eq, worldOf, pureCall, future, Services.pureCall, tracedV, traceV]

theorem traced_source (n : Nat) (q : Query X) :
    run (T.world d (n + 3)) ServerProof.Src.executeTraced [.obj p.name, queryV q] = gives tracedV (T.traced p q) := by
  have call := (T.reach_text (n + 2) .unit "pipeline_summary::scope" [.handle "name", .handle "type_name_of_val",
    .fut (.obj p.name) "execute_instrumented" [queryV q] []] ServerProof.Src.scope rfl).trans (T.scope_source (protoV {}) o n q)
  have N := o.named
  generalize p.name = name at call N ⊢
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call ⊢
  runs [ServerProof.Src.executeTraced, worldOf, pureCall, future, N.pipe, N.gizmoduck, N.revived, N.jetfuel, N.other, N.other', Services.pureCall, Services.remote,
      show T.reach (n + 3) _ = _ from call, gives]

theorem execute_source (n : Nat) (q : Query X) :
    run (T.world d (n + 4)) Src.execute [.obj p.name, queryV q] = gives foundV (T.executed p q) := by
  have call := (T.reach_text (n + 3) (.obj p.name) "execute_traced" [queryV q] ServerProof.Src.executeTraced
    (by simp (decide := true) [text, show pipeNamed p.name = some p from o])).trans (T.traced_source (protoV {}) o n q)
  have N := o.named
  generalize p.name = name at call N ⊢
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call ⊢
  runs [Src.execute, worldOf, pureCall, future, N.pipe, N.gizmoduck, N.revived, N.jetfuel, N.other, N.other', Services.pureCall, Services.remote, show T.reach (n + 4) _ = _ from call, gives,
      executed, tracedV]

/-- Awaited from another text. -/
theorem traced_reach (n : Nat) (q : Query X) : T.reach (n + 4) ⟨.obj p.name, "execute_traced", [queryV q]⟩ = gives tracedV (T.traced p q) :=
  (T.reach_text (n + 3) (.obj p.name) "execute_traced" [queryV q] ServerProof.Src.executeTraced
    (by simp (decide := true) [text, show pipeNamed p.name = some p from o])).trans (T.traced_source (protoV {}) o n q)

theorem execute_reach (n : Nat) (q : Query X) : T.reach (n + 5) ⟨.obj p.name, "execute", [queryV q]⟩ = gives foundV (T.executed p q) :=
  (T.reach_text (n + 4) (.obj p.name) "execute" [queryV q] Src.execute
    (by simp (decide := true) [text, show pipeNamed p.name = some p from o])).trans (T.execute_source (protoV {}) o n q)

end Servers
end HandlerProof
