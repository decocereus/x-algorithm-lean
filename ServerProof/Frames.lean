import ServerProof.Build

/-!
The functions that `get_for_you_feed` calls, run from their text: the pipeline with its trace, the conditions for the
two kinds of frames, and the trace frame.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-- `Option<PipelineTrace>`. -/
def traceV : Option X → V X
  | .some x => .some (.ext x)
  | .none => .none

/-- `Option<pb::Frame>`. -/
def frameV? : Option Entry.Frame → V X
  | .some f => .some (frameV f)
  | .none => .none

/-- The query as a struct whose fields are only looked up. -/
structure Opened (q : Query X) (fs : List (String × V X)) : Prop where
  eq : queryV q = .struct "ScoredPostsQuery" fs
  read : asQuery (.struct "ScoredPostsQuery" fs) = .some q
  polling : lookup "is_polling" fs = .some (.bool q.isPolling)
  context : lookup "request_context" fs = .some (.str q.requestContext)
  type : lookup "request_type" fs = .some (.tag (typeTag q.requestType))
  hood : lookup "is_under_the_hood_request" fs = .some (.bool q.isUnderTheHoodRequest)
  user : lookup "user_id" fs = .some (.nat q.userId)
  params : lookup "params" fs = .some (.ext q.params.x)
  setting : lookup "under_the_hood_setting_enabled" fs = .some (.bool q.underTheHoodSettingEnabled)
  limited : lookup "under_the_hood_trace_limited" fs = .some (.bool q.underTheHoodTraceLimited)

theorem opened (q : Query X) : ∃ fs, Opened q fs :=
  ⟨q.fields, by computes, asQuery_enc q, by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes⟩

namespace Services
variable (S : Services X K)

abbrev pipeline : V X := .obj "ForYouCandidatePipeline"
abbrev summaryCall : Call X := ⟨.tag "ACTIVE", "with", [.clos (.cons (.var "summary") .nil)
  (.mcall (.mcall (.var "summary") "borrow_mut" .nil .nil) "take" .nil .nil)]⟩

/-- `execute_traced`: the stages, and then the trace that they left. -/
def traced (q : Query X) : M (Event X K) Empty (Answer X × Option X) := do
  let r ← S.stages q
  let s ← observed summaryCall _root_.id S.summary
  return (r, s.map S.finishTrace)

def tracedV (r : Answer X × Option X) : V X := .tup [answerV r.1, traceV r.2]

theorem instrumented_source (n : Nat) (q : Query X) :
    run (S.world (n + 1)) Src.executeInstrumented [pipeline, queryV q] = gives answerV (S.stages q) := by
  obtain ⟨fs, h⟩ := opened q
  runs [Src.executeInstrumented, pipeline, h.eq, h.read, remote, S.reach_outside, program, outside, gives]

theorem scope_source (n : Nat) (q : Query X) :
    run (S.world (n + 2)) Src.scope [.handle "name", .handle "type_name_of_val", .fut pipeline "execute_instrumented" [queryV q] []] = gives tracedV (S.traced q) := by
  obtain ⟨fs, h⟩ := opened q
  have call := (S.reach_text (n + 1) pipeline "execute_instrumented" [queryV q] Src.executeInstrumented rfl).trans
    (S.instrumented_source n q)
  rw [h.eq] at call ⊢
  have summary := S.reach_outside (n + 1) (.tag "ACTIVE") "with" [.clos (.cons (.var "summary") .nil)
    (.mcall (.mcall (.var "summary") "borrow_mut" .nil .nil) "take" .nil .nil)] rfl
  runs [Src.scope, pipeline, pureCall, remote, show S.reach (n + 2) _ = _ from call, gives, show S.reach (n + 2) _ = _ from summary, outside, traced]
  refine step_congr rfl fun r => observed_congr fun t => ?_
  cases t <;> runs [id_eq, pureCall, tracedV, traceV]

theorem traced_source (n : Nat) (q : Query X) :
    run (S.world (n + 3)) Src.executeTraced [pipeline, queryV q] = gives tracedV (S.traced q) := by
  obtain ⟨fs, h⟩ := opened q
  have call := (S.reach_text (n + 2) .unit "pipeline_summary::scope" [.handle "name", .handle "type_name_of_val",
    .fut pipeline "execute_instrumented" [queryV q] []] Src.scope rfl).trans (S.scope_source n q)
  rw [h.eq] at call ⊢
  runs [Src.executeTraced, pipeline, pureCall, remote, show S.reach (n + 3) _ = _ from call, gives]

/-! ## Conditions -/

/-- `is_viewer_visible_request`. -/
def visible (q : Query X) : Bool := !q.isPolling && S.context q.requestContext != .backgroundFetch

theorem context_tag (c : Entry.Context) :
    (!(contextTag c == "RequestContext::BackgroundFetch")) = (c != .backgroundFetch) := by cases c <;> decide

theorem type_tag (t : Entry.RequestType) : (typeTag t == "RequestType::ForYou") = (t == .forYou) := by cases t <;> decide

theorem visible_source (n : Nat) (q : Query X) :
    run (S.world n) Src.isViewerVisible [queryV q] = pure (.bool (S.visible q), []) := by
  obtain ⟨fs, h⟩ := opened q
  runs [Src.isViewerVisible, h.eq, h.polling, h.context, pureCall, and_pure, context_tag, visible]

abbrev switches (q : Query X) : Entry.Switches := (S.flags q.params.x).flags

/-- `heads_card::eligible`. -/
def eligible (q : Query X) : Bool :=
  q.requestType == .forYou && !q.isUnderTheHoodRequest && q.userId != 0 && (S.switches q).underTheHood &&
    (S.switches q).underTheHoodFrame && (S.switches q).postHeadsCard && (S.switches q).ranking

theorem eligible_source (n : Nat) (q : Query X) :
    run (S.world n) Src.eligible [queryV q] = pure (.bool (S.eligible q), []) := by
  obtain ⟨fs, h⟩ := opened q
  runs [Src.eligible, h.eq, h.type, h.hood, h.user, h.params, pureCall, Flags.get, and_pure, type_tag, eligible]
  rfl

/-- `heads_card::shows`. -/
def showsCards (q : Query X) : Bool :=
  S.eligible q && (!(S.switches q).underTheHoodSetting || q.underTheHoodSettingEnabled)

theorem shows_source (n : Nat) (q : Query X) :
    run (S.world (n + 1)) Src.shows [queryV q] = pure (.bool (S.showsCards q), []) := by
  have call := (S.reach_text n .unit "eligible" [queryV q] Src.eligible rfl).trans (S.eligible_source n q)
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call ⊢
  runs [Src.shows, h.setting, h.params, pureCall, Flags.get, and_pure, or_pure, call, showsCards]

/-! ## The frames -/

theorem card_frame_source (n : Nat) (payload : String) (occurrence : Nat) :
    run (S.world n) Src.cardFrame [.str payload, .nat occurrence] =
      pure (frameV (Entry.cardFrame Entry.headsRoute payload occurrence), []) := by
  runs [Src.cardFrame, card_route, pureCall]
  rfl

abbrev jetfuelCall (route body : String) (q : Query X) : Call X :=
  ⟨.obj "JetfuelClient", "post_frame", [.str route, .str body, .con "view" (queryV q)]⟩

/-- `trace_frame`. Nothing limits how long it waits. -/
def fetchTrace (q : Query X) (x : X) : M (Event X K) Empty (Option Entry.Frame) :=
  observed (jetfuelCall Entry.traceRoute (S.traceBody x) q) _root_.id (S.jetfuel Entry.traceRoute (S.traceBody x) q) >>= fun
    | .returns _ _ r => pure ((r.getD none).map fun payload => Entry.cardFrame Entry.traceRoute payload 0)
    | .panics _ _ => panic
    | .hangs => never

theorem trace_frame_source (n : Nat) (q : Query X) (x : X) :
    run (S.world n) Src.traceFrame [.obj "JetfuelClient", queryV q, .ext x] = gives frameV? (S.fetchTrace q x) := by
  obtain ⟨fs, h⟩ := opened q
  runs [Src.traceFrame, trace_route, pureCall, remote, h.eq, h.read, gives, fetchTrace, jetfuelCall]
  refine observed_congr fun r => ?_
  rcases r with ⟨ms, late, _ | _ | payload⟩ | _ | _ <;> runs [Remote.map, replyV, pureCall] <;> rfl

end Services
end ServerProof
