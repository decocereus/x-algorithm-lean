import ServerProof.Example
import RunnerComposition

/-!
From a gRPC request to the response of For You, for the exact Rust text of `home-mixer/server.rs` and
`home-mixer/for_you_server.rs`.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-! ## 1. The pipeline is the parsed runner -/

open StageProof StageRunner RunnerProof RunnerComposition in
section

abbrev Part' (X : Type) := StageRunner.Part (Query X) (FeedItem X)
abbrev Pipe (X : Type) := Delivery.Pipeline (Query X) (FeedItem X)

/-- The response of `Delivery` as the server reads it. -/
def answerOf (r : Delivery.Result (Query X) (FeedItem X)) : Answer X := ⟨r.retrieved, r.filtered, r.selected, r.query⟩

theorem runner_gives {Q C K α : Type} (f : α → StageProof.Val Q C K) (m : StageProof.M Q C K α) (h : Trace Q C K) :
    StageProof.gives f m h = match m h with
      | .ok a t => .ok (f a, []) t
      | .panic t => .panic t
      | .never t => .never t
      | .stuck => .stuck := by
  show StageProof.M.bind m _ h = _
  simp only [StageProof.M.bind]
  cases m h with
  | ok a t => show StageProof.Out.ok (f a, []) (t ++ []) = _; rw [List.append_nil]
  | _ => rfl

/-- **The seam.** `onRunner` gives the answer that the parsed `execute_stages` makes, with its calls. -/
theorem on_runner_source (L : History X K → Leaves (Query X) (FeedItem X) K) (F : History X K → Fetches (Query X) (FeedItem X) K)
    (H : History X K → Crew (Query X) (FeedItem X) K) (q : Query X) (h : History X K) (sorts : (H h).Sorts) :
    onRunner L F H q h = match (((L h).sourced (F h)).hydrated (H h)).stages.execute q [] with
      | .ok r t => .ok (answerOf r) (t.map .stage)
      | .panic t => .panic (t.map .stage)
      | .never t => .never (t.map .stage)
      | .stuck => .stuck := by
  rw [onRunner, composed_source _ _ _ sorts, runner_gives]
  cases (((L h).sourced (F h)).hydrated (H h)).stages.execute q [] <;> rfl

/-- The server runs the parsed runner, and its components do what `pipe` says. `pipe h` is the pipeline of a request
with history `h`: its sources, hydrators and scorers hold the answers of all services for this request. Any component
may panic or never return. -/
structure OnText (S : Services X (Part' X)) (pipe : History X (Part' X) → Pipe X) where
  leaves : History X (Part' X) → Leaves (Query X) (FeedItem X) (Part' X)
  fetches : History X (Part' X) → Fetches (Query X) (FeedItem X) (Part' X)
  crew : History X (Part' X) → Crew (Query X) (FeedItem X) (Part' X)
  team : History X (Part' X) → Team (Query X) (FeedItem X)
  stages : S.stages = onRunner leaves fetches crew
  outer : ∀ h, ModelsOuter Gives (leaves h) (pipe h)
  sources : ∀ h, GivesSources (fetches h) (pipe h).sources
  sorts : ∀ h, (crew h).Sorts
  staff : ∀ h, Staffed (team h) (pipe h)
  steady : ∀ h k, (crew h).team k = team h

variable {S : Services X (Part' X)} {pipe : History X (Part' X) → Pipe X} (O : OnText S pipe)

/-- The hydrators whose tasks were cancelled in a request, among those that `hydrate` spawned. -/
def OnText.Lost (h : History X (Part' X)) (q : Query X) (lost : Nat → Bool) : Prop :=
  ∃ k, ∀ i, lost i = true ↔ Cancelled ((O.crew h).sched k) (O.team h) ((pipe h).query q) i

/-- **The answer of the pipeline.** It is that of `Delivery.Pipeline.execute`, without the hydrators whose tasks were
cancelled. The side effects got the same response. -/
theorem OnText.answer {q : Query X} {h t : History X (Part' X)} {r : Answer X} (done : S.stages q h = .ok r t) :
    ∃ lost, O.Lost h q lost ∧ r = answerOf ((without (pipe h) lost).execute q) ∧
      ∃ before inner, t = (before ++ dispatched ((without (pipe h) lost).execute q) :: inner).map .stage := by
  rw [O.stages, on_runner_source _ _ _ _ _ (O.sorts h)] at done
  cases e : (((O.leaves h).sourced (O.fetches h)).hydrated (O.crew h)).stages.execute q [] with
  | ok r' t' =>
    rw [e] at done
    injection done with a b
    have ran : StageProof.run (composed (O.leaves h) (O.fetches h) (O.crew h)) StageProof.Src.executeStages [.self, .query q] [] =
        .ok (ResponseV r', []) t' := by
      rw [composed_source _ _ _ (O.sorts h), runner_gives, e]
    obtain ⟨lost, k, spec, v, before, inner, tr⟩ := composed_finished (O.outer h) (O.sources h) (O.sorts h) (O.staff h) (O.steady h) q ran
    refine ⟨lost, ⟨k, spec⟩, ?_, before, inner, by rw [← b, tr]⟩
    rw [← a]
    simp only [ResponseV] at v
    injection v with _ v
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at v
    obtain ⟨v1, v2, v3, v4⟩ := v
    injection v1 with v1
    injection v2 with v2
    injection v3 with v3
    injection v4 with v4
    injection v4 with v4
    simp only [answerOf, v1, v2, v3, v4]
  | _ => rw [e] at done; cases done

/-! ## 2. From the request to the response -/

/-- **`f` is the feed for the query `q`**, asked after the history `h`, with the calls `t`. For the two test users it is
empty and nothing is called. For all others the runner answered, side effects were dispatched for this answer, and `f`
is made of its selected items. -/
def OnText.Delivers (q : Query X) (h t : History X (Part' X)) (f : Feed X) : Prop :=
  (q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩ ∧ t = []) ∨
  (q.userId ∉ Entry.testUsers ∧ ∃ lost, O.Lost h q lost ∧
    let r := (without (pipe h) lost).execute q
    ∃ before inner after,
      let ran := (before ++ dispatched r :: inner).map .stage
      t = ran ++ .call Services.summaryCall :: after ∧
      S.Blended (answerOf r) ((S.summary (h ++ ran ++ [.call Services.summaryCall])).map S.finishTrace) f)

theorem OnText.delivers {q : Query X} {h t : History X (Part' X)} {f : Feed X} (done : S.feed q h = .ok f t) :
    O.Delivers q h t f := by
  rcases S.feed_blended q done with a | ⟨m, r, t1, t2, ran, e, b⟩
  · exact .inl a
  · obtain ⟨lost, l, rfl, before, inner, rfl⟩ := O.answer ran
    exact .inr ⟨m, lost, l, before, inner, t2, e, b⟩

/-- **A request that comes back with a feed.** `build` admitted it with the query `q`, the method changed that to
`adapt p q`, and `f` is the feed for this query. -/
def OnText.Follows (p : Option Entry.ProtoQuery) (os : List (String × String)) (adapt : Entry.ProtoQuery → Query X → Query X)
    (h t : History X (Part' X)) (p' : Entry.ProtoQuery) (q : Query X) (f : Feed X) : Prop :=
  p = some p' ∧ ∃ t0 t1, S.Admitted p' os .forYou h q t0 ∧ O.Delivers (adapt p' q) (h ++ t0) t1 f ∧ t = t0 ++ t1

variable {n : Nat} {m : X} {p : Option Entry.ProtoQuery} {h t : History X (Part' X)} {v : V X} {outs : List (V X)}

/-- **end-to-end-1 for `get_for_you_feed`.** The text of the gRPC method, on any request. If it comes back, then it
either refused the request, or its message is the feed of the pipeline for the query that `build` made. -/
theorem OnText.for_you (done : run (S.world (n + 5)) Src.forYouHandler [S.server, requestV m p none] h = .ok (v, outs) t) :
    (∃ e, v = .err (statusV e) ∧ Refused p e t) ∨
    ∃ p' q f, v = .ok (respondV (S.traceHeader (S.traceInfo m)) (feedMessage f)) ∧ O.Follows p [] (fun _ q => q) h t p' q f := by
  rw [Services.serve_source] at done
  obtain ⟨r, t1, t2, ran, e, rfl⟩ := ok_bind.mp done
  obtain ⟨pair, rfl⟩ := ok_pure.mp e
  injection pair with e1 e2
  rw [List.append_nil]
  obtain ⟨a, t3, t4, admitted, rest, rfl⟩ := ok_bind.mp ran
  rcases admitted_cases admitted with ⟨err, rfl, refused⟩ | ⟨p', q, rfl, rfl, ok⟩
  · obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
    exact .inl ⟨err, e1.symm, by simpa using refused⟩
  · obtain ⟨f, t5, t6, fed, last, rfl⟩ := ok_bind.mp rest
    obtain ⟨rfl, rfl⟩ := ok_pure.mp last
    exact .inr ⟨p', q, f, e1.symm, rfl, t3, t5, ok, O.delivers fed, by rw [List.append_nil]⟩

/-- **`get_debug_for_you_feed`.** The overrides of the request reach the switches, and the query asks for the scores. -/
theorem OnText.for_you_debug {os : List (String × String)}
    (done : run (S.world (n + 5)) Src.debugForYouHandler [S.server, requestV m p (some os)] h = .ok (v, outs) t) :
    (∃ e, v = .err (statusV e) ∧ Refused p e t) ∨
    ∃ p' q f, v = .ok (respondV (S.traceHeader (S.forceSample (S.traceInfo m))) (feedMessage f)) ∧
      O.Follows p os (fun _ q => { q with returnBackboneScores := true }) h t p' q f := by
  rw [Services.serve_debug_source] at done
  obtain ⟨r, t1, t2, ran, e, rfl⟩ := ok_bind.mp done
  obtain ⟨pair, rfl⟩ := ok_pure.mp e
  injection pair with e1 e2
  rw [List.append_nil]
  obtain ⟨a, t3, t4, admitted, rest, rfl⟩ := ok_bind.mp ran
  rcases admitted_cases admitted with ⟨err, rfl, refused⟩ | ⟨p', q, rfl, rfl, ok⟩
  · obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
    exact .inl ⟨err, e1.symm, by simpa using refused⟩
  · obtain ⟨f, t5, t6, fed, last, rfl⟩ := ok_bind.mp rest
    obtain ⟨rfl, rfl⟩ := ok_pure.mp last
    exact .inr ⟨p', q, f, e1.symm, rfl, t3, t5, ok, O.delivers fed, by rw [List.append_nil]⟩

/-- What the URT methods make of a feed `f` for the query `q`: the timeline from an unpublished function, serialized. -/
def Rendered (S : Services X K) (header : X) (q : Query X) (f : Feed X) (h : History X K) (v : V X) : Prop :=
  let as := S.timelineArgs q f
  match S.serialize (S.timeline as (h ++ [.call (Services.timelineCall as)])) with
  | some b => v = .ok (respondV header (urtMessage b))
  | none => v = .err (statusV .internal)

theorem OnText.urt_parts {q : Query X} {h t : History X (Part' X)} {r : Except Entry.Status X} (header : X)
    (done : S.feedUrt q h = .ok r t) : ∃ f t1, O.Delivers q h t1 f ∧
      t = t1 ++ [.call (Services.timelineCall (S.timelineArgs q f))] ∧ Rendered S header q f (h ++ t1) (replyOf header urtMessage r) := by
  obtain ⟨f, t1, t2, fed, rest, rfl⟩ := ok_bind.mp done
  obtain ⟨a, t3, t4, line, rest, rfl⟩ := ok_bind.mp rest
  obtain ⟨rfl, rfl⟩ := ok_observed.mp line
  obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
  refine ⟨f, t1, O.delivers fed, by simp, ?_⟩
  simp only [Rendered, id]
  split <;> rename_i e <;> simp only [e, replyOf]

/-- **`get_for_you_feed_urt`.** The query also takes the device IDs, the context and the cursor of the request. -/
theorem OnText.for_you_urt (done : run (S.world (n + 6)) Src.forYouUrtHandler [S.server, requestV m p none] h = .ok (v, outs) t) :
    (∃ e, v = .err (statusV e) ∧ Refused p e t) ∨
    ∃ p' q f t0, let adapt := S.adjustUrt (S.stratoOf m)
      O.Follows p [] adapt h t0 p' q f ∧ t = t0 ++ [.call (Services.timelineCall (S.timelineArgs (adapt p' q) f))] ∧
      Rendered S (S.traceHeader (S.traceInfo m)) (adapt p' q) f (h ++ t0) v := by
  rw [Services.serve_urt_source] at done
  obtain ⟨r, t1, t2, ran, e, rfl⟩ := ok_bind.mp done
  obtain ⟨pair, rfl⟩ := ok_pure.mp e
  injection pair with e1 e2
  rw [List.append_nil]
  obtain ⟨a, t3, t4, admitted, rest, rfl⟩ := ok_bind.mp ran
  rcases admitted_cases admitted with ⟨err, rfl, refused⟩ | ⟨p', q, rfl, rfl, ok⟩
  · obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
    exact .inl ⟨err, e1.symm, by simpa using refused⟩
  · obtain ⟨f, t5, fed, rfl, shown⟩ := O.urt_parts (S.traceHeader (S.traceInfo m)) rest
    refine .inr ⟨p', q, f, t3 ++ t5, ⟨rfl, t3, t5, ok, fed, rfl⟩, by rw [List.append_assoc]; rfl, ?_⟩
    rw [← e1, ← List.append_assoc]
    exact shown

/-- **`get_debug_for_you_feed_urt`.** -/
theorem OnText.for_you_urt_debug {os : List (String × String)}
    (done : run (S.world (n + 6)) Src.debugForYouUrtHandler [S.server, requestV m p (some os)] h = .ok (v, outs) t) :
    (∃ e, v = .err (statusV e) ∧ Refused p e t) ∨
    ∃ p' q f t0, let adapt := fun p' q => S.adjustUrt (S.stratoOf m) p' { q with returnBackboneScores := true }
      O.Follows p os adapt h t0 p' q f ∧ t = t0 ++ [.call (Services.timelineCall (S.timelineArgs (adapt p' q) f))] ∧
      Rendered S (S.traceHeader (S.forceSample (S.traceInfo m))) (adapt p' q) f (h ++ t0) v := by
  rw [Services.serve_urt_debug_source] at done
  obtain ⟨r, t1, t2, ran, e, rfl⟩ := ok_bind.mp done
  obtain ⟨pair, rfl⟩ := ok_pure.mp e
  injection pair with e1 e2
  rw [List.append_nil]
  obtain ⟨a, t3, t4, admitted, rest, rfl⟩ := ok_bind.mp ran
  rcases admitted_cases admitted with ⟨err, rfl, refused⟩ | ⟨p', q, rfl, rfl, ok⟩
  · obtain ⟨rfl, rfl⟩ := ok_pure.mp rest
    exact .inl ⟨err, e1.symm, by simpa using refused⟩
  · obtain ⟨f, t5, fed, rfl, shown⟩ := O.urt_parts (S.traceHeader (S.forceSample (S.traceInfo m))) rest
    refine .inr ⟨p', q, f, t3 ++ t5, ⟨rfl, t3, t5, ok, fed, rfl⟩, by rw [List.append_assoc]; rfl, ?_⟩
    rw [← e1, ← List.append_assoc]
    exact shown

/-! ## 3. The pipeline without lost tasks, and the handwritten model -/

/-- `ForYouCandidatePipeline` spawns no hydrator in the release, so it loses none. Then the pipeline answers exactly
what `Delivery.Pipeline.execute` says. -/
theorem OnText.exact (alone : ∀ h q, (O.team h).spawned q = false) {q : Query X} {h t : History X (Part' X)} {r : Answer X}
    (done : S.stages q h = .ok r t) : r = answerOf ((pipe h).execute q) := by
  obtain ⟨lost, ⟨k, spec⟩, e, -⟩ := O.answer done
  have : lost = fun _ => false := by
    funext i
    cases l : lost i
    · rfl
    · have := ((spec i).mp l).1
      rw [alone] at this
      cases this
  rw [e, this, without_none]

/-- A model pipeline `P` allows the runner if it allows what `Delivery` computes. With this, `Reading.for_you_model` and
the other three theorems of `Model.lean` carry every result about `Entry.Serves` over to the text. -/
theorem OnText.allows (R : Reading S) {P : Entry.Pipeline}
    (model : ∀ h q lost s, O.Lost h q lost → P (R.query q) (R.output (answerOf ((without (pipe h) lost).execute q)) s)) : R.Allows P := by
  intro q h r t done
  obtain ⟨lost, l, rfl, -⟩ := O.answer done
  exact model h q lost _ l

/-- The IDs of the posts in a list, in order. -/
def tweets (is : List (FeedItem X)) : List Nat := is.filterMap fun i => match i.item with | .post p => some p.tweetId | _ => none

theorem carded_tweets {xs ys : List (FeedItem X)} (c : Carded xs ys) : tweets ys = tweets xs := by
  induction c with
  | nil => rfl
  | same x _ ih => simp only [tweets, List.filterMap_cons] at ih ⊢; rw [ih]
  | on n p payload _ ih => simp only [tweets, List.filterMap_cons] at ih ⊢; rw [ih]
  | under n p payload occ _ ih => simp only [tweets, List.filterMap_cons] at ih ⊢; rw [ih]

theorem blended_tweets {S : Services X K} {r : Answer X} {s : Option X} {f : Feed X} (b : S.Blended r s f) : tweets f.items = tweets r.selected := by
  obtain ⟨frame, rest, e, c, -⟩ := b.items
  rw [e, ← carded_tweets c]
  cases frame <;> rfl

/-- **The posts of the response.** For everyone but the two test users, they are the posts that the pipeline selected,
all of them and in the same order. The pipeline is the model of `Delivery` for this request. -/
theorem OnText.posts (alone : ∀ h q, (O.team h).spawned q = false)
    (done : run (S.world (n + 5)) Src.forYouHandler [S.server, requestV m p none] h = .ok (v, outs) t) :
    (∃ e, v = .err (statusV e) ∧ Refused p e t) ∨
    ∃ p' q f h', p = some p' ∧ v = .ok (respondV (S.traceHeader (S.traceInfo m)) (feedMessage f)) ∧ S.Admitted p' [] .forYou h q h' ∧
      tweets f.items = if p'.viewerId ∈ Entry.testUsers then [] else tweets ((pipe (h ++ h')).execute q).selected := by
  rcases O.for_you done with a | ⟨p', q, f, e, rfl, t0, t1, a, d, -⟩
  · exact .inl a
  · refine .inr ⟨p', q, f, t0, rfl, e, a, ?_⟩
    have user : q.userId = p'.viewerId := by obtain ⟨-, v, r, -, -, rfl, -⟩ := a; rfl
    rw [← user]
    rcases d with ⟨m, rfl, -⟩ | ⟨m, lost, ⟨k, spec⟩, before, inner, after, -, b⟩
    · rw [ite_eq_left m]; rfl
    · rw [ite_eq_right m, blended_tweets b]
      have : lost = fun _ => false := by
        funext i
        cases l : lost i
        · rfl
        · have := ((spec i).mp l).1
          rw [alone] at this
          cases this
      rw [this, without_none]
      rfl

/-! ## 4. The assumptions can be met -/

/-- The hydrators of `p`, none of them spawned. `unstable` is the sort that would put the finished tasks in order. -/
def crewFor (p : Pipe X) (unstable : List (Nat × HydrationProof.Val (Query X) (FeedItem X)) →
    List (Nat × HydrationProof.Val (Query X) (FeedItem X))) : Crew (Query X) (FeedItem X) (Part' X) where
  team _ := teamOf p fun _ => false
  sched _ := { unstable }

/-- A server around any `Delivery` pipelines. The pipeline may change with the history. -/
def around (S : Services X (Part' X)) (pipe : History X (Part' X) → Pipe X) (unstable : List (Nat × HydrationProof.Val (Query X) (FeedItem X)) →
    List (Nat × HydrationProof.Val (Query X) (FeedItem X))) : Services X (Part' X) :=
  { S with stages := onRunner (fun h => ofPipeline (pipe h) []) (fun h => ofSources (pipe h).sources false) (fun h => crewFor (pipe h) unstable) }

/-- **`OnText` holds for every one of them.** -/
def around_text (S : Services X (Part' X)) (pipe : History X (Part' X) → Pipe X)
    {unstable : List (Nat × HydrationProof.Val (Query X) (FeedItem X)) → List (Nat × HydrationProof.Val (Query X) (FeedItem X))}
    (sorts : HydrationProof.SortsByKey unstable) : OnText (around S pipe unstable) pipe where
  leaves h := ofPipeline (pipe h) []
  fetches h := ofSources (pipe h).sources false
  crew h := crewFor (pipe h) unstable
  team h := teamOf (pipe h) fun _ => false
  stages := rfl
  outer _ := (ofPipeline_outer _ _).gives
  sources _ := (ofSources_models _ _).gives
  sorts _ _ := sorts
  staff _ := teamOf_staffed _ _
  steady _ _ := rfl

theorem around_runs (S : Services X (Part' X)) (pipe : History X (Part' X) → Pipe X)
    {unstable : List (Nat × HydrationProof.Val (Query X) (FeedItem X)) → List (Nat × HydrationProof.Val (Query X) (FeedItem X))}
    (sorts : HydrationProof.SortsByKey unstable) (q : Query X) (h : History X (Part' X)) :
    ∃ t, (around S pipe unstable).stages q h = .ok (answerOf ((pipe h).execute q)) t := by
  obtain ⟨before, e⟩ := composed_delivery (ofPipeline_outer (pipe h) []) (ofSources_models (pipe h).sources false) (H := crewFor (pipe h) unstable)
    (fun _ => sorts) (teamOf_staffed _ _) (fun _ => rfl) (teamOf_calm _ _) (fun _ _ => rfl) (fun _ => rfl) [] (.pure _) (fun _ _ => rfl) q []
  simp only [around, onRunner, e]
  exact ⟨_, rfl⟩

/-- **When `get_for_you_feed` answers with a feed.** The viewer is not 0, no profile client panics in time, the pipeline
answers, and Jetfuel is as in `Answers`. Everything else may fail or hang. -/
theorem responds {K : Type} (S : Services X K) (n : Nat) (m : X) (p : Entry.ProtoQuery) (h : History X K) (valid : p.viewerId ≠ 0)
    (viewer : ∀ h, (S.viewer p.viewerId h).within 200 ≠ none) (revived : ∀ h, (S.revived p.viewerId h).within 200 ≠ none)
    (pipeline : ∀ q h, ∃ r t, S.stages q h = .ok r t) (jetfuel : ∀ q, S.Answers q) :
    ∃ f t, run (S.world (n + 5)) Src.forYouHandler [S.server, requestV m (some p) none] h =
      .ok (.ok (respondV (S.traceHeader (S.traceInfo m)) (feedMessage f)), []) t := by
  have built : ∃ q t, S.built p [] .forYou h = .ok (.ok q) t := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (viewer (h ++ [.call (Services.viewerCall p.viewerId)]))
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (revived (h ++ [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)]))
    rw [Services.built_eq, ite_eq_right valid, show S.viewerReply p h = _ from hv, show S.revivedReply p h = _ from hr]
    exact ⟨_, _, rfl⟩
  obtain ⟨q, t, built⟩ := built
  obtain ⟨r, t1, ran⟩ := pipeline q (h ++ t)
  obtain ⟨f, t2, fed⟩ := S.feed_returns ran (jetfuel _)
  refine ⟨f, t ++ (t2 ++ []), ?_⟩
  have served : S.serve (some p) h = .ok (.ok f) (t ++ (t2 ++ [])) := by
    rw [Services.serve, Services.bind_ok (show S.admitted (some p) [] h = _ from built)]
    dsimp only
    rw [Services.bind_ok fed]
    rfl
  rw [Services.serve_source, gives, Services.bind_ok served]
  show Out.ok _ (_ ++ []) = _
  rw [List.append_nil]
  rfl

/-- **So `for_you` is not about nothing.** Any `Delivery` pipelines give a server with the parsed runner that responds. -/
theorem around_responds (S : Services X (Part' X)) (pipe : History X (Part' X) → Pipe X)
    {unstable : List (Nat × HydrationProof.Val (Query X) (FeedItem X)) → List (Nat × HydrationProof.Val (Query X) (FeedItem X))}
    (sorts : HydrationProof.SortsByKey unstable) (n : Nat) (m : X) (p : Entry.ProtoQuery) (h : History X (Part' X)) (valid : p.viewerId ≠ 0)
    (viewer : ∀ h, (S.viewer p.viewerId h).within 200 ≠ none) (revived : ∀ h, (S.revived p.viewerId h).within 200 ≠ none)
    (jetfuel : ∀ q, S.Answers q) :
    ∃ f t, run ((around S pipe unstable).world (n + 5)) Src.forYouHandler [(around S pipe unstable).server, requestV m (some p) none] h =
      .ok (.ok (respondV (S.traceHeader (S.traceInfo m)) (feedMessage f)), []) t :=
  responds (around S pipe unstable) n m p h valid viewer revived (fun q h => ⟨_, around_runs S pipe sorts q h⟩)
    fun q => ⟨(jetfuel q).card, (jetfuel q).trace⟩

end

/-! ## 5. The methods one by one, for any runner

These hold for every `Services`, so also if the pipeline is not the parsed runner. -/

section
variable (S : Services X K) (n : Nat) (h : History X K)

section
variable (p : Entry.ProtoQuery) (os : List (String × String)) (rt : Entry.RequestType) (b3 : X) (name : String)
open Services

/-- **entry-1.** The text of `QueryBuilder::build` on any request. It refuses viewer 0 and then makes no call. It panics if
a profile client panics in time. Otherwise it returns the query `queryAt`, made of the request and the two profile
replies, each with its default after an error or 200 ms. `buildCalls` are its calls. -/
theorem build_query : run (S.world (n + 3)) Src.build [S.builder, .ext b3, protoV p, enc os, .str name, enc rt] h =
    if p.viewerId = 0 then .ok (.err (statusV (.invalidArgument "viewer_id must be specified")), []) []
    else match S.viewerReply p h, S.revivedReply p h with
      | none, _ => .panic [.call (viewerCall p.viewerId)]
      | some _, none => .panic [.call (viewerCall p.viewerId), .call (revivedCall p.viewerId)]
      | some v, some r =>
        let v := v.getD S.viewerDefault
        let r := r.getD none
        .ok (.ok (contextV b3 (S.queryAt p os rt v r h)), []) (buildCalls p (S.matchedOn p os rt v r h)) :=
  S.build_text p os rt n b3 name h

/-- **The in-network override and the 200 ms.** The flag `in_network_only` of the query is set exactly if the request asks
for it or the profile in use opts out. An answer before 200 ms is that profile. After an error, no answer, or one that
came later and was not picked up, it is the default profile. This is about the query. Which candidates the pipeline
finds for a query with the flag is up to its components. -/
theorem build_network {v : V X} {outs : List (V X)} {t : History X K}
    (done : run (S.world (n + 3)) Src.build [S.builder, .ext b3, protoV p, enc os, .str name, enc rt] h = .ok (v, outs) t) :
    (p.viewerId = 0 ∧ v = .err (statusV (.invalidArgument "viewer_id must be specified")) ∧ t = []) ∨
    ∃ q used, v = .ok (contextV b3 q) ∧
      (q.inNetworkOnly = true ↔ p.inNetworkOnly = true ∨ used.allowForYouRecommendations = some false) ∧
      match S.viewer p.viewerId (h ++ [.call (viewerCall p.viewerId)]) with
      | .returns ms late (some a) => used = if ms < 200 ∨ late = true then a else S.viewerDefault
      | _ => used = S.viewerDefault := by
  rw [build_query] at done
  by_cases valid : p.viewerId = 0
  · rw [ite_eq_left valid] at done
    injection done with a b
    injection a with a
    exact .inl ⟨valid, a.symm, b.symm⟩
  rw [ite_eq_right valid] at done
  cases hv : S.viewerReply p h with
  | none => rw [hv] at done; cases done
  | some v' => cases hr : S.revivedReply p h with
    | none => rw [hv, hr] at done; cases done
    | some r' =>
      rw [hv, hr] at done
      injection done with a b
      injection a with a
      refine .inr ⟨_, v'.getD S.viewerDefault, a.symm, by simp [queryAt, queryOf, newArgs, NewArgs.query], ?_⟩
      unfold viewerReply at hv
      cases reply : S.viewer p.viewerId (h ++ [.call (viewerCall p.viewerId)]) with
      | returns ms late w =>
        simp only [reply, Remote.within, Option.some.injEq] at hv
        subst hv
        cases w with
        | none => simp
        | some w => simp only; split <;> rfl
      | panics ms late =>
        simp only [reply, Remote.within] at hv
        split at hv
        · cases hv
        · cases hv; rfl
      | hangs => simp only [reply, Remote.within, Option.some.injEq] at hv; subst hv; rfl

/-- **`build` always comes back**, with a value or a panic of a profile client. The profile services may hang. -/
theorem build_answers : let ran := run (S.world (n + 3)) Src.build [S.builder, .ext b3, protoV p, enc os, .str name, enc rt] h
    (∃ r t, ran = .ok r t) ∨ ∃ t, ran = .panic t := by
  rw [build_query]
  dsimp only
  by_cases valid : p.viewerId = 0
  · exact .inl ⟨_, _, ite_eq_left valid⟩
  rw [ite_eq_right valid]
  cases S.viewerReply p h with
  | none => exact .inr ⟨_, rfl⟩
  | some v => cases S.revivedReply p h with
    | none => exact .inr ⟨_, rfl⟩
    | some r => exact .inl ⟨_, _, rfl⟩
end

/-- **entry-2, corrected.** Whatever the text of `get_for_you_feed` returns is `Ok` of a feed `f`. For the two test users it is
empty and nothing was called. For all others the pipeline answered `r`, and `f` is made of `r.selected` as `Blended` says:
in order and with nothing lost, heads cards on or below their posts, and at most one trace frame, before everything
else and at position 0. -/
theorem feed_items (q : Query X) {t : History X K} {v : V X} {outs : List (V X)}
    (done : run (S.world (n + 4)) Src.getForYouFeed [S.server, queryV q] h = .ok (v, outs) t) :
    ∃ f, v = .ok (feedV f) ∧
      ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩ ∧ t = []) ∨
       (q.userId ∉ Entry.testUsers ∧ ∃ r t1 t2, S.stages q h = .ok r t1 ∧ t = t1 ++ .call Services.summaryCall :: t2 ∧
        S.Blended r ((S.summary (h ++ t1 ++ [.call Services.summaryCall])).map S.finishTrace) f)) :=
  S.feed_text n q done

variable {q : Query X} {t : History X K} {r : Answer X}

/-- It returns whenever the pipeline did and Jetfuel is as `Answers` says. A card call may hang. -/
theorem feed_answers (ran : S.stages q h = .ok r t) (a : S.Answers r.query) :
    ∃ f t', run (S.world (n + 4)) Src.getForYouFeed [S.server, queryV q] h = .ok (.ok (feedV f), []) t' := by
  obtain ⟨f, t', fed⟩ := S.feed_returns ran a
  refine ⟨f, t' ++ [], ?_⟩
  rw [Services.feed_source, gives, Services.bind_ok fed]
  rfl

/-- **The call for the trace frame has no timeout.** If it hangs, the text gives no response, although the feed is ready.
It hangs, or ends with the panic of a card call that runs beside it. -/
theorem feed_hangs {x : X} (real : q.userId ∉ Entry.testUsers) (ran : S.stages q h = .ok r t) (shows : S.showsTrace r.query = true)
    (left : S.summary (h ++ t ++ [.call Services.summaryCall]) = some x) (hung : ∀ body h, S.jetfuel Entry.traceRoute body r.query h = .hangs) :
    let ran := run (S.world (n + 4)) Src.getForYouFeed [S.server, queryV q] h
    ∃ t', ran = .never t' ∨ ran = .panic t' ∧ ∃ h' u, S.cardBlock r.query r.selected h' = .panic u := by
  obtain ⟨t', fed⟩ := S.hung_trace real ran shows left hung
  refine ⟨t', ?_⟩
  rw [Services.feed_source]
  rcases fed with fed | ⟨fed, why⟩
  · exact .inl (by show M.bind _ _ h = _; rw [M.bind, fed])
  · exact .inr ⟨by show M.bind _ _ h = _; rw [M.bind, fed], why⟩
end

/-! The handwritten model of `Entry.lean` allows every response of the text. -/

section
variable {S : Services X K} (R : Reading S) (isIos isAndroid : Int → Bool) {P : Entry.Pipeline} (allows : R.Allows P)
variable {n : Nat} {m : X} {p : Option Entry.ProtoQuery} {os : List (String × String)} {h t : History X K} {v : V X} {outs : List (V X)}
include allows

theorem for_you_modelled (s : Entry.StratoContext)
    (done : run (S.world (n + 5)) Src.forYouHandler [S.server, requestV m p none] h = .ok (v, outs) t) :
    ∃ r env calls, v = replyOf (S.traceHeader (S.traceInfo m)) feedMessage r ∧ (∀ p', p = some p' → R.Replies p' [] (fun q => q) h calls) ∧
      Entry.Serves env (R.client isIos isAndroid) P .forYou ⟨p, [], s, []⟩ calls (r.map R.feed) := by
  rw [Services.serve_source] at done
  obtain ⟨r, t1, t2, ran, e, -⟩ := ok_bind.mp done
  obtain ⟨pair, -⟩ := ok_pure.mp e
  injection pair with e1 _
  obtain ⟨env, calls, a, b⟩ := R.for_you_model isIos isAndroid allows s ran
  exact ⟨r, env, calls, e1.symm, a, b⟩

theorem for_you_debug_modelled (s : Entry.StratoContext)
    (done : run (S.world (n + 5)) Src.debugForYouHandler [S.server, requestV m p (some os)] h = .ok (v, outs) t) :
    ∃ r env calls, v = replyOf (S.traceHeader (S.forceSample (S.traceInfo m))) feedMessage r ∧
      (∀ p', p = some p' → R.Replies p' os (fun q => { q with returnBackboneScores := true }) h calls) ∧
      Entry.Serves env (R.client isIos isAndroid) P .debugForYou ⟨p, os, s, []⟩ calls (r.map R.feed) := by
  rw [Services.serve_debug_source] at done
  obtain ⟨r, t1, t2, ran, e, -⟩ := ok_bind.mp done
  obtain ⟨pair, -⟩ := ok_pure.mp e
  injection pair with e1 _
  obtain ⟨env, calls, a, b⟩ := R.for_you_debug_model isIos isAndroid allows s ran
  exact ⟨r, env, calls, e1.symm, a, b⟩

variable {serializes : Entry.Timeline → Bool} (T : R.Timelines isIos isAndroid serializes)

theorem for_you_urt_modelled (done : run (S.world (n + 6)) Src.forYouUrtHandler [S.server, requestV m p none] h = .ok (v, outs) t) :
    ∃ r env nowId calls, v = replyOf (S.traceHeader (S.traceInfo m)) urtMessage r ∧
      (∀ p', p = some p' → R.Replies p' [] (S.adjustUrt (S.stratoOf m) p') h calls) ∧
      Entry.ServesUrt env (R.client isIos isAndroid) nowId serializes P .forYouUrt ⟨p, [], S.stratoOf m, []⟩ calls (r.map T.bytes) := by
  rw [Services.serve_urt_source] at done
  obtain ⟨r, t1, t2, ran, e, -⟩ := ok_bind.mp done
  obtain ⟨pair, -⟩ := ok_pure.mp e
  injection pair with e1 _
  obtain ⟨env, nowId, calls, a, b⟩ := R.for_you_urt_model isIos isAndroid allows T ran
  exact ⟨r, env, nowId, calls, e1.symm, a, b⟩

theorem for_you_urt_debug_modelled
    (done : run (S.world (n + 6)) Src.debugForYouUrtHandler [S.server, requestV m p (some os)] h = .ok (v, outs) t) :
    ∃ r env nowId calls, v = replyOf (S.traceHeader (S.forceSample (S.traceInfo m))) urtMessage r ∧
      (∀ p', p = some p' → R.Replies p' os (fun q => S.adjustUrt (S.stratoOf m) p' { q with returnBackboneScores := true }) h calls) ∧
      Entry.ServesUrt env (R.client isIos isAndroid) nowId serializes P .debugForYouUrt ⟨p, os, S.stratoOf m, []⟩ calls (r.map T.bytes) := by
  rw [Services.serve_urt_debug_source] at done
  obtain ⟨r, t1, t2, ran, e, -⟩ := ok_bind.mp done
  obtain ⟨pair, -⟩ := ok_pure.mp e
  injection pair with e1 _
  obtain ⟨env, nowId, calls, a, b⟩ := R.for_you_urt_debug_model isIos isAndroid allows T ran
  exact ⟨r, env, nowId, calls, e1.symm, a, b⟩
end

/-! ## 6. One server, run by the kernel -/

namespace Example
open RunnerComposition (sortKeys_sorts)

/-- The server of `Example.lean` has the parsed runner behind it, and the pipeline there. -/
def text (s : Setting) : OnText (services s) fun _ => pipeline := around_text (services s) (fun _ => pipeline) sortKeys_sorts

abbrev trace : Int × Shown := (0, .frame Entry.traceRoute "trace" 0)
abbrev feedNames := buildNames ++ ["with", "post_frame", "post_frame", "post_frame"]

/-- **A whole request**, from the gRPC message through the parsed runner to the response. The trace frame is first. The
card of post 1 is on the row below it, with its position. The card of post 2 never came, post 3 has no heads, and
post 9 was filtered. With frames on posts, the rows stay as they are. -/
theorem whole_request :
    request {} { viewerId := 5 } = (.items [trace, (0, .post 1 none), (0, .frame Entry.headsRoute "card" 0), (1, .other), (2, .post 2 none), (4, .post 3 none)],
      feedNames) ∧
    request { supplementary := true } { viewerId := 5 } =
      (.items [trace, (0, .post 1 (some "card")), (1, .other), (2, .post 2 none), (4, .post 3 none)], feedNames) := by decide +kernel

/-- **The exception to entry-2.** For the users 123 and 234 the response is empty. The pipeline would select four
items for them too, and it is not asked. -/
theorem test_users_get_nothing :
    (∀ id ∈ Entry.testUsers, request {} { viewerId := id } = (.items [], buildNames)) ∧
    (pipeline.execute ((services {}).queryAt { viewerId := 123 } [] .forYou {} none [])).selected.length = 4 := by decide +kernel

/-- **The 200 ms are not a strict limit.** The opt-out of an account sets the flag if the profile takes 10 ms. After 200 ms
it does not, unless the task was polled late and still found the answer. `late` says that this happened. It is an input
of the model, not something proved of Tokio. -/
theorem opt_out_by_time :
    let off : Option Entry.ViewerData := some { allowForYouRecommendations := some false }
    let build := fun viewer f => (got (run ((services { viewer }).world 4) f [(services { viewer }).builder, .ext 0, protoV { viewerId := 5 },
      .list [], .str "for_you_feed", enc Entry.RequestType.forYou] [])).1
    build (.returns 10 false off) Src.build = .flag true ∧ build (.returns 200 false off) Src.build = .flag false ∧
    build (.returns 200 true off) Src.build = .flag true ∧ build .hangs Src.build = .flag false ∧
    -- The same text without the test of the setting.
    build (.returns 10 false off) Edited.deaf = .flag false := by decide +kernel

/-- With another limit in the text, a profile after 200 ms counts. -/
theorem limit_matters :
    let fetch := fun f => (got (run ((services { viewer := .returns 500 false (some { allowForYouRecommendations := some false }) }).world 4) f
      [(services {}).builder, .nat 5] [])).1
    fetch Src.fetchViewerData = .value ∧ fetch Edited.patient = .flag false := by decide +kernel

/-- **The trace frame can take the feed with it.** Its call has no timeout. If it hangs there is no response, and an
answer after 15 minutes is still waited for. A card that hangs costs only the card. The cards are asked for beside the
hung call, and a panic of one in time ends the request. -/
theorem trace_blocks :
    request { trace := .hangs } { viewerId := 5 } = (.silent, feedNames) ∧
    (request { trace := .hangs, card := .panics 20 false } { viewerId := 5 }).1 = .panicked ∧
    (request { trace := .hangs, card := .panics 300 false } { viewerId := 5 }).1 = .silent ∧
    (request { trace := .returns 900000 false (some none) } { viewerId := 5 }).1 =
      .items [(0, .post 1 none), (0, .frame Entry.headsRoute "card" 0), (1, .other), (2, .post 2 none), (4, .post 3 none)] := by decide +kernel

/-- The text of `get_for_you_feed` on the query of viewer 5. `polling` hides the trace frame. -/
def feedOf (f : Rs) (polling := false) : Got × List String :=
  let q := (services {}).queryAt { viewerId := 5, isUnderTheHoodRequest := polling } [] .forYou {} none []
  got (run ((services {}).world 4) f [(services {}).server, queryV { q with isPolling := polling }] [])

/-- **Edited text gives something else.** The frame goes to row 1, or is asked for although it is hidden, or only the
test users get a feed. So the theorems about `Src.getForYouFeed` do not hold for just any text. -/
theorem edits_show :
    (feedOf Src.getForYouFeed).1 = (request {} { viewerId := 5 }).1 ∧
    (feedOf Edited.second).1 = .items [(0, .post 1 none), trace, (0, .frame Entry.headsRoute "card" 0), (1, .other), (2, .post 2 none), (4, .post 3 none)] ∧
    feedOf Edited.turned = (.items [], []) ∧
    feedOf Src.getForYouFeed (polling := true) = (.items [(0, .post 1 none), (1, .other), (2, .post 2 none), (4, .post 3 none)], ["with"]) ∧
    (feedOf Edited.eager (polling := true)).1 =
      .items [trace, (0, .post 1 none), (1, .other), (2, .post 2 none), (4, .post 3 none)] := by decide +kernel

/-- The text of `add_cards` on three posts, and the copy whose cards go one row lower. -/
theorem card_edit :
    let cards := fun f => match run ((services {}).world 3) f [.obj "JetfuelClient", queryV ((services {}).queryAt { viewerId := 5 } [] .forYou {} none []),
        itemsV [⟨7, .post (post 1)⟩, ⟨8, .post (post 3 false)⟩, ⟨9, .post (post 2)⟩]] [] with
      | .ok (_, [is]) _ => (asItems is).map (·.map shown)
      | _ => none
    cards Src.addCards = some [(7, .post 1 none), (7, .frame Entry.headsRoute "card" 0), (8, .post 3 none), (9, .post 2 none)] ∧
    cards Edited.lower = some [(7, .post 1 none), (8, .post 3 none), (8, .frame Entry.headsRoute "card" 0), (9, .post 2 none)] := by decide +kernel

/-- `Reading` can be met too. -/
def reading (s : Setting) : Reading (services s) where
  other _ := .survey
  other_post _ _ e := by cases e
  trace _ := .mk "" "" 0 []
  wire _ := (Entry.Trace.mk "" "" 0 []).wire
  wire_trace _ := rfl
  body p e s := by
    show (if Entry.wantsCard (.post p) then some _ else none : Option String).isSome = _
    cases Entry.wantsCard (.post p) <;> rfl
  viewerDefault := rfl
  nonZero := rfl

end Example
end ServerProof
