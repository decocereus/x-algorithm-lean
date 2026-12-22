import HandlerProof.Endpoints

/-!
Which query reaches which pipeline, for every request to every method.

`Servers.sent` computes it. `request_eq` says what the text does before and after that point, on every path.
-/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
open Entry (Endpoint)
variable {X K : Type}

/-! ## Events -/

/-- What happened up to the outcome. -/
def eventsOf {E R α : Type} : Out E R α → List E
  | .ok _ t | .ret _ t | .panic t | .never t => t
  | .stuck => []

def anyPipe (n : String) : Option Pipe := if n = "ForYouCandidatePipeline" then some .forYou else pipeNamed n

/-- An event in which a pipeline receives a query. -/
def reception : Event X K → Option (Pipe × Query X)
  | .call ⟨.obj n, f, [q]⟩ => if f = "execute_stages" then (anyPipe n).bind fun p => (asQuery q).map fun q => (p, q) else none
  | _ => none

/-- **The pipelines that received a query, in order, with the query.** -/
def receptions (t : History X K) : List (Pipe × Query X) := t.filterMap reception

theorem receptions_append (t u : History X K) : receptions (t ++ u) = receptions t ++ receptions u := List.filterMap_append

theorem reception_stages (p : Pipe) (q : Query X) : reception (K := K) (.call (stagesCall p q)) = some (p, q) := by
  cases p <;> simp (decide := true) [reception, anyPipe, pipeNamed, asQuery_enc]

theorem reception_other (c : Call X) (h : c.name ≠ "execute_stages") : reception (K := K) (.call c) = none := by
  obtain ⟨who, f, as⟩ := c
  unfold reception
  split
  · rename_i e
    injection e with e
    injection e with _ e _
    subst e
    exact ite_eq_right h
  · rfl

/-! ## Computations in which no pipeline receives anything -/

def Quiet {R α : Type} (m : M (Event X K) R α) : Prop := ∀ h, receptions (eventsOf (m h)) = []

namespace Quiet
variable {R α β : Type}

theorem pure (a : α) : Quiet (Pure.pure a : M (Event X K) R α) := fun _ => rfl
theorem panic : Quiet (ServerProof.panic : M (Event X K) R α) := fun _ => rfl
theorem never : Quiet (ServerProof.never : M (Event X K) R α) := fun _ => rfl

theorem after (t : History X K) (o : Out (Event X K) R α) (a : receptions t = []) (b : receptions (eventsOf o) = []) :
    receptions (eventsOf (o.after t)) = [] := by
  cases o <;> simp_all [Out.after, eventsOf, receptions_append] <;> rfl

theorem bind {m : M (Event X K) R α} {f : α → M (Event X K) R β} (a : Quiet m) (b : ∀ x, Quiet (f x)) : Quiet (m >>= f) := by
  intro h
  have a := a h
  simp only [bind_def, M.bind]
  cases e : m h with
  | ok x t => rw [e] at a; exact after _ _ a (b x _)
  | _ => rw [e] at a; exact a

theorem observed (c : Call X) (f : α → β) (g : History X K → α) (h : c.name ≠ "execute_stages") : Quiet (ServerProof.observed c f g) := by
  intro _
  show receptions [.call c] = []
  simp only [receptions, List.filterMap_cons, reception_other c h, List.filterMap_nil]

theorem beside {a : M (Event X K) R α} {b : M (Event X K) R β} (x : Quiet a) (y : Quiet b) : Quiet (ServerProof.beside a b) := by
  intro h
  have x := x h
  simp only [ServerProof.beside]
  cases e : a h with
  | never t =>
    rw [e] at x
    have y := y (h ++ t)
    simp only
    cases k : b (h ++ t) <;> rw [k] at y <;> simp_all [eventsOf, receptions_append]
  | _ => rw [e] at x; exact x

theorem settle (limit : Nat) (d : α) (r : Remote (Option α)) : Quiet (Services.settle limit d r : M (Event X K) Empty α) := by
  intro h
  rw [Services.settle_eq]
  cases r.within limit <;> rfl
end Quiet

/-! ## What the rest of a method calls -/

namespace Servers
variable (T : Servers X K)

theorem quiet_ask (S : Services X K) (q : Query X) (bs : List (Nat × String)) : Quiet (S.askAll q bs) := by
  induction bs with
  | nil => exact .pure _
  | cons b bs ih =>
    refine .bind (.bind (.observed _ _ _ (by simp)) fun r => ?_) fun _ => .bind ih fun _ => .pure _
    cases r with
    | panics ms late => intro h; by_cases c : ms < 300 ∨ late = true <;> simp [Services.settleCard, c, ServerProof.panic, pure_def] <;> rfl
    | _ => exact .pure _

theorem quiet_cards (S : Services X K) (q : Query X) (is : List (FeedItem X)) : Quiet (S.cardBlock q is) := by
  unfold Services.cardBlock
  split
  · unfold Services.addCards
    simp only
    split
    · exact .pure _
    · exact .bind (quiet_ask S _ _) fun _ => .pure _
  · exact .pure _

theorem quiet_finished (S : Services X K) (r : Answer X × Option X) : Quiet (S.finished r) := by
  refine .bind (.beside ?_ (quiet_cards S _ _)) fun _ => .bind (quiet_cards S _ _) fun _ => .pure _
  unfold Services.traceBlock
  cases (S.rendered r.1.query r.2).filter fun _ => S.showsTrace r.1.query with
  | none => exact .pure _
  | some x =>
    refine .bind (.observed _ _ _ (by simp)) fun a => ?_
    cases a with
    | returns => exact .pure _
    | panics => exact .panic
    | hangs => exact .never

theorem quiet_timeline (name : String) (c : Call X) (g : History X K → X) (h : c.name ≠ "execute_stages") : Quiet (T.timelineOf name c g) :=
  .bind (.observed _ _ _ h) fun _ => .pure _

theorem quiet_after (r : Answer X) : Quiet (T.afterStages r) := .bind (.observed _ _ _ (by simp)) fun _ => quiet_finished _ _
theorem quiet_found (r : Found X) : Quiet (T.afterFound r) := .bind (.observed _ _ _ (by simp)) fun _ => .pure _

theorem quiet_empty (e : Endpoint) (q : Query X) : Quiet (T.empty e q) := by
  cases e <;> first | exact .pure _ | exact T.quiet_timeline _ _ _ (by simp)

/-- Each pipeline answers, panics or hangs. It may ask other pipelines on the way. -/
structure Ends : Prop where
  forYou : ∀ q, Services.Total (T.base.stages q)
  other : ∀ p q, Services.Total (T.stages p q)

/-- **Pipelines that ask no other pipeline.** Each one answers, panics or hangs, and none of its own events is a reception. The parsed
runner is such a pipeline (`around_inner`) as long as its components are not looked into. In the release this is false for For You,
Ranked Following and Following, because one of their sources runs a pipeline. `Servers.handed` does not need it. -/
structure Inner : Prop where
  forYou : ∀ q, Quiet (T.base.stages q) ∧ Services.Total (T.base.stages q)
  other : ∀ p q, Quiet (T.stages p q) ∧ Services.Total (T.stages p q)

theorem Inner.ends {T : Servers X K} (inner : T.Inner) : T.Ends := ⟨fun q => (inner.forYou q).2, fun p q => (inner.other p q).2⟩

theorem quiet_answered (inner : T.Inner) (e : Endpoint) (q : Query X) : Quiet (T.answered e q) := by
  have f := (inner.forYou q).1
  have o := fun p => (inner.other p q).1
  cases e
  case scoredPosts | debugScoredPosts | debugRankedFollowing | debugFollowing | phoenixScores | debugPhoenixScores =>
    exact .bind (.bind (o _) T.quiet_found) fun _ => .pure _
  case rankedFollowingUrt | followingUrt => exact .bind (.bind (o _) T.quiet_found) fun _ => T.quiet_timeline _ _ _ (by simp)
  case forYou | debugForYou => exact .bind (.bind f T.quiet_after) fun _ => .pure _
  case forYouUrt | debugForYouUrt => exact .bind (.bind f T.quiet_after) fun _ => T.quiet_timeline _ _ _ (by simp)

open Services (Total)

theorem total_finished (S : Services X K) (r : Answer X × Option X) : Total (S.finished r) := by
  refine .bind (.beside ?_ (S.cards_total _ _)) fun _ => .bind (S.cards_total _ _) fun _ => .pure _
  unfold Services.traceBlock
  cases (S.rendered r.1.query r.2).filter fun _ => S.showsTrace r.1.query with
  | none => exact .pure _
  | some x =>
    refine .bind (.observed _ _ _) fun a => ?_
    cases a with
    | returns => exact .pure _
    | panics => intro h; simp [ServerProof.panic]
    | hangs => intro h; simp [never]

theorem total_timeline (name : String) (c : Call X) (g : History X K → X) : Total (T.timelineOf name c g) := .bind (.observed _ _ _) fun _ => .pure _
theorem total_after (r : Answer X) : Total (T.afterStages r) := .bind (.observed _ _ _) fun _ => total_finished _ _
theorem total_found (r : Found X) : Total (T.afterFound r) := .bind (.observed _ _ _) fun _ => .pure _

theorem total_empty (e : Endpoint) (q : Query X) : Total (T.empty e q) := by
  cases e <;> first | exact .pure _ | exact T.total_timeline _ _ _

theorem total_answered (ends : T.Ends) (e : Endpoint) (q : Query X) : Total (T.answered e q) := by
  have f := ends.forYou q
  have o := fun p => ends.other p q
  cases e
  case scoredPosts | debugScoredPosts | debugRankedFollowing | debugFollowing | phoenixScores | debugPhoenixScores =>
    exact .bind (.bind (o _) T.total_found) fun _ => .pure _
  case rankedFollowingUrt | followingUrt => exact .bind (.bind (o _) T.total_found) fun _ => T.total_timeline _ _ _
  case forYou | debugForYou => exact .bind (.bind f T.total_after) fun _ => .pure _
  case forYouUrt | debugForYouUrt => exact .bind (.bind f T.total_after) fun _ => T.total_timeline _ _ _

/-! ## The query -/

/-- **The query that the pipeline of a method receives**, or `none` if no pipeline receives one. `h` is what happened before
the request. The profile is that of the service, or `viewerDefault` after an error, no answer, or 200 ms. What
`viewerDefault` holds is not known: `ViewerData` is a type of an unpublished library. -/
def sent (e : Endpoint) (m : X) (a : Ask) (h : History X K) : Option (Query X) :=
  match asked e a with
  | none => none
  | some p =>
    if p.viewerId = 0 ∨ p.viewerId ∈ Entry.testUsers then none
    else match T.base.viewerReply p h, T.base.revivedReply p h with
      | some v, some r => some (T.adapt e (T.base.stratoOf m) p (seedsOf e a)
          (T.base.queryAt p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h))
      | _, _ => none

theorem cursor_user (text : String) (q : Query X) : (T.S.withCursor text q).userId = q.userId := by
  unfold Services.withCursor
  split
  · rfl
  · split <;> rfl

theorem adapt_user (e : Endpoint) (s : Entry.StratoContext) (p : Entry.ProtoQuery) (seeds : List Nat) (q : Query X) :
    (T.adapt e s p seeds q).userId = q.userId := by
  cases e <;> first | rfl | exact T.cursor_user _ _

/-- What a method answers, and what it writes to its `&mut` arguments, which is nothing. -/
def reply (e : Endpoint) (m : X) (x : M (Event X K) Empty (Except Entry.Status (V X))) : M (Event X K) Empty (V X × List (V X)) := gives (T.respond e m) x

theorem reply_received {β : Type} (p : Pipe) (q : Query X) (x : M (Event X K) Empty (Except Entry.Status (V X)))
    (f : Except Entry.Status (V X) → M (Event X K) Empty β) (g : History X K) :
    (received p q x >>= f) g = ((x >>= f) (g ++ [.call (stagesCall p q)])).after [.call (stagesCall p q)] := by
  rw [← received_bind]; rfl

theorem quiet_reply (e : Endpoint) (m : X) {x : M (Event X K) Empty (Except Entry.Status (V X))} (a : Quiet x) : Quiet (T.reply e m x) :=
  .bind a fun _ => .pure _
theorem total_reply (e : Endpoint) (m : X) {x : M (Event X K) Empty (Except Entry.Status (V X))} (a : Services.Total x) : Services.Total (T.reply e m x) :=
  .bind a fun _ => .pure _

/-- **Every path of every method.** It refuses a missing query and viewer 0, without a call. It panics if a profile client
panics in time. A test user gets an empty message, and no pipeline is asked. For anybody else, the calls of `build` are followed
by the one call in which the pipeline receives the query, and `answered` is what comes after it. -/
def path (e : Endpoint) (m : X) (a : Ask) (h : History X K) : Out (Event X K) Empty (V X × List (V X)) :=
  match asked e a with
  | none => .ok (.err (statusV (.invalidArgument "query must be specified")), []) []
  | some p =>
    if p.viewerId = 0 then .ok (.err (statusV (.invalidArgument "viewer_id must be specified")), []) []
    else match T.base.viewerReply p h, T.base.revivedReply p h with
      | none, _ => .panic [.call (Services.viewerCall p.viewerId)]
      | some _, none => .panic [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)]
      | some v, some r =>
        let v := v.getD T.base.viewerDefault
        let r := r.getD none
        let q := T.adapt e (T.base.stratoOf m) p (seedsOf e a) (T.base.queryAt p (overridesOf e a) e.requestType v r h)
        let calls := Services.buildCalls p (T.base.matchedOn p (overridesOf e a) e.requestType v r h)
        if p.viewerId ∈ Entry.testUsers then (T.reply e m (T.empty e q) (h ++ calls)).after calls
        else (T.reply e m (T.answered e q) (h ++ (calls ++ [.call (stagesCall (pipeOf e) q)]))).after (calls ++ [.call (stagesCall (pipeOf e) q)])

/-- **The text of every method takes one of these paths.** -/
theorem request_eq (n : Nat) (e : Endpoint) (m : X) (a : Ask) (h : History X K) : T.handle n e m a h = T.path e m a h := by
  unfold path
  rw [handle_source]
  unfold serve
  cases ask : asked e a with
  | none => rfl
  | some p =>
    simp only
    have built := T.S.built_eq p (overridesOf e a) e.requestType h
    by_cases valid : p.viewerId = 0
    · rw [ite_eq_left valid] at built ⊢
      simp only [gives, onward, bind_assoc]
      rw [Services.bind_ok built]
      rfl
    rw [ite_eq_right valid] at built ⊢
    rw [show T.S.viewerReply p h = T.base.viewerReply p h from rfl, show T.S.revivedReply p h = T.base.revivedReply p h from rfl] at built
    cases hv : T.base.viewerReply p h with
    | none => rw [hv] at built; simp only [gives, onward, bind_assoc]; exact Services.bind_panic built
    | some v => cases hr : T.base.revivedReply p h with
      | none => rw [hv, hr] at built; simp only [gives, onward, bind_assoc]; exact Services.bind_panic built
      | some r =>
        rw [hv, hr] at built
        simp only [gives, onward, bind_assoc]
        rw [Services.bind_ok built]
        simp only
        have user : (T.adapt e (T.base.stratoOf m) p (seedsOf e a)
            (T.S.queryAt p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h)).userId = p.viewerId := T.adapt_user _ _ _ _ _
        unfold deliver
        rw [user]
        by_cases test : p.viewerId ∈ Entry.testUsers
        · rw [ite_eq_left test, ite_eq_left test]; rfl
        · rw [ite_eq_right test, ite_eq_right test]
          simp only [reply, gives, ← List.append_assoc]
          rw [← after_after, ← reply_received]
          rfl

/-! ## The theorem about the query -/

theorem build_quiet (p : Entry.ProtoQuery) (i : Entry.SwitchInputs) : receptions (Services.buildCalls (X := X) (K := K) p i) = [] := by
  simp [Services.buildCalls, receptions, reception_other]

theorem events_after {E R α : Type} (t : List E) (o : Out E R α) (c : o ≠ .stuck) : eventsOf (o.after t) = t ++ eventsOf o := by
  cases o <;> first | rfl | exact absurd rfl c

/-- **Which query the pipelines receive.** In a request to any method at most one query reaches a pipeline: the query `sent`, at
the pipeline of the method. If `sent` is `none`, no pipeline receives one. -/
theorem received_query (inner : T.Inner) (n : Nat) (e : Endpoint) (m : X) (a : Ask) (h : History X K) :
    receptions (eventsOf (T.handle n e m a h)) = ((T.sent e m a h).map fun q => (pipeOf e, q)).toList := by
  rw [request_eq]
  unfold path sent
  cases asked e a with
  | none => rfl
  | some p =>
    simp only
    by_cases valid : p.viewerId = 0
    · simp only [valid, true_or, ite_true]; rfl
    simp only [valid, false_or, ite_false]
    by_cases test : p.viewerId ∈ Entry.testUsers
    · simp only [test, ite_true]
      cases T.base.viewerReply p h with
      | none => simp [eventsOf, receptions, reception_other]
      | some v => cases T.base.revivedReply p h with
        | none => simp [eventsOf, receptions, reception_other]
        | some r =>
          simp only
          rw [Quiet.after _ _ (build_quiet _ _) (T.quiet_reply e m (T.quiet_empty e _) _)]
          rfl
    · simp only [test, ite_false]
      cases T.base.viewerReply p h with
      | none => simp [eventsOf, receptions, reception_other]
      | some v => cases T.base.revivedReply p h with
        | none => simp [eventsOf, receptions, reception_other]
        | some r =>
          simp only
          rw [events_after _ _ (T.total_reply e m (T.total_answered inner.ends e _) _), receptions_append, receptions_append, build_quiet,
            show receptions (eventsOf (T.reply e m (T.answered e _) _)) = [] from T.quiet_reply e m (T.quiet_answered inner e _) _]
          simp only [receptions, List.filterMap_cons, reception_stages, List.filterMap_nil, List.nil_append, List.append_nil]
          rfl

/-- Every request has a meaning: it answers, panics or hangs. -/
theorem request_total (ends : T.Ends) (n : Nat) (e : Endpoint) (m : X) (a : Ask) : Total (T.handle n e m a) := by
  rw [handle_source]
  refine .bind ?_ fun _ => .pure _
  unfold serve
  cases asked e a with
  | none => exact .pure _
  | some p =>
    refine .bind (T.S.built_total _ _ _) fun r => ?_
    cases r with
    | error s => exact .pure _
    | ok q =>
      simp only [deliver]
      split
      · exact T.total_empty _ _
      · intro g
        have := T.total_answered ends e (T.adapt e (T.base.stratoOf m) p (seedsOf e a) q) (g ++ [.call (stagesCall (pipeOf e) (T.adapt e (T.base.stratoOf m) p (seedsOf e a) q))])
        intro c
        simp only [received, record] at c
        cases k : T.answered e (T.adapt e (T.base.stratoOf m) p (seedsOf e a) q) (g ++ [.call (stagesCall (pipeOf e) (T.adapt e (T.base.stratoOf m) p (seedsOf e a) q))]) <;>
          rw [k] at c <;> first | exact this k | cases c

end Servers
end HandlerProof
