import ServerProof.UrtHandlers
import ServerProof.Placement

/-! What `build` and `get_for_you_feed` do, as statements about the services behind them. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-! ## 1. What a limited call gives -/

/-- What a caller with a limit gets. `some (some a)` is a value, `some none` an error or no answer in time. `none` is a
panic in the callee, which the caller shares. An answer after the limit may still be used. -/
def Remote.within {α : Type} (limit : Nat) : Remote (Option α) → Option (Option α)
  | .returns ms late a => some (if ms < limit ∨ late = true then a else none)
  | .panics ms late => if ms < limit ∨ late = true then none else some none
  | .hangs => some none

namespace Services
variable (S : Services X K)

theorem settle_eq {α : Type} (limit : Nat) (default : α) (r : Remote (Option α)) (h : History X K) :
    (settle limit default r : M (Event X K) Empty α) h =
      match r.within limit with | some a => .ok (a.getD default) [] | none => .panic [] := by
  cases r with
  | returns ms late a => by_cases c : ms < limit ∨ late = true <;> simp [settle, Remote.within, c, pure_def]
  | panics ms late => by_cases c : ms < limit ∨ late = true <;> simp [settle, Remote.within, c, pure_def, panic]
  | hangs => rfl

/-! ## 2. `QueryBuilder::build` -/

theorem bind_ok {E R α β : Type} {m : M E R α} {f : α → M E R β} {h t : List E} {a : α} (e : m h = .ok a t) :
    (m >>= f) h = (f a (h ++ t)).after t := by
  simp only [bind_def, M.bind, e]

theorem bind_panic {E R α β : Type} {m : M E R α} {f : α → M E R β} {h t : List E} (e : m h = .panic t) :
    (m >>= f) h = .panic t := by
  simp only [bind_def, M.bind, e]

theorem observed_ok {α β : Type} (c : Call X) (f : α → β) (g : History X K → α) {h : History X K} :
    observed c f g h = .ok (f (g (h ++ [.call c]))) [.call c] := rfl

theorem now_ok (h : History X K) : S.nowMs h = .ok (wrap64 ((S.clock (h ++ [.call clockCall])).getD 0)) [.call clockCall] := by
  rw [nowMs, bind_ok (observed_ok _ _ _)]; rfl

theorem evaluate_ok (i : Entry.SwitchInputs) (h : History X K) : S.evaluate i h =
    .ok (S.toParams (S.overridden (S.matched i (h ++ [.call (matchCall i)])) i.overrides)) [.call (matchCall i)] := by
  rw [evaluate, bind_ok (observed_ok _ _ _)]; rfl

/-- The two profile answers behind the query of request `p`, as `build` gets them. `h` is what happened before. -/
def viewerReply (p : Entry.ProtoQuery) (h : History X K) : Option (Option Entry.ViewerData) :=
  (S.viewer p.viewerId (h ++ [.call (viewerCall p.viewerId)])).within 200
def revivedReply (p : Entry.ProtoQuery) (h : History X K) : Option (Option (Option Int)) :=
  (S.revived p.viewerId (h ++ [.call (viewerCall p.viewerId), .call (revivedCall p.viewerId)])).within 200

section
variable (p : Entry.ProtoQuery) (os : List (String × String)) (rt : Entry.RequestType)

/-- What the switches are matched on, with the profile `v` and the date `r`. The clock is read once for it. -/
def matchedOn (v : Entry.ViewerData) (r : Option Int) (h : History X K) : Entry.SwitchInputs :=
  S.inputs p os rt v r (wrap64 ((S.clock (h ++ [.call (viewerCall p.viewerId), .call (revivedCall p.viewerId), .call clockCall])).getD 0))

/-- The calls of a `build` that succeeds. -/
def buildCalls (i : Entry.SwitchInputs) : History X K :=
  [.call (viewerCall p.viewerId), .call (revivedCall p.viewerId), .call clockCall, .call (matchCall i), .call predictionCall,
    .call (requestIdCall p.requestId), .call clockCall]

/-- The query. Each service answers with all calls before it in view. The clock is read again for its time. -/
def queryAt (v : Entry.ViewerData) (r : Option Int) (h : History X K) : Query X :=
  let i := S.matchedOn p os rt v r h
  let before (n : Nat) := h ++ (buildCalls p i).take n
  S.queryOf p rt v i (S.toParams (S.overridden (S.matched i (before 4)) os)) (S.predictionId (before 5))
    (S.requestId p.requestId (before 6)) (wrap64 ((S.clock (before 7)).getD 0))

/-- **All that `build` can do.** It refuses viewer 0 and then makes no call. It panics if a profile client panics
in time. Otherwise it returns `queryAt` for the profile and the date, each with its default after an error or 200 ms.
The two services cannot make it hang. -/
theorem built_eq (h : History X K) : S.built p os rt h =
    if p.viewerId = 0 then .ok (.error (.invalidArgument "viewer_id must be specified")) []
    else match S.viewerReply p h, S.revivedReply p h with
      | none, _ => .panic [.call (viewerCall p.viewerId)]
      | some _, none => .panic [.call (viewerCall p.viewerId), .call (revivedCall p.viewerId)]
      | some v, some r =>
        let v := v.getD S.viewerDefault
        let r := r.getD none
        .ok (.ok (S.queryAt p os rt v r h)) (buildCalls p (S.matchedOn p os rt v r h)) := by
  by_cases valid : p.viewerId = 0
  · rw [built, ite_eq_left valid, ite_eq_left valid]; rfl
  rw [built, ite_eq_right valid, ite_eq_right valid]
  have first : S.fetchViewer p.viewerId h = match S.viewerReply p h with
      | some a => .ok (a.getD S.viewerDefault) [.call (viewerCall p.viewerId)]
      | none => .panic [.call (viewerCall p.viewerId)] := by
    simp only [fetchViewer, bind_def, M.bind, observed, record, Out.after, _root_.id, settle_eq, List.append_nil, viewerReply]
    cases (S.viewer p.viewerId (h ++ [.call (viewerCall p.viewerId)])).within 200 <;> rfl
  have second : S.fetchRevived p.viewerId (h ++ [.call (viewerCall p.viewerId)]) = match S.revivedReply p h with
      | some a => .ok (a.getD none) [.call (revivedCall p.viewerId)]
      | none => .panic [.call (revivedCall p.viewerId)] := by
    simp only [fetchRevived, bind_def, M.bind, observed, record, Out.after, _root_.id, settle_eq, List.append_nil, revivedReply,
      List.append_assoc, List.cons_append, List.nil_append]
    cases (S.revived p.viewerId (h ++ [.call (viewerCall p.viewerId), .call (revivedCall p.viewerId)])).within 200 <;> rfl
  cases v : S.viewerReply p h with
  | none => rw [v] at first; exact bind_panic first
  | some v' =>
    rw [v] at first
    rw [bind_ok first]
    cases r : S.revivedReply p h with
    | none => rw [r] at second; rw [bind_panic second]; rfl
    | some r' =>
      rw [r] at second
      rw [bind_ok second]
      rw [bind_ok (now_ok S _)]
      dsimp only
      rw [bind_ok (evaluate_ok S _ _), bind_ok (observed_ok _ _ _), bind_ok (observed_ok _ _ _), bind_ok (now_ok S _)]
      simp only [pure_def, Out.after, List.append_assoc, List.cons_append, List.nil_append, queryAt, matchedOn, buildCalls,
        List.take_succ_cons, List.take_zero, _root_.id]
      rfl

/-- **entry-1.** `QueryBuilder::build`, run from its text on any request, returns exactly this. -/
theorem build_text (n : Nat) (b3 : X) (name : String) (h : History X K) :
    run (S.world (n + 3)) Src.build [S.builder, .ext b3, protoV p, enc os, .str name, enc rt] h =
      if p.viewerId = 0 then .ok (.err (statusV (.invalidArgument "viewer_id must be specified")), []) []
      else match S.viewerReply p h, S.revivedReply p h with
        | none, _ => .panic [.call (viewerCall p.viewerId)]
        | some _, none => .panic [.call (viewerCall p.viewerId), .call (revivedCall p.viewerId)]
        | some v, some r =>
          let v := v.getD S.viewerDefault
          let r := r.getD none
          .ok (.ok (contextV b3 (S.queryAt p os rt v r h)), []) (buildCalls p (S.matchedOn p os rt v r h)) := by
  rw [build_source]
  simp only [gives, bind_def, M.bind, built_eq]
  by_cases valid : p.viewerId = 0
  · simp only [valid, ite_true]; rfl
  simp only [valid, ite_false]
  cases S.viewerReply p h with
  | none => rfl
  | some v => cases S.revivedReply p h with
    | none => rfl
    | some r => simp only [pure_def, Out.after, List.append_nil, builtV]

/-- What `build` made of an admitted request: the query, and the two replies behind it. -/
structure Admitted (h : History X K) (q : Query X) (t : History X K) : Prop where
  viewer : p.viewerId ≠ 0
  replies : ∃ v r, S.viewerReply p h = some v ∧ S.revivedReply p h = some r ∧
    q = S.queryAt p os rt (v.getD S.viewerDefault) (r.getD none) h ∧
    t = buildCalls p (S.matchedOn p os rt (v.getD S.viewerDefault) (r.getD none) h)

theorem built_admitted {h t : History X K} {q : Query X} (done : S.built p os rt h = .ok (.ok q) t) : S.Admitted p os rt h q t := by
  rw [built_eq] at done
  by_cases valid : p.viewerId = 0
  · rw [ite_eq_left valid] at done; cases done
  rw [ite_eq_right valid] at done
  cases v : S.viewerReply p h with
  | none => rw [v] at done; cases done
  | some v' => cases r : S.revivedReply p h with
    | none => rw [v, r] at done; cases done
    | some r' =>
      rw [v, r] at done
      injection done with a b
      injection a with a
      exact ⟨valid, v', r', v, r, a.symm, b.symm⟩

/-- There is one such query. -/
theorem Admitted.built {h t : History X K} {q : Query X} (a : S.Admitted p os rt h q t) : S.built p os rt h = .ok (.ok q) t := by
  obtain ⟨valid, v, r, hv, hr, rfl, rfl⟩ := a
  rw [built_eq, ite_eq_right valid, hv, hr]

/-- **The in-network override.** The flag `in_network_only` of the query is set exactly if the request asks for it or the
profile in use has recommendations switched off. The profile in use is the default one after an error or 200 ms. What
the pipeline does with the flag is not said here. -/
theorem in_network {h t : History X K} {q : Query X} (a : S.Admitted p os rt h q t) :
    ∃ v, S.viewerReply p h = some v ∧ (q.inNetworkOnly = true ↔
      p.inNetworkOnly = true ∨ (v.getD S.viewerDefault).allowForYouRecommendations = some false) := by
  obtain ⟨-, v, r, hv, -, rfl, -⟩ := a
  exact ⟨v, hv, by simp [queryAt, queryOf, newArgs, NewArgs.query]⟩

/-- **The opt-out reaches the query if the profile answers in time.** -/
theorem opt_out_kept {h t : History X K} {q : Query X} (a : S.Admitted p os rt h q t) {ms : Nat} {late : Bool} {v : Entry.ViewerData}
    (reply : S.viewer p.viewerId (h ++ [.call (viewerCall p.viewerId)]) = .returns ms late (some v)) (time : ms < 200)
    (out : v.allowForYouRecommendations = some false) : q.inNetworkOnly = true := by
  obtain ⟨v', hv, e⟩ := in_network S p os rt a
  simp only [viewerReply, reply, Remote.within, time, true_or, ite_true, Option.some.injEq] at hv
  subst hv
  exact e.mpr (.inr out)

/-- **It does not with a slow or failed profile service.** If the default profile does not opt out, then the flag of the
query is that of the request. The answer that comes too late is not looked at. -/
theorem opt_out_lost {h t : History X K} {q : Query X} (a : S.Admitted p os rt h q t)
    (slow : S.viewerReply p h = some none) (default : S.viewerDefault.allowForYouRecommendations ≠ some false) :
    q.inNetworkOnly = p.inNetworkOnly := by
  obtain ⟨v', hv, e⟩ := in_network S p os rt a
  rw [slow] at hv
  cases hv
  cases c : p.inNetworkOnly <;> simp_all

/-- **`build` always comes back.** The two profile services may hang. -/
theorem build_returns (h : History X K) : (∃ r t, S.built p os rt h = .ok r t) ∨ ∃ t, S.built p os rt h = .panic t := by
  rw [built_eq]
  by_cases valid : p.viewerId = 0
  · exact .inl ⟨_, _, ite_eq_left valid⟩
  rw [ite_eq_right valid]
  cases S.viewerReply p h with
  | none => exact .inr ⟨_, rfl⟩
  | some v => cases S.revivedReply p h with
    | none => exact .inr ⟨_, rfl⟩
    | some r => exact .inl ⟨_, _, rfl⟩

/-- It succeeds if the viewer is not 0 and no profile client panics. -/
theorem build_succeeds (h : History X K) (valid : p.viewerId ≠ 0)
    (calm : ∀ ms late, S.viewer p.viewerId (h ++ [.call (viewerCall p.viewerId)]) ≠ .panics ms late)
    (calm' : ∀ ms late, S.revived p.viewerId (h ++ [.call (viewerCall p.viewerId), .call (revivedCall p.viewerId)]) ≠ .panics ms late) :
    ∃ q t, S.built p os rt h = .ok (.ok q) t := by
  have some_ {α : Type} (r : Remote (Option α)) (c : ∀ ms late, r ≠ .panics ms late) : ∃ a, r.within 200 = some a := by
    cases r with
    | panics ms late => exact absurd rfl (c ms late)
    | _ => exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := some_ _ calm
  obtain ⟨r, hr⟩ := some_ _ calm'
  rw [built_eq, ite_eq_right valid, show S.viewerReply p h = _ from hv, show S.revivedReply p h = _ from hr]
  exact ⟨_, _, rfl⟩

end

/-! ## 3. `get_for_you_feed` -/

/-- **What a feed is.** `r` is the answer of the pipeline and `s` the trace it left. `rest` is what `add_cards` made of
the selected items. -/
structure Blended (r : Answer X) (s : Option X) (f : Feed X) : Prop where
  items : ∃ (frame : Option Entry.Frame) (rest : List (FeedItem X)), f.items = withTrace frame rest ∧ Carded r.selected rest ∧
    (S.showsCards r.query = false → rest = r.selected) ∧
    ∀ g, frame = some g → S.showsTrace r.query = true ∧ s.isSome = true ∧ ∃ payload, g = Entry.cardFrame Entry.traceRoute payload 0
  trace : f.trace = if r.query.isUnderTheHoodRequest then s.map S.wireTrace else none

theorem addCards_carded (q : Query X) (items : List (FeedItem X)) {h t : History X K} {ys : List (FeedItem X)}
    (done : S.addCards q items h = .ok ys t) : Carded items ys := by
  unfold addCards at done
  split at done
  · obtain ⟨rfl, -⟩ := ok_pure.mp done; exact .refl _
  · obtain ⟨rs, _, _, -, done, -⟩ := ok_bind.mp done
    obtain ⟨rfl, -⟩ := ok_pure.mp done
    exact placed_carded S _ _ _ _

theorem finished_blended (r : Answer X) (s : Option X) {h t : History X K} {f : Feed X} (done : S.finished (r, s) h = .ok f t) :
    S.Blended r s f := by
  unfold finished at done
  obtain ⟨frame, t1, t2, traced, done, -⟩ := ok_bind.mp done
  have traced := beside_ok.mp traced
  obtain ⟨items, t3, t4, carded, done, -⟩ := ok_bind.mp done
  obtain ⟨rfl, -⟩ := ok_pure.mp done
  refine ⟨⟨frame, items, rfl, ?_, ?_, ?_⟩, ?_⟩
  · unfold cardBlock at carded
    split at carded
    · exact addCards_carded S _ _ carded
    · obtain ⟨rfl, -⟩ := ok_pure.mp carded; exact .refl _
  · intro off
    rw [cardBlock, off] at carded
    exact (ok_pure.mp carded).1.symm
  · rintro g rfl
    unfold traceBlock at traced
    cases e : (S.rendered r.query s).filter fun _ => S.showsTrace r.query with
    | none => rw [e] at traced; cases (ok_pure.mp traced).1
    | some x =>
      rw [e] at traced
      obtain ⟨e, shows⟩ := Option.filter_eq_some_iff.mp e
      refine ⟨shows, ?_, ?_⟩
      · simp only [rendered] at e
        split at e
        · obtain ⟨y, e, -⟩ := Option.map_eq_some_iff.mp e; rw [e]; rfl
        · cases e
      · unfold fetchTrace at traced
        obtain ⟨a, _, _, -, traced, -⟩ := ok_bind.mp traced
        cases a with
        | returns ms late a =>
          obtain ⟨e, -⟩ := ok_pure.mp traced
          obtain ⟨payload, -, e⟩ := Option.map_eq_some_iff.mp e
          exact ⟨payload, e.symm⟩
        | panics => cases traced
        | hangs => cases traced
  · simp only [rendered]
    cases r.query.isUnderTheHoodRequest <;> simp

/-- **What `get_for_you_feed` returns.** Either the user is one of the two test users, the feed is empty, and nothing was
called. Or the pipeline answered `r` for this query, and the feed is `r.selected` as `Blended` says. -/
theorem feed_blended (q : Query X) {h t : History X K} {f : Feed X} (done : S.feed q h = .ok f t) :
    (q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩ ∧ t = []) ∨
    (q.userId ∉ Entry.testUsers ∧ ∃ r t1 t2, S.stages q h = .ok r t1 ∧ t = t1 ++ .call summaryCall :: t2 ∧
      S.Blended r ((S.summary (h ++ t1 ++ [.call summaryCall])).map S.finishTrace) f) := by
  unfold feed at done
  split at done
  · rename_i m
    obtain ⟨rfl, rfl⟩ := ok_pure.mp done
    exact .inl ⟨m, rfl, rfl⟩
  · rename_i m
    obtain ⟨⟨r, s⟩, t1, t2, traced, done, rfl⟩ := ok_bind.mp done
    obtain ⟨r', t3, t4, ran, k, rfl⟩ := ok_bind.mp traced
    obtain ⟨s', t5, t6, seen, k, rfl⟩ := ok_bind.mp k
    obtain ⟨rfl, rfl⟩ := ok_observed.mp seen
    obtain ⟨pair, rfl⟩ := ok_pure.mp k
    injection pair with k1 k2
    subst k1
    refine .inr ⟨m, r', t3, t2, ran, by simp, ?_⟩
    have := finished_blended S _ _ done
    rw [← k2] at this
    exact this

/-- **entry-2.** The same for the text of `get_for_you_feed`. Whatever it returns is `Ok`. -/
theorem feed_text (n : Nat) (q : Query X) {h t : History X K} {v : V X} {outs : List (V X)}
    (done : run (S.world (n + 4)) Src.getForYouFeed [S.server, queryV q] h = .ok (v, outs) t) :
    ∃ f, v = .ok (feedV f) ∧
      ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩ ∧ t = []) ∨
       (q.userId ∉ Entry.testUsers ∧ ∃ r t1 t2, S.stages q h = .ok r t1 ∧ t = t1 ++ .call summaryCall :: t2 ∧
        S.Blended r ((S.summary (h ++ t1 ++ [.call summaryCall])).map S.finishTrace) f)) := by
  rw [feed_source] at done
  obtain ⟨f, t1, t2, run, e, rfl⟩ := ok_bind.mp done
  obtain ⟨pair, rfl⟩ := ok_pure.mp e
  injection pair with e1 e2
  rw [List.append_nil]
  exact ⟨f, e1.symm, feed_blended S q run⟩

/-! ### Nothing is left undefined

`.stuck` is what the evaluator gives for text or calls that it does not know. No request reaches it. -/

abbrev Total {E R α : Type} (m : M E R α) : Prop := ∀ h, m h ≠ .stuck

theorem Total.bind {E R α β : Type} {m : M E R α} {f : α → M E R β} (a : Total m) (b : ∀ x, Total (f x)) : Total (m >>= f) := by
  intro h
  have := a h
  simp only [bind_def, M.bind]
  cases e : m h with
  | ok x t =>
    have := b x (h ++ t)
    simp only
    cases k : f x (h ++ t) with
    | stuck => exact absurd k this
    | _ => simp [Out.after]
  | stuck => exact absurd e this
  | _ => simp

theorem Total.pure {E R α : Type} (a : α) : Total (Pure.pure a : M E R α) := fun _ e => by cases e
theorem Total.observed {α β : Type} (c : Call X) (f : α → β) (g : History X K → α) : Total (observed c f g) := fun _ e => by cases e

theorem Total.beside {E R α β : Type} {a : M E R α} {b : M E R β} (x : Total a) (y : Total b) : Total (beside a b) := by
  intro h
  have := x h
  simp only [ServerProof.beside]
  cases e : a h with
  | never t =>
    have := y (h ++ t)
    simp only
    cases k : b (h ++ t) with
    | stuck => exact absurd k this
    | _ => simp
  | stuck => exact absurd e this
  | _ => simp

theorem settle_total {α : Type} (limit : Nat) (d : α) (r : Remote (Option α)) : Total (settle limit d r : M (Event X K) Empty α) := by
  intro h
  rw [settle_eq]
  cases r.within limit <;> simp

theorem built_total (p : Entry.ProtoQuery) (os : List (String × String)) (rt : Entry.RequestType) : Total (S.built p os rt) := by
  intro h
  rcases S.build_returns p os rt h with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp

theorem ask_total (q : Query X) (bs : List (Nat × String)) : Total (S.askAll q bs) := by
  induction bs with
  | nil => exact .pure _
  | cons b bs ih =>
    refine .bind (.bind (.observed _ _ _) fun r => ?_) fun _ => .bind ih fun _ => .pure _
    cases r with
    | panics ms late => intro h; by_cases c : ms < 300 ∨ late = true <;> simp [settleCard, c, panic, pure_def]
    | _ => exact .pure _

theorem cards_total (q : Query X) (is : List (FeedItem X)) : Total (S.cardBlock q is) := by
  unfold cardBlock
  split
  · unfold addCards
    simp only
    split
    · exact .pure _
    · exact .bind (S.ask_total _ _) fun _ => .pure _
  · exact .pure _

theorem feed_total (runner : ∀ q, Total (S.stages q)) (q : Query X) : Total (S.feed q) := by
  unfold feed
  split
  · exact .pure _
  refine .bind (.bind (runner q) fun _ => .bind (.observed _ _ _) fun _ => .pure _) fun r =>
    .bind (.beside ?_ (S.cards_total _ _)) fun _ => .bind (S.cards_total _ _) fun _ => .pure _
  · unfold traceBlock
    cases (S.rendered r.1.query r.2).filter fun _ => S.showsTrace r.1.query with
    | none => exact .pure _
    | some x =>
      refine .bind (.observed _ _ _) fun a => ?_
      cases a with
      | returns => exact .pure _
      | panics => intro h; simp [panic]
      | hangs => intro h; simp [never]

/-- If the runner always has a meaning, so has every request: a response, a panic or no answer. -/
theorem serve_total (runner : ∀ q, Total (S.stages q)) (p : Option Entry.ProtoQuery) : Total (S.serve p) := by
  refine .bind ?_ fun a => ?_
  · cases p with
    | none => exact .pure _
    | some p => exact S.built_total _ _ _
  · cases a with
    | ok q => exact .bind (S.feed_total runner q) fun _ => .pure _
    | error e => exact .pure _

/-! ### When a feed comes back -/

/-- Jetfuel does not panic in time for a card, and answers the call for the trace frame at some moment. -/
structure Answers (q : Query X) : Prop where
  card : ∀ body h, (S.jetfuel Entry.headsRoute body q h).within 300 ≠ none
  trace : ∀ body h, ∃ ms late a, S.jetfuel Entry.traceRoute body q h = .returns ms late a

theorem ask_returns {q : Query X} (a : S.Answers q) (bs : List (Nat × String)) (h : History X K) : ∃ rs t, S.askAll q bs h = .ok rs t := by
  induction bs generalizing h with
  | nil => exact ⟨_, _, rfl⟩
  | cons b bs ih =>
    have one : ∃ r t, S.askCard q b.2 h = .ok r t := by
      have calm := a.card b.2 (h ++ [.call (jetfuelCall Entry.headsRoute b.2 q)])
      rw [askCard, bind_ok (observed_ok _ _ _), _root_.id]
      cases r : S.jetfuel Entry.headsRoute b.2 q (h ++ [.call (jetfuelCall Entry.headsRoute b.2 q)]) with
      | returns => exact ⟨_, _, rfl⟩
      | hangs => exact ⟨_, _, rfl⟩
      | panics ms late =>
        rw [r] at calm
        by_cases c : ms < 300 ∨ late = true
        · simp [Remote.within, c] at calm
        · simp only [settleCard, c, ite_false]; exact ⟨_, _, rfl⟩
    obtain ⟨r, t, one⟩ := one
    obtain ⟨rs, t', rest⟩ := ih (h ++ t)
    refine ⟨r :: rs, t ++ (t' ++ []), ?_⟩
    rw [askAll, bind_ok one, bind_ok rest]
    rfl

/-- **A feed comes back whenever the pipeline does**, for services that `Answers` describes. A card call may hang. -/
theorem feed_returns {q : Query X} {h t : History X K} {r : Answer X} (ran : S.stages q h = .ok r t) (a : S.Answers r.query) :
    ∃ f t', S.feed q h = .ok f t' := by
  rw [feed]
  by_cases m : q.userId ∈ Entry.testUsers
  · rw [ite_eq_left m]; exact ⟨_, _, rfl⟩
  rw [ite_eq_right m]
  have traced : S.traced q h = .ok (r, (S.summary (h ++ t ++ [.call summaryCall])).map S.finishTrace) (t ++ [.call summaryCall]) := by
    rw [traced, bind_ok ran, bind_ok (observed_ok _ _ _)]; rfl
  rw [bind_ok traced, finished]
  have frame : ∀ s h, ∃ f t, S.traceBlock r.query s h = .ok f t := by
    intro s h
    rw [traceBlock]
    cases (S.rendered r.query s).filter fun _ => S.showsTrace r.query with
    | none => exact ⟨_, _, rfl⟩
    | some x =>
      show ∃ f t, S.fetchTrace r.query x h = .ok f t
      obtain ⟨ms, late, b, e⟩ := a.trace (S.traceBody x) (h ++ [.call (jetfuelCall Entry.traceRoute (S.traceBody x) r.query)])
      rw [fetchTrace, bind_ok (observed_ok _ _ _), _root_.id, e]
      exact ⟨_, _, rfl⟩
  have cards : ∀ h, ∃ ys t, S.cardBlock r.query r.selected h = .ok ys t := by
    intro h
    rw [cardBlock]
    split
    · rw [addCards]
      simp only
      split
      · exact ⟨_, _, rfl⟩
      · obtain ⟨rs, t, e⟩ := S.ask_returns a (S.bodies (S.switches r.query).exactPostHeads (S.switches r.query).supplementaryFrame r.selected) h
        rw [bind_ok e]
        exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨f, t1, e1⟩ := frame ((S.summary (h ++ t ++ [.call summaryCall])).map S.finishTrace) (h ++ (t ++ [.call summaryCall]))
  obtain ⟨ys, t2, e2⟩ := cards (h ++ (t ++ [.call summaryCall]) ++ t1)
  dsimp only
  rw [bind_ok (beside_ok.mpr e1), bind_ok e2]
  exact ⟨_, _, rfl⟩

/-- It never hangs. -/
abbrev Settled {E R α : Type} (m : M E R α) : Prop := ∀ h t, m h ≠ .never t

theorem Settled.pure {E R α : Type} (a : α) : Settled (Pure.pure a : M E R α) := fun _ _ e => by cases e

theorem Settled.bind {E R α β : Type} {m : M E R α} {f : α → M E R β} (a : Settled m) (b : ∀ x, Settled (f x)) : Settled (m >>= f) := by
  intro h t
  simp only [bind_def, M.bind]
  cases e : m h with
  | ok x u =>
    simp only
    cases k : f x (h ++ u) with
    | never w => exact absurd k (b _ _ _)
    | _ => simp [Out.after]
  | never u => exact absurd e (a _ _)
  | _ => simp

theorem ask_settled (q : Query X) (bs : List (Nat × String)) : Settled (S.askAll q bs) := by
  induction bs with
  | nil => exact .pure _
  | cons b bs ih =>
    refine .bind (.bind (fun _ _ e => by cases e) fun r => ?_) fun _ => .bind ih fun _ => .pure _
    cases r with
    | panics ms late => intro h t; by_cases c : ms < 300 ∨ late = true <;> simp [settleCard, c, panic, pure_def]
    | _ => exact .pure _

/-- The cards always settle: each call has its limit. -/
theorem cards_settled (q : Query X) (is : List (FeedItem X)) : Settled (S.cardBlock q is) := by
  unfold cardBlock
  split
  · unfold addCards
    simp only
    split
    · exact .pure _
    · exact .bind (S.ask_settled _ _) fun _ => .pure _
  · exact .pure _

/-- **The call for the trace frame has no timeout.** If it hangs, then no response comes, although the feed is ready.
The cards still run beside it, so a card call that panics in time ends the request. Without one it hangs. -/
theorem hung_trace {q : Query X} {h t : History X K} {r : Answer X} {x : X} (real : q.userId ∉ Entry.testUsers) (ran : S.stages q h = .ok r t)
    (shows : S.showsTrace r.query = true) (left : S.summary (h ++ t ++ [.call summaryCall]) = some x)
    (hung : ∀ body h, S.jetfuel Entry.traceRoute body r.query h = .hangs) :
    ∃ t', S.feed q h = .never t' ∨ S.feed q h = .panic t' ∧ ∃ h' u, S.cardBlock r.query r.selected h' = .panic u := by
  have traced : S.traced q h = .ok (r, some (S.finishTrace x)) (t ++ [.call summaryCall]) := by
    rw [traced, bind_ok ran, bind_ok (observed_ok _ _ _), left]; rfl
  rw [feed, ite_eq_right real, bind_ok traced, finished]
  dsimp only
  rw [traceBlock, rendered, shows]
  simp only [Bool.true_or, ite_true, Option.map_some, Option.filter_some, fetchTrace]
  simp only [beside, bind_def, M.bind, observed, record, Out.after, _root_.id, hung, never]
  generalize g : h ++ _ ++ _ = h'
  have ends := S.cards_settled r.query r.selected h'
  have total := S.cards_total r.query r.selected h'
  cases e : S.cardBlock r.query r.selected h' with
  | panic u => exact ⟨_, .inr ⟨rfl, h', u, e⟩⟩
  | stuck => exact absurd e total
  | never u => exact absurd e (ends u)
  | _ => exact ⟨_, .inl rfl⟩

end Services

/-! ## 4. Admission -/

/-- A request without a query, or for viewer 0. It is refused before any call. -/
def Refused (p : Option Entry.ProtoQuery) (e : Entry.Status) (t : History X K) : Prop :=
  t = [] ∧ ((p = none ∧ e = .invalidArgument "query must be specified") ∨
    ∃ p', p = some p' ∧ p'.viewerId = 0 ∧ e = .invalidArgument "viewer_id must be specified")

theorem admitted_cases {S : Services X K} {p : Option Entry.ProtoQuery} {os : List (String × String)} {h t : History X K}
    {r : Except Entry.Status (Query X)} (done : S.admitted p os h = .ok r t) :
    (∃ e, r = .error e ∧ Refused p e t) ∨ ∃ p' q, p = some p' ∧ r = .ok q ∧ S.Admitted p' os .forYou h q t := by
  cases p with
  | none =>
    obtain ⟨rfl, rfl⟩ := ok_pure.mp done
    exact .inl ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | some p =>
    simp only [Services.admitted] at done
    cases r with
    | ok q => exact .inr ⟨p, q, rfl, rfl, S.built_admitted p os .forYou done⟩
    | error e =>
      rw [Services.built_eq] at done
      by_cases valid : p.viewerId = 0
      · rw [ite_eq_left valid] at done
        injection done with a b
        injection a with a
        exact .inl ⟨e, rfl, b.symm, .inr ⟨p, rfl, valid, a.symm⟩⟩
      · rw [ite_eq_right valid] at done
        cases v : S.viewerReply p h with
        | none => rw [v] at done; cases done
        | some v' => cases r : S.revivedReply p h with
          | none => rw [v, r] at done; cases done
          | some r' => rw [v, r] at done; injection done with a; cases a

end ServerProof
