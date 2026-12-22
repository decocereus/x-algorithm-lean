import ServerProof.AddCards

/-! `ForYouFeedServer::get_for_you_feed`, run from its text. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-- `ForYouFeedOutput`. -/
structure Feed (X : Type) where
  items : List (FeedItem X)
  trace : Option X

def feedV (f : Feed X) : V X := .struct "ForYouFeedOutput" [("items", itemsV f.items), ("pipeline_trace", traceV f.trace)]

namespace Services
variable (S : Services X K)

/-- `show_frame`. -/
def showsTrace (q : Query X) : Bool :=
  (S.switches q).underTheHoodFrame && (S.switches q).underTheHood &&
    (!(S.switches q).underTheHoodSetting || q.underTheHoodSettingEnabled) && !q.underTheHoodTraceLimited && S.visible q

/-- `rendered`: the trace as the response has it. -/
def rendered (q : Query X) (t : Option X) : Option X :=
  if S.showsTrace q || q.isUnderTheHoodRequest then t.map S.wireTrace else none

/-- The first of the two joined blocks. -/
def traceBlock (q : Query X) (t : Option X) : M (Event X K) Empty (Option Entry.Frame) :=
  match (S.rendered q t).filter fun _ => S.showsTrace q with
  | some x => S.fetchTrace q x
  | none => pure none

/-- The second. -/
def cardBlock (q : Query X) (items : List (FeedItem X)) : M (Event X K) Empty (List (FeedItem X)) :=
  if S.showsCards q then S.addCards q items else pure items

/-- The trace frame goes to position 0 of the list. -/
def withTrace : Option Entry.Frame → List (FeedItem X) → List (FeedItem X)
  | some f, items => { position := 0, item := .frame f } :: items
  | none, items => items

/-- What happens after the pipeline. -/
def finished (r : Answer X × Option X) : M (Event X K) Empty (Feed X) := do
  let frame ← beside (S.traceBlock r.1.query r.2) (S.cardBlock r.1.query r.1.selected)
  let items ← S.cardBlock r.1.query r.1.selected
  return ⟨withTrace frame items, if r.1.query.isUnderTheHoodRequest then S.rendered r.1.query r.2 else none⟩

/-- `get_for_you_feed`. -/
def feed (q : Query X) : M (Event X K) Empty (Feed X) :=
  if q.userId ∈ Entry.testUsers then pure ⟨[], none⟩ else S.traced q >>= S.finished

def feedBody : Rs := match Src.getForYouFeed with | .fn _ _ _ (.blk b) => b | _ => .nil
def feedParams : Rs := match Src.getForYouFeed with | .fn _ ps _ _ => ps | _ => .nil

section
variable (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (q : Query X) (r : Answer X) (t : Option X)

def callEnv : Env X := [("self", S.server), ("query", queryV q)]
def answerEnv : Env X := ("trace", traceV t) :: ("result", answerV r) :: S.callEnv q

theorem test_step : seq (S.world n) deep (front 1 feedBody) (S.callEnv q) =
    if q.userId ∈ Entry.testUsers then exit (.ok (feedV ⟨[], none⟩), S.callEnv q) else pure (.unit, S.callEnv q) := by
  obtain ⟨fs, h⟩ := opened q
  have c : [V.nat 123, V.nat 234].any (isNat (X := X) q.userId) = Decidable.decide (q.userId ∈ Entry.testUsers) := by
    simp only [Entry.testUsers, List.any_cons, List.any_nil, isNat, Bool.or_false, List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or]
    congr 1 <;> exact (Bool.beq_comm ..)
  runs [front, feedBody, Src.getForYouFeed, callEnv, h.eq, h.user, test_users, pureCall, c]
  by_cases e : q.userId ∈ Entry.testUsers <;> runs [e, feedV, itemsV, List.map_nil, traceV]

theorem run_step : seq (S.world (n + 4)) deep (front 2 (back 1 feedBody)) (S.callEnv q) =
    lift (S.traced q) >>= fun r => pure (.unit, S.answerEnv q r.1 r.2) := by
  have call := (S.reach_text (n + 3) pipeline "execute_traced" [queryV q] Src.executeTraced rfl).trans (S.traced_source n q)
  obtain ⟨fs, h⟩ := opened q
  rw [h.eq] at call
  runs [front, back, feedBody, Src.getForYouFeed, callEnv, h.eq, server, remote, pureCall, show S.reach (n + 4) _ = _ from call, gives,
    tracedV, answerEnv]

def shownEnv : Env X := ("items", itemsV r.selected) :: ("rendered", traceV (S.rendered r.query t)) ::
  ("show_frame", .bool (S.showsTrace r.query)) :: S.answerEnv q r t

theorem shown_step : seq (S.world (n + 1)) deep (front 3 (back 3 feedBody)) (S.answerEnv q r t) = pure (.unit, S.shownEnv q r t) := by
  obtain ⟨fs, h⟩ := opened r.query
  have call := (S.reach_text n .unit "under_the_hood::is_viewer_visible_request" [queryV r.query] Src.isViewerVisible rfl).trans (S.visible_source n _)
  rw [h.eq] at call
  runs [front, back, feedBody, Src.getForYouFeed, answerEnv, callEnv, h.eq, h.params, h.setting, h.limited, h.hood, pureCall, Flags.get, call,
    and_pure, or_pure]
  have shown : ((S.flags r.query.params.x).flags.underTheHoodFrame && (S.flags r.query.params.x).flags.underTheHood &&
    (!(S.flags r.query.params.x).flags.underTheHoodSetting || r.query.underTheHoodSettingEnabled) &&
    !r.query.underTheHoodTraceLimited && S.visible r.query) = S.showsTrace r.query := rfl
  by_cases c : (S.showsTrace r.query || r.query.isUnderTheHoodRequest) = true
  · cases t <;> runs [shown, c, traceV, pureCall, shownEnv, answerEnv, callEnv, rendered, h.eq]
  · runs [shown, c, traceV, shownEnv, answerEnv, callEnv, rendered, h.eq]

/-- The body of the `async` block that statement `k` names. -/
def asyncText (k : Nat) : Rs := match back k feedBody with | .cons (.letS _ _ (.call _ b) _) _ => b | _ => .nil

/-- The variables after the pipeline, with the items as they are now. -/
def itemsEnv (is : List (FeedItem X)) : Env X := ("items", itemsV is) :: ("rendered", traceV (S.rendered r.query t)) ::
  ("show_frame", .bool (S.showsTrace r.query)) :: S.answerEnv q r t

theorem trace_block : (catching (evalN (S.world (n + 1)) 1 (asyncText 6) (S.itemsEnv q r t r.selected)) : Ev X (Event X K) (V X × Env X)) =
    lift (S.traceBlock r.query t) >>= fun f => pure (frameV? f, S.itemsEnv q r t r.selected) := by
  obtain ⟨fs, h⟩ := opened r.query
  have fetch (x : X) := (S.reach_text n .unit "under_the_hood::trace_frame" [.obj "JetfuelClient", queryV r.query, .ext x]
    Src.traceFrame rfl).trans (S.trace_frame_source n _ x)
  simp only [h.eq] at fetch
  have some_ (x : X) : traceV (some x) = .some (.ext x) := rfl
  have none_ : traceV (none : Option X) = .none := rfl
  cases e : S.rendered r.query t with
  | none => runs [asyncText, back, feedBody, Src.getForYouFeed, itemsEnv, e, none_, traceBlock, Option.filter_none, frameV?, pureCall]
  | some x =>
    cases c : S.showsTrace r.query <;>
      runs [asyncText, back, feedBody, Src.getForYouFeed, itemsEnv, e, c, some_, none_, traceBlock, Option.filter_some, frameV?, pureCall,
        answerEnv, callEnv, h.eq, server, fetch, gives, remote]

theorem card_block (tf : V X) : (catching (evalN (S.world (n + 2)) 1 (asyncText 7) (("trace_frame", tf) :: S.itemsEnv q r t r.selected)) :
      Ev X (Event X K) (V X × Env X)) =
    lift (S.cardBlock r.query r.selected) >>= fun is => pure (.unit, ("trace_frame", tf) :: S.itemsEnv q r t is) := by
  obtain ⟨fs, h⟩ := opened r.query
  have shows := (S.reach_text (n + 1) .unit "heads_card::shows" [queryV r.query] Src.shows rfl).trans (S.shows_source n _)
  have cards := (S.reach_text (n + 1) .unit "heads_card::add_cards" [.obj "JetfuelClient", queryV r.query, itemsV r.selected]
    Src.addCards rfl).trans (S.add_cards_source n _ _)
  rw [h.eq] at shows cards
  cases c : S.showsCards r.query <;>
    runs [asyncText, back, feedBody, Src.getForYouFeed, itemsEnv, answerEnv, callEnv, h.eq, server, show S.reach (n + 2) _ = _ from shows,
      show S.reach (n + 2) _ = _ from cards, c, cardBlock, pureCall, remote]

/-- The variables with the two blocks. -/
def blockEnv (is : List (FeedItem X)) : Env X :=
  ("heads_cards", .block (asyncText 7) 8) :: ("trace_frame", .block (asyncText 6) 7) :: S.itemsEnv q r t is

theorem blocks_step : seq (S.world n) deep (front 2 (back 6 feedBody)) (S.shownEnv q r t) = pure (.unit, S.blockEnv q r t r.selected) := by
  computes

theorem join_blocks : seq (S.world (n + 2)) (evalN (S.world (n + 2)) 1) (front 1 (back 8 feedBody)) (S.blockEnv q r t r.selected) =
    lift (beside (S.traceBlock r.query t) (S.cardBlock r.query r.selected)) >>= fun f => lift (S.cardBlock r.query r.selected) >>= fun is =>
      pure (.unit, ("trace_frame", frameV? f) :: S.blockEnv q r t is) := by
  have text : front 1 (back 8 feedBody) = .cons (.letS (.tup (.cons (.var "trace_frame") (.cons (.tup .nil) .nil))) .nil
    (.call (.var "tokio::join!") (.cons (.var "trace_frame") (.cons (.var "heads_cards") .nil))) .nil) .nil := by computes
  have one := S.trace_block (n + 1) q r t
  have two := S.card_block n q r t (.block (asyncText 6) 7)
  rw [text]
  simp only [itemsEnv, answerEnv, callEnv, evalN, world, base] at one two
  runs [List.take_succ_cons, blockEnv, itemsEnv, answerEnv, callEnv, show S.reach (n + 2) = S.reach (n + 1 + 1) from rfl, one, two]

theorem insert_step (f : Option Entry.Frame) (is : List (FeedItem X)) :
    seq (S.world n) deep (back 9 feedBody) (("trace_frame", frameV? f) :: S.blockEnv q r t is) =
      pure (.ok (feedV ⟨withTrace f is, if r.query.isUnderTheHoodRequest then S.rendered r.query t else none⟩),
        ("trace_frame", frameV? f) :: S.blockEnv q r t (withTrace f is)) := by
  obtain ⟨fs, h⟩ := opened r.query
  cases f <;> cases e : S.rendered r.query t <;> cases c : r.query.isUnderTheHoodRequest <;>
    (runs [back, feedBody, Src.getForYouFeed, blockEnv, itemsEnv, answerEnv, callEnv, frameV?, traceV, h.eq, h.hood, e, c, feedV, withTrace,
      itemsV, List.map_cons, change, innerV, Nat.zero_le]; try rfl)

end

/-- `Result<ForYouFeedOutput, Status>`, which is always `Ok`. -/
theorem feed_source (n : Nat) (q : Query X) :
    run (S.world (n + 4)) Src.getForYouFeed [S.server, queryV q] = gives (fun f => .ok (feedV f)) (S.feed q) := by
  have text : ∃ m r, Src.getForYouFeed = .fn m feedParams r (.blk feedBody) := ⟨_, _, rfl⟩
  have ps : params feedParams [S.server, queryV q] = .some (S.callEnv q) := by computes
  have none : mutParams feedParams = [] := by computes
  obtain ⟨m, r, text⟩ := text
  rw [text]
  simp only [run, ps, none, show evalN (S.world (n + 4)) 2 = eval (S.world (n + 4)) (evalN (S.world (n + 4)) 1) from rfl, eval]
  rw [seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), test_step]
  by_cases h : q.userId ∈ Entry.testUsers
  · runs [h, feed, gives]
  simp only [h, ite_false, pure_bind]
  rw [seq_split _ _ 2 _ _ (by decide) (by decide) (by decide), run_step]
  simp only [bind_assoc, pure_bind]
  simp only [feed, h, ite_false, gives, bind_assoc, catching_lift, lift_self]
  refine step_congr rfl fun ⟨r, t⟩ => ?_
  have shown := S.shown_step (n + 3) (evalN (S.world (n + 4)) 1) q r t
  have joined := S.join_blocks (n + 2) q r t
  simp only
  rw [show back 2 (back 1 feedBody) = back 3 feedBody by decide,
    seq_split _ _ 3 _ _ (by decide) (by decide) (by decide), shown, pure_bind,
    show back 3 (back 3 feedBody) = back 6 feedBody by decide,
    seq_split _ _ 2 _ _ (by decide) (by decide) (by decide), blocks_step, pure_bind,
    show back 2 (back 6 feedBody) = back 8 feedBody by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), joined,
    show back 1 (back 8 feedBody) = back 9 feedBody by decide]
  simp only [bind_assoc, pure_bind, insert_step, catching_lift, lift_self, catching_pure, finished, List.mapM_nil, orStuck_some,
    Option.pure_def]

end Services
end ServerProof
