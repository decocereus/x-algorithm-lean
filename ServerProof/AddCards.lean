import ServerProof.Rows

/-! `heads_card::add_cards` as a whole. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-- A `for` loop runs its body once for each element. -/
theorem for_eq {X K : Type} (G : World X (Event X K)) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (p it b : Rs) (env env' : Env X)
    (vs : List (V X)) (h : eval G deep it env = pure (.list vs, env')) :
    seq G deep (.cons (.forE p it b) .nil) env = loop (Services.turn G deep p b) vs env' >>= fun env => pure (.unit, env) := by
  simp only [seq, eval, h, pure_bind, bind_assoc, ite_true]
  rfl

theorem each_pure {X E α : Type} {f : V X → Ev X E (V X)} (g h : α → V X) (e : ∀ a, f (g a) = pure (h a)) (as : List α) :
    each f (as.map g) = pure (as.map h) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, each, e, pure_bind, ih]

namespace Services
variable (S : Services X K)

/-- The bodies that `add_cards` sends, each with the index of its item. -/
def bodies (exact supplementary : Bool) (items : List (FeedItem X)) : List (Nat × String) :=
  items.zipIdx.filterMap fun b => (S.bodyOf exact supplementary b.1).map (b.2, ·)

theorem gather_bodies (exact supplementary : Bool) (bs : List (FeedItem X × Nat)) (s : List (Nat × String) × Nat) :
    (bs.foldl (S.gather exact supplementary) s).1 = s.1 ++ bs.filterMap fun b => (S.bodyOf exact supplementary b.1).map (b.2, ·) := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨⟨pos, i⟩, k⟩ := b
    cases i with
    | post p => cases h : S.bodyOf exact supplementary ⟨pos, .post p⟩ <;> simp [gather, h]
    | _ => simp [gather, bodyOf]

/-- The payloads that arrived, each with the index of its item. -/
def arrived (bs : List (Nat × String)) (rs : List Reply) : List (Nat × String) :=
  (bs.zip rs).filterMap fun b => b.2.payload?.map (b.1.1, ·)

theorem tally_cards (bs : List ((Nat × String) × Reply)) (s : Tally) :
    (bs.foldl tally s).cards = s.cards ++ bs.filterMap fun b => b.2.payload?.map (b.1.1, ·) := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨⟨i, b⟩, r⟩ := b
    cases r <;> simp [tally, Reply.payload?]

theorem arrived_index {exact supplementary : Bool} {items : List (FeedItem X)} {rs : List Reply} {c : Nat × String}
    (h : c ∈ arrived (S.bodies exact supplementary items) rs) : c.1 < items.length := by
  simp only [arrived, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, p, _, rfl⟩ := h
  have := (List.of_mem_zip hb).1
  simp only [bodies, List.mem_filterMap, Option.map_eq_some_iff] at this
  obtain ⟨a, ha, q, _, e⟩ := this
  have := List.mem_zipIdx ha
  simp only [← e]
  omega

/-- Where the cards go: on the posts, or in rows below them. -/
def placed (supplementary : Bool) (items : List (FeedItem X)) (cards : List (Nat × String)) : List (FeedItem X) :=
  if supplementary then cards.foldl attachAt items else (items.zipIdx.foldl layRow { cards }).rows

/-- `add_cards`. -/
def addCards (q : Query X) (items : List (FeedItem X)) : M (Event X K) Empty (List (FeedItem X)) :=
  let bs := S.bodies (S.switches q).exactPostHeads (S.switches q).supplementaryFrame items
  if bs = [] then pure items
  else S.askAll q bs >>= fun rs => pure (placed (S.switches q).supplementaryFrame items (arrived bs rs))

section
variable (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (q : Query X) (exact supplementary : Bool)
  (items : List (FeedItem X))

theorem start_step : seq (S.world n) deep (front 2 cardStmts)
      [("jetfuel_client", .obj "JetfuelClient"), ("query", queryV q), ("items", itemsV items)] =
    pure (.unit, [("supplementary", .bool (S.switches q).supplementaryFrame), ("exact", .bool (S.switches q).exactPostHeads),
      ("jetfuel_client", .obj "JetfuelClient"), ("query", queryV q), ("items", itemsV items)]) := by
  computes

theorem placement_step : seq (S.world n) deep (front 2 (back 2 cardStmts)) [("supplementary", .bool supplementary), ("exact", .bool exact),
      ("jetfuel_client", .obj "JetfuelClient"), ("query", queryV q), ("items", itemsV items)] =
    pure (.unit, gatherEnv q exact supplementary items ([], 0)) := by
  cases supplementary <;> computes

theorem gather_step : seq (S.world n) deep (front 1 (back 4 cardStmts)) (gatherEnv q exact supplementary items ([], 0)) =
    pure (.unit, gatherEnv q exact supplementary items (items.zipIdx.foldl (S.gather exact supplementary) ([], 0))) := by
  have text : front 1 (back 4 cardStmts) = .cons (.forE (loopPat cardStmts 4) (.mcall (.mcall (.var "items") "iter" .nil .nil)
    "enumerate" .nil .nil) (loopBody cardStmts 4)) .nil := by computes
  rw [text, for_eq _ _ _ _ _ _ _ ((items.zipIdx).map indexedV) (by rw [← enumerate_items]; computes),
    loop_eq (gatherEnv q exact supplementary items) indexedV (S.gather exact supplementary)
      (fun a b => S.gather_turn n deep q exact supplementary items b a), pure_bind]

variable (s : List (Nat × String) × Nat)

theorem none_step : seq (S.world n) deep (front 2 (back 5 cardStmts)) (gatherEnv q exact supplementary items s) =
    if s.1 = [] then exit (.unit, gatherEnv q exact supplementary items s)
    else pure (.unit, gatherEnv q exact supplementary items s) := by
  obtain ⟨bs, k⟩ := s
  cases bs <;> computes

def askEnv : Env X := ("start", .instant) :: ("view", .con "view" (queryV q)) :: gatherEnv q exact supplementary items s

theorem view_step : seq (S.world n) deep (front 2 (back 7 cardStmts)) (gatherEnv q exact supplementary items s) =
    pure (.unit, askEnv q exact supplementary items s) := by
  computes

/-- The closure that makes the requests. -/
def askClosure : Rs × Rs :=
  match front 1 (back 9 cardStmts) with
  | .cons (.letS _ _ (.field (.call _ (.cons (.mcall _ _ _ (.cons (.clos ps b) _)) _)) _) _) _ => (ps, b)
  | _ => (.nil, .nil)

theorem ask_one (b : Nat × String) : (orStuck (bindParams askClosure.1 [pairV b]) >>= fun b' =>
      eval (S.world n) deep askClosure.2 (b' ++ askEnv q exact supplementary items s) >>= fun r => pure r.1) = pure (askV q b) := by
  computes

theorem ask_step : seq (S.world n) deep (front 1 (back 9 cardStmts)) (askEnv q exact supplementary items s) =
    lift (S.askAll q s.1) >>= fun rs => pure (.unit, ("results", .list (rs.map Reply.toV)) :: askEnv q exact supplementary items s) := by
  have text : front 1 (back 9 cardStmts) = .cons (.letS (.var "results") .nil (.field (.call (.var "join_all")
    (.cons (.mcall (.mcall (.var "bodies") "iter" .nil .nil) "map" .nil (.cons (.clos askClosure.1 askClosure.2) .nil)) .nil)) "await") .nil) .nil := by
    computes
  have hidden : lookup "join_all" (askEnv q exact supplementary items s) = .none := by computes
  have found : lookup "bodies" (askEnv q exact supplementary items s) = .some (.list (s.1.map pairV)) := by computes
  have one := each_pure (f := fun w => orStuck (bindParams askClosure.1 [w]) >>= fun b' =>
      eval (S.world n) deep askClosure.2 (b' ++ askEnv q exact supplementary items s) >>= fun r => pure r.1)
    pairV (askV q) (S.ask_one n deep q exact supplementary items s) s.1
  have all := S.await_cards n q s.1
  simp only [world, base] at one all
  rw [text]
  runs [hidden, found, pureCall, one, all]

def heldEnv (rs : List Reply) : Env X := ("results", .list (rs.map Reply.toV)) :: askEnv q exact supplementary items s

variable (rs : List Reply)

theorem empty_step : seq (S.world n) deep (front 2 (back 10 cardStmts)) (heldEnv q exact supplementary items s rs) =
    pure (.unit, tallyEnv (heldEnv q exact supplementary items s rs) {}) := by
  computes

theorem tally_step : seq (S.world n) deep (front 1 (back 12 cardStmts)) (tallyEnv (heldEnv q exact supplementary items s rs) {}) =
    pure (.unit, tallyEnv (heldEnv q exact supplementary items s rs) ((s.1.zip rs).foldl tally {})) := by
  have text : front 1 (back 12 cardStmts) = .cons (.forE (loopPat cardStmts 12) (.mcall (.mcall (.var "bodies") "into_iter" .nil .nil)
    "zip" .nil (.cons (.var "results") .nil)) (loopBody cardStmts 12)) .nil := by computes
  rw [text, for_eq _ _ _ _ _ _ _ ((s.1.zip rs).map answeredV) (by rw [← zip_replies]; computes),
    loop_eq (tallyEnv (heldEnv q exact supplementary items s rs)) answeredV tally (fun a b => S.tally_turn n deep _ b a), pure_bind]

variable (t : Tally)

theorem log_step : seq (S.world n) deep (front 6 (back 13 cardStmts)) (tallyEnv (heldEnv q exact supplementary items s rs) t) =
    pure (.unit, tallyEnv (heldEnv q exact supplementary items s rs) t) := by
  obtain ⟨_, _, _, _, f⟩ := t
  cases f <;> computes

def lateMid : Env X := (tallyEnv (heldEnv q exact supplementary [] s rs) t).dropLast

theorem late : tallyEnv (heldEnv q exact supplementary items s rs) t = lateEnv (lateMid q exact supplementary s rs t) items := by computes

theorem attach_loop (mid : Env X) (h : lookup "items" mid = .none) (free : lookup "card_frame" mid = .none) (cs : List (Nat × String))
    (len : ∀ c ∈ cs, c.1 < items.length) :
    loop (turn (S.world (n + 1)) deep (loopPat attachStmts 0) (loopBody attachStmts 0)) (cs.map pairV) (lateEnv mid items) =
      pure (lateEnv mid (cs.foldl attachAt items)) := by
  induction cs generalizing items with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, loop, List.foldl_cons]
    rw [S.attach_turn n deep mid items h free c (len c (by simp)), pure_bind]
    exact ih _ fun c' m => by simpa [attachAt] using len c' (by simp [m])

theorem attach_step (len : ∀ c ∈ t.cards, c.1 < items.length) :
    seq (S.world (n + 1)) deep (front 1 (back 19 cardStmts)) (tallyEnv (heldEnv q exact true items s rs) t) =
      exit (.unit, lateEnv (lateMid q exact true s rs t) (t.cards.foldl attachAt items)) := by
  have text : front 1 (back 19 cardStmts) = .cons (.ite (.var "supplementary") (.blk (.cons (.forE (loopPat attachStmts 0) (.var "cards")
    (loopBody attachStmts 0)) (.cons (.semi (.ret (.tup .nil))) .nil))) (.tup .nil)) .nil := by computes
  have yes : lookup "supplementary" (lateEnv (lateMid q exact true s rs t) items) = .some (.bool true) := by computes
  have cards : lookup "cards" (lateEnv (lateMid q exact true s rs t) items) = .some (.list (t.cards.map pairV)) := by computes
  have all := for_eq (S.world (n + 1)) deep (loopPat attachStmts 0) (.var "cards") (loopBody attachStmts 0)
    (lateEnv (lateMid q exact true s rs t) items) (lateEnv (lateMid q exact true s rs t) items) (t.cards.map pairV) (by simp only [eval, cards, orStuck_some, pure_bind])
  rw [S.attach_loop n deep items _ (by computes) (by computes) t.cards len, pure_bind] at all
  have both : seq (S.world (n + 1)) deep (.cons (.forE (loopPat attachStmts 0) (.var "cards") (loopBody attachStmts 0))
      (.cons (.semi (.ret (.tup .nil))) .nil)) (lateEnv (lateMid q exact true s rs t) items) =
      exit (.unit, lateEnv (lateMid q exact true s rs t) (t.cards.foldl attachAt items)) := by
    rw [seq_split _ _ 1 _ _ (by simp [back]) (by simp [back]) (by decide)]
    simp only [front, all, pure_bind]
    rfl
  rw [late, text]
  generalize Rs.cons (.forE (loopPat attachStmts 0) (.var "cards") (loopBody attachStmts 0)) (.cons (.semi (.ret (.tup .nil))) .nil) = ss at both
  simp only [seq, eval, yes, orStuck_some, pure_bind, ite_true, both, exit_bind]

theorem keep_step : seq (S.world n) deep (front 1 (back 19 cardStmts)) (tallyEnv (heldEnv q exact false items s rs) t) =
    pure (.unit, tallyEnv (heldEnv q exact false items s rs) t) := by
  computes

theorem rows_step : seq (S.world (n + 1)) deep (back 20 cardStmts) (tallyEnv (heldEnv q exact false items s rs) t) =
    pure (.unit, rowEnv (lateEnv (lateMid q exact false s rs t) (items.zipIdx.foldl layRow { cards := t.cards }).rows)
      (items.zipIdx.foldl layRow { cards := t.cards })) := by
  have before : seq (S.world (n + 1)) deep (front 3 (back 20 cardStmts)) (tallyEnv (heldEnv q exact false items s rs) t) =
      pure (.unit, rowEnv (lateEnv (lateMid q exact false s rs t) items) { cards := t.cards }) := by computes
  have text : front 1 (back 23 cardStmts) = .cons (.forE (loopPat cardStmts 23) (.mcall (.mcall (.call (.var "mem::take")
    (.cons (.var "items") .nil)) "into_iter" .nil .nil) "enumerate" .nil .nil) (loopBody cardStmts 23)) .nil := by computes
  have all := for_eq (S.world (n + 1)) deep (loopPat cardStmts 23) (.mcall (.mcall (.call (.var "mem::take")
    (.cons (.var "items") .nil)) "into_iter" .nil .nil) "enumerate" .nil .nil) (loopBody cardStmts 23)
    (rowEnv (lateEnv (lateMid q exact false s rs t) items) { cards := t.cards })
    (rowEnv (lateEnv (lateMid q exact false s rs t) []) { cards := t.cards }) (items.zipIdx.map indexedV)
    (by rw [← enumerate_items]; computes)
  rw [← text, loop_eq (rowEnv (lateEnv (lateMid q exact false s rs t) [])) indexedV layRow
    (fun a b => S.row_turn n deep _ (by computes) b a), pure_bind] at all
  have after (r : Rows X) : seq (S.world (n + 1)) deep (back 24 cardStmts) (rowEnv (lateEnv (lateMid q exact false s rs t) []) r) =
      pure (.unit, rowEnv (lateEnv (lateMid q exact false s rs t) r.rows) r) := by computes
  rw [seq_split _ _ 3 _ _ (by decide) (by decide) (by decide), before, pure_bind,
    show back 3 (back 20 cardStmts) = back 23 cardStmts by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), all, pure_bind,
    show back 1 (back 23 cardStmts) = back 24 cardStmts by decide, after]

/-- The statements after the first loop, run to the end or to a `return`. -/
theorem rest_step (items : List (FeedItem X)) (k : Nat) :
    let bs := S.bodies exact supplementary items
    (catching (seq (S.world (n + 1)) deep (back 5 cardStmts) (gatherEnv q exact supplementary items (bs, k)) >>= fun r =>
        pure (r.1, leave 3 r.2)) >>= fun r => orStuck (lookup "items" (leave 3 r.2)) >>= fun w => pure (r.1, [w]) :
      M (Event X K) Empty (V X × List (V X))) =
    (if bs = [] then pure items
      else S.askAll q bs >>= fun rs => pure (placed supplementary items (arrived bs rs))) >>= fun is => pure (.unit, [itemsV is]) := by
  intro bs
  rw [seq_split _ _ 2 _ _ (by decide) (by decide) (by decide), none_step]
  by_cases e : bs = []
  · simp only [e, ite_true, exit_bind, catching_exit, pure_bind]
    rfl
  simp only [e, ite_false, pure_bind]
  rw [show back 2 (back 5 cardStmts) = back 7 cardStmts by decide,
    seq_split _ _ 2 _ _ (by decide) (by decide) (by decide), view_step, pure_bind,
    show back 2 (back 7 cardStmts) = back 9 cardStmts by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), ask_step]
  simp only [bind_assoc, pure_bind, catching_lift, lift_self]
  refine step_congr rfl fun rs => ?_
  have cards : ((bs.zip rs).foldl tally {}).cards = arrived bs rs := by rw [tally_cards]; rfl
  rw [show back 1 (back 9 cardStmts) = back 10 cardStmts by decide,
    seq_split _ _ 2 _ _ (by decide) (by decide) (by decide)]
  have empty := S.empty_step (n + 1) deep q exact supplementary items (bs, k) rs
  have counted := S.tally_step (n + 1) deep q exact supplementary items (bs, k) rs
  have logged := S.log_step (n + 1) deep q exact supplementary items (bs, k) rs ((bs.zip rs).foldl tally {})
  rw [heldEnv] at empty
  rw [empty, pure_bind, show back 2 (back 10 cardStmts) = back 12 cardStmts by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide)]
  simp only
  rw [← heldEnv, counted, pure_bind, show back 1 (back 12 cardStmts) = back 13 cardStmts by decide,
    seq_split _ _ 6 _ _ (by decide) (by decide) (by decide)]
  simp only
  rw [logged, pure_bind, show back 6 (back 13 cardStmts) = back 19 cardStmts by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide)]
  simp only
  cases supplementary with
  | true =>
    rw [S.attach_step n deep q exact items (bs, k) rs _ (by rw [cards]; exact fun c => S.arrived_index)]
    simp only [exit_bind, catching_exit, pure_bind, cards, placed, ite_true]
    rfl
  | false =>
    rw [keep_step, pure_bind, show back 1 (back 19 cardStmts) = back 20 cardStmts by decide, rows_step]
    simp only [pure_bind, catching_pure, cards, placed, Bool.false_eq_true, ite_false]
    rfl

end

/-- **`add_cards`**, from its text. -/
theorem add_cards_source (n : Nat) (q : Query X) (items : List (FeedItem X)) :
    run (S.world (n + 1)) Src.addCards [.obj "JetfuelClient", queryV q, itemsV items] =
      S.addCards q items >>= fun is => pure (.unit, [itemsV is]) := by
  have text : ∃ m r, Src.addCards = .fn m cardParams r (.blk cardStmts) := ⟨_, _, rfl⟩
  have ps : params cardParams [.obj "JetfuelClient", queryV q, itemsV items] =
    .some [("jetfuel_client", .obj "JetfuelClient"), ("query", queryV q), ("items", itemsV items)] := by computes
  have muts : mutParams cardParams = ["items"] := by computes
  obtain ⟨m, r, text⟩ := text
  rw [text]
  simp only [run, ps, muts, evalN, eval]
  rw [seq_split _ _ 2 _ _ (by decide) (by decide) (by decide), start_step, pure_bind,
    seq_split _ _ 2 _ _ (by decide) (by decide) (by decide), placement_step, pure_bind,
    show back 2 (back 2 cardStmts) = back 4 cardStmts by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), gather_step, pure_bind,
    show back 1 (back 4 cardStmts) = back 5 cardStmts by decide]
  have bodies_eq := S.gather_bodies (S.switches q).exactPostHeads (S.switches q).supplementaryFrame items.zipIdx ([], 0)
  simp only [List.nil_append] at bodies_eq
  have rest := S.rest_step n (evalN (S.world (n + 1)) 1) q (S.switches q).exactPostHeads (S.switches q).supplementaryFrame items
    (items.zipIdx.foldl (S.gather (S.switches q).exactPostHeads (S.switches q).supplementaryFrame) ([], 0)).2
  simp only [bodies, ← bodies_eq] at rest
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, addCards, bodies, ← bodies_eq]
  refine Eq.trans ?_ rest
  refine step_congr rfl fun r => ?_
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  cases lookup "items" (leave 3 r.2) <;> rfl

end Services
end ServerProof
