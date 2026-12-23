import SharedTimelineProof.Feed
import SharedTimelineProof.Faces

/-!
From a gRPC request to the entries of the timeline, for components that share state.

`OutputProof.Linked.answered` needs `Site.Sound`, under which no component can read what another one wrote. `from_request` has the
same conclusion about the timeline from `Live.Sound`. It adds where the posts come from, and which user ids their entries have.
-/
namespace SharedTimeline
open ServerProof (V Query FeedItem Services Event requestV respondV statusV History tweets blended_tweets wrap64)
open HandlerProof WiringProof PathProof
open OutputProof (Outside run askedOf Own facesIn facesOf usersOf pageOf Row Placed)
open OutputProof.Linked (Held Rest linked settled)
open ReplyProof (Pair)
open ForYou

attribute [local irreducible] ServerProof.wrap64

variable {A : Type}

/-- **What the method answered**: the timeline `T`, encoded, or an internal error if the encoder fails. -/
def Encoded (S : Services (Held A) Built) (header : Held A) (T : V (Held A)) (v : V (Held A)) : Prop :=
  v = match S.serialize (.timeline T) with
    | some b => .ok (respondV header (ServerProof.urtMessage b))
    | none => .err (statusV .internal)

/-- **What the timeline `T` is**, for the feed `f`: the two cursors and between them one row for each item that gives one.
`lines` compares names, sort indexes, posts, frames and cursors with the model of `Entry.lean`. `posts` are those of the feed, all of
them and in its order. `falls` says that the sort indexes put the entries in this order too. `own` says which row is the one of
which post, and which accounts are in it. -/
structure Laid (U : Rest A) (S : Services (Held A) Built) (O : Outside (Held A)) (q : Query (Held A)) (f : ServerProof.Feed (Held A)) (T : V (Held A)) : Prop where
  laid : ∃ (orders acts : List (V (Held A))) (top bottom : V (Held A)) (rows : List (Row (Held A))),
    T = Outside.responseV (pageOf q.requestType) orders (top :: rows.map Row.v ++ [bottom]) acts ∧
    Own (askedOf S q).nonce (f.items.map U.reads.placed) rows ∧
    ((top :: rows.map Row.v ++ [bottom]).filterMap Outside.line).Pairwise (fun a b => b.sort < a.sort) ∧
    ∀ (client : Entry.Client) (context : Entry.Context),
      let model := Entry.timeline client O.now .home ((askedOf S q).input context) ((f.items.map U.reads.placed).map O.feedItem)
      (top :: rows.map Row.v ++ [bottom]).map Outside.line = model.entries.map (fun e => some (O.lineOf e)) ∧
      model.entries.filterMap Entry.Entry.focal = (tweets f.items).map Entry.i64

theorem laid (U : Rest A) (s : Live (Held A)) (O : Outside (Held A)) (q : Query (Held A)) (f : ServerProof.Feed (Held A)) {T : V (Held A)}
    (ran : run O.timelineFile OutputProof.Src.makeUrtTimeline ((askedOf (liveLinked U s).server q).args (f.items.map U.reads.placed)) = .ok T)
    (works : O.Works (askedOf (liveLinked U s).server q) (f.items.map U.reads.placed)) : Laid U (liveLinked U s).server O q f T := by
  obtain ⟨orders, acts, top, bottom, rows, ran', own⟩ := O.timeline_faces _ _ works
  obtain rfl : T = _ := by have := ran.symm.trans ran'; injection this
  have lines : ∀ (client : Entry.Client) (context : Entry.Context), (top :: rows.map Row.v ++ [bottom]).map Outside.line =
      (Entry.timeline client O.now .home ((askedOf (liveLinked U s).server q).input context) ((f.items.map U.reads.placed).map O.feedItem)).entries.map
        (fun e => some (O.lineOf e)) := by
    intro client context
    obtain ⟨_, entries, _, same, lines, -⟩ := O.timeline_run _ _ works client context
    have := ran.symm.trans same
    injection this with this
    rw [← Outside.response_entries this] at lines
    exact lines
  refine ⟨orders, acts, top, bottom, rows, rfl, own, ?_, fun client context => ⟨lines client context, ?_⟩⟩
  · have flat := congrArg (List.filterMap _root_.id) (lines OutputProof.Example.client .other)
    rw [List.filterMap_map, List.filterMap_map] at flat
    rw [show (top :: rows.map Row.v ++ [bottom]).filterMap Outside.line = _ from flat,
      show (_root_.id ∘ fun e => some (Outside.lineOf _ e)) = some ∘ Outside.lineOf _ from rfl, List.filterMap_eq_map, List.pairwise_map]
    exact Entry.timeline_strictly_descends ..
  · rw [Entry.timeline_posts, OutputProof.Reads.Faithful.shown_posts _ _ (OutputProof.Linked.linked_faithful U s.toSite).plain]

/-- **From a request to the timeline, with the shared cell.** `s` is any server with components that may see what others did.
`liveLinked` puts the two published conversions into it, and `InPhoenix` the two published bodies that share the cell.

If a URT method comes back, it refused the request, or there is a query `q`, a feed `f` and a timeline `T` with these properties:

1. `T` is what the text of `make_urt_timeline` gives for `f`, and the response is `T`, encoded;
2. the posts of `f` are those that For You selected, in that order;
3. each of them is a post that the text of `candidates_to_scored_posts` makes of a candidate that one run of Phoenix selected. The
   hydrator of that run found in the cell what the source of that run had left there (`Pair.Followed`);
4. if `T` has room for its sort indexes, it is laid out as `Laid` says. -/
theorem from_request (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Live (Held A)) (d : (liveLinked U s).Sound)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (P : Passes s) (e : Method) (urt : e = .urt ∨ e = .urtDebug)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : settled U h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) =
      .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h₁ t₁ T,
      let S := (liveLinked U s).server
      let O := U.outside (h ++ t)
      let items := f.items.map U.reads.placed
      S.feed q h₁ = .ok f t₁ ∧
      run O.timelineFile OutputProof.Src.makeUrtTimeline ((askedOf S q).args items) = .ok T ∧ Encoded S (e.header S meta_) T v ∧
      ((q.userId ∈ Entry.testUsers ∧ f.items = []) ∨
        q.userId ∉ Entry.testUsers ∧ ∃ u r, (liveLinked U s).ForYouDid h₁ q u r ∧ tweets f.items = tweets r.selected ∧ Sourced U K s h₁ r.query f) ∧
      (O.Works (askedOf S q) items ∨ O.checks = true ∧ (∀ x ∈ items, x.kind.Wide) ∧ items.length < 2 ^ 63 → Laid U S O q f T) := by
  have ran := OutputProof.Linked.settled_ok done
  rw [ran] at done
  rcases method_answers (liveLinked U s).server e n meta_ p os ran with a | ⟨p', q, f, t₀, t₁, t₂, g⟩
  · exact .inl a
  · right
    have blank := ReplyProof.adapt_blank e (liveLinked U s).server meta_ p' (ReplyProof.admitted_blank g.admitted)
    obtain ⟨shown, rfl⟩ : ServerProof.Rendered (liveLinked U s).server (e.header (liveLinked U s).server meta_) (e.adapt (liveLinked U s).server meta_ p' q) f (h ++ t₀ ++ t₁) v ∧
        t₂ = [.call (Services.timelineCall ((liveLinked U s).server.timelineArgs (e.adapt (liveLinked U s).server meta_ p' q) f))] := by
      rcases urt with rfl | rfl <;> exact g.shows_
    have calls := g.calls
    subst calls
    have fed := g.feed
    generalize e.adapt (liveLinked U s).server meta_ p' q = q at *
    rw [OutputProof.Linked.settled_call, OutputProof.Linked.converts_args] at done
    cases r : run (U.outside (h ++ (t₀ ++ t₁ ++ [.call (Services.timelineCall ((liveLinked U s).server.timelineArgs q f))]))).timelineFile
        OutputProof.Src.makeUrtTimeline ((askedOf (liveLinked U s).server q).args (f.items.map U.reads.placed)) with
    | panic => rw [r] at done; cases done
    | stuck => rw [r] at done; cases done
    | ok T =>
    have gives : (liveLinked U s).server.timeline ((liveLinked U s).server.timelineArgs q f)
        (h ++ t₀ ++ t₁ ++ [.call (Services.timelineCall ((liveLinked U s).server.timelineArgs q f))]) = .timeline T := by
      show Held.timeline (match U.converts _ _ with | .ok v => v | _ => .unit) = _
      rw [OutputProof.Linked.converts_args, show h ++ t₀ ++ t₁ ++ [.call (Services.timelineCall ((liveLinked U s).server.timelineArgs q f))] =
        h ++ (t₀ ++ t₁ ++ [.call (Services.timelineCall ((liveLinked U s).server.timelineArgs q f))]) by simp only [List.append_assoc], r]
    refine ⟨q, f, h ++ t₀, t₁, T, fed, r, ?_, ?_, fun room => laid U s _ q f r (OutputProof.Linked.worked _ _ _ r room)⟩
    · unfold Encoded
      simp only [ServerProof.Rendered, gives] at shown
      cases x : (liveLinked U s).server.serialize (.timeline T) <;> simp only [x] at shown ⊢ <;> exact shown
    · rcases Live.delivers d fed with ⟨user, rfl, -⟩ | ⟨user, u, r, _, did, -, b⟩
      · exact .inl ⟨user, rfl⟩
      · exact .inr ⟨user, u, r, did, blended_tweets b, from_phoenix U K s d J z P blank did b⟩

/-! ## The user ids in the entries -/

/-- **An account that wrote a post, as Thunder sent it.** `ThunderSource` casts the id to `u64`, the marshaller casts it back. -/
theorem same_account {a : Int} (h : -2 ^ 63 ≤ a ∧ a < 2 ^ 63) : wrap64 (ReplyProof.u64 a).toNat = a := by
  unfold wrap64 ReplyProof.u64 ReplyProof.two64
  rw [show (18446744073709551616 : Int) = 2 ^ 64 by decide]
  have := Int.emod_bmod a (2 ^ 64)
  simp only [Int.bmod_def] at *
  omega

/-- The row of a post. -/
theorem own_row {X : Type} {nonce : Option Nat} {xs : List (Placed X)} {rows : List (Row X)} (o : Own nonce xs rows) {x : Placed X} (m : x ∈ xs)
    {p : Entry.Post} (hx : x.kind = .post p) : ∃ w ∈ rows, w.id = (Entry.renderPost .home nonce p).id ∧ facesIn w.content = facesOf p := by
  induction o with
  | nil => cases m
  | none other _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact absurd hx (other p)
    · exact ih m
  | other other _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact absurd hx (other p)
    · obtain ⟨w, mw, r⟩ := ih m; exact ⟨w, List.mem_cons_of_mem _ mw, r⟩
  | post id faces _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · injection hx with hx; subst hx; exact ⟨_, List.mem_cons_self .., id, faces⟩
    · obtain ⟨w, mw, r⟩ := ih m; exact ⟨w, List.mem_cons_of_mem _ mw, r⟩

/-- What the entry of a post shows depends on the ids of its candidate, and on no score, name or frame. -/
theorem users_of_made (U : Rest A) (K : Knobs A) (s : Live (Held A)) (w : Query (Held A)) (x : Held A) (frame : Option Entry.Frame) :
    usersOf { madeOf U s w x with supplementaryFrame := frame } =
      if (pairOf U K).shown x = [] then none else some (((pairOf U K).shown x).map fun n => wrap64 n.toNat) := by
  have ids : ({ madeOf U s w x with supplementaryFrame := frame } : Entry.Post).followingRepliedUserIds = (U.reads.candidate x).followingRepliedUserIds := rfl
  rw [pair_shown, usersOf, ids]
  cases (U.reads.candidate x).followingRepliedUserIds with
  | nil => rfl
  | cons a as =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, ofInts, List.map_cons, reduceCtorEq, List.map_map]
    rfl

end SharedTimeline
