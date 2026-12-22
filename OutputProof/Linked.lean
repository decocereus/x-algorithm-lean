import OutputProof.Example
import OutputProof.Joined

/-!
The For You server with both conversions run from their text.

`ForYouPath` takes `candidates_to_scored_posts` and `make_urt_timeline` as functions without a meaning. `linked` puts the two
texts into any server, whatever its components, clients and services do. `Rest` lists what the texts call and do not define.
So nothing is assumed about the two functions: `linked_faithful` proves what `OutputProof.Joined` needs.

The functions of `ForYouPath` always give a value, but the text of `make_urt_timeline` may panic. `settled` is the method with
that panic. `answered` is about `settled`.

At the end the kernel runs a request to `get_for_you_feed_urt` through both pipelines and both conversions.
-/
namespace OutputProof.Linked
open Bridge (Rs)
open ServerProof (V Query FeedItem Services Event queryV itemsV asItems requestV respondV statusV History never tweets Rendered blended_tweets)
open HandlerProof WiringProof PathProof PathProof.Site
open ForYou
variable {X : Type}

/-- What the servers pass on unread. `A` is whatever else unpublished crates hold. -/
inductive Held (A : Type)
  | candidate (c : Entry.Candidate)
  | post (p : Entry.Post)
  | carousel (ps : List Entry.Post)
  | timeline (v : V (Held A))
  | other (a : A)

/-- What the two texts call and do not define. -/
structure Rest (A : Type) where
  /-- `safety_label_to_proto` -/
  label : Int → Option Int
  /-- The fields of an item that the server passes on without reading it. -/
  kind : A → Kind (Held A)
  /-- The clock, the encoder of cursors and the other functions of `Outside`, at that moment of the request. -/
  outside : History (Held A) Built → Outside (Held A)

variable {A : Type}

/-- `Item::Post` is read by the server itself, so an unread item is never one. -/
def Rest.reads (U : Rest A) : Reads (Held A) where
  candidate | .candidate c => c | _ => { tweetId := 0 }
  label := U.label
  kind | .carousel ps => .carousel ps | .other a => (match U.kind a with | .post _ => .unset | k => k) | _ => .unset
  outside := U.outside
  timeline | .timeline v => v | _ => .unit

/-- What the text of `make_urt_timeline` gives for the arguments of the server, with the items opened. -/
def Rest.converts (U : Rest A) (h : History (Held A) Built) : List (V (Held A)) → Ans (Held A)
  | is :: rest => match asItems is with
    | some is => run (U.outside h).timelineFile Src.makeUrtTimeline (.list ((is.map U.reads.placed).map Placed.v) :: rest)
    | none => .stuck
  | [] => .stuck

/-- What the text of `candidates_to_scored_posts` gives, by `posts_from_text`. A value that is no candidate reads as post 0. -/
def Rest.posts (U : Rest A) (S : Services (Held A) Built) (q : Query (Held A)) (xs : List (Held A)) : List Entry.Post :=
  xs.map fun x => Entry.toPost (entryQuery S q) U.label (U.reads.candidate x)

/-- **Any server, with the two texts in it.** Where the text of the timeline gives nothing, the value here has no meaning.
`settled` does not let it through. -/
def linked (U : Rest A) (s : Site (Held A)) : Site (Held A) := { s with
  servers := { s.servers with
    base := { s.servers.base with timeline := fun args h => .timeline (match U.converts h args with | .ok v => v | _ => .unit) }
    posts := fun q xs => (U.posts s.servers.base q xs).map .post }
  post := fun | .post p => p | _ => {}
  carousel := fun xs => .carousel (xs.map fun | .post p => p | _ => {}) }

/-- **A URT method in which `make_urt_timeline` can panic.** Its call is the last one before the encoder, so it is the last
event. If the text gives a value for its arguments, the method goes on. If the text panics, so does the method. -/
def settled {α : Type} (U : Rest A) (h : History (Held A) Built) : ServerProof.Out (Event (Held A) Built) Empty α → ServerProof.Out (Event (Held A) Built) Empty α
  | .ok a t => match t.getLast? with
    | some (.call c) => if c.name = "urt::make_urt_timeline" then
        (match U.converts (h ++ t) c.args with | .ok _ => .ok a t | .panic => .panic t | .stuck => .stuck) else .ok a t
    | _ => .ok a t
  | o => o

/-! ## What the texts give -/

theorem optV_inj {α : Type} {f : α → V (Held A)} (h : ∀ a b, f a = f b → a = b) : ∀ a b : Option α, optV f a = optV f b → a = b
  | none, none, _ => rfl
  | some a, some b, e => by injection e with e; rw [h _ _ e]
  | none, some _, e | some _, none, e => by cases e

theorem list_inj {α : Type} {f : α → V (Held A)} (h : ∀ a b, f a = f b → a = b) (as bs : List α) (e : V.list (as.map f) = V.list (bs.map f)) : as = bs := by
  injection e with e
  exact (List.map_inj_right fun _ _ => h _ _).1 e

theorem heads_inj (a b : Entry.HeadScores) (e : headsV (X := Held A) a = headsV b) : a = b := by
  obtain ⟨w, m, t⟩ := a
  obtain ⟨w', m', t'⟩ := b
  simp only [headsV, V.struct.injEq, List.cons.injEq, Prod.mk.injEq, V.str.injEq, true_and, and_true] at e
  obtain ⟨a, b, c⟩ := e
  rw [optV_inj (fun _ _ e => by simpa using e) _ _ a, b, list_inj (f := fun t : Entry.Head => _) (fun a b e => by
    obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; simpa using e) _ _ c]

/-- No field of a post is lost in the value that stands for it. -/
theorem postV_inj (a b : Entry.Post) (e : postV (X := Held A) a = postV b) : a = b := by
  have nats := list_inj (A := A) (f := V.nat) fun _ _ e => by injection e
  have ints := list_inj (A := A) (f := V.int) fun _ _ e => by injection e
  have nat := optV_inj (A := A) (f := V.nat) fun _ _ e => by injection e
  have str := optV_inj (A := A) (f := V.str) fun _ _ e => by injection e
  have bits := optV_inj (A := A) (f := f32V) fun _ _ e => by injection e with _ e; injection e
  have wide := optV_inj (A := A) (f := f64V) fun _ _ e => by injection e with _ e; injection e
  have heads := optV_inj (heads_inj (A := A))
  have frame := optV_inj (A := A) (f := ServerProof.frameV) fun a b e => by
    obtain ⟨_, _, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _, _⟩ := b; simpa [ServerProof.frameV] using e
  cases a; cases b
  simp only [postV, V.struct.injEq, List.cons.injEq, Prod.mk.injEq, V.nat.injEq, V.int.injEq, V.str.injEq, V.bool.injEq, V.con.injEq, true_and, and_true] at e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ := e
  have pairs := list_inj (A := A) (f := fun s : Nat × String => V.tup [.nat s.1, .str s.2]) (fun a b e => by
    obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; simpa using e)
  rw [List.map_map, List.map_map] at h15
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10
  cases nats _ _ h11; cases nats _ _ h12; cases nats _ _ h13; cases h14; cases pairs _ _ h15; cases nat _ _ h16; cases nats _ _ h17; cases nats _ _ h18
  cases h19; cases wide _ _ h20; cases ints _ _ h21; cases h22; cases bits _ _ h23; cases str _ _ h24; cases str _ _ h25; cases str _ _ h26
  cases str _ _ h27; cases heads _ _ h28; cases h29; cases frame _ _ h30
  rfl

/-- The value of `converts` for the arguments that the server passes. -/
theorem converts_args (U : Rest A) (S : Services (Held A) Built) (h : History (Held A) Built) (q : Query (Held A)) (f : ServerProof.Feed (Held A)) :
    U.converts h (S.timelineArgs q f) = run (U.outside h).timelineFile Src.makeUrtTimeline ((askedOf S q).args (f.items.map U.reads.placed)) := by
  rw [(args_of S U.reads q f).1]
  simp only [Rest.converts, ServerProof.asItems_enc]
  rfl

/-- **The posts of the server are what the text gives** for the query and the candidates. -/
theorem posts_from_text (U : Rest A) (s : Site (Held A)) (q : Query (Held A)) (xs : List (Held A)) :
    run (needsOf (linked U s).servers.base U.label q).full Src.candidatesToScoredPosts [queryV q, .list ((xs.map U.reads.candidate).map candV)] =
      .ok (.list ((((linked U s).servers.posts q xs).map (linked U s).post).map postV)) := by
  rw [post_run (needsOf _ _ q) (queryV q) (xs.map U.reads.candidate) (entryQuery (linked U s).servers.base q) (by rw [entry_shows]; rfl) rfl]
  show _ = Ans.ok (V.list ((((U.posts s.servers.base q xs).map Held.post).map _).map postV))
  rw [List.map_map (g := (linked U s).post)]
  refine congrArg (fun ps => Ans.ok (V.list (List.map postV ps))) ?_
  rw [show ((linked U s).post ∘ Held.post) = _root_.id from rfl, List.map_id]
  exact List.map_map

/-- **Every server with the two texts meets `Reads.Faithful`.** It is proved here, so no theorem below assumes it. -/
theorem linked_faithful (U : Rest A) (s : Site (Held A)) : U.reads.Faithful (linked U s) where
  posts q xs ps ran := by
    have := (posts_from_text U s q xs).symm.trans ran
    injection this with this
    exact list_inj postV_inj _ _ this
  carousel _ := rfl
  plain x p := by
    cases x with
    | other a => simp only [Rest.reads]; cases U.kind a <;> simp
    | _ => simp [Rest.reads]
  timeline q f h v ran := by
    show U.reads.timeline (.timeline (match U.converts h ((linked U s).servers.base.timelineArgs q f) with | .ok v => v | _ => .unit)) = v
    rw [converts_args, show run (U.outside h).timelineFile Src.makeUrtTimeline _ = _ from ran]
    rfl

/-- Joining the two pipelines leaves the texts in place. So what holds for `linked` holds for `Site.running` of it. -/
theorem linked_running (U : Rest A) (s : Site (Held A)) : linked U (linked U s).running = (linked U s).running := rfl

/-! ## The URT methods -/

theorem settled_ok {α : Type} {U : Rest A} {h t : History (Held A) Built} {a : α} : ∀ {o}, settled U h o = .ok a t → o = .ok a t := by
  intro o
  cases o with
  | ok b u =>
    unfold settled
    dsimp only
    split
    · split
      · split <;> intro e <;> first | exact e | cases e
      · exact _root_.id
    · exact _root_.id
  | _ => exact _root_.id

/-- After a call of `make_urt_timeline` the text decides. -/
theorem settled_call {α : Type} (U : Rest A) (h t : History (Held A) Built) (a : α) (as : List (V (Held A))) :
    settled U h (.ok a (t ++ [.call (Services.timelineCall as)])) = match U.converts (h ++ (t ++ [.call (Services.timelineCall as)])) as with
      | .ok _ => .ok a (t ++ [.call (Services.timelineCall as)])
      | .panic => .panic (t ++ [.call (Services.timelineCall as)])
      | .stuck => .stuck := by
  simp only [settled, List.getLast?_append, List.getLast?_singleton, Option.some_or, ite_true]

/-- With overflow checks, a text that gives a value had what it `Works` needs. -/
theorem worked (O : Outside X) (r : Asked) (items : List (Placed X)) {v : V X} (ran : run O.timelineFile Src.makeUrtTimeline (r.args items) = .ok v)
    (room : O.Works r items ∨ O.checks = true ∧ (∀ x ∈ items, x.kind.Wide) ∧ items.length < 2 ^ 63) : O.Works r items := by
  rcases room with works | ⟨checks, wide, short⟩
  · exact works
  · refine Classical.byContradiction fun bad => ?_
    rw [O.timeline_panics r items checks wide short bad] at ran
    cases ran

/-- **From a request to the timeline, with nothing assumed about the two conversions.** `s` has any components, clients and
services. If a URT method comes back, it refused the request, or the text of `make_urt_timeline` gave a timeline `T` for the
feed `f`, and the method answers with `T`, encoded. The posts of `f` are those that For You selected, in that order.

If the program has overflow checks, IDs are `u64` and the feed is shorter than 2^63, then each of these posts has one entry in
`T`, in that order, and the sort indexes fall. Without overflow checks the first sort index has to leave room (`Works`). -/
theorem answered (U : Rest A) (s : Site (Held A)) (d : (linked U s).Sound) (e : Method) (urt : e = .urt ∨ e = .urtDebug) (n : Nat) (meta_ : Held A)
    (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : settled U h (ServerProof.run ((linked U s).server.world (n + 6)) e.text [(linked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h₁ t₁ T,
      let S := (linked U s).server
      let O := U.outside (h ++ t)
      let items := f.items.map U.reads.placed
      S.feed q h₁ = .ok f t₁ ∧
      ((q.userId ∈ Entry.testUsers ∧ f.items = []) ∨
        q.userId ∉ Entry.testUsers ∧ ∃ m, Happened (linked U s) h₁ q m ∧ tweets f.items = tweets ((whole (linked U s) h₁ m q).execute q).selected) ∧
      run O.timelineFile Src.makeUrtTimeline ((askedOf S q).args items) = .ok T ∧
      v = (match S.serialize (.timeline T) with
        | some b => .ok (respondV (e.header S meta_) (ServerProof.urtMessage b))
        | none => .err (statusV .internal)) ∧
      (O.Works (askedOf S q) items ∨ O.checks = true ∧ (∀ x ∈ items, x.kind.Wide) ∧ items.length < 2 ^ 63 →
        ∀ (client : Entry.Client) (context : Entry.Context),
        let model := Entry.timeline client O.now .home ((askedOf S q).input context) (items.map O.feedItem)
        ∃ orders entries acts, T = Outside.responseV (pageOf q.requestType) orders entries acts ∧
          entries.map Outside.line = model.entries.map (fun e => some (O.lineOf e)) ∧
          model.entries.filterMap Entry.Entry.focal = (tweets f.items).map Entry.i64 ∧
          (entries.filterMap Outside.line).Pairwise (fun a b => b.sort < a.sort)) := by
  have ran := settled_ok done
  rw [ran] at done
  rcases method_answers (linked U s).server e n meta_ p os ran with a | ⟨p', q, f, t₀, t₁, t₂, g⟩
  · exact .inl a
  · right
    obtain ⟨shown, rfl⟩ : Rendered (linked U s).server (e.header (linked U s).server meta_) (e.adapt (linked U s).server meta_ p' q) f (h ++ t₀ ++ t₁) v ∧
        t₂ = [.call (Services.timelineCall ((linked U s).server.timelineArgs (e.adapt (linked U s).server meta_ p' q) f))] := by
      rcases urt with rfl | rfl <;> exact g.shows_
    have calls := g.calls
    subst calls
    have fed := g.feed
    generalize e.adapt (linked U s).server meta_ p' q = q at *
    rw [settled_call, converts_args] at done
    cases r : run (U.outside (h ++ (t₀ ++ t₁ ++ [.call (Services.timelineCall ((linked U s).server.timelineArgs q f))]))).timelineFile Src.makeUrtTimeline
        ((askedOf (linked U s).server q).args (f.items.map U.reads.placed)) with
    | panic => rw [r] at done; cases done
    | stuck => rw [r] at done; cases done
    | ok T =>
    have gives : (linked U s).server.timeline ((linked U s).server.timelineArgs q f)
        (h ++ t₀ ++ t₁ ++ [.call (Services.timelineCall ((linked U s).server.timelineArgs q f))]) = .timeline T := by
      show Held.timeline (match U.converts _ _ with | .ok v => v | _ => .unit) = _
      rw [converts_args, show h ++ t₀ ++ t₁ ++ [.call (Services.timelineCall ((linked U s).server.timelineArgs q f))] =
        h ++ (t₀ ++ t₁ ++ [.call (Services.timelineCall ((linked U s).server.timelineArgs q f))]) by simp only [List.append_assoc], r]
    refine ⟨q, f, h ++ t₀, t₁, T, fed, ?_, r, ?_, fun room client context => ?_⟩
    · rcases ForYouPath.delivers d fed with ⟨user, rfl, -⟩ | ⟨user, m, happened, _, _, _, -, b⟩
      · exact .inl ⟨user, rfl⟩
      · exact .inr ⟨user, m, happened, blended_tweets b⟩
    · simp only [Rendered, gives] at shown
      cases x : (linked U s).server.serialize (.timeline T) <;> simp only [x] at shown ⊢ <;> exact shown
    · obtain ⟨covers, entries, acts, same, lines, -⟩ := Outside.timeline_run _ _ _ (worked _ _ _ r room) client context
      obtain rfl : T = _ := by have := r.symm.trans same; injection this
      refine ⟨_, entries, acts, rfl, lines, ?_, ?_⟩
      · rw [Entry.timeline_posts, Reads.Faithful.shown_posts _ _ (linked_faithful U s).plain]
      · have flat := congrArg (List.filterMap _root_.id) lines
        rw [List.filterMap_map, List.filterMap_map] at flat
        rw [show entries.filterMap Outside.line = _ from flat, show (_root_.id ∘ fun e => some (Outside.lineOf _ e)) = some ∘ Outside.lineOf _ from rfl,
          List.filterMap_eq_map, List.pairwise_map]
        exact Entry.timeline_strictly_descends ..

/-! ## Posts through both conversions -/

theorem own_post (s : Entry.Surface) (nonce : Option Nat) (p : Entry.Post) : (Entry.renderPost s nonce p).tweets.getLast? = some (Entry.i64 p.tweetId) := by
  rw [← Entry.renderPost_focal s nonce p]
  unfold Entry.renderPost
  split <;> rfl

theorem all_posts (init : Int) (nonce : Option Nat) (ps : List Entry.Post) : ∀ last,
    (Entry.renderAll .home init nonce last (ps.map .post)).map (·.tweets.getLast?) = ps.map fun p => some (Entry.i64 p.tweetId) := by
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih => exact fun _ => by simp only [List.map_cons, Entry.renderAll, Entry.renderItem, own_post, ih]

theorem placed_tweets (es : List Entry.Entry) : ∀ init, (Entry.place init es).map (·.tweets.getLast?) = es.map (·.tweets.getLast?) := by
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih => exact fun _ => by simp only [Entry.place, List.map_cons, ih]

/-- **The posts of `candidates_to_scored_posts`, handed to `make_urt_timeline`.** Both are run from their text on any list of
candidates. The timeline has the top cursor, one entry for each candidate in the same order, and the bottom cursor. The last
post of each entry is the post of its candidate. Scores have no part in it: they may be equal, missing, infinite or NaN. -/
theorem composed (N : PostNeeds) (qv : V X) (query : Entry.Query) (cs : List Entry.Candidate) (O : Outside X) (r : Asked)
    (shown : N.shown = (query.isUnderTheHoodRequest || Entry.headsShown query))
    (model : N.model = if query.switches.ranking then "vm_ranker" else "weighted") (places : Entry.Post → Int)
    (works : O.Works r ((cs.map (Entry.toPost query N.label)).map fun p => ⟨places p, .post p⟩)) :
    ∃ (ps : List Entry.Post) (orders entries acts : List (V X)), run N.full Src.candidatesToScoredPosts [qv, .list (cs.map candV)] = .ok (.list (ps.map postV)) ∧
      run O.timelineFile Src.makeUrtTimeline (r.args (ps.map fun p => ⟨places p, .post p⟩)) = .ok (Outside.responseV (pageOf r.type) orders entries acts) ∧
      entries.map (fun e => (Outside.line e).map (·.shows_.tweets.getLast?)) = some none :: cs.map (fun c => some (some (Entry.i64 c.tweetId))) ++ [some none] := by
  obtain ⟨covers, entries, acts, ran, lines, -⟩ := O.timeline_run r _ works Example.client .other
  refine ⟨_, _, entries, acts, post_run N qv cs query shown model, ran, ?_⟩
  have := congrArg (List.map fun l => l.map fun l : Outside.Line => l.shows_.tweets.getLast?) lines
  rw [List.map_map, List.map_map] at this
  refine this.trans ?_
  have items : ((((cs.map (Entry.toPost query N.label)).map fun p => (⟨places p, .post p⟩ : Placed X)).map O.feedItem).map (·.item)) =
      (cs.map (Entry.toPost query N.label)).map .post := by simp only [List.map_map]; rfl
  have body (init : Int) : (Entry.place init (Entry.renderAll .home init r.nonce none ((cs.map (Entry.toPost query N.label)).map .post))).map
      (fun e => some e.tweets.getLast?) = cs.map fun c => some (some (Entry.i64 c.tweetId)) := by
    have := congrArg (List.map some) ((placed_tweets _ init).trans (all_posts init r.nonce (cs.map (Entry.toPost query N.label)) none))
    simp only [List.map_map] at this ⊢
    exact this
  simp only [Entry.timeline, items, List.map_append, List.map_cons, List.map_nil]
  generalize (cs.map (Entry.toPost query N.label)).map Entry.Item.post = is at *
  exact congrArg (some none :: · ++ [some none]) (body (Entry.initialSortIndex O.now r.cursor))

/-! ## All kinds of items -/

/-- Whether an item gives an entry. -/
def hasEntry : Entry.Item → Bool
  | .whoToFollow false | .prompt .cover | .prompt .invalid | .carousel [] | .unset => false
  | _ => true

theorem entry_given (init : Int) (nonce last : Option _) (i : Entry.Item) : (Entry.renderItem .home init nonce last i).isSome = hasEntry i := by
  cases i with
  | whoToFollow b => cases b <;> rfl
  | prompt p => cases p <;> rfl
  | carousel vs => cases vs <;> rfl
  | _ => rfl

theorem rendered (init : Int) (nonce : Option Nat) (is : List Entry.Item) : ∀ last, ∃ lasts : List (Option String), lasts.length = (is.filter hasEntry).length ∧
    (Entry.renderAll .home init nonce last is).map some = (lasts.zip (is.filter hasEntry)).map fun x => Entry.renderItem .home init nonce x.1 x.2 := by
  induction is with
  | nil => exact fun _ => ⟨[], rfl, rfl⟩
  | cons i is ih =>
    intro last
    have given := entry_given init nonce last i
    cases e : Entry.renderItem .home init nonce last i with
    | none =>
      rw [e] at given
      obtain ⟨lasts, l, h⟩ := ih last
      refine ⟨lasts, ?_, ?_⟩ <;> simp only [List.filter_cons, ← given, Option.isSome_none, Bool.false_eq_true, ite_false, Entry.renderAll, e] <;> assumption
    | some x =>
      rw [e] at given
      obtain ⟨lasts, l, h⟩ := ih (if i.isPost then some x.id else last)
      refine ⟨last :: lasts, ?_, ?_⟩ <;>
        simp only [List.filter_cons, ← given, Option.isSome_some, ite_true, Entry.renderAll, e, List.length_cons, l, List.map_cons, h, List.zip_cons_cons]

theorem unplaced (es : List Entry.Entry) (zero : ∀ e ∈ es, e.sortIndex = 0) : ∀ init, (Entry.place init es).map (fun e => { e with sortIndex := 0 }) = es := by
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih =>
    intro init
    simp only [Entry.place, List.map_cons, ih (fun e m => zero e (by simp [m]))]
    rw [← zero e (by simp)]

theorem unnumbered (init : Int) (nonce last : Option _) (i : Entry.Item) (e : Entry.Entry) (h : Entry.renderItem .home init nonce last i = some e) : e.sortIndex = 0 := by
  cases i with
  | post p => injection h with h; subst h; unfold Entry.renderPost; split <;> rfl
  | whoToFollow b => cases b <;> cases h; rfl
  | prompt p => cases p <;> cases h; rfl
  | carousel vs => cases vs <;> cases h; rfl
  | unset => cases h
  | _ => injection h with h; subst h; rfl

/-- **Every item with an entry has its own, in the order of the feed**, and the entry is what `renderItem` makes of that item,
but for the sort index. The only other thing that it depends on is the last post before it, after which a heads card is named. -/
theorem items_keep (client : Entry.Client) (nowId : Int) (t : Entry.TimelineInput) (feed : List Entry.FeedItem) :
    let kept := (feed.map (·.item)).filter hasEntry
    ∃ (lasts : List (Option String)) (top bottom : Entry.Entry), lasts.length = kept.length ∧
      (Entry.timeline client nowId .home t feed).entries.map (fun e => some { e with sortIndex := 0 }) =
        some top :: (lasts.zip kept).map (fun x => Entry.renderItem .home (Entry.initialSortIndex nowId t.cursor) t.nonce x.1 x.2) ++ [some bottom] := by
  obtain ⟨lasts, l, h⟩ := rendered (Entry.initialSortIndex nowId t.cursor) t.nonce (feed.map (·.item)) none
  have zero : ∀ e ∈ Entry.renderAll .home (Entry.initialSortIndex nowId t.cursor) t.nonce none (feed.map (·.item)), e.sortIndex = 0 := by
    intro e m
    have : some e ∈ (lasts.zip ((feed.map (·.item)).filter hasEntry)).map _ := h ▸ List.mem_map_of_mem m
    obtain ⟨_, _, e'⟩ := List.mem_map.1 this
    exact unnumbered _ _ _ _ _ e'
  have body := congrArg (List.map some) (unplaced _ zero (Entry.initialSortIndex nowId t.cursor))
  rw [List.map_map, h] at body
  exact ⟨lasts, _, _, l, List.map_append.trans (congrArg (_ :: · ++ [_]) body)⟩

/-! ## A request -/

abbrev Z := Held Unit
/-- Every item that is no post and no carousel is a survey. The clock says 1000, and sums are checked. -/
def rest : Rest Unit := { label := some, kind := fun _ => .survey .unit, outside := fun _ => Example.plain }

/-- As in `PathProof.Example`: components that pass on what they get, each under the condition in its text. -/
def works (C : Type) : Works (Query Z) C where
  store _ := PathProof.Example.store false
  other k _ _ := .ofBool (k.type == "VideoCarouselFilter")
  on k _ := (PathProof.Example.text false (k.type == "VideoCarouselFilter") k).getD false
  on_text k c q b h e := by simp only [PathProof.Example.text, h, Option.bind_some, e, Option.getD_some]
  flag f _ := f == "video_carousel_eligible"
  flag_store f q b h := by injection h with h; injection h
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => q }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source _ _ := some []
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := (cs, [])

/-- Thunder finds three candidates. The first two have scores that differ in the last bit. -/
def found : List Entry.Candidate :=
  [{ tweetId := 21, score := some (Example.one + 1) }, { tweetId := 22, score := some Example.one }, { tweetId := 23, retweetedTweetId := some 20 }]

def inner : Works (Query Z) Z := { works Z with source := fun k _ => some (if k.type = "ThunderSource" then found.map .candidate else []) }
def outer : Works (Query Z) (FeedItem Z) := { works (FeedItem Z) with
  source := fun k _ => some (if k.type = "PromptsSource" then [⟨7, .other (.other ())⟩] else []) }

/-- Services that answer. `x` stands for every value that they make and no text reads. -/
def base {A : Type} (x : Held A) : Services (Held A) Built where
  viewer _ _ := .returns 10 false (some {})
  revived _ _ := .returns 3 false (some (some 5))
  jetfuel _ _ _ _ := .hangs
  stages _ := never
  clock _ := some 1000
  predictionId _ := 4
  requestId n _ := n
  matched _ _ := x
  override y _ _ := y
  toParams y := y
  flags _ := ⟨{}, false, false⟩
  viewerDefault := {}
  datacenter := "dc"
  decider := x
  decide _ _ := x
  isShadow _ _ := false
  timeZone _ := 0
  networkType _ := 0
  nonZero := Entry.nonZero
  context _ := .other
  cardBody _ _ _ := none
  traceBody _ := ""
  forceSample y := y
  traceInfo y := y
  traceHeader y := y
  strato _ := none
  cursor s := if s = "edge" then some Example.edge.cursor else none
  summary _ := none
  finishTrace y := y
  wireTrace y := y
  timeline _ _ := x
  serialize y := some y

def servers {A : Type} (x : Held A) : Servers (Held A) Built where
  base := base x
  stages _ _ := never
  blank := (base x).queryAt {} [] .scoredPosts {} none []
  pageLogging _ := false
  noPage := x
  posts _ _ := []
  scores := id
  debugJson _ := ""
  chronological _ _ := x

/-- The cell of the query holds a video that is a repost. -/
def site : Site Z := linked rest {
  servers := servers (.other ())
  ads := ⟨fun _ => false, fun _ => []⟩
  post := fun _ => {}
  carousel := fun _ => .other ()
  outer := fun _ => outer
  inner := fun _ => inner
  outerRun := fun _ => calmRun outer
  innerRun := fun _ => calmRun inner
  cells := fun _ _ _ => { carousel := some [.candidate { tweetId := 24, retweetedTweetId := some 19 }] } }

/-- **What `answered` assumes can be met**, by this server. -/
theorem sound : site.running.Sound := Site.running_sound fun h q => by
  show (PathProof.Example.text false (scoredPosts.type == "VideoCarouselFilter") scoredPosts).getD false = true
  decide +kernel

/-- The lines of the timeline in the answer of `get_for_you_feed_urt`. -/
def request (viewer : Nat) (cursor : String := "") : Example.Got :=
  let S := site.running.server
  match settled rest [] (ServerProof.run (S.world 6) ServerProof.Src.forYouUrtHandler
    [S.server, requestV (.other ()) (some { viewerId := viewer, cursor }) none] []) with
  | .ok (.ok (.struct "Response" ((_, .struct _ fs) :: _)), _) _ => match fs with
    | (_, .con "bytes" (.ext (.timeline v))) :: _ => match Example.lines v with
      | some ls => .entries ls
      | none => .stuck
    | _ => .stuck
  | .panic _ => .panicked
  | _ => .stuck

/-- **From a request to a timeline**, through the texts of the method, both pipelines, the source between them, and both
conversions. The three posts come in the order of Thunder, though the first two have the same score as `f32`. Then come the
carousel, which shows the original of its repost, and the item of For You. -/
theorem whole_request : request 5 = .entries
    [Example.cursorLine "cursor-top" 1001 "11001/21",
     ⟨"tweet-21", 1000, { tweets := [21] }⟩,
     ⟨"tweet-22", 999, { tweets := [22] }⟩,
     ⟨"tweet-23", 998, { tweets := [23] }⟩,
     ⟨"video-carousel-1000", 997, { tweets := [19] }⟩,
     ⟨"relevanceprompt-feed-survey-prompt", 996, {}⟩,
     Example.cursorLine "cursor-bottom" 995 "993/23"] := by decide +kernel

/-- **The same request with a cursor near the end of `i64` panics**, in the text of `make_urt_timeline`. -/
theorem edge_request : request 5 "edge" = .panicked := by decide +kernel

/-- A test user gets both cursors and nothing else. -/
theorem test_user : request 123 = .entries [Example.cursorLine "cursor-top" 1001 "11001/0", Example.cursorLine "cursor-bottom" 1000 "998/0"] := by
  decide +kernel

end OutputProof.Linked
