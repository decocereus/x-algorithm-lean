import OutputProof.Linked

/-!
# Posts and timelines as they leave Home Mixer

`entry-3` asks: "candidates_to_scored_posts and the URT conversion preserve item order and identity, including the f64 to f32
score narrowing."

**For posts this holds.** Both functions keep the order and the ID of every post (`posts_keep`, `composed`), and a request that
goes through both gets the selected posts in their order (`answered`). Narrowing never reverses two scores that
are present and not NaN (`scores_keep`). The first two need no scores at all.

**For all kinds of items it depends on what counts as preserved, so `entry-3` stays open.** Items with an entry keep their order,
and each entry is made of its item (`items_keep`). `entry-3` does not say whether that covers an item without an entry, or a
repost inside a carousel that is shown as its original. Section 1 has these cases. It also
has inputs that lose something else than order or ID: how two scores compare, or whether two equal items can be told apart.

Both functions are run from their exact Rust text, with all marshallers of `home-mixer/util/urt/` that make entries.
`OutputProof.Outside` lists the functions whose text is not read, and `notes/TimelineOutput.md` says what stays open.
-/
namespace TimelineOutput
open Bridge (Rs)
open OutputProof
open ServerProof (V Query FeedItem Feed History tweets respondV statusV requestV queryV)
open HandlerProof WiringProof PathProof PathProof.Site
open ForYou
variable {X : Type}

/-! ## 1. What gets lost

Order and ID of posts are kept in all of these but the last, where a build without overflow checks numbers them in another order. -/

section
open OutputProof.Example

/-- **Scores: two in a strict order become equal.** The posts stay in their places with their IDs. Only a reader who sorts by the
`f32` scores can no longer tell which was first. -/
theorem scores_tie : Entry.order 63 one < Entry.order 63 (one + 1) ∧
    posts [{ tweetId := 1, score := some (one + 1) }, { tweetId := 2, score := some one }] = some [⟨1, one32, 0, none⟩, ⟨2, one32, 0, none⟩] ∧
    posts [{ tweetId := 1, score := some one }, { tweetId := 2, score := some (one + 1) }] = some [⟨1, one32, 0, none⟩, ⟨2, one32, 0, none⟩] :=
  Example.scores_tie

/-- **Scores at the edge.** The largest finite one becomes infinity, the smallest positive one 0, and a NaN stays a NaN. -/
theorem scores_at_the_edge :
    posts [{ tweetId := 1, score := some 0x7FEFFFFFFFFFFFFF, dwellTime := some 0x7FEFFFFFFFFFFFFF }, { tweetId := 2, score := some 1, dwellTime := some 1 },
      { tweetId := 3, score := some 0x7FF8000000000000, dwellTime := some 0x7FF0000000000000 }] =
    some [⟨1, 0x7F800000, 0, some 0x7F800000⟩, ⟨2, 0, 0, some 0⟩, ⟨3, 0x7FC00000, 0, none⟩] := Example.scores_at_the_edge

/-- **Missing values.** A missing score reads as 0. If a post with score -1 is before it, the `f32` scores rise, but the posts
stay where they are. A missing original and original 0 give the same post. -/
theorem missing_values : posts [{ tweetId := 1, score := some 0xBFF0000000000000 }, { tweetId := 2 }] = some [⟨1, 0xBF800000, 0, none⟩, ⟨2, 0, 0, none⟩] ∧
    Entry.order 31 0xBF800000 < Entry.order 31 0 ∧
    posts [{ tweetId := 1, retweetedTweetId := none }] = posts [{ tweetId := 1, retweetedTweetId := some 0 }] := Example.missing_values

/-- **Items without an entry.** None of them is a post, and the entries of the posts around them do not change. On the path of
`for_you_server.rs` an empty carousel does not come up, as `run_pipeline` builds none. Covers and prompts that cannot be decoded
depend on an unpublished service. A cover is not lost but becomes an instruction. -/
theorem dropped : ∀ k ∈ [Kind.persons none, .carousel [], .prompt (.ext 1), .prompt (.ext 2), .unset], got [post 1, k, post 2] = got [post 1, post 2] :=
  Example.dropped

/-- **Two equal items get one entry ID.** The ID is a function of the item, so this loses nothing that was in the feed. It says
that entry IDs are only as distinct as the items. -/
theorem same_id : ∀ k ∈ [post 5, .survey .unit, .persons (some {}), .carousel [{ tweetId := 1 }]],
    (match got [k, k] with | .entries [_, a, b, _] => decide (a.id = b.id ∧ a.sort = 1000 ∧ b.sort = 999) | _ => false) = true := Example.same_id

/-- **A repost in a carousel looks like its original.** `as_source_tweet` does that on purpose, and upstream has a test for it.
The carousel is one item and keeps its place and ID. Which repost it held cannot be read back. -/
theorem originals : got [.carousel [{ tweetId := 14, retweetedTweetId := 4 }]] = got [.carousel [{ tweetId := 4 }]] := Example.originals

/-- **A cursor near the ends of `i64`.** Its first sort index comes from the client, as an encoded cursor. The server never writes
such a cursor unless its clock is that far off, so this takes a client that makes one up. A build with overflow checks then panics. One without them wraps, and the third post is above the first. -/
theorem overflow : got pair edge = .panicked ∧ got pair high = .panicked ∧
    got pair edge (outside false).timelineFile = .entries
      [cursorLine "cursor-top" (-(2 ^ 63) + 2) "-9223372036854765806/1", ⟨"tweet-1", -(2 ^ 63) + 1, { tweets := [1] }⟩, ⟨"tweet-2", -(2 ^ 63), { tweets := [2] }⟩,
       ⟨"tweet-3", 2 ^ 63 - 1, { tweets := [3] }⟩, cursorLine "cursor-bottom" (2 ^ 63 - 2) "9223372036854775804/3"] := ⟨Example.overflow.1, Example.overflow.2.1, Example.overflow.2.2.1⟩
end

/-! ## 2. Posts -/

/-- **`candidates_to_scored_posts` gives one post for each candidate, in the same order.** Each is made of its candidate
alone, by `Entry.toPost`, which has all 30 fields. `shown` and `model` say what the two functions of `under_the_hood.rs` give. -/
theorem posts_text (N : PostNeeds) (q : V X) (cs : List Entry.Candidate) (query : Entry.Query)
    (shown : N.shown = (query.isUnderTheHoodRequest || Entry.headsShown query))
    (model : N.model = if query.switches.ranking then "vm_ranker" else "weighted") :
    run N.full Src.candidatesToScoredPosts [q, .list (cs.map candV)] = .ok (.list ((cs.map (Entry.toPost query N.label)).map postV)) :=
  post_run N q cs query shown model

/-- **Order and identity of posts.** -/
theorem posts_keep (query : Entry.Query) (label : Int → Option Int) (cs : List Entry.Candidate) :
    let ps := cs.map (Entry.toPost query label)
    ps.length = cs.length ∧ ps.map (·.tweetId) = cs.map (·.tweetId) ∧ ps.map (·.authorId) = cs.map (·.authorId) ∧ ps.map (·.ancestors) = cs.map (·.ancestors) ∧
    ∀ i : Nat, ps[i]? = cs[i]?.map (Entry.toPost query label) := Entry.toPosts_order query label cs

/-- **Scores never change places**, but may become equal. This needs scores that are not NaN, and one for each candidate. -/
theorem scores_keep (query : Entry.Query) (label : Int → Option Int) {cs : List Entry.Candidate}
    (scored : ∀ c ∈ cs, ∃ s, c.score = some s ∧ Entry.Ordered s)
    (h : cs.Pairwise fun a b => Entry.order 63 (b.score.getD 0) ≤ Entry.order 63 (a.score.getD 0)) :
    (cs.map (Entry.toPost query label)).Pairwise fun a b => Entry.order 31 b.score ≤ Entry.order 31 a.score := Entry.response_scores_descend query label scored h

/-! ## 3. Timelines -/

section
variable (O : Outside X) (r : Asked) (items : List (Placed X))

/-- **What `make_urt_timeline` gives.** Its entries are, one for one, those of `Entry.timeline`: the same entry ID, sort
index, posts, conversation, frame and cursor. The only extra instructions are the covers among the prompts. -/
theorem timeline_text (works : O.Works r items) (client : Entry.Client) (context : Entry.Context) : ∃ (covers entries acts : List (V X)),
    run O.timelineFile Src.makeUrtTimeline (r.args items) =
      .ok (Outside.responseV (pageOf r.type) ((O.orders r items).map Order.v ++ covers.map Outside.coverV) entries acts) ∧
    entries.map Outside.line = (Entry.timeline client O.now .home (r.input context) (items.map O.feedItem)).entries.map (fun e => some (O.lineOf e)) ∧
    covers.length = (Entry.covers (items.map fun x => O.item x.kind)).length := O.timeline_run r items works client context

/-- **Order and identity in a timeline.** Every post of the feed has one entry, in the order of the feed, and no entry stands
for another post. The sort indexes fall by one from the top cursor to the bottom cursor. `position` has no effect. -/
theorem timeline_keeps (client : Entry.Client) (nowId : Int) (t : Entry.TimelineInput) (feed : List Entry.FeedItem) :
    let es := (Entry.timeline client nowId .home t feed).entries
    es.filterMap Entry.Entry.focal = Entry.shownPosts (feed.map (·.item)) ∧
    es.map (·.sortIndex) = (List.range es.length).map (fun i : Nat => Entry.initialSortIndex nowId t.cursor + 1 - i) ∧
    ∀ feed', feed'.map (·.item) = feed.map (·.item) → Entry.timeline client nowId .home t feed' = Entry.timeline client nowId .home t feed :=
  ⟨Entry.timeline_posts .., Entry.timeline_sorts .., fun _ h => Entry.positions_ignored _ _ _ _ h⟩

/-- **All kinds of items.** Between the two cursors, every item that gives an entry has its own, in the order of the feed. The
entry is what `Entry.renderItem` makes of that item, but for the sort index. It takes nothing else from the feed than the last
post before it, after which a heads card is named. The items without an entry are those of `dropped`. -/
theorem items_keep (client : Entry.Client) (nowId : Int) (t : Entry.TimelineInput) (feed : List Entry.FeedItem) :
    let kept := (feed.map (·.item)).filter Linked.hasEntry
    ∃ (lasts : List (Option String)) (top bottom : Entry.Entry), lasts.length = kept.length ∧
      (Entry.timeline client nowId .home t feed).entries.map (fun e => some { e with sortIndex := 0 }) =
        some top :: (lasts.zip kept).map (fun x => Entry.renderItem .home (Entry.initialSortIndex nowId t.cursor) t.nonce x.1 x.2) ++ [some bottom] :=
  Linked.items_keep client nowId t feed

/-- **IDs can be read back.** Two feeds whose timelines show the same posts have the same post IDs, if IDs are `u64`. -/
theorem ids_recovered {a b : List Nat} (ha : ∀ n ∈ a, n < 2 ^ 64) (hb : ∀ n ∈ b, n < 2 ^ 64) (h : a.map Entry.i64 = b.map Entry.i64) : a = b := by
  induction a generalizing b with
  | nil => exact (List.map_eq_nil_iff.1 h.symm).symm
  | cons n a ih =>
    cases b with
    | nil => cases h
    | cons m b =>
      injection h with h t
      rw [Entry.i64_injective (ha n (by simp)) (hb m (by simp)) h, ih (fun x m => ha x (by simp [m])) (fun x m => hb x (by simp [m])) t]

/-- **When it works.** The clock or the cursor gives a first sort index within 2^62 of 0, and the encoder takes every cursor. -/
theorem works_of (wide : ∀ x ∈ items, x.kind.Wide) (short : items.length < 2 ^ 61) (low : -(2 ^ 62) ≤ Entry.initialSortIndex O.now r.cursor)
    (high : Entry.initialSortIndex O.now r.cursor ≤ 2 ^ 62) (encodes : ∀ c, (O.cursorText c).isSome) : O.Works r items := by
  refine ⟨wide, by omega, ?_, encodes _, encodes _⟩
  have := Outside.renderAll_short (Entry.initialSortIndex O.now r.cursor) r.nonce (items.map fun x => O.item x.kind) none
  rw [List.length_map] at this
  constructor <;> omega

/-- **When it does not.** With overflow checks, the text panics for all other requests. -/
theorem timeline_panics (checks : O.checks = true) (wide : ∀ x ∈ items, x.kind.Wide) (short : items.length < 2 ^ 63) (bad : ¬ O.Works r items) :
    run O.timelineFile Src.makeUrtTimeline (r.args items) = .panic := O.timeline_panics r items checks wide short bad
end

/-- **Posts through both functions.** `make_urt_timeline` gets the posts that `candidates_to_scored_posts` made of any list of
candidates, each at any position. The timeline has the top cursor, then one entry for each candidate in the same order, then
the bottom cursor. The last post of each entry has the ID of its candidate. Scores may be equal, missing, infinite or NaN. -/
theorem composed (N : PostNeeds) (qv : V X) (query : Entry.Query) (cs : List Entry.Candidate) (O : Outside X) (r : Asked)
    (shown : N.shown = (query.isUnderTheHoodRequest || Entry.headsShown query))
    (model : N.model = if query.switches.ranking then "vm_ranker" else "weighted") (places : Entry.Post → Int)
    (works : O.Works r ((cs.map (Entry.toPost query N.label)).map fun p => ⟨places p, .post p⟩)) :
    ∃ (ps : List Entry.Post) (orders entries acts : List (V X)),
      run N.full Src.candidatesToScoredPosts [qv, .list (cs.map candV)] = .ok (.list (ps.map postV)) ∧
      run O.timelineFile Src.makeUrtTimeline (r.args (ps.map fun p => ⟨places p, .post p⟩)) = .ok (Outside.responseV (pageOf r.type) orders entries acts) ∧
      entries.map (fun e => (Outside.line e).map (·.shows_.tweets.getLast?)) = some none :: cs.map (fun c => some (some (Entry.i64 c.tweetId))) ++ [some none] :=
  Linked.composed N qv query cs O r shown model places works

/-! ## 4. Behind the For You path

`ForYouPath` leaves the two functions open. `Linked.linked` puts their texts into any of its servers. `Linked.Rest` has what
the texts call and do not define, with nothing assumed about it but its types. Components, clients and services are as open as in
`ForYouPath`, and `Sound` is what that file assumes about them. -/

section
open Linked
variable {A : Type} (U : Rest A) (s : Site (Held A))

/-- **The posts of the server are those of the text**, for every query and all candidates. -/
theorem server_posts (q : Query (Held A)) (xs : List (Held A)) :
    run (needsOf (linked U s).servers.base U.label q).full Src.candidatesToScoredPosts [queryV q, .list ((xs.map U.reads.candidate).map candV)] =
      .ok (.list ((((linked U s).servers.posts q xs).map (linked U s).post).map postV)) := posts_from_text U s q xs

/-- **What Phoenix hands to For You**: a post for each candidate it selected, in its order, and then the carousel. -/
theorem phoenix_items (c : Cells (Held A)) (r : Delivery.Result (Query (Held A)) (Held A)) :
    let item := fun x => Entry.toPost (entryQuery (linked U s).servers.base (Site.found c r).whole) U.label (U.reads.candidate x)
    ((linked U s).items c r).map U.reads.placed = r.selected.map (fun x => ⟨0, .post (item x)⟩) ++
      ((c.carousel.filter (!·.isEmpty)).map fun vs => ⟨0, .carousel (vs.map item)⟩).toList := (linked_faithful U s).phoenix_items c r

theorem phoenix_tweets (c : Cells (Held A)) (r : Delivery.Result (Query (Held A)) (Held A)) :
    tweets ((linked U s).items c r) = r.selected.map fun x => (U.reads.candidate x).tweetId := (linked_faithful U s).phoenix_tweets c r

/-- **From a request to the timeline, before it is encoded.** `settled` is the method in which the text of `make_urt_timeline`
runs and may panic. If a URT method comes back, it refused the request, or that text gave a timeline `T` for the feed `f`, and
the method answers with `T`, encoded. The posts of `f` are those that For You selected, in that order.

If the program has overflow checks, IDs are `u64` and the feed is shorter than 2^63, then each of these posts has one entry in
`T`, in that order, and the sort indexes fall. Without overflow checks the first sort index has to leave room (`Works`). -/
theorem answered (d : (linked U s).Sound) (e : Method) (urt : e = .urt ∨ e = .urtDebug) (n : Nat) (meta_ : Held A)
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
          (entries.filterMap Outside.line).Pairwise (fun a b => b.sort < a.sort)) := Linked.answered U s d e urt n meta_ p os done

/-- **When the text panics, so does the method.** `done` is the method before the text of its last call ran. -/
theorem panics {α : Type} {h t : History (Held A) Built} {a : α} {as : List (V (Held A))}
    (bad : U.converts (h ++ (t ++ [.call (ServerProof.Services.timelineCall as)])) as = .panic) :
    settled U h (.ok a (t ++ [.call (ServerProof.Services.timelineCall as)])) = .panic (t ++ [.call (ServerProof.Services.timelineCall as)]) := by
  rw [settled_call, bad]

/-- `converts` is a run of the text. **The server's call opens nothing but what it does not read.** -/
theorem arguments (S : ServerProof.Services (Held A) Built) (h : History (Held A) Built) (q : Query (Held A)) (f : Feed (Held A)) :
    U.converts h (S.timelineArgs q f) = run (U.outside h).timelineFile Src.makeUrtTimeline ((askedOf S q).args (f.items.map U.reads.placed)) ∧
    S.timelineArgs q f = ServerProof.itemsV f.items :: ((askedOf S q).args (f.items.map U.reads.placed)).tail ∧
    ((∀ i ∈ f.items, ∀ x, i.item ≠ .other x) → S.timelineArgs q f = (askedOf S q).args (f.items.map U.reads.placed)) :=
  ⟨converts_args U S h q f, args_of S U.reads q f⟩
end

/-! ## 5. Runs by the kernel -/

/-- **What section 4 assumes can be met.** Every choice of components gives a server with the two texts whose pipelines run for
real, if the first source is on where its text says so. This one is such a server. -/
theorem assumptions_met : (∀ {A : Type} (U : Linked.Rest A) (s : Site (Linked.Held A)),
      (∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q) → (Linked.linked U (Linked.linked U s).running).Sound) ∧
    Linked.site.running.Sound :=
  ⟨fun U s on => Site.running_sound (s := Linked.linked U s) on, Linked.sound⟩

/-- **One request, through the texts of the method, both pipelines, the source between them and both conversions.** The first two
posts have scores that narrow to the same `f32`, and keep their order. With a cursor near the end of `i64` the request panics. -/
theorem one_request : Linked.request 5 = .entries
    [Example.cursorLine "cursor-top" 1001 "11001/21", ⟨"tweet-21", 1000, { tweets := [21] }⟩, ⟨"tweet-22", 999, { tweets := [22] }⟩,
     ⟨"tweet-23", 998, { tweets := [23] }⟩, ⟨"video-carousel-1000", 997, { tweets := [19] }⟩, ⟨"relevanceprompt-feed-survey-prompt", 996, {}⟩,
     Example.cursorLine "cursor-bottom" 995 "993/23"] ∧ Linked.request 5 "edge" = .panicked := ⟨Linked.whole_request, Linked.edge_request⟩

/-- **A timeline with every kind of item**, for which `Works` holds. It fails for the two cursors of `overflow`. -/
theorem every_kind : Example.outside.Works {} (Example.all.map (⟨0, ·⟩)) ∧ Example.got Example.all = .entries
    [Example.cursorLine "cursor-top" 1001 "11001/11",
     ⟨"tweet-11", 1000, { tweets := [11] }⟩,
     ⟨"frame-cards-under_the_hood-heads-tweet-11", 999, { frame := some "card" }⟩,
     ⟨"home-conversation-12", 998, { tweets := [3, 9, 12], conversation := [3, 7, 9, 12] }⟩,
     ⟨"push-to-home-13", 997, { tweets := [2, 13], conversation := [2, 13] }⟩,
     ⟨"promoted-tweet-77-ab", 996, {}⟩,
     ⟨"who-to-follow-1000", 995, {}⟩,
     ⟨"flip-prompt-message-hello", 994, {}⟩,
     ⟨"relevanceprompt-feed-survey-prompt", 993, {}⟩,
     ⟨"video-carousel-1000", 992, { tweets := [4, 15] }⟩,
     ⟨"tweet-10", 991, { tweets := [10] }⟩,
     Example.cursorLine "cursor-bottom" 990 "988/10"] := ⟨Example.works_all, Example.every_kind⟩

/-- **Four edits of the texts show**: posts from last to first, posts under the ID of their author, sort indexes that rise, and a
carousel with the repost itself. -/
theorem edits_show :
    Example.posts [{ tweetId := 1 }, { tweetId := 2 }] Edited.reversed ≠ Example.posts [{ tweetId := 1 }, { tweetId := 2 }] ∧
    Example.posts [{ tweetId := 1, authorId := 8 }] Edited.byAuthor ≠ Example.posts [{ tweetId := 1, authorId := 8 }] ∧
    Example.got Example.pair {} Example.outside.timelineFile Edited.ascending ≠ Example.got Example.pair ∧
    Example.got [.carousel [{ tweetId := 14, retweetedTweetId := 4 }]] {} Example.withReposts ≠ Example.got [.carousel [{ tweetId := 14, retweetedTweetId := 4 }]] := by
  decide +kernel

end TimelineOutput
