import SharedTimelineProof.Users
import SharedTimelineProof.Requests
import SharedTimelineProof.Edited

/-!
# From a reply that Thunder sent to an account in the timeline

`TimelineOutput.answered` follows a request to `get_for_you_feed_urt` through both conversions, but it assumes `Site.Sound`. There no
component can read what another one wrote. `ReplyContext.reply_path` has `Live.Sound`, where `FollowingRepliedUsersHydrator` finds the
replies that `ThunderSource` saved. It leaves the conversions open.

Here all four texts are in one server: `source` and `hydrate` with the cell that they share, `candidates_to_scored_posts` with
`make_urt_timeline` and its marshallers. `answered` is about what a URT method returns, before it is encoded:

1. the posts of the timeline are those of the feed, all of them and in its order;
2. each is made of a candidate that Phoenix selected in one run;
3. its accounts are those that `ruled` says, from the replies that Thunder gave while that run joined its sources.

**This is about data in the answer.** An account here is a number under `user_ids` of a `TweetFacepile`. Nothing says that a client shows it,
or that it changes the reach of a post. `notes/SharedTimeline.md` says what is assumed and what is missing.
-/
namespace SharedTimeline
open Bridge (Rs)
open ServerProof (V Query FeedItem Feed History requestV statusV tweets)
open HandlerProof WiringProof PathProof
open OutputProof (Outside Faced run askedOf facesIn facesOf usersOf pileV postV entryV Placed)
open OutputProof.Linked (Held Rest linked settled)
open ReplyProof (Pair)
open ForYou

variable {A : Type}

/-! ## 1. The whole path -/

/-- **What a URT method answers, when components share state.** `s` is any server with components that may see what others did.
`liveLinked U` puts the two conversions into it. `J` says that Phoenix has the two published bodies that share `in_network_replies`.
`settled` is the method in which the text of `make_urt_timeline` runs and may panic.

If the method comes back, it refused the request. Or there is a query `q`, a feed `f` and a timeline `T`, where

* the server's own function gave `f` for `q`, and the text of `make_urt_timeline` gives `T` for `f`;
* the answer is `T`, encoded, or an internal error if the encoder fails;
* `q` is a test user's and `f` is empty, or the posts of `f` are those that For You selected, in that order;
* `Accounts`: these posts are made of candidates that one run of Phoenix selected, with the accounts that `ruled` gives them from
  what Thunder answered during the join of that run;
* if there is room for the sort indexes, `T` has one entry for each post, in the order of `f` (`Laid`), and that entry shows the
  accounts of the post (`Entered`).

There is room if the program has overflow checks, IDs are `u64` and the feed is shorter than 2^63. Without overflow checks the
first sort index has to leave it (`Works`).

Nothing is said about a request that never ends or panics, and nothing relates the order of Phoenix to that of For You. -/
theorem answered (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Live (Held A)) (d : (liveLinked U s).Sound)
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
        q.userId ∉ Entry.testUsers ∧ ∃ u r, (liveLinked U s).ForYouDid h₁ q u r ∧ tweets f.items = tweets r.selected ∧ Accounts U K s h₁ r.query f) ∧
      (O.Works (askedOf S q) items ∨ O.checks = true ∧ (∀ x ∈ items, x.kind.Wide) ∧ items.length < 2 ^ 63 →
        Laid U S O q f T ∧ ∀ x ∈ f.items, ∀ p, x.item = .post p → Entered S q T p) := by
  rcases from_request U K s d J z P e urt n meta_ p os done with a | ⟨q, f, h₁, t₁, T, fed, ran, enc, posts, room⟩
  · exact .inl a
  · refine .inr ⟨q, f, h₁, t₁, T, fed, ran, enc, ?_, fun w => ⟨room w, fun x m p hx => (room w).entered m hx⟩⟩
    rcases posts with a | ⟨user, u, r, did, same, src⟩
    · exact .inl a
    · exact .inr ⟨user, u, r, did, same, accounts src⟩

/-! ## 2. Which accounts, and when -/

section
variable {U : Rest A} {K : Knobs A} {q : Query (Held A)} {got : Option (List ReplyProof.Light)} {picked : List (Held A)} {i : Nat} {c : Held A} {us : List Int}

/-- **Each account replied.** The hydrator is on, and the entry of the post names `us`. Then the candidate has no parent ID, `us` has one
to three accounts, and each of them wrote a post in `got`, Thunder's answer, that replies to this one. It is not in the lists of blocked
and muted accounts that the query has, and it did not write this post. The number is the one that Thunder sent, if that is an `i64`.

A candidate without a parent ID can still have ancestors (`accounts_above`). An empty list may also mean that the lookup failed. -/
theorem who_is_named (on : (pairOf U K).reads q = true) (e : named (ruled (pairOf U K) q got picked i c) = some us) :
    us ≠ [] ∧ us.length ≤ 3 ∧ (U.reads.candidate c).inReplyToTweetId = none ∧
    ∀ a ∈ us, ∃ ps, got = some ps ∧ ∃ p ∈ ps, ∃ target, p.replyTo = some target ∧ ReplyProof.u64 target = (U.reads.candidate c).tweetId ∧
      ReplyProof.u64 p.author ∉ (askedIn q).excluded ∧ ReplyProof.u64 p.author ≠ (U.reads.candidate c).authorId ∧
      ServerProof.wrap64 (ReplyProof.u64 p.author).toNat = a ∧ (-2 ^ 63 ≤ p.author ∧ p.author < 2 ^ 63 → a = p.author) := account_replied on e

/-- **Nobody is named** if the hydrator is on and Thunder gave no posts: an error, no channel, or cached posts. -/
theorem nobody_without_posts (on : (pairOf U K).reads q = true) : named (ruled (pairOf U K) q none picked i c) = none := none_replied on

/-- **When the hydrator is off, no reply of this run matters.** The entry names whom the candidate had when it was picked. For a
cached post that can be the accounts of an earlier request. -/
theorem off_keeps_old (off : (pairOf U K).reads q = false) :
    named (ruled (pairOf U K) q got picked i c) = named (ofInts (U.reads.candidate c).followingRepliedUserIds) := by
  unfold ruled
  rw [off, pair_shown]
  rfl

/-- **The switch alone names nobody.** `FollowingRepliedUsersFacepileMaxPosts` is 0 by default (checks/ReplyContext.py compares it). -/
theorem nobody_at_limit_zero (on : (pairOf U K).reads q = true) (most : (K.max q).toInt ≤ 0) : named (ruled (pairOf U K) q got picked i c) = none :=
  none_allowed on most

/-- When it is on: at least 1000 accounts follow the viewer, and `EnableFollowingRepliedUsersFacepile` is set. Its published
default is `false`. -/
theorem when_on : (pairOf U K).reads q = (q.userFeatures.followerCount.any (fun n => decide (1000 ≤ n)) && K.switch q) ∧
    Activation.published "EnableFollowingRepliedUsersFacepile" = some (.ofBool false) := ⟨rfl, ReplyContext.off_by_default.1⟩
end

/-! ## 3. The marshallers -/

section
variable {X : Type} (O : Outside X) (p : Entry.Post) (sort : Int)

/-- **`following_replied_facepile`, from its text**: nothing for an empty list, else all ids, cast to `i64`, under `MUTUAL_REPLIED`. -/
theorem facepile_text : run (O.file [] []) OutputProof.Src.facepile [.post p] = .ok (pileV p) := O.facepile_is p

/-- **`marshal_conversation_module`, from its text.** Every post of the module has the accounts of the post that it is for. So a post
above it gets accounts that replied to another post. See `accounts_above`. -/
theorem module_text (fi : Option (V X)) : Outside.Faces (run O.convoFile OutputProof.Src.marshalConversation [.post p, .int sort, OutputProof.optV id fi])
    ((Entry.moduleIds p).map fun id => ⟨ServerProof.wrap64 id, usersOf p⟩) := O.convo_faced p sort fi

/-- **`marshal_post`, from its text**, makes no facepile. `make_urt_timeline` takes it only for a post without ids. -/
theorem post_text (fi : V X) : Outside.Faces (run O.postFile OutputProof.Src.marshalPost [.post p, .int sort, fi]) [⟨ServerProof.wrap64 p.tweetId, none⟩] :=
  O.post_faced p sort fi

/-- **Ids cost a post its topic.** `marshal_post` puts the answer of `tweet_context_from_post`, a topic or a trend, on its post.
`marshal_conversation_module` puts none on any of its posts. A post without ancestors gets the second one only because of its ids. -/
theorem ids_drop_context (fi : Option (V X)) :
    Outside.Contexts (run O.postFile OutputProof.Src.marshalPost [.post p, .int sort, OutputProof.optV id fi]) [O.content "tweet_context_from_post" [.post p]] ∧
    Outside.Contexts (run O.convoFile OutputProof.Src.marshalConversation [.post p, .int sort, OutputProof.optV id fi]) ((Entry.moduleIds p).map fun _ => .none) :=
  ⟨O.post_contexts p sort _, O.convo_contexts p sort fi⟩

/-- **Ids make a conversation of a post without ancestors.** The name and the kind of its entry depend on them. -/
theorem ids_change_the_entry (nonce : Option Nat) (root : p.ancestors = []) :
    (Entry.renderPost .home nonce p).id = Entry.withNonce nonce (if p.followingRepliedUserIds = [] then s!"tweet-{p.tweetId}" else s!"home-conversation-{p.tweetId}") ∧
    (Entry.renderPost .home nonce p).kind = if p.followingRepliedUserIds = [] then .post else .conversation := by
  have m : Entry.isModule .home p = (!p.followingRepliedUserIds.isEmpty) := by simp [Entry.isModule, root]
  unfold Entry.renderPost
  rw [m]
  cases p.followingRepliedUserIds <;> exact ⟨rfl, rfl⟩
end

/-! ## 4. Not the order, for one feed -/

/-- The same item with other ids. -/
def reassigned (ids : Entry.Post → List Nat) (x : Entry.FeedItem) : Entry.FeedItem :=
  match x.item with | .post p => { x with item := .post { p with followingRepliedUserIds := ids p } } | _ => x

theorem same_count (ids : Entry.Post → List Nat) (init init' : Int) (nonce : Option Nat) (feed : List Entry.FeedItem) : ∀ last last',
    (Entry.renderAll .home init nonce last ((feed.map (reassigned ids)).map (·.item))).length =
      (Entry.renderAll .home init' nonce last' (feed.map (·.item))).length := by
  induction feed with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    intro last last'
    have a := OutputProof.Linked.entry_given init nonce last (reassigned ids x).item
    have b := OutputProof.Linked.entry_given init' nonce last' x.item
    have same : OutputProof.Linked.hasEntry (reassigned ids x).item = OutputProof.Linked.hasEntry x.item := by
      unfold reassigned; split
      · next e => rw [e]; rfl
      · rfl
    rw [same, ← b] at a
    simp only [List.map_cons, Entry.renderAll]
    cases ha : Entry.renderItem .home init nonce last (reassigned ids x).item with
    | none =>
      rw [ha] at a
      cases hb : Entry.renderItem .home init' nonce last' x.item with
      | none => exact ih _ _
      | some _ => rw [hb] at a; cases a
    | some _ =>
      rw [ha] at a
      cases hb : Entry.renderItem .home init' nonce last' x.item with
      | none => rw [hb] at a; cases a
      | some _ => exact congrArg (· + 1) (ih _ _)

/-- **The ids move nothing.** `Entry.timeline` is what `make_urt_timeline` gives (`TimelineOutput.timeline_text`). With any other ids on
the posts of **one given feed** it has the same posts in the same order and the same sort indexes. Other parts of an entry can change, as
`ids_change_the_entry`, `facepile_text` and `ids_drop_context` say.

This is about `make_urt_timeline` alone. That Phoenix has picked its candidates before the hydrator runs is in `Accounts`. Its late filters
and the selector and filters of For You come after it. Here they are any functions that `Live.Sound` and `Passes` allow, and may look at the ids. -/
theorem ids_move_nothing (ids : Entry.Post → List Nat) (client : Entry.Client) (nowId : Int) (t : Entry.TimelineInput) (feed : List Entry.FeedItem) :
    let es := (Entry.timeline client nowId .home t (feed.map (reassigned ids))).entries
    let es' := (Entry.timeline client nowId .home t feed).entries
    es.filterMap Entry.Entry.focal = es'.filterMap Entry.Entry.focal ∧ es.map (·.sortIndex) = es'.map (·.sortIndex) := by
  refine ⟨?_, ?_⟩
  · rw [Entry.timeline_posts, Entry.timeline_posts]
    unfold Entry.shownPosts
    rw [List.map_map, List.filterMap_map, List.filterMap_map]
    refine congrArg (List.filterMap · feed) (funext fun x => ?_)
    simp only [Function.comp_def, reassigned]
    cases e : x.item <;> simp only [e]
  · rw [Entry.timeline_sorts, Entry.timeline_sorts]
    have : (Entry.timeline client nowId .home t (feed.map (reassigned ids))).entries.length = (Entry.timeline client nowId .home t feed).entries.length := by
      simp only [Entry.timeline, List.length_cons, List.length_append, Entry.place_length, List.length_nil]
      rw [same_count ids]
    rw [this]

/-! ## 5. The assumptions can be met -/

/-- **What `Passes` asks of a filter of For You** is about posts, not about whole items. `AdAdjacentServedFilter` moves items and writes a new
`position` into each. A filter that does this to some of its items gives no new post, so `Passes` allows it. But the items that it gives need
not be among those that it got: the second part has one that is not. -/
theorem renumbering_allowed {X : Type} :
    (∀ xs cs : List (FeedItem X), (∀ x ∈ xs, x ∈ cs) → ∀ x ∈ numbered xs, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) ∧
    ∃ cs : List (FeedItem X), ∃ x ∈ numbered cs, x ∉ cs := by
  refine ⟨fun _ _ => numbered_posts, [⟨5, .unset⟩], ⟨0, .unset⟩, List.mem_singleton.2 rfl, fun m => ?_⟩
  have e := congrArg FeedItem.position (List.mem_singleton.1 m)
  exact absurd e (show ¬(0 : Int) = 5 by decide)

/-- **For any other components** that treat posts, ids and the cell as this release does. `serverOf U K s` is `s` with the four texts. That
the two bodies and the conversions mean the same candidate is proved (`faithful`). -/
theorem met {U : Rest A} {K : History (Held A) Built → Knobs A} {s : Site (Held A)} (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q)
    (thunder : ∀ h k q, k.type = "ThunderSource" → (s.inner h).on k q = !(askedIn q).cached)
    (reader : ∀ h k q, k.type = "FollowingRepliedUsersHydrator" → (s.inner h).on k q = (pairOf U (K h)).reads q)
    (late : ∀ h, ∀ k ∈ phoenix.post, k.type ≠ "FollowingRepliedUsersHydrator" → ∀ q cs o,
      ((((s.inner h).hydrator k).comp.apply q cs o).map fun c => ((pairOf U (K h)).shown c, (pairOf U (K h)).seen c)) =
        cs.map fun c => ((pairOf U (K h)).shown c, (pairOf U (K h)).seen c))
    (lateFilters : ∀ h, ∀ k ∈ phoenix.postFilters, ∀ q cs, ∀ c ∈ ((s.inner h).filter k q cs).1, c ∈ cs)
    (outerQuery : ∀ h k q r, (((s.outer h).query k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies)
    (innerQuery : ∀ h k q r, (((s.inner h).query k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies)
    (others : ∀ h k q items, k ≠ scoredPosts → (s.outer h).source k q = some items → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs,
      ∀ x ∈ ((s.outer h).filter k q cs).1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p)
    (selector : ∀ h q cs, ∀ x ∈ ((s.outer h).select forYou.selector q cs).1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) :
    let s' := serverOf U K s
    liveLinked U s' = s' ∧ (liveLinked U s').Sound ∧ Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s') ∧ Quiet s' ∧ Passes s' :=
  have m := server_met enable thunder reader late lateFilters
  ⟨server_linked U K s, m.1, m.2, server_quiet outerQuery innerQuery, server_passes others filters selector⟩

/-! ## 6. Requests that the kernel runs -/

section
open SharedTimeline.Example (server knobs request one none_ bare replies_show)

/-- **One server meets every assumption of `answered`.** The kernel runs its requests from the text of the method to the entries. -/
theorem example_met : liveLinked SharedTimeline.Example.U server = server ∧ (liveLinked SharedTimeline.Example.U server).Sound ∧
    Pair.InPhoenix (fun _ => pairOf SharedTimeline.Example.U knobs) (liveLinked SharedTimeline.Example.U server) ∧ Quiet server ∧ Passes server := SharedTimeline.Example.met

/-- **Replies change the timeline.** Viewer 5 has 1000 followers. Accounts 20 and 30 replied to post 1, and 20 to post 6. Both entries become
conversations with these accounts, though no reply has an entry. For viewer 6, with 999 followers, the same posts are in the same places
without accounts. -/
theorem replies_change_it : request 5 = .entries
    [none_ "cursor-top-1001" 1001, one "home-conversation-1" 1000 1 (some [20, 30]), one "tweet-5" 999 5, one "home-conversation-6" 998 6 (some [20]),
     one "tweet-7" 997 7, none_ "relevanceprompt-feed-survey-prompt" 996, none_ "cursor-bottom-995" 995] ∧ request 6 = bare ∧ bare ≠ request 5 :=
  ⟨replies_show, SharedTimeline.Example.no_accounts.1, by rw [replies_show]; decide +kernel⟩

/-- **When there are none.** The number of followers is unknown, or the switch is as published. -/
theorem no_accounts : request 4 = bare ∧ request 8 = bare := SharedTimeline.Example.no_accounts.2

/-- **When Thunder does not answer.** An error gives a timeline without posts. A panic ends the request, and a call that never ends
leaves it open. -/
theorem thunder_down : request 9 = .entries [none_ "cursor-top-1001" 1001, none_ "relevanceprompt-feed-survey-prompt" 1000, none_ "cursor-bottom-999" 999] ∧
    request 10 = .panicked ∧ request 11 = .silent := SharedTimeline.Example.no_posts

/-- **Old accounts.** Both requests get post 1 from the cache with account 20, and Thunder is not asked. The hydrator removes the account.
For viewer 12 it is off, and the timeline names 20. -/
theorem old_accounts :
    request 7 = .entries [none_ "cursor-top-1001" 1001, one "tweet-1" 1000 1, none_ "relevanceprompt-feed-survey-prompt" 999, none_ "cursor-bottom-998" 998] ∧
    request 12 = .entries [none_ "cursor-top-1001" 1001, one "home-conversation-1" 1000 1 (some [20]), none_ "relevanceprompt-feed-survey-prompt" 999,
      none_ "cursor-bottom-998" 998] := SharedTimeline.Example.old_accounts

/-- **Accounts below a post that they did not reply to.** For viewer 14 the hydrator of the core data finds no post, as the one of the
release may. So the reply 2 has the ancestor 1 but no parent ID, and the hydrator of the accounts takes it for a root post. Account 50
replied to 2 only. The text of the conversation has it below 1 and 2. -/
theorem accounts_above : (SharedTimeline.Example.feed 14).map (fun p => (p.tweetId, p.ancestors, p.inReplyToTweetId, p.followingRepliedUserIds)) = [(2, [1], 0, [50])] ∧
    ∀ p ∈ SharedTimeline.Example.feed 14, ∀ (O : Outside (Held Unit)) (sort : Int) (fi : Option (V (Held Unit))),
      Outside.Faces (run O.convoFile OutputProof.Src.marshalConversation [.post p, .int sort, OutputProof.optV id fi]) [⟨1, some [50]⟩, ⟨2, some [50]⟩] := by
  refine ⟨SharedTimeline.Example.above.1, fun p m O sort fi => ?_⟩
  have e : OutputProof.facesOf p ∈ (SharedTimeline.Example.feed 14).map OutputProof.facesOf := List.mem_map_of_mem m
  rw [SharedTimeline.Example.above.2, List.mem_singleton] at e
  exact e ▸ O.convo_faced p sort fi

/-- **Phoenix's order need not last.** For viewer 13 the selector of For You turns the list around, which `Passes` allows. -/
theorem other_order : request 13 = .entries
    [none_ "cursor-top-1001" 1001, none_ "relevanceprompt-feed-survey-prompt" 1000, one "tweet-7" 999 7, one "home-conversation-6" 998 6 (some [20]),
     one "tweet-5" 997 5, one "home-conversation-1" 996 1 (some [20, 30]), none_ "cursor-bottom-995" 995] := SharedTimeline.Example.other_order
end

/-- **Each text counts.** The five texts one after the other, without the pipelines. Then with one of them changed, at eight places on
the way of the ids. Each change shows in the timeline. -/
theorem each_text_counts : open Edited in
    ({} : Chain).entries = some [with_ 1 [20, 30], plain 5, with_ 6 [20], plain 7] ∧
    ({ replies := { source := ReplyProof.Edited.noWrite } } : Chain).entries = some [plain 1, plain 5, plain 6, plain 7] ∧
    ({ replies := { hydrate := ReplyProof.Edited.withSelf } } : Chain).entries = some [with_ 1 [10, 20, 30], plain 5, with_ 6 [20], plain 7] ∧
    ({ replies := { map := ReplyProof.Edited.withBlocked } } : Chain).entries = some [with_ 1 [20, 30, 40], plain 5, with_ 6 [20], plain 7] ∧
    ({ posts := otherUsers } : Chain).entries = some [plain 1, plain 5, plain 6, plain 7] ∧
    ({ timeline := rootsPlain } : Chain).entries = some [plain 1, plain 5, plain 6, plain 7] ∧
    ({ module_ := bareModule } : Chain).entries = some [("home-conversation-1", [⟨1, none⟩]), plain 5, ("home-conversation-6", [⟨6, none⟩]), plain 7] ∧
    ({ facepile := otherKind } : Chain).entries = some [("home-conversation-1", [⟨1, none⟩]), plain 5, ("home-conversation-6", [⟨6, none⟩]), plain 7] ∧
    ({ facepile := ownId } : Chain).entries = some [with_ 1 [1, 1], plain 5, with_ 6 [6], plain 7] := Edited.each_text_counts

end SharedTimeline
