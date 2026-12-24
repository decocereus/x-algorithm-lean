import ViewerToFeedProof.Changed
import ViewerToFeedProof.Others
import ViewerToFeedProof.Viewers

/-!
# From the viewer of a request to the posts of the feed

`FullPostFeed` runs Phoenix on full posts behind one For You request, but the query of that run is a constant of the example. Two viewers get the same run. Here the query is made from that of the
server, and the viewer decides what comes back.

The field that is carried is `viewer_id`. **The message has no muted accounts, and the query that Phoenix gets has none either**: `QueryBuilder::build` leaves `muted_user_ids` empty, and only Phoenix has a
`MutedUserIdsQueryHydrator`. So the way is this, and every step but the third is a text of X:

1. the handler and `QueryBuilder::build` put `viewer_id` into `query.user_id`, and For You hands that query to its first source;
2. `run_pipeline` calls Phoenix with it;
3. `Full.enter` puts `user_id` and `muted_user_ids` into the query of the run on full posts. In X there is one type and no such step;
4. `MutedUserIdsQueryHydrator` asks the social graph for `query.user_id`, and its `update` writes the answer to `muted_user_ids`;
5. `AuthorSocialgraphFilter` reads `muted_user_ids` and the author of each full post, and removes the posts of muted accounts.

* `viewer_reaches_phoenix`: if a For You method comes back with ordinary posts, they are from a finished run whose query is for the `viewer_id` of the message. It holds for any Phoenix.
* `published_updates_keep`: X's `update` texts meet the one new premise.
* `lookup_text`, `lookup_in_run`: what the texts of the hydrator do, for any viewer and any answers.
* `conditions_hold`: a server meets every premise.
* `viewers_differ`: **four messages that differ only in `viewer_id` get the feeds [1, 2], [6], [6, 1, 2] and [6, 1, 2]** from one server with one table of mutes.
* `mutes_behind_feeds`: the run behind each of these feeds, with what it removed and the mutes that it read.
* `fixed_query`, `nobody_asks`, `other_answer`: what happens without the link, without the lookup, and with another answer.

What is made up. The posts, the table of mutes and all other services are written down, and all scorers are off. Of the server's query only two fields are carried, and the rest of the query of Phoenix is that
of the case. The server reads the id, the author and the reposted id of a full post and gets a fixed verdict. **No final score is carried to the server.** `notes/ViewerToFeed.md` has the limits. Nothing here
says that such a request happens on X, or how often.

The texts are those of xai-org/x-algorithm (Apache-2.0) at 706805eb64838b32149655d53aad106794f71122. This file and its folder add none.
-/
namespace ViewerToFeed
open ServerProof (tweets V Query queryV)
open WiringProof (Built forYou)
open PathProof (Live Method Got)
open OutputProof.Linked (Held Rest)
open SharedTimeline (Links)
open FullPostFeed (Full Stage Sound FromRun)
variable {Q C A X : Type}

/-! ## 1. Any request, any Phoenix -/

/-- **From the `viewer_id` of a message to the query of the run behind the feed.** `done` is a call of one of the four For You methods that came back.

The premises are those of `FullPostFeed.request_to_run` and one more. `Keeps` says that `update` of the query hydrators of For You leaves `user_id` and `muted_user_ids` alone. No premise speaks of a finished
run, of a mute, or of a post in the feed.

The conclusion. The request was refused, or it got a feed `f` and shows it. Then `f` has no ordinary post, or its ordinary posts are from one finished run of `c` (`FromRun`), and the query `q` that this run got
is for the viewer of the message, `q.userId = p'.viewerId`, with an empty list of muted accounts (`Fresh`). What the run does with it is up to `c.enter`. -/
theorem viewer_reaches_phoenix {D : OuterSource.Reads (Held A)} {W : ServerProof.History (Held A) Built → OuterComposition.World D} (U : Rest A) (c : Full Q C A) {s : Live (Held A)}
    (link : Links U s) (d : Sound c.stages s) (T : OuterComposition.FromTexts D W s) (keep : Keeps s) (e : Method) (n : Nat) (meta_ : Held A) (p : Option ForYou.Entry.ProtoQuery)
    (os : List (String × String)) {h t : ServerProof.History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : OuterComposition.ends U e h (ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, ServerProof.requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (ServerProof.statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁ t₂, Got s.server e meta_ p os h t v p' q₀ f t₀ t₁ t₂ ∧ (tweets f.items = [] ∨ ∃ q r₀, FromRun U c s (h ++ t₀) t₁ f q r₀ ∧ Fresh p'.viewerId q) :=
  request_carried U c link d T keep e n meta_ p os done

/-- **X's texts meet `Keeps`.** If each query hydrator of For You has its published `update`, the two fields stay. `MutedUserIdsQueryHydrator` would write one of them, and it is not in For You. -/
theorem published_updates_keep {s : Live X} (texts : ∀ h, NetworkProof.AlwaysFollows (s.outerQuery h) forYou) : Keeps s := texts_keep texts

/-! ## 2. The lookup -/

/-- **The two texts of `MutedUserIdsQueryHydrator`**, for any query `q`, any default query `d` and any social graph. `hydrate` asks for `q.userId` and gives back what the service said, or its error. `update`
writes that list and nothing else. -/
theorem lookup_text (d q h : Query X) (f : Nat → List Int) (g : Nat → String) :
    FieldProof.hydrated (service d fun n => .ok (f n)) FieldProof.Src.mutedUserIdsQueryHydrator "socialgraph_client" q =
      .ok (.ok (queryV { d with userFeatures.mutedUserIds := .list ((f q.userId).map .int) }), []) [] ∧
    FieldProof.hydrated (service d fun n => .error (g n)) FieldProof.Src.mutedUserIdsQueryHydrator "socialgraph_client" q = .ok (.err (.str (g q.userId)), []) [] ∧
    NetworkProof.applied "MutedUserIdsQueryHydrator" (queryV q) (queryV h) = some (queryV { q with userFeatures.mutedUserIds := h.userFeatures.mutedUserIds }) :=
  ⟨hydrate_text d q f, hydrate_fails d q g, update_is q h⟩

/-- **The same inside the run on full posts.** On the query that `enter` makes for the viewer `n`, the hydrator of `viewed` finds `f n`, and after its `update` the query has this list. -/
theorem lookup_in_run (f : Nat → List Int) (c : PhoenixSelectionProof.Examples.Case) (n : Nat) (ids : List Int) (h : FiveProof.History Float) (k : Built) :
    let x := lookups { muted := fun n => .ok (f n) } h k
    let q := entered c n ids
    x.hydrate q = some (.ok (withMuted q (f n))) ∧ x.update q (withMuted q (f n)) = withMuted q (f n) ∧ mutedOf (withMuted q (f n)) = f n := lookup_gives f c n ids h k

/-! ## 3. Requests with posts -/

/-- **A server meets all premises of `viewer_reaches_phoenix`**, whatever `P` stands in the place of Phoenix. -/
theorem conditions_hold (P : Stage OuterComposition.Example.Z) :
    Links OuterComposition.Example.U (FullPostFeed.Example.server P) ∧ Sound P (FullPostFeed.Example.server P) ∧
      OuterComposition.FromTexts OuterComposition.Example.forms (fun _ => OuterComposition.Example.world FullPostFeed.Example.around) (FullPostFeed.Example.server P) ∧
      Keeps (FullPostFeed.Example.server P) := all_met P

/-- **The viewer decides the feed.** One server, one Phoenix, one list of seven posts and one table of mutes. The messages differ in `viewer_id` only (`asks`). 5 muted the author of 6. 9 muted the author of all
other posts. 8 muted nobody. For 10 the lookup fails, and the feed is that of someone who muted nobody. -/
theorem viewers_differ : feedOf (viewed table silent).stages 5 = some [1, 2] ∧ feedOf (viewed table silent).stages 9 = some [6] ∧
    feedOf (viewed table silent).stages 8 = some [6, 1, 2] ∧ feedOf (viewed table silent).stages 10 = some [6, 1, 2] := ⟨feed_five, feed_nine, feed_eight, feed_ten⟩

/-- **The run behind each feed.** `Shown g c v ids removed muted`: the request of `v` comes back with the ordinary posts `ids`, and they are from one finished run on a query for `v` without mutes. That run
selected `ids` and removed `removed`, and the query of its response has the mutes `muted`. Post 6 is removed for 5, and 2, 1 and 4 for 9. -/
theorem mutes_behind_feeds : Shown table silent 5 [1, 2] [1, 5, 30, 6, 4] [7] ∧ Shown table silent 9 [6] [1, 5, 30, 2, 1, 4] [1] ∧ Shown table silent 8 [6, 1, 2] [1, 5, 30, 4] [] ∧
    Shown table silent 10 [6, 1, 2] [1, 5, 30, 4] [] := ⟨shown_five, shown_nine, shown_eight, shown_ten⟩

/-! ## 4. Negative controls -/

/-- **Without the link the viewer does not matter.** `fixed` is the same Phoenix with an `enter` that ignores the request, as in `FullPostFeed`. 9 then gets the feed of 5, with posts by an account that 9
muted. -/
theorem fixed_query : feedOf fixed.stages 9 = some [1, 2] ∧ feedOf (viewed table silent).stages 9 = some [6] := ⟨fixed_feed, feed_nine⟩

/-- **The id alone removes nothing.** If nobody asks the table, 5 gets post 6. -/
theorem nobody_asks : feedOf (viewed unasked silent).stages 5 = some [6, 1, 2] ∧ feedOf (viewed table silent).stages 5 = some [1, 2] := ⟨unasked_feed, feed_five⟩

/-- **The answer of the service matters.** The same message of 5 gets [6] if the table says that 5 muted the account 1. -/
theorem other_answer : feedOf (viewed changed silent).stages 5 = some [6] ∧ feedOf (viewed table silent).stages 5 = some [1, 2] := ⟨changed_feed, feed_five⟩

end ViewerToFeed
