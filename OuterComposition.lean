import OuterCompositionProof.Request
import OuterCompositionProof.Posts
import OuterCompositionProof.Pushed
import OuterCompositionProof.Network
import OuterCompositionProof.Requests
import OuterCompositionProof.Many
import OuterCompositionProof.Changed
import OuterCompositionProof.Finished
import OuterCompositionProof.Timeline

/-!
# One request to For You, with the texts of its sources, filters and selector joined

`OuterSources`, `OuterFilters` and `BlenderPath` each run a part of `ForYouCandidatePipeline` from X's text, and each has an outside world of its own. `ForYouPath` and `SharedTimeline` follow a request
from the call to the response, and assume that this part adds no post. This file joins them. It has one outside world for all of these texts, one server, and one theorem from the request to the response.

It is about `get_for_you_feed`, `get_debug_for_you_feed`, `get_for_you_feed_urt` and `get_debug_for_you_feed_urt`. "All four" means these. The other eight handlers of the server, Following among them, are
not here.

1. `one_world`, `texts_fit`: the sources, the filters and the selector read the same items, and every sound server can have all eleven texts at once.
2. `passes`, `network`: the assumptions of `SharedTimeline` and `NetworkFlag` about For You follow. That no source, filter or selector of For You adds a post is not assumed any more.
3. `request_to_response`: what a finished call of any of the four methods did.
4. `few_posts`: each post is from the run of Phoenix that this request waited for, and no more often than that run selected it. `never_selected`, `ad_for_post`, `pushed_post`: more about posts.
5. `met`, `finished`: the assumptions can be met, and a request finishes.
6. `lost`, `lost_timeline`, `still_there`, `still_answered`, `lost_to_an_ad`, `lost_to_the_cut`, `edits`, `copies`: runs by the kernel, each about one made-up request, and in `still_answered` a general step to the timeline. A pushed post can be missing as a push item and as a post,
and still be there in an answer, a carousel or an ad.

**Two rules for the selector, and only one is proved here.** It gives no *post* that it did not get (`selector_posts`). That it makes no *push item* is another statement, which this file neither proves nor
uses. The first does not imply the second: `OuterSources.forged_push` has a selector that keeps the first and breaks the second.

The clients, what is on, and the bodies of Phoenix's components are not proved here. `notes/OuterComposition.md` lists what is assumed.
-/
namespace OuterCompositions
open OuterComposition
open ServerProof (V Query FeedItem Feed History statusV requestV tweets)
open WiringProof PathProof
open StageProof (Trace sourceCall)
open OutputProof.Linked (Held Rest)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked madeOf)
open BlenderProof (postsOf)
open OuterSource (Copy Clients lookup)
open ForYou

variable {X : Type} {D : OuterSource.Reads X} {W : History X Built → World D}

/-! ## 1. One world and one server -/

/-- **An item of the seven sources is an ad for the filters and for the selector if `AdsSource` made it**, and only then. A post is no ad for them. -/
theorem one_world (W : World D) (m : OuterSource.Made) :
    OuterFilter.isAd W.filters (D.feed m) = (match m.piece with | .ad _ => true | _ => false) ∧
    (∀ x, (D.feed m).item = .other x → (W.blender.kind x = "Item::Ad" ↔ ∃ v, m.piece = .ad v)) ∧
    ∀ (i : FeedItem X) p, i.item = .post p → OuterFilter.isAd W.filters i = false :=
  ⟨(ads_are_ads W m).1, (ads_are_ads W m).2, fun _ _ h => post_no_ad W h⟩

/-- **Every sound server whose store agrees with the world can have all these texts at once**: seven sources, three filters and the selector with its ads blenders, for any clients. `Agrees` says that the store from which `enable` reads
holds what the query and the world hold. `n` is fuel for the selector. -/
theorem texts_fit {C : History X Built → Trace (Query X) (FeedItem X) Built → Clients} {n : Nat} {s : Live X} (d : s.Sound) (A : ∀ h, Agrees (W h).filters (s.outer h)) :
    (assembled W C n s).Sound ∧ FromTexts D W (assembled W C n s) := assembled_meets d A

/-! ## 2. The assumptions of the earlier files -/

/-- **`SharedTimeline.Passes` from the texts.** It is about the same server, whose join refuses components that For You does not list. -/
theorem passes {s : Live X} (d : s.Sound) (T : FromTexts D W s) : SharedTimeline.Passes (OuterSource.onlyWired s) ∧ (OuterSource.onlyWired s).server = s.server :=
  ⟨T.passes, OuterSource.only_server d.outerSorts⟩

/-- **`NetworkProof.Passes` from the texts of For You and of `candidates_to_scored_posts`.** Left is `inner`: no component of Phoenix behind its sources makes a post. `texted_in` says that any site can
meet `InSite`. -/
theorem network {A : Type} {D : OuterSource.Reads (Held A)} {W : History (Held A) Built → World D} {s : Site (Held A)} (U : Rest A) (T : InSite D W s)
    (inner : ∀ h, NetworkProof.NoNew ((s.inner h).pipeline phoenix) fun x p => (U.reads.candidate x).tweetId = p) :
    NetworkProof.Passes (OutputProof.Linked.linked U s) fun x => (U.reads.candidate x).tweetId := T.linked_passes U inner

theorem network_met (C : History X Built → Clients) (n : Nat) (s : Site X) (A : ∀ h, Agrees (W h).filters (s.outer h)) :
    InSite D W { s with outer := fun h => texted (W h) (C h) n (s.outer h) } := texted_in C n s A

/-- **The selector gives no post more often than it got it**, and no new or altered one. This is about posts alone. It says nothing about push items, ads or other items that a selector could make. -/
theorem selector_posts {s : Live X} (T : FromTexts D W s) {h : History X Built} {q : Query X} {cs : List (FeedItem X)} {h' t : Trace (Query X) (FeedItem X) Built} {r : List (FeedItem X) × List (FeedItem X)}
    (ran : (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t) (p : Entry.Post) : (postsOf r.1).count p ≤ (postsOf cs).count p := BlenderProof.selected_count T.blends ran p

/-! ## 3. From the request to the response -/

section
variable {A : Type} {D : OuterSource.Reads (Held A)}

/-- **One request, from the call to the response, for all four For You methods.** `s` is any server with the two conversions in it. If the method comes back, it refused the request, or

1. the server admitted the request with a query `q₀`, and the method changed it to `q`;
2. its own function gave the feed `f` for `q`. For a test user it is empty. For everyone else it is `Served`: the sources answered, two filters, the selector and the third filter each took what
   the step before gave, the first 48 items stayed, and cards and a frame came on top. The posts are from the one run of Phoenix whose response the join of this request got (`FromRun`, see `few_posts`);
3. the response shows `f`. In the URT methods that is a timeline with one entry for each post, in the order of `f`, if there is room for the sort indexes.

Assumed are `Live.Sound`, that the texts are the components (`FromTexts`), and two things about the cell that two components of Phoenix share (`InPhoenix`, `Quiet`). Nothing is assumed about the posts,
ads or other items that a component gives, keeps or drops. -/
theorem request_to_response (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound) (T : FromTexts D W s)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (e : Method)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁ t₂,
      let S := (liveLinked U s).server
      let q := e.adapt S meta_ p' q₀
      p = some p' ∧ t = t₀ ++ t₁ ++ t₂ ∧ S.Admitted p' ((e.given os).getD []) .forYou h q₀ t₀ ∧
      S.feed q (h ++ t₀) = .ok f t₁ ∧
      ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨ q.userId ∉ Entry.testUsers ∧ Served U K (W (h ++ t₀)) s (h ++ t₀) q f) ∧
      Response U s e meta_ q f (h ++ t) v := OuterComposition.request_to_response U K s d T J z e n meta_ p os done

/-! ## 4. The posts -/

/-- **At most 35 posts, all from the run of Phoenix that this request waited for, each no more often than that run selected it.** There are no posts, or:

1. For You answered `r` with the calls `u`. In these calls its sources were joined for the query of `r`, and `rs` are their answers;
2. Phoenix answered `r'` to the same query. `ScoredPostsSource` is the first source, and its answer in `rs` is the whole response of that run: a post for each selected candidate, and the carousel;
3. `r'` has at most 35 selected candidates, and the response has no more posts than that;
4. for each post `p`, in every field but the frame that the server may add (`bare`), the response has it no more often than there are selected candidates of `r'` that `candidates_to_scored_posts` makes into
   `p`. The same holds for each ID.

It does not say in which order the posts are, or which are missing. `v` is what the request had done when Phoenix started, and which part of the join that was is left open by `Live.Sound`. -/
theorem few_posts {U : Rest A} {K : History (Held A) Built → Knobs A} {W : World D} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} (S : Served U K W s h q f) :
    (tweets f.items).length ≤ 35 ∧ (tweets f.items = [] ∨ ∃ u r rs v t r', let h' := Site.asked (h ++ v) r.query
      (liveLinked U s).ForYouDid h q u r ∧ Within [] u (((liveLinked U s).outerRun h).fetches.join ((asked (liveLinked U s) h r.query).map (sourceCall r.query))) rs ∧
      (liveLinked U s).PhoenixDid h' r.query t r' ∧
      (asked (liveLinked U s) h r.query)[0]? = some scoredPosts ∧ rs[0]? = some (some ((liveLinked U s).items ((liveLinked U s).cells h' r.query t) (returned r'))) ∧
      (tweets f.items).length ≤ r'.selected.length ∧ r'.selected.length ≤ 35 ∧
      (∀ p, ((postsOf f.items).map bare).count p ≤ (r'.selected.map (madeOf U s r'.query)).count p) ∧
      ∀ id, (tweets f.items).count id ≤ (r'.selected.map fun c => (U.reads.candidate c).tweetId).count id) := S.posts

/-- **A post that Phoenix never selects is in no feed.** -/
theorem never_selected {U : Rest A} {K : History (Held A) Built → Knobs A} {W : World D} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} (S : Served U K W s h q f) {id : Nat}
    (no : ∀ h' q' t r', (liveLinked U s).PhoenixDid h' q' t r' → ∀ c ∈ r'.selected, (U.reads.candidate c).tweetId ≠ id) : id ∉ tweets f.items := S.never no

/-- **A control.** An earlier form of `few_posts` only said that *some* list of at most 35 posts has each ID at least as often. Any short list does that for itself, whoever made it. So that form gave a
bound and no origin. -/
theorem bound_alone (is : List (FeedItem X)) (few : (tweets is).length ≤ 35) :
    ∃ items : List (FeedItem X), (postsOf items).length ≤ 35 ∧ ∀ id, (tweets is).count id ≤ ((postsOf items).map (·.tweetId)).count id := OuterComposition.bound_alone is few
end

/-- **An ad of an account behind one of Phoenix's posts is taken out, whatever becomes of that post**, if the filter is on. The selector does not get it. The account wrote the post, the post that it reposts,
or an ancestor. The filter runs before the selector and the cut, which can still take the post. -/
theorem ad_for_post {W : World D} {s : Live X} {h : History X Built} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} {rs : List (Option (List (FeedItem X)))}
    {out : BlenderProof.Selected X} (F : Flow W s h t r rs out) {i : FeedItem X} {x : X} {a : OuterFilter.Ad} (on : OuterFilter.organicOn W.filters r.query = true) (came : i ∈ merged rs)
    (ad : OuterFilter.adOf W.filters i = some (x, a)) (known : OuterFilter.isU64 a.author = true) {p : Entry.Post} (post : p ∈ postsOf (phoenixItems s h r.query rs))
    (behind : OuterFilter.Behind p a.author.toNat) :
    i ∈ r.filtered ∧ i ∉ (OuterFilter.early W.filters r.query (merged rs)).1 := F.ad_for_post on came ad known post behind

/-- **A finished request that names a pushed post.** `Copy id` is an ordinary post with that ID, or a plain repost of it.

1. The source for it was on and asked for it. It gave one push item if the service knew the post, and nothing if not.
2. No other of the seven sources gave a push item.
3. In both cases each copy from Phoenix was filtered out, and the answer has none.

Two things this does not say. It leaves open whether the *selector* makes a push item, since `selector_posts` is about posts. And it does not say that post `id` is nowhere in the answer: `Copy` is about the
IDs of a post and of the post that it reposts. An answer or a quote, a carousel, or an ad can still carry it (`still_there`, `still_answered`). -/
theorem pushed_post {s : Live X} {h : History X Built} {q : Query X} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
    (T : FromTexts D W s) (A : ∀ h, Agrees (W h).filters (s.outer h)) (did : s.ForYouDid h q t r) {id : Nat} (asks : r.query.pushToHomePostId = some id) :
    ∃ rs, Within [] t ((s.outerRun h).fetches.join ((asked s h r.query).map (sourceCall r.query))) rs ∧
      (∃ (i : Nat) (k : Built) (o : Option (List (FeedItem X))) (C : Clients), (asked s h r.query)[i]? = some k ∧ k.type = "PushToHomeSource" ∧ rs[i]? = some o ∧
        ((∃ p, p.post = id ∧ o = some [D.feed { piece := .push p }] ∧ ∃ m c, C.core [id] = .gave m ∧ lookup id m = some (.ok (some c))) ∨
          ((o = none ∨ o = some []) ∧ ∃ m, C.core [id] = .gave m ∧ ∀ c, lookup id m ≠ some (.ok (some c))))) ∧
      (∀ (i : Nat) (k : Built) (items : List (FeedItem X)), (asked s h r.query)[i]? = some k → k ≠ scoredPosts → k.type ≠ "PushToHomeSource" → rs[i]? = some (some items) →
        ∀ x ∈ items, ∃ m, x = D.feed m ∧ ∀ p, m.piece ≠ .push p) ∧
      (∀ y ∈ merged rs, Copy id y → y ∈ r.filtered) ∧ ∀ x ∈ r.selected, ¬ Copy id x := pushed T A did asks

/-! ## 5. Runs by the kernel -/

open OuterComposition.Example

/-- **A server meets every assumption of `request_to_response`**, for each `Case`. Its clients and other components are made up. -/
theorem met (c : Case) : (liveLinked U (server c)).Sound ∧ FromTexts forms (fun _ => world c) (server c) ∧ Pair.InPhoenix (fun _ => pairOf U noReplies) (liveLinked U (server c)) ∧ Quiet (server c) :=
  Example.met c

/-- **A call of `get_for_you_feed` finished**, and what `request_to_response` says is true of it. It names post 6 as pushed, the service does not know it, and Phoenix has it. The feed has six posts, so
`few_posts` names the run of Phoenix that they are from. -/
theorem finished : ∃ v outs t, answer { look := .missing } .plain 6 = .ok (v, outs) t ∧ itemsIn v = some without6 ∧
    ∃ q f t₀, q.userId ∉ Entry.testUsers ∧ tweets f.items = [1, 2, 3, 4, 5, 7] ∧ Served U (fun _ => noReplies) (world { look := .missing }) (server { look := .missing }) t₀ q f ∧
      v = .ok (ServerProof.respondV (Method.plain.header (linked_ { look := .missing }).server caller) (ServerProof.feedMessage f)) := Example.finished

/-- **In these requests a pushed post is neither a push item nor a post, with X's selector.** The lookup of post 6 finds nothing, leaves it out or fails, and the ordinary post 6 is filtered out. It is an
example, not a rule: nothing else in this feed carries post 6. -/
theorem lost : ∀ look ∈ [OuterSource.Example.Look.missing, .absent, .failed], stages { look } (Example.asked (some 6)) = some ⟨[("Item::Ad", 101), ("Item::Post", 6)], 0, without6⟩ := Example.lost

/-- **The timeline of the same request has no entry that shows post 6.** Again this is one request. With the lookup answered it has one, `push-to-home-6`, as the first after the cursor (`timeline_found`). -/
theorem lost_timeline : timeline { look := .missing } 6 = some [("cursor-top-1001", 1001, []), ("relevanceprompt-feed-survey-prompt", 1000, []), ("tweet-1", 999, [1]), ("promoted-tweet-100-ab", 998, []),
    ("tweet-2", 997, [2]), ("tweet-3", 996, [3]), ("tweet-4", 995, [4]), ("tweet-5", 994, [5]), ("tweet-7", 993, [7]), ("cursor-bottom-992", 992, [])] := timeline_lost

/-- **The same failed lookup, and post 6 is still there.** An ad for post 6 stays, and a carousel with it stays. The filter looks at ordinary posts alone. The last line is a whole call of
`get_for_you_feed` with that carousel. -/
theorem still_there :
    (stages { look := .missing, ads := [(6, 900, 1)] } (Example.asked (some 6))).map (fun r => (r.filtered, r.has "Item::Ad" 6, forms_ (some r) 6)) = some ([("Item::Post", 6)], true, some (false, false)) ∧
    (stages { look := .missing, ads := [], video := [6, 8, 9] } (Example.asked (some 6))).map (fun r => (r.filtered, r.has "Item::VideoCarousel" 6, forms_ (some r) 6)) =
      some ([("Item::Post", 6)], true, some (false, false)) ∧
    response { look := .missing, ads := [], video := [6, 8, 9] } 6 = some [("Item::Prompt", 0), ("Item::Post", 1), ("Item::Post", 2), ("Item::Post", 3), ("Item::Post", 4), ("Item::VideoCarousel", 6), ("Item::Post", 5),
      ("Item::Post", 7)] := by
  refine ⟨?_, ?_, carousel_response⟩
  · rw [Example.still_there.1]; decide +kernel
  · rw [Example.still_there.2]; decide +kernel

/-- **And an answer to it shows it.** Post 7 answers post 6. The first line is a whole call of `get_for_you_feed`: the ordinary post 6 is gone, and post 7 is there with post 6 as its ancestor. The rest is
about every timeline that `request_to_response` speaks of: the entry of a post with one ancestor, which is not marked as deleted, is a conversation of the two. So the entry of post 7 shows post 6. The kernel did not
run the timeline of this request. -/
theorem still_answered {S : ServerProof.Services (Held A) Built} {q : Query (Held A)} {T : ServerProof.V (Held A)} {p : Entry.Post} {a : Nat} :
    threads { look := .missing, answers := true } 6 = some [(1, []), (2, []), (3, []), (4, []), (5, []), (7, [6])] ∧
    (SharedTimeline.Entered S q T p → p.ancestors = [a] → a ∉ p.tombstoneAncestorIds → ∃ orders entries acts id sort content,
      T = OutputProof.Outside.responseV (OutputProof.pageOf q.requestType) orders entries acts ∧ OutputProof.entryV id sort content ∈ entries ∧
      id = Entry.withNonce (OutputProof.askedOf S q).nonce s!"home-conversation-{p.tweetId}" ∧
      (OutputProof.facesIn content).map (·.tweet) = [ServerProof.wrap64 a, ServerProof.wrap64 p.tweetId]) := ⟨answered_response, entered_answer⟩

/-- **An ad is taken out for post 35, and then the selector drops post 35 as well.** Phoenix has 35 posts, and there is another ad. With the published blender the selector keeps
35 posts and ads together, so the one ad that it places costs one post. If the ad of that account was the only one, all 35 posts stay. -/
theorem lost_to_an_ad : fate [gone, other] 1 = some (true, 34, false, 1, 36) ∧ fate [gone] 1 = some (true, 35, true, 0, 36) := ⟨Example.lost_to_an_ad, stays⟩

/-- **The cut at 48 can do it too.** In this request, with 35 posts, no ad left and no other module, 13 prompts leave all posts in. With 14 the last post is the 49th item. `PromptsSource` gives a prompt for
each injection and has no limit, so its text allows 14. Whether the prompt service ever sends so many is not in the release. -/
theorem lost_to_the_cut : fate [gone] 13 = some (true, 35, true, 0, 48) ∧ fate [gone] 14 = some (true, 34, false, 0, 49) := Example.lost_to_the_cut

/-- **Edits.** A push source that gives an ordinary post for a lost one does not help, as the filter takes that out too. A selector that forgets the push item loses a post that was found. A selector
that forgets posts gives none. -/
theorem edits :
    (stages { look := .missing } (Example.asked (some 6)) { sources := fun | .push => OuterSource.Edited.pushSource | k => k.text }).map (fun r => (r.filtered, forms_ (some r) 6)) =
      some ([("Item::Ad", 101), ("Item::Post", 6), ("Item::Post", 6)], some (false, false)) ∧
    forms_ (stages {} (Example.asked (some 6)) { selector := BlenderProof.Changed.with_ "partition_feed_items" forgetPush }) 6 = some (false, false) ∧
    forms_ (stages {} (Example.asked (some 6))) 6 = some (true, false) ∧
    Example.posts (stages {} (Example.asked none) { selector := BlenderProof.Changed.with_ "partition_feed_items" BlenderProof.Changed.forgetPosts }) = some [] ∧
    Example.posts (stages {} (Example.asked none)) = some [1, 2, 3, 4, 5, 6, 7] := Example.edits

/-- **What the count of `few_posts` rests on.** The evaluator refuses a blender that copies posts, so such a text has no run here, and nothing is said about its feeds. The count is then a fact about X's
text only as far as that text, which does come to an end here, is what runs. In compiled Rust a copying blender gives posts twice, and the check notices it. -/
theorem copies :
    stages { posts := 3, ads := [] } (Example.asked none) { selector := BlenderProof.Changed.with_ "partition_feed_items" BlenderProof.Changed.cloneTwice } = none ∧
    Example.posts (stages { posts := 3, ads := [] } (Example.asked none)) = some [1, 2, 3] := Example.copies

end OuterCompositions
