import FollowingProof.Decided
import FollowingProof.Requests
import FollowingProof.Emptied
import FollowingProof.Changed
import FollowingProof.Kept

/-!
# The pipeline inside the Following pipeline

`HandlerQueries.lean` says which query each gRPC method hands to its pipeline. In Following, a source of that pipeline runs a second one. This file describes
that step, from the exact Rust text of `home-mixer/sources/reverse_chron_posts_source.rs`:

1. when the source runs `ReverseChronPostsPipeline` (`source_on`);
2. which query it hands over (`source_run`, `hydrated_query`);
3. what comes back: the posts, their order and their conversion (`post_text`, `scores_narrowed`);
4. what it writes to the cell that the server reads (`following_request`, `inner_page`);
5. all of this inside the parsed runner and the parsed server (`following_path`).

`FollowingProof.Assumed` lists what is assumed about the rest. `running_good` shows that it can be met. `notes/FollowingPath.md` says what is missing.
-/
namespace FollowingPath
open FollowingProof
open WiringProof (Built Works reversePosts following)
open HandlerProof (Servers Found)
open ForYou
variable {X K : Type}

/-- `following` and `reverseChron` are what the texts of the two constructors and of their `impl`s give. -/
theorem wirings : WiringProof.wire WiringProof.followingText = some following ∧ WiringProof.wire WiringProof.reverseChronText = some WiringProof.reverseChron :=
  ⟨following.read, WiringProof.reverseChron.read⟩

/-! ## 1. The source -/

/-- **When.** `ReverseChronPostsSource` is on exactly if the query lists a followed account and `is_ads_only_timeline` is false. Both conditions are read from the text. -/
theorem source_on {F : Facts X} {on : Built → ServerProof.Query X → Bool} (reads : Reads F reversePosts Src.enable on) {q : ServerProof.Query X}
    {ids : List (ServerProof.V X)} (list : followed q = .list ids) : on reversePosts q = (!ids.isEmpty && !F.only q) := FollowingProof.source_on reads list

/-- **Which query, and what comes back.** The runner calls `Source::run`. That runs the inner pipeline once, on the query `q` that it got, without a change. If
the pipeline comes back with `r`, the cell of `q` is set once, to `pageOf r`, and the runner gets `Ok` with one item for each selected post, in order.
It never gets an `Err`. If the pipeline panics or hangs, so does the source, and the cell is not set. -/
theorem source_run (A : Around X K) (published : A.source = Src.source ∧ A.post = Src.toScoredPost) (n : Nat) {q : ServerProof.Query X} {a : Nat}
    (cell : CellAt q a) : ServerProof.run (A.world (n + 6)) PathProof.Src.sourceRun [self, ServerProof.queryV q, .tag "PipelineStage::Source"] =
      ServerProof.gives (fun is => .ok (ServerProof.itemsV is)) (A.ran q >>= fun r =>
        ServerProof.record (.call (setCall a (metaV (pageOf r)))) (pure (r.selected.map (itemOf A.facts)))) := A.run_text published n cell

/-- **The conversion of a post**, for every candidate, from its text. -/
theorem post_text (F : Facts X) (n : Nat) (c : Entry.Candidate) :
    fnRun F (level F Src.toScoredPost (n + 1)) Src.toScoredPost [candV c] = some (.post (followingPost F c), []) :=
  FollowingProof.post_text F Src.toScoredPost n c

/-- Compared with the conversion of the other feeds, `Entry.toPost`: dwell time, topic feedback, AI trend, under-the-hood data and the sensitive-author flag are
left out. The visibility reason goes through one more conversion, which is opaque here. -/
theorem following_differs : type_of% @FollowingProof.following_differs := @FollowingProof.following_differs

/-- Posts whose `f64` scores fall keep that order in `f32`. Two different scores may become equal. -/
theorem scores_narrowed : type_of% @FollowingProof.scores_narrowed := @FollowingProof.scores_narrowed

/-! ## 2. Inside the runner -/

/-- **What the query hydrators change**, from the text of their `update`: eight fields, and never the cell. -/
theorem hydrated_query : type_of% @FollowingProof.hydrated_strip := @FollowingProof.hydrated_strip

/-- **A finished request.** The runner of Following came back with the query that it got, outside of those eight fields. If the source was on for that hydrated
query, the inner pipeline came back once with some `c` on the same query, the posts of `c` come first in the retrieved list, and the one write to the cell is the page of `c`.
If it was off, nothing wrote to the cell. -/
theorem following_request : type_of% @FollowingProof.following_request := @FollowingProof.following_request

/-- **The page**, when the inner pipeline is the parsed runner with its parsed lists. -/
theorem inner_page : type_of% @FollowingProof.inner_page := @FollowingProof.inner_page

/-- The ID of the page is that of a selected post, above 0, and no selected post has a lower one above 0. -/
theorem page_bottom : type_of% @FollowingProof.page_bottom := @FollowingProof.page_bottom

/-! ## 3. From the gRPC request to the timeline -/

/-- **The Following timeline.** `T` runs the text of `GetFollowingFeedUrt`. Its pipeline is the parsed runner with the parsed source, and the inner pipeline is the parsed
runner with components `P`. Say the pipeline is handed `q` and the method comes back after the calls `t`. Then:

* **The run.** `t` is the calls of `build`, the call in which the pipeline receives `q`, the calls `u` of the pipeline, one for the trace and one of `make_urt_timeline`. The pipeline
  began after what happened before, which is `g`, and came back with `r`.
* **The query.** `r.query` is `q` outside of the eight hydrated fields, with a new cell. Its followed accounts are the list `ids` that `FollowedUserIdsQueryHydrator` gave for `q`
  in this run. After an `Err` there are none. `q` itself never lists any (`fresh_query`).
* **The timeline** is made from the selected items of `r` and its page, or `FollowingPaginationMeta::default()` if there is none.
* **The page.** If there are followed accounts and no ads-only timeline, a run of the inner pipeline on `r.query` came back with `c`. Its posts lead the retrieved
  list. The page is truncated if Night Owl gave at least 101 posts, and its ID is the lowest above 0 of the posts that the filters left. Else there is no page. -/
theorem following_path {T : Servers X Built} {H : ServerProof.History X Built → Host X K} {P : ServerProof.History X Built → Works (ServerProof.Query X) Entry.Candidate}
    (serves : Serves T H) (good : ∀ h, (H h).Good) (inner : ∀ h, (H h).around.Runs (P h)) (lists : ∀ h, (H h).Lists)
    (reads : ∀ h, Reads (H h).around.facts reversePosts Src.enable (H h).on)
    (finds : ∀ h, Reads (H h).around.facts followedHydrator Src.followedEnable (H h).on)
    (n : Nat) (m : X) (a : HandlerProof.Ask) {h t : ServerProof.History X Built}
    {q : ServerProof.Query X} (sent : T.sent .followingUrt m a h = some q) {v : ServerProof.V X × List (ServerProof.V X)}
    (done : T.handle n .followingUrt m a h = .ok v t) :
    ∃ (r : Found X) (before u : ServerProof.History X Built) (ids : List (ServerProof.V X)),
      let received := before ++ [.call (HandlerProof.stagesCall .following q)]
      let g := h ++ received
      HandlerProof.receptions before = [] ∧ T.stages .following q g = .ok r u ∧
      t = received ++ u ++ [.call ServerProof.Services.summaryCall, .call (Servers.chronologicalCall (Servers.followingArgs q (r.selected, r.page.getD T.noPage)))] ∧
      strip r.query = strip (Host.start q) ∧ followed r.query = .list ids ∧
      (∃ at_, followed r.query = match (H g).answer at_ (Host.start q) with | some d => followed d | none => .list []) ∧
      if (!ids.isEmpty && !(H g).around.facts.only r.query) = true then
        ∃ c others, (chronOf (P g)).Ran r.query c ∧ c.query = r.query ∧
          r.retrieved = c.selected.map (fun p => (H g).item (itemOf (H g).around.facts p)) ++ others ∧
          r.page = some ((H g).page ⟨decide ((nightOwlPosts (P g) r.query).length ≥ 101), Delivery.bottomId (c.selected.map (·.tweetId))⟩)
      else r.page = none := by
  obtain ⟨r, before, u, quiet, ran, paged, calls⟩ := following_served serves good n m a sent done
  obtain ⟨at_, found⟩ := Host.paged_followed (good _) (finds _) (sent_fresh sent).1 paged
  obtain ⟨ids, list⟩ : ∃ ids, followed r.query = .list ids := by
    rw [found]
    split
    · next d e => exact lists _ _ _ d e
    · exact ⟨[], rfl⟩
  refine ⟨r, before, u, ids, quiet, ran, calls, paged.1, list, ⟨at_, found⟩, ?_⟩
  have x := paged.2.2
  rw [← source_on (reads _) list]
  split at x
  · rename_i on
    obtain ⟨c, others, ⟨_, _, ran⟩, kept, page⟩ := x
    have ran := inner _ _ _ _ _ ran
    obtain ⟨same', -, -, is⟩ := FollowingProof.inner_page ran
    simp only [on, ite_true]
    exact ⟨c, others, ran, same', kept, is ▸ page⟩
  · rename_i off
    simp only [off]
    exact x

/-- **The query that goes in** lists no followed account, and its cell for the page is empty. -/
theorem fresh_query : type_of% @FollowingProof.sent_fresh := @FollowingProof.sent_fresh

/-! ## 4. What is left of a page -/

/-- **The page of the release**, if its components do what their texts show on reading (`FollowingProof.Plain`, an assumption). The posts that are left are some of those that Night Owl
gave, in its order. If it gave none, the page is the default one. -/
theorem plain_page : type_of% @FollowingProof.plain_page := @FollowingProof.plain_page

/-- **A full page of which nothing is left** is truncated and has no ID, whatever the components are. -/
theorem emptied : type_of% @FollowingProof.emptied := @FollowingProof.emptied

/-- **Its cursors**, in the model of `Entry.lean`: never a gap cursor. Both cursors have the ID of the request, if it had one. -/
theorem emptied_cursors : type_of% @FollowingProof.emptied_cursors := @FollowingProof.emptied_cursors

/-- **What the client asks for next**, in the model of `Delivery.lean`: the same page again, or after a refresh the posts below the old top. -/
theorem emptied_asks : type_of% @FollowingProof.emptied_asks := @FollowingProof.emptied_asks

/-! ## 5. Not vacuous -/

/-- **The assumptions can be met**, whatever the components do. Only `update` of the three query hydrators must be that of the text. -/
theorem running_good : type_of% @FollowingProof.running_good := @FollowingProof.running_good

/-- A whole server that meets every assumption of `following_path`. -/
theorem example_good (s : Example.Setting) : Serves (Example.servers s) (fun _ => Example.host s) ∧ (Example.host s).Good ∧
    (Example.host s).around.Runs (Example.inner s) ∧ (Example.host s).Lists ∧ Reads (Example.facts s) reversePosts Src.enable (Example.host s).on ∧
    Reads (Example.facts s) followedHydrator Src.followedEnable (Example.host s).on :=
  ⟨Example.serves s, (Example.good s).1, (Example.good s).2, Example.lists s, (Example.reads s).1, Example.finds s⟩

/-- The request goes through and comes back in that server, so no hypothesis of `following_path` rules everything out. -/
theorem example_finishes : type_of% @Example.finishes := @Example.finishes

/-- Its inner pipeline is `Plain`, if the posts of the setting have the score 0. -/
theorem example_plain : type_of% @Example.plain := @Example.plain

/-- Four requests to that server: an ordinary page, a full page that the filters emptied, an error of Night Owl, and an ads-only timeline. The last two give the
timeline the same page. -/
theorem timelines : type_of% @Example.timelines := @Example.timelines

/-- The inner pipeline gets the followed accounts that a hydrator wrote. -/
theorem uses_hydrated : type_of% @Example.hydrated_query := @Example.hydrated_query

/-- **A full page that the filters emptied, with a cursor in the request.** `make_urt_timeline` gets that cursor, no post, and the page `(true, None)`. -/
theorem emptied_requests : type_of% @Example.emptied_requests := @Example.emptied_requests

/-- `NaN` stays `NaN`, the infinities stay, and a score beyond `f32` becomes infinite. -/
theorem nonfinite : type_of% @Example.nonfinite := @Example.nonfinite

/-- 101 fetched posts are a full page and 100 are not. -/
theorem full_page : type_of% @Example.full_page := @Example.full_page

/-- When the source is off there is no page. -/
theorem source_off : type_of% @Example.source_off := @Example.source_off

/-- Six other texts of `source` give other results. -/
theorem edited_source : type_of% @Example.edited_source := @Example.edited_source

end FollowingPath
