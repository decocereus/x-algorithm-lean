import PathProof.Decided
import PathProof.Changed
import PathProof.Shared

/-!
# From a gRPC request to the For You response, through both pipelines

One theorem for this path, each step run from the exact Rust text:

1. the four For You methods of `home-mixer/server.rs` and `for_you_server.rs` (`ServerProof`);
2. `execute_stages` and all stages of `candidate-pipeline/` (`StageProof`, `RunnerProof`);
3. the component lists, limits and hooks that the two constructors give (`WiringProof`);
4. `ScoredPostsSource`: its `enable`, `Source::run` and `source` (`PathProof`);
5. `ScoredPostsServer::run_pipeline` (`HandlerProof`);
6. Phoenix, by 2 and 3 again, on the query that the source cloned.

`PathProof.Site` lists what stays open and `PathProof.Site.Sound` what is assumed about it. `Sound` wants each component to
be a function of its arguments during one run. Some of the release are not, because they share a cell of the query.
`shared_path` drops that assumption and says less in return. `notes/ForYouPath.md` says what is still missing for
end-to-end-1.
-/
namespace ForYouPath
open Bridge (Rs)
open ServerProof HandlerProof WiringProof PathProof PathProof.Site
open ForYou
open RunnerProof (without)
variable {X : Type} {s : Site X}

/-- The two wirings are what the texts of the two constructors and of their `impl`s give. -/
theorem wirings : wire forYouText = some forYou ∧ wire phoenixText = some phoenix := ⟨forYou.read, phoenix.read⟩

/-! ## 1. The response -/

/-- **`f` is the feed for the query `q`** in a request that did `h` before and makes the calls `t`. A test user gets an
empty feed, without a call. For everyone else both pipelines are one model, `whole`: the components of For You in the
order of its constructor, and in the first source those of Phoenix in theirs. The side effects were dispatched for this
response, and `f` is made of its selected items. `m` says how Phoenix ran, and `Happened` that it did. -/
def Delivers (s : Site X) (q : Query X) (h t : History X Built) (f : Feed X) : Prop :=
  (q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩ ∧ t = []) ∨
  (q.userId ∉ Entry.testUsers ∧ ∃ m, Happened s h q m ∧
    let r := (whole s h m q).execute q
    ∃ before inner after,
      let ran := (before ++ StageProof.dispatched r :: inner).map .stage
      t = ran ++ .call Services.summaryCall :: after ∧
      s.server.Blended (answerOf r) ((s.server.summary (h ++ ran ++ [.call Services.summaryCall])).map s.server.finishTrace) f)

theorem delivers (d : s.Sound) {q : Query X} {h t : History X Built} {f : Feed X} (done : s.server.feed q h = .ok f t) :
    Delivers s q h t f := by
  rcases s.server.feed_blended q done with a | ⟨user, r, t1, t2, ran, e, b⟩
  · exact .inl a
  · obtain ⟨m, happened, rfl, before, inner, rfl⟩ := answers d ran
    exact .inr ⟨user, m, happened, before, inner, t2, e, b⟩

/-- **The whole path, from the published texts.** Any request to one of the four For You methods. Components of both
pipelines may panic or hang and spawned hydrators may be cancelled. If the method comes back, it refused the request, or
`build` admitted it with a query `q` and the response shows the feed that `Delivers` describes. This is not all of
end-to-end-1: what each component does stays open. -/
theorem for_you_path (d : s.Sound) (e : Method) (n : Nat) (meta_ : X) (p : Option Entry.ProtoQuery) (os : List (String × String))
    {h t : History X Built} {v : V X} {outs : List (V X)}
    (done : run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ Refused p err t) ∨
    ∃ p' q f t₀ t₁ t₂, p = some p' ∧ s.server.Admitted p' ((e.given os).getD []) .forYou h q t₀ ∧
      Delivers s (e.adapt s.server meta_ p' q) (h ++ t₀) t₁ f ∧
      e.Shows s.server meta_ (e.adapt s.server meta_ p' q) f (h ++ t₀ ++ t₁) v t₂ ∧ t = t₀ ++ t₁ ++ t₂ := by
  rcases method_answers s.server e n meta_ p os done with a | ⟨p', q, f, t₀, t₁, t₂, g⟩
  · exact .inl a
  · exact .inr ⟨p', q, f, t₀, t₁, t₂, g.message, g.admitted, delivers d g.feed, g.shows_, g.calls⟩

/-! ## 2. What Phoenix does for it -/

/-- What Phoenix returned to the source: its pipeline, without the lost hydrators, on the query after both query stages
of For You. -/
def phoenixResult (s : Site X) (h : History X Built) (m : Moment X) (q : Query X) : Delivery.Result (Query X) X :=
  returned ((without ((s.inner (Site.asked m.start (later s h q))).pipeline phoenix) m.lost).execute (later s h q))

/-- **What For You fetches.** First the posts that Phoenix selected, in its order, then the carousel if there is one,
then the other sources in the order of the constructor. -/
theorem fetched (d : s.Sound) (h : History X Built) (m : Moment X) (q : Query X) (feed : s.ads.only (later s h q) = false)
    (user : (later s h q).userId ∉ Entry.testUsers) :
    Delivery.fetchAll (whole s h m q).sources (later s h q) =
      s.items m.cells (phoenixResult s h m q) ++ Delivery.fetchAll (forYou.sources.tail.map (s.outer h).sourceOf) (later s h q) := by
  have on : (s.outer h).on scoredPosts (later s h q) = true := by rw [switched d, feed]; rfl
  show Delivery.fetchAll (_ :: _) _ = _
  simp only [Delivery.fetchAll, List.filter_cons, on, ite_true, List.flatMap_cons, Option.getD_some, Inner.feed, within, user, decide_false,
    Bool.false_eq_true, ite_false, phoenixResult]

/-- **An ads-only feed has no posts of Phoenix**, whatever Phoenix would do. -/
theorem fetched_ads_only (d : s.Sound) (h : History X Built) (m : Moment X) (q : Query X) (feed : s.ads.only (later s h q) = true) :
    Delivery.fetchAll (whole s h m q).sources (later s h q) = Delivery.fetchAll (forYou.sources.tail.map (s.outer h).sourceOf) (later s h q) := by
  have on : (s.outer h).on scoredPosts (later s h q) = false := by rw [switched d, feed]; rfl
  show Delivery.fetchAll (_ :: _) _ = _
  simp only [Delivery.fetchAll, List.filter_cons, on, Bool.false_eq_true, ite_false]

/-- **No feed without Phoenix.** The source is on, the viewer is no test user, and Phoenix panics or hangs whenever it is
asked. Then the server gives no feed, not even one without posts. -/
theorem needs_phoenix (d : s.Sound) {q : Query X} {h : History X Built} (user : q.userId ∉ Entry.testUsers)
    (feed : s.ads.only (later s h q) = false) (user' : (later s h q).userId ∉ Entry.testUsers)
    (broken : ∀ h' v t, (s.innerRun h').text (s.inner h') phoenix (later s h q) ≠ .ok v t) (f : Feed X) (t : History X Built) :
    s.server.feed q h ≠ .ok f t := by
  intro done
  rcases delivers d done with ⟨u, -⟩ | ⟨-, m, ⟨-, ran⟩, -⟩
  · exact user u
  · obtain ⟨-, t, _, e, -⟩ := ran feed user'
    exact broken _ _ _ e

/-- **The source never gives an `Err`** in this release. For a test user it gives no item and Phoenix is not asked. -/
theorem source_never_errs {h t : History X Built} {q : Query X} {v : V X} {outs : List (V X)}
    (done : run (outerWorld s.posts s.ads Src.source 5) Src.sourceRun [PathProof.self s.posts, queryV q, .tag "PipelineStage::Source"] h = .ok (v, outs) t) :
    ∃ fs, v = replyV (some fs) ∧ (q.userId ∈ Entry.testUsers → fs = [] ∧ t = []) := by
  rw [source_text 0 q, gives, bind_assoc] at done
  obtain ⟨r, t1, t2, ran, made, rfl⟩ := ok_bind.mp done
  rw [pure_bind] at made
  obtain ⟨e, rfl⟩ := ok_pure.mp made
  refine ⟨fedOf r, (congrArg Prod.fst e).symm, fun user => ?_⟩
  simp only [Servers.postsOf, user, ite_true] at ran
  obtain ⟨rfl, rfl⟩ := ok_pure.mp ran
  exact ⟨rfl, rfl⟩

/-- **Phoenix started its own side effects**, for the response that it gave to the source. It did so before For You had
its answer. `r` is that response with the posts that were not selected, which the source does not get to see. -/
theorem phoenix_effects (d : s.Sound) {m : Moment X} {q : Query X} (ran : Ran s m q) :
    let h := Site.asked m.start q
    ∃ t r before inner, (s.innerRun h).text (s.inner h) phoenix q = .ok (StageProof.ResponseV r, []) t ∧
      returned r = returned ((without ((s.inner h).pipeline phoenix) m.lost).execute q) ∧
      t = before ++ StageProof.dispatched r :: inner := by
  obtain ⟨-, t, _, done, -⟩ := ran
  obtain ⟨lost, _, -, v, before, inner, e⟩ := wired_finished (d.inner _) (d.innerSorts _) q done
  exact ⟨t, _, before, inner, v ▸ done, (returned_eq v).symm, e⟩

/-! ## 3. The posts of the response -/

/-- **The posts.** They are those that For You selected, all of them and in that order. -/
theorem posts (d : s.Sound) (e : Method) (n : Nat) (meta_ : X) (p : Option Entry.ProtoQuery) (os : List (String × String))
    {h t : History X Built} {v : V X} {outs : List (V X)}
    (done : run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ Refused p err t) ∨
    ∃ q f h' t₁ t₂, s.server.feed q h' = .ok f t₁ ∧ e.Shows s.server meta_ q f (h' ++ t₁) v t₂ ∧
      ((q.userId ∈ Entry.testUsers ∧ f.items = []) ∨
        q.userId ∉ Entry.testUsers ∧ ∃ m, Happened s h' q m ∧ tweets f.items = tweets ((whole s h' m q).execute q).selected) := by
  rcases method_answers s.server e n meta_ p os done with a | ⟨p', q, f, t₀, t₁, t₂, g⟩
  · exact .inl a
  · refine .inr ⟨_, f, h ++ t₀, t₁, t₂, g.feed, g.shows_, ?_⟩
    rcases delivers d g.feed with ⟨user, rfl, -⟩ | ⟨user, m, happened, _, _, _, -, b⟩
    · exact .inl ⟨user, rfl⟩
    · exact .inr ⟨user, m, happened, blended_tweets b⟩

/-! ## 4. The assumptions can be met -/

/-- **Every choice of components gives such a server**, and it responds. `Site.running` joins the texts for real. No
hydrator may panic, and the profile services and Jetfuel are as in `ServerProof.responds`. -/
theorem responds (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q) (inner : ∀ h, Calm (s.inner h) phoenix)
    (outer : ∀ h, Calm (s.outer h) forYou) (n : Nat) (meta_ : X) (p : Entry.ProtoQuery) (h : History X Built) (valid : p.viewerId ≠ 0)
    (viewer : ∀ h, (s.servers.base.viewer p.viewerId h).within 200 ≠ none) (revived : ∀ h, (s.servers.base.revived p.viewerId h).within 200 ≠ none)
    (jetfuel : ∀ q, s.running.server.Answers q) :
    s.running.Sound ∧ ∃ f t, run (s.running.server.world (n + 5)) ServerProof.Src.forYouHandler [s.running.server.server, requestV meta_ (some p) none] h =
      .ok (.ok (respondV (s.running.server.traceHeader (s.running.server.traceInfo meta_)) (feedMessage f)), []) t :=
  ⟨running_sound enable, ServerProof.responds s.running.server n meta_ p h valid viewer revived (running_returns inner outer) jetfuel⟩

/-! ## 5. Components that share state

`FollowingRepliedUsersHydrator` of Phoenix reads a cell of the query that `ThunderSource` fills in the same run. So it does
not answer as a function of its arguments, and `Sound` is false for it. Here only the conditions are fixed. -/

/-- **The whole path for components with state.** The same four methods and the same texts. A method that comes back
refused the request, or its response shows a feed that `Live.Delivers` describes. For You ran the stages of its constructor.
Its first source, if it was on, gave the posts that Phoenix selected on the same query, then its carousel, and Phoenix ran
the stages of its own constructor. Both spawned their side effects with their own response. -/
theorem shared_path {s : Live X} (d : s.Sound) (e : Method) (n : Nat) (meta_ : X) (p : Option Entry.ProtoQuery) (os : List (String × String))
    {h t : History X Built} {v : V X} {outs : List (V X)}
    (done : run (s.server.world (n + 6)) e.text [s.server.server, requestV meta_ p (e.given os)] h = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ Refused p err t) ∨
    ∃ p' q f t₀ t₁ t₂, p = some p' ∧ s.server.Admitted p' ((e.given os).getD []) .forYou h q t₀ ∧
      s.Delivers (e.adapt s.server meta_ p' q) (h ++ t₀) t₁ f ∧
      e.Shows s.server meta_ (e.adapt s.server meta_ p' q) f (h ++ t₀ ++ t₁) v t₂ ∧ t = t₀ ++ t₁ ++ t₂ := by
  rcases method_answers s.server e n meta_ p os done with a | ⟨p', q, f, t₀, t₁, t₂, g⟩
  · exact .inl a
  · exact .inr ⟨p', q, f, t₀, t₁, t₂, g.message, g.admitted, Live.delivers d g.feed, g.shows_, g.calls⟩

/-- **It needs less.** Every server that `for_you_path` is about is one that `shared_path` is about. -/
theorem shared_weaker (d : s.Sound) : s.live.server = s.server ∧ s.live.Sound := ⟨rfl, d.live⟩

/-- **It can be met** by every Phoenix whose conditions are fixed. Its components may do anything. -/
theorem shared_met {s : Live X} (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q)
    (inner : ∀ h, Conditioned (s.inner h).on (s.innerRun h).leaves (s.innerRun h).fetches (s.innerQuery h) (s.innerPart h))
    (sorts : ∀ h, (phoenix.crew (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped).Sorts) :
    s.joined.Sound := Live.joined_sound enable inner sorts

/-- **A run.** The hydrator finds the cell that `ThunderSource` filled and marks both posts with 1000. No `Works` describes
this hydrator, so `for_you_path` does not cover this server. -/
theorem shared_example : PathProof.Example.shared.Sound ∧
    PathProof.Example.got (run (PathProof.Example.shared.server.world 5) ServerProof.Src.forYouHandler
      [PathProof.Example.shared.server.server, requestV 1 (some { viewerId := 5 }) none] []) =
        .items [(0, .post 1101), (0, .post 1103), (0, .other 109), (7, .other 70)] ∧
    ∀ W : Works (Query PathProof.Example.X) PathProof.Example.X, ¬ ∀ t k, PathProof.Example.reading t k = W.hydrator k :=
  ⟨PathProof.Example.shared_sound, PathProof.Example.shared_run, PathProof.Example.shared_is_state⟩

/-! ## 6. One request, run by the kernel

`PathProof.Example` has every component of both constructors under the condition in its text. -/

section
open PathProof.Example

/-- **A feed.** For You wrote `served_ids = [2]`, so the filter of Phoenix dropped post 2. The posts of Phoenix come first,
then its carousel, then an item of For You. -/
theorem one_request : request 5 = .items [(0, .post 101), (0, .post 103), (0, .other 109), (7, .other 70)] := whole_request

/-- A test user gets an empty feed, viewer 0 is refused, and a viewer with an ads-only feed gets nothing of Phoenix. -/
theorem other_requests : (request 123 = .items [] ∧ request 0 = .refused) ∧ request 5 (s := site (some [5])) = .items [(7, .other 70)] :=
  ⟨others, ads_only.1⟩

/-- **Changes that show.** If no component of For You changes the query, post 2 is there. Two other texts of `source` give
other feeds. If a component of Phoenix panics, the request does. -/
theorem changes_show :
    request 5 (s := { site with outer := fun _ => { Example.outer none with query := (works none (FeedItem X)).query } }) =
      .items [(0, .post 101), (0, .post 102), (0, .post 103), (0, .other 109), (7, .other 70)] ∧
    request 5 Edited.postsOnly = .items [(0, .post 101), (0, .post 103), (7, .other 70)] ∧
    request 5 Edited.secondPlace = .items [(1, .post 101), (1, .post 103), (0, .other 109), (7, .other 70)] ∧
    request 5 (s := { site with inner := fun _ => { Example.inner none with query := fun k =>
      { hydrate := fun q => if k.type = "BlockedUserIdsQueryHydrator" then none else some (.ok q), update := fun q _ => q } } }) = .panicked :=
  ⟨unchanged_query, edited_source.1, edited_source.2, phoenix_panics⟩

/-- The example meets the assumptions of the theorems above. -/
theorem example_sound (v : Viewers) : (site v).running.Sound := sound v

/-- **`Sound.enable` depends on the text.** It fails for `enable` without its negation. -/
theorem enable_shows (h : History PathProof.Example.X Built) (q : Query PathProof.Example.X) :
    run (outerWorld site.running.posts site.running.ads Src.source 5) Edited.adsOnlyOnly [PathProof.self site.running.posts, queryV q] h ≠
      .ok (.bool ((site.running.outer h).on scoredPosts q), []) [] := edited_enable h q
end

end ForYouPath
