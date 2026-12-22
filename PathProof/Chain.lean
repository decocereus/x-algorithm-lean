import PathProof.World
import PathProof.Handlers
import PathProof.Stages

/-!
One server whose For You pipeline and Phoenix pipeline are both the parsed runner with the wiring of their
constructors, and whose first source is the parsed `ScoredPostsSource`.

`Site` lists what stays open. `Site.server` is the server. `Sound` says what is assumed about the components. Then
`Site.answers` says what `execute_stages` of For You gives.
-/
namespace PathProof
open ServerProof HandlerProof WiringProof
open ForYou
open StageRunner (Ensures KeepsOrder)
open RunnerProof (Gives Cancelled composed without)
variable {X : Type}

/-- How the components of one pipeline answer the runner, and what the runtime does with spawned tasks. -/
structure Run (Q C : Type) where
  leaves : StageProof.Leaves Q C Built
  fetches : StageProof.Fetches Q C Built
  sched : StageProof.Trace Q C Built → HydrationProof.Sched Q C
  dropped : StageProof.Trace Q C Built → Bool

/-- The text of `execute_stages` with the components of `w`, on `q`. -/
def Run.text {Q C : Type} (R : Run Q C) (W : Works Q C) (w : Wiring) (q : Q) :
    StageProof.Out Q C Built (StageProof.Val Q C Built × List (StageProof.Val Q C Built)) :=
  StageProof.run (composed (w.leaves W.flag R.leaves) (w.fetches R.fetches) (W.crew w R.sched R.dropped))
    StageProof.Src.executeStages [.self, .query q] []

/-- What components of Phoenix left in two cells of the query, when the run came back. `run_pipeline` reads only the
carousel. The page is for the Following feed, and nothing on this path looks at it. -/
structure Cells (X : Type) where
  carousel : Option (List X) := none
  page : Option X := none

/-- **All that is open.** `X` holds what unpublished crates define, and the candidates of Phoenix. A `History` is what
the request did before, so components may depend on the time, on their clients and on their own state. -/
structure Site (X : Type) where
  /-- The servers without the two pipelines. Their entries here are not used. -/
  servers : Servers X Built
  ads : Ads X
  /-- A `pb::ScoredPost` as the For You server reads it, and the item with the carousel, which it only passes on. -/
  post : X → Entry.Post
  carousel : List X → X
  /-- The components of For You and of Phoenix. -/
  outer : History X Built → Works (Query X) (FeedItem X)
  inner : History X Built → Works (Query X) X
  outerRun : History X Built → Run (Query X) (FeedItem X)
  innerRun : History X Built → Run (Query X) X
  cells : History X Built → Query X → StageProof.Trace (Query X) X Built → Cells X

namespace Site
variable (s : Site X)

/-- The response of Phoenix, as the Rust struct with its query. -/
def found (c : Cells X) (r : Delivery.Result (Query X) X) : Found X := ⟨r.retrieved, r.filtered, r.selected, r.query, c.carousel, c.page⟩

/-- `execute_stages` of Phoenix. The calls of its components do not enter the history of the request. -/
def phoenixStages (q : Query X) : M (Event X Built) Empty (Found X) := fun h =>
  match (s.innerRun h).text (s.inner h) phoenix q with
  | .ok (.struct _ [(_, .cands r), (_, .cands f), (_, .cands s'), (_, .arc (.query q'))], []) t =>
    .ok (found (s.cells h q t) ⟨q', r, f, s', []⟩) []
  | .ok _ _ => .stuck
  | .panic _ => .panic []
  | .never _ => .never []
  | .stuck => .stuck

/-- The servers with this Phoenix. `ScoredPostsServer` is one of them. -/
def posts : Servers X Built := { s.servers with stages := fun p => if p = .phoenix then s.phoenixStages else s.servers.stages p }

/-- `execute_stages` of For You: the parsed runner on the wiring of `ForYouCandidatePipeline`. -/
def forYouStages : Query X → M (Event X Built) Empty (Answer X) :=
  onRunner (fun h => forYou.leaves (s.outer h).flag (s.outerRun h).leaves) (fun h => forYou.fetches (s.outerRun h).fetches)
    (fun h => (s.outer h).crew forYou (s.outerRun h).sched (s.outerRun h).dropped)

/-- The services behind `home-mixer/server.rs`. -/
def server : Services X Built := { s.servers.base with stages := s.forYouStages }

/-- An item of the source in the feed. -/
def item : Fed X → FeedItem X
  | .post x => ⟨0, .post (s.post x)⟩
  | .carousel vs => ⟨0, .other (s.carousel vs)⟩

/-- **`ScoredPostsSource` may answer `r`** to the query `q` if its text, started at `h`, gives `r`. -/
def SourceGives (h : History X Built) (q : Query X) (r : Option (List (FeedItem X))) : Prop :=
  ∃ r' t, ServerProof.run (outerWorld s.posts s.ads Src.source 5) Src.sourceRun [self s.posts, queryV q, .tag "PipelineStage::Source"] h =
    .ok (replyV r', []) t ∧ r = r'.map (·.map s.item)

/-- **What is assumed.** Every component may panic or never return. -/
structure Sound : Prop where
  /-- If a component of For You answers, it answers as `outer` says. -/
  outer : ∀ h, Obeys Gives (s.outer h) (s.outerRun h).leaves (mute (s.outerRun h).fetches)
  /-- The same for Phoenix. -/
  inner : ∀ h, Obeys Gives (s.inner h) (s.innerRun h).leaves (s.innerRun h).fetches
  /-- `join_all` keeps its order. The first source runs its text, at some moment of the request. -/
  join : ∀ h, Joins (s.outerRun h).fetches (Answer₁ (s.outer h) scoredPosts fun q r => ∃ u, s.SourceGives (h ++ u) q r)
  /-- `ScoredPostsSource` is on if the text of its `enable` says so. -/
  enable : ∀ h q, ServerProof.run (outerWorld s.posts s.ads Src.source 5) Activation.Src.ScoredPostsSource [self s.posts, queryV q] h =
    .ok (.bool ((s.outer h).on scoredPosts q), []) []
  /-- `sort_unstable_by_key` sorts. -/
  outerSorts : ∀ h, ((s.outer h).crew forYou (s.outerRun h).sched (s.outerRun h).dropped).Sorts
  innerSorts : ∀ h, ((s.inner h).crew phoenix (s.innerRun h).sched (s.innerRun h).dropped).Sorts

/-! ## The source -/

/-- When the source starts at `h`, Phoenix gets the query with this history. -/
def asked (h : History X Built) (q : Query X) : History X Built := h ++ [.call (stagesCall .phoenix q)]

/-- What `source` gives in front of any servers, from its text, that of `run_pipeline` and that of `Source::run`. This
release has no path to an `Err`. -/
theorem source_text_of (T : Servers X Built) (a : Ads X) (n : Nat) (q : Query X) :
    ServerProof.run (outerWorld T a Src.source (n + 5)) Src.sourceRun [self T, queryV q, .tag "PipelineStage::Source"] =
      gives replyV (T.postsOf q >>= fun r => pure (some (fedOf r))) := by
  refine run_of_source _ _ _ _ _ _ ?_
  have call : T.reach (n + 5) ⟨T.scoredServer, "run_pipeline", [queryV q]⟩ =
      gives scoredReply (T.postsOf q >>= fun r => pure (.ok r)) := by
    rw [Servers.reach_text (T := T) (n + 4) _ _ _ _ rfl]
    exact (T.posts_source _ n q).trans (by simp only [gives, bind_assoc, pure_bind, scoredReply])
  rw [source_of_reply _ _ _ q _ call]
  simp only [bind_assoc, pure_bind, fedReply]

/-- The answers of the source in front of any servers. A test user gets no item and Phoenix is not called. For everyone
else Phoenix answered on the query of the source, and the items are made of its response. -/
theorem source_found {T : Servers X Built} {a : Ads X} {h t : History X Built} {q : Query X} {r : Option (List (Fed X))}
    (done : ServerProof.run (outerWorld T a Src.source 5) Src.sourceRun [self T, queryV q, .tag "PipelineStage::Source"] h = .ok (replyV r, []) t) :
    (q.userId ∈ Entry.testUsers ∧ r = some []) ∨
    (q.userId ∉ Entry.testUsers ∧ ∃ f t', T.stages .phoenix q (asked h q) = .ok f t' ∧
      r = some ((T.posts f.whole f.selected).map .post ++ ((T.carouselOf f).map .carousel).toList)) := by
  rw [source_text_of] at done
  obtain ⟨b, t1, t2, ran, e, -⟩ := ok_bind.mp done
  obtain ⟨pair, -⟩ := ok_pure.mp e
  obtain rfl := replyV_inj (congrArg Prod.fst pair)
  clear e done pair
  obtain ⟨p, t3, t4, ran', made, -⟩ := ok_bind.mp ran
  obtain ⟨rfl, -⟩ := ok_pure.mp made
  clear ran
  have ran := ran'
  by_cases user : q.userId ∈ Entry.testUsers
  · simp only [Servers.postsOf, user, ite_true] at ran
    obtain ⟨rfl, -⟩ := ok_pure.mp ran
    exact .inl ⟨user, by simp [fedOf]⟩
  · simp only [Servers.postsOf, user, ite_false] at ran
    obtain ⟨⟨f, tr⟩, t5, t6, traced, made, -⟩ := ok_bind.mp ran
    obtain ⟨rfl, -⟩ := ok_pure.mp made
    clear made ran
    obtain ⟨f', t7, t8, ran, rest, -⟩ := ok_bind.mp traced
    obtain ⟨tr', t9, t10, -, made, -⟩ := ok_bind.mp rest
    obtain ⟨pair, -⟩ := ok_pure.mp made
    obtain rfl : f' = f := congrArg Prod.fst pair
    obtain ⟨t11, ran⟩ : ∃ t, T.stages .phoenix q (asked h q) = .ok f' t := by
      simp only [Servers.ask, Servers.received, record] at ran
      change (T.stages .phoenix q (asked h q)).after _ = _ at ran
      cases x : T.stages .phoenix q (asked h q) with
      | ok a t => rw [x] at ran; injection ran with ran _; exact ⟨t, by rw [ran]⟩
      | _ => rw [x] at ran; cases ran
    exact .inr ⟨user, f', t11, ran, rfl⟩

variable {s}

/-- The same for the servers of `s`. -/
theorem source_text (n : Nat) (q : Query X) :
    ServerProof.run (outerWorld s.posts s.ads Src.source (n + 5)) Src.sourceRun [self s.posts, queryV q, .tag "PipelineStage::Source"] =
      gives replyV (s.posts.postsOf q >>= fun r => pure (some (fedOf r))) := source_text_of _ _ n q

/-- The feed items for a response of Phoenix: its posts in order, and then the carousel, if the cell holds one that is not empty. -/
def items (s : Site X) (c : Cells X) (r : Delivery.Result (Query X) X) : List (FeedItem X) :=
  let w := (found c r).whole
  (s.servers.posts w r.selected).map (fun x => ⟨0, .post (s.post x)⟩) ++
    ((c.carousel.filter (!·.isEmpty)).map fun vs => ⟨0, .other (s.carousel (s.servers.posts w vs))⟩).toList

theorem items_fed (s : Site X) (c : Cells X) (r : Delivery.Result (Query X) X) (f : Found X) (t : Option X) (b : Bool) :
    (fedOf ⟨s.servers.posts (found c r).whole r.selected, (c.carousel.filter (!·.isEmpty)).map (s.servers.posts (found c r).whole), f, t, b⟩).map s.item =
      s.items c (returned r) := by
  change List.map s.item (_ ++ _) = _ ++ (Option.map _ (c.carousel.filter (!·.isEmpty))).toList
  rw [List.map_append, List.map_map]
  cases c.carousel.filter (!·.isEmpty) <;> rfl

/-- **How Phoenix ran for this request**: where the source started, what the cells held in the end, and which hydrators
were lost because their task was cancelled. -/
structure Moment (X : Type) where
  start : History X Built
  cells : Cells X
  lost : Nat → Bool

/-- Phoenix in the source. A test user gets nothing. -/
def within (s : Site X) (m : Moment X) (q : Query X) : Inner (Query X) X (FeedItem X) :=
  ⟨s.inner (asked m.start q), phoenix, fun q => decide (q.userId ∈ Entry.testUsers), fun _ => s.items m.cells⟩

/-- Phoenix came back on `q`, with the cells and the lost hydrators of `m`. -/
def Ran (s : Site X) (m : Moment X) (q : Query X) : Prop :=
  q.userId ∉ Entry.testUsers ∧ ∃ t at_,
    let h := asked m.start q
    (s.innerRun h).text (s.inner h) phoenix q = .ok (StageProof.ResponseV ((without ((s.inner h).pipeline phoenix) m.lost).execute q), []) t ∧
    m.cells = s.cells h q t ∧
    ∀ i, m.lost i = true ↔ Cancelled ((s.innerRun h).sched at_) ((s.inner h).team phoenix) (((s.inner h).pipeline phoenix).query q) i

theorem phoenix_ran (d : s.Sound) {q : Query X} {h t : History X Built} {r : Found X} (user : q.userId ∉ Entry.testUsers)
    (done : s.phoenixStages q (h ++ [.call (stagesCall .phoenix q)]) = .ok r t) :
    ∃ m : Moment X, m.start = h ∧ Ran s m q ∧
      r = found m.cells ((without ((s.inner (asked h q)).pipeline phoenix) m.lost).execute q) := by
  change s.phoenixStages q (asked h q) = _ at done
  unfold phoenixStages at done
  cases e : (s.innerRun (asked h q)).text (s.inner (asked h q)) phoenix q with
  | ok v t' =>
    obtain ⟨v, outs⟩ := v
    obtain ⟨lost, at_, spec, rfl, -⟩ := wired_finished (d.inner _) (d.innerSorts _) q e
    rw [e] at done
    simp only [StageProof.ResponseV] at done
    cases outs with
    | cons _ _ => cases done
    | nil =>
      injection done with done _
      exact ⟨⟨h, s.cells (asked h q) q t', lost⟩, rfl, ⟨user, t', at_, e, rfl, spec⟩, done.symm⟩
  | _ => rw [e] at done; cases done

/-- **Every answer of the source.** A test user gets no item and Phoenix is not called. For everyone else Phoenix ran on
the query of the source, and the items are made of its response. -/
theorem source_answers (d : s.Sound) {h : History X Built} {q : Query X} {r : Option (List (FeedItem X))} (a : s.SourceGives h q r) :
    ∃ m : Moment X, m.start = h ∧ (q.userId ∉ Entry.testUsers → Ran s m q) ∧ r = some ((within s m q).feed m.lost q) := by
  obtain ⟨r', t, done, rfl⟩ := a
  rcases source_found done with ⟨user, rfl⟩ | ⟨user, f, t', ran, rfl⟩
  · exact ⟨⟨h, {}, fun _ => false⟩, rfl, fun x => absurd user x, by simp [Inner.feed, within, user]⟩
  · obtain ⟨m, rfl, r, rfl⟩ := phoenix_ran d user ran
    refine ⟨m, rfl, fun _ => r, ?_⟩
    simp only [Inner.feed, within, user, decide_false, Bool.false_eq_true, ite_false, Option.map_some]
    let r := (without ((s.inner (asked m.start q)).pipeline phoenix) m.lost).execute q
    exact congrArg some (items_fed s m.cells r (found m.cells r) none false)

/-! ## The For You pipeline -/

theorem switched (d : s.Sound) (h : History X Built) (q : Query X) : (s.outer h).on scoredPosts q = !s.ads.only q := by
  have e := d.enable h q
  rw [enable_source] at e
  injection e with e
  injection e with e
  injection e with e
  exact e.symm

/-- The query after both query stages of For You. `ScoredPostsSource` clones this one, and not the query of the request. -/
def later (s : Site X) (h : History X Built) (q : Query X) : Query X := ((s.outer h).pipeline forYou).query q

/-- **Both pipelines as one**: For You with its components in the order of the constructor, and Phoenix with its own
inside the first source. -/
def whole (s : Site X) (h : History X Built) (m : Moment X) (q : Query X) : Delivery.Pipeline (Query X) (FeedItem X) :=
  nest (s.outer h) forYou scoredPosts forYou.sources.tail (within s m (later s h q)) m.lost

/-- Phoenix ran during the request that started at `h`, if the source is on and the viewer is no test user. -/
def Happened (s : Site X) (h : History X Built) (q : Query X) (m : Moment X) : Prop :=
  (∃ u, m.start = h ++ u) ∧ (s.ads.only (later s h q) = false → (later s h q).userId ∉ Entry.testUsers → Ran s m (later s h q))

theorem runner_answers (d : s.Sound) {q : Query X} {h : History X Built} {t : StageProof.Trace (Query X) (FeedItem X) Built}
    {v : StageProof.Val (Query X) (FeedItem X) Built} {outs : List (StageProof.Val (Query X) (FeedItem X) Built)}
    (done : (s.outerRun h).text (s.outer h) forYou q = .ok (v, outs) t) :
    ∃ m, Happened s h q m ∧ v = StageProof.ResponseV ((whole s h m q).execute q) ∧
      ∃ before inner, t = before ++ StageProof.dispatched ((whole s h m q).execute q) :: inner := by
  have src : forYou.sources = scoredPosts :: forYou.sources.tail := by decide +kernel
  have new : scoredPosts ∉ forYou.sources.tail := by decide +kernel
  have plain : forYou.hydrators = [] := by decide +kernel
  obtain ⟨lost, _, ss, -, ⟨a, given, rfl⟩, e, before, inner, tr⟩ := finished_over (d.outer h)
    (Good := fun q ss => ∃ a, ((s.outer h).on scoredPosts q = true → ∃ u, s.SourceGives (h ++ u) q a) ∧
      ss = { enable := (s.outer h).on scoredPosts, run := fun _ => a } :: forYou.sources.tail.map (s.outer h).sourceOf)
    (fun q h' cs t e =>
      let ⟨a, x, y⟩ := fetch_first (F := (s.outerRun h).fetches) src new (d.outer h).sourceOn (d.join h) q h' cs t e
      ⟨_, ⟨a, x, rfl⟩, y⟩) (d.outerSorts h) q done
  have clean : ∀ ss, without { (s.outer h).pipeline forYou with sources := ss } lost = { (s.outer h).pipeline forYou with sources := ss } := by
    intro ss
    have n : ((s.outer h).pipeline forYou).hydrators = [] := by simp only [Works.pipeline, plain, List.map_nil]
    simp only [without, n]; rfl
  rw [clean] at e tr
  have same : ∃ m, Happened s h q m ∧ ({ (s.outer h).pipeline forYou with sources :=
      { enable := (s.outer h).on scoredPosts, run := fun _ => a } :: forYou.sources.tail.map (s.outer h).sourceOf } :
      Delivery.Pipeline (Query X) (FeedItem X)).execute q = (whole s h m q).execute q := by
    cases on : (s.outer h).on scoredPosts (later s h q) with
    | false =>
      refine ⟨⟨h, {}, fun _ => false⟩, ⟨⟨[], (List.append_nil _).symm⟩, fun off => ?_⟩, ?_⟩
      · rw [switched d, off] at on; cases on
      · refine execute_sources _ _ q ?_
        show Delivery.fetchAll _ (later s h q) = Delivery.fetchAll _ (later s h q)
        simp only [Delivery.fetchAll, List.filter_cons, on, Bool.false_eq_true, ite_false]
    | true =>
      obtain ⟨u, g⟩ := given on
      obtain ⟨m, start, r, x⟩ := source_answers d g
      refine ⟨m, ⟨⟨u, start⟩, fun _ => r⟩, ?_⟩
      subst x
      refine execute_sources _ _ q ?_
      show Delivery.fetchAll _ (later s h q) = Delivery.fetchAll _ (later s h q)
      simp only [Delivery.fetchAll, List.filter_cons, on, ite_true, List.flatMap_cons]
      rfl
  obtain ⟨m, hm, same⟩ := same
  exact ⟨m, hm, same ▸ e, before, inner, same ▸ tr⟩

/-- **What `execute_stages` of For You gives to the server.** -/
theorem answers (d : s.Sound) {q : Query X} {h t : History X Built} {r : Answer X} (done : s.server.stages q h = .ok r t) :
    ∃ m, Happened s h q m ∧ r = answerOf ((whole s h m q).execute q) ∧
      ∃ before inner, t = (before ++ StageProof.dispatched ((whole s h m q).execute q) :: inner).map .stage := by
  replace done : s.forYouStages q h = .ok r t := done
  rw [forYouStages, onRunner] at done
  split at done
  · next e =>
    obtain ⟨m, happened, x, before, inner, rfl⟩ := runner_answers d e
    injection done with a b
    injection x with _ x
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq,
      StageProof.Val.query.injEq] at x
    obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, ⟨-, rfl⟩, -, rfl⟩ := x
    exact ⟨m, happened, a.symm, before, inner, b.symm⟩
  all_goals cases done

end Site
end PathProof
