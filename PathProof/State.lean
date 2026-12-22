import PathProof.Runs

/-!
The same path for components that share state.

`Site.Sound` wants each component to give one answer for the same arguments while a pipeline runs. In the release that
is false. `ThunderSource` writes `in_network_replies` of the query and `FollowingRepliedUsersHydrator` reads it later in
the same run. Here only `enable` is fixed. Every other part of a component is a program that sees the calls before it, so
it may read what another one wrote. The server, the source and the joins are those of `Site`.

What a pipeline did is then `WiringProof.Did`, stage by stage, and not one `Delivery.Pipeline`.
-/
namespace PathProof
open ServerProof HandlerProof WiringProof
open ForYou
open StageRunner (KeepsOrder)
open RunnerProof (composed)
variable {X : Type}

/-- A `Site` with hydrators that see the calls before them. Of `outer` and `inner` only the conditions and the hook are
used. The other components are the programs in `outerRun` and `innerRun`. -/
structure Live (X : Type) extends Site X where
  outerQuery : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Built → HydrationProof.QueryComp (Query X)
  outerPart : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Built → Hydration.Part (Query X) (FeedItem X)
  innerQuery : History X Built → StageProof.Trace (Query X) X Built → Built → HydrationProof.QueryComp (Query X)
  innerPart : History X Built → StageProof.Trace (Query X) X Built → Built → Hydration.Part (Query X) X

namespace Live
variable (s : Live X)

/-- The text of `execute_stages` of Phoenix, asked with the query `q` after the history `h`. -/
def phoenixText (h : History X Built) (q : Query X) :=
  StageProof.run (composed (phoenix.leaves (s.inner h).flag (s.innerRun h).leaves) (phoenix.fetches (s.innerRun h).fetches)
    (phoenix.crew (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped)) StageProof.Src.executeStages [.self, .query q] []

/-- `Site.phoenixStages` with these hydrators. -/
def phoenixStages (q : Query X) : M (Event X Built) Empty (Found X) := fun h =>
  match s.phoenixText h q with
  | .ok (.struct _ [(_, .cands r), (_, .cands f), (_, .cands s'), (_, .arc (.query q'))], []) t =>
    .ok (Site.found (s.cells h q t) ⟨q', r, f, s', []⟩) []
  | .ok _ _ => .stuck
  | .panic _ => .panic []
  | .never _ => .never []
  | .stuck => .stuck

def posts : Servers X Built := { s.servers with stages := fun p => if p = .phoenix then s.phoenixStages else s.servers.stages p }

def forYouStages : Query X → M (Event X Built) Empty (Answer X) :=
  onRunner (fun h => forYou.leaves (s.outer h).flag (s.outerRun h).leaves) (fun h => forYou.fetches (s.outerRun h).fetches)
    (fun h => forYou.crew (s.outerQuery h) (s.outerPart h) (s.outerRun h).sched (s.outerRun h).dropped)

def server : Services X Built := { s.servers.base with stages := s.forYouStages }

/-- `Site.SourceGives` in front of this Phoenix. -/
def SourceGives (h : History X Built) (q : Query X) (r : Option (List (FeedItem X))) : Prop :=
  ∃ r' t, ServerProof.run (outerWorld s.posts s.ads Src.source 5) Src.sourceRun [self s.posts, queryV q, .tag "PipelineStage::Source"] h =
    .ok (replyV r', []) t ∧ r = r'.map (·.map s.item)

/-- **What is assumed here.** Nothing about what a component answers, except when it is on. -/
structure Sound : Prop where
  outer : ∀ h, Conditioned (s.outer h).on (s.outerRun h).leaves (s.outerRun h).fetches (s.outerQuery h) (s.outerPart h)
  inner : ∀ h, Conditioned (s.inner h).on (s.innerRun h).leaves (s.innerRun h).fetches (s.innerQuery h) (s.innerPart h)
  /-- `join_all` keeps its order. The first source runs its text, at some moment of the request. -/
  join : ∀ h, KeepsOrder (s.outerRun h).fetches.join fun v r => ∀ q, v = StageProof.sourceCall q scoredPosts → ∃ u, s.SourceGives (h ++ u) q r
  /-- `ScoredPostsSource` is on if the text of its `enable` says so. -/
  enable : ∀ h q, ServerProof.run (outerWorld s.posts s.ads Src.source 5) Activation.Src.ScoredPostsSource [self s.posts, queryV q] h =
    .ok (.bool ((s.outer h).on scoredPosts q), []) []
  outerSorts : ∀ h, (forYou.crew (s.outerQuery h) (s.outerPart h) (s.outerRun h).sched (s.outerRun h).dropped).Sorts
  innerSorts : ∀ h, (phoenix.crew (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped).Sorts

/-! ## What happened -/

/-- **Phoenix answered `r`** to the query `q`, asked after the history `h`, with the calls `t`. Each stage ran the
components of the constructor that are on, in its order, and the last thing it did was to spawn the side effects of
Phoenix with `r`. -/
def PhoenixDid (h : History X Built) (q : Query X) (t : StageProof.Trace (Query X) X Built) (r : Delivery.Result (Query X) X) : Prop :=
  s.phoenixText h q = .ok (StageProof.ResponseV r, []) t ∧
  Did (s.inner h).on phoenix (s.inner h).flag (s.innerRun h).leaves (s.innerRun h).fetches (s.innerQuery h) (s.innerPart h)
    (s.innerRun h).sched (s.innerRun h).dropped q [] t (StageProof.ResponseV r)

/-- **The first source gave `items`** for the query `q`. A test user gets none. For everyone else Phoenix ran on `q`, and
they are its selected posts and then its carousel. -/
def Fetched (h : History X Built) (q : Query X) (items : List (FeedItem X)) : Prop :=
  (q.userId ∈ Entry.testUsers ∧ items = []) ∨
  (q.userId ∉ Entry.testUsers ∧ ∃ u t r, let h' := Site.asked (h ++ u) q
    s.PhoenixDid h' q t r ∧ items = s.items (s.cells h' q t) (returned r))

/-- **For You answered `r`** to the query `q`, with the calls `t`. As for Phoenix. And whenever the sources were joined
for a query that is not for an ads-only feed, the first answer is that of `ScoredPostsSource` for this very query. For an
ads-only feed the source was not among them, as its condition in `Did` says. -/
def ForYouDid (h : History X Built) (q : Query X) (t : StageProof.Trace (Query X) (FeedItem X) Built)
    (r : Delivery.Result (Query X) (FeedItem X)) : Prop :=
  Did (s.outer h).on forYou (s.outer h).flag (s.outerRun h).leaves (s.outerRun h).fetches (s.outerQuery h) (s.outerPart h)
    (s.outerRun h).sched (s.outerRun h).dropped q [] t (StageProof.ResponseV r) ∧
  ∀ q₂ rs, WiringProof.Within [] t ((s.outerRun h).fetches.join ((forYou.sources.filter ((s.outer h).on · q₂)).map (StageProof.sourceCall q₂))) rs →
    s.ads.only q₂ = false → ∃ items rest, rs = some items :: rest ∧ s.Fetched h q₂ items

/-- `Site`'s answer to "what is the feed", for these components. -/
def Delivers (q : Query X) (h t : History X Built) (f : Feed X) : Prop :=
  (q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩ ∧ t = []) ∨
  (q.userId ∉ Entry.testUsers ∧ ∃ u r after, s.ForYouDid h q u r ∧
    t = u.map .stage ++ .call Services.summaryCall :: after ∧
    s.server.Blended (answerOf r) ((s.server.summary (h ++ u.map .stage ++ [.call Services.summaryCall])).map s.server.finishTrace) f)

variable {s}

theorem switched (d : s.Sound) (h : History X Built) (q : Query X) : (s.outer h).on scoredPosts q = !s.ads.only q := by
  have e := d.enable h q
  rw [enable_source] at e
  injection e with e
  injection e with e
  injection e with e
  exact e.symm

theorem fetched_of (d : s.Sound) {h : History X Built} {q : Query X} {r : Option (List (FeedItem X))} {u : History X Built}
    (g : s.SourceGives (h ++ u) q r) : ∃ items, r = some items ∧ s.Fetched h q items := by
  obtain ⟨r', t, done, rfl⟩ := g
  rcases Site.source_found done with ⟨user, rfl⟩ | ⟨user, f, t', ran, rfl⟩
  · exact ⟨[], rfl, .inl ⟨user, rfl⟩⟩
  change s.phoenixStages q _ = _ at ran
  unfold phoenixStages at ran
  cases e : s.phoenixText (Site.asked (h ++ u) q) q with
  | ok v t =>
    obtain ⟨v, outs⟩ := v
    have did := wired_stages (d.inner _) phoenix _ (d.innerSorts _) e
    obtain ⟨p, rfl⟩ : ∃ p, v = StageProof.ResponseV p := by
      obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hv, -⟩ := did
      exact ⟨_, hv⟩
    rw [e] at ran
    simp only [StageProof.ResponseV] at ran
    cases outs with
    | cons _ _ => cases ran
    | nil =>
      injection ran with ran _
      subst ran
      let c := s.cells (Site.asked (h ++ u) q) q t
      exact ⟨_, rfl, .inr ⟨user, u, t, p, ⟨e, did⟩, Site.items_fed s.toSite c p (Site.found c p) none false⟩⟩
  | _ => rw [e] at ran; cases ran

theorem for_you_did (d : s.Sound) {q : Query X} {h t : History X Built} {a : Answer X} (done : s.server.stages q h = .ok a t) :
    ∃ u r, s.ForYouDid h q u r ∧ a = answerOf r ∧ t = u.map .stage := by
  replace done : s.forYouStages q h = .ok a t := done
  rw [forYouStages, onRunner] at done
  split at done
  · next e =>
    have did := wired_stages (d.outer h) forYou _ (d.outerSorts h) e
    have hv := did
    obtain ⟨q₁, q₂, rs, hydrated, g₁, scored, s₁, post, g₂, -, -, -, -, -, -, -, -, -, hv, -⟩ := hv
    rw [hv] at did
    injection done with a b
    injection hv with _ x
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq,
      StageProof.Val.query.injEq] at x
    obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, ⟨-, rfl⟩, -, rfl⟩ := x
    refine ⟨_, _, ⟨did, fun q₂ rs ran feed => ?_⟩, a.symm, b.symm⟩
    have on : (s.outer h).on scoredPosts q₂ = true := by rw [switched d, feed]; rfl
    have src : forYou.sources = scoredPosts :: forYou.sources.tail := by decide +kernel
    obtain ⟨_, _, _, _, ran⟩ := ran
    have kept := d.join h _ _ _ _ ran
    rw [src, List.filter_cons, on] at kept
    cases rs with
    | nil => cases kept.1
    | cons r rest =>
      obtain ⟨u, g⟩ := kept.2 0 _ r rfl rfl q₂ rfl
      obtain ⟨items, rfl, x⟩ := fetched_of d g
      exact ⟨items, rest, rfl, x⟩
  all_goals cases done

theorem delivers (d : s.Sound) {q : Query X} {h t : History X Built} {f : Feed X} (done : s.server.feed q h = .ok f t) : s.Delivers q h t f := by
  rcases s.server.feed_blended q done with a | ⟨user, r, t1, t2, ran, e, b⟩
  · exact .inl a
  · obtain ⟨u, r, did, rfl, rfl⟩ := for_you_did d ran
    exact .inr ⟨user, u, r, t2, did, e, b⟩

end Live

/-! ## The assumptions can be met -/

/-- `s` as a `Live` one, whose hydrators do not look at the calls. -/
def Site.live (s : Site X) : Live X := { s with
  outerQuery := fun h _ => (s.outer h).queryComp, outerPart := fun h _ => (s.outer h).hydrator
  innerQuery := fun h _ => (s.inner h).queryComp, innerPart := fun h _ => (s.inner h).hydrator }

/-- It is the same server. So `Live` is about every server that `Site` is about. -/
theorem Site.live_server (s : Site X) : s.live.server = s.server ∧ s.live.posts = s.posts := ⟨rfl, rfl⟩

/-- **`Site.Sound` is the stronger assumption.** -/
theorem Site.Sound.live {s : Site X} (d : s.Sound) : s.live.Sound where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, fun _ _ => rfl, fun _ k => withEnable_on _ _⟩
  inner h := ⟨(d.inner h).filterOn, (d.inner h).scorerOn, (d.inner h).selectorOn, (d.inner h).sourceOn, fun _ _ => rfl, fun _ k => withEnable_on _ _⟩
  join h vs := fun h' rs t e => by
    have c := d.join h vs h' rs t e
    exact ⟨c.1, fun i v r a b q v' => (c.2 i v r a b scoredPosts q v').1 rfl⟩
  enable := d.enable
  outerSorts := d.outerSorts
  innerSorts := d.innerSorts

end PathProof
