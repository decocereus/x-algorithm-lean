import OuterCompositionProof.Request

/-!
A For You server whose Phoenix runs on posts of another type.

`ScoredPostsServer::run_pipeline` calls `execute_stages` of Phoenix and reads its response. In `PathProof` the candidates of that run have the type that the server passes on. A full post does not fit
into it. Here the run may have any type `C` of candidates, and only its response is turned into candidates of the server, at the one place where `run_pipeline` gets it. So there is one run, and
nothing has to be compared with a second one.

`Sound` is what is assumed of such a server, and `wire` makes one of any server.
-/
namespace FullPostFeed
open ServerProof (Query FeedItem History Event)
open HandlerProof (Found Servers)
open WiringProof PathProof
open StageProof (sourceCall)
open StageRunner (KeepsOrder inTurn inTurn_contract)
open OutputProof.Linked (Held Rest)
open SharedTimeline (liveLinked madeOf Links)
open BlenderProof (postsOf)
open ForYou

variable {X : Type}

/-! ## Any Phoenix behind the first source -/

/-- `execute_stages` of a pipeline, as a server calls it. -/
abbrev Stage (X : Type) := Query X → ServerProof.M (Event X Built) Empty (Found X)

/-- The servers of `s`, with `P` as Phoenix. -/
def servers (P : Stage X) (s : Live X) : Servers X Built := { s.servers with stages := fun p => if p = .phoenix then P else s.servers.stages p }

/-- **`ScoredPostsSource` may answer `r`** to the query `q` if its text, started at `h` in front of `P`, gives `r`. -/
def SourceGives (P : Stage X) (s : Live X) (h : History X Built) (q : Query X) (r : Option (List (FeedItem X))) : Prop :=
  ∃ r' t, ServerProof.run (outerWorld (servers P s) s.ads PathProof.Src.source 5) PathProof.Src.sourceRun [PathProof.self (servers P s), ServerProof.queryV q, .tag "PipelineStage::Source"] h =
    .ok (PathProof.replyV r', []) t ∧ r = r'.map (·.map s.item)

/-- With the Phoenix of `s` this is what `Live.Sound` speaks of. -/
theorem same_source (s : Live X) : SourceGives s.phoenixStages s = s.SourceGives := rfl

/-- **What is assumed of the For You components.** It is `Live.Sound` without its two conditions on the inner pipeline, which is not used here, and without the condition on when the first source is on,
which is not needed. Every component may panic or never return. -/
structure Sound (P : Stage X) (s : Live X) : Prop where
  /-- When a component is on. -/
  outer : ∀ h, Conditioned (s.outer h).on (s.outerRun h).leaves (s.outerRun h).fetches (s.outerQuery h) (s.outerPart h)
  /-- `sort_unstable_by_key` sorts. -/
  outerSorts : ∀ h, (forYou.crew (s.outerQuery h) (s.outerPart h) (s.outerRun h).sched (s.outerRun h).dropped).Sorts
  /-- `join_all` keeps its order. The first source runs its text in front of `P`, at some moment of the request. -/
  join : ∀ h, KeepsOrder (s.outerRun h).fetches.join fun v r => ∀ q, v = sourceCall q scoredPosts → ∃ u, SourceGives P s (h ++ u) q r

/-! ## Such a server -/

/-- The first source, run from its text. -/
def fromText (P : Stage X) (s : Live X) (h : History X Built) (q : Query X) : StageProof.M (Query X) (FeedItem X) Built (Option (List (FeedItem X))) := fun _ =>
  match ServerProof.run (outerWorld (servers P s) s.ads PathProof.Src.source 5) PathProof.Src.sourceRun
      [PathProof.self (servers P s), ServerProof.queryV q, .tag "PipelineStage::Source"] h with
  | .ok (v, []) _ => match readReply s.toSite v with | some r => .ok r [] | none => .stuck
  | .panic _ => .panic []
  | .never _ => .never []
  | _ => .stuck

/-- One future of the join. Only `ScoredPostsSource` changes. -/
def ask (P : Stage X) (s : Live X) (h : History X Built) :
    StageProof.Val (Query X) (FeedItem X) Built → StageProof.M (Query X) (FeedItem X) Built (Option (List (FeedItem X)))
  | .fut (.comp .source k) n [.query q, t] =>
    if k = scoredPosts then StageProof.call ⟨.comp .source k, n, [.query q, t]⟩ (fromText P s h q) else OuterSource.alone s h (.fut (.comp .source k) n [.query q, t])
  | v => OuterSource.alone s h v

/-- **`s` with `P` as its Phoenix.** The other components of For You stay as they are. -/
def wire (P : Stage X) (s : Live X) : Live X := { s with
  outerRun := fun h => { s.outerRun h with fetches := { (s.outerRun h).fetches with join := inTurn (ask P s h) false } } }

variable {P : Stage X} {s : Live X}

theorem ask_first (h : History X Built) (q : Query X) :
    ask P s h (sourceCall q scoredPosts) = StageProof.call ⟨.comp .source scoredPosts, "run", [.query q, .tag "PipelineStage::Source"]⟩ (fromText P s h q) := by
  first | exact ite_eq_left rfl | simp only [ask, ite_true]

theorem text_gives {h : History X Built} {q : Query X} {h' t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Option (List (FeedItem X))}
    (e : fromText P s h q h' = .ok r t) : SourceGives P s h q r := by
  unfold fromText at e
  unfold SourceGives
  have text := Site.source_text_of (servers P s) s.ads 0 q
  rw [text] at e ⊢
  unfold ServerProof.gives at e ⊢
  split at e
  · next v t'' e' =>
    obtain ⟨a, t1, t2, ran, made, rfl⟩ := ServerProof.ok_bind.mp e'
    obtain ⟨pair, rfl⟩ := ServerProof.ok_pure.mp made
    obtain rfl : PathProof.replyV a = v := congrArg Prod.fst pair
    rw [read_reply] at e
    injection e with e _
    exact ⟨a, _, e', e.symm⟩
  all_goals cases e

/-- **`Sound` can be met for every `P`.** The first source runs its text for real. -/
theorem wire_sound (outer : ∀ h, Conditioned (s.outer h).on (s.outerRun h).leaves (s.outerRun h).fetches (s.outerQuery h) (s.outerPart h))
    (sorts : ∀ h, (forYou.crew (s.outerQuery h) (s.outerPart h) (s.outerRun h).sched (s.outerRun h).dropped).Sorts) : Sound P (wire P s) where
  outer h := ⟨(outer h).filterOn, (outer h).scorerOn, (outer h).selectorOn, (outer h).sourceOn, (outer h).queryOn, (outer h).partOn⟩
  outerSorts := sorts
  join h := by
    refine inTurn_contract _ _ (fun v h' r t e => ?_) false
    rintro q rfl
    rw [ask_first] at e
    exact StageRunner.Ensures.call (P := fun r => ∃ u, SourceGives P (wire P s) (h ++ u) q r) _
      (fun h' r t e => ⟨[], by rw [List.append_nil]; exact (text_gives (s := s) e : SourceGives P s h q r)⟩) h' r t e

/-! ## The other texts of For You keep it -/

section
variable {D : OuterSource.Reads X} {W : History X Built → OuterComposition.World D} {T : OuterSource.Kind → Bridge.Rs}
  {C : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → OuterSource.Clients} {b : Bool} {n : Nat}
  {R : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → BlenderProof.Reads X}

theorem filters_keep (d : Sound P s) : Sound P (OuterComposition.withFilters W s) where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, (d.outer h).queryOn, (d.outer h).partOn⟩
  outerSorts := d.outerSorts
  join := d.join

theorem sources_keep (d : Sound P s) : Sound P (OuterSource.withTexts T D C b s) where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, (d.outer h).queryOn, (d.outer h).partOn⟩
  outerSorts := d.outerSorts
  join h := by
    refine inTurn_contract _ _ (fun v h' r t e => ?_) b
    rintro q rfl
    simp only [OuterSource.oneOf, OuterSource.not_first] at e
    unfold OuterSource.alone at e
    split at e
    · next ran => injection e with e _; subst e; exact (d.join h _ _ _ _ ran).2 0 _ _ rfl rfl q rfl
    all_goals cases e

theorem selector_keeps (d : Sound P s) : Sound P (BlenderProof.withBlender R n s) where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, (d.outer h).queryOn, (d.outer h).partOn⟩
  outerSorts := d.outerSorts
  join := d.join

/-- The seven other sources, the three filters and the selector can all be their texts. -/
theorem assembled_keep (d : Sound P s) : Sound P (OuterComposition.assembled W C n s) := selector_keeps (sources_keep (filters_keep d))
end

/-! ## Phoenix on full posts -/

variable {Q C A : Type}

/-- **A Phoenix on candidates `C` and queries `Q`.** Its components may look at all that the request did before. `enter`, `back` and `read` are how the server talks to it. In X they are not there,
because the server has the same types. -/
structure Full (Q C A : Type) where
  flag : History (Held A) Built → String → Q → Bool
  leaves : History (Held A) Built → StageProof.Leaves Q C Built
  fetches : History (Held A) Built → StageProof.Fetches Q C Built
  query : History (Held A) Built → StageProof.Trace Q C Built → Built → HydrationProof.QueryComp Q
  part : History (Held A) Built → StageProof.Trace Q C Built → Built → Hydration.Part Q C
  sched : History (Held A) Built → StageProof.Trace Q C Built → HydrationProof.Sched Q C
  dropped : History (Held A) Built → StageProof.Trace Q C Built → Bool
  /-- `sort_unstable_by_key` sorts. -/
  sorts : ∀ h, (phoenix.crew (query h) (part h) (sched h) (dropped h)).Sorts
  /-- The query that the run gets for the query of the server. -/
  enter : History (Held A) Built → Query (Held A) → Q
  /-- The query that the server gets back, from its own one and that of the response. -/
  back : Query (Held A) → Q → Query (Held A)
  /-- The fields of a post that `candidates_to_scored_posts` reads. -/
  read : C → Entry.Candidate

namespace Full
variable (c : Full Q C A)

/-- **The run**: the parsed `execute_stages` on the wiring of the parsed constructor of Phoenix. -/
def run (h : History (Held A) Built) (q : Query (Held A)) : StageProof.Out Q C Built (StageProof.Val Q C Built × List (StageProof.Val Q C Built)) :=
  StageProof.run (RunnerProof.composed (phoenix.leaves (c.flag h) (c.leaves h)) (phoenix.fetches (c.fetches h)) (phoenix.crew (c.query h) (c.part h) (c.sched h) (c.dropped h)))
    StageProof.Src.executeStages [.self, .query (c.enter h q)] []

/-- A post as the server holds it. -/
def put (v : C) : Held A := .candidate (c.read v)

/-- The response as the server gets it. -/
def handed (q : Query (Held A)) (r : Delivery.Result Q C) : Delivery.Result (Query (Held A)) (Held A) :=
  ⟨c.back q r.query, r.retrieved.map c.put, r.filtered.map c.put, r.selected.map c.put, []⟩

/-- **`execute_stages` as `run_pipeline` calls it**: the run, and its response in the types of the server. The cell of the carousel is empty. As in `Live.phoenixStages`, the calls of the components do
not enter the history of the request. -/
def stages : Stage (Held A) := fun q h =>
  match c.run h q with
  | .ok (.struct _ [(_, .cands r), (_, .cands f), (_, .cands s), (_, .arc (.query q'))], []) _ => .ok (Site.found {} (c.handed q ⟨q', r, f, s, []⟩)) []
  | .ok _ _ => .stuck
  | .panic _ => .panic []
  | .never _ => .never []
  | .stuck => .stuck

/-- The post that the server makes of `v`. -/
def post (U : Rest A) (s : Live (Held A)) (q : Query (Held A)) (q' : Q) (v : C) : Entry.Post := madeOf U s (c.back q q') (c.put v)

variable {c}

/-- What a finished run gives is a response. -/
theorem answered {h : History (Held A) Built} {q : Query (Held A)} {v : StageProof.Val Q C Built} {outs : List (StageProof.Val Q C Built)} {t : StageProof.Trace Q C Built}
    (done : c.run h q = .ok (v, outs) t) : ∃ r, v = StageProof.ResponseV r := by
  unfold run at done
  obtain ⟨r, _, _, _, e, _⟩ := StageRunner.dispatch_last _ _ (RunnerProof.composed_serves _ _ _ (c.sorts h)) _ done
  exact ⟨r, e⟩

/-- **The server goes on only with the response of a finished run.** -/
theorem stages_ok {h : History (Held A) Built} {q : Query (Held A)} {f : Found (Held A)} {t : History (Held A) Built} (ran : c.stages q h = .ok f t) :
    ∃ r₀ t₀, c.run h q = .ok (StageProof.ResponseV r₀, []) t₀ ∧ f = Site.found {} (c.handed q r₀) := by
  unfold stages at ran
  cases e : c.run h q with
  | ok w t₀ =>
    obtain ⟨v, outs⟩ := w
    obtain ⟨r₀, rfl⟩ := answered e
    rw [e] at ran
    simp only [StageProof.ResponseV] at ran
    cases outs with
    | cons _ _ => cases ran
    | nil =>
      injection ran with ran _
      subst ran
      exact ⟨r₀, t₀, by first | rfl | exact e, rfl⟩
  | _ => rw [e] at ran; cases ran

/-- **What the first source hands on.** A test user gets nothing. For everyone else there is a finished run, and the posts are those that it selected, in its order. -/
theorem handed_on {U : Rest A} {s : Live (Held A)} (link : Links U s) {h : History (Held A) Built} {q : Query (Held A)} {items : List (FeedItem (Held A))}
    (g : SourceGives c.stages s h q (some items)) :
    (q.userId ∈ Entry.testUsers ∧ items = []) ∨
    (q.userId ∉ Entry.testUsers ∧ ∃ r₀ t₀, c.run (Site.asked h q) q = .ok (StageProof.ResponseV r₀, []) t₀ ∧ postsOf items = r₀.selected.map (c.post U s q r₀.query)) := by
  obtain ⟨r', t, done, e⟩ := g
  rcases Site.source_found done with ⟨user, rfl⟩ | ⟨user, f, t', ran, rfl⟩
  · exact .inl ⟨user, Option.some.inj (show some items = some [] from e)⟩
  · refine .inr ⟨user, ?_⟩
    change c.stages q (Site.asked h q) = _ at ran
    obtain ⟨r₀, t₀, ran₀, rfl⟩ := stages_ok ran
    refine ⟨r₀, t₀, ran₀, ?_⟩
    have is : items = s.items {} (returned (c.handed q r₀)) :=
      (Option.some.inj e).trans (Site.items_fed s.toSite {} (c.handed q r₀) (Site.found {} (c.handed q r₀)) none false)
    have posts := OuterComposition.items_posts U s {} (c.handed q r₀)
    rw [show liveLinked U s = s from link] at posts
    rw [is, posts]
    exact List.map_map
end Full

end FullPostFeed
