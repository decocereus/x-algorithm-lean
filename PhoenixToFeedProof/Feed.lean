import OuterCompositionProof.Request
import OuterCompositionProof.Posts
import PhoenixSelectionProof.Request
import PhoenixToFeedProof.Runs

/-!
From the posts that Phoenix hydrated to the ordinary posts of one feed.

`Full` has the components of `PhoenixSelectionProof.in_request`: X's texts for 27 filters, five scorers and the selector, and anything for the rest. `Behind` says that they stand behind the Phoenix of a
`Live` server in one request, one component at a time (`Matches`). Then the run that this request waited for has a run of X's texts behind it, `in_request` speaks of that run, and
`OuterComposition` carries its ids to the feed.
-/
namespace PhoenixToFeedProof
open Bridge (Val assoc fieldV)
open FiveProof (Whole Outer Components History Fits Passed Selected queryFields wanted whole chosen)
open AttachProof (RankSetting)
open EarlySelectionProof (Wrap Settled Typed Replies)
open PartitionFilterProof (Worlds)
open LateSelectionProof (Late Rules Picker Meters Tuning Published Asks Picks rules both)
open PhoenixSelectionProof (Steps Answered stack)
open WiringProof (Built phoenix)
open PathProof (Live Site)
open OutputProof.Linked (Held Rest)
open SharedTimeline (Knobs liveLinked)
open ServerProof (tweets)
open ForYou

/-! ## Ids -/

section
variable {F : Type}

/-- **The id of a post of Phoenix as a number**: the `u64` in its field `tweet_id`. A value without one has none, and does not read as 0. -/
def tweetOf (v : Val F) : Option Nat := match fieldV "tweet_id" v with
  | some (.int .u64 n) => some n.toNat
  | _ => none

theorem tweet_late (p : Late F) : tweetOf p.enc = some p.id := by
  unfold tweetOf
  rw [LateSelectionProof.Late.field, LateSelectionProof.late_id]
  exact congrArg some (Int.toNat_natCast _)
end

theorem count_one {l : List Nat} (d : l.Nodup) (i : Nat) : l.count i ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have d := List.nodup_cons.mp d
    have rest := ih d.2
    have none_ : x = i → l.count i = 0 := fun e => List.count_eq_zero.mpr (e ▸ d.1)
    simp only [List.count_cons, beq_iff_eq]
    split
    · next e => have z := none_ e; omega
    · omega

theorem nodup_count {l : List Nat} (h : ∀ i, l.count i ≤ 1) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    refine List.nodup_cons.mpr ⟨fun m => ?_, ih fun i => ?_⟩
    · have a := h x
      have b : 0 < l.count x := List.count_pos_iff.mpr m
      rw [List.count_cons_self] at a
      omega
    · have a := h i
      rw [List.count_cons] at a
      exact Nat.le_trans (Nat.le_add_right _ _) a

/-- The timeline casts an id to `i64`. **Two ids that fit in `u64` stay two.** -/
theorem wrap_apart {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (e : ServerProof.wrap64 a = ServerProof.wrap64 b) : a = b := by
  unfold ServerProof.wrap64 at e
  simp only [Int.bmod_def] at e
  omega

theorem wrapped {l : List Nat} (d : l.Nodup) (small : ∀ i ∈ l, i < 2 ^ 64) : (l.map ServerProof.wrap64).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    have d := List.nodup_cons.mp d
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun m => ?_, ih d.2 fun i m => small i (List.mem_cons_of_mem _ m)⟩
    obtain ⟨y, my, e⟩ := List.mem_map.mp m
    have same : y = x := wrap_apart (small y (List.mem_cons_of_mem _ my)) (small x (List.mem_cons_self ..)) e
    exact d.1 (same ▸ my)

/-- Ids that do not fit in `u64` can become one. No id of the release is like that, but a `Nat` of the model may be. -/
theorem wrap_joins : ServerProof.wrap64 1 = ServerProof.wrap64 (2 ^ 64 + 1) := by decide +kernel

/-! ## The components of the texts -/

/-- **A Phoenix on full posts**: all that `PhoenixSelectionProof.in_request` is about, with the query and the calls before the request. -/
structure Full (F : Type) where
  X : Outer F
  b : OutcomeProof.Built
  past : History F → OutcomeProof.Past F
  wrap : Built → History F → Wrap
  inner : Built → History F → Wrap
  w : Worlds F
  P : Picker F
  meters : History F → Meters F
  L : Components F
  on : Built → AttachProof.Query F → Bool
  G : StageProof.Fetches (AttachProof.Query F) (Val F) Built
  query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)
  part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F)
  sched : History F → HydrationProof.Sched (AttachProof.Query F) (Val F)
  dropped : History F → Bool
  flag : String → AttachProof.Query F → Bool
  q₀ : AttachProof.Query F
  h₀ : History F

section
variable {F : Type}

/-- X's texts for the five scorers, the selector and the 27 filters, and `L` for the rest. -/
abbrev Full.parts (c : Full F) : Components F := c.X.live c.b c.past (stack c.X.fm c.wrap c.inner c.w c.P c.meters c.L)
abbrev Full.crew (c : Full F) : RunnerProof.Crew (AttachProof.Query F) (Val F) Built := phoenix.crew c.query c.part c.sched c.dropped
/-- The parsed `execute_stages` with these components. -/
abbrev Full.run (c : Full F) := StageProof.run (RunnerProof.composed (phoenix.leaves c.flag c.parts) (phoenix.fetches c.G) c.crew) StageProof.Src.executeStages [.self, .query c.q₀] c.h₀

/-- What `in_request` assumes of the components. -/
structure Full.Sound (c : Full F) : Prop where
  on : WiringProof.Conditioned c.on c.parts c.G c.query c.part
  selects : ∀ q, c.on phoenix.selector q = true
  sorts : c.crew.Sorts
  texts : ∀ h q, Published (c.on · q) (c.part h)

/-- What `in_request` assumes of the posts that the hydrators left. Copies are allowed, and nothing is said about ids. -/
structure Full.Arrived (c : Full F) (q₂ : AttachProof.Query F) (hydrated : List (Val F)) (ws₀ : List (Whole F)) (allow rootOnly : Bool) (k : AttachProof.Dials F) (l : FiveProof.Later F) (ids : List Nat)
    (carousel : Whole F → F) (s : ColdProof.Switches F) (kn : OutcomeProof.Knobs F) (sw : Bool) : Prop where
  read : hydrated = ws₀.map Whole.enc
  typed : ∀ w ∈ ws₀, Typed w
  replies : Replies q₂.req.base.params allow rootOnly
  fits : Fits c.X q₂ k l ids carousel ws₀.length
  setting : RankSetting c.X.A q₂ (ws₀.map Whole.full) s kn
  ranking : assoc "EnableRanking" q₂.req.base.params = some (.bool sw)
  new : ∀ w ∈ ws₀, w.post.marks.attached = none

/-- What `in_request` assumes of the selected posts after the late hydrators, and `R` as the rules of the five late filters. -/
structure Full.After (c : Full F) (q₂ : AttachProof.Query F) (r : TopKProof.Request F) (post : List (Val F)) (hs : List (LateSelectionProof.Late F)) (noVideos : Bool) (tune : Tuning F) (cell : Option (Val F))
    (pick : List (LateSelectionProof.Late F) → List (LateSelectionProof.Late F) → List (LateSelectionProof.Late F)) (R : Rules F) : Prop where
  read : post = hs.map LateSelectionProof.Late.enc
  asks : Asks (queryFields q₂) q₂.req.base.params r noVideos tune cell
  picks : Picks c.P (queryFields q₂) tune pick
  rule : R = rules c.P (queryFields q₂) r noVideos tune pick
end

/-! ## The ids of a feed -/

section
variable {F : Type}

/-- **Where the ordinary posts of a feed come from.** `ids` are their ids. The lists are those of `Answered`: `ws₀` were hydrated, `ws` passed the 22 filters, `order` is the order of the selection, `hs` were
selected, and `R.result` is the response of Phoenix. -/
structure Ordinary (fm : Bridge.FloatModel F) (R : Rules F) (ws₀ ws order : List (Whole F)) (hs : List (Late F)) (ids : List Nat) : Prop where
  /-- **No id is there twice.** -/
  distinct : ids.Nodup
  /-- **Each is the id of a post in the response of Phoenix**, which passed the late filters, had one of the first 50 places and is one that the hydrators left. -/
  source : ∀ i ∈ ids, ∃ p ∈ R.result fm hs, p.id = i ∧ R.own p = true ∧ (∃ u ∈ order.take 50, u.id = i) ∧ ∃ w₀ ∈ ws₀, w₀.id = i
  /-- **No refill.** For You has no more ordinary posts than Phoenix answered. What had a place after the 50th, or was removed by one of the 22 filters with all its copies, does not come back. -/
  fewer : ids.length ≤ (R.result fm hs).length
  after_fifty : ∀ i w, 50 ≤ i → order[i]? = some w → w.id ∉ ids
  filtered : ∀ i, i ∉ ws.map Whole.id → i ∉ ids

theorem ordinary {fm : Bridge.FloatModel F} {R : Rules F} {carousel : Whole F → F} {ws₀ ws final order : List (Whole F)} {hs : List (Late F)} (A : Answered fm R carousel ws₀ ws final order hs)
    {ids : List Nat} (few : ids.length ≤ (R.result fm hs).length) (count : ∀ i, ids.count i ≤ ((R.result fm hs).map LateSelectionProof.Late.id).count i) : Ordinary fm R ws₀ ws order hs ids := by
  have inside : ∀ i ∈ ids, i ∈ (R.result fm hs).map LateSelectionProof.Late.id := fun i m => List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr m) (count i))
  refine ⟨nodup_count fun i => Nat.le_trans (count i) (count_one A.ids i), fun i m => ?_, few, fun i w late place m => ?_, fun i out m => A.filtered.1 i out (inside i m)⟩
  · obtain ⟨p, mp, e⟩ := List.mem_map.mp (inside i m)
    obtain ⟨own, u, mu, eu, w, mw, ew, w₀, m₀, e₀⟩ := A.source p mp
    have a : u.id = p.id := congrArg LateSelectionProof.Brief.id eu
    have b : u.id = w.id := congrArg ColdProof.Post.tweet_id ew
    have c : w.id = w₀.id := congrArg (fun a : AttachProof.Post F => a.id) e₀
    exact ⟨p, mp, e, own, ⟨u, mu, a.trans e⟩, w₀, m₀, c.symm.trans (b.symm.trans (a.trans e))⟩
  · exact (A.after_fifty i w late place).1 (inside _ m)
end

/-! ## One request -/

section
variable {F A : Type}

abbrev FullToLive (F A : Type) := Stands (AttachProof.Query F) (Val F) (ServerProof.Query (Held A)) (Held A)

/-- **`c` stands behind the Phoenix that `s` asks with `q` after `h`.**

`parts` is about single calls of components, and `S` says what stands for what. The one thing that `S` has to say about ids is `ids`: at the end of the late filters, two things that stand for each other have one
`tweet_id`, read as a `u64` on one side and from `Entry.Candidate` on the other. That no id is there twice is not in it. -/
structure Behind (U : Rest A) (s : Live (Held A)) (h : ServerProof.History (Held A) Built) (q : ServerProof.Query (Held A)) (c : Full F) (S : FullToLive F A) : Prop where
  sound : c.Sound
  parts : Matches S phoenix (s.inner h).on c.parts (s.innerRun h).leaves c.G (s.innerRun h).fetches c.crew
    (phoenix.crew (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped)
  start : S.start c.q₀ q
  moment : S.moments.same c.h₀ []
  ids : ∀ as' as, S.late [] as' as → as'.map tweetOf = as.map fun x => some (U.reads.candidate x).tweetId

/-- The selected posts in the value of a response. -/
def selectedIn {Q C : Type} : StageProof.Val Q C Built → List C
  | .struct _ [(_, _), (_, _), (_, .cands cs), (_, _)] => cs
  | _ => []

/-- **The run of the texts behind the run that the server made.** It came back, and it selected the same ids in the same order. -/
theorem behind_run {U : Rest A} {s : Live (Held A)} (d : (liveLinked U s).Sound) {h : ServerProof.History (Held A) Built} {q : ServerProof.Query (Held A)} {c : Full F} {S : FullToLive F A}
    (B : Behind U s h q c S) {t : StageProof.Trace (ServerProof.Query (Held A)) (Held A) Built} {r : Delivery.Result (ServerProof.Query (Held A)) (Held A)} (did : (liveLinked U s).PhoenixDid h q t r) :
    ∃ r₀ t₀, c.run = .ok (StageProof.ResponseV r₀, []) t₀ ∧ r₀.selected.map tweetOf = r.selected.map fun x => some (U.reads.candidate x).tweetId := by
  have ran := did.1
  unfold PathProof.Live.phoenixText at ran
  obtain ⟨r₀, r₁, t₀, ran₀, e, -, as', as, l, e₀, e₁⟩ := runs (flag' := c.flag) B.parts (d.inner h).filterOn (d.inner h).scorerOn (d.inner h).sourceOn B.sound.sorts (d.innerSorts h) B.start B.moment ran
  have same : r.selected = r₁.selected := congrArg selectedIn e
  refine ⟨r₀, t₀, ran₀, ?_⟩
  rw [e₀, same, e₁, List.map_take, List.map_take, B.ids as' as l]

/-- **What stands behind one feed.** `ids` are the ids of its ordinary posts, and `r₀` and `t₀` are the response and the calls of the run of `c`. `in_request` gives the lists of that run. -/
def Traced (c : Full F) (r₀ : Delivery.Result (AttachProof.Query F) (Val F)) (t₀ : History F) (ids : List Nat) : Prop :=
  ∃ q₂ hydrated kept removed scored sel post gone retrieved filtered,
    Steps c.parts c.on c.G c.query c.part c.q₀ c.h₀ t₀ q₂ hydrated kept removed scored sel post gone ∧
    StageProof.ResponseV (K := Built) r₀ = StageProof.ResponseV { query := q₂, retrieved, filtered, selected := gone.1.take 35, nonSelected := sel.2 ++ gone.1.drop 35 } ∧
    ∀ ws₀ allow rootOnly k l seen carousel s kn sw, c.Arrived q₂ hydrated ws₀ allow rootOnly k l seen carousel s kn sw →
      ∃ ws first second third final order, kept = ws.map Whole.enc ∧ Settled ws₀ ws ∧ Passed c.X q₂ k l s sw ws first second third final ∧ Selected c.X (wanted q₂ k l seen) final order ∧
        ∀ hs noVideos tune cell pick R, c.After q₂ (wanted q₂ k l seen) post hs noVideos tune cell pick R →
          Answered c.X.fm R carousel ws₀ ws final order hs ∧ Ordinary c.X.fm R ws₀ ws order hs ids

/-- **`in_request` on the run behind a feed.** -/
theorem traced {c : Full F} (o : c.Sound) {r₀ : Delivery.Result (AttachProof.Query F) (Val F)} {t₀ : History F} (ran : c.run = .ok (StageProof.ResponseV r₀, []) t₀) {ids sel₀ : List Nat}
    (same : r₀.selected.map tweetOf = sel₀.map some) (few : ids.length ≤ sel₀.length) (count : ∀ i, ids.count i ≤ sel₀.count i) : Traced c r₀ t₀ ids := by
  obtain ⟨q₂, hydrated, kept, removed, scored, sel, post, gone, retrieved, filtered, steps, e, all⟩ := PhoenixSelectionProof.in_request o.on o.selects o.sorts o.texts ran
  refine ⟨q₂, hydrated, kept, removed, scored, sel, post, gone, retrieved, filtered, steps, e, ?_⟩
  intro ws₀ allow rootOnly k l seen carousel s kn sw a
  obtain ⟨ws, first, second, third, final, order, left, settled, pass, -, chose, -, more⟩ :=
    all ws₀ allow rootOnly k l seen carousel s kn sw a.read a.typed a.replies a.fits a.setting a.ranking a.new
  refine ⟨ws, first, second, third, final, order, left, settled, pass, chose, ?_⟩
  intro hs noVideos tune cell pick R b
  obtain ⟨answered, -, response⟩ := more hs noVideos tune cell pick R b.read b.asks b.picks b.rule
  have shown : r₀.selected = (R.result c.X.fm hs).map LateSelectionProof.Late.enc := congrArg selectedIn response
  have ids₀ : sel₀ = (R.result c.X.fm hs).map LateSelectionProof.Late.id := by
    have x : ((R.result c.X.fm hs).map LateSelectionProof.Late.id).map some = sel₀.map some := by
      rw [← same, shown, List.map_map, List.map_map]
      exact List.map_congr_left fun p _ => (tweet_late p).symm
    exact ((List.map_inj_right (f := some) fun _ _ e => Option.some.inj e).mp x).symm
  refine ⟨answered, ordinary answered ?_ ?_⟩
  · rw [ids₀, List.length_map] at few
    exact few
  · intro i
    rw [← ids₀]
    exact count i

open OuterComposition in
/-- **Where the ordinary posts of the feed `f` are from**, with the texts of `c` behind the Phoenix of this request.

For You answered `r` with the calls `u`. In these calls its sources were joined, and `rs` are their answers. The first answer is the whole response `r'` of a run of Phoenix, which did `t`. Behind that run
the texts of `c` did `t₀` and answered `r₀`, with the same ids in the same order. `Traced` says of the posts of this last run which of them are in `f`. -/
def Origin (U : Rest A) (s : Live (Held A)) (c : ServerProof.History (Held A) Built → ServerProof.Query (Held A) → Full F) (h : ServerProof.History (Held A) Built) (q : ServerProof.Query (Held A))
    (f : ServerProof.Feed (Held A)) : Prop :=
  ∃ u r rs v t r', let h' := Site.asked (h ++ v) r.query
    (liveLinked U s).ForYouDid h q u r ∧ (liveLinked U s).PhoenixDid h' r.query t r' ∧
    rs[0]? = some (some ((liveLinked U s).items ((liveLinked U s).cells h' r.query t) (WiringProof.returned r'))) ∧
    WiringProof.Within [] u (((liveLinked U s).outerRun h).fetches.join ((asked (liveLinked U s) h r.query).map (StageProof.sourceCall r.query))) rs ∧
    ∃ r₀ t₀, (c h' r.query).run = .ok (StageProof.ResponseV r₀, []) t₀ ∧ r₀.selected.map tweetOf = r'.selected.map (fun x => some (U.reads.candidate x).tweetId) ∧
      Traced (c h' r.query) r₀ t₀ (tweets f.items)

open OuterComposition in
/-- **From the posts that Phoenix hydrated to the ordinary posts of one feed.** `S` is what `OuterComposition.request_to_response` says of a feed, and names the run of Phoenix whose response the join of this
request got. `c` and `T` may be others for each moment and query, and `B` is asked only where the Phoenix of the server came back. -/
theorem feed_traced {D : OuterSource.Reads (Held A)} {U : Rest A} {K : ServerProof.History (Held A) Built → Knobs A} {W : World D} {s : Live (Held A)} (d : (liveLinked U s).Sound)
    {c : ServerProof.History (Held A) Built → ServerProof.Query (Held A) → Full F} {T : ServerProof.History (Held A) Built → ServerProof.Query (Held A) → FullToLive F A}
    (B : ∀ h q t r, (liveLinked U s).PhoenixDid h q t r → Behind U s h q (c h q) (T h q))
    {h : ServerProof.History (Held A) Built} {q : ServerProof.Query (Held A)} {f : ServerProof.Feed (Held A)} (S : Served U K W s h q f) : tweets f.items = [] ∨ Origin U s c h q f := by
  rcases S.posts.2 with none_ | ⟨u, r, rs, v, t, r', did, joined, inner, -, gave, short, -, -, count⟩
  · exact .inl none_
  have b := B _ _ _ _ inner
  obtain ⟨r₀, t₀, ran, same⟩ := behind_run d b inner
  refine .inr ⟨u, r, rs, v, t, r', did, inner, gave, joined, r₀, t₀, ran, same, ?_⟩
  refine traced b.sound ran (sel₀ := r'.selected.map fun x => (U.reads.candidate x).tweetId) ?_ ?_ count
  · rw [List.map_map]
    exact same
  · rw [List.length_map]
    exact short
end
end PhoenixToFeedProof
