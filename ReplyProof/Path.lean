import ReplyProof.Reader
import ForYouPath

/-!
What the source wrote is what the hydrator reads, in the pipeline of the published constructor.

`Pair.told` is about any run of the stages with the two components in it. `Pair.phoenix_told` is about Phoenix as
`PathProof.Live` has it, and so about the feed of `ForYouPath.shared_path`.
-/
namespace ReplyProof
open StageProof (Trace Leaves Fetches sourceCall)
open WiringProof
open HydrationProof (QueryComp Sched)
open HydrationProof.Published (followingRepliedUsersUpdate updates merges applies otherApplies coreDataMerge)
open Hydration (spares)
open HydrationProof.Fields (updateWrites applyWrites)
variable {Q C : Type}

/-- **Where the two are in a constructor.** `ThunderSource` is the first source and there is one of each. -/
structure Places (w : Wiring) where
  thunder : Built
  sources : List Built
  sources_eq : w.sources = thunder :: sources
  thunder_is : thunder.type = "ThunderSource"
  no_other : ∀ k ∈ sources, k.type ≠ "ThunderSource"
  before : List Built
  reader : Built
  after : List Built
  post_eq : w.post = before ++ reader :: after
  reader_is : reader.type = "FollowingRepliedUsersHydrator"
  others : ∀ k ∈ before ++ after, k.type ≠ "FollowingRepliedUsersHydrator"

/-- Phoenix, from its text. -/
def phoenixPlaces : Places phoenix where
  thunder := phoenix.sources.head (by decide +kernel)
  sources := phoenix.sources.tail
  sources_eq := by decide +kernel
  thunder_is := by decide +kernel
  no_other := by decide +kernel
  before := phoenix.post.take 3
  reader := phoenix.post[3]'(by decide +kernel)
  after := phoenix.post.drop 4
  post_eq := by decide +kernel
  reader_is := by decide +kernel
  others := by decide +kernel

/-- **No other pipeline of the release has either of them.** -/
theorem only_phoenix : ∀ w ∈ [forYou, rankedFollowing, following, reverseChron, phoenixScores],
    (∀ k ∈ w.sources, k.type ≠ "ThunderSource") ∧ ∀ k ∈ w.query ++ w.dependent ++ w.hydrators ++ w.post ++ w.spawned.getD [], k.type ≠ "FollowingRepliedUsersHydrator" := by
  decide +kernel

/-- **No other published hydrator writes the field**, and after the selection none writes a field that this one reads. These
are the texts behind `Joined.others`. The merge that writes `author_id` and `in_reply_to_tweet_id` is that of the core data
hydrator, which is not among the late ones. -/
theorem one_writer :
    (updates ++ merges).filter (fun f => !spares ["following_replied_user_ids"] (updateWrites f)) = [followingRepliedUsersUpdate] ∧
    (applies ++ otherApplies).all (fun f => spares ["following_replied_user_ids"] (applyWrites f)) = true ∧
    (updates ++ merges).filter (fun f => !spares ["tweet_id", "author_id", "in_reply_to_tweet_id"] (updateWrites f)) = [coreDataMerge] ∧
    ∀ k ∈ phoenix.post, k.type ≠ "CoreDataCandidateHydrator" := by
  decide +kernel

namespace Pair
variable (P : Pair Q C)

/-- **What is assumed.** `L`, `F` and `part` are the components of a pipeline. The two components of this file run their
texts. The others may do anything that does not touch them. -/
structure Joined (w : Wiring) (on : Built → Q → Bool) (L : Leaves Q C Built) (F : Fetches Q C Built)
    (part : Trace Q C Built → Built → Hydration.Part Q C) : Prop where
  faithful : P.Faithful
  still : Still L F
  /-- `ThunderSource` is on when its text says so. -/
  thunder : ∀ k q, k.type = "ThunderSource" → run {} Activation.Src.ThunderSource [ReplyProof.thunder P.capi, (P.asked q).val] none = .gave (.bool (on k q)) none
  asks : P.Asks F
  reader : ∀ past k, k.type = "FollowingRepliedUsersHydrator" → part past k = .one (P.reader past)
  /-- Another late hydrator does not write the faces, nor what the reader reads. See `one_writer`. -/
  others : ∀ past, ∀ k ∈ w.post, k.type ≠ "FollowingRepliedUsersHydrator" → ∀ q cs o,
    (((part past k).comp.apply q cs o).map fun c => (P.shown c, P.seen c)) = cs.map fun c => (P.shown c, P.seen c)
  /-- A filter after the selection keeps some of the candidates and makes no new ones. -/
  filters : ∀ k ∈ w.postFilters, ∀ q cs st h r t, L.filterRun k q cs st h = .ok r t → ∀ c ∈ r.1, c ∈ cs

/-- **What happened in the cell and in the response.** -/
structure Told (q : Q) (before ran mid : Trace Q C Built) (rs : List (Option (List C))) (picked selected : List C) (got : Option (List Light)) : Prop where
  /-- With cached posts the source did not run. Else `got` are the posts that Thunder gave it at some moment `past` of the
  join, or none after an error. The first answer of the join is made of the same posts. -/
  source : if (P.asked q).cached then got = none ∧ Quiet ran else
    ∃ past, before <+: past ∧ past <+: before ++ ran ∧ got = P.got past q ∧
      rs.head? = some (got.map (·.map fun p => P.read (candidateV (P.asked q) p)))
  /-- What the hydrator finds. -/
  cell : P.cell [] (cellV (P.start q)) (before ++ ran ++ mid) = cellV (leave (P.start q) got)
  /-- Each post of the response is one that the selector picked, with new faces if the hydrator is on. -/
  posts : ∀ c ∈ selected, ∃ (i : Nat) (c₀ : C), picked[i]? = some c₀ ∧ P.seen c = P.seen c₀ ∧
    some (P.shown c) = if P.reads q then (P.expected ((leave (P.start q) got).getD []) q picked)[i]? else some (P.shown c₀)

variable {P}

theorem kept_from {t : Trace Q C Built} {L : Leaves Q C Built} {q : Q} {st : String} {ks : List Built} {acc g : List C × List C}
    (sub : ∀ k ∈ ks, ∀ q cs st h r t, L.filterRun k q cs st h = .ok r t → ∀ c ∈ r.1, c ∈ cs)
    (x : Within [] t (ks.foldlM (L.filterStep q st) acc) g) : ∀ c ∈ g.1, c ∈ acc.1 := by
  induction ks generalizing acc with
  | nil => rw [List.foldlM_nil] at x; rw [x.pure]; exact fun _ m => m
  | cons k ks ih =>
    rw [List.foldlM_cons] at x
    obtain ⟨b, a, x⟩ := x.bind
    obtain ⟨r, m, y⟩ := a.bind
    obtain ⟨_, _, _, _, m⟩ := m.call.2
    rw [y.pure] at x
    exact fun c h => sub k (by simp) _ _ _ _ _ _ m c (ih (fun k h => sub k (by simp [h])) x c h)

/-- A row of hydrators that keep `f` keeps it. -/
theorem fold_keeps {β : Type} (f : C → β) (hs : List (Delivery.Hydrator Q C)) (keep : ∀ h ∈ hs, ∀ q cs o, (h.apply q cs o).map f = cs.map f)
    (q : Q) (cs acc : List C) : (hs.foldl (fun acc h => h.apply q acc (h.fetch q cs)) acc).map f = acc.map f := by
  induction hs generalizing acc with
  | nil => rfl
  | cons x hs ih => rw [List.foldl_cons, ih (fun h m => keep h (List.mem_cons_of_mem _ m)), keep x (List.mem_cons_self ..)]

theorem fold_length (hs : List (Delivery.Hydrator Q C)) (q : Q) (cs acc : List C) :
    (hs.foldl (fun acc h => h.apply q acc (h.fetch q cs)) acc).length = acc.length := by
  induction hs generalizing acc with
  | nil => rfl
  | cons x hs ih => rw [List.foldl_cons, ih, x.len]

variable {w : Wiring} {on : Built → Q → Bool} {L : Leaves Q C Built} {F : Fetches Q C Built}
  {query : Trace Q C Built → Built → QueryComp Q} {part : Trace Q C Built → Built → Hydration.Part Q C}

/-- The late hydrators: what they did to the faces, and that they left alone what the reader reads. -/
theorem late (J : P.Joined w on L F part) (pl : Places w) (o : Conditioned on L F query part) {past : Trace Q C Built} {q : Q} {c : Option (List Reply)}
    (e : P.cell [] (cellV (P.start q)) past = cellV c) (u : ∀ r ∈ c.getD [], IsU64 r.author) (cs : List C) :
    let made := Delivery.runHydrators ((w.post.filter (on · q)).map fun k => (part past k).comp.toDelivery) q cs
    made.map P.shown = (if P.reads q then P.expected (c.getD []) q cs else cs.map P.shown) ∧ made.map P.seen = cs.map P.seen := by
  intro made
  have en : on pl.reader q = P.reads q := by
    rw [← P.reader_on past q, ← o.partOn past pl.reader, J.reader past _ pl.reader_is]; rfl
  have other : ∀ l : List Built, (∀ k ∈ l, k ∈ pl.before ++ pl.after) → ∀ h ∈ (l.filter (on · q)).map (fun k => (part past k).comp.toDelivery), ∀ q cs o,
      (h.apply q cs o).map (fun c => (P.shown c, P.seen c)) = cs.map fun c => (P.shown c, P.seen c) := by
    intro l sub h m q' cs' o'
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
    have mk := sub k (List.mem_filter.mp mk).1
    have mp : k ∈ w.post := by rw [pl.post_eq]; rcases List.mem_append.mp mk with m | m <;> simp [m]
    cases o' with
    | none => rfl
    | some o' => exact J.others past k mp (pl.others k mk) q' cs' o'
  have both : ∀ {xs ys : List C}, (xs.map fun c => (P.shown c, P.seen c)) = ys.map (fun c => (P.shown c, P.seen c)) →
      xs.map P.shown = ys.map P.shown ∧ xs.map P.seen = ys.map P.seen := fun h =>
    by
    have a := congrArg (List.map Prod.fst) h
    have b := congrArg (List.map Prod.snd) h
    rw [List.map_map, List.map_map] at a b
    exact ⟨a, b⟩
  have all : (((w.post.filter (on · q)).map fun k => (part past k).comp.toDelivery).filter (·.enable q)) =
      (w.post.filter (on · q)).map fun k => (part past k).comp.toDelivery := by
    refine List.filter_eq_self.mpr fun h m => ?_
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
    exact (congrFun (o.partOn past k) q).trans (List.mem_filter.mp mk).2
  simp only [made, Delivery.runHydrators, all]
  rw [pl.post_eq, List.filter_append, List.filter_cons, List.map_append, List.foldl_append, en]
  have first := both (fold_keeps _ _ (other pl.before fun k m => by simp [m]) q cs cs)
  have len := fold_length ((pl.before.filter (on · q)).map fun k => (part past k).comp.toDelivery) q cs cs
  have last := fun acc => both (fold_keeps _ _ (other pl.after fun k m => by simp [m]) q cs acc)
  cases P.reads q with
  | false => exact ⟨(last _).1.trans first.1, (last _).2.trans first.2⟩
  | true =>
    simp only [ite_true, List.map_cons, List.foldl_cons]
    rw [J.reader past _ pl.reader_is]
    have r := reader_applies J.faithful e cs _ u len
    exact ⟨(last _).1.trans r.1, ((last _).2.trans r.2).trans first.2⟩

/-- **The hydrator reads what the source wrote.** For every request that ended, with any clients, any other components and
any parameters. -/
theorem told (J : P.Joined w on L F part) (pl : Places w) (o : Conditioned on L F query part) {sched : Trace Q C Built → Sched Q C}
    {dropped : Trace Q C Built → Bool} {q : Q} {t before ran mid : Trace Q C Built} {rs : List (Option (List C))} {picked : List C}
    {r : Delivery.Result Q C} (T : Timeline on w L F query part sched dropped q t before ran mid rs picked r) :
    ∃ got, P.Told r.query before ran mid rs picked r.selected got := by
  obtain ⟨q₁, lost, m, hydrated, f, scored, rest, post, g, -, -, qb, join, qm, -, -, -, -, -, -, late_, filtered, sel⟩ := T
  have en : on pl.thunder r.query = !(P.asked r.query).cached := by
    have e := J.thunder pl.thunder r.query pl.thunder_is
    rw [thunder_gate] at e
    injection e with e _
    injection e with e
    exact e.symm
  rw [pl.sources_eq, List.filter_cons, en] at join
  have others : ∀ k ∈ pl.sources.filter (on · r.query), k.type ≠ "ThunderSource" := fun k m => pl.no_other k (List.mem_filter.mp m).1
  -- the write
  obtain ⟨got, src, cell⟩ : ∃ got, (if (P.asked r.query).cached then got = none ∧ Quiet ran else
      ∃ past, before <+: past ∧ past <+: before ++ ran ∧ got = P.got past r.query ∧
        rs.head? = some (got.map (·.map fun p => P.read (candidateV (P.asked r.query) p)))) ∧
      P.cell before (cellV (P.start r.query)) ran = cellV (leave (P.start r.query) got) := by
    cases c : (P.asked r.query).cached with
    | true =>
      rw [c] at join
      have quiet := J.asks.quiet _ _ _ _ _ others join
      exact ⟨none, ⟨rfl, quiet⟩, P.cell_quiet quiet _ _⟩
    | false =>
      rw [c] at join
      obtain ⟨past, a, b, x, y⟩ := P.wrote J.asks pl.thunder_is others join (P.start r.query)
      exact ⟨P.got past r.query, ⟨past, a, b, rfl, x⟩, y⟩
  have cell : P.cell [] (cellV (P.start r.query)) (before ++ ran ++ mid) = cellV (leave (P.start r.query) got) := by
    rw [cell_append, cell_append, P.cell_quiet qb, P.cell_quiet qm]
    exact cell
  refine ⟨got, src, cell, fun c m => ?_⟩
  -- the response
  have m : c ∈ post := by
    rw [sel] at m
    exact kept_from (fun k h => J.filters k (List.mem_filter.mp h).1) filtered c (List.mem_of_mem_take m)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨a, b⟩ := late J pl o cell (Pair.leave_are (J.faithful.held _)) picked
  rw [← late_] at a b
  have n : post.length = picked.length := by simpa using congrArg List.length b
  have li : i < picked.length := n ▸ (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨i, picked[i], List.getElem?_eq_getElem li, ?_, ?_⟩
  · have := congrArg (·[i]?) b
    simpa [List.getElem?_map, hi, List.getElem?_eq_getElem li] using this
  · have := congrArg (·[i]?) a
    simp only [List.getElem?_map, hi, Option.map_some] at this
    rw [this]
    split
    · rfl
    · rw [List.getElem?_map, List.getElem?_eq_getElem li]; rfl

/-! ## Phoenix, and so the feed -/

section
open PathProof ServerProof HandlerProof
open ForYou
variable {X : Type}

/-- The two components in the Phoenix of a `Live` server. There is one `Pair` for each history, so Thunder may answer the same
query in another way in the next request. -/
def InPhoenix (P : History X Built → Pair (Query X) X) (s : Live X) : Prop :=
  ∀ h, (P h).Joined phoenix (s.inner h).on (s.innerRun h).leaves (s.innerRun h).fetches (s.innerPart h)

/-- **Phoenix answered `r`, and this is how the cell went.** The calls of the request are `before ++ ran ++ mid ++ ..`. -/
def Followed (P : History X Built → Pair (Query X) X) (s : Live X) (h : History X Built) (q : Query X) (t : Trace (Query X) X Built) (r : Delivery.Result (Query X) X) : Prop :=
  ∃ before ran mid rs picked got,
    Timeline (s.inner h).on phoenix (s.innerRun h).leaves (s.innerRun h).fetches (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched
      (s.innerRun h).dropped q t before ran mid rs picked r ∧
    (P h).Told r.query before ran mid rs picked r.selected got

theorem phoenix_told {s : Live X} (d : s.Sound) {P : History X Built → Pair (Query X) X} (J : InPhoenix P s) {h : History X Built} {q : Query X}
    {t : Trace (Query X) X Built} {r : Delivery.Result (Query X) X} (did : s.PhoenixDid h q t r) : Followed P s h q t r := by
  obtain ⟨before, ran, mid, rs, picked, T⟩ := timeline (J h).still (d.inner h) phoenix _ (d.innerSorts h) did.1
  obtain ⟨got, x⟩ := told (J h) phoenixPlaces (d.inner h) T
  exact ⟨before, ran, mid, rs, picked, got, T, x⟩
end

end Pair
end ReplyProof
