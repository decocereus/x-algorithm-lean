import EarlySelectionProof.Wired
import FiveProof.Results

/-!
From the posts after the hydrators to the selection, in one request.

`FiveProof.in_request` starts after the filters: it takes a list `ws` with `kept = ws.map Whole.enc` as given. Here the list comes from the hydrators, the published filters run
on it, and that premise is a conclusion. So is the claim that no id and no original occurs twice.
-/
namespace EarlySelectionProof
open Bridge SelectorProof
open FiveProof (Whole Outer Components History Later Fits Passed Selected Arrives queryFields wanted whole chosen rivals)
open AttachProof (Dials RankSetting)
open WiringProof (Built Within phoenix)
variable {F : Type}
set_option linter.unusedSimpArgs false

/-! ## The assumptions of the scorers go over to what the filters leave -/

/-- **What the filters do to a list of posts.** `ws` are some of the posts `ws₀`, in the same order and equal in every field except `retrieval_sources`. No id and no original
occurs twice in it. -/
structure Settled (ws₀ ws : List (Whole F)) : Prop where
  came : (ws.map unsourced).Sublist (ws₀.map unsourced)
  ids : (ws.map Whole.id).Nodup
  originals : (ws.map Whole.original).Nodup

theorem Settled.fewer {ws₀ ws : List (Whole F)} (h : Settled ws₀ ws) : ws.length ≤ ws₀.length := by simpa using List.Sublist.length_le h.came
/-- Each post is one of the input, up to its sources. -/
theorem Settled.source {ws₀ ws : List (Whole F)} (h : Settled ws₀ ws) {w : Whole F} (m : w ∈ ws) : ∃ w₀ ∈ ws₀, unsourced w = unsourced w₀ ∧ w.post = w₀.post := by
  obtain ⟨w₀, m₀, e⟩ := List.mem_map.mp (List.Sublist.subset h.came (List.mem_map_of_mem m))
  exact ⟨w₀, m₀, e.symm, (congrArg Whole.post e).symm⟩

section
variable {X : Outer F} {q : AttachProof.Query F} {k : Dials F} {l : Later F} {ids : List Nat} {carousel : Whole F → F} {s : ColdProof.Switches F} {kn : OutcomeProof.Knobs F}

theorem fits_fewer {n m : Nat} (S : Fits X q k l ids carousel n) (h : m ≤ n) : Fits X q k l ids carousel m :=
  ⟨S.reads, S.later, S.seen, S.float, S.total, S.stable, S.unstable, S.nth, S.blank, Nat.lt_of_le_of_lt h S.fuel, Nat.lt_of_le_of_lt h S.size, S.count, S.carousel⟩

theorem ranks_settled {ws₀ ws : List (Whole F)} (h : Settled ws₀ ws) (R : RankSetting X.A q (ws₀.map Whole.full) s kn) : RankSetting X.A q (ws.map Whole.full) s kn := by
  refine ⟨R.laws, R.cold, R.knobs, ?_⟩
  intro c m f e
  obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m
  obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mp
  obtain ⟨w₀, m₀, -, same⟩ := h.source mw
  have e : w.post.post.author_followers_count = some f := e
  rw [same] at e
  exact R.counts w₀.full.post (List.mem_map_of_mem (List.mem_map_of_mem m₀)) f e
end

/-- **The rivals for the 50 places have different ids and different originals**, if the posts before the scorers have. -/
theorem order_distinct {X : Outer F} {q : AttachProof.Query F} {k : Dials F} {l : Later F} {s : ColdProof.Switches F} {sw : Bool} {ws : List (Whole F)}
    {first second : List (AttachProof.Post F)} {third final order : List (Whole F)} {r : TopKProof.Request F} (P : Passed X q k l s sw ws first second third final)
    (o : Selected X r final order) (i : (ws.map Whole.id).Nodup) (g : (ws.map Whole.original).Nodup) :
    (final.map Whole.id).Nodup ∧ (final.map Whole.original).Nodup ∧ (order.map Whole.id).Nodup ∧ (order.map Whole.original).Nodup := by
  have fi : (final.map Whole.id).Nodup := by rw [P.posts_stay.2.1]; exact i
  have fg : (final.map Whole.original).Nodup := by rw [P.posts_stay.2.2.1]; exact g
  have sub : (rivals whole r final).Sublist final := List.filter_sublist
  exact ⟨fi, fg, (List.Perm.nodup_iff (o.rivals.map Whole.id)).mpr (List.Nodup.sublist (List.Sublist.map Whole.id sub) fi),
    (List.Perm.nodup_iff (o.rivals.map Whole.original)).mpr (List.Nodup.sublist (List.Sublist.map Whole.original sub) fg)⟩

/-! ## The request -/

/-- **Where the query `q₂` and the posts `hydrated` come from**: the first part of `FiveProof.Arrives`. The query hydrators that are on made `q₂` of `q₀`, in two rounds. The
sources that are on gave `rs`, and the hydrators made `hydrated` of that. `lost` are cancelled hydrator tasks. -/
def Hydrated (on : Built → AttachProof.Query F → Bool) (G : StageProof.Fetches (AttachProof.Query F) (Val F) Built)
    (query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)) (part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F))
    (q₀ : AttachProof.Query F) (h t : History F) (q₂ : AttachProof.Query F) (hydrated : List (Val F)) : Prop :=
  ∃ q₁ rs,
    (∃ m, m <+: t ∧ q₁ = Delivery.hydrateQuery ((phoenix.query.filter (on · q₀)).map fun k => (query (h ++ m) k).toDelivery) q₀) ∧
    (∃ m, m <+: t ∧ q₂ = Delivery.hydrateQuery ((phoenix.dependent.filter (on · q₁)).map fun k => (query (h ++ m) k).toDelivery) q₁) ∧
    Within h t (G.join ((phoenix.sources.filter (on · q₂)).map (StageProof.sourceCall q₂))) rs ∧
    (∃ m lost, m <+: t ∧ hydrated = Delivery.runHydrators (RunnerProof.disable lost (phoenix.hydrators.map fun k => (part (h ++ m) k).comp.toDelivery)) q₂ (rs.flatMap (·.getD [])))

/-- **The published filters, then the scorers and the selection, in one finished run of the parsed `execute_stages`.**

`earlyLeaves` answers for the three filters that decide about copies and out-of-network posts, and `Outer.live` for the five scorers and the selector, each with its parsed text.
The other 19 filters are arbitrary, except that they only leave posts out (`Thins`).

`hydrated` is what the hydrators left. If these are well-formed posts `ws₀`, then the filters left posts `ws` that are `Settled`, and the scorers started from the values of these
very posts. No premise is about `kept`, about `ws`, or about copies in `ws₀`. -/
theorem in_request {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {wrap : Built → History F → Wrap} {L : Components F}
    {on : Built → AttachProof.Query F → Bool} {G : StageProof.Fetches (AttachProof.Query F) (Val F) Built}
    {query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)} {part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F)}
    {sched : History F → HydrationProof.Sched (AttachProof.Query F) (Val F)} {dropped : History F → Bool} {flag : String → AttachProof.Query F → Bool}
    {q₀ : AttachProof.Query F} {h t : History F} {v : StageProof.Val (AttachProof.Query F) (Val F) Built} {outs : List (StageProof.Val (AttachProof.Query F) (Val F) Built)}
    (o : WiringProof.Conditioned on (X.live b past (earlyLeaves X.fm wrap L)) G query part) (thin : Thins X.fm L) (selects : ∀ q, on phoenix.selector q = true)
    (sorts : (phoenix.crew query part sched dropped).Sorts)
    (done : StageProof.run (RunnerProof.composed (phoenix.leaves flag (X.live b past (earlyLeaves X.fm wrap L))) (phoenix.fetches G) (phoenix.crew query part sched dropped))
      StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t) :
    ∃ q₂ hydrated kept removed scored sel, Hydrated on G query part q₀ h t q₂ hydrated ∧
      Within h t ((phoenix.filters.filter (on · q₂)).foldlM ((X.live b past (earlyLeaves X.fm wrap L)).filterStep q₂ filterStage) (hydrated, [])) (kept, removed) ∧
      Within h t ((phoenix.scorers.filter (on · q₂)).foldlM ((X.live b past (earlyLeaves X.fm wrap L)).scoreStep q₂) kept) scored ∧
      Within h t ((X.live b past (earlyLeaves X.fm wrap L)).selectorRun phoenix.selector q₂ scored) sel ∧
      (∀ (ws₀ : List (Whole F)) (allow rootOnly : Bool), hydrated = ws₀.map Whole.enc → (∀ w ∈ ws₀, Typed w) → Replies q₂.req.base.params allow rootOnly →
        ∃ ws : List (Whole F), kept = ws.map Whole.enc ∧ Settled ws₀ ws ∧
          ∀ k l ids carousel s kn sw, Fits X q₂ k l ids carousel ws₀.length → RankSetting X.A q₂ (ws₀.map Whole.full) s kn →
            assoc "EnableRanking" q₂.req.base.params = some (.bool sw) → (∀ w ∈ ws₀, w.post.marks.attached = none) →
            ∃ first second third final order, Passed X q₂ k l s sw ws first second third final ∧ scored = final.map Whole.enc ∧ Selected X (wanted q₂ k l ids) final order ∧
              (let r := chosen whole (wanted q₂ k l ids) X.fm carousel order final
               sel = (r.1.map Whole.enc, r.2.map Whole.enc)) ∧
              (final.map Whole.id).Nodup ∧ (final.map Whole.original).Nodup ∧ (order.map Whole.id).Nodup ∧ (order.map Whole.original).Nodup) ∧
      ∃ m post g filtered retrieved, m <+: t ∧
        post = Delivery.runHydrators ((phoenix.post.filter (on · q₂)).map fun k => (part (h ++ m) k).comp.toDelivery) q₂ sel.1 ∧
        Within h t ((phoenix.postFilters.filter (on · q₂)).foldlM ((X.live b past (earlyLeaves X.fm wrap L)).filterStep q₂ "PipelineStage::PostSelectionFilter") (post, [])) g ∧
        v = StageProof.ResponseV { query := q₂, retrieved, filtered, selected := g.1.take 35, nonSelected := sel.2 ++ g.1.drop 35 } := by
  obtain ⟨q₂, kept, scored, sel, ⟨q₁, rs, hydrated, removed, a1, a2, a3, a4, filters⟩, loop, select, inner, after⟩ := FiveProof.in_request o selects sorts done
  refine ⟨q₂, hydrated, kept, removed, scored, sel, ⟨q₁, rs, a1, a2, a3, a4⟩, filters, loop, select, ?_, after⟩
  intro ws₀ allow rootOnly posts typed sw
  obtain ⟨es, rfl⟩ := typed_list ws₀ typed
  rw [posts, ← early_encs] at filters
  obtain ⟨ds, e, c, i, g⟩ := runner_early o.filterOn thin sw es filters
  have e : kept = (ds.map Early.whole).map Whole.enc := Eq.trans (show kept = ds.map Early.enc from e) (early_encs ds)
  have settled : Settled (es.map Early.whole) (ds.map Early.whole) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map, List.map_map]; exact c
    · rw [List.map_map]; exact i
    · rw [List.map_map]; exact g
  refine ⟨ds.map Early.whole, e, settled, ?_⟩
  intro k l ids carousel s kn on_ S R ranking new
  obtain ⟨first, second, third, final, order, P, e1, sel_, e2⟩ := inner (ds.map Early.whole) k l ids carousel s kn on_ e (fits_fewer S settled.fewer) (ranks_settled settled R) ranking
    (by
      intro w m
      obtain ⟨w₀, m₀, -, same⟩ := settled.source m
      rw [same]; exact new w₀ m₀)
  exact ⟨first, second, third, final, order, P, e1, sel_, e2, order_distinct P sel_ settled.ids settled.originals⟩

/-- The id of the original, read from the value of a post. -/
def originalIn (v : Val F) : Nat := match fieldV "tweet_id" v, fieldV "retweeted_tweet_id" v with
  | some (.int _ a), some .none => a.toNat
  | some (.int _ _), some (.some (.int _ b)) => b.toNat
  | _, _ => 0
theorem originalIn_enc (w : Whole F) : originalIn w.enc = w.original := by
  have a : fieldV "tweet_id" w.enc = some (u64 w.post.post.tweet_id) := (whole (F := F)).id_ w
  have b : fieldV "retweeted_tweet_id" w.enc = some (optV u64 w.post.post.retweeted_tweet_id) := (whole (F := F)).repost_ w
  show originalIn w.enc = w.post.post.retweeted_tweet_id.getD w.post.post.tweet_id
  unfold originalIn
  rw [a, b]
  cases w.post.post.retweeted_tweet_id <;> simp [optV, u64]

/-- **A list with two posts of one original is never what the scorers get.** So 51 posts of which two repost one post cannot all have come through the published filters. -/
theorem never_scored {ws₀ ws pool : List (Whole F)} (h : Settled ws₀ ws) (twice : ¬(pool.map Whole.original).Nodup) : pool.map Whole.enc ≠ ws.map Whole.enc := by
  intro e
  refine twice ?_
  have e := congrArg (List.map originalIn) e
  have f : ∀ xs : List (Whole F), (xs.map Whole.enc).map originalIn = xs.map Whole.original := by
    intro xs; rw [List.map_map]; exact List.map_congr_left fun w _ => originalIn_enc w
  rw [f, f] at e
  rw [e]
  exact h.originals
end EarlySelectionProof
