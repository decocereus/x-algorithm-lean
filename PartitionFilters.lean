import EarlySelection
import PartitionFilterProof.Examples
import PartitionFilterProof.Met
import PartitionFilterProof.Partition

/-!
# The other 19 filters before the scorers only leave posts out

`EarlySelection.request_to_scorers` follows the posts from the hydrators to the scorers. It runs three of the 22 filters from their texts and assumes of the other 19 that what one keeps
is a sublist of what it got (`Thins`). Here that is a theorem about the 19 published texts, and the request is stated again without the assumption.

* `texts_are_listed`: the reader takes the whole `impl Filter` block of each filter. Their names are those of the parsed constructor, in its order, without the three.
* `kept_is_a_sublist`: **for every such filter, all posts and all answers of the world, `kept` has some of the posts, in the same order and unchanged**, if the call comes back.
* `partition_is_a_cut`: `FilterResult::partition`, from its own parsed text.
* `Follows.thins`, `thins`: the assumption of `EarlySelection`, derived.
* `request_to_scorers`: **from the hydrated posts to the scorers, with all 22 filters answered by their texts.**
* `partitions_can_reorder`, `strange_texts_are_refused`, `names_are_not_enough`: a filter made of partitions need not keep a sublist, and the reader and the analysis notice it.
* `removed_can_be_out_of_order`: the reading gives no such thing for `removed`. This is an abstract run with made-up answers, and not a request.

What is read and what is not. The reader keeps the statements that touch posts and the branches between them. Conditions, the question of each partition, and all other statements
are kept as tokens and get arbitrary answers. So nothing here says **which** posts a filter keeps, and nothing about remote calls, clocks or features. The tokens are searched for the
variables that hold posts, and a text in which they do anything unknown is refused.

What is trusted. `Meaning.lean` gives the statements their meaning by hand. It relies on Rust's rules for owned vectors and shared borrows in safe code, as its head explains. That
these names mean `FilterResult`, `Vec` and `tokio` is checked by hand. `checks/PartitionFilters.py` compares the texts with upstream, edits them, and compares this reading with
compiled Rust on samples. That is not a proof about Rust. `notes/PartitionFilters.md` has the limits.
-/
namespace PartitionFilters
open PartitionFilterProof (World Read Worlds Follows partitionLeaves readAll readOf readImpl three cut steady row halves listed_thin thin_result keeps_sublist partition_text read_count read_names runs_true leaves_thin)
open EarlySelectionProof
open Bridge SelectorProof
open FiveProof (Whole Outer Components History Fits Passed Selected wanted whole chosen)
open AttachProof (RankSetting)
open WiringProof (Built Within phoenix)
variable {F : Type}

/-! ## 1. The texts -/

/-- **The 19 texts are the filters of the constructor**, without the three of `EarlySelection`. Both lists are read from texts by the kernel. -/
theorem texts_are_listed : PartitionFilterProof.Src.published.length = 19 ∧ readAll.length = 19 ∧
    readAll.map (·.name) = (phoenix.filters.map (·.type)).filter (fun t => decide (t ∉ three)) := ⟨read_count.1, read_count.2, read_names⟩

/-- **What each of them keeps is a sublist of what it got.** `C` is any type of posts. `w` answers each condition, each question of a partition and whether a statement panics or never comes
back. The answers can differ from place to place and from post to post. A call gives such a result, panics or never comes back. -/
theorem kept_is_a_sublist (k : Built) (listed : k ∈ phoenix.filters) (other : k.type ∉ three) : ∃ r, readOf k.type = some r ∧ r.name = k.type ∧ ∀ (C : Type) (w : World C) (cs : List C),
    (∃ out, (r.exec w cs).lists = some out ∧ out.1.Sublist cs) ∨ r.exec w cs = .panic ∨ r.exec w cs = .never := by
  obtain ⟨r, e, n, t⟩ := listed_thin k listed other
  exact ⟨r, e, n, fun _ w cs => thin_result t w cs⟩

/-- **The analysis is right for any text that it accepts**, not only for the published ones. -/
theorem accepted_texts_thin {C : Type} {r : Read} (accepted : r.thin = true) (w : World C) {cs : List C} {out : List C × List C} (done : (r.exec w cs).lists = some out) :
    out.1.Sublist cs := keeps_sublist accepted w done

/-- **`FilterResult::partition` splits its posts in order.** The interpreter of `Bridge` runs its parsed text with any closure `f`. If `f` answers for each post, the result is a `cut`, which is
what `Meaning.lean` says about a partition. `f` may change what it captured. -/
theorem partition_is_a_cut (fm : FloatModel F) (xs : List (Val F)) (f : Fun F) (b : Bool) (s s' : Env F) (ks rs : List (Val F)) (values : ∀ v ∈ xs, isRef v = false)
    (answers : splitF f xs s = .ok (ks, rs) s') : ∃ d : Nat → Val F → Bool, partitionFn fm [.val (.list xs), .fn b f] s =
      .ok (.struct "FilterResult" [("kept", .list (cut d 0 xs).1), ("removed", .list (cut d 0 xs).2)]) s' := partition_text fm xs f b s s' ks rs values answers

/-! ## 2. What is refused -/

/-- **Partitions alone do not make a sublist.** This text puts the removed posts back behind the kept ones. It is read, it turns 1, 2 into 2, 1, and the analysis does not accept it. -/
theorem partitions_can_reorder : PartitionFilterProof.Examples.judged PartitionFilterProof.Examples.putBack = some (false, some ([2, 1], [])) ∧ ¬([2, 1] : List Nat).Sublist [1, 2] :=
  PartitionFilterProof.Examples.put_back
/-- **Texts that do something else with their posts are refused**: another order, a post twice, a write to a field, another function, an unknown branch, a macro. -/
theorem strange_texts_are_refused : PartitionFilterProof.Examples.strange.all PartitionFilterProof.Examples.lexed = true ∧
    PartitionFilterProof.Examples.strange.all (fun s => (PartitionFilterProof.Examples.body s).isNone) = true :=
  PartitionFilterProof.Examples.strange_refused
/-- **An `impl` with its own `run` is refused**, since its `filter` might never be called. The same text without `run` is read. -/
theorem names_are_not_enough : (readImpl PartitionFilterProof.Examples.one).map (·.name) = some "Made" ∧ (readImpl PartitionFilterProof.Examples.two).map (·.name) = some "Made" ∧
    PartitionFilterProof.Examples.own.all PartitionFilterProof.Examples.lexed = true ∧ PartitionFilterProof.Examples.own.all (fun s => (readImpl s).isNone) = true :=
  have h := PartitionFilterProof.Examples.whole
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
/-- **In this reading the removed posts can be out of order.** `TopicIdsFilter` splits twice and puts the second removed posts behind the first. All 19 texts run here in one abstract world, with each
condition true and each partition keeping every other post. The posts are numbers, and no request that gives these answers is claimed. Only the order of `kept` is a theorem about all runs.
`checks/PartitionFilters.py` gives compiled Rust another example, a request with three posts. -/
theorem removed_can_be_out_of_order : readAll.all (fun r => decide ((r.exec (steady true) row).lists = some (
    if r.name = "TopicIdsFilter" then ([0, 4], [1, 3, 5, 2])
    else if r.name = "PreviouslySeenPostsBackupFilter" ∨ r.name = "ViewerMutedKeywordFilter" ∨ r.name = "NewUserMinEngagementFilter" then (row, [])
    else halves))) = true ∧ ¬([1, 3, 5, 2] : List Nat).Sublist row := ⟨runs_true, by decide +kernel⟩

/-! ## 3. One request -/

/-- **The assumption of `EarlySelection` holds** for components whose 19 filters are answered by their texts. -/
theorem thins (fm : FloatModel F) (wrap : Built → History F → Wrap) (w : Worlds F) (L : Components F) : Thins fm (partitionLeaves wrap w L) := leaves_thin fm wrap w L
/-- It holds as well for any components in which each finished call of one of the 19 is a run of its text in some world. So `EarlySelection.request_to_scorers` applies to them, whatever calls they
record. -/
theorem thins_if_followed {fm : FloatModel F} {L : Components F} (follows : Follows fm L) : Thins fm L := follows.thins

/-- **From the hydrated posts to the selection, with all 22 filters answered by their texts.** This is `EarlySelection.request_to_scorers` without its assumption about the other 19. `w` is what the
world answers them: any conditions and any questions about posts, chosen for each call. `wrap` and `inner` say whether `Filter::run` passes a result on. `L` has all other components and is
arbitrary. The conclusion is the same: the scorers get some of the hydrated posts, in the same order and equal except for `retrieval_sources`, with no id and no original twice. -/
theorem request_to_scorers {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {wrap inner : Built → History F → Wrap} {w : Worlds F}
    {L : Components F}
    {on : Built → AttachProof.Query F → Bool} {G : StageProof.Fetches (AttachProof.Query F) (Val F) Built}
    {query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)} {part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F)}
    {sched : History F → HydrationProof.Sched (AttachProof.Query F) (Val F)} {dropped : History F → Bool} {flag : String → AttachProof.Query F → Bool}
    {q₀ : AttachProof.Query F} {h t : History F} {v : StageProof.Val (AttachProof.Query F) (Val F) Built} {outs : List (StageProof.Val (AttachProof.Query F) (Val F) Built)}
    (o : WiringProof.Conditioned on (X.live b past (earlyLeaves X.fm wrap (partitionLeaves inner w L))) G query part) (selects : ∀ q, on phoenix.selector q = true)
    (sorts : (phoenix.crew query part sched dropped).Sorts)
    (done : StageProof.run (RunnerProof.composed (phoenix.leaves flag (X.live b past (earlyLeaves X.fm wrap (partitionLeaves inner w L)))) (phoenix.fetches G) (phoenix.crew query part sched dropped))
      StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t) :
    ∃ q₂ hydrated kept removed scored sel, Hydrated on G query part q₀ h t q₂ hydrated ∧
      Within h t ((phoenix.filters.filter (on · q₂)).foldlM ((X.live b past (earlyLeaves X.fm wrap (partitionLeaves inner w L))).filterStep q₂ filterStage) (hydrated, [])) (kept, removed) ∧
      Within h t ((phoenix.scorers.filter (on · q₂)).foldlM ((X.live b past (earlyLeaves X.fm wrap (partitionLeaves inner w L))).scoreStep q₂) kept) scored ∧
      Within h t ((X.live b past (earlyLeaves X.fm wrap (partitionLeaves inner w L))).selectorRun phoenix.selector q₂ scored) sel ∧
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
        Within h t ((phoenix.postFilters.filter (on · q₂)).foldlM ((X.live b past (earlyLeaves X.fm wrap (partitionLeaves inner w L))).filterStep q₂ "PipelineStage::PostSelectionFilter") (post, [])) g ∧
        v = StageProof.ResponseV { query := q₂, retrieved, filtered, selected := g.1.take 35, nonSelected := sel.2 ++ g.1.drop 35 } :=
  EarlySelection.request_to_scorers o (thins X.fm inner w L) selects sorts done

/-- **The assumptions can be met.** They hold for each made-up request of `EarlySelection`, and `EarlySelection.assumptions_hold` has the rest: what is asked of the posts and the switches. -/
theorem assumptions_hold (c : EarlySelectionProof.Examples.Case) :
    WiringProof.Conditioned (EarlySelectionProof.Examples.on c) (PartitionFilterProof.Met.live c) (EarlySelectionProof.Examples.fetches c) (EarlySelectionProof.Examples.query c) (EarlySelectionProof.Examples.part c) ∧
    (∀ q, EarlySelectionProof.Examples.on c phoenix.selector q = true) ∧ (EarlySelectionProof.Examples.crew c).Sorts :=
  ⟨PartitionFilterProof.Met.conditioned_live c, EarlySelectionProof.Examples.selector_on c, EarlySelectionProof.Examples.sorts c⟩
/-- **The kernel runs three of them through the whole parsed pipeline.** `AuthorSocialgraphFilter` is answered by its text, in a world that rejects the posts of muted authors. That
world is a definition in Lean. The mute is computed from the text in `EarlySelection.muted_repost`. The other 18 filters are off. The results are those of `EarlySelection.whole_pipeline`. -/
theorem whole_pipeline : PartitionFilterProof.Met.through EarlySelectionProof.Examples.copies = some ([2, 1], [1, 30]) ∧ PartitionFilterProof.Met.through EarlySelectionProof.Examples.muted = some ([], [2, 40]) ∧
    PartitionFilterProof.Met.through { EarlySelectionProof.Examples.muted with rows := EarlySelectionProof.Examples.muted.rows.reverse } = some ([2], [40]) := PartitionFilterProof.Met.requests
end PartitionFilters
