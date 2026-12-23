import EarlySelectionProof.Met

/-!
# From the hydrated posts to the scorers: no post and no original twice

`FiveScorers.in_request` follows a request through the five Phoenix scorers and the selection. It starts at the list that the filters left, and takes as given that this list is made of
posts in its encoding. It says nothing about copies. Here the same request starts one stage earlier. The published filters run on what the hydrators left, and both facts are conclusions.

* `filter_order`: the parsed constructor lists 22 filters. `DropDuplicatesFilter` is the first, and `OONRetweetReplyFilter` and then `RetweetDeduplicationFilter` come later.
* `duplicate_filter`, `repost_filter`, `network_filter`: what each parsed `filter` keeps and removes, for any well-formed posts. `always_on`: none of the three has a switch.
* `what_dedup_keeps`: some of the posts, in their order, unchanged except for `retrieval_sources`, and no key twice. `nothing_repeated`, `something_repeated`: when a post is removed.
* `request_to_scorers`: **in every finished run of the parsed `execute_stages`, the scorers get well-formed posts with all ids different and all originals different.** The rivals for the 50
  places are then different too.
* `not_a_scoring_input`: a list in which two posts have one original is never what the scorers get.
* `two_reposts`, `fifty_one_posts`, `muted_repost`, `repost_of_a_repost`, `outside_the_network`, `order_matters`: made-up requests, computed by the kernel from the parsed texts.
* `whole_pipeline`, `assumptions_hold`: some of them go through the whole parsed pipeline, and meet all assumptions.

What is assumed about the request: the hydrated posts have the fields that the texts read, with their types (`Typed`), and the two switches of `OONRetweetReplyFilter` are in the feature
table. The scorers have their own assumptions, those of `FiveScorers`, stated here about the posts before the filters. Nothing is assumed about copies among the hydrated posts.

What is assumed about the other 19 filters: what one keeps is a sublist of what it got (`Thins`). No theorem in this file is about their texts.
`PartitionFilters.lean` derives `Thins` from them, under its own reading of the 19 texts, and states `request_to_scorers` without this assumption.

`Filter::run`, which wraps each `filter`, is modelled by `Wrap`: it passes the result on, panics or never returns.

`checks/EarlySelection.py` compares the texts with upstream and runs these definitions next to compiled Rust on samples. That is not a proof about Rust. `notes/EarlySelection.md` has the limits.
-/
namespace EarlySelection
open EarlySelectionProof
open Bridge SelectorProof
open PageProof (queryV)
open FiveProof (Whole Outer Components History Fits Passed Selected wanted whole chosen)
open AttachProof (RankSetting)
open WiringProof (Built Within phoenix)
variable {F : Type}

/-! ## 1. The filters -/

/-- **The order is upstream's.** The kernel reads the names from the text of the constructor. -/
theorem filter_order : WiringProof.wire WiringProof.phoenixText = some phoenix ∧ phoenix.filters.length = 22 ∧ (phoenix.filters.map (·.type)).head? = some "DropDuplicatesFilter" ∧
    (phoenix.filters.map (·.type)).filter (· ∈ ["DropDuplicatesFilter", "OONRetweetReplyFilter", "RetweetDeduplicationFilter"]) =
      ["DropDuplicatesFilter", "OONRetweetReplyFilter", "RetweetDeduplicationFilter"] :=
  ⟨WiringProof.phoenix.read, early_listed.2.1, early_listed.2.2, early_listed.1⟩

section
variable (fm : FloatModel F) (fs : List (String × Val F)) (cs : List (Early F)) (s : Env F)

/-- **None of the three can be switched off.** The table of `enable` texts, which `PipelineWiring.table_is_text` ties to the constructors, has the default of the trait for each, and
that text gives `true`. -/
theorem always_on : (phoenix.filters.filter fun k => k.type ∈ [dropName, oonName, retweetName]).map (fun k => (WiringProof.condition k).map (·.enable)) =
      [some Activation.Src.defaultFilter, some Activation.Src.defaultFilter, some Activation.Src.defaultFilter] ∧
    alwaysFn fm [.val me, .val (queryV fs)] s = .ok (.bool true) s := ⟨early_enabled, always_run fm fs s⟩

/-- **`DropDuplicatesFilter`** keeps the first post of each `tweet_id`. -/
theorem duplicate_filter : dropFn fm [.val me, .val (queryV fs), .val (.list (cs.map Early.enc))] s = .ok (filterV (firsts Early.id cs)) s := drop_run fm fs cs s
/-- **`RetweetDeduplicationFilter`** keeps the first post of each original: the reposted post, or the post itself. -/
theorem repost_filter : retweetFn fm [.val me, .val (queryV fs), .val (.list (cs.map Early.enc))] s = .ok (filterV (firsts Early.original cs)) s := retweet_run fm fs cs s
/-- **`OONRetweetReplyFilter`** looks at one post at a time. `Early.passes` is the rule `ForYou.passesKind` of `Ranking.lean`. A post whose network is unknown counts as followed. -/
theorem network_filter {ps : List (String × Val F)} {allow rootOnly : Bool} (hp : assoc "params" fs = some (.struct "Params" ps)) (r : Replies ps allow rootOnly) :
    EarlySelectionProof.oonFn fm [.val me, .val (queryV fs), .val (.list (cs.map Early.enc))] s =
      .ok (filterV (cs.filter (Early.passes allow rootOnly), cs.filter fun c => !Early.passes allow rootOnly c)) s := oon_run fm hp r cs s
end

/-- **What the two deduplicating filters keep**, by id and by original. `Came` says: some of the posts, in the same order, equal in every field except `retrieval_sources`. -/
theorem what_dedup_keeps (cs : List (Early F)) :
    (Came cs (firsts Early.id cs).1 ∧ ((firsts Early.id cs).1.map Early.id).Nodup) ∧ (Came cs (firsts Early.original cs).1 ∧ ((firsts Early.original cs).1.map Early.original).Nodup) :=
  ⟨⟨firsts_came Early.id Whole.id (fun _ => rfl) cs, firsts_distinct Early.id Whole.id (fun _ => rfl) cs⟩,
    firsts_came Early.original Whole.original (fun _ => rfl) cs, firsts_distinct Early.original Whole.original (fun _ => rfl) cs⟩
/-- **If all originals are different, `RetweetDeduplicationFilter` removes nothing.** So 51 different posts all stay. -/
theorem nothing_repeated {cs : List (Early F)} (n : (cs.map Early.original).Nodup) :
    (firsts Early.original cs).1.map Early.bare = cs.map Early.bare ∧ (firsts Early.original cs).2 = [] := firsts_all Early.original Whole.original (fun _ => rfl) cs n
/-- **If two posts have one original, it keeps fewer posts than it got.** -/
theorem something_repeated {cs : List (Early F)} (n : ¬(cs.map Early.original).Nodup) : (firsts Early.original cs).1.length < cs.length :=
  firsts_fewer Early.original Whole.original (fun _ => rfl) cs n

/-! ## 2. One request -/

/-- **From the hydrated posts to the selection, in the published pipeline.** `done` is a finished run of the parsed `execute_stages` with the components that the parsed constructor lists.
The three filters, the five scorers and the selector are their parsed texts. The other 19 filters only leave posts out (`thin`). All other components are arbitrary.

`hydrated` is what the hydrators left. If these are well-formed posts `ws₀`, in which any id and any original may occur many times, then the filters left posts `ws`, and the scorers got the
values of `ws` themselves. By `Settled`, `ws` are some of `ws₀`, in the same order and equal except for `retrieval_sources`, and no id and no original occurs twice.

If the switches and ranges of `FiveScorers` hold for `ws₀`, its conclusions hold for `ws`. So `final` and `order`, the rivals for the 50 places, have no id and no original twice either.
The last lines are the stages after the selection, as `FiveScorers.in_request` has them. -/
theorem request_to_scorers {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {wrap : Built → History F → Wrap} {L : Components F}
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
        v = StageProof.ResponseV { query := q₂, retrieved, filtered, selected := g.1.take 35, nonSelected := sel.2 ++ g.1.drop 35 } :=
  in_request o thin selects sorts done

/-- **Two posts of one original never reach the scorers together.** `h` is what `request_to_scorers` says about the posts `ws` that they got. A list `pool` with a repeated original has other
values. So 51 posts of which two repost one post can be put into the scorers by hand, but the published filters do not leave such a list. -/
theorem not_a_scoring_input {ws₀ ws pool : List (Whole F)} (h : Settled ws₀ ws) (twice : ¬(pool.map Whole.original).Nodup) : pool.map Whole.enc ≠ ws.map Whole.enc := never_scored h twice

/-! ## 3. Made-up requests

`run` gives the ids that the parsed filters keep, and those that they remove. `three` are the three filters in the order of the constructor, and `graph` is `AuthorSocialgraphFilter`, which is
after them. -/
open EarlySelectionProof.Examples

/-- **Two reposts of one post.** 2 and 30 repost 900, and 1 is there twice. The ids 2 and 30 differ, so `DropDuplicatesFilter` keeps both, and `RetweetDeduplicationFilter` removes 30. The kept
posts get the retrieval sources of the removed ones. -/
theorem two_reposts : copies.run [dropName] = some ([2, 1, 30], [1]) ∧ copies.run [retweetName] = some ([2, 1], [30, 1]) ∧ copies.run three = some ([2, 1], [1, 30]) ∧
    (copies.values three).map (fun r => (r.1.map sourcesOf, r.2.map sourcesOf)) = some ([["A", "C"], ["B", "D", "E"]], [[], []]) := copies_run
/-- **51 posts.** If no two have one original, all 51 stay. If 2 and 30 repost one post, 50 stay, although all ids are different. If a muted repost comes before the 51 different posts, all 52
pass the three filters, the mute removes the repost, and the 51 are left. -/
theorem fifty_one_posts : ({ rows := rows51 } : Case).run three = some (upTo51, []) ∧
    (({ rows := paired51 } : Case).run three = some (upTo51 [30], [30]) ∧ (upTo51 [30]).length = 50 ∧ (paired51.map Row.id).Nodup ∧ ¬(paired51.map Row.original).Nodup) ∧
    ({ rows := guest52, muted := [7] } : Case).run three = some (99 :: upTo51, []) ∧
    ({ rows := guest52, muted := [7] } : Case).run (three ++ [graph]) = some (upTo51, [99]) := ⟨distinct_run, paired_run, guest_run⟩
/-- **A muted repost can take another one with it.** 40 by a muted author and then 2 repost 900. The first one wins the comparison of originals and is removed later for the mute, so nothing of 900
is left. If 2 came first, or if the mute were looked at first, 2 would stay. -/
theorem muted_repost : muted.run (three ++ [graph]) = some ([], [2, 40]) ∧ ({ muted with rows := muted.rows.reverse } : Case).run (three ++ [graph]) = some ([2], [40]) ∧
    muted.run (graph :: three) = some ([2], [40]) ∧ (phoenix.filters.map (·.type)).filter (· ∈ [retweetName, graph]) = [retweetName, graph] :=
  ⟨muted_run.1, muted_run.2.1, muted_run.2.2, graph_after⟩
/-- **An id can be another post's original.** 9 reposts 1 and 5 reposts the repost 9. Both stay. -/
theorem repost_of_a_repost : Examples.chain.run three = some ([9, 5], []) ∧ Examples.chain.rows.map Row.original = [1, 9] := chain_run
/-- **Posts from outside the network**, for three settings of the two switches. 6 is a repost whose network is unknown, and it stays. 7 is a reply inside the network without ancestors, and it does not. -/
theorem outside_the_network : outside.run [oonName] = some ([4, 5, 6], [1, 2, 3, 7]) ∧ ({ outside with allow := true } : Case).run [oonName] = some ([2, 3, 4, 5, 6], [1, 7]) ∧
    ({ outside with allow := true, rootOnly := true } : Case).run [oonName] = some ([2, 4, 5, 6], [1, 3, 7]) := outside_run
/-- **The order of the filters matters.** A repost from outside the network and then one from inside repost 900. In the published order the second one stays. If originals were compared first,
none would. -/
theorem order_matters : crossed.run three = some ([2], [40]) ∧ crossed.run [dropName, retweetName, oonName] = some ([], [2, 40]) := crossed_run

/-- **The same through the whole parsed `execute_stages`**: the result, and what its filters removed. The mute is a definition in Lean here, and in `muted_repost` it is the parsed text. -/
theorem whole_pipeline : through copies = some ([2, 1], [1, 30]) ∧ through crossed = some ([2], [40]) ∧ through muted = some ([], [2, 40]) ∧
    through { muted with rows := muted.rows.reverse } = some ([2], [40]) := small_requests

/-- **The assumptions of `request_to_scorers` can be met.** They hold for each of these requests with fewer than 99 posts, and any query and posts that the run got from its hydrators are those of the
request. So `Examples.applies` states its conclusion without them. -/
theorem assumptions_hold (c : Case) (n : c.rows.length < 99) :
    (WiringProof.Conditioned (Examples.on c) (live c) (fetches c) (query c) (part c) ∧ Thins c.outer.fm (others c) ∧ (∀ q, Examples.on c phoenix.selector q = true) ∧ (crew c).Sorts) ∧
    ∀ t q₂ hydrated, Hydrated (Examples.on c) (fetches c) (query c) (part c) c.query [] t q₂ hydrated →
      hydrated = (c.rows.map Row.whole).map Whole.enc ∧ (∀ w ∈ c.rows.map Row.whole, Typed w) ∧ Replies q₂.req.base.params c.allow c.rootOnly ∧
      Fits c.outer q₂ dials later [] (fun _ => 0) (c.rows.map Row.whole).length ∧ RankSetting c.outer.A q₂ ((c.rows.map Row.whole).map Whole.full) (switches c) knobs ∧
      assoc "EnableRanking" q₂.req.base.params = some (.bool false) ∧ ∀ w ∈ c.rows.map Row.whole, w.post.marks.attached = none := by
  refine ⟨⟨conditioned c, thins c, selector_on c, sorts c⟩, fun t q₂ hydrated a => ?_⟩
  obtain ⟨rfl, e⟩ := hydrated_is c a
  exact ⟨e, typed c, replies c, fits c n, ranks c, rfl, new c⟩
/-- One of them runs to the end. `ws` are the posts that its filters left for the scorers, and they are settled. -/
theorem applied : ∃ v outs t removed, ∃ (ws final order : List (Whole Float)), ran_ copies = .ok (v, outs) t ∧
    Within [] t ((phoenix.filters.filter (Examples.on copies · copies.query)).foldlM ((live copies).filterStep copies.query filterStage)
      ((copies.rows.map Row.whole).map Whole.enc, [])) (ws.map Whole.enc, removed) ∧
    Settled (copies.rows.map Row.whole) ws ∧ final.map Whole.id = ws.map Whole.id ∧ (order.map Whole.id).Nodup ∧
    (order.map Whole.original).Nodup := Examples.applies copies (by decide) small_requests.1
end EarlySelection
