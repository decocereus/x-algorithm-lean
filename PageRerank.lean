import PageProof.Changed
import PageProof.Linked

/-!
# What the two page rerankers do

`home-mixer/scorers/page_decode_rerank_scorer.rs` and `page_rl_exploration_scorer.rs` run after the ranker and before the top-K selection.
The kernel parses the exact text of both `score`s, of every function that they call, of `enable`, `update` and the switches, and of
`Scorer::run`, `update_all` and `TopKScoreSelector::select` around them. The theorems are about running those texts.

**Neither scorer moves a post.** Each one chooses an order and hands the scores that are already there out along it, highest first. The
order has an effect only when `select` sorts by score, and only as far as no two scores are equal.

"Selected" means the list `selected` that `select` returns, which has at most 50 posts and then copies for the video carousel. It is not the
feed: more stages change it, the pipeline then keeps 35, and the For You mixer comes after that.

* `rerankers`: for any switches, posts and draws, the list keeps its posts, its order and its multiset of scores, the scores go down along
  `pageOrder`, and `select` uses that order except that ties go by the place in memory.
* `who_is_selected`: which posts are selected, and that only a tie across the cut can make that differ from the posts chosen first.
* `in_request`: the same inside every finished request of the published pipeline, from its parsed constructor and runner.
* `decode_order`, `explore_order`: what `pageOrder` is. `rest_untouched`, `recorded`: what is left alone and what is recorded.
* `decode_stage`, `explore_stage`: each scorer by itself, also with a NaN or a metric that panics.
* `not_in_memory`, `decode_order_lost`, `explore_order_lost`, `membership_lost`: **the obligation is false** if "permute candidates" means the
  list, and also if it means the selected order or only the selected set.
* `selected_if_distinct`: it holds for the selected order if no two scores are equal and no post is for the carousel only.
* `edge_cases`: missing, infinite and NaN scores, a pick for the carousel only and a draw of zero, run by the kernel.
* `cache_changes_a_label`, `decode_twice`: what cached posts change.
* `off_by_default`: with the published defaults neither scorer runs.
* `changed_texts`: five of the six texts in `PageProof/Changed.lean`, each with one change, do something else.

`PageProof/Context.lean` defines what `exp`, the draws, the library sorts and the metrics may be. They are arbitrary, except that the sorts
keep their documented contracts and that the random generator always gives a number. `checks/PageRerank.py` compares the parsed texts with
rustc on samples. That is not a proof about Rust. `notes/PageRerank.md` has the limits.
-/
namespace PageRerank
open PageProof SelectorProof
open Bridge hiding Cand Cand.enc scoreOf
open OutcomeProof (Outside Past)
variable {F : Type} {W : World F} {T : TopKProof.World F} {fs ps : List (String × Val F)} {k : Knobs F} {cs cs' : List (Cand F)}
  {q : TopKProof.Request F} {score : TopKProof.Post F → F} {by_ order : List Nat}

/-- What the theorems assume about the world: comparison is an order on numbers that are not NaN, the library sorts keep their contracts,
the switches have the types they declare, and the list fits in memory. `fuel` is only how far the model follows a `while`. -/
structure Setting (W : World F) (fs ps : List (String × Val F)) (k : Knobs F) (cs : List (Cand F)) : Prop where
  float : FloatLaws W.fm
  unstable : UnstableSort W.unstable
  nth : Nth W.nth
  blank : Blank W
  asks : Asks fs ps k
  fuel : cs.length < W.fuel
  size : cs.length < 2 ^ 64

/-- The selector uses the same numbers, and its own hypotheses hold. -/
structure Selects (W : World F) (T : TopKProof.World F) (q : TopKProof.Request F) (score : TopKProof.Post F → F) (cs : List (Cand F)) : Prop where
  same : T.sel.fm = W.fm
  laws : TopKSelection.Laws T q score
  fuel : cs.length < T.sel.fuel

/-! ## 1. Both scorers and the selection -/

/-- **Both scorers, behind their switches, and then `select`.** `cs1` and `cs2` are the lists after the first and the second scorer. No score
is NaN and no metric panics.
1. The posts, their ids and their order in memory are the same. Only `score` and the exploration probability can differ (`Dealt.same`).
2. The scores are the same ones, bit for bit, and the post at place `r` of `pageOrder` has the one that ranked `r` before.
3. `select` takes the first 50 of `l`. In `l` a post is above another if it was chosen before it, or if the two have equal scores and it is
   earlier in memory.
4. If no two scores were equal, `l` gives exactly the chosen order. -/
theorem rerankers (S : Setting W fs ps k cs) (L : Selects W T q score cs) (O : Outside F) (st st' : Val F) (hc : Clean W.fm (scores cs))
    (hq : W.Quiet) (t : Past F) (s : Env F) : ∃ cs1 cs2 l,
      W.decodeTurn O fs st cs t = .ok (.list (cs1.map Cand.enc)) t ∧ W.exploreTurn O fs st' cs1 t = .ok (.list (cs2.map Cand.enc)) t ∧
      cs2.map (·.post.tweet_id) = cs.map (·.post.tweet_id) ∧ (scores cs2).Perm (scores cs) ∧
      Dealt W.fm cs cs2 (ranks W.fm (scores cs)) (W.pageOrder k cs) ∧
      T.select (TopKSelection.args q (cs2.map Cand.full)) s =
        .ok (TopKProof.picked (TopKProof.pickFrom W.fm score q (postsAt cs2 l) (cs2.map Cand.full))) s ∧
      l.Perm ((W.pageOrder k cs).filter (contends q cs)) ∧
      (l.Pairwise fun i j => (W.pageOrder k cs).idxOf i < (W.pageOrder k cs).idxOf j ∨ Tie W.fm (scoreAt (scores cs2) i) (scoreAt (scores cs2) j) ∧ i < j) ∧
      (Distinct W.fm (scores cs) → postsAt cs2 l = postsAt cs2 ((W.pageOrder k cs).filter (contends q cs))) := by
  obtain ⟨cs1, cs2, e1, e2, d⟩ := page_run S.unstable S.nth S.float S.blank O S.asks st st' cs S.fuel S.size hc hq t
  obtain ⟨l, r⟩ := select_shown L.laws (by rw [L.same]; exact d) (by rw [L.same]; exact hc) L.fuel s
  rw [L.same] at r
  exact ⟨cs1, cs2, l, e1, e2, d.ids, d.multiset, d, r⟩

/-- **The selected order is the chosen one if no two scores are equal** and no post is for the carousel only. -/
theorem selected_if_distinct (S : Setting W fs ps k cs) (L : Selects W T q score cs) (O : Outside F) (st st' : Val F) (hc : Clean W.fm (scores cs))
    (hq : W.Quiet) (hd : Distinct W.fm (scores cs)) (all : ∀ i < cs.length, contends q cs i = true) (t : Past F) (s : Env F) : ∃ cs1 cs2,
      W.decodeTurn O fs st cs t = .ok (.list (cs1.map Cand.enc)) t ∧ W.exploreTurn O fs st' cs1 t = .ok (.list (cs2.map Cand.enc)) t ∧
      T.select (TopKSelection.args q (cs2.map Cand.full)) s =
        .ok (TopKProof.picked (TopKProof.pickFrom W.fm score q (postsAt cs2 (W.pageOrder k cs)) (cs2.map Cand.full))) s := by
  obtain ⟨cs1, cs2, l, e1, e2, -, -, d, e, -, -, x⟩ := rerankers S L O st st' hc hq t s
  refine ⟨cs1, cs2, e1, e2, ?_⟩
  have f : (W.pageOrder k cs).filter (contends q cs) = W.pageOrder k cs := List.filter_eq_self.mpr fun i m => all i (by
    simpa [scores] using d.sorted.lt i (d.moved.mem_iff.mp m))
  rw [e, x hd, f]

/-- **Who is selected.** `chosen` lists the posts that may take one of the 50 places, in the chosen order.
1. `select` takes the first 50 of `l`, the same posts by the scores that they were dealt, equal ones as in memory.
2. If a post is among the first 50 of `chosen` and not of `l`, then a post with an equal score that is earlier in memory has its place, and
   that post was not among the first 50 of `chosen`.
3. If no post after the first 50 of `chosen` ties with one of them, exactly those 50 are selected. Their order can still differ.
`membership_lost` shows that the second case happens. -/
theorem who_is_selected (S : Setting W fs ps k cs) (L : Selects W T q score cs) (O : Outside F) (st st' : Val F) (hc : Clean W.fm (scores cs))
    (hq : W.Quiet) (t : Past F) (s : Env F) : ∃ cs1 cs2,
      W.decodeTurn O fs st cs t = .ok (.list (cs1.map Cand.enc)) t ∧ W.exploreTurn O fs st' cs1 t = .ok (.list (cs2.map Cand.enc)) t ∧
      let chosen := (W.pageOrder k cs).filter (contends q cs)
      let l := (ranks W.fm (scores cs2)).filter (contends q cs)
      let tie := fun i j => Tie W.fm (scoreAt (scores cs2) i) (scoreAt (scores cs2) j)
      T.select (TopKSelection.args q (cs2.map Cand.full)) s =
        .ok (TopKProof.picked (TopKProof.pickFrom W.fm score q (postsAt cs2 l) (cs2.map Cand.full))) s ∧
      (∀ i ∈ chosen.take 50, i ∉ l.take 50 → ∃ j ∈ l.take 50, j ∉ chosen.take 50 ∧ tie j i ∧ j < i) ∧
      ((∀ i ∈ chosen.take 50, ∀ j ∈ chosen.drop 50, ¬ tie j i) → (l.take 50).Perm (chosen.take 50)) := by
  obtain ⟨cs1, cs2, e1, e2, d⟩ := page_run S.unstable S.nth S.float S.blank O S.asks st st' cs S.fuel S.size hc hq t
  have hc' : Clean W.fm (scores cs2) := clean_perm d.multiset hc
  have run := TopKSelection.select_source L.laws (cs2.map Cand.full) s (by
    intro p m
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    rw [L.same]; exact hc' _ (List.mem_map_of_mem mc)) (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by
      rw [List.length_map, d.length]; exact L.fuel))
  unfold TopKProof.pick at run
  rw [L.same, ordered_ranks S.float hc', d.contends] at run
  exact ⟨cs1, cs2, e1, e2, run, d.cut S.float hc q 50⟩

/-- **The last two of the five scorers**, in this order. The parsed constructor of the Phoenix pipeline gives `WiringProof.phoenix`. The selector
after them is `TopKScoreSelector`, and the pipeline keeps 35 posts. -/
theorem published_place : WiringProof.wire WiringProof.phoenixText = some WiringProof.phoenix ∧ (WiringProof.phoenix.scorers.map (·.type)) = ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"] ∧
    WiringProof.phoenix.selector.type = "TopKScoreSelector" ∧ WiringProof.phoenix.size = 35 := by
  obtain ⟨early, d, e, h, he, hd, he', x⟩ := published_scorers
  exact ⟨WiringProof.phoenix.read, by rw [h]; simp [he, hd, he'], x⟩

section
variable {R : StageProof.Fetches (TopKProof.Request F) (Val F) WiringProof.Built}
  {query : StageProof.Trace (TopKProof.Request F) (Val F) WiringProof.Built → WiringProof.Built → HydrationProof.QueryComp (TopKProof.Request F)}
  {part : StageProof.Trace (TopKProof.Request F) (Val F) WiringProof.Built → WiringProof.Built → Hydration.Part (TopKProof.Request F) (Val F)}
  {sched : StageProof.Trace (TopKProof.Request F) (Val F) WiringProof.Built → HydrationProof.Sched (TopKProof.Request F) (Val F)}
  {dropped : StageProof.Trace (TopKProof.Request F) (Val F) WiringProof.Built → Bool}

/-- **Inside a request.** The parsed `execute_stages` runs the components that the parsed constructor of `PhoenixCandidatePipeline` lists. All
others are arbitrary. In every request that comes back there is a query `q₂` and a list `mid` that the first three scorers left, and if `mid`
is a list of posts without a NaN score, the two scorers and `select` did what `rerankers` and `who_is_selected` say (`PageDone`).

`Cast` says that the runner's questions to the two scorers and to the selector are answered by their parsed texts. `staged_cast` proves that
any other components can be completed to meet it. -/
theorem in_request {L : Components F} {O : Outside F} (C : Cast L W T O) (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm)
    (b : Blank W) (hq : W.Quiet) {on : WiringProof.Built → TopKProof.Request F → Bool} {flag : String → TopKProof.Request F → Bool}
    {h t : StageProof.Trace (TopKProof.Request F) (Val F) WiringProof.Built}
    {v : StageProof.Val (TopKProof.Request F) (Val F) WiringProof.Built} {outs : List (StageProof.Val (TopKProof.Request F) (Val F) WiringProof.Built)}
    (o : WiringProof.Conditioned on L R query part) (selects : ∀ q, on WiringProof.phoenix.selector q = true)
    (sorts : (WiringProof.phoenix.crew query part sched dropped).Sorts)
    (done : StageProof.run (RunnerProof.composed (WiringProof.phoenix.leaves flag L) (WiringProof.phoenix.fetches R)
      (WiringProof.phoenix.crew query part sched dropped)) StageProof.Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ q₂ kept mid scored s, WiringProof.Within h t ((WiringProof.phoenix.scorers.filter (on · q₂)).foldlM (L.scoreStep q₂) kept) scored ∧
      WiringProof.Within h t (((WiringProof.phoenix.scorers.take 3).filter (on · q₂)).foldlM (L.scoreStep q₂) kept) mid ∧
      WiringProof.Within h t (L.selectorRun WiringProof.phoenix.selector q₂ scored) s ∧ PageDone W T q₂ mid scored s :=
  PageProof.in_request C hU hN H b hq o selects (WiringProof.wired_stages o _ flag sorts done)
end

/-! ## 2. The chosen order -/

/-- **With page decode on and at least one slot**: the posts with a slot come first, lower slots before higher ones and equal slots as in
memory. The others follow in the order of their scores. Exploration does nothing then. -/
theorem decode_order (h : alreadyDecoded k cs = true) :
    W.pageOrder k cs = picked (slots cs) ++ (ranks W.fm (scores cs)).filter (fun i => !(picked (slots cs)).contains i) ∧
    (∀ i, i ∈ picked (slots cs) ↔ ∃ s, (slots cs)[i]? = some (some s)) ∧ (picked (slots cs)).Nodup ∧
    (picked (slots cs)).Pairwise fun i j => ∀ s t, (slots cs)[i]? = some (some s) → (slots cs)[j]? = some (some t) → s < t ∨ s = t ∧ i < j := by
  refine ⟨?_, fun _ => picked_mem, picked_nodup _, picked_ordered _⟩
  unfold World.pageOrder; rw [h]; rfl

/-- **Otherwise, with exploration on and at least two posts to draw from**: the first `topK` posts in the order in which they are drawn, each
exactly once, and then the others by score. This holds for any draws and any arithmetic. In all other cases the order is that of the scores. -/
theorem explore_order (h : alreadyDecoded k cs = false) :
    (k.explore = true → 2 ≤ min k.topK cs.length → W.pageOrder k cs =
      (W.draws k cs (ranks W.fm (scores cs))).map (fun d => (ranks W.fm (scores cs))[d.1]?.getD 0) ++ (ranks W.fm (scores cs)).drop k.topK) ∧
    ((W.draws k cs (ranks W.fm (scores cs))).map (·.1)).Perm (List.range (min k.topK cs.length)) ∧
    (k.explore = false ∨ min k.topK cs.length < 2 → W.pageOrder k cs = ranks W.fm (scores cs)) := by
  have l : (ranks W.fm (scores cs)).length = cs.length := by simpa [scores] using (ranks_perm W.fm (scores cs)).length_eq
  refine ⟨fun e g => ?_, l ▸ draws_perm W k cs _, fun e => ?_⟩
  · unfold World.pageOrder World.exploredOrder skips exploreOrder
    simp [h, e, show ¬ min k.topK cs.length < 2 by omega]
  · unfold World.pageOrder World.exploredOrder skips
    rcases e with e | e <;> simp [h, e]

/-- The posts below the first `topK` keep their scores. -/
theorem rest_untouched (hs : Sorted W.fm (scores cs) by_) {i : Nat} (h : i ∈ by_.drop k.topK) :
    scoreAt (deal (scores cs) by_ (W.exploredOrder k cs by_)) i = scoreAt (scores cs) i := by
  unfold World.exploredOrder
  split
  · rw [deal_same]
  · have p := exploreOrder_perm (draws_perm W k cs by_)
    have n : ((W.draws k cs by_).map (·.1)).length = (by_.take k.topK).length := by rw [(draws_perm W k cs by_).length_eq]; simp
    unfold exploreOrder at p ⊢
    have nd := p.nodup_iff.mpr hs.nodup
    have e := deal_prefix (xs := scores cs) (b := by_.take k.topK) (by rw [List.length_map, n]) nd (fun j m => hs.lt j (p.mem_iff.mp m))
    rw [List.take_append_drop] at e
    rw [e]
    exact deal_other (by rw [List.length_map, n]) fun m => (List.nodup_append.mp nd).2.2 i m i h rfl

theorem set_probs (pool : List Nat) (d : List (Nat × F)) (P : List (Option F)) (hp : pool.Nodup) (hd : (d.map (·.1)).Nodup) (hl : ∀ x ∈ d, x.1 < pool.length)
    (hb : ∀ i ∈ pool, i < P.length) : (∀ x ∈ d, (d.foldl (fun P p => P.set (pool[p.1]?.getD 0) (some p.2)) P)[pool[x.1]?.getD 0]? = some (some x.2)) ∧
      ∀ i, i ∉ pool → (d.foldl (fun P p => P.set (pool[p.1]?.getD 0) (some p.2)) P)[i]? = P[i]? := by
  induction d generalizing P with
  | nil => exact ⟨by simp, fun _ _ => rfl⟩
  | cons y d ih =>
    have hy := hl y (by simp)
    have my : pool[y.1]?.getD 0 = pool[y.1] := by simp [hy]
    simp only [List.map_cons, List.nodup_cons] at hd
    obtain ⟨a, b⟩ := ih (P.set (pool[y.1]?.getD 0) (some y.2)) hd.2 (fun x m => hl x (by simp [m])) (by simpa using hb)
    have keep : ∀ (d : List (Nat × F)) (P : List (Option F)) j, (∀ x ∈ d, pool[x.1]?.getD 0 ≠ j) →
        (d.foldl (fun P p => P.set (pool[p.1]?.getD 0) (some p.2)) P)[j]? = P[j]? := by
      intro d
      induction d with
      | nil => intro P j _; rfl
      | cons x d ih => intro P j h; rw [List.foldl_cons, ih _ j fun z m => h z (by simp [m]), List.getElem?_set_ne (h x (by simp))]
    refine ⟨fun x m => ?_, fun i m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · rw [List.foldl_cons, keep]
        · rw [my]; simp [hb _ (List.getElem_mem hy)]
        · intro z mz e
          have hz := hl z (by simp [mz])
          rw [my, show pool[z.1]?.getD 0 = pool[z.1] by simp [hz]] at e
          exact hd.1 (List.mem_map.mpr ⟨z, mz, (hp.getElem_inj).mp e⟩)
      · exact a x m
    · rw [List.foldl_cons, b i m, List.getElem?_set_ne]
      intro e; exact m (e ▸ my ▸ List.getElem_mem hy)

/-- **The recorded probabilities.** A post that was drawn has the weight it was drawn with over the total weight at that moment
(`PageProof.probOf`). All other posts have none, and so has every post if the exploration did nothing. -/
theorem recorded (hs : Sorted W.fm (scores cs) by_) (h : skips k cs = false) :
    (∀ d ∈ W.draws k cs by_, (W.exploredProbs k cs by_)[by_[d.1]?.getD 0]? = some (some d.2)) ∧
    ∀ i < cs.length, i ∉ by_.take k.topK → (W.exploredProbs k cs by_)[i]? = some none := by
  have dp := draws_perm W k cs by_
  have lt : ∀ d ∈ W.draws k cs by_, d.1 < (by_.take k.topK).length := fun d m => by
    simpa using dp.mem_iff.mp (List.mem_map_of_mem (f := (·.1)) m)
  obtain ⟨a, b⟩ := set_probs (by_.take k.topK) (W.draws k cs by_) (List.replicate cs.length none) (hs.nodup.sublist (List.take_sublist _ _))
    (dp.nodup_iff.mpr List.nodup_range) lt (fun i m => by simpa [scores] using hs.lt i (List.mem_of_mem_take m))
  unfold World.exploredProbs probs
  rw [h]
  refine ⟨fun d m => ?_, fun i hi m => ?_⟩
  · have := a d m
    rw [List.getElem?_take_of_lt (by have := lt d m; simp at this; omega)] at this
    exact this
  · exact (b i m).trans (by simp [hi])

/-! ## 3. Each scorer by itself, and what can go wrong -/

/-- **`PageDecodeRerankScorer`, with any scores.** In this model it panics only if a score is NaN or a metric panics. If it returns, it has dealt the scores
along `decodeOrder` for `by_`, which is the order by score, or some order of all posts if a score is NaN. The probabilities stay. -/
theorem decode_stage (S : Setting W fs ps k cs) (O : Outside F) (st : Val F) (t : Past F) :
    (¬ (Clean W.fm (scores cs) ∧ W.Quiet) ∧ W.decodeStage O fs st cs t = .panic t) ∨
    ∃ by_ cs', W.decodeStage O fs st cs t = .ok (.list (cs'.map Cand.enc)) t ∧ Dealt W.fm cs cs' by_ (decodeOrder by_ (slots cs)) ∧
      cs'.map (·.prob) = cs.map (·.prob) :=
  decodeStage_run S.unstable S.float S.blank O S.asks st cs S.size t

/-- **`PageRlExplorationScorer`, with any scores**, likewise, if the random generator starts: the real `rand::rng()` panics if the system gives
it no seed, and the model leaves that out. Every probability is overwritten, with none if there was no draw. -/
theorem explore_stage (S : Setting W fs ps k cs) (O : Outside F) (st : Val F) (t : Past F) :
    (¬ (Clean W.fm (scores cs) ∧ W.Quiet) ∧ W.exploreStage O fs st cs t = .panic t) ∨
    ∃ by_ cs', W.exploreStage O fs st cs t = .ok (.list (cs'.map Cand.enc)) t ∧ Dealt W.fm cs cs' by_ (W.exploredOrder k cs by_) ∧
      cs'.map (·.prob) = W.exploredProbs k cs by_ :=
  exploreStage_run S.unstable S.nth S.float S.blank O S.asks st cs S.fuel S.size t

/-- So whatever happens, no post is lost, added or changed in any other field, and no score is lost or made up. -/
theorem nothing_lost (h : Dealt W.fm cs cs' by_ order) : cs'.length = cs.length ∧ cs'.map (·.post.tweet_id) = cs.map (·.post.tweet_id) ∧
    cs'.map Cand.bare = cs.map Cand.bare ∧ (scores cs').Perm (scores cs) := ⟨h.length, h.ids, h.same, h.multiset⟩

/-! ## 4. The obligation as it is written -/

/-- **It is false of the list.** Nothing in it moves: here the chosen order is 3, 2, 1 and the list is still 1, 2, 3. By `rerankers` that is so
for every request. -/
theorem not_in_memory : let c := Examples.decode [Examples.post 1 (some 3), Examples.post 2 (some 2) (some 1), Examples.post 3 (some 1) (some 0)]
    c.chosen = [3, 2, 1] ∧ ∃ memory, c.run = .posts memory [3, 2, 1] ∧ memory.map (·.1) = [1, 2, 3] :=
  ⟨by rw [Examples.chosen_eq (by decide +kernel)]; decide +kernel, _, Examples.decode_run, rfl⟩

/-- **It is false of the selected order**, for page decode, with binary64, ordinary scores and nothing broken. Post 2 has slot 0 and is chosen
first. Post 1 has the same score and is selected first. -/
theorem decode_order_lost : ¬ ∀ c : Examples.Case, c.decode = true → c.explore = false → c.broken = false → Clean Examples.model (scores c.posts) →
    ∃ memory, c.run = .posts memory c.chosen := by
  intro h
  obtain ⟨m, e⟩ := h Examples.tied rfl rfl rfl Examples.tied_run.2.2
  rw [Examples.tied_run.1, Examples.tied_run.2.1] at e
  injection e with _ e
  exact absurd e (by decide)

/-- **And for exploration.** Post 3 is drawn first and post 2 is selected first. -/
theorem explore_order_lost : ¬ ∀ c : Examples.Case, c.decode = false → c.explore = true → c.broken = false → Clean Examples.model (scores c.posts) →
    ∃ memory, c.run = .posts memory c.chosen := by
  intro h
  obtain ⟨m, e⟩ := h Examples.drawn3 rfl rfl rfl Examples.explore_ties.2.2
  rw [Examples.explore_ties.1, Examples.explore_ties.2.1] at e
  injection e with _ e
  exact absurd e (by decide)

/-- **It is false even of the selected set**, with 51 posts for the 50 places, one scorer on and the other off.
1. Page decode: posts 50 and 49 are chosen in places 50 and 51 and are dealt equal scores. Post 49 is selected and post 50 is not.
2. Page decode: post 51 is the decoder's first pick and is not selected at all.
3. Exploration at the published temperature and `topK`: post 51 is drawn for place 50 and is not selected. Post 50 is. -/
theorem membership_lost :
    ((∃ memory, Examples.cutDecode.run = .posts memory (51 :: List.range' 1 49)) ∧
      Examples.cutDecode.ids (Examples.cutDecode.order.take 50) = 51 :: (List.range' 1 48 ++ [50]) ∧
      Examples.cutDecode.decode = true ∧ Examples.cutDecode.explore = false) ∧
    ((∃ memory, Examples.cutPick.run = .posts memory (List.range' 1 50)) ∧ Examples.cutPick.ids (Examples.cutPick.order.take 1) = [51] ∧
      Examples.cutPick.decode = true ∧ Examples.cutPick.explore = false) ∧
    ((∃ memory, Examples.cutExplore.run = .posts memory (List.range' 1 50)) ∧
      Examples.cutExplore.ids (Examples.cutExplore.order.take 50) = List.range' 1 49 ++ [51] ∧
      Examples.cutExplore.decode = false ∧ Examples.cutExplore.explore = true) :=
  ⟨⟨Examples.cut_decode.1, Examples.cut_decode.2.1, rfl, rfl⟩, ⟨Examples.cut_pick.1, Examples.cut_pick.2, rfl, rfl⟩,
    ⟨Examples.cut_explore.1, Examples.cut_explore.2, rfl, rfl⟩⟩

/-- `order` in `membership_lost` is the chosen order of `rerankers`. -/
theorem order_is_chosen (c : Examples.Case) (h : Clean Examples.model (scores c.posts)) : c.order = c.world.pageOrder c.knobs c.posts :=
  (Examples.order_eq h).symm

/-- The hypotheses of `rerankers` hold for every one of these requests, so they are not empty and the counterexamples are not outside them. -/
theorem cases_apply (c : Examples.Case) (h : c.posts.length < c.room) (hs : c.posts.length < 2 ^ 64) (r : TopKProof.Request Float) :
    Setting c.world c.fields c.params c.knobs c.posts ∧ Selects c.world (Examples.selector c.room) r (fun _ => 0) c.posts :=
  ⟨⟨Examples.laws, kernel_contracts.2.1, kernel_contracts.2.2, Examples.blank c, Examples.asks c, h, hs⟩, ⟨rfl, Examples.selects c.room r, h⟩⟩

/-- **Edge cases, run by the kernel**: the list after both scorers, and what is selected.
1. A missing score and negative infinity are a tie, so a pick may not be selected first.
2. A pick that is for the carousel only takes the best score and is not selected.
3. A NaN can make the sort panic.
4. Exploration treats a missing score as 0, although it ranks last. So it can beat a negative one.
5. With an infinite score every weight is NaN. The best post ends up last of the pool whatever is drawn, and the recorded probabilities are NaN.
6. A draw of exactly 0 takes the first post even if its weight is 0.
7. Once only negative infinity is left to draw, the weights are NaN too. -/
theorem edge_cases : (Examples.decode [Examples.post 1 none, Examples.post 2 (some (-Examples.inf)) (some 0)]).run =
      .posts [Examples.seen 1 (some (-Examples.inf)), Examples.seen 2 none] [1, 2] ∧
    (Examples.decode [Examples.post 1 (some 3), Examples.post 2 (some 2), Examples.post 3 (some 1) (some 0) true]).run =
      .posts [Examples.seen 1 (some 2), Examples.seen 2 (some 1), Examples.seen 3 (some 3)] [1, 2] ∧
    (Examples.decode [Examples.post 1 (some 1) (some 0), Examples.post 2 (some Examples.nan), Examples.post 3 (some 2)]).run = .panicked ∧
    (Examples.explore [Examples.post 1 (some (-1)), Examples.post 2 none]).run =
      .posts [Examples.seen 1 none (some 1), Examples.seen 2 (some (-1)) (some 1)] [2, 1] ∧
    (Examples.explore [Examples.post 1 (some Examples.inf), Examples.post 2 (some 2), Examples.post 3 (some 1)]).run =
      .posts [Examples.seen 1 (some 1) (some Examples.nan), Examples.seen 2 (some 2) (some Examples.nan), Examples.seen 3 (some Examples.inf) (some Examples.nan)] [3, 2, 1] ∧
    (Examples.explore [Examples.post 1 (some (-1)), Examples.post 2 none] 0).run =
      .posts [Examples.seen 1 (some (-1)) (some 0), Examples.seen 2 none (some 1)] [1, 2] ∧
    (Examples.explore [Examples.post 1 (some 1), Examples.post 2 (some (-Examples.inf)), Examples.post 3 (some (-Examples.inf))]).run =
      .posts [Examples.seen 1 (some 1) (some 1), Examples.seen 2 (some (-Examples.inf)) (some Examples.nan), Examples.seen 3 (some (-Examples.inf)) (some Examples.nan)] [1, 2, 3] :=
  ⟨Examples.missing_run, Examples.carousel_run, Examples.nan_run, Examples.missing_wins, Examples.infinite_run, Examples.zero_draw, Examples.all_low_run⟩

/-! ## 5. Cached posts -/

/-- `has_cached_posts` changes the label of one metric and nothing else. -/
theorem cache_changes_a_label (b : Bool) : W.pageOrder { k with cached := b } cs = W.pageOrder k cs := rfl

/-- **Decoding a decoded page again changes nothing** if no two scores are equal. A cached post keeps its slot. -/
theorem decode_twice (H : FloatLaws W.fm) (hc : Clean W.fm (scores cs)) (hd : Distinct W.fm (scores cs))
    (d : Dealt W.fm cs cs' by_ (decodeOrder by_ (slots cs))) {by' : List Nat} {cs2 : List (Cand F)} (d' : Dealt W.fm cs' cs2 by' (decodeOrder by' (slots cs'))) :
    scores cs2 = scores cs' := by
  have hc' := clean_perm d.multiset hc
  have hd' : Distinct W.fm (scores cs') := (d.multiset.symm.pairwise_iff (fun h h' => h ⟨h'.2, h'.1⟩)).mp hd
  have ds := d.descends H hc
  have no : (decodeOrder by_ (slots cs)).Nodup := d.moved.nodup_iff.mpr d.sorted.nodup
  have lt : ∀ i ∈ decodeOrder by_ (slots cs), i < (scores cs').length := fun i m => by
    simpa [scores, d.length] using d.sorted.lt i (d.moved.mem_iff.mp m)
  have o : (decodeOrder by_ (slots cs)).Pairwise fun a b => ixLE W.fm (scores cs') a b = true := by
    refine (ds.and (List.nodup_iff_pairwise_ne.mp no)).imp_of_mem fun {i j} mi mj g => ?_
    rw [ixLE_iff H hc' (lt i mi) (lt j mj)]
    refine ⟨g.1, fun h => ?_⟩
    have at_ : ∀ {i}, (h : i < (scores cs').length) → scoreAt (scores cs') i = (scores cs')[i] := fun h => by simp [scoreAt, h]
    rcases Nat.lt_trichotomy i j with x | x | x
    · omega
    · omega
    · exact absurd ⟨at_ (lt i mi) ▸ at_ (lt j mj) ▸ g.1, at_ (lt i mi) ▸ at_ (lt j mj) ▸ h⟩ ((List.pairwise_iff_getElem.mp hd') j i (lt j mj) (lt i mi) x)
  have e : by' = decodeOrder by_ (slots cs) := by
    rw [d'.sorted.clean hc']
    refine (ordered_unique H hc' lt ?_ o (ranks_ordered H hc')).symm
    exact (d.moved.trans d.sorted.perm).trans ((show (scores cs).length = (scores cs').length by simp [scores, d.length]) ▸ (ranks_perm W.fm (scores cs')).symm)
  have r : decodeOrder by' (slots cs') = by' := by
    rw [d.slots, e]
    unfold decodeOrder
    congr 1
    rw [List.filter_append]
    have a : (picked (slots cs)).filter (fun i => !(picked (slots cs)).contains i) = [] := List.filter_eq_nil_iff.mpr fun i m => by simp [m]
    rw [a, List.nil_append, List.filter_filter]
    simp
  rw [d'.scores, r, deal_same]

/-! ## 6. The published switches -/

/-- **With the published defaults neither scorer runs**, so the list stays exactly as it was. The other two defaults are 0.2 and 64. -/
theorem off_by_default (O : Outside F) (st : Val F) (t : Past F) (h : assoc "params" fs = some (.struct "Params" (published W.fm)))
    (hb : assoc "has_cached_posts" fs = some (.bool k.cached)) :
    Asks fs (published W.fm) { cached := k.cached, decode := false, explore := false, temperature := W.fm.lit 2 1, topK := 64 } ∧
    W.decodeTurn O fs st cs t = .ok (.list (cs.map Cand.enc)) t ∧ W.exploreTurn O fs st cs t = .ok (.list (cs.map Cand.enc)) t := by
  have a : Asks fs (published W.fm) { cached := k.cached, decode := false, explore := false, temperature := W.fm.lit 2 1, topK := 64 } := by
    refine ⟨h, hb, ?_, ?_, ?_, ?_⟩ <;> rw [published_eq] <;> rfl
  exact ⟨a, by rw [decodeTurn_eq W O a]; rfl, by rw [exploreTurn_eq W O a]; rfl⟩

/-! ## 7. Altered texts -/

/-- **The theorems depend on the texts.** With one change, the slots are ignored, the scores do not move, the scorer panics, a decoded page is
explored, the scores go to other posts, or a post without weight is not drawn. -/
theorem changed_texts :
    Changed.runWith Changed.page (top := Edited.ignoreSlots) = .posts [Examples.seen 1 (some 1), Examples.seen 2 (some 3), Examples.seen 3 (some 2)] [2, 3, 1] ∧
    Changed.runWith Changed.page (top := Edited.keepScores) = .posts [Examples.seen 1 (some 3), Examples.seen 2 (some 2), Examples.seen 3 (some 1)] [1, 2, 3] ∧
    Changed.runWith Changed.page (top := Edited.repeatPicks) = .panicked ∧
    Changed.explored Changed.three Edited.wrongPlace ≠ Changed.explored Changed.three Src.exploreTopK ∧
    Changed.places (Examples.explore [] 0) Edited.strictDraw [-1, 0] = [1, 0] :=
  ⟨Changed.ignore_slots, Changed.keep_scores, Changed.repeat_picks, by rw [Changed.wrong_place.1, Changed.wrong_place.2]; decide +kernel, Changed.strict_draw.2⟩
end PageRerank
