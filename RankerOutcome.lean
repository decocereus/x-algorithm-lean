import OutcomeProof.Heard
import OutcomeProof.Changed

/-!
# `VMRanker::score` keeps every candidate

`home-mixer/scorers/vm_ranker.rs` gives each post its final score. It first computes local scores, then asks a remote ranker, and
merges the reply by post id. The kernel parses the exact text of `score`, `rank`, `rank_with_cached_critic`, `local_scores`,
`slate_contexts` and `update`, and of `Scorer::run` and `update_all` around them. The theorems are about running those texts.

* `score_source`: the parsed `score` computes `OutcomeProof.scoreM`, for any reply, error, panic or silence of the services.
* `no_candidate_lost`: whatever a returning call was told, the list has the same posts in the same order, and every one has a score and
  a weighted score. `Kept` says for each post where they come from.
* `reply_used`: the reply behind those scores is the attached one, or what the last service call of this very run gave.
* `returns_if_answered`: if every service answers, if only with an error, the stage returns such a list.
* `silence_is_not_loss`: if the ranker never answers, `score` never returns. No post is dropped, but no feed comes back either. In the
  release this is bounded by client timeouts, which are outside these texts.
* `failure_keeps_local`: if every ranker call fails and the cached critic is no use, every post keeps its local score.
* `missing_keeps_local`, `repeated_id`, `strangers_ignored`, `last_row_wins`: how the merge treats missing, repeated and extra rows.
* `cached_score`, `multiplicative_rescores`: a cached weighted score is the local one, unless the value model multiplies.
* `cached_critic`: a good answer is used, and then the ranker is not called. With any bad answer, or nothing to send, it is.
* `attached_reply`: a reply that Phoenix already attached is merged, and nobody is asked.
* `default_example`: a request with the declared switches, for which any reply of the ranker is merged or, if it is an error, replaced.
* `at_defaults`: the declared switches never try the cached critic and call the ranker once.
* `any_scorer`, `stage_keeps_ids`: `Scorer::run` and `update_all` keep the posts for *every* scorer, even one that returns a list of the
  wrong length. So the parsed `score` stage of `StageRunner` keeps them too.
* `examples`, `changed_texts`: the kernel runs the texts, and texts with one change, on made-up answers.

What a service answers is arbitrary. Nothing here says which scores the real ranker sends. A NaN or a zero goes through unchecked:
see `OutcomeProof/Examples.lean`. `OutcomeProof/Semantics.lean` defines what the pieces of Rust mean. `checks/RankerOutcome.py`
compares it with rustc on samples, and it is not proved against Rust. `notes/RankerOutcome.md` has the limits.
-/
namespace RankerOutcome
open OutcomeProof
open Bridge (Rs Val FloatModel assoc)
variable {F : Type} {O : Outside F} {b : Built} {q : Req F} {cs : List (Cand F)} {p : ColdProof.Switches F} {k : Knobs F}

/-- What the theorems assume. All of it is about types and ranges: the order of floats, the range of a draw, `i32` counts, and that each
switch is in the table with the type it declares. -/
structure Setting (O : Outside F) (q : Req F) (cs : List (Cand F)) (p : ColdProof.Switches F) (k : Knobs F) : Prop where
  laws : ColdProof.Laws O.cold
  cold : ColdProof.Table q.base.params p
  knobs : Reads q.base.params k
  counts : ColdProof.Counts (cs.map Cand.full)

/-- What is known about the scores after the cold start. The first line is that there is one for each post. -/
abbrev Local (O : Outside F) (q : Req F) (cs : List (Cand F)) (p : ColdProof.Switches F) (o : ColdProof.Outcome F) : Prop :=
  ColdStartSelection.Contract O.cold p q.full (cs.map Cand.full) (cs.map (weigh O q)) o

theorem scored_each {o : ColdProof.Outcome F} (c : Local O q cs p o) : o.scores.length = cs.length := by
  simpa using ColdStartSelection.Contract.length c

/-! ## 1. The text -/

/-- **The parsed `score`, for every outside and every past.** -/
theorem score_source (S : Setting O q cs p k) (b : Built) (t : Past F) : ∃ o t', Local O q cs p o ∧
    scoreFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t =
      ((fun out => .list (out.map fun c => okV c.enc)) <$> scoreM O b q k cs o) { t with tick := t' } :=
  score_run O S.laws b q S.cold S.knobs cs S.counts t

/-! ## 2. Nothing is lost -/

/-- `cs'` is `cs` after the stage, for a reply `r` or none. -/
structure Kept (O : Outside F) (q : Req F) (cs : List (Cand F)) (o : ColdProof.Outcome F) (r : Option (List (Row F))) (cs' : List (Cand F)) : Prop where
  length : cs'.length = cs.length
  /-- Each place has the same post, with all fields that are not scores, and the scores that `At` describes. -/
  each : ∀ i c, cs[i]? = some c → ∃ c', cs'[i]? = some c' ∧ Same c c' ∧ At O q cs o r i c c'

theorem Kept.ids {o : ColdProof.Outcome F} {r : Option (List (Row F))} {cs' : List (Cand F)} (h : Kept O q cs o r cs') : cs'.map Cand.id = cs.map Cand.id := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases e : cs[i]? with
  | none =>
    have : cs'[i]? = none := by rw [List.getElem?_eq_none_iff] at e ⊢; rw [h.length]; exact e
    rw [this]
  | some c =>
    obtain ⟨c', e', s, -⟩ := h.each i c e
    rw [e']; show some c'.id = some c.id
    unfold Cand.id; rw [s.post]

/-- Every post has both scores. -/
theorem Kept.scored {o : ColdProof.Outcome F} {r : Option (List (Row F))} {cs' : List (Cand F)} (h : Kept O q cs o r cs') :
    ∀ c' ∈ cs', (∃ s, c'.score = some s) ∧ ∃ w, c'.weighted = some w := by
  intro c' m
  obtain ⟨i, lt, e⟩ := List.mem_iff_getElem.mp m
  have lt' : i < cs.length := by rw [← h.length]; exact lt
  obtain ⟨c1, e1, -, a⟩ := h.each i cs[i] (List.getElem?_eq_getElem lt')
  have : c1 = c' := by rw [List.getElem?_eq_getElem lt, e] at e1; exact (Option.some.inj e1).symm
  subst this
  obtain ⟨s, -, x⟩ := a.score
  exact ⟨⟨_, x⟩, _, a.weighted⟩

theorem kept_answer {o : ColdProof.Outcome F} (len : o.scores.length = cs.length) (ls : List (Label F)) (r : Option (List (Row F))) :
    Kept O q cs o r (List.zipWith Cand.keep cs (answer O q cs o ls r)) where
  length := by simp [answer_length]
  each i c h := by
    obtain ⟨x, hx, a⟩ := answer_at q len ls r h
    exact ⟨c.keep x, by simp [List.getElem?_zipWith, h, hx], keep_same c x, ⟨a.score, a.weighted, a.lift, a.slate, a.negative⟩⟩

/-- The parsed `Scorer::run`, `score`, `update_all` and `update` together. `st` is the stage name, which is only logged. -/
abbrev stage (O : Outside F) (b : Built) (q : Req F) (cs : List (Cand F)) (st : Val F) : M F (Val F) :=
  stageFn O (scoreFn O) (updateFn O Src.update) b.enc q.enc st (cs.map Cand.enc)

/-- **No candidate is lost.** The stage cannot be `stuck`. If it returns, the posts are the same, in the same order, and each has a score
for one of the reasons in `At`: a row of the reply, or its local score. -/
theorem no_candidate_lost (S : Setting O q cs p k) (b : Built) (st : Val F) (t : Past F) : ∃ o, Local O q cs p o ∧
    (stage O b q cs st t).Sat fun v => ∃ cs' r, v = .list (cs'.map Cand.enc) ∧ Kept O q cs o r cs' := by
  obtain ⟨o, t', c, run⟩ := stage_run b q S.laws S.cold S.knobs S.counts st t
  refine ⟨o, c, ?_⟩
  unfold stage
  rw [run]
  have en := scoreM_ensures O b q k cs o { t with tick := t' }
  refine sat_map ?_
  cases e : scoreM O b q k cs o { t with tick := t' } <;> rw [e] at en
  · obtain ⟨ls, r, rfl⟩ := en; exact ⟨_, r, rfl, kept_answer (scored_each c) ls r⟩
  · trivial
  · trivial
  · exact en

/-- **If every service answers, the stage returns**, and with every post. An answer may be an error, an empty reply or nonsense. -/
theorem returns_if_answered (S : Setting O q cs p k) (A : O.Answers) (b : Built) (st : Val F) (t : Past F) :
    ∃ o r cs' t', Local O q cs p o ∧ stage O b q cs st t = .ok (.list (cs'.map Cand.enc)) t' ∧ Kept O q cs o r cs' := by
  obtain ⟨o, t', c, run⟩ := stage_run b q S.laws S.cold S.knobs S.counts st t
  obtain ⟨out, h', e, -⟩ := scoreM_returns b q k cs A o { t with tick := t' }
  have en := scoreM_ensures O b q k cs o { t with tick := t' }
  rw [e] at en
  obtain ⟨ls, r, rfl⟩ := en
  refine ⟨o, r, _, h', c, ?_, kept_answer (scored_each c) ls r⟩
  unfold stage
  rw [run]
  show M.bind _ _ _ = _
  unfold M.bind
  rw [e]; rfl

/-- **The reply is a real one.** `no_candidate_lost` says that some reply explains the scores. It is the one attached to the first post.
Without that it is what `Heard` says: the rows that DNS, xDS or the cached critic gave when the last service was called in this run, or
none after an error of the ranker. -/
theorem reply_used (S : Setting O q cs p k) (b : Built) (st : Val F) (t : Past F) : ∃ o, Local O q cs p o ∧
    ∀ v t', stage O b q cs st t = .ok v t' → ∃ cs' r, v = .list (cs'.map Cand.enc) ∧ Kept O q cs o r cs' ∧
      match cs.head?.bind (·.attached) with
      | some rows => r = some rows
      | none => Heard O q k t.calls r t'.calls := by
  obtain ⟨o, t0, c, run⟩ := stage_run b q S.laws S.cold S.knobs S.counts st t
  refine ⟨o, c, fun v t' e => ?_⟩
  unfold stage at e
  rw [run] at e
  obtain ⟨out, h1, e1, e2⟩ := bind_ok (f := fun out => pure (Val.list ((List.zipWith Cand.keep cs out).map Cand.enc))) e
  cases e2
  obtain ⟨ls, r, rfl, told⟩ := scoreM_told e1
  exact ⟨_, r, rfl, kept_answer (scored_each c) ls r, told⟩

/-! ## 3. Failure and silence -/

/-- **If the ranker fails, every post keeps its local score**: the one after the cold start. `Failing` covers xDS, DNS and all four ways in
which the cached critic can be of no use. -/
theorem failure_keeps_local (S : Setting O q cs p k) (f : Failing O q k) (att : cs.head?.bind (·.attached) = none) (b : Built) (st : Val F)
    (t : Past F) : ∃ o, Local O q cs p o ∧ (stage O b q cs st t).Sat fun v => ∃ cs', v = .list (cs'.map Cand.enc) ∧ Kept O q cs o none cs' ∧
      ∀ (i : Nat) (c' : Cand F), cs'[i]? = some c' → c'.score = o.scores[i]? := by
  obtain ⟨o, t', c, run⟩ := stage_run b q S.laws S.cold S.knobs S.counts st t
  refine ⟨o, c, ?_⟩
  unfold stage
  rw [run]
  have en := scoreM_failing (b := b) f att o { t with tick := t' }
  refine sat_map ?_
  cases e : scoreM O b q k cs o { t with tick := t' } <;> rw [e] at en
  · obtain ⟨ls, rfl⟩ := en
    have kept := kept_answer (O := O) (q := q) (scored_each c) ls none
    refine ⟨_, rfl, kept, fun i c' h => ?_⟩
    have lt : i < cs.length := by rw [← kept.length]; exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨c1, e1, -, a⟩ := kept.each i cs[i] (List.getElem?_eq_getElem lt)
    rw [h] at e1; cases e1
    obtain ⟨s, h1, h2⟩ := a.score
    rw [h1, h2]; rfl
  · trivial
  · trivial
  · exact en

/-- **A ranker that never answers.** Without xDS and without the cached critic, `score` then never returns. Nothing in these texts limits
the wait. -/
theorem silence_is_not_loss (S : Setting O q cs p k) (nox : b.xds = false) (w : wants O q k = false) (att : cs.head?.bind (·.attached) = none)
    (others : (∀ vs l, ∃ a, O.topics vs l = .gave a) ∧ (∀ vs l, ∃ a, O.labels vs l = .gave a) ∧ (∀ vs l, ∃ a, O.build vs l = .gave a) ∧
      ∀ vs l, ∃ a, O.recent vs l = .gave a)
    (silent : ∀ vs l, O.dns vs l = .silent) (st : Val F) (t : Past F) : ∃ t', stage O b q cs st t = .never t' := by
  obtain ⟨o, t0, c, run⟩ := stage_run b q S.laws S.cold S.knobs S.counts st t
  unfold stage
  rw [run]
  obtain ⟨h1, e⟩ := scoreM_silent (b := b) (cs := cs) nox w att others silent o { t with tick := t0 }
  refine ⟨h1, ?_⟩
  show M.bind _ _ _ = _
  unfold M.bind
  rw [e]

/-! ## 4. The merge, row by row -/

/-- No row for this post: it keeps the local score. -/
theorem missing_keeps_local {rows : List (Row F)} {o : ColdProof.Outcome F} {i : Nat} {c x : Cand F} (h : At O q cs o (some rows) i c x)
    (miss : ∀ r ∈ rows, r.id ≠ c.id) : x.score = o.scores[i]? ∧ x.weighted = some (weigh O q c) := by
  have e : rowAt cs (some rows) i c = none := by
    unfold rowAt; simp only [lastRow_none.mpr miss, ite_self]
  obtain ⟨s, a, b⟩ := h.score
  have w := h.weighted
  rw [e] at b w
  exact ⟨by rw [a, b], w⟩

/-- **A second post with the same id gets no row**, even if there is one. It keeps its local score and is counted as missing. -/
theorem repeated_id {rows : List (Row F)} {o : ColdProof.Outcome F} {i j : Nat} {c d x : Cand F} (h : At O q cs o (some rows) i c x)
    (lt : j < i) (e : cs[j]? = some d) (same : d.id = c.id) : x.score = o.scores[i]? := by
  have m : c.id ∈ (cs.take i).map Cand.id := by
    rw [← same]
    exact List.mem_map_of_mem (List.mem_of_getElem? (i := j) (by rw [List.getElem?_take]; simp [lt, e]))
  have n : rowAt cs (some rows) i c = none := by unfold rowAt; simp only [m, ite_true]
  obtain ⟨s, a, b⟩ := h.score
  rw [n] at b
  rw [a, b]

/-- **The first post with an id takes the last row with it.** The score is what the row says, whatever number that is. -/
theorem last_row_wins {before after : List (Row F)} {r : Row F} {o : ColdProof.Outcome F} {i : Nat} {c x : Cand F}
    (h : At O q cs o (some (before ++ r :: after)) i c x) (id : r.id = c.id) (last : ∀ r' ∈ after, r'.id ≠ c.id)
    (first : c.id ∉ (cs.take i).map Cand.id) : x.score = some r.score ∧ x.weighted = some (r.weighted.getD (weigh O q c)) := by
  have l : lastRow (before ++ r :: after) c.id = some r := by
    unfold lastRow
    have : after.reverse.find? (·.id = c.id) = none := by simpa [List.find?_eq_none] using last
    simp [List.find?_append, this, id]
  have e : rowAt cs (some (before ++ r :: after)) i c = some r := by unfold rowAt; simp only [first, ite_false, l]
  obtain ⟨s, -, b⟩ := h.score
  have w := h.weighted
  rw [e] at b w
  exact ⟨b, w⟩

/-- Rows for ids that nobody asked about change nothing. -/
theorem strangers_ignored (rows more : List (Row F)) (h : ∀ r ∈ more, ∀ c ∈ cs, r.id ≠ c.id) {i : Nat} {c : Cand F} (e : cs[i]? = some c) :
    rowAt cs (some (rows ++ more)) i c = rowAt cs (some rows) i c := by
  have n : more.reverse.find? (·.id = c.id) = none := by
    simpa [List.find?_eq_none] using fun r m => h r m c (List.mem_of_getElem? e)
  unfold rowAt lastRow
  simp only [List.reverse_append, List.find?_append, n, Option.none_or]

/-! ## 5. Cached scores -/

/-- **In additive mode a cached weighted score is the local score.** The value model is not asked. -/
theorem cached_score {c : Cand F} {x : F} (m : O.multiplicative q.enc = false) (h : c.weighted = some x) : weigh O q c = x := by
  unfold weigh; rw [h]; simp [m]

/-- In multiplicative mode, or without a cached score, the value model computes it. -/
theorem multiplicative_rescores {c : Cand F} (h : O.multiplicative q.enc = true ∨ c.weighted = none) : weigh O q c = O.value q.enc c.enc := by
  unfold weigh
  rcases h with h | h
  · cases c.weighted <;> simp [h]
  · rw [h]

/-! ## 6. The cached critic and an attached reply -/

/-- **The cached critic.** It is wanted only for a request that reuses cached scores with two switches on and a positive eta. Then there are
three cases: nothing to send, an answer that can be used, and one that cannot. Only the second skips the ranker. -/
theorem cached_critic (req : Val F) (h : Past F) :
    (wants O q k = false → replyM O b q k req h = rankM O b q k req h) ∧
    (wants O q k = true → (b.phoenix = false ∨ q.blob.filter (!·.isEmpty) = none) →
      replyM O b q k req h = rankM O b q k req (h.note "cached_blob_miss")) ∧
    (wants O q k = true → b.phoenix = true → ∀ blob, q.blob = some blob → blob ≠ [] →
      (∀ r rows, O.phoenix (predictArgs O q k req blob) (h.note "cached_sent").calls = .gave (.ok (some r)) → r.error = "" ∧ r.bytes ≠ [] →
        O.decode r.bytes = some rows → replyM O b q k req h =
          .ok (.ok rows) (((h.note "cached_sent").and "predict" (predictArgs O q k req blob)).note "cached_used")) ∧
      ∀ a, O.phoenix (predictArgs O q k req blob) (h.note "cached_sent").calls = .gave a → Useless O a →
        ∃ why, why ∈ ["cached_rpc_error", "cached_missing", "cached_error", "cached_decode_error"] ∧ replyM O b q k req h =
          rankM O b q k req (((h.note "cached_sent").and "predict" (predictArgs O q k req blob)).note why)) :=
  ⟨fun w => congrFun (critic_unwanted w req) h, fun w e => critic_nothing w e req h, fun w p _ hb n =>
    ⟨fun _ _ sent g d => critic_used w p hb n req h sent g d, fun _ sent u => critic_unused w p hb n req h sent u⟩⟩

/-- **A reply that Phoenix attached to the first post is merged for all**, and the only calls are metrics. It always returns. -/
theorem attached_reply {rows : List (Row F)} (att : cs.head?.bind (·.attached) = some rows) (o : ColdProof.Outcome F) (h : Past F) :
    ∃ h', scoreM O b q k cs o h = .ok (answer O q cs o [] (some rows)) h' ∧
      count "rank" h' = count "rank" h ∧ count "predict" h' = count "predict" h ∧ count "post_labels" h' = count "post_labels" h := by
  obtain ⟨h', e, -, c⟩ := attached_run (O := O) (b := b) (q := q) (k := k) att o h
  refine ⟨h', e, ?_⟩
  unfold count
  rcases c with c | ⟨n, c⟩ <;> rw [c] <;> simp [Past.note, Past.and, List.countP_append]

/-! ## 7. The declared defaults -/

/-- The table that the parsed `param!` declarations give. -/
def declared (O : Outside F) : List (String × Val F) := ColdStartSelection.defaults O.cold ++
  [Src.enableRanking, Src.enableRankerVmRank, Src.enableCachedCritic, Src.pageDecodeEta, Src.pageDecodePriorTau, Src.vmRankerEnableFallback,
   Src.vmRankerClusterId, Src.phoenixExperimentOverrides, Src.enablePageDecodeRerank, Src.enablePageRlExploration].map (ColdProof.defaultV O.cold)

def defaults (O : Outside F) : Knobs F where
  rankerVmRank := false
  cachedCritic := false
  fallback := false
  eta := O.cold.fm.lit 0 1
  tau := O.cold.fm.lit 2 1
  cluster := .str "Experiment1"
  overrides := .str ""

/-- **At the declared defaults**: the switches have these values, this scorer is on and the two later ones that change `score` are off. The
cached critic is never tried, and one request calls the ranker exactly once. If that call fails there is no second try. -/
theorem at_defaults (O : Outside F) (b : Built) (q : Req F) (d : q.base.params = declared O) :
    ColdProof.Table q.base.params (ColdStartSelection.published O.cold.fm) ∧ Reads q.base.params (defaults O) ∧
    callFn (OutcomeProof.base O []) Src.enable [b.enc, q.enc] = pure (.bool true) ∧
    assoc "EnablePageDecodeRerank" q.base.params = some (.bool false) ∧ assoc "EnablePageRlExploration" q.base.params = some (.bool false) ∧
    (∀ req, replyM O b q (defaults O) req = rankM O b q (defaults O) req) ∧
    ∀ req h h' a, rankM O b q (defaults O) req h = .ok a h' → count "rank" h' = count "rank" h + 1 := by
  have on : assoc "EnableRanking" q.base.params = some (.bool true) := by rw [d]; rfl
  refine ⟨?_, ?_, enable_run O b q on, by rw [d]; rfl, by rw [d]; rfl, fun req => critic_unwanted ?_ req, fun req h h' a e => ?_⟩
  · rw [d]; constructor <;> first | rfl | simp [ColdStartSelection.published]
  · rw [d]; constructor <;> rfl
  · unfold wants defaults; simp
  · rcases rank_calls b q (defaults O) e with e | ⟨e, -⟩
    · exact e
    · cases e

/-- So the theorems apply to every request with these switches. -/
theorem setting_at_defaults (laws : ColdProof.Laws O.cold) (d : q.base.params = declared O) (counts : ColdProof.Counts (cs.map Cand.full)) :
    Setting O q cs (ColdStartSelection.published O.cold.fm) (defaults O) :=
  let ⟨a, b, _⟩ := at_defaults O ⟨false, false⟩ q d
  ⟨laws, a, b, counts⟩

/-- There is such a request, with 64-bit floats and two posts of one id. -/
theorem setting_example : ∃ (O : Outside Float) (q : Req Float) (cs : List (Cand Float)), cs.map Cand.id = [1, 2, 2] ∧
    Setting O q cs (ColdStartSelection.published O.cold.fm) (defaults O) := by
  let O := ({ posts := [] } : Examples.Case).outside
  refine ⟨O, { base := { params := declared O } }, [Examples.aged 1, Examples.aged 2, Examples.aged 2], rfl,
    setting_at_defaults (ColdStartSelection.calm64 _ _).laws rfl ?_⟩
  intro c m f e
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> cases e <;> decide

/-- **All of it at once, at the declared switches.** The ranker may give any rows or any error `d`. The stage returns three posts, two of them
with one id, and their scores come from `d`, or are local if it is an error. So the hypotheses above can be met together. -/
theorem default_example (d : Except (Val Float) (List (Row Float))) (st : Val Float) (t : Past Float) :
    let O := ({ posts := [], dns := .gave d, xds := .gave d } : Examples.Case).outside
    let q : Req Float := { base := { params := declared O } }
    let cs := [Examples.aged 1, Examples.aged 2, Examples.aged 2]
    ∃ o cs' t', Local O q cs (ColdStartSelection.published O.cold.fm) o ∧ stage O ⟨false, false⟩ q cs st t = .ok (.list (cs'.map Cand.enc)) t' ∧
      Kept O q cs o d.toOption cs' ∧ cs'.map Cand.id = [1, 2, 2] := by
  intro O q cs
  have S : Setting O q cs (ColdStartSelection.published O.cold.fm) (defaults O) := by
    refine setting_at_defaults (ColdStartSelection.calm64 _ _).laws rfl ?_
    intro c m f e
    simp only [cs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> cases e <;> decide
  have A : O.Answers := by constructor <;> intro _ _ <;> exact ⟨_, rfl⟩
  obtain ⟨_, _, _, t', _, run, _⟩ := returns_if_answered S A ⟨false, false⟩ st t
  obtain ⟨o, c, used⟩ := reply_used S ⟨false, false⟩ st t
  obtain ⟨cs', r, e, kept, heard⟩ := used _ _ run
  have h : Heard O q (defaults O) t.calls r t'.calls := heard
  have same : r = d.toOption := by
    generalize t'.calls = all at h
    cases h with
    | dns _ _ x => cases x; rfl
    | xds _ _ x => cases x; rfl
    | critic _ _ w => simp [wants, defaults] at w
    | dnsFailed _ _ x => cases x; rfl
    | xdsFailed _ _ _ x => cases x; rfl
  subst same
  exact ⟨o, cs', t', c, by rw [run, e], kept, kept.ids⟩

/-! ## 8. The other scorers, and the pipeline -/

/-- **`Scorer::run` and `update_all` keep every candidate for any scorer.** If its list has another length, all of it is thrown away and the
candidates stay as they are. -/
theorem any_scorer {A X : Type} (O : Outside F) (enc : A → Val F) (enc' : X → Val F) (score update : Fn F) (g : A → X → A) (self query st : Val F)
    (own : ∀ vs, ours (self :: vs) = true) (hu : ∀ a x, update [self, enc a, enc' x] = pure (enc (g a x))) (as : List A)
    (rs : List (Except (Val F) X)) (t t' : Past F) (run : score [self, query, .list (as.map enc)] t = .ok (.list (rs.map (result enc'))) t') :
    stageFn O score update self query st (as.map enc) t =
      .ok (.list ((if rs.length = as.length then List.zipWith (written g) as rs else as).map enc)) t' := by
  show M.bind _ _ t = _
  unfold M.bind
  rw [run_run O _ _ _ _ own, run]
  simp only [List.length_map]
  by_cases e : rs.length = as.length
  · simp only [e, ite_true]
    rw [update_all_run O enc enc' update g self hu, e, List.drop_length, List.append_nil]; rfl
  · simp only [e, ite_false]
    have m : (mismatch as.length rs.length : List (Val F)) =
        (List.replicate as.length (Except.error (.ctor "format!" [.str "Scorer length_mismatch expected={} got={}", usz as.length, usz rs.length]))).map
          (result enc') := by unfold mismatch; rw [List.map_replicate]; rfl
    have z : ∀ (as : List A) (e : Val F), List.zipWith (written g) as (List.replicate as.length (.error e)) = as := by
      intro as e
      induction as with
      | nil => rfl
      | cons a as ih => simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, ih]; rfl
    rw [m, update_all_run O enc enc' update g self hu, z]
    simp only [List.length_replicate, List.drop_length, List.append_nil]; rfl

/-- **No `update` of the five scorers writes the id.** Each parsed text only copies fields, and `tweet_id` is not one of them. -/
theorem updates_keep_id (O : Outside F) (text : Rs) (m : text ∈ [Src.update, Src.phoenixUpdate, Src.immersiveUpdate, Src.decodeUpdate, Src.exploreUpdate])
    (self c x : Val F) {h h' : Past F} {c' : Val F} (run : updateFn O text [self, c, x] h = .ok c' h') :
    fieldOf "tweet_id" c' = fieldOf "tweet_id" c := by
  obtain ⟨a, b, c1, d, e⟩ := updates_copy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · rw [a] at run; exact (copier_keeps O _ "tweet_id" (by decide) (by decide) self c x run).1
  · rw [b] at run; exact (copier_keeps O _ "tweet_id" (by decide) (by decide) self c x run).1
  · rw [c1] at run; exact (copier_keeps O _ "tweet_id" (by decide) (by decide) self c x run).1
  · rw [d] at run; exact (copier_keeps O _ "tweet_id" (by decide) (by decide) self c x run).1
  · rw [e] at run; exact (copier_keeps O _ "tweet_id" (by decide) (by decide) self c x run).1

/-- `update_all` as `any_scorer` shows it, for a scorer whose `update` keeps `key`. The pipeline's model has `none` for an error. -/
def WritesBack {Q C K I : Type} (key : C → I) (L : StageProof.Leaves Q C K) : Prop :=
  ∀ k, ∃ g : C → C → C, (∀ c x, key (g c x) = key c) ∧
    ∀ cs rs, L.scorerApply k cs rs = pure (List.zipWith (fun c (r : Option C) => r.elim c (g c)) cs rs ++ cs.drop rs.length)

/-- **The parsed `score` stage of the pipeline keeps the posts and their order**, for any scorers with such an `update_all`, whatever
their `run` returns. -/
theorem stage_keeps_ids {Q C K I : Type} (G : StageProof.World Q C K) (L : StageProof.Leaves Q C K) (h : StageProof.Answers G L) (key : C → I)
    (w : WritesBack key L) (query : Q) (cs : List C) :
    StageRunner.Ensures (StageProof.run G StageProof.Src.score [.self, .query query, .cands cs]) fun a =>
      ∃ cs' : List C, a.1 = .cands cs' ∧ cs'.map key = cs.map key := by
  have step : ∀ (ks : List K) (cs : List C), StageRunner.Ensures (ks.foldlM (L.scoreStep query) cs) fun cs' => cs'.map key = cs.map key := by
    intro ks
    induction ks with
    | nil => intro cs; exact .pure rfl
    | cons k ks ih =>
      intro cs
      rw [List.foldlM_cons]
      refine .bind (fun cs' => cs'.map key = cs.map key) ?_ fun cs' e h a t r => (ih cs' h a t r).trans e
      refine .bind _ (.any _) fun rs _ => .call _ ?_
      obtain ⟨g, keep, e⟩ := w k
      rw [e]
      refine .pure ?_
      rw [List.map_append, List.map_drop]
      clear e
      induction cs generalizing rs with
      | nil => cases rs <;> rfl
      | cons c cs ih => cases rs with
        | nil => rfl
        | cons r rs =>
          simp only [List.zipWith_cons_cons, List.map_cons, List.length_cons, List.drop_succ_cons, List.cons_append, ih]
          cases r <;> simp [keep]
  rw [StageProof.score_source G L h]
  have all : StageRunner.Ensures (L.score query cs) fun cs' => cs'.map key = cs.map key := by
    unfold StageProof.Leaves.score
    exact .bind _ (.any _) fun _ _ => .bind _ (.any _) fun ks _ => .bind _ (.any _) fun on _ => .bind _ (.any _) fun _ _ =>
      .bind _ (step on cs) fun r e => .bind _ (.any _) fun _ _ => .pure e
  unfold StageProof.gives
  exact .bind _ all fun r e => .pure ⟨r, rfl, e⟩

/-! ## 9. Examples and altered texts -/

/-- **On some requests, run by the kernel.** A reply with repeated, missing and extra ids; zero, negative, infinite and NaN scores, which all
pass; a failure; a ranker that never answers; and a critic that is used. The answers are made up. -/
theorem examples : Examples.uneven.run.posts = [Examples.seen 1 4 7, Examples.seen 2 5 6, Examples.seen 2 7 7, Examples.seen 9 7 7] ∧
    ({ posts := [Examples.aged 1, Examples.aged 2 (some 4)], dns := Examples.down } : Examples.Case).run.posts = [Examples.seen 1 7 7, Examples.seen 2 4 4] ∧
    ({ posts := [Examples.aged 1], dns := .silent } : Examples.Case).run.how = .silent ∧
    Examples.critical.run.posts = [Examples.seen 1 9 4, Examples.seen 2 5 5] :=
  ⟨by rw [Examples.uneven_run], by rw [Examples.failed_run], by rw [Examples.silent_run], by rw [Examples.critic_run]⟩

/-- **The theorems depend on the texts.** With one change, a failure leaves posts without a score, a post without a row loses its score, or
every id becomes 0. `OutcomeProof.Changed` has seven such texts. -/
theorem changed_texts : (Changed.failed.with Edited.emptyOnError Src.update).posts = [(1, none, none), (2, none, some (Float.toBits 4))] ∧
    (Examples.uneven.with Edited.markMissing Src.update).posts = [Examples.seen 1 4 7, Examples.seen 2 5 6, (2, none, some (Float.toBits 7)), (9, none, some (Float.toBits 7))] ∧
    (Examples.uneven.with Src.score Edited.wrongId).posts.map (·.1) = [0, 0, 0, 0] :=
  ⟨by rw [Changed.empty_on_error], Changed.mark_missing, by rw [Changed.wrong_id]; rfl⟩
end RankerOutcome
