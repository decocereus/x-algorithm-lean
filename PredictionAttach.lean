import AttachProof.Ranked
import AttachProof.Changed
import AttachProof.Lone

/-!
# From Phoenix's answer to the posts

The first two scorers of the Phoenix candidate pipeline ask Phoenix and write its answer into the posts. This file runs the exact text of `enable`,
`score` and `update` in `phoenix_scorer.rs` and `immersive_video_scorer.rs`, of `Scorer::run` and `update_all`, and of the pipeline's
`score`, which decides who runs. The answers are arbitrary: a call may give anything, fail, panic or never come back.

* `phoenix_source`, `immersive_source`, `stage_source`, `pipeline_source`: the parsed texts compute `phoenixM`, `immersiveM` and `pairM`.
* `nothing_lost`: what comes back has the same posts in the same order. Only nine fields and `immersive_scores` can differ.
* `possible_results`: the full list of what the two can leave.
* `no_sequence_erases`, `sequence_never_erases`: if the request has no `scoring_sequence` the nine fields are **reset**, also in posts that had
  scores. That is `Ok`, not an error. A sequence without actions is a sequence, and with it nothing is reset.
* `off_keeps`, `failure_keeps`: if both scorers are off, or if every call to Phoenix fails, each post keeps what it had.
* `returns_if_answered`, `silence_gives_no_list`: when the stage comes back, and when it never does.
* `same_original`, `last_pick`, `no_pick`, `slot_of_pick`: a repost gets the values of the original, and what repeated or missing picks do.
* `existing_kept`, `asked_after_phoenix`: an immersive score that is there is never replaced, and who is asked about depends on what Phoenix
  wrote a moment before.
* `first_three`, `attached_ranking`: what `VMRanker` makes of it. A ranking that Phoenix attached is merged, and the ranker is not asked.
* `own_row_or_local`, `lone_repost`, `fallback_value`: a post gets the row with its own id or its local score, also a repost that is the only post.
* `ids_sent`, `ranker_answers`, `one_of_each`: which ids go to Phoenix and to the ranker, which come back from the published ranker, and that
  the repost filter leaves one post of each original.
* `original_rows_miss`, `own_rows_hit`: what follows if a ranking has only original ids, or only own ids. Which of the two Phoenix attaches is not published.
* `examples`, `sequence_examples`, `lone_examples`, `changed_texts`: the kernel runs the texts, and texts with one change, on made-up answers.

Nothing here says what the real Phoenix answers, or what a score does to the reach of a post. `AttachProof/Eval.lean` defines what the pieces
of Rust mean. `checks/PredictionAttach.py` compares it with rustc on samples, and it is not proved against Rust. `notes/PredictionAttach.md`
has the limits.
-/
namespace PredictionAttach
open AttachProof
open OutcomeProof (M Past Ensures Returns Reply Row Outside Knobs Built result count usz metric call)
open Bridge (Val assoc)
variable {F : Type} {A : Services F} {q : Query F} {k : Dials F} {ps : List (Post F)}

/-! ## 1. The texts -/

/-- **The parsed `PhoenixScorer::score`**, for every request and every outside. `Reads` says that the switches are in the table, with their types. -/
theorem phoenix_source (A : Services F) (r : Reads q.req.base.params k) (ps : List (Post F)) :
    phoenixFn A [phoenixV, q.enc, postsV ps] = (fun rs => .list (rs.map (result Post.enc))) <$> phoenixM A q k ps := phoenix_run A r ps

/-- **The parsed `ImmersiveVideoScorer::score`.** -/
theorem immersive_source (A : Services F) (r : Reads q.req.base.params k) (ps : List (Post F)) :
    immersiveFn A [immersiveV, q.enc, postsV ps] = (fun rs => .list (rs.map (result Post.enc))) <$> immersiveM A q k ps := immersive_run A r ps

/-- The parsed scorer stage with only these two scorers: `enable` of both, then `run`, `score`, `update_all` and `update` of each that is on. -/
abbrev stage (A : Services F) (q : Query F) (ps : List (Post F)) : M F (Val F) := pipelineFn A [] [pipelineV [], q.enc, postsV ps]

/-- **The stage is `pairM`.** -/
theorem stage_source (r : Reads q.req.base.params k) (ps : List (Post F)) : stage A q ps = postsV <$> pairM A q k ps := pipeline_two A r ps

/-- With any later scorers: these two run first, and the others get what they left. -/
theorem pipeline_source (r : Reads q.req.base.params k) (ps : List (Post F)) (more : List (String × Scorer F)) (later : List (Entry F))
    (h : ∀ e ∈ later, e.Known (("PhoenixScorer", phoenix A) :: ("ImmersiveVideoScorer", immersive A) :: more) q.enc) :
    pipelineFn A more [pipelineV (later.map Entry.value), q.enc, postsV ps] = (do
      let ps ← pairM A q k ps
      let c ← rounds q.enc (later.filter (·.on)) (postsV ps)
      let _ ← Lib.len c []
      pure c) := pipeline_run A r ps more later h

/-! ## 2. What the stage can leave -/

/-- **The full list of results.** From any past, a run of the parsed stage has a meaning. If it comes back, then Phoenix's scorer left one of
the four lists in `PhoenixLeaves`, and the immersive scorer made one of the four in `ImmersiveLeaves` of it. -/
theorem possible_results (r : Reads q.req.base.params k) (ps : List (Post F)) :
    Ensures (stage A q ps) fun v => ∃ mid out, v = postsV out ∧ PhoenixLeaves A q k ps mid ∧ ImmersiveLeaves A q k mid out := by
  rw [stage_source r]
  exact Ensures.map ((pairM_leaves A q k ps).mono fun out ⟨mid, h⟩ => ⟨mid, out, rfl, h⟩)

/-- **No post is lost, added or moved.** `Same` says that a post differs from the one before only in the nine fields and `immersive_scores`. -/
theorem nothing_lost (r : Reads q.req.base.params k) (ps : List (Post F)) :
    Ensures (stage A q ps) fun v => ∃ out, v = postsV out ∧ Kept ps out ∧ out.length = ps.length ∧ out.map Post.id = ps.map Post.id ∧
      out.map Post.original = ps.map Post.original :=
  (possible_results r ps).mono fun _ ⟨_, out, e, h, g⟩ => let K := h.kept.trans g.kept; ⟨out, e, K, K.1, K.ids, K.originals⟩

/-- **If everyone who is asked answers, the stage comes back.** An answer may be an error or nonsense. -/
theorem returns_if_answered (r : Reads q.req.base.params k) (R : A.Answers) (ps : List (Post F)) (t : Past F) :
    ∃ out t', stage A q ps t = .ok (postsV out) t' ∧ Kept ps out := by
  obtain ⟨v, t', e, -⟩ := (stage_source (A := A) r ps ▸ Returns.map (pairM_returns R ps) : Returns (stage A q ps) fun _ => True) t
  obtain ⟨out, rfl, K, -⟩ := ends_ok (nothing_lost r ps) e
  exact ⟨out, t', e, K⟩

/-- **If Phoenix never gives an answer, not even an error, there is no list at all**, whenever its scorer has something to ask. Nothing in
these texts limits the wait. -/
theorem silence_gives_no_list (r : Reads q.req.base.params k) (on : phoenixOn A q = true) (s : q.sequence ≠ none)
    (h : ∀ vs l a, A.predict vs l ≠ .gave a) (ps : List (Post F)) (t : Past F) : ∀ v t', stage A q ps t ≠ .ok v t' := by
  intro v t' e
  obtain ⟨_, _, _, x, -⟩ := ends_ok (possible_results r ps) e
  cases x with
  | off o => rw [on] at o; cases o
  | reset _ n => exact s n
  | failed _ _ e f => obtain ⟨vs, l, f⟩ := f; exact h _ _ _ f
  | written _ _ _ _ a f => obtain ⟨vs, l, f⟩ := f; exact h _ _ _ f

/-! ## 3. No sequence, off, or a failure -/

/-- A post with the nine fields as in `PostCandidate::default()`. -/
def reset (A : Services F) (p : Post F) : Post F := { p with marks := A.blank.marks }

/-- **Without a `scoring_sequence` the marks of every post are erased.** This is `None`: the lookup was off or failed. A viewer without history
is another case, see `sequence_never_erases`. The scorer is on, so its defaults are written over what the posts
had, for example over scores from the cache. Only the clock is read. The immersive scorer then asks about no post, because the
`video_open_score` that it looks for is gone. `d` says that a default `PhoenixScores` has none. -/
theorem no_sequence_erases (r : Reads q.req.base.params k) (on : phoenixOn A q = true) (s : q.sequence = none)
    (d : A.emptyScores.videoOpen = none) (ps : List (Post F)) :
    stage A q ps = call ⟨"current_timestamp_millis", []⟩ A.clock >>= fun _ => pure (postsV (ps.map (reset A))) := by
  rw [stage_source r]
  have first : phoenixStage A q k ps = call ⟨"current_timestamp_millis", []⟩ A.clock >>= fun _ => pure (ps.map (reset A)) := by
    unfold phoenixStage phoenixM
    rw [s]
    simp only [Option.isNone_none, ite_true, OutcomeProof.map_as_bind, bind_assoc, pure_bind]
    refine OutcomeProof.after _ fun _ => ?_
    rw [writeBack_ok]; rfl
  have second : (if immersiveOn A q k then immersiveStage A q k (ps.map (reset A)) else pure (ps.map (reset A))) = pure (ps.map (reset A)) := by
    split
    · have none_ : (ps.map (reset A)).filter Post.needs = [] := by
        rw [List.filter_eq_nil_iff]
        intro p m
        obtain ⟨p0, -, rfl⟩ := List.mem_map.mp m
        simp [Post.needs, Post.video, reset, Services.blank, d]
      unfold immersiveStage immersiveM
      rw [none_]
      simp only [OutcomeProof.map_as_bind, pure_bind]
      rw [writeBack_ok, show ((ps.map (reset A)).map fun p => p.immerse { A.blank with immersive := p.immersive }) = ps.map (reset A) from List.map_id' _]
    · rfl
  unfold pairM
  rw [on, OutcomeProof.map_as_bind]
  simp only [ite_true]
  rw [first, bind_assoc, bind_assoc]
  refine OutcomeProof.after _ fun _ => ?_
  rw [pure_bind, second, pure_bind]

/-- **With any `scoring_sequence`, also an empty one, nothing is reset.** Either the call failed and Phoenix's scorer changed nothing, or each post
has what the answer says. The texts look only at whether there is a sequence. What Phoenix answers for an empty one is not known. -/
theorem sequence_never_erases (r : Reads q.req.base.params k) (s : q.sequence ≠ none) (ps : List (Post F)) :
    Ensures (stage A q ps) fun v => ∃ mid out, v = postsV out ∧ ImmersiveLeaves A q k mid out ∧
      (mid = ps ∨ ∃ now a, mid = ps.map fun p => { p with marks := marksOf A q k now (A.read a) (attachOf A k (A.read a)) p }) := by
  refine (possible_results r ps).mono fun v ⟨mid, out, e, h, g⟩ => ⟨mid, out, e, g, ?_⟩
  cases h with
  | off | failed => exact .inl rfl
  | reset _ n => exact absurd n s
  | written _ _ now _ a => exact .inr ⟨now, a, rfl⟩

/-- **If both scorers are off, the stage changes nothing** and asks nobody. Phoenix's scorer is off for a request that reuses cached scores
and if the decider switch `disable_home_mixer_phoenix_ranker` is on, and only then: see `phoenix_is_off`. -/
theorem off_keeps (r : Reads q.req.base.params k) (off : phoenixOn A q = false) (off' : immersiveOn A q k = false) (ps : List (Post F)) :
    stage A q ps = pure (postsV ps) := by
  rw [stage_source r]; unfold pairM; rw [off, off']; rfl

theorem phoenix_is_off : phoenixOn A q = false ↔ q.req.reuses = true ∨ ∃ d, q.decider = some d ∧ A.decided d "disable_home_mixer_phoenix_ranker" = true := by
  unfold phoenixOn
  cases q.req.reuses <;> cases q.decider <;> simp

/-- The immersive scorer is off if its switch is, which is the declared default. -/
theorem immersive_is_off (h : k.carousel = false) : immersiveOn A q k = false := by unfold immersiveOn; simp [h]

/-- **If every call to Phoenix fails, every post keeps what it had.** So a failure keeps old scores and a missing sequence erases them. -/
theorem failure_keeps (r : Reads q.req.base.params k) (s : q.sequence ≠ none ∨ phoenixOn A q = false)
    (f : ∀ vs l a, A.predict vs l ≠ .gave (.ok a)) (ps : List (Post F)) : Ensures (stage A q ps) (· = postsV ps) := by
  refine (possible_results r ps).mono fun v ⟨mid, out, e, h, g⟩ => ?_
  have a : mid = ps := by
    cases h with
    | off | failed => rfl
    | reset on n => rcases s with s | s; exact absurd n s; rw [on] at s; cases s
    | written _ _ _ _ a x => obtain ⟨_, _, x⟩ := x; exact absurd x (f _ _ _)
  have b : out = mid := by
    cases g with
    | off | idle | failed => rfl
    | written _ _ a x => obtain ⟨_, _, x⟩ := x; exact absurd x (f _ _ _)
  rw [e, b, a]

/-! ## 4. An answer, post by post -/

/-- **What a post gets depends on its original id only.** So a repost gets the marks of the original, and two reposts of one post are equal here. -/
theorem same_original (now : Option Nat) (r : Answer F) (vm : Option (Attach F)) {p p' : Post F} (h : p.original = p'.original) :
    marksOf A q k now r vm p = marksOf A q k now r vm p' := by unfold marksOf; rw [h]

/-- Two answers that agree on the original ids of these posts give the same posts, whatever they say about other ids, such as those of the reposts. -/
theorem other_ids_unused (now : Option Nat) (r r' : Answer F) (vm : Option (Attach F)) (p : Post F) (picks : slotOf r.picks p.original = slotOf r'.picks p.original)
    (scores : r.scores p.original = r'.scores p.original) (prob : r.prob p.original = r'.prob p.original) (value : r.value p.original = r'.value p.original)
    (backbone : r.backbone p.original = r'.backbone p.original) (slate : r.slate p.original = r'.slate p.original) :
    marksOf A q k now r vm p = marksOf A q k now r' vm p := by
  unfold marksOf scoresOf valuePairs; rw [picks, scores, prob, value, backbone, slate]

/-- The four marks that do not depend on the post or on its scores. In particular **every post gets the new `prediction_request_id`**, whether
or not the answer knows it. -/
theorem same_for_all (now : Option Nat) (r : Answer F) (vm : Option (Attach F)) (p : Post F) :
    (marksOf A q k now r vm p).request = some q.prediction ∧ (marksOf A q k now r vm p).at_ = now ∧
    (marksOf A q k now r vm p).tag = some (k.tag % 2 ^ 32) ∧ (marksOf A q k now r vm p).attached = vm := ⟨rfl, rfl, rfl, rfl⟩

/-- **Of several picks with one id the last one counts**, with its place and its probability. The place is cut to 32 bits. -/
theorem last_pick (now : Option Nat) (r : Answer F) (vm : Option (Attach F)) (p : Post F) {before later : List (Pick F)} {x : Pick F}
    (e : r.picks = before ++ x :: later) (id : x.id = p.original) (last : ∀ y ∈ later, y.id ≠ x.id) :
    (marksOf A q k now r vm p).slot = some (before.length % 2 ^ 32) ∧ (marksOf A q k now r vm p).prob = some x.prob := by
  unfold marksOf; rw [e, ← id, slotOf_last last]; exact ⟨rfl, rfl⟩

/-- No pick for the original id: no slot and no probability, even if there is one for the id of the repost. -/
theorem no_pick (now : Option Nat) (r : Answer F) (vm : Option (Attach F)) (p : Post F) (h : ∀ y ∈ r.picks, y.id ≠ p.original) :
    (marksOf A q k now r vm p).slot = none ∧ (marksOf A q k now r vm p).prob = none := by
  unfold marksOf; rw [slotOf_missing h]; exact ⟨rfl, rfl⟩

/-- A slot points at a pick with the original id of the post, if the list is shorter than 2^32. -/
theorem slot_of_pick (now : Option Nat) (r : Answer F) (vm : Option (Attach F)) (p : Post F) (short : r.picks.length ≤ 2 ^ 32) {n : Nat}
    (h : (marksOf A q k now r vm p).slot = some n) : ∃ x, r.picks[n]? = some x ∧ x.id = p.original ∧ (marksOf A q k now r vm p).prob = some x.prob := by
  unfold marksOf at h ⊢
  simp only [slotOf, Option.map_map, Option.map_eq_some_iff] at h ⊢
  obtain ⟨y, f, rfl⟩ := h
  have m := List.mem_of_find?_eq_some f
  rw [List.mem_reverse, List.mem_mapIdx] at m
  obtain ⟨i, lt, rfl⟩ := m
  have id := List.find?_some f
  refine ⟨r.picks[i], ?_, by simpa using id, _, f, rfl⟩
  show r.picks[i % 2 ^ 32]? = _
  rw [Nat.mod_eq_of_lt (by omega)]; exact List.getElem?_eq_getElem lt

/-! ## 5. The immersive scores -/

/-- **An immersive score that is there is never replaced**, by any answer. -/
theorem existing_kept (r : Answer F) {p : Post F} {s : Scores F} (h : p.immersive = some s) : immersiveOf r p = some s := by
  unfold immersiveOf Post.needs; simp [h]

/-- A post that is asked about gets the scores of its original id. -/
theorem asked_gets (r : Answer F) {p : Post F} (h : p.needs = true) : immersiveOf r p = some (r.scores p.original) := by
  unfold immersiveOf; simp [h]

/-- **After an answer of Phoenix, a post is asked about if that answer has a `video_open_score` for it**, and the post is a single video, no
reply, and without an immersive score. What the post had before does not count. -/
theorem asked_after_phoenix (now : Option Nat) (r : Answer F) (vm : Option (Attach F)) (p : Post F) :
    ({ p with marks := marksOf A q k now r vm p } : Post F).needs = true ↔
      p.hasVideo = some true ∧ p.media.all (· ≤ 1) = true ∧ p.post.in_reply_to_tweet_id = none ∧
      (r.scores p.original).videoOpen.isSome = true ∧ p.immersive = none := by
  have e : (scoresOf A k r p.original).videoOpen = (r.scores p.original).videoOpen := rfl
  unfold Post.needs Post.video marksOf
  simp only [e, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩; exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩

/-- **A failure of the second call does not undo the first.** The immersive stage never touches the nine fields. -/
theorem immersive_keeps_marks {mid out : List (Post F)} (h : ImmersiveLeaves A q k mid out) : out.map (·.marks) = mid.map (·.marks) := h.marks

/-! ## 6. With `VMRanker` -/

/-- The parsed scorer stage with the first three scorers. -/
abbrev stage3 (A : Services F) (b : Built) (q : Query F) (ps : List (Post F)) : M F (Val F) :=
  pipelineFn A [("VMRanker", ranker A)] [pipelineV [b.enc], q.enc, postsV ps]

/-- **What the first three scorers can leave.** `VMRanker` runs the text of `RankerOutcome.lean` on the posts that the first two left. Its
result has the same posts, and `RankLeaves` says where each score comes from. `new`: no post comes with an attached ranking. Upstream
marks that field `#[serde(skip)]`, so it is not in the cache. -/
theorem first_three {s : ColdProof.Switches F} {kn : Knobs F} (r : Reads q.req.base.params k) {on : Bool}
    (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (b : Built) (S : RankSetting A q ps s kn) (new : ∀ p ∈ ps, p.marks.attached = none) :
    Ensures (stage3 A b q ps) fun v => ∃ first second out, v = postsV out ∧ PhoenixLeaves A q k ps first ∧ ImmersiveLeaves A q k first second ∧
      (if on then RankLeaves A s q second out else out = second) ∧ out.map (·.post) = ps.map (·.post) := by
  unfold stage3
  rw [pipeline_three A r sw b ps]
  refine (three_leaves A b S new).bind fun v ⟨first, second, out, e, h, g, l⟩ => ?_
  subst e
  rw [len_posts, pure_bind]
  refine .pure ⟨first, second, out, rfl, h, g, l, ?_⟩
  have K := (h.kept.trans g.kept).eq_map (·.post) fun _ _ s => s.post
  cases on
  · have l : out = second := l
    rw [l]; exact K
  · exact (RankLeaves.keeps (A := A) (s := s) (by exact l)).1.trans K

/-- It comes back if everyone who is asked answers. -/
theorem first_three_return {s : ColdProof.Switches F} {kn : Knobs F} (r : Reads q.req.base.params k) {on : Bool}
    (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (b : Built) (S : RankSetting A q ps s kn) (new : ∀ p ∈ ps, p.marks.attached = none)
    (R : A.Answers) (R' : A.core.Answers) (t : Past F) : ∃ out t', stage3 A b q ps t = .ok (postsV out) t' ∧ out.map (·.post) = ps.map (·.post) := by
  have ret : Returns (stage3 A b q ps) fun _ => True := by
    unfold stage3
    rw [pipeline_three A r sw b ps]
    have both : Returns (threeM A b q k on ps) fun v => ∃ out, v = postsV out := fun t => by
      obtain ⟨v, t', e, -⟩ := three_returns A (k := k) (on := on) b S new R R' t
      obtain ⟨_, _, out, x, -⟩ := ends_ok (three_leaves A b S new) e
      exact ⟨v, t', e, out, x⟩
    refine both.bind fun v ⟨out, e⟩ => ?_
    subst e
    rw [len_posts, pure_bind]; exact .pure trivial
  obtain ⟨v, t', e, -⟩ := ret t
  obtain ⟨_, _, out, x, -, -, -, y⟩ := ends_ok (first_three r sw b S new) e
  exact ⟨out, t', by rw [e, x], y⟩

/-- **A ranking that Phoenix attached is used, and nobody else is asked for one.** `ps` are the posts after the first two scorers. This always
comes back. `RankLeaves` has the merge: rows are looked up by the **own** id of a post, not by the original one. -/
theorem attached_ranking {s : ColdProof.Switches F} {kn : Knobs F} (S : RankSetting A q ps s kn) (b : Built) (a : Attach F)
    (h : ∀ p ∈ ps, p.marks.attached = some a) (n : ps ≠ []) (t : Past F) :
    ∃ out t', rankRound A b q (postsV ps) t = .ok (postsV out) t' ∧ RankLeaves A s q ps out ∧ count "rank" t' = count "rank" t ∧
      count "predict" t' = count "predict" t ∧ count "post_labels" t' = count "post_labels" t :=
  attached_round A S b (.some a h n) t

/-- **When something is attached**: only with `EnableRankerVmRank`, and only if the ranking has no error, has bytes, and they decode. -/
theorem attached_when (r : Answer F) (a : Attach F) : attachOf A k r = some a ↔
    k.vmRank = true ∧ ∃ v, r.vm = some v ∧ v.error = "" ∧ v.bytes ≠ [] ∧ A.core.decode v.bytes = some a.rows ∧ v.blob = a.blob := by
  unfold attachOf
  cases k.vmRank
  · simp
  · cases r.vm with
    | none => simp
    | some v =>
      simp only [ite_true, Option.bind_some, Option.some.injEq, true_and, exists_eq_left']
      split
      · rename_i c
        rw [Option.map_eq_some_iff]
        constructor
        · rintro ⟨rows, e, rfl⟩; exact ⟨c.1, c.2, e, rfl⟩
        · rintro ⟨-, -, e, x⟩; exact ⟨a.rows, e, by rw [x]⟩
      · rename_i c
        constructor
        · intro x; cases x
        · rintro ⟨x, y, -⟩; exact absurd ⟨x, y⟩ c

/-! ## 7. Own id or original id -/

/-- **The row with the own id, or the local score.** This is the parsed `VMRanker` round on posts with an attached ranking. `pickScore` is the last row
with the id of the post, and its local score if there is none. A row for the original of a repost does not count. A second post with
an id that was there before is left out: it never gets a row. -/
theorem own_row_or_local {s : ColdProof.Switches F} {kn : Knobs F} (S : RankSetting A q ps s kn) (b : Built) (a : Attach F)
    (h : ∀ p ∈ ps, p.marks.attached = some a) (n : ps ≠ []) (t : Past F) :
    ∃ out t' o, rankRound A b q (postsV ps) t = .ok (postsV out) t' ∧ LocalScores A (A.outWith a) s q ps o ∧ ∀ (i : Nat) (p : Post F), ps[i]? = some p →
      p.id ∉ (ps.take i).map Post.id → ∃ p', out[i]? = some p' ∧ p'.post = p.post ∧ p'.score = pickScore a.rows p.id o.scores[i]? := by
  obtain ⟨out, t', e, l, -⟩ := attached_ranking S b a h n t
  obtain ⟨o, c, each⟩ := attached_score l h
  exact ⟨out, t', o, e, c, each⟩

/-- **The local score of a post without a row** is its own `weigh`: the cached weighted score, or what the value model makes of the post. Only a
post that the cold start lifts has another one. For a repost the value model sees the predictions of the original. -/
theorem fallback_value {s : ColdProof.Switches F} {O : OutcomeProof.Outside F} {o : ColdProof.Outcome F} (h : LocalScores A O s q ps o) {i : Nat} {p : Post F}
    (e : ps[i]? = some p) (still : s.enabled = false ∨ q.full.full.topic_ids ≠ [] ∨ ∀ r, o.lift ≠ some (i, r)) {rows : List (Row F)}
    (miss : ∀ r ∈ rows, r.id ≠ p.id) : pickScore rows p.id o.scores[i]? = some (OutcomeProof.weigh O q.full p.view) := by
  rw [pickScore_missing miss, local_value h e still]

/-- **One post through the parsed stage with all three scorers**, for example a repost whose original is not in the list. If Phoenix attached a
ranking, the score is the row with the id of this post or its local score, whatever the ranking has for the original. -/
theorem lone_repost {s : ColdProof.Switches F} {kn : Knobs F} (r : Reads q.req.base.params k) (sw : assoc "EnableRanking" q.req.base.params = some (.bool true))
    (b : Built) {p : Post F} (S : RankSetting A q [p] s kn) (new : p.marks.attached = none) :
    Ensures (stage3 A b q [p]) fun v => ∃ first second out, v = postsV [out] ∧ PhoenixLeaves A q k [p] [first] ∧ ImmersiveLeaves A q k [first] [second] ∧
      out.post = p.post ∧ out.marks = first.marks ∧ ∀ a, first.marks.attached = some a →
        ∃ o, LocalScores A (A.outWith a) s q [second] o ∧ out.score = pickScore a.rows p.id o.scores[0]? := by
  refine (first_three r sw b S (by simpa using new)).mono fun v ⟨first, second, out, e, h, g, l, posts⟩ => ?_
  obtain ⟨m, rfl, -⟩ := h.one
  obtain ⟨x, rfl⟩ := g.one
  obtain ⟨o', rfl, -, mk, sc⟩ := RankLeaves.one (A := A) (s := s) (by exact l)
  exact ⟨_, _, o', e, h, g, (List.cons.inj posts).1, mk, sc⟩

/-- **The ids that leave Home Mixer**, from the parsed expressions. Phoenix gets the original id as `tweet_id`, and the id of the repost in another
field. The ranker gets the own id as `tweet_id`, and the original in another field. -/
theorem ids_sent (p : Post F) :
    sentAs A Src.tweetInfo "tweet_id" [("self", p.enc)] = pure (OutcomeProof.u64 p.original) ∧
    sentAs A Src.tweetInfo "retweeting_tweet_id" [("self", p.enc)] = pure (orZero (p.post.retweeted_tweet_id.map fun _ => p.id)) ∧
    sentAs A Src.rankCandidate "tweet_id" [("c", p.enc)] = pure (OutcomeProof.u64 p.id) ∧
    sentAs A Src.rankCandidate "retweeted_tweet_id" [("c", p.enc)] = pure (orZero p.post.retweeted_tweet_id) :=
  ⟨phoenix_gets A p, phoenix_told A p, ranker_gets A p, ranker_told A p⟩

/-- **The published ranker answers with the ids that it was sent**, one row for each score, in order: the parsed `ranked_candidates`, with or without
the output of its value model. `wide`: that output has an entry for each candidate, otherwise Rust panics. -/
theorem ranker_answers (ws : List (Wanted F)) (xs : List F) (v : Option (Valued F))
    (wide : ∀ y, v = some y → ws.length ≤ y.weighted.length ∧ ∀ h, y.heads = some h → ws.length ≤ h.length) :
    answeredFn A [rankRequest ws, .list (xs.map .flt), OutcomeProof.optV Valued.enc v] =
      pure (.list (((ws.zip xs).mapIdx Prod.mk).map fun x => rowOf v x.1 x.2.1.id x.2.2)) := answered A ws xs v wide

/-- **The repost filter leaves at most one post of each original.** So a post and a repost of it do not both reach the scorers of the Phoenix
candidate pipeline. -/
theorem one_of_each (fm : Bridge.FloatModel F) (q : Bridge.Query F) (cs : List (Bridge.Cand F)) : ∃ (kept : List (Bridge.Cand F)) (removed : Val F),
    Bridge.runFilter (Bridge.pctx fm [("deduplicate", Bridge.dedupFn fm)]) Bridge.Src.retweetDedupFilter q cs =
      some (.struct "FilterResult" [("kept", .list (kept.map Bridge.Cand.enc)), ("removed", removed)]) ∧ (kept.map Bridge.originalId).Nodup :=
  AttachProof.one_of_each fm q cs

/-- **A ranking with original ids only.** Every repost keeps its local score, unless its own id is the original of another post. This is a
condition and not a fact about Phoenix. -/
theorem original_rows_miss {rows : List (Row F)} {p : Post F} (h : ∀ r ∈ rows, ∃ p' ∈ ps, r.id = p'.original) (own : ∀ p' ∈ ps, p'.original ≠ p.id)
    (x : Option F) : pickScore rows p.id x = x := AttachProof.original_rows_miss h own x

/-- **A ranking with a row for each own id.** Every post has the score of a row, and no repost falls back. Also a condition. -/
theorem own_rows_hit {rows : List (Row F)} (h : ∀ p ∈ ps, ∃ r ∈ rows, r.id = p.id) {p : Post F} (m : p ∈ ps) :
    ∃ r ∈ rows, r.id = p.id ∧ ∀ x, pickScore rows p.id x = some r.score := AttachProof.own_rows_hit h m

/-- **A repost alone, run by the kernel.** A ranking with a row for the original only gives it the local 7, and one with a row for the repost gives it that
row. The same for an answer of the ranker itself. -/
theorem lone_examples :
    (Examples.lone [Examples.forOriginal]).run.posts = Examples.loneSeen true 7 ∧ (Examples.lone [Examples.forRepost]).run.posts = Examples.loneSeen true 6 ∧
    (Examples.loneAsked [Examples.forOriginal]).run.posts = Examples.loneSeen false 7 ∧ (Examples.loneAsked [Examples.forRepost]).run.posts = Examples.loneSeen false 6 := by
  have h := Examples.lone_asked_run
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨by rw [Examples.lone_original_run], by rw [Examples.lone_repost_run], by rw [h.1], by rw [h.2.1]⟩

/-! ## 8. Examples and altered texts -/

/-- There are requests that meet the hypotheses of all theorems above, with 64-bit floats. -/
theorem settings_exist : ∃ (A : Services Float) (q : Query Float) (k : Dials Float) (ps : List (Post Float)) (s : ColdProof.Switches Float) (kn : Knobs Float),
    ps.map Post.id = [1, 2] ∧ Reads q.req.base.params k ∧ RankSetting A q ps s kn ∧ assoc "EnableRanking" q.req.base.params = some (.bool true) ∧
    (∀ p ∈ ps, p.marks.attached = none) ∧ A.Answers ∧ A.core.Answers ∧ phoenixOn A q = true ∧ q.sequence ≠ none ∧ k.vmRank = true ∧ A.emptyScores.videoOpen = none := by
  refine ⟨Examples.ranked.services, Examples.ranked.query, ⟨0, false, true, true, [], 0, .str "Experiment3Fou", false, 1, 0⟩, Examples.ranked.posts,
    { ColdStartSelection.published Examples.ranked.services.core.cold.fm with enabled := false }, ⟨true, true, false, 0, 0.2, .str "Experiment1", .str ""⟩,
    rfl, ?_, ⟨(ColdStartSelection.calm64 _ _).laws, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_, rfl, by simp [Examples.Case.query, Examples.ranked], rfl, rfl⟩
  · constructor <;> rfl
  · constructor <;> first | rfl | simp [ColdStartSelection.published]
  · constructor <;> rfl
  · intro c m f e
    simp only [Examples.ranked, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> cases e
  · intro p m
    simp only [Examples.ranked, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> rfl
  · constructor <;> intros <;> first | exact ⟨_, rfl, by simp [Examples.ranked]⟩ | exact ⟨_, rfl⟩ | (simp only [Examples.Case.services]; split <;> exact ⟨_, rfl⟩)
  · constructor <;> intros <;> exact ⟨_, rfl⟩

/-- **On some requests, run by the kernel.** A missing sequence erases old scores and a failure keeps them. A repost and its original get the same slot,
that of the last pick. Without a sequence no video is asked about. An attached ranking is used
without asking the ranker, and a repost does not get the row of its original. The last request has a post and its repost together, which the
filters of the Phoenix candidate pipeline do not leave. `lone_examples` has the repost alone. -/
theorem examples : Examples.unseen.run.posts = [{ id := 1 }, { id := 2 }] ∧ Examples.failing.run.posts = Examples.kept ∧
    Examples.reposts.run.posts.map (·.slot) = [some 2, some 2, some 1, none] ∧
    ({ Examples.videos with sequence := false } : Examples.Case).run.asked = [] ∧
    ({ Examples.videos with immersive := .silent } : Examples.Case).run.how = .silent ∧ Examples.ranked.run.asked = [.home] ∧
    ({ Examples.ranked with posts := [Examples.fresh 1, Examples.repost 9 1], home := [(1, 0.5)] } : Examples.Case).run.posts.map (·.score) =
      [Examples.bits 3, Examples.bits 7] :=
  ⟨by rw [Examples.unseen_run], by rw [Examples.failed_run], by rw [Examples.reposts_run]; rfl, by rw [Examples.videos_unseen_run],
   by rw [Examples.videos_silent_run], by rw [Examples.ranked_run],
   by rw [Examples.repost_ranked_run]; rfl⟩

/-- **A missing sequence, an empty one and a failure, run by the kernel.** With an empty sequence Phoenix is asked, and post 1 gets the new answer. If
cached posts are scored again, a missing sequence erases their scores without asking anybody, and a failed call keeps them. -/
theorem sequence_examples :
    ({ Examples.unseen with sequence := true, empty := true, home := [(1, 0.25)] } : Examples.Case).run =
      ⟨.returned, [{ id := 1, opens := Examples.bits 0.25, request := some 77 }, { id := 2, request := some 77 }], [.home]⟩ ∧
    ({ Examples.unseen with rescore := true, reuses := true } : Examples.Case).run = ⟨.returned, [{ id := 1 }, { id := 2 }], []⟩ ∧
    ({ Examples.failing with rescore := true, reuses := true } : Examples.Case).run = ⟨.returned, Examples.kept, [.home]⟩ :=
  ⟨Examples.empty_run, Examples.rescored_run⟩

/-- **The theorems depend on the texts.** With one change a failure erases old scores, a repost gets the slot of its own id, an immersive score
that was there is lost, or a repost alone gets the row of its original. `AttachProof/Changed.lean` has eight such texts. -/
theorem changed_texts :
    (Examples.failing.with (published.swap "phoenixScore" Edited.resetOnError)).posts = [{ id := 1 }, { id := 2 }] ∧
    (Examples.reposts.with (published.swap "phoenixScore" Edited.ownId)).posts.map (·.slot) = [some 2, some 3, some 1, none] ∧
    (Examples.videos.with (published.swap "immersiveScore" Edited.dropExisting)).posts.map (·.immersive) = [some (Examples.bits 0.125), none, none, none] ∧
    ((Examples.lone [Examples.forOriginal]).withRanker Edited.rowOfOriginal).posts = Examples.loneSeen true 3 :=
  ⟨by rw [Changed.reset_on_error], Changed.own_id, Changed.drop_existing, by rw [Changed.row_of_original.1]⟩
end PredictionAttach
