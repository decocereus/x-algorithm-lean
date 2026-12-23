import AttachProof.Handoff
import AttachProof.Results

/-! The first three scorers together: what `VMRanker` does with the posts that the first two left. -/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc)
open OutcomeProof (M Fn Past Event Reply Ensures Returns Row Cand Req Built Knobs Outside metric call optV usz u64 client scoreFn scoreM answer At count result)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
variable {F : Type} (A : Services F)

/-! ## Writing the ranker's result back -/

/-- `VMRanker::update` on a full post. -/
def Post.rank (p : Post F) (x : Cand F) : Post F :=
  { p with weighted := x.weighted, score := x.score, lift := x.lift, negative := x.negative, quality := x.quality, slate := x.slate, heads := x.heads }

section
variable (p : Post F)
local macro "field" : tactic => `(tactic| (rw [post_eq]; simp [Post.fields, Post.extra, OutcomeProof.setField, Bridge.setAssoc]; rfl))
theorem r_weighted (x : Option F) : OutcomeProof.setField "weighted_score" (optV .flt x) p.enc = some { p with weighted := x }.enc := by field
theorem r_score (x : Option F) : OutcomeProof.setField "score" (optV .flt x) p.enc = some { p with score := x }.enc := by field
theorem r_lift (x : Option Nat) : OutcomeProof.setField "cold_start_lift_to_rank" (optV (fun n : Nat => .int .u32 (n : Int)) x) p.enc =
    some { p with lift := x }.enc := by field
theorem r_negative (x : Bool) : OutcomeProof.setField "negative_sentiment" (.bool x) p.enc = some { p with negative := x }.enc := by field
theorem r_quality (x : Val F) : OutcomeProof.setField "video_quality" x p.enc = some { p with quality := x }.enc := by field
theorem r_slate (x : Option (Val F)) : OutcomeProof.setField "slate_context" (optV _root_.id x) p.enc = some { p with slate := x }.enc := by field
theorem r_heads (x : List (Val F)) : OutcomeProof.setField "top_heads" (.list x) p.enc = some { p with heads := x }.enc := by field
end

theorem rank_update (self : Val F) (p : Post F) (x : Cand F) : OutcomeProof.updateFn A.out OutcomeProof.Src.update [self, p.enc, x.enc] = pure (p.rank x).enc := by
  unfold OutcomeProof.updateFn OutcomeProof.Src.update
  runs [r_weighted, r_score, r_lift, r_negative, r_quality, r_slate, r_heads]
  rfl

/-! ## The attachment is the same for every post -/

/-- What is attached to the posts. The services of `VMRanker` see the full posts either way. -/
inductive Attached : List (Post F) → Outside F → Option (Attach F) → Prop
  | none {ps} (h : ∀ p ∈ ps, p.marks.attached = none) : Attached ps A.out none
  | some {ps} (a : Attach F) (h : ∀ p ∈ ps, p.marks.attached = some a) (n : ps ≠ []) : Attached ps (A.outWith a) (some a)

theorem leaves_attached {q : Query F} {k : Dials F} {ps mid out : List (Post F)} (new : ∀ p ∈ ps, p.marks.attached = none)
    (h : PhoenixLeaves A q k ps mid) (g : ImmersiveLeaves A q k mid out) : ∃ O a, Attached A out O a := by
  have m := g.marks
  have back : ∀ x : Option (Attach F), (∀ p ∈ mid, p.marks.attached = x) → ∀ p ∈ out, p.marks.attached = x := by
    intro x hx p hp
    have : p.marks ∈ mid.map (·.marks) := m ▸ List.mem_map_of_mem hp
    obtain ⟨p0, m0, e⟩ := List.mem_map.mp this
    rw [← e]; exact hx p0 m0
  have case : ∀ x : Option (Attach F), (∀ p ∈ mid, p.marks.attached = x) → ∃ O a, Attached A out O a := by
    intro x hx
    cases x with
    | none => exact ⟨_, _, .none (back _ hx)⟩
    | some a =>
      cases out with
      | nil => exact ⟨_, _, .none (by simp)⟩
      | cons p out => exact ⟨_, _, .some a (back _ hx) (by simp)⟩
  cases h with
  | off | failed => exact case none new
  | reset => exact case none (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)
  | written _ _ now _ a _ => exact case (attachOf A k (A.read a)) (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)

/-! ## `VMRanker` on these posts -/

/-- What the theorems about the ranker assume: ranges, the order of floats, and that each switch is in the table with its type. -/
structure RankSetting (q : Query F) (ps : List (Post F)) (s : ColdProof.Switches F) (k : Knobs F) : Prop where
  laws : ColdProof.Laws A.core.cold
  cold : ColdProof.Table q.req.base.params s
  knobs : OutcomeProof.Reads q.req.base.params k
  counts : ColdProof.Counts (ps.map (·.post))

theorem RankSetting.kept {A : Services F} {q : Query F} {ps out : List (Post F)} {s : ColdProof.Switches F} {k : Knobs F} (S : RankSetting A q ps s k) (h : Kept ps out) :
    RankSetting A q out s k :=
  ⟨S.laws, S.cold, S.knobs, by rw [h.eq_map (·.post) fun _ _ s => s.post]; exact S.counts⟩

theorem counts_full {ps : List (Post F)} (h : ColdProof.Counts (ps.map (·.post))) : ColdProof.Counts (ps.map Post.full) := by
  intro c m f e
  obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m
  exact h p.post (List.mem_map_of_mem mp) f e

theorem view_full {p : Post F} (h : p.marks.attached = none) : p.view.full = p.full := by
  unfold Cand.full Cand.fields Post.view Post.full Post.fields
  rw [h]; rfl

/-- **What `o` has to do with the posts.** It is a result of the parsed cold start on the local scores `OutcomeProof.weigh` of these very posts:
each post keeps that score, except the one post that is lifted. Without this a "local score" would be just any number. -/
abbrev LocalScores (O : Outside F) (s : ColdProof.Switches F) (q : Query F) (ps : List (Post F)) (o : ColdProof.Outcome F) : Prop :=
  ColdStartSelection.Contract A.core.cold s q.full.full (ps.map Post.full) ((views ps).map (OutcomeProof.weigh O q.full)) o

/-- **The parsed `run`, `score`, `update_all` and `update` of `VMRanker`,** on posts with or without an attached ranking. -/
theorem ranker_round {q : Query F} {ps : List (Post F)} {s : ColdProof.Switches F} {k : Knobs F} (S : RankSetting A q ps s k) (b : Built)
    {O : Outside F} {a : Option (Attach F)} (h : Attached A ps O a) (t : Past F) : ∃ o t', LocalScores A O s q ps o ∧
      ((ranker A).run [b.enc, q.enc, postsV ps, stageV] >>= fun rs => (ranker A).updateAll [b.enc, postsV ps, rs]) t =
        ((fun out => postsV (List.zipWith Post.rank ps out)) <$> scoreM O b q.full k (views ps) o) { t with tick := t' } := by
  have run : ∃ o t', LocalScores A O s q ps o ∧ scoreFn A.out [b.enc, q.enc, postsV ps] t =
      ((fun out => .list (out.map fun c => OutcomeProof.okV c.enc)) <$> scoreM O b q.full k (views ps) o) { t with tick := t' } := by
    cases h with
    | none h =>
      have e : postsV ps = .list ((views ps).map Cand.enc) := by
        rw [List.map_map]; exact congrArg _ (List.map_congr_left fun p m => (view_enc (h p m)).symm)
      obtain ⟨o, t', c, run⟩ := OutcomeProof.score_run A.out S.laws b q.full S.cold S.knobs (views ps) (by
        intro c m f e
        obtain ⟨c0, m0, rfl⟩ := List.mem_map.mp m
        obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m0
        exact S.counts p.post (List.mem_map_of_mem mp) f e) t
      have full : (views ps).map Cand.full = ps.map Post.full := by
        rw [List.map_map]; exact List.map_congr_left fun p m => view_full (h p m)
      rw [full] at c
      exact ⟨o, t', c, by rw [e]; exact run⟩
    | some a h n =>
      obtain ⟨o, t', c, run⟩ := local_post A b q.full ps a S.laws S.cold h (counts_full S.counts) t
      have l : o.scores.length = ps.length := by simpa using c.length
      exact ⟨o, t', c, score_post A b q.full ps a h n o (ColdStartSelection.rank_small A.core.cold (q := q.full.full) S.cold c) k l t t' run⟩
  obtain ⟨o, t', l, run⟩ := run
  refine ⟨o, t', l, ?_⟩
  have l : o.scores.length = ps.length := by simpa using l.length
  have en := OutcomeProof.scoreM_ensures O b q.full k (views ps) o { t with tick := t' }
  have R : (ranker A).run [b.enc, q.enc, postsV ps, stageV] t = _ :=
    OutcomeProof.run_run A.out (scoreFn A.out) b.enc q.enc stageV (fun vs => OutcomeProof.b_ours b vs) (ps.map Post.enc) t
  rw [run, OutcomeProof.map_as_bind, OutcomeProof.M.bind_eq] at R
  rw [OutcomeProof.map_as_bind, OutcomeProof.M.bind_eq, OutcomeProof.M.bind_eq, R]
  cases e : scoreM O b q.full k (views ps) o { t with tick := t' } with
  | ok out h' =>
    rw [e] at en
    obtain ⟨ls, r, rfl⟩ := en
    have lo : (answer O q.full (views ps) o ls r).length = ps.length := by rw [OutcomeProof.answer_length]; simp
    simp only [OutcomeProof.M.pure_eq, List.length_map, lo, ite_true]
    have u := OutcomeProof.update_all_run A.out Post.enc Cand.enc (OutcomeProof.updateFn A.out OutcomeProof.Src.update) Post.rank b.enc (rank_update A b.enc) ps
      ((answer O q.full (views ps) o ls r).map .ok)
    rw [List.map_map, List.length_map, lo, List.drop_length, List.append_nil, List.zipWith_map_right] at u
    exact congrFun u h'
  | panic _ => rfl
  | never _ => rfl
  | stuck _ => rw [e] at en

/-! ## The three stages together -/

/-- **What `VMRanker` can leave.** Same posts and order. The post at place `i` has the scores that `OutcomeProof.At` describes, for a reply
`r` or none, and for the local scores `o`. If a ranking was attached, `r` is that ranking. -/
def RankLeaves (s : ColdProof.Switches F) (q : Query F) (ps out : List (Post F)) : Prop :=
  ∃ O a o r, Attached A ps O a ∧ LocalScores A O s q ps o ∧ out.length = ps.length ∧ (∀ x, a = some x → r = some x.rows) ∧
    ∀ (i : Nat) (p : Post F), ps[i]? = some p → ∃ x, out[i]? = some (p.rank x) ∧ At O q.full (views ps) o r i p.view x

theorem rank_answer {s : ColdProof.Switches F} {q : Query F} {ps : List (Post F)} {O : Outside F} {a : Option (Attach F)} (h : Attached A ps O a) {o : ColdProof.Outcome F}
    (l : LocalScores A O s q ps o) (ls : List (OutcomeProof.Label F)) (r : Option (List (Row F))) (hr : ∀ x, a = some x → r = some x.rows) :
    RankLeaves A s q ps (List.zipWith Post.rank ps (answer O q.full (views ps) o ls r)) := by
  refine ⟨O, a, o, r, h, l, by simp [OutcomeProof.answer_length], hr, fun i p e => ?_⟩
  have e' : (views ps)[i]? = some p.view := by simp [e]
  obtain ⟨x, hx, at_⟩ := OutcomeProof.answer_at q.full (by simpa using l.length) ls r e'
  exact ⟨x, by simp [List.getElem?_zipWith, e, hx], at_⟩

theorem head_attached {ps : List (Post F)} {O : Outside F} {x : Attach F} (h : Attached A ps O (some x)) :
    (views ps).head?.bind (·.attached) = some x.rows := by
  cases h with
  | some _ h n =>
    cases ps with
    | nil => exact absurd rfl n
    | cons p ps => simp [Post.view, h p (by simp)]

/-- One round of `VMRanker`, as the pipeline runs it. -/
def rankRound (b : Built) (q : Query F) (c : Val F) : M F (Val F) :=
  (ranker A).run [b.enc, q.enc, c, stageV] >>= fun rs => (ranker A).updateAll [b.enc, c, rs]

theorem rank_leaves {q : Query F} {ps : List (Post F)} {s : ColdProof.Switches F} {k : Knobs F} (S : RankSetting A q ps s k) (b : Built)
    {O : Outside F} {a : Option (Attach F)} (h : Attached A ps O a) :
    Ensures (rankRound A b q (postsV ps)) fun v => ∃ out, v = postsV out ∧ RankLeaves A s q ps out := by
  intro t
  obtain ⟨o, t', l, run⟩ := ranker_round A S b h t
  unfold rankRound
  rw [run]
  refine OutcomeProof.sat_map ?_
  cases a with
  | none =>
    have en := OutcomeProof.scoreM_ensures O b q.full k (views ps) o { t with tick := t' }
    cases e : scoreM O b q.full k (views ps) o { t with tick := t' } <;> rw [e] at en
    · obtain ⟨ls, r, rfl⟩ := en; exact ⟨_, rfl, rank_answer A h l ls r (by simp)⟩
    · trivial
    · trivial
    · exact en
  | some x =>
    obtain ⟨h', e, -⟩ := RankerOutcome.attached_reply (O := O) (b := b) (q := q.full) (k := k) (head_attached A h) o { t with tick := t' }
    rw [e]
    exact ⟨_, rfl, rank_answer A h l [] _ (by simp)⟩

/-- **An attached ranking is used and nobody else is asked.** The round returns, whatever the services would do. -/
theorem attached_round {q : Query F} {ps : List (Post F)} {s : ColdProof.Switches F} {k : Knobs F} (S : RankSetting A q ps s k) (b : Built)
    {O : Outside F} {x : Attach F} (h : Attached A ps O (some x)) (t : Past F) :
    ∃ out t', rankRound A b q (postsV ps) t = .ok (postsV out) t' ∧ RankLeaves A s q ps out ∧ count "rank" t' = count "rank" t ∧
      count "predict" t' = count "predict" t ∧ count "post_labels" t' = count "post_labels" t := by
  obtain ⟨o, t', l, run⟩ := ranker_round A S b h t
  obtain ⟨h', e, c1, c2, c3⟩ := RankerOutcome.attached_reply (O := O) (b := b) (q := q.full) (k := k) (head_attached A h) o { t with tick := t' }
  refine ⟨_, h', ?_, rank_answer A h l [] (some x.rows) (by simp), c1, c2, c3⟩
  unfold rankRound
  rw [run, OutcomeProof.map_as_bind, OutcomeProof.M.bind_eq, e]; rfl

theorem rank_returns {q : Query F} {ps : List (Post F)} {s : ColdProof.Switches F} {k : Knobs F} (S : RankSetting A q ps s k) (b : Built)
    (R : A.core.Answers) {O : Outside F} {a : Option (Attach F)} (h : Attached A ps O a) :
    Returns (rankRound A b q (postsV ps)) fun v => ∃ out, v = postsV out ∧ RankLeaves A s q ps out := by
  intro t
  have R' : O.Answers := by cases h <;> exact ⟨R.topics, R.labels, R.build, R.recent, R.gate, R.xds, R.dns, R.phoenix⟩
  obtain ⟨o, t', l, run⟩ := ranker_round A S b h t
  obtain ⟨out, h', e, -⟩ := OutcomeProof.scoreM_returns b q.full k (views ps) R' o { t with tick := t' }
  have en := rank_leaves A S b h t
  have r : rankRound A b q (postsV ps) t = .ok (postsV (List.zipWith Post.rank ps out)) h' := by
    unfold rankRound
    rw [run, OutcomeProof.map_as_bind, OutcomeProof.M.bind_eq, e]; rfl
  rw [r] at en
  exact ⟨_, h', r, en⟩

/-- The three scorers. `on` is the switch `EnableRanking`. -/
def threeM (b : Built) (q : Query F) (k : Dials F) (on : Bool) (ps : List (Post F)) : M F (Val F) := do
  let mid ← pairM A q k ps
  if on then rankRound A b q (postsV mid) else pure (postsV mid)

/-- **The parsed scorer stage with the first three scorers.** -/
theorem pipeline_three {q : Query F} {k : Dials F} (r : Reads q.req.base.params k) {on : Bool} (h : assoc "EnableRanking" q.req.base.params = some (.bool on))
    (b : Built) (ps : List (Post F)) :
    pipelineFn A [("VMRanker", ranker A)] [pipelineV [b.enc], q.enc, postsV ps] = (do
      let c ← threeM A b q k on ps
      let _ ← Lib.len c []
      pure c) := by
  have e := pipeline_run A r ps [("VMRanker", ranker A)] [⟨"VMRanker", [("client", client "dns"), ("xds_client", if b.xds then .some (client "xds") else .none),
    ("phoenix_dispatch", if b.phoenix then .some (client "phoenix") else .none), ("author_cold_start", ColdProof.scorer)], ranker A, on⟩] (by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      exact ⟨rfl, OutcomeProof.enable_run A.out b q.full h⟩)
  refine e.trans ?_
  unfold threeM
  rw [bind_assoc]
  refine OutcomeProof.after _ fun mid => ?_
  cases on
  · rfl
  · simp only [ite_true]
    show ((ranker A).run _ >>= fun rs => (ranker A).updateAll _ >>= fun c => rounds q.enc [] c) >>= _ = _
    unfold rankRound
    simp only [rounds, bind_pure]
    rfl

theorem len_posts (ps : List (Post F)) : (Lib.len (postsV ps) [] : M F (Val F)) = pure (usz ps.length) := by
  unfold postsV; simp [Lib.len]

/-- **What the first three scorers can leave.** Nothing is attached before the first one: `ranker_vm_rank` is not stored in the cache. -/
theorem three_leaves {q : Query F} {k : Dials F} {on : Bool} {s : ColdProof.Switches F} {kn : Knobs F} (b : Built) {ps : List (Post F)}
    (S : RankSetting A q ps s kn) (new : ∀ p ∈ ps, p.marks.attached = none) :
    Ensures (threeM A b q k on ps) fun v => ∃ first second out, v = postsV out ∧ PhoenixLeaves A q k ps first ∧ ImmersiveLeaves A q k first second ∧
      (if on then RankLeaves A s q second out else out = second) := by
  refine (pairM_leaves A q k ps).bind fun second ⟨first, h, g⟩ => ?_
  cases on
  · exact .pure ⟨first, second, second, rfl, h, g, rfl⟩
  · obtain ⟨O, a, at_⟩ := leaves_attached A new h g
    have S' := S.kept (h.kept.trans g.kept)
    exact (rank_leaves A S' b at_).mono fun v ⟨out, e, l⟩ => ⟨first, second, out, e, h, g, l⟩

theorem three_returns {q : Query F} {k : Dials F} {on : Bool} {s : ColdProof.Switches F} {kn : Knobs F} (b : Built) {ps : List (Post F)}
    (S : RankSetting A q ps s kn) (new : ∀ p ∈ ps, p.marks.attached = none) (R : A.Answers) (R' : A.core.Answers) :
    Returns (threeM A b q k on ps) fun _ => True := by
  have both : Returns (pairM A q k ps) fun out => ∃ mid, PhoenixLeaves A q k ps mid ∧ ImmersiveLeaves A q k mid out := by
    intro t
    obtain ⟨out, t', e, -⟩ := pairM_returns (q := q) (k := k) R ps t
    exact ⟨out, t', e, ends_ok (pairM_leaves A q k ps) e⟩
  refine both.bind fun second ⟨first, h, g⟩ => ?_
  cases on
  · exact .pure trivial
  · obtain ⟨O, a, at_⟩ := leaves_attached A new h g
    have S' := S.kept (h.kept.trans g.kept)
    intro t
    obtain ⟨v, t', e, -⟩ := rank_returns A S' b R' at_ t
    exact ⟨v, t', e, trivial⟩

/-- `VMRanker` leaves the same posts in the same places, and it does not touch what the first two wrote. -/
theorem RankLeaves.keeps {s : ColdProof.Switches F} {q : Query F} {ps out : List (Post F)} (h : RankLeaves A s q ps out) :
    out.map (·.post) = ps.map (·.post) ∧ out.map (·.marks) = ps.map (·.marks) ∧ out.map (·.immersive) = ps.map (·.immersive) := by
  obtain ⟨_, _, _, _, -, -, len, -, each⟩ := h
  have all : ∀ {β : Type} (f : Post F → β), (∀ p x, f (Post.rank p x) = f p) → out.map f = ps.map f := by
    intro β f hf
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map]
    cases e : ps[i]? with
    | none => rw [List.getElem?_eq_none_iff] at e; rw [List.getElem?_eq_none (by omega)]
    | some p => obtain ⟨x, e', -⟩ := each i p e; rw [e']; exact congrArg some (hf p x)
  exact ⟨all _ fun _ _ => rfl, all _ fun _ _ => rfl, all _ fun _ _ => rfl⟩
end AttachProof
