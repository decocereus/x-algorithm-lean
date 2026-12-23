import FiveProof.Journey
import WiringProof.Stateful
import PageProof.Linked

/-!
The five scorers and the selector inside a whole request, run by the pipeline's own text.

The parsed constructor of `PhoenixCandidatePipeline` gives the list of scorers, and the parsed `execute_stages`, `score` and `select` of
`candidate_pipeline.rs` ask each `enable`, run those that are on and select. `Outer.live` answers the runner's questions to these six components with their
own parsed texts, by type name. It is a definition and not a hypothesis. All other components are arbitrary.

The runner and the scorers record their calls in different logs. `past` turns the runner's log into the one that a scorer sees. It is arbitrary, so
clocks and services may answer differently each time.
-/
namespace FiveProof
open Bridge SelectorProof
open OutcomeProof (Fn M Past Ensures written result)
open AttachProof (Services Scorer Dials Reads PhoenixLeaves ImmersiveLeaves RankLeaves RankSetting postsV stageV phoenixV immersiveV views)
open PageProof (asScore resultsOf resultV halves)
open WiringProof (Built Within phoenix)
variable {F : Type}

abbrev Components (F : Type) := StageProof.Leaves (AttachProof.Query F) (Val F) Built
abbrev History (F : Type) := StageProof.Trace (AttachProof.Query F) (Val F) Built
abbrev Run (F α : Type) := StageProof.M (AttachProof.Query F) (Val F) Built α

/-- A run of the scorers' evaluator as an answer in the runner. -/
def ran {α : Type} (past : History F → Past F) (m : M F (Val F)) (read : Val F → Option α) : Run F α := fun h => match m (past h) with
  | .ok v _ => match read v with
    | some a => .ok a []
    | none => .stuck
  | .panic _ => .panic []
  | .never _ => .never []
  | .stuck _ => .stuck

def boolOf : Val F → Option Bool
  | .bool b => some b
  | _ => none

/-- The value and the parsed methods of the scorer with this type name. -/
def Outer.part (X : Outer F) (b : OutcomeProof.Built) : String → Option (Val F × Scorer F)
  | "PhoenixScorer" => some (phoenixV, AttachProof.phoenix X.A)
  | "ImmersiveVideoScorer" => some (immersiveV, AttachProof.immersive X.A)
  | "VMRanker" => some (b.enc, AttachProof.ranker X.A)
  | "PageDecodeRerankScorer" => some (PageProof.decoder, X.decoder)
  | "PageRlExplorationScorer" => some (PageProof.explorer, X.explorer)
  | _ => none

/-- **The components `L`, with the five scorers and `TopKScoreSelector` answered by their parsed texts.** The runner drops the text of an error. -/
def Outer.live (X : Outer F) (b : OutcomeProof.Built) (past : History F → Past F) (L : Components F) : Components F := { L with
  scorerOn := fun k q => match X.part b k.type with
    | some (v, s) => ran past (s.enable [v, q.enc]) boolOf
    | none => L.scorerOn k q
  scorerRun := fun k q cs => match X.part b k.type with
    | some (v, s) => ran past (s.run [v, q.enc, .list cs, stageV]) resultsOf
    | none => L.scorerRun k q cs
  scorerApply := fun k cs rs => match X.part b k.type with
    | some (v, s) => ran past (s.updateAll [v, .list cs, .list (rs.map resultV)]) PageProof.listOf
    | none => L.scorerApply k cs rs
  selectorRun := fun k q cs =>
    if k.type = "TopKScoreSelector" then ran past (X.selectorRun [me, q.enc, .list cs, ctorV selectorStage]) halves else L.selectorRun k q cs }

/-! ## The runner does not keep the text of an error, and that changes nothing -/

/-- What `run` gives is a list of results, and `update_all` leaves the same list if the texts of the errors are lost. -/
def Plain (s : Scorer F) (v q : Val F) (cs : List (Val F)) : Prop := Ensures (s.run [v, q, .list cs, stageV]) fun r =>
  ∃ rs out, resultsOf r = some rs ∧ s.updateAll [v, .list cs, r] = pure (.list out) ∧ s.updateAll [v, .list cs, .list (rs.map resultV)] = pure (.list out)

def seen {X : Type} (enc : X → Val F) : Except (Val F) X → Option (Val F)
  | .ok x => some (enc x)
  | .error _ => none
def forget {X : Type} : Except (Val F) X → Except (Val F) X
  | .ok x => .ok x
  | .error _ => .error (.str "")

theorem seen_results {X : Type} (enc : X → Val F) (rs : List (Except (Val F) X)) : resultsOf (.list (rs.map (result enc))) = some (rs.map (seen enc)) := by
  unfold resultsOf
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only at ih
    simp only [List.map_cons, List.mapM_cons]
    rw [ih]
    cases r <;> rfl

theorem plain_of (A : Services F) {B X : Type} {enable score update : Fn F} {enc : B → Val F} {enc' : X → Val F} {g : B → X → B} {self q : Val F} {ps : List B}
    (own : ∀ vs, OutcomeProof.ours (self :: vs) = true) (hu : ∀ a x, update [self, enc a, enc' x] = pure (enc (g a x)))
    (shape : Ensures (score [self, q, .list (ps.map enc)]) fun v => ∃ rs : List (Except (Val F) X), rs.length = ps.length ∧ v = .list (rs.map (result enc'))) :
    Plain (AttachProof.scorer A enable score update) self q (ps.map enc) := by
  intro t
  show ((OutcomeProof.runFn A.out score [self, q, .list (ps.map enc), stageV]) t).Sat _
  rw [OutcomeProof.run_run _ _ _ _ _ own]
  have h := shape t
  cases e : score [self, q, .list (ps.map enc)] t with
  | ok v t' =>
    rw [e] at h
    obtain ⟨rs, l, rfl⟩ := h
    simp only [List.length_map, l, ite_true]
    refine ⟨rs.map (seen enc'), _, seen_results enc' rs, OutcomeProof.update_all_run A.out enc enc' update g self hu ps rs, ?_⟩
    have f : (rs.map (seen enc')).map resultV = (rs.map forget).map (result enc') := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun r _ => by cases r <;> rfl
    have w : ∀ (ps : List B) (rs : List (Except (Val F) X)), List.zipWith (written g) ps (rs.map forget) = List.zipWith (written g) ps rs := by
      intro ps
      induction ps with
      | nil => intro rs; rfl
      | cons p ps ih =>
        intro rs
        cases rs with
        | nil => rfl
        | cons r rs => simp only [List.map_cons, List.zipWith_cons_cons, ih]; cases r <;> rfl
    show OutcomeProof.updateAllFn A.out update [self, .list (ps.map enc), .list ((rs.map (seen enc')).map resultV)] = _
    rw [f, OutcomeProof.update_all_run A.out enc enc' update g self hu ps (rs.map forget), w, List.length_map]
  | panic _ => trivial
  | never _ => trivial
  | stuck _ => rw [e] at h; exact h

/-! ## One turn of the runner's loop -/

/-- A scorer that may be off, in the evaluator of the scorers. -/
def once (on : Bool) (v : Val F) (s : Scorer F) (q : Val F) (cs : List (Val F)) : M F (Val F) :=
  if on then s.run [v, q, .list cs, stageV] >>= fun rs => s.updateAll [v, .list cs, rs] else pure (.list cs)

theorem ran_ok {α : Type} {past : History F → Past F} {m : M F (Val F)} {read : Val F → Option α} {h t : History F} {a : α} (x : ran past m read h = .ok a t) :
    ∃ v p, m (past h) = .ok v p ∧ read v = some a := by
  unfold ran at x
  split at x
  · rename_i v p e
    split at x
    · rename_i a' r; injection x with x _; exact ⟨v, p, e, x ▸ r⟩
    · cases x
  all_goals cases x

variable {X : Outer F} {b : OutcomeProof.Built} {past : History F → Past F} {L : Components F}

/-- **A turn of the runner's loop is a turn of the scorers' evaluator**, from some past. -/
theorem step_once {k : Built} {q : AttachProof.Query F} {v : Val F} {s : Scorer F} (known : X.part b k.type = some (v, s)) {cs out : List (Val F)}
    (plain : Plain s v q.enc cs) {h t : History F} (x : Within h t ((X.live b past L).scoreStep q cs k) out) :
    ∃ p p', once true v s q.enc cs p = .ok (.list out) p' := by
  obtain ⟨rs, x1, x2⟩ := x.bind
  obtain ⟨before, _, _, _, y1⟩ := x1.call.2
  obtain ⟨_, _, _, _, y2⟩ := x2.call.2
  simp only [Outer.live, known] at y1 y2
  obtain ⟨r, p1, e1, d1⟩ := ran_ok y1
  obtain ⟨w, p2, e2, d2⟩ := ran_ok y2
  have pl := plain (past (h ++ before))
  rw [e1] at pl
  obtain ⟨rs', o, a1, a2, a3⟩ := pl
  cases a1.symm.trans d1
  rw [a3] at e2
  injection e2 with e2 _
  subst e2
  injection d2 with d2
  subst d2
  refine ⟨past (h ++ before), p1, ?_⟩
  show (s.run [v, q.enc, .list cs, stageV] >>= fun rs => s.updateAll [v, .list cs, rs]) _ = _
  rw [OutcomeProof.M.bind_eq, e1]
  show s.updateAll _ p1 = _
  rw [a2]; rfl

theorem on_is {on : Built → AttachProof.Query F → Bool} (ho : ∀ k q, RunnerProof.Gives ((X.live b past L).scorerOn k q) (on k q)) {k : Built} {q : AttachProof.Query F}
    {v : Val F} {s : Scorer F} (known : X.part b k.type = some (v, s)) {o : Bool} (e : s.enable [v, q.enc] = pure (.bool o)) : on k q = o := by
  refine (ho k q [] o [] ?_).symm
  simp only [Outer.live, known, ran, e]; rfl

/-- The first scorer of a list, and the others on what it left. -/
theorem fold_once {on : Built → AttachProof.Query F → Bool} (ho : ∀ k q, RunnerProof.Gives ((X.live b past L).scorerOn k q) (on k q)) {k : Built} {ks : List Built}
    {q : AttachProof.Query F} {v : Val F} {s : Scorer F} (known : X.part b k.type = some (v, s)) {o : Bool} (e : s.enable [v, q.enc] = pure (.bool o))
    {cs out : List (Val F)} (plain : Plain s v q.enc cs) {h t : History F}
    (x : Within h t (((k :: ks).filter (on · q)).foldlM ((X.live b past L).scoreStep q) cs) out) :
    ∃ mid p p', once o v s q.enc cs p = .ok (.list mid) p' ∧ Within h t ((ks.filter (on · q)).foldlM ((X.live b past L).scoreStep q) mid) out := by
  rw [List.filter_cons, on_is ho known e] at x
  cases o
  · exact ⟨cs, {}, {}, rfl, x⟩
  · simp only [ite_true, List.foldlM_cons] at x
    obtain ⟨mid, x1, x2⟩ := x.bind
    obtain ⟨p, p', y⟩ := step_once known plain x1
    exact ⟨mid, p, p', y, x2⟩

/-! ## The five scorers, one at a time -/

section
variable {q : AttachProof.Query F} {k : Dials F} {l : Later F} {ids : List Nat} {carousel : Whole F → F} {s : ColdProof.Switches F} {kn : OutcomeProof.Knobs F}

theorem phoenix_plain (A : Services F) (r : Reads q.req.base.params k) (ps : List (AttachProof.Post F)) :
    Plain (AttachProof.phoenix A) phoenixV q.enc (ps.map AttachProof.Post.enc) :=
  plain_of A (fun _ => rfl) (AttachProof.mark_run A phoenixV) (by
    rw [AttachProof.phoenix_run A r ps]
    exact AttachProof.Ensures.map ((AttachProof.phoenixM_ends A q k ps).mono fun rs e => ⟨rs, e.length, rfl⟩))

theorem immersive_plain (A : Services F) (r : Reads q.req.base.params k) (ps : List (AttachProof.Post F)) :
    Plain (AttachProof.immersive A) immersiveV q.enc (ps.map AttachProof.Post.enc) :=
  plain_of A (fun _ => rfl) (AttachProof.immerse_run A immersiveV) (by
    rw [AttachProof.immersive_run A r ps]
    exact AttachProof.Ensures.map ((AttachProof.immersiveM_ends A q k ps).mono fun rs e => ⟨rs, e.length, rfl⟩))

/-- The parsed `VMRanker::score` gives a list of `Ok`. The first half is from the proof of `AttachProof.ranker_round`. -/
theorem ranker_plain (A : Services F) {ps : List (AttachProof.Post F)} (S : RankSetting A q ps s kn) (b : OutcomeProof.Built)
    {O : OutcomeProof.Outside F} {a : Option (AttachProof.Attach F)} (h : AttachProof.Attached A ps O a) :
    Plain (AttachProof.ranker A) b.enc q.enc (ps.map AttachProof.Post.enc) := by
  refine plain_of A (fun vs => OutcomeProof.b_ours b vs) (AttachProof.rank_update A b.enc) fun t => ?_
  have run : ∃ o t', o.scores.length = ps.length ∧ OutcomeProof.scoreFn A.out [b.enc, q.enc, postsV ps] t =
      ((fun out => .list (out.map fun c => OutcomeProof.okV c.enc)) <$> OutcomeProof.scoreM O b q.full kn (views ps) o) { t with tick := t' } := by
    cases h with
    | none h =>
      have e : postsV ps = .list ((views ps).map OutcomeProof.Cand.enc) := by
        rw [List.map_map]; exact congrArg _ (List.map_congr_left fun p m => (AttachProof.view_enc (h p m)).symm)
      obtain ⟨o, t', c, run⟩ := OutcomeProof.score_run A.out S.laws b q.full S.cold S.knobs (views ps) (by
        intro c m f e
        obtain ⟨c0, m0, rfl⟩ := List.mem_map.mp m
        obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m0
        exact S.counts p.post (List.mem_map_of_mem mp) f e) t
      exact ⟨o, t', by simpa using c.length, by rw [e]; exact run⟩
    | some a h n =>
      obtain ⟨o, t', c, run⟩ := AttachProof.local_post A b q.full ps a S.laws S.cold h (AttachProof.counts_full S.counts) t
      have l : o.scores.length = ps.length := by simpa using c.length
      exact ⟨o, t', l, AttachProof.score_post A b q.full ps a h n o (ColdStartSelection.rank_small A.core.cold (q := q.full.full) S.cold c) kn l t t' run⟩
  obtain ⟨o, t', l, run⟩ := run
  show (OutcomeProof.scoreFn A.out [b.enc, q.enc, postsV ps] t).Sat _
  rw [run]
  refine OutcomeProof.sat_map ?_
  have en := OutcomeProof.scoreM_ensures O b q.full kn (views ps) o { t with tick := t' }
  cases e : OutcomeProof.scoreM O b q.full kn (views ps) o { t with tick := t' } <;> rw [e] at en
  · obtain ⟨ls, r, rfl⟩ := en
    exact ⟨(OutcomeProof.answer O q.full (views ps) o ls r).map .ok, by rw [List.length_map, OutcomeProof.answer_length]; simp, by rw [List.map_map]; rfl⟩
  · trivial
  · trivial
  · exact en

theorem gains_shape (W : PageProof.World F) (gs : List (PageProof.Gain F)) :
    PageProof.gainsV W gs = .list ((gs.map .ok : List (Except (Val F) (PageProof.Gain F))).map (result fun g => g.enc W)) := by
  rw [List.map_map]; rfl

theorem decode_plain {n : Nat} (S : Fits X q k l ids carousel n) (cs : List (Whole F)) (hn : cs.length = n) :
    Plain X.decoder PageProof.decoder q.enc (cs.map Whole.enc) := by
  refine plain_of (enc := Whole.enc) X.A (fun _ => rfl) (decode_update whole X.A.out (blank_page S.blank) PageProof.decoder) fun t => ?_
  have r := decode_score whole (W := X.page) S.unstable S.float (asks S.reads S.later) cs (by rw [hn]; exact S.size) []
  unfold asScore
  simp only [List.map_cons, List.map_nil, query_enc q]
  rcases r with ⟨_, e⟩ | ⟨by_, _, e⟩
  · erw [e]; trivial
  · erw [e]
    exact ⟨_, by rw [List.length_map, List.length_map, PageProof.decodedScores_eq, PageProof.deal_length]; simp [PageProof.scores], gains_shape _ _⟩

theorem explore_plain {n : Nat} (S : Fits X q k l ids carousel n) (cs : List (Whole F)) (hn : cs.length = n) :
    Plain X.explorer PageProof.explorer q.enc (cs.map Whole.enc) := by
  refine plain_of (enc := Whole.enc) X.A (fun _ => rfl) (explore_update whole X.A.out (blank_page S.blank) PageProof.explorer) fun t => ?_
  have r := explore_score whole (W := X.page) S.unstable S.nth S.float (asks S.reads S.later) cs (by rw [hn]; exact S.fuel) (by rw [hn]; exact S.size) []
  unfold asScore
  simp only [List.map_cons, List.map_nil, query_enc q]
  rcases r with ⟨_, e⟩ | ⟨by_, _, e⟩
  · erw [e]; trivial
  · erw [e]
    exact ⟨_, by rw [List.length_map, (PageProof.explored_eq X.page _ _ by_).1]; simp, gains_shape _ _⟩

theorem phoenix_once (A : Services F) (r : Reads q.req.base.params k) (ps : List (AttachProof.Post F)) :
    Ensures (once (AttachProof.phoenixOn A q) phoenixV (AttachProof.phoenix A) q.enc (ps.map AttachProof.Post.enc)) fun v => ∃ out, v = postsV out ∧ PhoenixLeaves A q k ps out := by
  cases h : AttachProof.phoenixOn A q
  · exact .pure ⟨ps, rfl, .off h⟩
  · show Ensures ((AttachProof.phoenix A).run [phoenixV, q.enc, postsV ps, stageV] >>= fun rs => (AttachProof.phoenix A).updateAll [phoenixV, postsV ps, rs]) _
    rw [AttachProof.phoenix_round A r ps]
    exact AttachProof.Ensures.map ((AttachProof.phoenixStage_leaves A q k h ps).mono fun out e => ⟨out, rfl, e⟩)

theorem immersive_once (A : Services F) (r : Reads q.req.base.params k) (ps : List (AttachProof.Post F)) :
    Ensures (once (AttachProof.immersiveOn A q k) immersiveV (AttachProof.immersive A) q.enc (ps.map AttachProof.Post.enc)) fun v => ∃ out, v = postsV out ∧ ImmersiveLeaves A q k ps out := by
  cases h : AttachProof.immersiveOn A q k
  · exact .pure ⟨ps, rfl, .off h⟩
  · show Ensures ((AttachProof.immersive A).run [immersiveV, q.enc, postsV ps, stageV] >>= fun rs => (AttachProof.immersive A).updateAll [immersiveV, postsV ps, rs]) _
    rw [AttachProof.immersive_round A r ps]
    exact AttachProof.Ensures.map ((AttachProof.immersiveStage_leaves A q k h ps).mono fun out e => ⟨out, rfl, e⟩)

/-! ## The whole request -/

theorem five_scorers_listed : ∃ a b c d e : Built, phoenix.scorers = [a, b, c, d, e] ∧ a.type = "PhoenixScorer" ∧ b.type = "ImmersiveVideoScorer" ∧ c.type = "VMRanker" ∧
    d.type = "PageDecodeRerankScorer" ∧ e.type = "PageRlExplorationScorer" :=
  ⟨phoenix.scorers[0]'(by decide +kernel), phoenix.scorers[1]'(by decide +kernel), phoenix.scorers[2]'(by decide +kernel), phoenix.scorers[3]'(by decide +kernel),
    phoenix.scorers[4]'(by decide +kernel), by decide +kernel⟩

/-- **The runner's loop over the published scorers.** Whatever it returns came from `ws` as `Passed` says. -/
theorem runner_five {on : Built → AttachProof.Query F → Bool} (ho : ∀ k q, RunnerProof.Gives ((X.live b past L).scorerOn k q) (on k q)) {ws : List (Whole F)} {sw : Bool}
    (S : Fits X q k l ids carousel ws.length) (R : RankSetting X.A q (ws.map Whole.full) s kn)
    (hs : assoc "EnableRanking" q.req.base.params = some (.bool sw)) (new : ∀ w ∈ ws, w.post.marks.attached = none) {h t : History F} {scored : List (Val F)}
    (x : Within h t ((phoenix.scorers.filter (on · q)).foldlM ((X.live b past L).scoreStep q) (ws.map Whole.enc)) scored) :
    ∃ (first second : List (AttachProof.Post F)) (third final : List (Whole F)), Passed X q k l s sw ws first second third final ∧ scored = final.map Whole.enc := by
  obtain ⟨p1, p2, p3, p4, p5, list, t1, t2, t3, t4, t5⟩ := five_scorers_listed
  rw [list, show ws.map Whole.enc = (ws.map Whole.full).map AttachProof.Post.enc by rw [List.map_map]; rfl] at x
  -- Phoenix
  obtain ⟨m1, _, _, e1, x⟩ := fold_once ho (known := by rw [t1]; rfl) (AttachProof.phoenix_on X.A _ q) (phoenix_plain X.A S.reads _) x
  obtain ⟨first, v1, h1⟩ := AttachProof.ends_ok (phoenix_once X.A S.reads _) e1
  cases v1
  -- the immersive scorer
  obtain ⟨m2, _, _, e2, x⟩ := fold_once ho (known := by rw [t2]; rfl) (AttachProof.immersive_on X.A _ S.reads) (immersive_plain X.A S.reads _) x
  obtain ⟨second, v2, h2⟩ := AttachProof.ends_ok (immersive_once X.A S.reads _) e2
  cases v2
  -- the ranker
  obtain ⟨O, a, at_⟩ := AttachProof.leaves_attached X.A (by
    intro p m; obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m; exact new w mw) h1 h2
  have K := h1.kept.trans h2.kept
  have R' := R.kept K
  obtain ⟨m3, _, _, e3, x⟩ := fold_once ho (known := by rw [t3]; rfl) (OutcomeProof.enable_run X.A.out b q.full hs) (ranker_plain X.A R' b at_) x
  have three : ∃ out, Val.list m3 = postsV out ∧ (if sw then RankLeaves X.A s q second out else out = second) := by
    cases sw
    · exact ⟨second, by injection e3 with e _; exact e.symm, rfl⟩
    · exact AttachProof.ends_ok (AttachProof.rank_leaves X.A R' b at_) e3
  obtain ⟨out, v3, h3⟩ := three
  cases v3
  have posts : out.map (·.post) = (ws.map Whole.full).map (·.post) := by
    have K := K.eq_map (·.post) fun _ _ s => s.post
    cases sw
    · have h3 : out = second := h3
      rw [h3]; exact K
    · exact (RankLeaves.keeps (A := X.A) (s := s) (by exact h3)).1.trans K
  obtain ⟨third, rfl, more, same⟩ := regain ws out posts
  have n3 : third.length = ws.length := by simpa using congrArg List.length more
  rw [show (third.map Whole.full).map AttachProof.Post.enc = third.map Whole.enc by rw [List.map_map]; rfl] at x
  -- page decode
  have on := page_on (X := X) S.reads S.later
  obtain ⟨m4, p, _, e4, x⟩ := fold_once ho (known := by rw [t4]; rfl) on.1 (decode_plain S third n3) x
  have four : ∃ mid : List (Whole F), m4 = mid.map Whole.enc ∧ mid.length = third.length ∧
      (if k.decode then whole.Same third mid ∧ (whole.views mid).map (·.prob) = (whole.views third).map (·.prob) ∧
        ∃ by_, PageProof.Dealt X.fm (whole.views third) (whole.views mid) by_ (PageProof.decodeOrder by_ (PageProof.slots (whole.views third))) else mid = third) := by
    rcases turn_decode S third n3 p with ⟨_, e⟩ | ⟨mid, e, d⟩
    · cases (show _ = _ from e.symm.trans e4)
    · have e := e.symm.trans e4
      injection e with e _
      injection e with e
      refine ⟨mid, e.symm, ?_, d⟩
      cases hk : k.decode <;> rw [hk] at d
      · have d : mid = third := d; rw [d]
      · exact (And.left d).1
  obtain ⟨mid, rfl, n4, h4⟩ := four
  -- exploration
  obtain ⟨m5, p, _, e5, x⟩ := fold_once ho (known := by rw [t5]; rfl) on.2 (explore_plain S mid (n4.trans n3)) x
  rcases turn_explore S mid (n4.trans n3) p with ⟨_, e⟩ | ⟨final, e, h5⟩
  · cases (show _ = _ from e.symm.trans e5)
  · have e := e.symm.trans e5
    injection e with e _
    injection e with e
    subst e
    exact ⟨first, second, third, final, ⟨h1, h2, h3, ⟨mid, h4, h5⟩, more, same⟩, x.pure⟩

theorem halves_result {C : Type} (V : Lens F C) (r : List C × List C) : halves (resultOf V r) = some (r.1.map V.enc, r.2.map V.enc) := rfl

/-- **Where the query `q₂` and the list `kept` of the scorers come from.** The query hydrators that are on made `q₂` of `q₀`, in two rounds. The sources that are on gave
`rs`, the hydrators made `hydrated` of that, and `kept` is what the parsed loop over the published filters left. `lost` are cancelled hydrator tasks. -/
def Arrives (on : Built → AttachProof.Query F → Bool) (L : Components F) (G : StageProof.Fetches (AttachProof.Query F) (Val F) Built)
    (query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)) (part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F))
    (q₀ : AttachProof.Query F) (h t : History F) (q₂ : AttachProof.Query F) (kept : List (Val F)) : Prop :=
  ∃ q₁ rs hydrated dropped,
    (∃ m, m <+: t ∧ q₁ = Delivery.hydrateQuery ((phoenix.query.filter (on · q₀)).map fun k => (query (h ++ m) k).toDelivery) q₀) ∧
    (∃ m, m <+: t ∧ q₂ = Delivery.hydrateQuery ((phoenix.dependent.filter (on · q₁)).map fun k => (query (h ++ m) k).toDelivery) q₁) ∧
    Within h t (G.join ((phoenix.sources.filter (on · q₂)).map (StageProof.sourceCall q₂))) rs ∧
    (∃ m lost, m <+: t ∧ hydrated = Delivery.runHydrators (RunnerProof.disable lost (phoenix.hydrators.map fun k => (part (h ++ m) k).comp.toDelivery)) q₂ (rs.flatMap (·.getD []))) ∧
    Within h t ((phoenix.filters.filter (on · q₂)).foldlM (L.filterStep q₂ "PipelineStage::Filter") (hydrated, [])) (kept, dropped)

/-- **The published pipeline, from its own text.** `done` is a finished run of the parsed `execute_stages` with the components that the parsed constructor
lists. The five scorers and the selector are their parsed texts (`Outer.live`). All other components are arbitrary.

There is a query `q₂`, which the hydrators made, and a list `kept`, which the sources, hydrators and filters left (`Arrives`). The loop turned `kept` into `scored`, and the
selector turned `scored` into `sel`. If `kept` are posts `ws` and `q₂` has the switches, then `scored` came from `ws` as `Passed` says and `sel` from that
as `Selected` says. The posts in the response are the first 35 that the stages after the selection leave of `sel`. -/
theorem in_request {on : Built → AttachProof.Query F → Bool} {G : StageProof.Fetches (AttachProof.Query F) (Val F) Built}
    {query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)} {part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F)}
    {sched : History F → HydrationProof.Sched (AttachProof.Query F) (Val F)} {dropped : History F → Bool} {flag : String → AttachProof.Query F → Bool}
    {q₀ : AttachProof.Query F} {h t : History F} {v : StageProof.Val (AttachProof.Query F) (Val F) Built} {outs : List (StageProof.Val (AttachProof.Query F) (Val F) Built)}
    (o : WiringProof.Conditioned on (X.live b past L) G query part) (selects : ∀ q, on phoenix.selector q = true)
    (sorts : (phoenix.crew query part sched dropped).Sorts)
    (done : StageProof.run (RunnerProof.composed (phoenix.leaves flag (X.live b past L)) (phoenix.fetches G) (phoenix.crew query part sched dropped))
      StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t) :
    ∃ q₂ kept scored sel, Arrives on (X.live b past L) G query part q₀ h t q₂ kept ∧ Within h t ((phoenix.scorers.filter (on · q₂)).foldlM ((X.live b past L).scoreStep q₂) kept) scored ∧
      Within h t ((X.live b past L).selectorRun phoenix.selector q₂ scored) sel ∧
      (∀ (ws : List (Whole F)) k l ids carousel s kn sw, kept = ws.map Whole.enc → Fits X q₂ k l ids carousel ws.length → RankSetting X.A q₂ (ws.map Whole.full) s kn →
        assoc "EnableRanking" q₂.req.base.params = some (.bool sw) → (∀ w ∈ ws, w.post.marks.attached = none) →
        ∃ first second third final order, Passed X q₂ k l s sw ws first second third final ∧ scored = final.map Whole.enc ∧
          Selected X (wanted q₂ k l ids) final order ∧
          let r := chosen whole (wanted q₂ k l ids) X.fm carousel order final
          sel = (r.1.map Whole.enc, r.2.map Whole.enc)) ∧
      ∃ m post g filtered retrieved, m <+: t ∧
        post = Delivery.runHydrators ((phoenix.post.filter (on · q₂)).map fun k => (part (h ++ m) k).comp.toDelivery) q₂ sel.1 ∧
        Within h t ((phoenix.postFilters.filter (on · q₂)).foldlM ((X.live b past L).filterStep q₂ "PipelineStage::PostSelectionFilter") (post, [])) g ∧
        v = StageProof.ResponseV { query := q₂, retrieved, filtered, selected := g.1.take 35, nonSelected := sel.2 ++ g.1.drop 35 } := by
  obtain ⟨q₁, q₂, rs, hydrated, f, scored, sel, post, g, a1, a2, a3, ⟨a4, lost, a5, -, a6⟩, a7, loop, select, ⟨m, m1, m2⟩, after, e, -⟩ := WiringProof.wired_stages o phoenix flag sorts done
  rw [ite_eq_left (selects q₂)] at select
  refine ⟨q₂, f.1, scored, sel, ⟨q₁, rs, hydrated, f.2, a1, a2, a3, ⟨a4, lost, a5, a6⟩, a7⟩, loop, select, ?_, m, post, g, _, _, m1, m2, after, e⟩
  intro ws k l ids carousel s kn sw hk S R hs new
  rw [hk] at loop
  obtain ⟨first, second, third, final, P, rfl⟩ := runner_five o.scorerOn S R hs new loop
  obtain ⟨before, _, _, _, y⟩ := select
  have name : phoenix.selector.type = "TopKScoreSelector" := by decide +kernel
  simp only [Outer.live, name, ite_true] at y
  obtain ⟨w, p, y1, y2⟩ := ran_ok y
  obtain ⟨order, perm, sorted, h⟩ := selector_run S final P.length (past (_ ++ before))
  refine ⟨first, second, third, final, order, P, rfl, ⟨perm, sorted⟩, ?_⟩
  rcases h with ⟨-, e⟩ | ⟨-, e⟩
  · cases (show _ = _ from e.symm.trans y1)
  · have e := e.symm.trans y1
    injection e with e _
    subst e
    exact (Option.some.inj ((halves_result whole _).symm.trans y2)).symm
end
end FiveProof
