import PageProof.Cut
import WiringProof.Stateful

/-!
The two scorers and the selector inside a whole request.

`World.decodeTurn` and `World.exploreTurn` ask `enable` and then run a scorer. That is written by hand. Here the text does it: the parsed
constructor of `PhoenixCandidatePipeline` gives the list of scorers, and the parsed `execute_stages`, `score` and `select` of
`candidate_pipeline.rs` ask each `enable`, run those that are on and select. `Plays` says what is still assumed: that the runner's questions
to a component of this type are answered by the parsed `enable`, `Scorer::run`, `score`, `update_all` and `update` of that scorer.
-/
namespace PageProof
open Bridge SelectorProof
open OutcomeProof (Outside Past)
open TopKProof (Request Post)
open WiringProof (Built Within phoenix)
open StageRunner (Returns)
open RunnerProof (Gives Made)
variable {F : Type}

/-- Runs of the runner whose requests are `Request`s and whose posts are values, as the parsed scorers read them. -/
abbrev Run (F α : Type) := StageProof.M (Request F) (Val F) Built α
abbrev Components (F : Type) := StageProof.Leaves (Request F) (Val F) Built

/-- A run of the scorer's evaluator as an answer in the runner. It makes no call that the runner records. -/
def ran (m : OutcomeProof.M F (Val F)) : Run F (Val F) := fun _ => match m {} with
  | .ok v _ => .ok v []
  | .panic _ => .panic []
  | .never _ => .never []
  | .stuck _ => .stuck

def known {α : Type} : Option α → Run F α
  | .some a => pure a
  | .none => StageProof.stuck

/-- `Vec<Result<PostCandidate, String>>` as the runner sees it: it does not keep the text of an error. -/
def resultOf : Val F → Option (Option (Val F))
  | .ctor "Ok" [v] => .some (.some v)
  | .ctor "Err" [_] => .some .none
  | _ => .none
def resultsOf : Val F → Option (List (Option (Val F)))
  | .list vs => vs.mapM resultOf
  | _ => .none
def resultV : Option (Val F) → Val F
  | .some v => .ctor "Ok" [v]
  | .none => .ctor "Err" [.str ""]
def listOf : Val F → Option (List (Val F))
  | .list vs => .some vs
  | _ => .none

def stage : Val F := .str "PipelineStage::Scorer"

/-- **The component `k` is this scorer**: its `enable`, `run` and `update_all` are runs of the parsed texts. -/
structure Plays (L : Components F) (W : World F) (O : Outside F) (k : Built) (who : Val F) (enable : Rs)
    (score : List (Arg F) → Env F → Res F (Val F)) (update : Rs) : Prop where
  on : ∀ q, L.scorerOn k q = match callFn { fm := W.fm } "Self" enable [.val who, .val q.enc] [] with
    | .ok (.bool b) _ => pure b
    | _ => StageProof.stuck
  run : ∀ q cs, L.scorerRun k q cs = ran (OutcomeProof.runFn O (asScore score) [who, q.enc, .list cs, stage]) >>= fun v => known (resultsOf v)
  apply : ∀ cs rs, L.scorerApply k cs rs =
    ran (OutcomeProof.updateAllFn O (OutcomeProof.updateFn O update) [who, .list cs, .list (rs.map resultV)]) >>= fun v => known (listOf v)

/-- The two lists of a `SelectResult`. -/
def halves (v : Val F) : Option (List (Val F) × List (Val F)) := do
  let a ← (OutcomeProof.fieldOf "selected" v).bind listOf
  let b ← (OutcomeProof.fieldOf "non_selected" v).bind listOf
  return (a, b)

/-- **The pipeline's components of these three types are the published ones.** `Selector::run` only measures and calls `select`.
That is taken from reading and not from a parsed text. -/
structure Cast (L : Components F) (W : World F) (T : TopKProof.World F) (O : Outside F) : Prop where
  decode : ∀ k : Built, k.type = "PageDecodeRerankScorer" → Plays L W O k decoder Src.decodeEnable W.decodeScore OutcomeProof.Src.decodeUpdate
  explore : ∀ k : Built, k.type = "PageRlExplorationScorer" → Plays L W O k explorer Src.exploreEnable W.exploreScore OutcomeProof.Src.exploreUpdate
  selectorRun : ∀ k : Built, k.type = "TopKScoreSelector" → ∀ q cs, L.selectorRun k q cs = fun _ => match T.select [.val me, .val q.enc, .val (.list cs)] [] with
    | .ok v _ => match halves v with
      | .some r => .ok r []
      | .none => .stuck
    | .panic => .panic []
    | _ => .stuck

/-! ## One scorer in the loop -/

theorem results_gains (W : World F) (gs : List (Gain F)) : resultsOf (gainsV W gs) = .some (gs.map fun g => .some (g.enc W)) := by
  unfold resultsOf gainsV
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.mapM_cons, okV, resultOf]; simp only [okV] at ih; rw [ih]; rfl

/-- If the scorer returns, a turn of the runner's loop leaves what `stageFn` leaves. -/
theorem step_returns {L : Components F} {W : World F} {O : Outside F} {k : Built} {self : Val F} {enable update : Rs}
    {score : List (Arg F) → Env F → Res F (Val F)} (P : Plays L W O k self enable score update) (own : ∀ vs, OutcomeProof.ours (self :: vs) = true)
    (q : Request F) {cs vs : List (Val F)} {gs : List (Gain F)} (hl : gs.length = cs.length)
    (h : score [.val self, .val q.enc, .val (.list cs)] [] = .ok (gainsV W gs) [])
    (hs : OutcomeProof.stageFn O (asScore score) (OutcomeProof.updateFn O update) self q.enc stage cs {} = .ok (.list vs) {}) :
    Returns (L.scoreStep q cs k) vs := by
  have r : OutcomeProof.runFn O (asScore score) [self, q.enc, .list cs, stage] {} = .ok (gainsV W gs) {} := by
    rw [OutcomeProof.run_run O _ _ _ _ own, show asScore score [self, q.enc, .list cs] {} = .ok (gainsV W gs) {} by simp [asScore, h]]
    simp [gainsV, hl]
  have u : OutcomeProof.updateAllFn O (OutcomeProof.updateFn O update) [self, .list cs, gainsV W gs] {} = .ok (.list vs) {} := by
    have e : OutcomeProof.M.bind (OutcomeProof.runFn O (asScore score) [self, q.enc, .list cs, stage]) (fun rs =>
      OutcomeProof.updateAllFn O (OutcomeProof.updateFn O update) [self, .list cs, rs]) {} = .ok (.list vs) {} := hs
    unfold OutcomeProof.M.bind at e
    rw [r] at e; exact e
  have b : (.list ((gs.map fun g => Option.some (g.enc W)).map resultV) : Val F) = gainsV W gs := by
    unfold gainsV; rw [List.map_map]; rfl
  unfold StageProof.Leaves.scoreStep
  refine .bind (a := gs.map fun g => .some (g.enc W)) (.call _ fun h => ?_) (.call _ fun h => ?_)
  · rw [P.run]
    exact ⟨_, StageProof.run_bind (a := gainsV W gs) (t := []) (u := []) (by simp only [ran, r]) (by simp only [results_gains, known, StageProof.pure_def])⟩
  · rw [P.apply, b]
    exact ⟨_, StageProof.run_bind (a := .list vs) (t := []) (u := []) (by simp only [ran, u]) (by simp only [listOf, known, StageProof.pure_def])⟩

theorem plays_on {L : Components F} {W : World F} {O : Outside F} {k : Built} {self : Val F} {enable update : Rs}
    {score : List (Arg F) → Env F → Res F (Val F)} (P : Plays L W O k self enable score update) {q : Request F} {b : Bool}
    (h : callFn { fm := W.fm } "Self" enable [.val self, .val q.enc] [] = .ok (.bool b) []) : Returns (L.scorerOn k q) b := by
  rw [P.on, h]; exact .pure b

/-- **The last two turns of the loop**: those that are on, one after the other. -/
theorem last_two {L : Components F} {W : World F} {T : TopKProof.World F} {O : Outside F} (C : Cast L W T O) {d e : Built}
    (hd : d.type = "PageDecodeRerankScorer") (he : e.type = "PageRlExplorationScorer") {q : Request F} {ps : List (String × Val F)} {k : Knobs F}
    {on : Built → Request F → Bool} (ho : ∀ k q, Gives (L.scorerOn k q) (on k q)) (hU : UnstableSort W.unstable) (hN : Nth W.nth)
    (H : FloatLaws W.fm) (b : Blank W) (a : Asks q.fields ps k) (cs : List (Cand F)) (hf : cs.length < W.fuel) (hl : cs.length < 2 ^ 64)
    (hc : Clean W.fm (scores cs)) (hq : W.Quiet) :
    ∃ cs2, Returns (([d, e].filter (on · q)).foldlM (L.scoreStep q) (cs.map Cand.enc)) (cs2.map Cand.enc) ∧
      Dealt W.fm cs cs2 (ranks W.fm (scores cs)) (W.pageOrder k cs) := by
  obtain ⟨cs1, cs2, e1, e2, l1, dealt⟩ := page_run_length hU hN H b O a stage stage cs hf hl hc hq {}
  refine ⟨cs2, ?_, dealt⟩
  have onD : on d q = k.decode := by
    obtain ⟨t, x⟩ := plays_on (C.decode d hd) (decodeEnable_run W.fm a []) []
    exact (ho d q _ _ _ x).symm
  have onE : on e q = k.explore := by
    obtain ⟨t, x⟩ := plays_on (C.explore e he) (exploreEnable_run W.fm a []) []
    exact (ho e q _ _ _ x).symm
  have s1 : k.decode = true → Returns (L.scoreStep q (cs.map Cand.enc) d) (cs1.map Cand.enc) := by
    intro h
    rw [decodeTurn_eq W O a, h] at e1
    replace e1 : W.decodeStage O q.fields stage cs {} = .ok (.list (cs1.map Cand.enc)) {} := e1
    rcases decodeScore_run hU H a cs hl [] with ⟨n, _⟩ | ⟨by_, _, r⟩
    · exact absurd ⟨hc, hq⟩ n
    · exact step_returns (C.decode d hd) (fun _ => rfl) q (by rw [List.length_map, decodedScores_eq, deal_length]; simp [scores]) r e1
  have s2 : k.explore = true → Returns (L.scoreStep q (cs1.map Cand.enc) e) (cs2.map Cand.enc) := by
    intro h
    rw [exploreTurn_eq W O a, h] at e2
    replace e2 : W.exploreStage O q.fields stage cs1 {} = .ok (.list (cs2.map Cand.enc)) {} := e2
    rcases exploreScore_run hU hN H a cs1 (l1 ▸ hf) (l1 ▸ hl) [] with ⟨_, r⟩ | ⟨by_, _, r⟩
    · have p : W.exploreStage O q.fields stage cs1 {} = .panic {} := stage_panics O _ _ _ _ _ (fun _ => rfl) _ {} r
      rw [p] at e2; cases e2
    · exact step_returns (C.explore e he) (fun _ => rfl) q (by simpa using (explored_eq W k cs1 by_).1) r e2
  have n1 : k.decode = false → cs1.map Cand.enc = cs.map Cand.enc := by
    intro h
    rw [decodeTurn_eq W O a, h] at e1
    injection e1 with e _; injection e with e; exact e.symm
  have n2 : k.explore = false → cs2.map Cand.enc = cs1.map Cand.enc := by
    intro h
    rw [exploreTurn_eq W O a, h] at e2
    injection e2 with e _; injection e with e; exact e.symm
  cases hd' : k.decode <;> cases he' : k.explore <;> simp only [List.filter_cons, List.filter_nil, onD, onE, hd', he', Bool.false_eq_true, ite_false, ite_true, List.foldlM_cons, List.foldlM_nil]
  · rw [n2 he', n1 hd']; exact .pure _
  · rw [← n1 hd']; exact (s2 he').bind (.pure _)
  · rw [n2 he']; exact (s1 hd').bind (.pure _)
  · exact (s1 hd').bind ((s2 he').bind (.pure _))

/-! ## The published list -/

/-- **From the parsed constructor**: the two scorers are the last two of five, in this order, and the selector is `TopKScoreSelector`. -/
theorem published_scorers : ∃ early d e, phoenix.scorers = early ++ [d, e] ∧ early.map (·.type) = ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker"] ∧
    d.type = "PageDecodeRerankScorer" ∧ e.type = "PageRlExplorationScorer" ∧ phoenix.selector.type = "TopKScoreSelector" ∧ phoenix.size = 35 :=
  ⟨phoenix.scorers.take 3, phoenix.scorers[3]'(by decide +kernel), phoenix.scorers[4]'(by decide +kernel), by decide +kernel⟩

theorem _root_.WiringProof.Within.returned {α : Type} {h t : StageProof.Trace (Request F) (Val F) Built} {m : Run F α} {a b : α}
    (x : Within h t m b) (g : Returns m a) : b = a := by
  obtain ⟨before, inner, _, _, y⟩ := x
  obtain ⟨_, z⟩ := g (h ++ before)
  rw [z] at y; injection y with y _; exact y.symm

/-- What the two scorers and the selector did in a finished request whose hydrated query was `q`, if `mid` is the list after the scorers
before them. `ds` are the same posts as records. -/
def PageDone (W : World F) (T : TopKProof.World F) (q : Request F) (mid scored : List (Val F)) (s : List (Val F) × List (Val F)) : Prop :=
  ∀ (ds : List (Cand F)) ps (k : Knobs F) (score : Post F → F), mid = ds.map Cand.enc → Asks q.fields ps k → ds.length < W.fuel → ds.length < 2 ^ 64 →
    Clean W.fm (scores ds) → TopKSelection.Laws T q score → T.sel.fm = W.fm → ds.length < T.sel.fuel →
    ∃ ds', scored = ds'.map Cand.enc ∧ Dealt W.fm ds ds' (ranks W.fm (scores ds)) (W.pageOrder k ds) ∧
      let chosen := (ranks W.fm (scores ds')).filter (contends q ds)
      let r := TopKProof.pickFrom W.fm score q (postsAt ds' chosen) (ds'.map Cand.full)
      s = (r.1.map Post.enc, r.2.map Post.enc)

/-- **In every finished request of the published pipeline**, whatever the other components do: the scorers that are on before the two gave
some list `mid`, the two scorers dealt its scores along `pageOrder`, and `select` took the first 50 contenders by those scores. -/
theorem in_request {L : Components F} {W : World F} {T : TopKProof.World F} {O : Outside F} (C : Cast L W T O)
    (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm) (b : Blank W) (hq : W.Quiet)
    {on : Built → Request F → Bool} {R : StageProof.Fetches (Request F) (Val F) Built}
    {query : StageProof.Trace (Request F) (Val F) Built → Built → HydrationProof.QueryComp (Request F)}
    {part : StageProof.Trace (Request F) (Val F) Built → Built → Hydration.Part (Request F) (Val F)}
    {sched : StageProof.Trace (Request F) (Val F) Built → HydrationProof.Sched (Request F) (Val F)}
    {dropped : StageProof.Trace (Request F) (Val F) Built → Bool} {flag : String → Request F → Bool}
    {q : Request F} {h t : StageProof.Trace (Request F) (Val F) Built} {v : StageProof.Val (Request F) (Val F) Built}
    (o : WiringProof.Conditioned on L R query part) (selects : ∀ q, on phoenix.selector q = true)
    (did : WiringProof.Did on phoenix flag L R query part sched dropped q h t v) :
    ∃ q₂ kept mid scored s, Within h t ((phoenix.scorers.filter (on · q₂)).foldlM (L.scoreStep q₂) kept) scored ∧
      Within h t (((phoenix.scorers.take 3).filter (on · q₂)).foldlM (L.scoreStep q₂) kept) mid ∧
      Within h t (L.selectorRun phoenix.selector q₂ scored) s ∧ PageDone W T q₂ mid scored s := by
  obtain ⟨_, q₂, _, _, f, scored, s, _, _, -, -, -, -, -, m, sel, -⟩ := did
  rw [ite_eq_left (selects q₂)] at sel
  obtain ⟨early, d, e, hs, he, hd, he', hsel, -⟩ := published_scorers
  have len : early.length = 3 := by simpa using congrArg List.length he
  have m' := m
  rw [hs, List.filter_append, List.foldlM_append] at m'
  obtain ⟨mid, m1, m2⟩ := m'.bind
  refine ⟨q₂, f.1, mid, scored, s, m, by rw [hs, ← len, List.take_left]; exact m1, sel, ?_⟩
  intro ds ps k score hm a hf hl hc laws same hf'
  subst hm
  obtain ⟨ds', x, dealt⟩ := last_two C hd he' (q := q₂) o.scorerOn hU hN H b a ds hf hl hc hq
  have e1 := m2.returned x
  refine ⟨ds', e1, dealt, ?_⟩
  have hc' : Clean W.fm (scores ds') := clean_perm dealt.multiset hc
  have run := TopKSelection.select_source laws (ds'.map Cand.full) [] (by
    intro p mp
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mp).1
    rw [same]; exact hc' _ (List.mem_map_of_mem mc)) (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [List.length_map, dealt.length]; exact hf'))
  unfold TopKProof.pick at run
  rw [same, ordered_ranks H hc', dealt.contends] at run
  obtain ⟨before, inner, rest, -, y⟩ := sel
  have enc : ds'.map Cand.enc = (ds'.map Cand.full).map Post.enc := by rw [List.map_map]; rfl
  rw [C.selectorRun _ hsel, e1, enc, show [.val me, .val q₂.enc, .val (.list ((ds'.map Cand.full).map Post.enc))] = TopKSelection.args q₂ (ds'.map Cand.full) from rfl, run] at y
  injection y with y _
  exact y.symm

/-! ## `Cast` can be met -/

/-- The components `L` with these three types answered by the parsed texts. -/
def staged (L : Components F) (W : World F) (T : TopKProof.World F) (O : Outside F) : Components F := { L with
  scorerOn := fun k q =>
    let ask (enable : Rs) (self : Val F) : Run F Bool := match callFn { fm := W.fm } "Self" enable [.val self, .val q.enc] [] with
      | .ok (.bool b) _ => pure b
      | _ => StageProof.stuck
    if k.type = "PageDecodeRerankScorer" then ask Src.decodeEnable decoder
    else if k.type = "PageRlExplorationScorer" then ask Src.exploreEnable explorer else L.scorerOn k q
  scorerRun := fun k q cs =>
    let go (score : List (Arg F) → Env F → Res F (Val F)) (self : Val F) : Run F (List (Option (Val F))) :=
      ran (OutcomeProof.runFn O (asScore score) [self, q.enc, .list cs, stage]) >>= fun v => known (resultsOf v)
    if k.type = "PageDecodeRerankScorer" then go W.decodeScore decoder
    else if k.type = "PageRlExplorationScorer" then go W.exploreScore explorer else L.scorerRun k q cs
  scorerApply := fun k cs rs =>
    let go (update : Rs) (self : Val F) : Run F (List (Val F)) :=
      ran (OutcomeProof.updateAllFn O (OutcomeProof.updateFn O update) [self, .list cs, .list (rs.map resultV)]) >>= fun v => known (listOf v)
    if k.type = "PageDecodeRerankScorer" then go OutcomeProof.Src.decodeUpdate decoder
    else if k.type = "PageRlExplorationScorer" then go OutcomeProof.Src.exploreUpdate explorer else L.scorerApply k cs rs
  selectorRun := fun k q cs => if k.type = "TopKScoreSelector" then
      (fun _ => match T.select [.val me, .val q.enc, .val (.list cs)] [] with
        | .ok v _ => match halves v with
          | .some r => .ok r []
          | .none => .stuck
        | .panic => .panic []
        | _ => .stuck)
    else L.selectorRun k q cs }

/-- So the hypothesis is not empty: any other components can be completed to a pipeline that meets it. -/
theorem staged_cast (L : Components F) (W : World F) (T : TopKProof.World F) (O : Outside F) : Cast (staged L W T O) W T O where
  decode k h := by constructor <;> intros <;> simp only [staged, h, ite_true]
  explore k h := by constructor <;> intros <;> simp only [staged, h, ite_true] <;> rfl
  selectorRun k h := by intros; simp only [staged, h]; rfl
end PageProof
