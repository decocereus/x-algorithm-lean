import RequestPathProof.Calls

/-! The request that leaves the parsed `VMRanker::score`. -/
namespace RequestPathProof
open Bridge (Val FloatModel assoc optV)
open ForYou.Scoring (Arith Post')
open OutcomeProof (Outside Built Knobs Event Label Past M Out scoreM askM topicsM labelsM locals labelled liftOf scoreFn)
open LocalValueProof (Holds)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable {α : Type} [Arith α] {fm : FloatModel α}

/-- What the two services answer has the Rust types: topics are options, and the quality of a label is a `VideoQualityLabels`. -/
structure Typed (O : Outside α) : Prop where
  topics : ∀ vs past ts, O.topics vs past = .gave ts → ∃ us : List (Option (Val α)), ts = us.map (optV id)
  labels : ∀ vs past ls, O.labels vs past = .gave ls → ∀ l ∈ ls, ∃ q : Quality, l.quality = q.enc

/-- `ts` and `ls` are what the two services answered in this run. A service that was not asked gave the empty list. -/
structure Answered (O : Outside α) (h : Shape) (vs : List (Val α)) (ts : List (Option (Val α))) (ls : List (Label α)) : Prop where
  topics : if h.postTopics then ∃ past, O.topics vs past = .gave (ts.map (optV id)) else ts = []
  labels : if h.ineligible then ∃ past, O.labels vs past = .gave ls else ls = []

/-- **Row `r` of the message is about the candidate `c`**, whose post is `p`. `s` and `lift` are from the cold start, and `T` and `l` are the topic and the
label at the same place, if there are any. -/
structure About (E : Elsewhere α) (h : Shape) (p : Post' α × Extras α) (c : OutcomeProof.Cand α) (s : Option α) (lift : Option Nat) (T : Option (Val α))
    (l : Option (Label α)) (marks : Marks) (r : Row α) : Prop where
  post : r.post = p.1
  score : r.score = s
  lift : r.lift = lift
  /-- The cached weighted score of the candidate. The local one is not sent. -/
  weighted : r.weighted = if h.omitCached then none else c.weighted
  extra : r.extra = p.2.extra
  ids : r.ids = p.2.ids.getD []
  favs : r.favs = if h.counts then p.2.favs else none
  reposts : r.reposts = if h.counts then p.2.reposts else none
  topics : r.sheet.topics = T
  marks : r.sheet.labels.marks = if l.isSome then marks else {}
  /-- A label can set the negative mark and cannot clear it. -/
  negative : r.sheet.labels.negative = (c.negative || l.any (·.negative))
  /-- And the same for each quality mark. -/
  quality : ∀ x : Quality, c.quality = x.enc → (l = none → r.sheet.labels.quality = x) ∧
    ∀ y (z : Quality), l = some y → y.quality = z.enc → r.sheet.labels.quality = x.union z
  sheet : r.sheet = if pays h p.2 T r.sheet.labels then sheetOf E h c.enc p.2 T r.sheet.labels else {}

/-- **The request `R` is about the candidates `cs`**: one row for each, in their order. -/
structure Sent (E : Elsewhere α) (f : Flags) (a : Ask α) (q : OutcomeProof.Req α) (cs : List (OutcomeProof.Cand α)) (ps : List (Post' α × Extras α))
    (o : ColdProof.Outcome α) (ts : List (Option (Val α))) (ls : List (Label α)) (marks : Nat → Marks) (R : Request α) : Prop where
  length : R.rows.length = cs.length
  posts : R.rows.map (·.post) = ps.map (·.1)
  each : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → ∃ r, R.rows[i]? = some r ∧
    About E (shapeOf f a) p c o.scores[i]? (liftOf o i) (ts[i]?.join) ls[i]? (marks i) r
  /-- All other fields. -/
  others : R = { requestOf E (shapeOf f a) f a q.enc [] [] ts [] with rows := R.rows, payload :=
    (if (shapeOf f a).debias || (shapeOf f a).historyTopics || (shapeOf f a).postTopics then
      some (E.payload q.enc (cs.map OutcomeProof.Cand.enc) (shapeOf f a).debias (shapeOf f a).historyTopics (shapeOf f a).postTopics) else none) }

section
variable {E : Elsewhere α} {f : Flags} {a : Ask α} {q : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {ps : List (Post' α × Extras α)}
  {o : ColdProof.Outcome α} {O : Outside α} {marks : List (Val α) → List (Event α) → Nat → Marks}

/-- The parsed `build` on what `score` hands it. -/
theorem build_sent (Q : Reads' q f a) (len : ps.length = cs.length) (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2)
    (ts : List (Option (Val α))) (ls : List (Label α)) (typed : ∀ l ∈ ls, ∃ x : Quality, l.quality = x.enc) (x : Val α) (past : List (Event α)) :
    ∃ mk R, (∃ vs, mk = marks vs past) ∧ Sent E f a q cs ps o ts ls mk R ∧
      buildText fm E marks [x, q.enc, .list (cs.map OutcomeProof.Cand.enc),
        .list ((labelled (withRequest fm O E marks) (locals (withRequest fm O E marks) q cs o) ls).map OutcomeProof.Cand.enc), .list (ts.map (optV id)),
        .list (ls.map Label.enc)] past = .gave R.enc := by
  generalize hO : withRequest fm O E marks = O'
  obtain ⟨gs, ge, gp⟩ := givens cs ps len hold
  have cq : ∀ (i : Nat) c, cs[i]? = some c → ∃ x : Quality, c.quality = x.enc := by
    intro i c hc
    have : i < ps.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp hc).1
    exact (hold i c _ hc (List.getElem?_eq_getElem this)).2.quality
  have un : ∀ x y : Quality, O'.union x.enc y.enc = (x.union y).enc := by intro x y; subst hO; exact union_text x y
  have outq : ∀ c ∈ labelled O' (locals O' q cs o) ls, ∃ x : Quality, c.quality = x.enc := by
    intro y hy
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    rw [labelled_at, local_at', Option.map_map] at hi
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨x, hx⟩ := cq i c hc
    cases hl : ls[i]? with
    | none => exact ⟨x, by simp [OutcomeProof.localOne, hx]⟩
    | some l =>
      obtain ⟨z, hz⟩ := typed l (List.mem_of_getElem? hl)
      exact ⟨x.union z, by simp [OutcomeProof.localOne, OutcomeProof.Cand.label, hx, hz, un]⟩
  obtain ⟨ns, ne, np⟩ := nears _ outq
  let vs := [x, q.enc, .list (gs.map Given.enc), .list (ns.map Near.enc), .list (ts.map (optV id)), .list (ls.map Label.enc)]
  obtain ⟨Ls, le, lp, lm⟩ := labels_given (marks vs past) ls 0 typed
  have run := build_text (fm := fm) E marks Q x gs ns ts _ Ls past le
  refine ⟨marks vs past, _, ⟨vs, rfl⟩, ?_, by rw [← ge, ← ne]; exact run⟩
  have glen : gs.length = cs.length := by simpa using congrArg List.length ge
  have nlen : ns.length = cs.length := by simpa [OutcomeProof.labelled_length, locals] using congrArg List.length ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (rowsOf ..).length = _; rw [rows_length, glen, nlen, Nat.min_self]
  · show (rowsOf ..).map _ = _; rw [rows_all (nlen.trans glen.symm), ← gp, List.map_map]; rfl
  · intro i c p hc hp
    obtain ⟨g, hg, eg⟩ := map_at (g := id) (gp.trans (List.map_id _).symm) hp
    obtain ⟨g', hg', ec⟩ := map_at ge hc
    cases hg.symm.trans hg'
    have hy := labelled_at O' (locals O' q cs o) ls i
    rw [local_at', hc] at hy
    simp only [Option.map_some] at hy
    obtain ⟨n, hn, en⟩ := map_at np hy
    simp only [Prod.mk.injEq] at en
    obtain ⟨e1, e2, e3, e4⟩ := en
    refine ⟨_, by show (rowsOf ..)[i]? = _; rw [row_at, hg, hn]; rfl, ?_⟩
    have gpost : g.post = p.1 := congrArg Prod.fst eg
    have gmore : g.more = p.2 := congrArg Prod.snd eg
    have L := labels_arrive (E := E) (h := shapeOf f a) g n (ts[i]?.join) (labelsAt Ls n i)
    have llen : Ls.length = ls.length := by simpa using congrArg List.length lp
    constructor
    · exact gpost
    · show n.score = _; rw [e1]; cases ls[i]? <;> rfl
    · show n.lift = _; rw [e2]; cases ls[i]? <;> rfl
    · show (if _ then none else g.post.weighted_score) = _; rw [gpost, (hold i c p hc hp).1.cached]
    · show g.more.extra = _; rw [gmore]
    · show g.more.ids.getD [] = _; rw [gmore]
    · show (if _ then g.more.favs else none) = _; rw [gmore]
    · show (if _ then g.more.reposts else none) = _; rw [gmore]
    · exact topics_arrive ..
    · rw [L]
      show (Ls[i]?.getD {}).marks = _
      cases hl : ls[i]? with
      | none =>
        have : Ls[i]? = none := by rw [List.getElem?_eq_none_iff] at hl ⊢; omega
        rw [this]; rfl
      | some l =>
        have lt : i < Ls.length := by rw [llen]; exact (List.getElem?_eq_some_iff.mp hl).1
        have := List.getElem?_eq_getElem lt
        rw [this]; simpa using lm i _ this
    · rw [L]; show n.negative = _; rw [e3]; cases ls[i]? <;> simp [OutcomeProof.localOne, OutcomeProof.Cand.label]
    · intro x hx
      rw [L]
      show (_ → n.quality = _) ∧ ∀ y z, _ → _ → n.quality = _
      constructor
      · intro hl; rw [hl] at e4; exact Quality.enc_inj (e4.trans hx)
      · intro y z hl hz
        rw [hl] at e4
        refine Quality.enc_inj (e4.trans ?_)
        show O'.union c.quality y.quality = _
        rw [hx, hz, un]
    · rw [L, ← ec, ← gmore]; rfl
  · simp only [requestOf, ge]

/-! ## The run -/

theorem joined_ok {β : Type} {m : M α (Val α)} {n : M α β} {h h' : Past α} {p : Val α × β} (e : OutcomeProof.joined m n h = .ok p h') :
    ∃ h1, m h = .ok p.1 h1 ∧ n h1 = .ok p.2 h' := by
  unfold OutcomeProof.joined at e
  cases u : m h with
  | ok v h1 =>
    rw [u] at e; simp only at e
    cases w : n h1 with
    | ok z h2 => rw [w] at e; cases e; exact ⟨h1, rfl, w⟩
    | _ => rw [w] at e; cases e
  | never h1 => rw [u] at e; simp only at e; cases w : n h1 <;> rw [w] at e <;> cases e
  | _ => rw [u] at e; cases e

/-- What the two blocks of `join!` hand on. -/
theorem answers_typed {O' : Outside α} (T : Typed O) (sh : O'.shape q.enc = ⟨(shapeOf f a).postTopics, (shapeOf f a).dppHistory, (shapeOf f a).ineligible⟩)
    (tp : O'.topics = O.topics) (lb : O'.labels = O.labels) {b : Built} {ws : Val α} {p : Val α × List (Label α)} {h h1 : Past α}
    (w : OutcomeProof.joined (topicsM O' b q cs ws) (labelsM O' b q cs ws) h = .ok p h1) :
    ∃ ts : List (Option (Val α)), p.1 = .list (ts.map (optV id)) ∧ Answered O (shapeOf f a) [b.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc), ws] ts p.2 ∧
      ∀ l ∈ p.2, ∃ x : Quality, l.quality = x.enc := by
  obtain ⟨h0, j1, j2⟩ := joined_ok w
  obtain ⟨tv, ls⟩ := p
  have t : ∃ ts : List (Option (Val α)), tv = .list (ts.map (optV id)) ∧ (if (shapeOf f a).postTopics then
      ∃ past, O.topics [b.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc), ws] past = .gave (ts.map (optV id)) else ts = []) := by
    unfold topicsM at j1
    rw [sh, tp] at j1
    cases s : (shapeOf f a).postTopics with
    | false => rw [s] at j1; cases j1; exact ⟨[], rfl, rfl⟩
    | true =>
      rw [s] at j1
      obtain ⟨v, h2, c, d⟩ := OutcomeProof.bind_ok j1
      obtain ⟨g, -⟩ := OutcomeProof.call_ok c
      obtain ⟨ts, rfl⟩ := T.topics _ _ _ g
      cases d
      exact ⟨ts, rfl, _, g⟩
  have u : (if (shapeOf f a).ineligible then ∃ past, O.labels [b.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc), ws] past = .gave ls else ls = []) ∧
      ∀ l ∈ ls, ∃ x : Quality, l.quality = x.enc := by
    unfold labelsM at j2
    rw [sh, lb] at j2
    cases s : (shapeOf f a).ineligible with
    | false => rw [s] at j2; cases j2; exact ⟨rfl, fun _ m => nomatch m⟩
    | true =>
      rw [s] at j2
      obtain ⟨g, -⟩ := OutcomeProof.call_ok j2
      exact ⟨⟨_, g⟩, T.labels _ _ _ g⟩
  obtain ⟨ts, rfl, ta⟩ := t
  obtain ⟨la, lt⟩ := u
  exact ⟨ts, rfl, ⟨ta, la⟩, lt⟩

/-- `OutcomeProof.Outside.Answers` for what `score` asks after the request is made. -/
structure Replies (O : Outside α) : Prop where
  recent : ∀ vs l, ∃ a, O.recent vs l = .gave a
  gate : ∀ vs l, ∃ a, O.gate vs l = .gave a
  xds : ∀ vs l, ∃ a, O.xds vs l = .gave a
  dns : ∀ vs l, ∃ a, O.dns vs l = .gave a
  phoenix : ∀ vs l, ∃ a, O.phoenix vs l = .gave a

theorem rest_returns {O : Outside α} {q : OutcomeProof.Req α} {k : Knobs α} (A : Replies O) (b : Built) (r : Val α) (cs out : List (OutcomeProof.Cand α)) :
    OutcomeProof.Returns (do OutcomeProof.metric "record_request" [OutcomeProof.clusterV O k]; OutcomeProof.staleM O q; let a ← OutcomeProof.replyM O b q k r
                             OutcomeProof.answerM cs out a) fun _ => True := by
  let O' : Outside α := { O with topics := fun _ _ => .gave [], labels := fun _ _ => .gave [], build := fun _ _ => .gave .unit }
  have A' : O'.Answers := ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, A.recent, A.gate, A.xds, A.dns, A.phoenix⟩
  refine .bind (OutcomeProof.metric_returns _ _) fun _ _ => .bind (P := fun _ => True) ?_ fun _ _ => .bind (P := fun _ => True) (OutcomeProof.replyM_returns b q k A' r) fun a _ h =>
    let ⟨a, h', e, _⟩ := OutcomeProof.answerM_returns cs _ a h; ⟨a, h', e, trivial⟩
  unfold OutcomeProof.staleM
  split
  · refine .bind (OutcomeProof.answered _ (A.recent _)) fun a _ => ?_
    cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact OutcomeProof.metric_returns _ _
    · exact .pure trivial
  · exact .pure trivial

/-- **The request in the parsed `score`.** `O` is any outside whose two services keep to their types, with the parsed `from_query`, `build` and
`union` in place of its own. No reply was attached before. However the run ends, either no ranker and no Phoenix was called, or there is one request `R`
which is about the candidates, and which every such call carries. -/
theorem request_leaves (T : Typed O) (Q : Reads' q f a) (len : ps.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) (att : cs.head?.bind (·.attached) = none)
    (b : Built) (k : Knobs α) {h h' : Past α} (e : ended (scoreM (withRequest fm O E marks) b q k cs o h) = some h') :
    ∃ l, h'.calls = h.calls ++ l ∧ ((∀ e ∈ l, Calm e) ∨ ∃ ts ls mk R,
      Answered O (shapeOf f a) [b.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc), ColdProof.flts (cs.map (OutcomeProof.weigh O q))] ts ls ∧
      (∃ vs past, mk = marks vs past) ∧ Sent E f a q cs ps o ts ls mk R ∧ ∀ e ∈ l, Good (withRequest fm O E marks) q k R.enc e) := by
  have sh : (withRequest fm O E marks).shape q.enc = _ := shape_text (fm := fm) Q
  have bd := @build_sent α _ fm E f a q cs ps o O marks Q len hold
  have wg : ∀ c, OutcomeProof.weigh (withRequest fm O E marks) q c = OutcomeProof.weigh O q c := fun _ => rfl
  have tp : (withRequest fm O E marks).topics = O.topics := rfl
  have lb : (withRequest fm O E marks).labels = O.labels := rfl
  have bl : (withRequest fm O E marks).build = buildText fm E marks := rfl
  simp only [funext wg, scoreM, att] at e
  generalize hO : withRequest fm O E marks = O' at *
  generalize ColdProof.flts (cs.map (OutcomeProof.weigh O q)) = ws at *
  unfold askM at e
  rw [OutcomeProof.M.bind_eq] at e
  have calm := (topics_calm O' b q cs ws).joined (labels_calm O' b q cs ws) h
  cases w : OutcomeProof.joined (topicsM O' b q cs ws) (labelsM O' b q cs ws) h with
  | stuck _ => rw [w] at e; cases e
  | panic h1 => rw [w] at calm e; obtain ⟨l, x, y⟩ := calm h' e; exact ⟨l, x, .inl y⟩
  | never h1 => rw [w] at calm e; obtain ⟨l, x, y⟩ := calm h' e; exact ⟨l, x, .inl y⟩
  | ok p h1 =>
    rw [w] at calm e
    obtain ⟨l1, x1, y1⟩ := calm h1 rfl
    obtain ⟨ts, tv, an, lt⟩ := answers_typed T sh tp lb w
    obtain ⟨_, ls⟩ := p
    simp only at tv an lt
    subst tv
    obtain ⟨mk, R, ⟨vs, hm⟩, sent, gives⟩ := bd ts ls lt (O'.shape q.enc).enc h1.calls
    simp only at e
    rw [OutcomeProof.M.bind_eq] at e
    unfold OutcomeProof.call at e
    rw [bl, gives] at e
    obtain ⟨l2, x2, y2⟩ := rest_adds b R.enc cs (labelled O' (locals O' q cs o) ls) _ h' e
    refine ⟨l1 ++ (_ :: l2), by rw [x2]; show (h1.calls ++ [_]) ++ l2 = _; rw [x1, List.append_assoc, List.append_assoc]; rfl, .inr ⟨ts, ls, mk, R, an, ⟨vs, _, hm⟩, sent, fun e m => ?_⟩⟩
    rcases List.mem_append.mp m with m | m
    · exact (y1 e m).good _
    · rcases List.mem_cons.mp m with rfl | m
      · exact .other (by decide)
      · exact y2 e m

/-- **If the services answer, if only with an error, `score` with the parsed request returns.** `build` itself always comes back. -/
theorem request_returns (T : Typed O) (Q : Reads' q f a) (len : ps.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) (att : cs.head?.bind (·.attached) = none) (A : O.Answers)
    (b : Built) (k : Knobs α) (h : Past α) : ∃ out h', scoreM (withRequest fm O E marks) b q k cs o h = .ok out h' := by
  have sh : (withRequest fm O E marks).shape q.enc = _ := shape_text (fm := fm) Q
  have bd := @build_sent α _ fm E f a q cs ps o O marks Q len hold
  have tp : (withRequest fm O E marks).topics = O.topics := rfl
  have lb : (withRequest fm O E marks).labels = O.labels := rfl
  have bl : (withRequest fm O E marks).build = buildText fm E marks := rfl
  have A' : Replies (withRequest fm O E marks) := ⟨A.recent, A.gate, A.xds, A.dns, A.phoenix⟩
  unfold scoreM
  rw [att]
  simp only
  generalize ColdProof.flts (cs.map (OutcomeProof.weigh (withRequest fm O E marks) q)) = ws at *
  generalize hO : withRequest fm O E marks = O' at *
  have J : OutcomeProof.Returns (OutcomeProof.joined (topicsM O' b q cs ws) (labelsM O' b q cs ws)) fun _ => True := by
    refine .joined (P := fun _ => True) ?_ ?_
    · unfold topicsM; simp only []; split
      · rw [← OutcomeProof.call_map]; exact OutcomeProof.answered _ fun l => (A.topics _ l).elim fun a x => ⟨.list a, by rw [tp, x]; rfl⟩
      · exact .pure trivial
    · unfold labelsM; simp only []; split
      · rw [lb]; exact OutcomeProof.answered _ (A.labels _)
      · exact .pure trivial
  unfold askM
  rw [OutcomeProof.M.bind_eq]
  obtain ⟨p, h1, w, -⟩ := J h
  rw [w]
  obtain ⟨ts, tv, an, lt⟩ := answers_typed T sh tp lb w
  obtain ⟨_, ls⟩ := p
  simp only at tv an lt
  subst tv
  obtain ⟨mk, R, -, -, gives⟩ := bd ts ls lt (O'.shape q.enc).enc h1.calls
  simp only
  rw [OutcomeProof.M.bind_eq]
  unfold OutcomeProof.call
  rw [bl, gives]
  obtain ⟨out, h', e, -⟩ := rest_returns A' b R.enc cs (labelled O' (locals O' q cs o) ls) (q := q) (k := k) { h1 with calls := h1.calls ++ [_] }
  exact ⟨out, h', e⟩
end

end RequestPathProof
