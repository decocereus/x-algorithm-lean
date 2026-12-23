import RequestPathProof.Compute
import RequestPathProof.Examples

/-!
# The request that the home mixer sends to the ranker

`VMRanker::score` in `home-mixer/scorers/vm_ranker.rs` asks a remote ranker for the final scores. What it sends is made by `RequestShape::from_query` and
`RequestShape::build` in `home-mixer/scorers/vm_ranker_request.rs`. `RankerOutcome.lean` leaves both open, and `LocalValue.lean` assumes that the rows at the
ranker are those of the pool. Here the kernel parses both functions, `RequestShape::candidate`, `candidate_payload`, `viewer_context_proto`, `PostLabels::any`,
`VideoQualityLabels::union` and the functions behind the head flags, and the theorems are about running those texts inside the parsed `score`.

* `shape_source`, `candidate_source`, `payload_source`, `build_source`: what each text returns, for any query, any posts and lists of any lengths.
* `rows_length`, `rows_order`, `row_at`: one row for each pair of candidate and local result, in order. `zip` cuts at the shorter list.
* `cached_additive`, `fresh_or_shown`, `multiplicative_all`: what the three modes send.
* `labels_reach`, `topics_reach`, `dedup_reaches`: the payload loses no label, topic or dedup input that it is given. `labels_reach` holds even without a payload.
* `score_request`: **the request that leaves the parsed `score` has one row for each candidate, in order**, with the score and the lift of the cold start. Nothing
  is cut, because `score` makes the local list from the same candidates. Every call to the ranker and to Phoenix carries this one request.
* `request_sent`: if every service answers, if only with an error, that request is sent. `every_pool`: there is such a run for every list of posts, every value of the switches and
  any answers of the services. `attached_sends_nothing`: with an attached reply no request leaves.
* `own_ids`: a repost is sent under its own id, with the original beside it. `unscored_rows`: candidates without a weighted score give rows without one.
* `client_rows`: so the rows are `rows K is` for a pool `is` of the local side. That was a hypothesis of `LocalValue.ranker_source`.
* `ranker_reads`: the parsed `compute` of the ranker on the message itself, with all of its fields. `handoff`: on the message of `score_request`, with every condition on the
  message replaced by one on the query and the candidates.
* `never_new_user`: this message never says how many accounts the viewer follows, so for it the ranker's weight for new users is out of reach.
* `short_local`, `label_overridden`, `rescored_keeps`, `quoted_media_alone` and the others of section 7: requests written out where a condition fails or a reader could be
  misled. Some of them are about `build` alone, and cannot arise in `score` or in the published pipeline.

The message types are generated from a schema that is not in the release. That a decoded message is the encoded one, and that a field with its default is not written, is
assumed. The features of a post, the bytes of the request payload, the history, the topics and the labels are arbitrary. `RequestPathProof/Model.lean` has the values and
`notes/RankRequestPath.md` the limits. `checks/RankRequestPath.py` compares the evaluator with rustc on samples. It is not proved against Rust.
-/
namespace RankRequestPath
open RequestPathProof
open Bridge (Val FloatModel assoc u64 optV)
open Bridge.Machine (Reads Totals)
open ForYou.Scoring (Arith Libm Post')
open LocalValueProof (Holds Asks Item Pool itemsOf withText homeS)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-! ## 1. The texts -/

section
variable {t fq : List (String × Val α)} {f : Flags} {a : Ask α}

/-- **The parsed `from_query`** gives `shapeOf`. The four functions that it and `build` ask about heads give their models. -/
theorem shape_source (T : f.In t) (A : a.In t fq) (n : String) :
    shapeFn fm [.val (.struct n fq)] [] = .ok (shapeOf f a).enc [] ∧
    reusesFn fm [.val (.struct n fq)] [] = .ok (.bool a.reuses) [] ∧
    topHeadsFn fm [.val (.struct n fq)] [] = .ok (.bool (topHeads f a)) [] ∧
    exactFn fm [.val (.struct n fq)] [] = .ok (.bool (exact f a)) [] :=
  ⟨shape_run fm T A n [], reuses_run fm A n [], top_run fm T A n [], exact_run fm T A n []⟩

/-- **The parsed `candidate_payload`**, for any switches, topic and labels. -/
theorem payload_source (E : Elsewhere α) {fc : List (String × Val α)} {c : Post' α} {x : Extras α} (h : Carries fc c x) (debias pacing dedup : Bool) (T : Option (Val α))
    (l : Labels) (n : String) :
    payloadFn fm E [.val (.struct n fc), .val (.bool debias), .val (.bool pacing), .val (.bool dedup), .val (optV id T), .val l.enc] [] =
      .ok (sheetOf E { debias, pacing, dedup } (.struct n fc) x T l).bytes [] := payload_run fm E h debias pacing dedup T l n []

/-- **The parsed `RequestShape::candidate`**, with that payload. -/
theorem candidate_source (E : Elsewhere α) (h : Shape) (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) :
    rowFn fm E [.val h.enc, .val g.enc, .val n.enc, .val (optV id T), .val l.enc] [] = .ok (rowOf E h g n T l).enc [] := row_run fm E h g n T l []

/-- **The parsed `RequestShape::build`**, for lists of any lengths. -/
theorem build_source (E : Elsewhere α) (h : Shape) (T : f.In t) (A : a.In t fq) (n : String) (gs : List (Given α)) (ns : List (Near α)) (ts : List (Option (Val α)))
    (ls : List Labels) :
    buildFn fm E [.val h.enc, .val (.struct n fq), .val (.list (gs.map Given.enc)), .val (.list (ns.map Near.enc)), .val (.list (ts.map (optV id))),
      .val (.list (ls.map Labels.enc))] [] = .ok (requestOf E h f a (.struct n fq) gs ns ts ls).enc [] := build_run fm E h T A n gs ns ts ls []

/-- **The parsed `VideoQualityLabels::union`** joins mark by mark. -/
theorem union_source (x y : Quality) : unionFn fm [.val x.enc, .val y.enc] [] = .ok (x.union y).enc [] := union_run fm x y []
/-- The parsed `PostLabels::any`. -/
theorem labels_source (l : Labels) : labelsAnyFn fm [.val l.enc] [] = .ok (.bool l.any) [] := labels_run fm l []
end

/-! ## 2. The rows of `build` -/

section
variable {E : Elsewhere α} {h : Shape} {gs : List (Given α)} {ns : List (Near α)} {ts : List (Option (Val α))} {ls : List Labels}

/-- `zip` cuts at the shorter of candidates and local results. The lengths of topics and labels do not matter. -/
theorem rows_length : (rowsOf E h gs ns ts ls).length = min gs.length ns.length := RequestPathProof.rows_length
/-- The posts are a prefix of the candidates, in order. With equal lengths it is all of them. -/
theorem rows_order : (rowsOf E h gs ns ts ls).map (·.post) = (gs.map (·.post)).take ns.length ∧
    (ns.length = gs.length → (rowsOf E h gs ns ts ls).map (·.post) = gs.map (·.post)) := ⟨rows_ids, rows_all⟩
/-- Row `i` is made from the entries at place `i`. A missing topic is no topic, and a missing label has no marks. -/
theorem row_at (i : Nat) : (rowsOf E h gs ns ts ls)[i]? =
    gs[i]?.bind fun g => ns[i]?.map fun n => rowOf E h g n (ts[i]?.join) (labelsAt ls n i) := RequestPathProof.row_at i

/-! ## 3. Payloads -/

/-- **The ranker decodes the labels and the topic of the row**, also when `candidate` sends no payload. -/
theorem labels_reach (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) : (rowOf E h g n T l).sheet.labels = l := labels_arrive g n T l
theorem topics_reach (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) : (rowOf E h g n T l).sheet.topics = T := topics_arrive g n T l
/-- **The inputs of content dedup**: with the switch on, a post that quotes a post or has media of its own sends the quoted id and all media ids, md5s and source posts, first its own
and then those of the quoted post. For any other post see `quoted_media_alone`. -/
theorem dedup_reaches (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) (d : h.dedup = true) (c : (g.more.quoted.isSome || g.more.media.isSome) = true) :
    let p := (rowOf E h g n T l).sheet
    p.quoted = g.more.quoted.getD 0 ∧ p.mediaIds = (both g.more).flatMap (·.ids) ∧ p.md5s = (both g.more).flatMap (·.md5s) ∧
      p.sources = (both g.more).flatMap (·.sources) := dedup_arrives g n T l d c
/-- The ranker takes the heads that the marks say, whether or not there are bytes. -/
theorem marks_reach (r : Row α) (s : ForYou.Scoring.Scores α) : ForYou.Scoring.excludeHeads r.payload s = ForYou.Scoring.excludeHeads (some {
    reply_ineligible := r.sheet.labels.marks.reply, share_ineligible := r.sheet.labels.marks.share, click_ineligible := r.sheet.labels.marks.click }) s := marks_read r s
end

/-! ## 4. Cached, fresh and multiplicative -/

section
variable (f : Flags) (a : Ask α)

/-- **Cached posts in additive mode, without shown heads**: no debias inputs, no question for labels, and the cached scores go along. -/
theorem cached_additive (c : a.cached = true) (r : a.rescore = false) (n : topHeads f a = false) (mode : f.mode ≠ "multiplicative") :
    (shapeOf f a).debias = false ∧ (shapeOf f a).ineligible = false ∧ (shapeOf f a).omitCached = false := cached_shape f a ((reads_iff f a).mpr ⟨⟨c, r⟩, n, mode⟩)
/-- **Every other request** sends debias inputs and asks for labels if the two switches say so. -/
theorem fresh_or_shown (o : (a.cached = true ∧ a.rescore = false) → topHeads f a = true ∨ f.mode = "multiplicative") :
    (shapeOf f a).debias = f.debias ∧ (shapeOf f a).ineligible = f.ineligible := by
  refine fresh_shape f a ?_
  cases r : readsHeads f a with
  | true => rfl
  | false =>
    obtain ⟨x, y, z⟩ := (reads_iff f a).mp r
    rcases o x with o | o
    · rw [y] at o; cases o
    · exact absurd o z
/-- **In multiplicative mode, and only there, no cached weighted score is sent.** -/
theorem multiplicative_all : (shapeOf f a).omitCached = true ↔ f.mode = "multiplicative" := by simp [shapeOf, multiplicative]
/-- Exact heads are asked for only with the shown ones, and never for a request that is itself about the ranking of a post. -/
theorem head_flags : (exact f a = true → topHeads f a = true) ∧ (a.hoodRequest = true → topHeads f a = true ∧ exact f a = false) := RequestPathProof.head_flags f a
end

/-! ## 5. Inside `score` -/

section
variable {E : Elsewhere α} {f : Flags} {a : Ask α} {q : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {ps : List (Post' α × Extras α)}
  {O : OutcomeProof.Outside α} {marks : List (Val α) → List (OutcomeProof.Event α) → Nat → Marks} {K : LocalValueProof.Knobs α} {n : Option Int}

/-- `RankerOutcome.lean` with the parsed value model and the parsed request in place of five open functions. -/
abbrev filled (fm : FloatModel α) (O : OutcomeProof.Outside α) (E : Elsewhere α) (marks : List (Val α) → List (OutcomeProof.Event α) → Nat → Marks) : OutcomeProof.Outside α :=
  withRequest fm (withText fm O) E marks

/-- **The request that leaves the parsed `score`.** The services may answer, fail, panic or stay silent, and `h` is the past when the run ends. No reply was attached before.
Then either neither the ranker nor Phoenix was called, or all those calls carry one request `R`. It has one row for each candidate, in order: `Sent` says what is in each row, and
`o` is what the author cold start gave. Its rows are the rows of the pool `is` that the local side has scored. -/
theorem score_request {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α} (S : RankerOutcome.Setting (filled fm O E marks) q cs p k) (T : Typed O) (Q : Reads' q f a) (A : Asks q K n)
    (len : ps.length = cs.length) (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) (att : cs.head?.bind (·.attached) = none)
    (b : OutcomeProof.Built) (t : OutcomeProof.Past α) :
    ∃ o h l, RankerOutcome.Local (filled fm O E marks) q cs p o ∧
      ended (OutcomeProof.scoreFn (filled fm O E marks) [b.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc)] t) = some h ∧ h.calls = t.calls ++ l ∧
      ((∀ e ∈ l, Calm e) ∨ ∃ ts ls mk R,
        Answered O (shapeOf f a) [b.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc), ColdProof.flts (cs.map (OutcomeProof.weigh (withText fm O) q))] ts ls ∧
        Sent E f a q cs ps o ts ls mk R ∧ (∀ e ∈ l, Good (filled fm O E marks) q k R.enc e) ∧
        (let is := itemsOf (paired ps R) o
         Pool cs o is ∧ R.req.candidates.map (·.2) = LocalValueProof.rows K is)) := by
  obtain ⟨o, t', L, run⟩ := RankerOutcome.score_source S b t
  have scored := RankerOutcome.scored_each L
  have e : ∃ h, ended (OutcomeProof.scoreM (filled fm O E marks) b q k cs o { t with tick := t' }) = some h := by
    have en := OutcomeProof.scoreM_ensures (filled fm O E marks) b q k cs o { t with tick := t' }
    cases x : OutcomeProof.scoreM (filled fm O E marks) b q k cs o { t with tick := t' } with
    | stuck _ => rw [x] at en; cases en
    | _ => exact ⟨_, rfl⟩
  obtain ⟨h, e⟩ := e
  have T' : Typed (withText fm O) := ⟨T.topics, T.labels⟩
  obtain ⟨l, c, r⟩ := request_leaves (E := E) (marks := marks) T' Q len hold att b k e
  refine ⟨o, h, l, L, by rw [run, ended_map]; exact e, c, ?_⟩
  rcases r with r | ⟨ts, ls, mk, R, an, -, s, g⟩
  · exact .inl r
  · exact .inr ⟨ts, ls, mk, R, ⟨an.topics, an.labels⟩, s, g, s.pool len scored hold, s.rows len scored hold K (same_mode Q A)⟩

/-- **If every service answers, if only with an error, such a request is sent**: the run returns, and the ranker or Phoenix was called with `R`. -/
theorem request_sent {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α} (S : RankerOutcome.Setting (filled fm O E marks) q cs p k) (T : Typed O) (Q : Reads' q f a) (A : Asks q K n)
    (len : ps.length = cs.length) (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) (att : cs.head?.bind (·.attached) = none)
    (An : O.Answers) (b : OutcomeProof.Built) (t : OutcomeProof.Past α) :
    ∃ o v h l ts ls mk R, OutcomeProof.scoreFn (filled fm O E marks) [b.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc)] t = .ok v h ∧ h.calls = t.calls ++ l ∧
      Sent E f a q cs ps o ts ls mk R ∧ (∃ e ∈ l, (e.name = "rank" ∨ e.name = "predict") ∧ Good (filled fm O E marks) q k R.enc e) ∧
      R.req.candidates.map (·.2) = LocalValueProof.rows K (itemsOf (paired ps R) o) := by
  obtain ⟨o, t', L, run⟩ := RankerOutcome.score_source S b t
  have T' : Typed (withText fm O) := ⟨T.topics, T.labels⟩
  have An' : (withText fm O).Answers := ⟨An.topics, An.labels, An.build, An.recent, An.gate, An.xds, An.dns, An.phoenix⟩
  obtain ⟨out, h, e⟩ := request_returns (fm := fm) (E := E) (marks := marks) (o := o) T' Q len hold att An' b k { t with tick := t' }
  obtain ⟨l, c, r⟩ := request_leaves (E := E) (marks := marks) T' Q len hold att b k (by rw [e]; rfl)
  obtain ⟨x, hx, name⟩ := someone_asked att e c
  rcases r with r | ⟨ts, ls, mk, R, -, -, s, g⟩
  · exact (name.elim (r x hx).1 (r x hx).2).elim
  · refine ⟨o, _, h, l, ts, ls, mk, R, by rw [run]; show OutcomeProof.M.bind _ _ _ = _; unfold OutcomeProof.M.bind; rw [e]; rfl, c, s, ⟨x, hx, name, g x hx⟩,
      s.rows len (RankerOutcome.scored_each L) hold K (same_mode Q A)⟩

/-- **The hypothesis of `LocalValue.ranker_source` on the client side**, for any request that is about the candidates. Both sides read the mode from one parameter. -/
theorem client_rows {o : ColdProof.Outcome α} {ts : List (Option (Val α))} {ls : List (OutcomeProof.Label α)} {mk : Nat → Marks} {R : Request α}
    (s : Sent E f a q cs ps o ts ls mk R) (Q : Reads' q f a) (A : Asks q K n) (len : ps.length = cs.length) (scored : o.scores.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) :
    R.req.candidates.map (·.2) = LocalValueProof.rows K (itemsOf (paired ps R) o) := s.rows len scored hold K (same_mode Q A)

/-- **A repost is sent under its own id**, and the post that it reposts stands beside it. `score` looks its row up in the reply under that same id. (`candidate_topics` and `post_labels`
ask for the original. They are not parsed: for `Sent`, the topic and the label at place `i` are whatever the services gave there.) -/
theorem own_ids {o : ColdProof.Outcome α} {ts : List (Option (Val α))} {ls : List (OutcomeProof.Label α)} {mk : Nat → Marks} {R : Request α}
    (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2)
    {i : Nat} {c : OutcomeProof.Cand α} (hc : cs[i]? = some c) : ∃ r, R.rows[i]? = some r ∧ r.post.tweet_id = c.id ∧ r.post.retweeted = c.post.retweeted_tweet_id :=
  s.ids len hold hc

/-- **No weighted score goes out if no candidate has one**, in every mode and for cached, fresh and rescored requests. -/
theorem unscored_rows {o : ColdProof.Outcome α} {ts : List (Option (Val α))} {ls : List (OutcomeProof.Label α)} {mk : Nat → Marks} {R : Request α}
    (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (none' : ∀ c ∈ cs, c.weighted = none) : ∀ r ∈ R.rows, r.weighted = none := s.unscored len none'

/-- **With an attached reply nothing is sent**: the parsed `score` returns, and called neither the ranker nor Phoenix. -/
theorem attached_sends_nothing {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α} (S : RankerOutcome.Setting (filled fm O E marks) q cs p k) {rows : List (OutcomeProof.Row α)}
    (att : cs.head?.bind (·.attached) = some rows) (b : OutcomeProof.Built) (t : OutcomeProof.Past α) :
    ∃ v h l, OutcomeProof.scoreFn (filled fm O E marks) [b.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc)] t = .ok v h ∧ h.calls = t.calls ++ l ∧ ∀ e ∈ l, Calm e := by
  obtain ⟨o, t', -, run⟩ := RankerOutcome.score_source S b t
  obtain ⟨out, h, l, e, c, calm⟩ := attached_calm (O := filled fm O E marks) (b := b) (q := q) (k := k) (o := o) att { t with tick := t' }
  exact ⟨_, h, l, by rw [run]; show OutcomeProof.M.bind _ _ _ = _; unfold OutcomeProof.M.bind; rw [e]; rfl, c, calm⟩
end

/-! ## 6. At the ranker -/

/-- **The parsed `compute` of the ranker on the message itself.** With `client_rows`, `is` is the pool that the home mixer has scored. The conditions are those of
`LocalValue.ranker_source`. That the server gives this message and these parameters to `compute` is not shown here. -/
theorem ranker_reads (R : Reads fm m) (T : Totals fm) (h01 : Bridge.UnitOrdered fm) (H : ScoringInputs.Host α) (hw : H.weights = LocalValueProof.rankerWeights fm)
    (hs : H.scores = LocalValueProof.rankerScores fm) (hd : H.debias = none) {t : List (String × Val α)} {K : LocalValueProof.Knobs α} (S : LocalValueProof.Full t K)
    (off : fm.le K.sigma (fm.lit 0 1) = true) {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x)
    (q : Request α) (is : List (Item α)) (hr : q.req.candidates.map (·.2) = LocalValueProof.rows K is) (D : Val α) (on : Bool)
    (hv : List (String × α × α) → Val α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [(LocalValueProof.rankW fm K).enc, ScoringInputs.candV c, .bool q.allHeads] = .ok (hv (head c), [none, none, none]))
    (hid : q.viewerId < 2 ^ 64) (hnow : 0 ≤ q.req.now H.clock ∧ q.req.now H.clock < 2 ^ 63) (hl : q.rows.length < 2 ^ 32) (o : α)
    (hc : (if q.topicRequest then { effective_oon_weight := p.topic_oon } else plainContext p) = Bridge.Machine.ctxS o)
    (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (hn : ∀ a, (is.map (·.post.author_id)).count a < 128) (hlift : ∀ i ∈ is, ∀ k, i.lift = some k → k < 2 ^ 32)
    (sorts : let far := LocalValueProof.farInputs K x (if on then some H.rules else none) is
      Bridge.Machine.SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c =>
        ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (LocalValueProof.rankS K) c) c.author_exploration_bonus (LocalValueProof.rankS K)))) :
    ∃ v : ForYou.Scoring.VmOut α, ScoringInputs.computeFn fm H [q.seen, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV on, .bool true, D] =
        .ok (.some (ScoringInputs.outputV hv v), [none, none, none, none, none]) ∧
      v.toOut = LocalValueProof.rankerOut m K (Bridge.Machine.ctxS o) x (if on then some H.rules else none) is ∧ v.debiased = false :=
  stage_read R T h01 H hw hs hd S off ht q is hr D on hv head hh hid hnow hl o hc pre div hn hlift sorts

/-- **From the candidates to the ranker's `compute`.** `R` is the message of `score_request`. The ranker's stage on it is `rankerOut` for the pool that the home mixer has scored:
`client_rows` gives the rows, and the conditions of `ranker_reads` on the message are conditions on the query and the candidates here. `K` holds the switches of both sides, so they are
assumed to agree. That the network and the server hand `R` to `compute` is not shown. -/
theorem handoff {E : Elsewhere α} {f : Flags} {a : Ask α} {q : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {ps : List (Post' α × Extras α)} {K : LocalValueProof.Knobs α} {n : Option Int}
    {c : ColdProof.Outcome α} {ts : List (Option (Val α))} {ls : List (OutcomeProof.Label α)} {mk : Nat → Marks} {r : Request α}
    (s : Sent E f a q cs ps c ts ls mk r) (Q : Reads' q f a) (A : Asks q K n) (len : ps.length = cs.length) (scored : c.scores.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2)
    (R : Reads fm m) (T : Totals fm) (h01 : Bridge.UnitOrdered fm) (H : ScoringInputs.Host α) (hw : H.weights = LocalValueProof.rankerWeights fm)
    (hs : H.scores = LocalValueProof.rankerScores fm) (hd : H.debias = none) {t : List (String × Val α)} (S : LocalValueProof.Full t K)
    (off : fm.le K.sigma (fm.lit 0 1) = true) {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x) (D : Val α) (on : Bool)
    (hv : List (String × α × α) → Val α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [(LocalValueProof.rankW fm K).enc, ScoringInputs.candV c, .bool (exact f a)] = .ok (hv (head c), [none, none, none]))
    (user : a.user < 2 ^ 64) (now : let z := (a.viewer.map (·.now)).getD (H.clock : Int); 0 ≤ z ∧ z < 2 ^ 63) (small : cs.length < 2 ^ 32) (w : α)
    (hc : (if a.topicIds.isEmpty then plainContext p else { effective_oon_weight := p.topic_oon }) = Bridge.Machine.ctxS w)
    (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (hn : ∀ x, (ps.map (·.1.author_id)).count x < 128) (hlift : ∀ l, c.lift = some l → l.2 < 2 ^ 32)
    (sorts : let far := LocalValueProof.farInputs K x (if on then some H.rules else none) (itemsOf (paired ps r) c)
      Bridge.Machine.SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c =>
        ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (LocalValueProof.rankS K) c) c.author_exploration_bonus (LocalValueProof.rankS K)))) :
    ∃ v : ForYou.Scoring.VmOut α, ScoringInputs.computeFn fm H [r.seen, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV on, .bool true, D] =
        .ok (.some (ScoringInputs.outputV hv v), [none, none, none, none, none]) ∧
      v.toOut = LocalValueProof.rankerOut m K (Bridge.Machine.ctxS w) x (if on then some H.rules else none) (itemsOf (paired ps r) c) ∧ v.debiased = false := by
  have o := s.others
  have e1 : r.viewerId = a.user := (congrArg Request.viewerId o).trans rfl
  have e2 : r.viewer = a.viewer := (congrArg Request.viewer o).trans rfl
  have e3 : r.topicRequest = !a.topicIds.isEmpty := (congrArg Request.topicRequest o).trans rfl
  have e4 : r.allHeads = exact f a := (congrArg Request.allHeads o).trans rfl
  refine ranker_reads R T h01 H hw hs hd S off ht r _ (s.rows len scored hold K (same_mode Q A)) D on hv head (by rw [e4]; exact hh) (by rw [e1]; exact user) ?_ (by rw [s.length]; exact small) w ?_
    pre div (by rw [s.authors len]; exact hn) (lifts_small hlift) sorts
  · show _ ≤ ((r.viewer.map (·.now)).getD _) ∧ ((r.viewer.map (·.now)).getD _) < _; rw [e2]; exact now
  · rw [e3, ← hc]; cases a.topicIds.isEmpty <;> rfl

/-- **The new-user weight is never used for these messages**, whatever the age of the account and the parameters of the ranker: `scoring_context` needs a viewer who follows at least five
accounts, and `build` never sets that field, for any switches. So the field has its default, which is taken to be zero. This is about the messages of `build`. Phoenix can also call
a ranker (`VmRankSpec`), with a message that is not made in the release. -/
theorem never_new_user (R : Reads fm m) {t : List (String × Val α)} {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x) (r : Request α) (clock : Nat)
    (hv : r.viewerId < 2 ^ 64) (hn : 0 ≤ r.req.now clock ∧ r.req.now clock < 2 ^ 63) :
    ScoringInputs.contextFn fm clock [r.seen, ScoringInputs.paramsV t] =
      .ok (ScoringInputs.ctxV (if r.topicRequest then { effective_oon_weight := p.topic_oon } else plainContext p), [none, none]) := context_read R ht r clock hv hn

/-! ## 7. Where a condition matters

Requests written out, in exact numbers. -/

/-! ### A request for every pool -/

/-- **The conditions of `score_request` can be met**, on `f64` and at the defaults of the switches of the stage: for any switches of the request, any viewer, any list of posts with any
media, labels and scores, and any services that answer with the right types. Only the clock and the draws of the cold start are fixed. A message about these posts leaves.
`answering` has such services, with any topics and any labels, in lists of any lengths. -/
theorem every_pool {O : OutcomeProof.Outside Float} (calm : O.cold = LocalValueProof.Witness.outside.cold) (T : Typed O) (An : O.Answers) (E : Elsewhere Float) (marks : List (Val Float) → List (OutcomeProof.Event Float) → Nat → Marks) (f : Flags) (a : Ask Float)
    (ps : List (Post' Float × Extras Float × Bool × Quality)) (count : ∀ p ∈ ps, ∀ n, p.2.1.followers = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31) (b : OutcomeProof.Built)
    (t : OutcomeProof.Past Float) :
    let O' := filled (Bridge.Machine.f64 LocalValueProof.Witness.pow) O E marks
    let cs := ps.map fun p => whole p.1 p.2.1 p.2.2.1 p.2.2.2
    ∃ v h l, OutcomeProof.scoreFn O' [b.enc, (asking f a).enc, .list (cs.map OutcomeProof.Cand.enc)] t = .ok v h ∧ h.calls = t.calls ++ l ∧
      ∃ o ts ls mk R, Sent E f a (asking f a) cs (ps.map fun p => (p.1, p.2.1)) o ts ls mk R ∧ R.rows.map (·.post) = ps.map (·.1) ∧
        ∃ e ∈ l, (e.name = "rank" ∨ e.name = "predict") ∧ Good O' (asking f a) (RankerOutcome.defaults LocalValueProof.Witness.outside) R.enc e := by
  intro O' cs
  have at' : ∀ (i : Nat) c p, cs[i]? = some c → (ps.map fun p => (p.1, p.2.1))[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2 := by
    intro i c p hc hp
    rw [List.getElem?_map] at hc hp
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [hx] at hp; cases hp
    exact whole_holds ..
  have counts : ColdProof.Counts (cs.map OutcomeProof.Cand.full) := by
    intro c m n e
    simp only [cs, List.map_map, List.mem_map] at m
    obtain ⟨p, hp, rfl⟩ := m
    exact count p hp n e
  have att : cs.head?.bind (·.attached) = none := by cases ps <;> rfl
  obtain ⟨o, v, h, l, ts, ls, mk, R, run, c, s, g, -⟩ := request_sent (asking_set calm E marks f a cs counts) T (asking_reads f a) (asking_asks f a)
    (by simp [cs]) at' att An b t
  exact ⟨v, h, l, run, c, o, ts, ls, mk, R, s, by rw [s.posts, List.map_map]; rfl, g⟩
/-- For instance with any topics and any labels, and a ranker that answers with an empty list. -/
theorem every_answer (topics : List (Val Float) → List (OutcomeProof.Event Float) → List (Option (Val Float)))
    (labels : List (Val Float) → List (OutcomeProof.Event Float) → List (Bool × Quality)) :
    (answering topics labels).cold = LocalValueProof.Witness.outside.cold ∧ Typed (answering topics labels) ∧ (answering topics labels).Answers := ⟨rfl, answering_typed, answering_answers⟩

/-! ### Lengths -/

/-- **A shorter local list loses posts without a word**: `zip` stops. In `score` this cannot happen (`Sent.length`). -/
theorem short_local : (rowsOf named {} pair [near 5] [] []).map (·.post.tweet_id) = [1] := by decide +kernel
/-- A longer one changes nothing. -/
theorem long_local : (rowsOf named {} pair [near 5, near 6, near 7] [] []).map (fun r => (r.post.tweet_id, r.score)) = [(1, some 5), (2, some 6)] := by decide +kernel
/-- Shorter lists of topics and labels lose nothing: the rest of the posts have no topic and no marks. -/
theorem short_answers : (rowsOf named {} pair [near 5, near 6] [some (.str "topic")] [{ marks := { reply := true } }]).map
    (fun r => (r.post.tweet_id, r.sheet.topics.isSome, r.sheet.labels.marks.reply)) = [(1, true, true), (2, false, false)] := by decide +kernel
/-- The place counts and not the id. Local results in another order go to the wrong posts. -/
theorem wrong_order : (rowsOf named {} pair [near 6, near 5] [] []).map (fun r => (r.post.tweet_id, r.score)) = [(1, some 6), (2, some 5)] := by decide +kernel

/-! ### Labels -/

/-- **The two marks of `labels[i]` that also stand in `local` are ignored.** `score` has merged them before (`About.negative`). A caller that has not merged them
would lose them. -/
theorem label_overridden : (rowsOf named {} pair [near 5, near 6 none none true] [] [{ negative := true, quality := { still := true }, marks := { share := true } }]).map
    (fun r => (r.sheet.labels.negative, r.sheet.labels.quality.still, r.sheet.labels.marks.share)) = [(false, false, true), (true, false, false)] := by decide +kernel

/-! ### Cached, fresh and multiplicative -/

/-- The three flags at their defaults: a cached request sends no debias inputs, asks for no labels and keeps the cached score. -/
theorem cached_default : let h := shapeOf {} cachedAsk; (h.debias, h.ineligible, h.omitCached) = (false, false, false) := by decide +kernel
theorem fresh_default : let h := shapeOf {} { cachedAsk with cached := false }; (h.debias, h.ineligible, h.omitCached) = (true, true, false) := by decide +kernel
theorem multiplicative_cached : let h := shapeOf { mode := "multiplicative" } cachedAsk; (h.debias, h.ineligible, h.omitCached) = (true, true, true) := by decide +kernel
/-- The mode is compared as text. Any other text is additive. -/
theorem mode_text : (shapeOf { mode := "Multiplicative" } cachedAsk).omitCached = false := by decide +kernel
/-- With shown heads a cached request is like a fresh one, but the cached score is still sent. -/
theorem shown_cached : let h := shapeOf {} { cachedAsk with hoodRequest := true }; (h.debias, h.ineligible, h.omitCached) = (true, true, false) := by decide +kernel
/-- **`build` alone does not drop a weighted score on rescoring**, if it is given one. Only the mode leaves it out. The published pipeline gives it none: `CachedPostsQueryHydrator`
clears the field of every cached post when it asks for rescoring, and then `unscored_rows` applies. -/
theorem rescored_keeps : ((rowsOf named (shapeOf {} { cachedAsk with rescore := true }) [given { weighted_score := some 99 }] [near 5 (some 7)] [] []).map (·.weighted)) = [some 99] ∧
    ((rowsOf named (shapeOf { mode := "multiplicative" } cachedAsk) [given { weighted_score := some 99 }] [near 5 (some 7)] [] []).map (·.weighted)) = [none] := by decide +kernel

/-! ### Payloads -/

/-- **A payload can be made and still have no bytes.** Here a post has media without ids. The ranker cannot tell this from no payload. -/
theorem empty_payload : let r := rowOf named { dedup := true } (given { tweet_id := 1 } { media := some {} }) (near (5 : Rat)) none {}
    pays { dedup := true } ({ media := some {} } : Extras Rat) none {} = true ∧ r.sheet.blank = true ∧ r.payload.isNone = true := by decide +kernel
/-- **Media of a quoted post do not start a payload by themselves.** With the dedup switch on and debias off, they are lost if the post has neither a quoted id nor
media of its own. With debias on they are sent. -/
theorem quoted_media_alone : let x : Extras Rat := { quotedMedia := some { ids := [7] } }
    (rowOf named { dedup := true } (given {} x) (near 5) none {}).sheet.mediaIds = [] ∧
    (rowOf named { dedup := true, debias := true } (given {} x) (near 5) none {}).sheet.mediaIds = [7] := by decide +kernel
/-- The ids of the post come before those of the quoted post, and equal ones stay. -/
theorem media_order : (rowOf named { dedup := true } (given {} { quoted := some 3, media := some { ids := [8, 7] }, quotedMedia := some { ids := [7] } }) (near (5 : Rat)) none {}).sheet.mediaIds =
    [8, 7, 7] := by decide +kernel
/-- With the switch off no dedup input is sent, and the quoted id only with the debias inputs. -/
theorem dedup_off : let x : Extras Rat := { quoted := some 3, media := some { ids := [8] } }
    ((rowOf named {} (given {} x) (near 5) none {}).sheet.quoted, (rowOf named { debias := true } (given {} x) (near 5) none {}).sheet.quoted,
      (rowOf named { debias := true } (given {} x) (near 5) none {}).sheet.mediaIds) = (0, 3, []) := by decide +kernel
/-- A negative number of followers is not sent. -/
theorem negative_followers : (rowOf named { pacing := true } (given {} { followers := some (-1) }) (near (5 : Rat)) none {}).sheet.followers = none := by decide +kernel

/-! ### Head flags -/

theorem heads_shown : (topHeads showing cachedAsk, exact showing cachedAsk) = (true, true) ∧
    (topHeads showing { cachedAsk with user := 0 }, exact showing { cachedAsk with user := 0 }) = (false, false) ∧
    (topHeads showing { cachedAsk with hoodRequest := true }, exact showing { cachedAsk with hoodRequest := true }) = (true, false) ∧
    (topHeads { showing with setting := true } cachedAsk, exact { showing with setting := true } cachedAsk) = (false, false) := by decide +kernel

end RankRequestPath
