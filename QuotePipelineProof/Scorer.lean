import QuotePipelineProof.Posts

/-!
The parsed `VMRanker` stage on the two posts.

`pair_trip` is `FreshQuotesProof.fresh_trip` for the posts and the request of `Posts.lean`, which have more fields, and for a quote that was found or not. The server has a config and its content dedup is on.
`plain_trip` is the same request at a server without a config, which is the default of the release.
-/
namespace QuotePipelineProof
open Bridge (Val)
open Bridge.Machine
open ForYou.Scoring (Arith Post')
open RequestPathProof (Extras Marks About shapeOf named paired)
open LocalValueProof (homeS itemsOf rankerOut)
open LocalValueProof.Witness (pow knobs sentPool)
open OutcomeProof (Cand Built Past Label)
open RoundTripProof (Client Message Posted Round Site configured plainMarks copy_round)
open ContentRoundTripProof (Live Trip content_round keys_pool row_sends scores_back)
open ContentReplyProof (keys)
open ContentProof (quotedOf)
open FreshQuotesProof (near far quoting freshRequest sending payloadFor quotes final weight)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. The bytes of a row -/

/-- A row that is not blank and has no marks, media or sources gives this payload. -/
theorem open_payload {r : RequestPathProof.Row Float} {n : Nat} (b : r.sheet.blank = false) (m : r.sheet.labels.marks = {}) (q : r.sheet.quoted = n) (i : r.sheet.mediaIds = []) (d : r.sheet.md5s = [])
    (s : r.sheet.sources = []) : r.payload = some { quoted_tweet_id := n } := by
  unfold RequestPathProof.Row.payload
  rw [b, m, q, i, d, s] <;> rfl

/-- **The bytes of one of the two rows**, for a quote that was found or not, and each value of the two switches. -/
theorem row_payload (found dedup debias : Bool) {y : Post' Float} {e : Side} {s : Option Float} {lift : Option Nat} {mk : Marks} {r : RequestPathProof.Row Float}
    (A : About named (shapeOf (sending dedup debias) freshRequest) (y, quoteOf found) (seated y (quoteOf found) e) s lift none none mk r) : r.payload = payloadOf found dedup debias := by
  have m0 : r.sheet.labels.marks = {} := A.marks
  have t := row_sends A (by cases found <;> exact fun _ => rfl)
  -- without marks and labels the sheet of a row that needs no payload is the default
  have none' : (∀ l : RequestPathProof.Labels, l = {} → RequestPathProof.pays (shapeOf (sending dedup debias) freshRequest) (quoteOf found) none l = false) → r.payload = none := by
    intro off
    have n0 : r.sheet.labels.negative = false := A.negative
    have q0 : r.sheet.labels.quality = {} := (A.quality {} rfl).1 rfl
    have l0 : r.sheet.labels = {} := by
      generalize r.sheet.labels = l at *
      obtain ⟨a, b, c⟩ := l
      simp only at m0 n0 q0
      subst m0 n0 q0; rfl
    have sh : r.sheet = if RequestPathProof.pays (shapeOf (sending dedup debias) freshRequest) (quoteOf found) none r.sheet.labels then
        RequestPathProof.sheetOf named (shapeOf (sending dedup debias) freshRequest) (seated y (quoteOf found) e).enc (quoteOf found) none r.sheet.labels else {} := A.sheet
    rw [off _ l0] at sh
    have sh : r.sheet = {} := sh
    unfold RequestPathProof.Row.payload
    rw [sh] <;> rfl
  cases debias with
  | true =>
    have f0 : r.sheet.features.isNone = false := by rw [A.sheet] <;> rfl
    have b0 : r.sheet.blank = false := by
      unfold RequestPathProof.Sheet.blank
      simp only [f0, Bool.false_and]
    cases found with
    | false => cases dedup <;> exact open_payload (n := 0) b0 m0 t.1 t.2.1 t.2.2.1 t.2.2.2
    | true => cases dedup <;> exact open_payload (n := 99) b0 m0 t.1 t.2.1 t.2.2.1 t.2.2.2
  | false =>
    cases found with
    | false => exact none' (by intro l e; subst e; cases dedup <;> rfl)
    | true =>
      cases dedup with
      | false => exact none' (by intro l e; subst e; rfl)
      | true => exact FreshQuotesProof.quoted_payload (n := 99) (by decide) m0 t.1 t.2.1 t.2.2.1 t.2.2.2

/-! ## 2. What the request holds -/

theorem pair_items (found dedup debias : Bool) (h : Habits) {b : Built} {o : ColdProof.Outcome Float} {R : Message Float}
    (L : RankerOutcome.Local (Live (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (query dedup debias h) (cands found)
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) o)
    (P : Posted (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (query dedup debias h) (sending dedup debias) freshRequest (cands found) (asks found) b o R) :
    itemsOf (paired (asks found) R) o = sentPool (floatLibm pow) (knobs (f64 pow) "weighted") (pool found dedup debias) := by
  obtain ⟨ts, ls, mk, an, -, s⟩ := P
  have hts : ts = [] := an.topics
  -- a fresh request asks for the labels, and the service has none
  have hls : ls = [] := by
    obtain ⟨past, h⟩ := FreshQuotesProof.labels_given an rfl
    have h : OutcomeProof.Reply.gave ([] : List (Label Float)) = .gave ls := h
    injection h with h
    exact h.symm
  subst hts hls
  have e : o = _ := LocalValueProof.Witness.no_lift L (show (2 : Nat) < 16 by decide)
  have same : pool found dedup debias = (given found).map fun r => (r.1, payloadOf found dedup debias) := rfl
  rw [same]
  refine List.ext_getElem? fun i => ?_
  rw [LocalValueProof.items_at, sentPool, List.getElem?_map, RequestPathProof.paired_at]
  unfold asks
  simp only [List.getElem?_map]
  cases h : (given found)[i]? with
  | none => rfl
  | some x =>
    obtain ⟨r, hr, A⟩ := s.each i (seated x.1 x.2.1 x.2.2) (x.1, x.2.1) (by unfold cands; rw [List.getElem?_map, h]; rfl) (by unfold asks; rw [List.getElem?_map, h]; rfl)
    have plain : x.2.1 = quoteOf found := by
      have m := List.mem_of_getElem? h
      simp only [given, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> rfl
    obtain ⟨y, z, d⟩ := x
    obtain rfl : z = quoteOf found := plain
    have sc : o.scores[i]? = some (ForYou.Scoring.localWeighted (floatLibm pow) (homeS (knobs (f64 pow) "weighted")) false y) := by
      rw [e]
      unfold cands
      simp only [List.map_map, List.getElem?_map, h, Option.map_some, Function.comp]
      exact congrArg some (local_any (ContentRoundTripProof.wired (f64 pow) configured LocalValueProof.Witness.outside) (sending dedup debias) freshRequest _ y (quoteOf found) d)
    have l : OutcomeProof.liftOf o i = none := by rw [e]; rfl
    have pay : r.payload = payloadOf found dedup debias := row_payload found dedup debias A
    simp only [Option.map_some, Option.bind_some, hr, sc, l, pay, Option.getD_some]

/-! ## 3. The run at a server with a config -/

/-- The value model of the server on the request `R`. -/
def valued (found : Bool) (o : ColdProof.Outcome Float) (R : Message Float) : ForYou.Scoring.Out Float :=
  rankerOut (floatLibm pow) (knobs (f64 pow) "weighted") (ctxS ((f64 pow).lit 75 2)) true (some fun _ => 0) (itemsOf (paired (asks found) R) o)

/-- Two candidates after `update_all` are the two with something written into each. -/
theorem two_kept {c d : Cand Float} {cs' l : List (Cand Float)} (w : cs' = List.zipWith Cand.keep [c, d] l) (n : cs'.length = 2) : ∃ x y, cs' = [c.keep x, d.keep y] := by
  subst w
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact absurd (show (0 : Nat) = 2 from n) (by decide)
  · exact absurd (show (1 : Nat) = 2 from n) (by decide)
  · exact ⟨x, y, rfl⟩
theorem two_eq {α : Type} {a b c d : α} (h : [a, b] = [c, d]) : a = c ∧ b = d := by
  injection h with h1 h
  injection h with h2
  exact ⟨h1, h2⟩

/-- The score that post 2 ends with. -/
def second (found dedup debias : Bool) : Float := if found && (dedup || debias) then (f64 pow).lit 0 1 else final 1
theorem second_on {found dedup debias : Bool} (e : (found && (dedup || debias)) = true) : second found dedup debias = (f64 pow).lit 0 1 := ite_eq_left e
theorem second_off {found dedup debias : Bool} (e : (found && (dedup || debias)) = false) : second found dedup debias = final 1 := ite_eq_right fun h => Bool.false_ne_true (e.symm.trans h)
/-- It is a number in every setting. -/
theorem second_clean (found dedup debias : Bool) : (f64 pow).nan (second found dedup debias) = false := by
  cases e : (found && (dedup || debias)) with
  | false => rw [second_off e]; exact compared.2.2.2.1
  | true => rw [second_on e]; exact constants.1

/-- **The two posts through the parsed ranker and back.** `x` and `y` are what was written into them. The list that comes back is a list of `Seat`, so the selector can read it as it is. -/
theorem pair_trip (found dedup debias : Bool) (h : Habits) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows x y t', Trip (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (query dedup debias h) (sending dedup debias) freshRequest (cands found) (asks found)
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows ((placed found x y).map Seat.cand) t' ∧
      (keys R).map quotedOf = (if found && (dedup || debias) then [99, 99] else [0, 0]) ∧ (valued found o R).scores = [final 0, final 1] ∧
      rows.map (·.id) = [1, 2] ∧ rows.map (·.score) = [final 0, second found dedup debias] ∧
      x.score = some (final 0) ∧ y.score = some (second found dedup debias) ∧ x.weighted = some (weight 0) ∧ y.weighted = some (weight 1) := by
  have C := quotes_client configured found dedup debias h
  have N := pool_numbers found dedup debias
  obtain ⟨o, R, cs', t', L, -, r, -, i, s, w, -⟩ := content_round (f64_reads pow) (totals_float pow) (unit_float pow) C ⟨fun _ _ => rfl, .inr fun _ _ => rfl⟩
    (asked_asks (sending dedup debias) freshRequest h) (K := knobs (f64 pow) "weighted") (sw := ReplyPathProof.Witness.switches (f64 pow)) (w := (f64 pow).lit 75 2) (x := true) (rules := fun _ => 0)
    (head := fun _ => [])
    (fun _ _ _ => { permit := rfl, config := rfl, no_dpp := rfl
                    host := ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, by decide, by decide⟩
                    table := ⟨_, ScoringInputs.publishedCtx (f64 pow), rfl, LocalValueProof.Witness.full _ _, ReplyPathProof.Witness.published _ _, LocalValueProof.Witness.context _ _, by
                      show RequestPathProof.plainContext _ = _
                      unfold RequestPathProof.plainContext ScoringInputs.publishedCtx ctxS ForYou.Scoring.classFactors
                      simp only [show Arith.le (ForYou.Scoring.zero : Float) ((f64 pow).neg ((f64 pow).lit 10 1)) = false from by decide +kernel, Bool.and_false, Bool.not_false, Bool.and_self, ite_true]⟩ })
    { dedup := rfl, demotion := rfl, critic := .inr (.inl (show (f64 pow).eq ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true by decide +kernel)), finite := rfl }
    (by decide) (show (2 : Nat) < 2 ^ 32 by decide) (by show (f64 pow).le ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true; decide +kernel) rfl rfl
    (fun _ => Nat.lt_of_le_of_lt List.count_le_length (show (2 : Nat) < 128 by decide)) b st t (by
      intro o R L _ P
      show SortableOn _ _ ∧ _
      refine ⟨?_, fun _ _ _ => ⟨_, rfl⟩⟩
      rw [pair_items found dedup debias h L P]
      exact sortable_float pow _ (by
        intro x hx
        have := List.all_eq_true.mp N.calm x hx
        simpa using this))
  have it := pair_items found dedup debias h L r.sent
  have out : rankerOut (floatLibm pow) (knobs (f64 pow) "weighted") (ctxS ((f64 pow).lit 75 2)) true (some fun _ => 0) (itemsOf (paired (asks found) R) o) =
      ReplyPathProof.Witness.out "weighted" (pool found dedup debias) := by rw [it] <;> rfl
  have ks : keys R = readOf (pool found dedup debias) := by
    obtain ⟨_, _, _, -, -, S⟩ := r.sent
    rw [keys_pool S C.length (RankerOutcome.scored_each L) C.holds (knobs (f64 pow) "weighted") rfl, it] <;> rfl
  have ends : cs'.map Cand.score = [some (final 0), some (second found dedup debias)] := by
    refine s.trans ?_
    simp only [out, ks, N.scores]
    exact congrArg (List.map some) N.cleared
  have ends' : cs'.map Cand.weighted = [some (weight 0), some (weight 1)] := by
    refine w.trans ?_
    simp only [out, N.weighted] <;> rfl
  have ids := r.rows_ids
  have rows := (scores_back r C.once).symm.trans ends
  obtain ⟨_, -, kept⟩ := r.whole
  have two : cs'.length = 2 := by simpa only [List.length_map] using (congrArg List.length i).trans (show (List.map Cand.id (cands found)).length = 2 from rfl)
  obtain ⟨x, y, rfl⟩ := two_kept (c := seated (near (f64 pow)) (quoteOf found) (from_ inside found)) (d := seated (far (f64 pow)) (quoteOf found) (from_ retrieval found)) kept two
  obtain ⟨e1, e2⟩ := two_eq (show [x.score, y.score] = _ from ends)
  obtain ⟨w1, w2⟩ := two_eq (show [x.weighted, y.weighted] = _ from ends')
  refine ⟨o, R, _, x, y, t', r, ?_, ?_, ids.trans rfl, ?_, e1, e2, w1, w2⟩
  · rw [ks]; exact N.keys
  · unfold valued; rw [out]; exact N.scores
  · refine (List.map_inj_right (f := some) fun _ _ e => Option.some.inj e).mp ?_
    rw [List.map_map]
    exact rows

/-! ## 4. The run at a server without a config -/

/-- **The default of the release**: a server that was started without a config. -/
def unconfigured : List (Val Float) → List (OutcomeProof.Event Float) → Site Float := fun _ _ => RoundTripProof.site "weighted" false

theorem pair_eq {a b c d : Float} (h : a = c) (g : b = d) : [a, b] = [c, d] := by rw [h, g]

/-- **Without a config the scores come back as they were sent.** Content dedup does nothing, whatever the switches of the home mixer say. This is the service of `RankRoundTrip.lean`. -/
theorem plain_trip (found dedup debias : Bool) (h : Habits) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows x y t', Round (f64 pow) unconfigured LocalValueProof.Witness.outside named plainMarks (query dedup debias h) (sending dedup debias) freshRequest (cands found) (asks found)
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows ((placed found x y).map Seat.cand) t' ∧
      x.score = some (weight 0) ∧ y.score = some (weight 1) := by
  have C := quotes_client unconfigured found dedup debias h
  obtain ⟨o, R, cs', t', L, -, r, i, s, -⟩ := copy_round C ⟨fun _ _ => rfl, .inr fun _ _ => rfl⟩ (fun _ _ _ => ⟨rfl, rfl, rfl, _, rfl⟩) b st t (fun _ _ _ _ _ => ⟨_, rfl⟩)
  have e : o = _ := LocalValueProof.Witness.no_lift L (show (2 : Nat) < 16 by decide)
  -- the equation is about `localWeighted` itself: through the items of `sentPool` the elaborator does not see that the two sides are equal
  have known : [ForYou.Scoring.localWeighted (floatLibm pow) (homeS (knobs (f64 pow) "weighted")) false (near (f64 pow)),
      ForYou.Scoring.localWeighted (floatLibm pow) (homeS (knobs (f64 pow) "weighted")) false (far (f64 pow))] = [weight 0, weight 1] := by
    unfold weight; count
  have sent : o.scores = [weight 0, weight 1] := by
    rw [e]
    exact (pair_eq (local_any (RoundTripProof.wired (f64 pow) unconfigured LocalValueProof.Witness.outside) (sending dedup debias) freshRequest h (near (f64 pow)) (quoteOf found) (from_ inside found))
      (local_any (RoundTripProof.wired (f64 pow) unconfigured LocalValueProof.Witness.outside) (sending dedup debias) freshRequest h (far (f64 pow)) (quoteOf found) (from_ retrieval found))).trans known
  rw [sent] at s
  obtain ⟨_, -, kept⟩ := r.whole
  have two : cs'.length = 2 := by simpa only [List.length_map] using (congrArg List.length i).trans (show (List.map Cand.id (cands found)).length = 2 from rfl)
  obtain ⟨x, y, rfl⟩ := two_kept (c := seated (near (f64 pow)) (quoteOf found) (from_ inside found)) (d := seated (far (f64 pow)) (quoteOf found) (from_ retrieval found)) kept two
  obtain ⟨e1, e2⟩ := two_eq (show [x.score, y.score] = [some (weight 0), some (weight 1)] from s)
  exact ⟨o, R, _, x, y, t', r, e1, e2⟩

end QuotePipelineProof
