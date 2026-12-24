import ContentRoundTripProof.Keys
import RoundTripProof.Witness
import ReplyPathProof.Witness

/-!
Two posts that quote a third one, there and back, on 64-bit floats and at the published values.

Post 1 is from out of network and has a cached weighted score of 3.5. Post 2 is one of a followed author with 3.3. Both quote post 99, which is not in the list. The request reuses the cached scores, so no debias
inputs are sent. The run is done for both values of `VMRankerSendContentDedupInputs`. Nothing else differs. The server is `RoundTripProof.configured` in both runs, and its own switch for content dedup is on.
-/
namespace ContentRoundTripProof
open Bridge (Val FloatModel)
open Bridge.Machine
open RoundTripProof (Site Message Client Posted configured cachedRequest plainMarks client_of)
open RequestPathProof (Marks Flags Ask Extras Quality whole asking named paired)
open ContentReplyProof (keys)
open ContentProof (cleared quotedOf)
open LocalValueProof (Drawn itemsOf rankerOut)
open LocalValueProof.Witness (pow knobs PoolOf sentPool)
open ReplyPathProof.Witness (switches)
open ForYou.Scoring (Arith Post' Payload)
open OutcomeProof (Req Cand Row Built Past Event Label)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. The posts -/

/-- The defaults of the release, with this value for `VMRankerSendContentDedupInputs`. -/
def sending (on : Bool) : Flags := { dedup := on }
def quotes : List (Post' Float × Extras Float × Bool × Quality) := [
  ({ tweet_id := 1, author_id := 11, in_network := some false, weighted_score := some ((f64 pow).lit 35 1) }, { quoted := some 99 }, false, {}),
  ({ tweet_id := 2, author_id := 12, in_network := some true, weighted_score := some ((f64 pow).lit 33 1) }, { quoted := some 99 }, false, {})]
def quoteCands : List (Cand Float) := quotes.map fun p => whole p.1 p.2.1 p.2.2.1 p.2.2.2
def quotePosts : List (Post' Float × Extras Float) := quotes.map fun p => (p.1, p.2.1)
/-- What the ranker decodes from the row of such a post. Without the switch there are no bytes. -/
def payloadFor (on : Bool) : Option (Payload Float) := if on then some { quoted_tweet_id := 99 } else none
def quoteItems (on : Bool) : PoolOf Float := quotes.map fun p => (p.1, payloadFor on)

/-- **Two distinct posts**: other ids, other authors, and neither is a repost. So the filters of the home mixer that look at the ids of posts and of originals find no repeat. -/
theorem quotes_distinct : (quotes.map (·.1.tweet_id)).Nodup ∧ (quotes.map (·.1.author_id)).Nodup ∧ (quotes.map (·.1.retweeted)) = [none, none] ∧
    (quotes.map (·.2.1.quoted)) = [some 99, some 99] := ⟨by decide, by decide, rfl, rfl⟩

/-- The ranker's value model gives the same numbers in both runs: it does not read the quoted id. -/
theorem quote_numbers (on : Bool) : (ReplyPathProof.Witness.out "weighted" (quoteItems on)).scores = [2.625, (f64 pow).lit 33 1] ∧
    (ReplyPathProof.Witness.out "weighted" (quoteItems on)).weighted = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] := by cases on <;> count
theorem quote_calm (on : Bool) : ReplyPathProof.Witness.tame "weighted" (quoteItems on) = true := by cases on <;> count
theorem quote_sent (on : Bool) : (sentPool (floatLibm pow) (knobs (f64 pow) "weighted") (quoteItems on)).map (·.score) = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] := by
  cases on <;> decide +kernel

/-- The posts of the request as the ranker reads them. -/
def quoteKeys (on : Bool) : List (ForYou.Scoring.RankCand Float) := LocalValueProof.rows (knobs (f64 pow) "weighted") (sentPool (floatLibm pow) (knobs (f64 pow) "weighted") (quoteItems on))
theorem keys_quoted (on : Bool) : (quoteKeys on).map quotedOf = if on then [99, 99] else [0, 0] := by cases on <;> decide +kernel
/-- **Content dedup on these numbers.** The post with 2.625 repeats the one with 3.3, if the quoted id was sent. -/
theorem quote_cleared (on : Bool) : ReplyPathProof.filled (f64 pow) (cleared true (quoteKeys on) (([2.625, (f64 pow).lit 33 1] : List Float).map some)) =
    [if on then (f64 pow).lit 0 1 else 2.625, (f64 pow).lit 33 1] := by cases on <;> decide +kernel

theorem quote_client (on : Bool) : Client (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending on) cachedRequest) (sending on) cachedRequest quoteCands quotePosts
    (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) (RankerOutcome.defaults LocalValueProof.Witness.outside) :=
  client_of rfl ⟨fun _ _ _ e => by cases e; exact ⟨[], rfl⟩, fun _ _ _ e => by cases e; exact fun _ m => nomatch m⟩ (by constructor <;> intro _ _ <;> exact ⟨_, rfl⟩)
    plainMarks (sending on) cachedRequest quotes (by decide) (by decide)

/-! ## 2. The request -/

/-- The parsed request in the network does not change the local score. The network and the query are variables here, so nothing is computed. -/
theorem weigh_request {α : Type} [Arith α] (fm : FloatModel α) (O : OutcomeProof.Outside α) (E : RequestPathProof.Elsewhere α) (marks : List (Val α) → List (Event α) → Nat → Marks)
    (q : Req α) (c : Cand α) : OutcomeProof.weigh (RequestPathProof.withRequest fm O E marks) q c = OutcomeProof.weigh O q c := rfl

/-- The local score of a post that quotes post 99, for both values of the switch. -/
theorem quote_local (on : Bool) (y : Post' Float) :
    OutcomeProof.weigh (Live (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (asking (sending on) cachedRequest) (whole y { quoted := some 99 } false {}) =
      ForYou.Scoring.localWeighted (floatLibm pow) (LocalValueProof.homeS (knobs (f64 pow) "weighted")) false y :=
  (weigh_request (f64 pow) (LocalValueProof.withText (f64 pow) (wired (f64 pow) configured LocalValueProof.Witness.outside)) named plainMarks (asking (sending on) cachedRequest)
    (whole y { quoted := some 99 } false {})).trans
    (LocalValueProof.weigh_text (f64_reads pow) (unit_float pow) (wired (f64 pow) configured LocalValueProof.Witness.outside) (K := knobs (f64 pow) "weighted") (n := some 120)
      (RequestPathProof.asking_asks (sending on) cachedRequest) (RequestPathProof.whole_holds y { quoted := some 99 } false {}).1)

/-- **What the request holds**: the cached scores, no lift, and in the payload the quoted id or nothing. -/
theorem quote_items (on : Bool) {b : Built} {o : ColdProof.Outcome Float} {R : Message Float}
    (L : RankerOutcome.Local (Live (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (asking (sending on) cachedRequest) quoteCands
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) o)
    (P : Posted (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending on) cachedRequest) (sending on) cachedRequest quoteCands quotePosts b o R) :
    itemsOf (paired quotePosts R) o = sentPool (floatLibm pow) (knobs (f64 pow) "weighted") (quoteItems on) := by
  obtain ⟨ts, ls, mk, an, -, s⟩ := P
  have hts : ts = [] := an.topics
  have hls : ls = [] := an.labels
  subst hts hls
  have e : o = _ := LocalValueProof.Witness.no_lift L (by decide)
  refine List.ext_getElem? fun i => ?_
  rw [LocalValueProof.items_at, sentPool, List.getElem?_map, RequestPathProof.paired_at]
  unfold quotePosts quoteItems quoteCands at *
  simp only [List.getElem?_map]
  cases h : quotes[i]? with
  | none => rfl
  | some x =>
    obtain ⟨r, hr, A⟩ := s.each i (whole x.1 x.2.1 x.2.2.1 x.2.2.2) (x.1, x.2.1) (by rw [List.getElem?_map, h]; rfl) (by rw [List.getElem?_map, h]; rfl)
    have plain : x.2 = ({ quoted := some 99 }, false, {}) := by
      have m := List.mem_of_getElem? h
      simp only [quotes, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> rfl
    obtain ⟨y, z⟩ := x
    obtain rfl : z = _ := plain
    have sc : o.scores[i]? = some (ForYou.Scoring.localWeighted (floatLibm pow) (LocalValueProof.homeS (knobs (f64 pow) "weighted")) false y) := by
      rw [e]; simp only [List.map_map, List.getElem?_map, h, Option.map_some, Function.comp]
      exact congrArg some (quote_local on y)
    have l : OutcomeProof.liftOf o i = none := by rw [e]; rfl
    have pay : r.payload = payloadFor on := by
      have m0 : r.sheet.labels.marks = {} := A.marks
      have n0 : r.sheet.labels.negative = false := A.negative
      have q0 : r.sheet.labels.quality = {} := (A.quality {} rfl).1 rfl
      have l0 : r.sheet.labels = {} := by
        generalize r.sheet.labels = l at *
        obtain ⟨a, b, c⟩ := l
        simp only at m0 n0 q0
        subst m0 n0 q0; rfl
      have sh := A.sheet
      rw [l0] at sh
      unfold RequestPathProof.Row.payload
      cases on with
      | false =>
        have sh : r.sheet = {} := sh
        rw [sh]; rfl
      | true =>
        have sh : r.sheet = { quoted := 99 } := sh
        rw [sh]; rfl
    simp only [Option.map_some, Option.bind_some, hr, sc, l, pay, Option.getD_some]

/-! ## 3. The run -/

/-- The value model of the server on the request `R`. -/
def quoteOut (o : ColdProof.Outcome Float) (R : Message Float) : ForYou.Scoring.Out Float :=
  rankerOut (floatLibm pow) (knobs (f64 pow) "weighted") (ctxS ((f64 pow).lit 75 2)) true (some fun _ => 0) (itemsOf (paired quotePosts R) o)

/-- **Two quotes of one post, there and back.** The local scores 3.5 and 3.3 go out, the value model makes 2.625 and 3.3 of them, and with the switch on content dedup clears the first. -/
theorem quote_trip (on : Bool) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' t', Trip (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending on) cachedRequest) (sending on) cachedRequest quoteCands quotePosts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ o.scores = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] ∧
      (keys R).map quotedOf = (if on then [99, 99] else [0, 0]) ∧ (quoteOut o R).scores = [2.625, (f64 pow).lit 33 1] ∧ cs'.map Cand.id = [1, 2] ∧
      cs'.map Cand.score = [some (if on then (f64 pow).lit 0 1 else 2.625), some ((f64 pow).lit 33 1)] ∧
      cs'.map Cand.weighted = [some ((f64 pow).lit 35 1), some ((f64 pow).lit 33 1)] := by
  have C := quote_client on
  obtain ⟨o, R, cs', t', L, D, r, P, i, s, w, -⟩ := content_round (f64_reads pow) (totals_float pow) (unit_float pow) C ⟨fun _ _ => rfl, .inr fun _ _ => rfl⟩
    (RequestPathProof.asking_asks (sending on) cachedRequest) (K := knobs (f64 pow) "weighted") (sw := switches (f64 pow)) (w := (f64 pow).lit 75 2) (x := true) (rules := fun _ => 0) (head := fun _ => [])
    (fun _ _ _ => { permit := rfl, config := rfl, no_dpp := rfl
                    host := ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, by decide, by decide⟩
                    table := ⟨_, ScoringInputs.publishedCtx (f64 pow), rfl, LocalValueProof.Witness.full _ _, ReplyPathProof.Witness.published _ _, LocalValueProof.Witness.context _ _, by
                      show RequestPathProof.plainContext _ = _
                      unfold RequestPathProof.plainContext ScoringInputs.publishedCtx ctxS ForYou.Scoring.classFactors
                      simp only [show Arith.le (ForYou.Scoring.zero : Float) ((f64 pow).neg ((f64 pow).lit 10 1)) = false from by decide +kernel, Bool.and_false, Bool.not_false, Bool.and_self, ite_true]⟩ })
    { dedup := rfl, demotion := rfl, critic := .inr (.inl (show (f64 pow).eq ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true by decide +kernel)), finite := rfl }
    (by decide) (by decide) (by show (f64 pow).le ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true; decide +kernel) rfl rfl
    (fun _ => Nat.lt_of_le_of_lt List.count_le_length (by decide)) b st t (by
      intro o R L _ P
      show SortableOn _ _ ∧ _
      refine ⟨?_, fun _ _ _ => ⟨_, rfl⟩⟩
      rw [quote_items on L P]
      exact sortable_float pow _ (by
        intro x hx
        have := List.all_eq_true.mp (quote_calm on) x hx
        simpa using this))
  have it := quote_items on L r.sent
  have out : rankerOut (floatLibm pow) (knobs (f64 pow) "weighted") (ctxS ((f64 pow).lit 75 2)) true (some fun _ => 0) (itemsOf (paired quotePosts R) o) =
      ReplyPathProof.Witness.out "weighted" (quoteItems on) := by rw [it]; rfl
  have ks : keys R = quoteKeys on := by
    obtain ⟨_, _, _, -, -, S⟩ := r.sent
    rw [keys_pool S C.length (RankerOutcome.scored_each L) C.holds (knobs (f64 pow) "weighted") rfl, it]; rfl
  refine ⟨o, R, _, cs', t', r, ?_, ?_, ?_, i.trans rfl, ?_, ?_⟩
  · refine Eq.trans (List.ext_getElem? fun n => ?_) (quote_sent on)
    rw [← it, List.getElem?_map]
    cases h : (itemsOf (paired quotePosts R) o)[n]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at h
      have l1 := P.length
      have l2 := RankerOutcome.scored_each L
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some x => exact P.score n x h
  · rw [ks]; exact keys_quoted on
  · unfold quoteOut; rw [out]; exact (quote_numbers on).1
  · refine s.trans ?_
    simp only [out, ks, (quote_numbers on).1]
    have h := congrArg (List.map some) (quote_cleared on)
    exact h
  · refine w.trans ?_
    simp only [out, (quote_numbers on).2]; rfl

/-- **Zero is not a missing row.** The run with the switch on. Its reply has a row with 0 for post 1, so post 1 ends with 0, below post 2. With the same reply without that row, `score` would keep the local 3.5 for
post 1, above post 2, and count one post as missing. -/
theorem quote_zero_or_missing (b : Built) (st : Val Float) (t : Past Float) (ls : List (Label Float)) :
    ∃ o R rows cs' t', Trip (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending true) cachedRequest) (sending true) cachedRequest quoteCands quotePosts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ rows.map (·.id) = [1, 2] ∧ rows.map (·.score) = [(f64 pow).lit 0 1, (f64 pow).lit 33 1] ∧
      cs'.map Cand.score = [some ((f64 pow).lit 0 1), some ((f64 pow).lit 33 1)] ∧
      let O := Live (f64 pow) configured LocalValueProof.Witness.outside named plainMarks
      let q := asking (sending true) cachedRequest
      let less := rows.filter fun r => decide (r.id ≠ 1)
      (∃ y, (List.zipWith Cand.keep quoteCands (OutcomeProof.answer O q quoteCands o ls (some less)))[0]? = some y ∧ y.score = some ((f64 pow).lit 35 1)) ∧
        (OutcomeProof.merge less [] ((quoteCands.map Cand.id).zip (OutcomeProof.labelled O (OutcomeProof.locals O q quoteCands o) ls))).2 ≠ 0 := by
  obtain ⟨o, R, rows, cs', t', r, so, -, -, -, s, -⟩ := quote_trip true b st t
  have once := (quote_client true).once
  have back : rows.map (some ·.score) = [some ((f64 pow).lit 0 1), some ((f64 pow).lit 33 1)] := (scores_back r once).symm.trans s
  have rs : rows.map (·.score) = [(f64 pow).lit 0 1, (f64 pow).lit 33 1] := by
    refine (List.map_inj_right (f := some) fun _ _ e => Option.some.inj e).mp ?_
    rw [List.map_map]; exact back
  obtain ⟨⟨y, hy, ys⟩, n⟩ := without_row (O := Live (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (q := asking (sending true) cachedRequest) (cs := quoteCands) (o := o)
    (by rw [so] <;> rfl) once ls rows (i := 0) (c := whole _ _ _ _) rfl
  exact ⟨o, R, rows, cs', t', r, r.rows_ids.trans rfl, rs, s, ⟨y, hy, ys.trans (by rw [so] <;> rfl)⟩, n⟩

end ContentRoundTripProof
