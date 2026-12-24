import ContentRoundTripProof.Keys
import RoundTripProof.Witness
import ReplyPathProof.Witness

/-!
Two posts that quote a third one, in a request without cached scores, on 64-bit floats and at the published values.

Post 1 is from a followed author, post 2 is from out of network. Neither has a score of any kind: each has one prediction, a like. Both quote post 99, which is not in the list. The run is done for all four values
of the two switches of the home mixer that decide what the ranker gets for content dedup. The server is `RoundTripProof.configured` in all of them, and its own switch for content dedup is on.

The steps are those of `ContentRoundTripProof/Example.lean`, which is about cached scores. That file is not imported.
-/
namespace FreshQuotesProof
open Bridge (Val FloatModel rat)
open Bridge.Machine
open RoundTripProof (Message Client Posted configured plainMarks client_of)
open RequestPathProof (Marks Flags Ask Extras Quality About shapeOf whole asking named paired)
open ContentRoundTripProof (Live Trip wired content_round keys_pool row_sends scores_back)
open ContentReplyProof (keys)
open ContentProof (cleared quotedOf)
open LocalValueProof (itemsOf rankerOut)
open LocalValueProof.Witness (pow knobs PoolOf sentPool liked)
open ReplyPathProof.Witness (switches)
open ForYou.Scoring (Arith Post' Payload RankCand)
open OutcomeProof (Req Cand Row Built Past Event Label)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. The request and the posts -/

/-- A request that found no cached posts. All else is as in `RoundTripProof.cachedRequest`. -/
def freshRequest : Ask Float := ⟨9, 1000, false, false, [], false, false, "RequestType::ForYou", none, [], none⟩
/-- The defaults of the release, with these values for `VMRankerSendContentDedupInputs` and `VMRankerSendDebiasInputs`. -/
def sending (dedup debias : Bool) : Flags := { dedup := dedup, debias := debias }

/-- Post 1, from a followed author. A like is predicted with 0.45. -/
def near {α : Type} [Arith α] (fm : FloatModel α) : Post' α := liked fm 1 11 45
/-- Post 2, from out of network. A like is predicted with 0.5. -/
def far {α : Type} [Arith α] (fm : FloatModel α) : Post' α := { liked fm 2 12 50 with in_network := some false }
def quoting : Extras Float := { quoted := some 99 }
def quotes : List (Post' Float × Extras Float × Bool × Quality) := [(near (f64 pow), quoting, false, {}), (far (f64 pow), quoting, false, {})]
def cands : List (Cand Float) := quotes.map fun p => whole p.1 p.2.1 p.2.2.1 p.2.2.2
def posts : List (Post' Float × Extras Float) := quotes.map fun p => (p.1, p.2.1)
/-- What the value model and content dedup read of the bytes of such a row. -/
def payloadFor {α : Type} (sent : Bool) : Option (Payload α) := if sent then some { quoted_tweet_id := 99 } else none
def items (sent : Bool) : PoolOf Float := quotes.map fun p => (p.1, payloadFor sent)
/-- The same two posts in exact arithmetic. -/
def exactItems (sent : Bool) : PoolOf Rat := [(near rat, payloadFor sent), (far rat, payloadFor sent)]

/-- **Two ordinary posts, and nothing computed before.** Other ids, other authors, no repost and no reply. No post has a cached weighted score, a score or an attached reply. -/
theorem quotes_plain : cands.map Cand.id = [1, 2] ∧ (quotes.map (·.1.author_id)) = [11, 12] ∧ (quotes.map (·.1.retweeted)) = [none, none] ∧ (quotes.map (·.1.in_reply_to)) = [none, none] ∧
    (quotes.map (·.2.1.quoted)) = [some 99, some 99] ∧ cands.map (·.weighted) = [none, none] ∧ cands.map (·.score) = [none, none] ∧ cands.map (·.attached.isSome) = [false, false] ∧
    (quotes.map (·.1.phoenix_scores)) = ([{ favorite_score := some ((f64 pow).lit 45 2) }, { favorite_score := some ((f64 pow).lit 50 2) }] : List (ForYou.Scoring.Scores Float)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **What the request says it sends.** It has no cached scores, so the switch for debias inputs counts. -/
theorem shape_is (dedup debias : Bool) : (shapeOf (sending dedup debias) freshRequest).debias = debias ∧ (shapeOf (sending dedup debias) freshRequest).dedup = dedup := by
  cases dedup <;> cases debias <;> exact ⟨rfl, rfl⟩

/-! ## 2. The numbers -/

/-- The final and the weighted score of the ranker's value model for the post at place `i`. The numbers come from the two predictions. -/
def final (i : Nat) : Float := (ReplyPathProof.Witness.out "weighted" (items false)).scores.getD i 0
def weight (i : Nat) : Float := (ReplyPathProof.Witness.out "weighted" (items false)).weighted.getD i 0

/-- The value model gives the same numbers with and without the quoted id: it does not read it. -/
theorem numbers (sent : Bool) : (ReplyPathProof.Witness.out "weighted" (items sent)).scores = [final 0, final 1] ∧
    (ReplyPathProof.Witness.out "weighted" (items sent)).weighted = [weight 0, weight 1] := by
  cases sent <;> (unfold final weight; count)
/-- **The size of the numbers.** Post 2 has the higher weighted score, and post 1 the higher final one. All are above 0. -/
theorem sizes : ((0.3195 : Float) < final 0 ∧ final 0 < 0.3197) ∧ ((0.2662 : Float) < final 1 ∧ final 1 < 0.2663) ∧
    ((0.3195 : Float) < weight 0 ∧ weight 0 < 0.3197) ∧ ((0.3549 : Float) < weight 1 ∧ weight 1 < 0.3551) := by
  unfold final weight; count
/-- The home mixer computes the same weighted scores. -/
theorem sent_scores (sent : Bool) : (sentPool (floatLibm pow) (knobs (f64 pow) "weighted") (items sent)).map (·.score) = [weight 0, weight 1] := by
  cases sent <;> (unfold weight; count)
theorem calm (sent : Bool) : ReplyPathProof.Witness.tame "weighted" (items sent) = true := by cases sent <;> count

/-- The posts of the request as the ranker reads them. -/
def readAs (sent : Bool) : List (RankCand Float) := LocalValueProof.rows (knobs (f64 pow) "weighted") (sentPool (floatLibm pow) (knobs (f64 pow) "weighted") (items sent))
theorem keys_quoted (sent : Bool) : (readAs sent).map quotedOf = if sent then [99, 99] else [0, 0] := by cases sent <;> decide +kernel
/-- **Content dedup on these numbers.** Post 2 is behind post 1 and repeats its quote, if the quoted id was sent. -/
theorem cleared_is (sent : Bool) : ReplyPathProof.filled (f64 pow) (cleared true (readAs sent) (([final 0, final 1] : List Float).map some)) =
    [final 0, if sent then (f64 pow).lit 0 1 else final 1] := by
  cases sent <;> (unfold final; count)

/-- **The same in exact arithmetic**: the local scores, the weighted and the final ones of the ranker. So no order here comes from rounding. -/
theorem exact_numbers (sent : Bool) : LocalValueProof.Witness.four ratLibm rat "weighted" (exactItems sent) = ([0.3196, 0.355], [0.3196, 0.355], [0.3196, 0.355], [0.3196, 0.26625]) := by
  unfold LocalValueProof.Witness.four
  cases sent <;> compute

/-! ## 3. The request that leaves -/

theorem fresh_client (dedup debias : Bool) : Client (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending dedup debias) freshRequest) (sending dedup debias) freshRequest
    cands posts (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) (RankerOutcome.defaults LocalValueProof.Witness.outside) :=
  client_of rfl ⟨fun _ _ _ e => by cases e; exact ⟨[], rfl⟩, fun _ _ _ e => by cases e; exact fun _ m => nomatch m⟩ (by constructor <;> intro _ _ <;> exact ⟨_, rfl⟩)
    plainMarks (sending dedup debias) freshRequest quotes (by decide) (by decide)

/-- The parsed request in the network does not change the local score. The network and the query are variables here, so nothing is computed. -/
theorem weigh_request {α : Type} [Arith α] (fm : FloatModel α) (O : OutcomeProof.Outside α) (E : RequestPathProof.Elsewhere α) (marks : List (Val α) → List (Event α) → Nat → Marks)
    (q : Req α) (c : Cand α) : OutcomeProof.weigh (RequestPathProof.withRequest fm O E marks) q c = OutcomeProof.weigh O q c := rfl

/-- **The local score of any post**, for any switches and any request. It is computed from the predictions if there is no cached one. -/
theorem local_any (f : Flags) (a : Ask Float) (y : Post' Float) (x : Extras Float) :
    OutcomeProof.weigh (Live (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (asking f a) (whole y x false {}) =
      ForYou.Scoring.localWeighted (floatLibm pow) (LocalValueProof.homeS (knobs (f64 pow) f.mode)) false y := by
  have w := LocalValueProof.weigh_text (f64_reads pow) (unit_float pow) (wired (f64 pow) configured LocalValueProof.Witness.outside)
    (RequestPathProof.asking_asks f a) (RequestPathProof.whole_holds y x false {}).1
  rw [show LocalValueProof.big (some 120) = false from by decide] at w
  exact (weigh_request (f64 pow) (LocalValueProof.withText (f64 pow) (wired (f64 pow) configured LocalValueProof.Witness.outside)) named plainMarks (asking f a) (whole y x false {})).trans w

/-- A service that was asked gave the labels. -/
theorem labels_given {α : Type} [Arith α] {O : OutcomeProof.Outside α} {h : RequestPathProof.Shape} {vs : List (Val α)} {ts : List (Option (Val α))} {ls : List (Label α)}
    (A : RequestPathProof.Answered O h vs ts ls) (on : h.ineligible = true) : ∃ past, O.labels vs past = .gave ls := by
  have x := A.labels
  rw [ite_eq_left on] at x
  exact x

/-- A sheet with a quoted id and no marks, media or sources gives this payload, whatever its other fields are. The ranker does not decode them here. -/
theorem quoted_payload {α : Type} [Arith α] {r : RequestPathProof.Row α} {n : Nat} (z : n ≠ 0) (m : r.sheet.labels.marks = {}) (q : r.sheet.quoted = n) (i : r.sheet.mediaIds = []) (d : r.sheet.md5s = [])
    (s : r.sheet.sources = []) : r.payload = some { quoted_tweet_id := n } := by
  have b : r.sheet.blank = false := by
    unfold RequestPathProof.Sheet.blank
    rw [q, decide_eq_false z]
    simp only [Bool.and_false, Bool.false_and]
  unfold RequestPathProof.Row.payload
  rw [b, m, q, i, d, s] <;> rfl

/-- **The bytes of one of the two rows.** The quoted id is there if one of the two switches is on. Debias inputs add features and no other key. -/
theorem row_payload (dedup debias : Bool) {y : Post' Float} {s : Option Float} {lift : Option Nat} {mk : Marks} {r : RequestPathProof.Row Float}
    (A : About named (shapeOf (sending dedup debias) freshRequest) (y, quoting) (whole y quoting false {}) s lift none none mk r) : r.payload = payloadFor (dedup || debias) := by
  have m0 : r.sheet.labels.marks = {} := A.marks
  have t := row_sends A (fun _ => rfl)
  cases dedup with
  | true => exact quoted_payload (n := 99) (by decide) m0 (by cases debias <;> exact t.1) t.2.1 t.2.2.1 t.2.2.2
  | false =>
    cases debias with
    | true => exact quoted_payload (n := 99) (by decide) m0 t.1 t.2.1 t.2.2.1 t.2.2.2
    | false =>
      have n0 : r.sheet.labels.negative = false := A.negative
      have q0 : r.sheet.labels.quality = {} := (A.quality {} rfl).1 rfl
      have l0 : r.sheet.labels = {} := by
        generalize r.sheet.labels = l at *
        obtain ⟨a, b, c⟩ := l
        simp only at m0 n0 q0
        subst m0 n0 q0; rfl
      have sh := A.sheet
      rw [l0] at sh
      have sh : r.sheet = {} := sh
      unfold RequestPathProof.Row.payload
      rw [sh] <;> rfl

/-- **What the request holds**: the scores that the home mixer computed from the predictions, no lift, and in the bytes the quoted id or nothing. -/
theorem fresh_items (dedup debias : Bool) {b : Built} {o : ColdProof.Outcome Float} {R : Message Float}
    (L : RankerOutcome.Local (Live (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (asking (sending dedup debias) freshRequest) cands
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) o)
    (P : Posted (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending dedup debias) freshRequest) (sending dedup debias) freshRequest cands posts b o R) :
    itemsOf (paired posts R) o = sentPool (floatLibm pow) (knobs (f64 pow) "weighted") (items (dedup || debias)) := by
  obtain ⟨ts, ls, mk, an, -, s⟩ := P
  have hts : ts = [] := an.topics
  -- a fresh request asks for the labels, and the service has none
  have hls : ls = [] := by
    obtain ⟨past, h⟩ := labels_given an rfl
    have h : OutcomeProof.Reply.gave ([] : List (Label Float)) = .gave ls := h
    injection h with h
    exact h.symm
  subst hts hls
  have e : o = _ := LocalValueProof.Witness.no_lift L (by decide)
  refine List.ext_getElem? fun i => ?_
  rw [LocalValueProof.items_at, sentPool, List.getElem?_map, RequestPathProof.paired_at]
  unfold posts items cands at *
  simp only [List.getElem?_map]
  cases h : quotes[i]? with
  | none => rfl
  | some x =>
    obtain ⟨r, hr, A⟩ := s.each i (whole x.1 x.2.1 x.2.2.1 x.2.2.2) (x.1, x.2.1) (by rw [List.getElem?_map, h]; rfl) (by rw [List.getElem?_map, h]; rfl)
    have plain : x.2 = (quoting, false, {}) := by
      have m := List.mem_of_getElem? h
      simp only [quotes, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> rfl
    obtain ⟨y, z⟩ := x
    obtain rfl : z = _ := plain
    have sc : o.scores[i]? = some (ForYou.Scoring.localWeighted (floatLibm pow) (LocalValueProof.homeS (knobs (f64 pow) "weighted")) false y) := by
      rw [e]; simp only [List.map_map, List.getElem?_map, h, Option.map_some, Function.comp]
      exact congrArg some (local_any (sending dedup debias) freshRequest y quoting)
    have l : OutcomeProof.liftOf o i = none := by rw [e]; rfl
    have pay : r.payload = payloadFor (dedup || debias) := row_payload dedup debias A
    simp only [Option.map_some, Option.bind_some, hr, sc, l, pay, Option.getD_some]

/-! ## 4. The run -/

/-- The value model of the server on the request `R`. -/
def modelOut (o : ColdProof.Outcome Float) (R : Message Float) : ForYou.Scoring.Out Float :=
  rankerOut (floatLibm pow) (knobs (f64 pow) "weighted") (ctxS ((f64 pow).lit 75 2)) true (some fun _ => 0) (itemsOf (paired posts R) o)

/-- **Two fresh quotes of one post, there and back**, for each value of the two switches. -/
theorem fresh_trip (dedup debias : Bool) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' t', Trip (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending dedup debias) freshRequest) (sending dedup debias) freshRequest cands posts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ o.scores = [weight 0, weight 1] ∧
      (keys R).map quotedOf = (if dedup || debias then [99, 99] else [0, 0]) ∧ (modelOut o R).scores = [final 0, final 1] ∧
      rows.map (·.id) = [1, 2] ∧ rows.map (·.score) = [final 0, if dedup || debias then (f64 pow).lit 0 1 else final 1] ∧
      cs'.map Cand.id = [1, 2] ∧ cs'.map Cand.score = [some (final 0), some (if dedup || debias then (f64 pow).lit 0 1 else final 1)] ∧
      cs'.map Cand.weighted = [some (weight 0), some (weight 1)] := by
  have C := fresh_client dedup debias
  obtain ⟨o, R, cs', t', L, -, r, P, i, s, w, -⟩ := content_round (f64_reads pow) (totals_float pow) (unit_float pow) C ⟨fun _ _ => rfl, .inr fun _ _ => rfl⟩
    (RequestPathProof.asking_asks (sending dedup debias) freshRequest) (K := knobs (f64 pow) "weighted") (sw := switches (f64 pow)) (w := (f64 pow).lit 75 2) (x := true) (rules := fun _ => 0)
    (head := fun _ => [])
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
      rw [fresh_items dedup debias L P]
      exact sortable_float pow _ (by
        intro x hx
        have := List.all_eq_true.mp (calm (dedup || debias)) x hx
        simpa using this))
  have it := fresh_items dedup debias L r.sent
  have out : rankerOut (floatLibm pow) (knobs (f64 pow) "weighted") (ctxS ((f64 pow).lit 75 2)) true (some fun _ => 0) (itemsOf (paired posts R) o) =
      ReplyPathProof.Witness.out "weighted" (items (dedup || debias)) := by rw [it] <;> rfl
  have ks : keys R = readAs (dedup || debias) := by
    obtain ⟨_, _, _, -, -, S⟩ := r.sent
    rw [keys_pool S C.length (RankerOutcome.scored_each L) C.holds (knobs (f64 pow) "weighted") rfl, it] <;> rfl
  have ends : cs'.map Cand.score = [some (final 0), some (if dedup || debias then (f64 pow).lit 0 1 else final 1)] := by
    refine s.trans ?_
    simp only [out, ks, (numbers (dedup || debias)).1]
    exact congrArg (List.map some) (cleared_is (dedup || debias))
  refine ⟨o, R, _, cs', t', r, ?_, ?_, ?_, r.rows_ids.trans rfl, ?_, i.trans rfl, ends, ?_⟩
  · refine Eq.trans (List.ext_getElem? fun n => ?_) (sent_scores (dedup || debias))
    rw [← it, List.getElem?_map]
    cases h : (itemsOf (paired posts R) o)[n]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at h
      have l1 := P.length
      have l2 := RankerOutcome.scored_each L
      rw [List.getElem?_eq_none (by omega)] <;> rfl
    | some x => exact P.score n x h
  · rw [ks]; exact keys_quoted (dedup || debias)
  · unfold modelOut; rw [out]; exact (numbers (dedup || debias)).1
  · -- the rows of the answer have the scores that the posts end with
    refine (List.map_inj_right (f := some) fun _ _ e => Option.some.inj e).mp ?_
    rw [List.map_map]
    exact (scores_back r C.once).symm.trans ends
  · refine w.trans ?_
    simp only [out, (numbers (dedup || debias)).2] <;> rfl

end FreshQuotesProof
