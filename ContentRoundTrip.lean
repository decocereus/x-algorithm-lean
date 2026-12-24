import ContentRoundTripProof.Example

/-!
# From the home mixer to the ranker and back, with content dedup

`RankRoundTrip.with_config` joins `VMRanker::score` with the ranker service, but it assumes that content dedup changes nothing (`Steady.still`). There the body of content dedup is a parameter that sees only the
scores. Here the parsed `rank` calls the parsed `content_dedup::apply` on the request of the same run. So the theorems say which posts lose their score, from the posts that `score` sent.

* `round`: **the primary theorem.** In one run each post comes back with the weighted score of the ranker's value model for it. Its final score is 0 if it repeats a better post, and that of the value model
  otherwise.
* `nobody_says`, `service`: the old parameter has no effect, and what the parsed service answers to the request that `score` sent.
* `which_repeat`: when a post repeats a better one, in the fields of the candidates and the switches of the request.
* `switch_off`, `one_quote_stays`: what `VMRankerSendContentDedupInputs` changes. Without it nothing is taken if no debias inputs are sent either. **With debias inputs the quoted id is still sent**, so two
  quotes of one post still count as repeats.
* `row_counts`, `row_left_out`: a row with 0 sets the score to 0, and a missing row leaves the local score.
* `two_quotes`, `zero_or_missing`: two posts that quote a third one. They go out with 3.5 and 3.3. The value model gives 2.625 and 3.3. With the switch on they end with 0 and 3.3, and with it off with 2.625
  and 3.3.

The conditions are in `RoundTripProof.Client`, `Reached` and `Valued`, and in `Deduping`: a server with a config, no DPP and no debias models, demotion off, an idle critic and content dedup on. A config is not the default of
the release. The limits are in `notes/ContentRoundTrip.md`. `checks/ContentRoundTrip.py` compares such runs with the compiled programs. That is evidence and no proof against Rust.
-/
namespace ContentRoundTrip
open ContentRoundTripProof
open Bridge (Val FloatModel)
open Bridge.Machine (Reads Totals f64 ctxS SortableOn)
open RoundTripProof (Site Message Client Reached Posted Valued configured cachedRequest plainMarks)
open ReplyPathProof (order filled)
open ContentReplyProof (Repeats keys)
open ContentProof (cleared Above Stays quotedOf)
open RequestPathProof (Elsewhere Marks Flags Ask Extras Sent Reads' Rest shapeOf readsHeads named asking paired)
open LocalValueProof (Holds Drawn Pool itemsOf rankerOut farInputs rankS Asks)
open ForYou.Scoring (Arith Post' Libm)
open OutcomeProof (Req Cand Row Built Past Event Label)
set_option autoImplicit false

section
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : Elsewhere α}
  {marks : List (Val α) → List (Event α) → Nat → Marks} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)}
  {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α} {K : LocalValueProof.Knobs α} {sw : ReplyPathProof.Switches α} {w : α} {x : Bool} {rules : Nat → α}
  {head : ForYou.Scoring.Cand α → List (String × α × α)}

/-! ## 1. The run -/

/-- **There and back with content dedup.** The conditions are those of `RankRoundTrip.with_config` without `Steady.still`: nothing is assumed about repeats, and no result of content dedup is given. `N` says that the
sorts end: no NaN is sorted, and the sort for the log line of the service returns.

Then the stage returns, in one run (`Trip`): the request `R` is the one of this run, the parsed service answered it with these rows, and every call to the ranker carried it. The scores are those of the value model
after the rule of content dedup for the posts of `R`. `Each` says it post by post: a post that repeats a better one ends with 0, every other post with the score of the value model, and both keep the weighted score. -/
theorem round (Rd : Reads fm m) (T : Totals fm) (h01 : Bridge.UnitOrdered fm) (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) {n : Option Int} (A : Asks q K n)
    (V : ∀ vs past, (at' vs past).down = none → Valued fm (at' vs past) a f K sw w x rules head) (D : Deduping fm sw) (user : a.user < 2 ^ 64) (small : cs.length < 2 ^ 32)
    (off : fm.le K.sigma (fm.lit 0 1) = true) (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (authors : ∀ y, (ps.map (·.1.author_id)).count y < 128) (b : Built) (st : Val α) (t : Past α)
    (N : ∀ o R, RankerOutcome.Local (Live fm at' M E marks) q cs p o → Drawn (Live fm at' M E marks) q cs t o → Posted fm at' M E marks q f a cs ps b o R →
      let is := itemsOf (paired ps R) o
      let far := farInputs K x (some rules) is
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K))) ∧
      ∀ vs past, (at' vs past).down = none → ∃ l, (at' vs past).around.sorts order ((rowsFor fm m K sw.md5 w x rules head is R).map Row.enc) = .ok l) :
    ∃ o R cs' t', RankerOutcome.Local (Live fm at' M E marks) q cs p o ∧ Drawn (Live fm at' M E marks) q cs t o ∧
      let is := itemsOf (paired ps R) o
      let out := rankerOut m K (ctxS w) x (some rules) is
      Trip fm at' M E marks q f a cs ps k b st t o R (rowsFor fm m K sw.md5 w x rules head is R) cs' t' ∧ Pool cs o is ∧ cs'.map Cand.id = cs.map Cand.id ∧
      cs'.map Cand.score = (filled fm (cleared sw.md5 (keys R) (out.scores.map some))).map some ∧ cs'.map Cand.weighted = out.weighted.map some ∧
      Each fm sw.md5 cs cs' (keys R) out.scores out.weighted := content_round Rd T h01 C U A V D user small off pre div authors b st t N

/-- **Nobody says what content dedup does.** `Site` still has the field that `RankRoundTrip.lean` uses for it. Whatever stands there, the service is the same. -/
theorem nobody_says (s : Site α) (d : List (Option α) → ScoringInputs.Ans (List (Option α))) :
    serve fm { s with outside := { s.outside with dedup := d } } = serve fm s := parameter_unread fm s d

/-- **The server half**: what the parsed service answers to a request that is about the candidates (`Sent`), whichever of them repeat each other. -/
theorem service (Rd : Reads fm m) (T : Totals fm) (h01 : Bridge.UnitOrdered fm) {s : Site α} (V : Valued fm s a f K sw w x rules head) (D : Deduping fm sw)
    {n : Option Int} (Q : Reads' q f a) (A : Asks q K n) (len : ps.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) {o : ColdProof.Outcome α} (scored : o.scores.length = cs.length)
    (lifts : ∀ l, o.lift = some l → l.2 < 2 ^ 32) (user : a.user < 2 ^ 64) (small : cs.length < 2 ^ 32)
    (off : fm.le K.sigma (fm.lit 0 1) = true) (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (authors : ∀ y, (ps.map (·.1.author_id)).count y < 128)
    {ts : List (Option (Val α))} {ls : List (Label α)} {mk : Nat → Marks} {R : Message α} (S : Sent E f a q cs ps o ts ls mk R)
    (sorts : let far := farInputs K x (some rules) (itemsOf (paired ps R) o)
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K))))
    (logs : ∃ l, s.around.sorts order ((rowsFor fm m K sw.md5 w x rules head (itemsOf (paired ps R) o) R).map Row.enc) = .ok l) :
    serve fm s R.seen = .ok (ReplyPathProof.sentBack (rowsFor fm m K sw.md5 w x rules head (itemsOf (paired ps R) o) R), [none, none]) :=
  content_serves Rd T h01 V D Q A len hold scored lifts user small off pre div authors S sorts logs

/-! ## 2. Which posts repeat -/

/-- **When a post repeats a better one**, from the candidates and the switches of the request. `l` are the scores of the value model. Post `i` has a finite score, a post `j` is above it and keeps its own score, and
the two have a key in common that was sent (`Common`): the id of a post, of its original, of the post that it quotes or of a source of its media, or a media id, or a digest. `Tidy`: the media of a quoted
post are given only with its id. -/
theorem which_repeat {o : ColdProof.Outcome α} {ts : List (Option (Val α))} {ls : List (Label α)} {mk : Nat → Marks} {R : Message α} {md5 : Bool} {l : List (Option α)}
    (S : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (tidy : ∀ p ∈ ps, Tidy p.2) (i : Nat) : Repeats md5 (keys R) l i ↔
    ∃ x p j p', l[i]? = some (some x) ∧ Arith.fin x = true ∧ ps[i]? = some p ∧ Above l j i ∧ Stays md5 (keys R) l j ∧ ps[j]? = some p' ∧ Common (shapeOf f a) md5 p p' :=
  repeats_iff S len tidy i

section
variable {cs' : List (Cand α)} {b : Built} {o : ColdProof.Outcome α} {R : Message α} {md5 : Bool} {scores weighted : List α}

/-- **`VMRankerSendContentDedupInputs` off, and no debias inputs.** No debias inputs are sent for a request that reuses cached scores in additive mode and shows no heads (`readsHeads`), or with their own switch off. Then every
post ends with the score of the value model, whatever it quotes and shows, if no two posts have one original. `H` is the last part of `round`. -/
theorem switch_off (P : Posted fm at' M E marks q f a cs ps b o R) (len : ps.length = cs.length) (tidy : ∀ p ∈ ps, Tidy p.2) (deb : readsHeads f a = false ∨ f.debias = false) (off : f.dedup = false)
    (once : (ps.map (original ·.1)).Nodup) (H : Each fm md5 cs cs' (keys R) scores weighted) {i : Nat} {c : Cand α} (hc : cs[i]? = some c) :
    ∃ y, cs'[i]? = some y ∧ y.id = c.id ∧ y.score = scores[i]? ∧ y.weighted = weighted[i]? := quiet_end P len tidy deb off once H hc

/-- **Of two quotes of one post one ends with 0**, if both have a finite score and the quoted id was sent. It is sent with `VMRankerSendContentDedupInputs` on, and **also with that switch off if debias inputs are
sent**. The other quote can lose its score to a third post. -/
theorem one_quote_stays (T : Totals fm) (P : Posted fm at' M E marks q f a cs ps b o R) (len : ps.length = cs.length) (tidy : ∀ p ∈ ps, Tidy p.2)
    (on : f.dedup = true ∨ readsHeads f a = true ∧ f.debias = true) (H : Each fm md5 cs cs' (keys R) scores weighted) {i j k : Nat} (ne : i ≠ j) {p p' : Post' α × Extras α}
    (hp : ps[i]? = some p) (hp' : ps[j]? = some p') (z : k ≠ 0) (e : p.2.quoted = some k) (e' : p'.2.quoted = some k) {x y : α} (hx : scores[i]? = some x) (hy : scores[j]? = some y)
    (fx : Arith.fin x = true) (fy : Arith.fin y = true) : ∃ d, (cs'[i]? = some d ∨ cs'[j]? = some d) ∧ d.score = some (fm.lit 0 1) :=
  quotes_end T P len tidy (on.elim dedup_sends fun h => debias_sends h.1 h.2) H ne hp hp' z e e' hx hy fx fy
end

/-! ## 3. A row with 0 and no row -/

section
variable {O : OutcomeProof.Outside α} {cs' : List (Cand α)} {o : ColdProof.Outcome α} {rows : List (Row α)}

/-- **A row counts whatever its score is.** For any reply: a post with a row gets the score of the row, also if that is 0, and a post without one keeps the local score. -/
theorem row_counts (H : RankerOutcome.Kept O q cs o (some rows) cs') (once : (cs.map Cand.id).Nodup) {i : Nat} {c : Cand α} (hc : cs[i]? = some c) :
    ∃ y, cs'[i]? = some y ∧ (∀ r, OutcomeProof.lastRow rows c.id = some r → y.score = some r.score) ∧ (OutcomeProof.lastRow rows c.id = none → y.score = o.scores[i]?) := row_or_local H once hc

/-- **The same reply without the row of one post.** That post keeps its local score, and the number of missing posts is not 0. For such a number `score` records the fallback `missing_candidate`. The published service sends one
row for each post (`Trip.rows_ids`), so this is about the merge alone. -/
theorem row_left_out (scored : o.scores.length = cs.length) (once : (cs.map Cand.id).Nodup) (ls : List (Label α)) (rows : List (Row α)) {i : Nat} {c : Cand α} (hc : cs[i]? = some c) :
    let less := rows.filter fun r => decide (r.id ≠ c.id)
    (∃ y, (List.zipWith Cand.keep cs (OutcomeProof.answer O q cs o ls (some less)))[i]? = some y ∧ y.score = o.scores[i]?) ∧
      (OutcomeProof.merge less [] ((cs.map Cand.id).zip (OutcomeProof.labelled O (OutcomeProof.locals O q cs o) ls))).2 ≠ 0 := without_row scored once ls rows hc
end
end

/-! ## 4. Two quotes of one post -/

open LocalValueProof.Witness (pow)

/-- The two posts have different ids and authors, and neither is a repost. Both quote post 99, which is not in the list. -/
theorem distinct : (quotes.map (·.1.tweet_id)).Nodup ∧ (quotes.map (·.1.author_id)).Nodup ∧ (quotes.map (·.1.retweeted)) = [none, none] ∧ (quotes.map (·.2.1.quoted)) = [some 99, some 99] :=
  quotes_distinct

/-- **Two posts that quote a third one**, on 64-bit floats, at the published values, for a request that reuses cached scores. `on` is `VMRankerSendContentDedupInputs`, and nothing else differs between the two runs.

| | Post 1, from out of network | Post 2, from a followed author |
| --- | --- | --- |
| Sent | 3.5 | 3.3 |
| Value model | 2.625 | 3.3 |
| Final score, switch off | 2.625 | 3.3 |
| Final score, switch on | 0 | 3.3 |
| Weighted score, both | 3.5 | 3.3 |

Without the switch the ranker reads 0 as the quoted id, which is no key. All conditions of `round` hold here. That the two posts get through the filters before this scorer is read from the source and not proved. -/
theorem two_quotes (on : Bool) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' t', Trip (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending on) cachedRequest) (sending on) cachedRequest quoteCands quotePosts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ o.scores = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] ∧
      (keys R).map quotedOf = (if on then [99, 99] else [0, 0]) ∧ (quoteOut o R).scores = [2.625, (f64 pow).lit 33 1] ∧ cs'.map Cand.id = [1, 2] ∧
      cs'.map Cand.score = [some (if on then (f64 pow).lit 0 1 else 2.625), some ((f64 pow).lit 33 1)] ∧
      cs'.map Cand.weighted = [some ((f64 pow).lit 35 1), some ((f64 pow).lit 33 1)] := quote_trip on b st t

/-- **0 is not a missing row.** With the switch on the reply has a row with 0 for post 1, and post 1 ends with 0, below post 2. The same reply without that row leaves the local 3.5 in post 1, which is above post 2, and
post 1 counts as missing. `ls` are any labels. -/
theorem zero_or_missing (b : Built) (st : Val Float) (t : Past Float) (ls : List (Label Float)) :
    ∃ o R rows cs' t', Trip (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending true) cachedRequest) (sending true) cachedRequest quoteCands quotePosts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ rows.map (·.id) = [1, 2] ∧ rows.map (·.score) = [(f64 pow).lit 0 1, (f64 pow).lit 33 1] ∧
      cs'.map Cand.score = [some ((f64 pow).lit 0 1), some ((f64 pow).lit 33 1)] ∧
      let O := Live (f64 pow) configured LocalValueProof.Witness.outside named plainMarks
      let q := asking (sending true) cachedRequest
      let less := rows.filter fun r => decide (r.id ≠ 1)
      (∃ y, (List.zipWith Cand.keep quoteCands (OutcomeProof.answer O q quoteCands o ls (some less)))[0]? = some y ∧ y.score = some ((f64 pow).lit 35 1)) ∧
        (OutcomeProof.merge less [] ((quoteCands.map Cand.id).zip (OutcomeProof.labelled O (OutcomeProof.locals O q quoteCands o) ls))).2 ≠ 0 := quote_zero_or_missing b st t ls

end ContentRoundTrip
