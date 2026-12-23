import RoundTripProof.Configured
import RequestPathProof.Examples
import ReplyPathProof.Witness

/-! The conditions of the round can be met: on 64-bit floats, at the published values, by the parsed service. -/
namespace RoundTripProof
open Bridge (Val FloatModel optV)
open Bridge.Machine
open ReplyPathProof (order copies scoredRows)
open RequestPathProof (Marks Flags Ask Extras Quality Typed whole asking cachedAsk named answering paired)
open LocalValueProof (Drawn copyOf withText served itemsOf rankerOut)
open LocalValueProof.Witness (pow knobs PoolOf)
open ForYou.Scoring (Arith Post')
open OutcomeProof hiding copies Reads plain
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## 1. The answer and an error -/

section
variable {α : Type} [Arith α] {fm : FloatModel α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : RequestPathProof.Elsewhere α}
  {marks : List (Val α) → List (Event α) → Nat → Marks} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)}
  {p : ColdProof.Switches α} {k : Knobs α}

/-- The same instances, and none of their answers arrives. -/
def lost (at' : List (Val α) → List (Event α) → Site α) (e : Val α) : List (Val α) → List (Event α) → Site α := fun vs past => { at' vs past with down := some e }

/-- **The scores are those of a failed call.** After the round with copied scores, and after errors on both routes from the same past, each post has the same
score and the same weighted score. -/
theorem copy_is_failure (C : Client fm at' M E marks q f a cs ps p k) {b : Built} {st : Val α} {t : Past α} {o : ColdProof.Outcome α} {R : Message α}
    {cs' : List (Cand α)} {t' : Past α} (L : RankerOutcome.Local (World fm at' M E marks) q cs p o) (D : Drawn (World fm at' M E marks) q cs t o)
    (r : Round fm at' M E marks q f a cs ps k b st t o R (copyOf cs o.scores) cs' t') (e : Val α) :
    ∃ (cs2 : List (Cand α)) (t2 : _), RankerOutcome.stage (World fm (lost at' e) M E marks) b q cs st t = .ok (.list (cs2.map Cand.enc)) t2 ∧
      cs2.map Cand.id = cs'.map Cand.id ∧ cs2.map Cand.score = cs'.map Cand.score ∧ cs2.map Cand.weighted = cs'.map Cand.weighted := by
  obtain ⟨t0, first⟩ := D
  have S : RankerOutcome.Setting (World fm (lost at' e) M E marks) q cs p k := ⟨C.setting.laws, C.setting.cold, C.setting.knobs, C.setting.counts⟩
  have L2 : RankerOutcome.Local (World fm (lost at' e) M E marks) q cs p o := L
  have run := LocalValueProof.stage_at (World fm (lost at' e) M E marks) b q cs S st t L2 first
  have T : Typed (withText fm (wired fm (lost at' e) M)) := ⟨C.typed.topics, C.typed.labels⟩
  have A := wired_answers (fm := fm) (at' := lost at' e) C.answers
  have A : (withText fm (wired fm (lost at' e) M)).Answers := ⟨A.topics, A.labels, A.build, A.recent, A.gate, A.xds, A.dns, A.phoenix⟩
  obtain ⟨out, t2, h⟩ := RequestPathProof.request_returns (fm := fm) (E := E) (marks := marks) (o := o) T C.reads C.length C.holds C.no_reply A b k { t with tick := t0 }
  have error : ∀ vs past rows, Reply.gave ((lost at' e vs past).reach fm vs) ≠ Reply.gave (.ok rows) := by
    intro vs past rows
    unfold Site.reach lost
    split <;> simp
  have en := OutcomeProof.scoreM_failing (O := World fm (lost at' e) M E marks) (b := b) (k := k) ⟨error, error, .inl C.no_critic⟩ C.no_reply o { t with tick := t0 }
  have h : OutcomeProof.scoreM (World fm (lost at' e) M E marks) b q k cs o { t with tick := t0 } = .ok out t2 := h
  rw [h] at en
  obtain ⟨ls, rfl⟩ := en
  have kept := RankerOutcome.kept_answer (O := World fm (lost at' e) M E marks) (q := q) (RankerOutcome.scored_each L2) ls none
  have run : RankerOutcome.stage (World fm (lost at' e) M E marks) b q cs st t = .ok (.list ((List.zipWith Cand.keep cs
      (OutcomeProof.answer (World fm (lost at' e) M E marks) q cs o ls none)).map Cand.enc)) t2 := by
    rw [run]
    show OutcomeProof.M.bind _ _ _ = _
    unfold OutcomeProof.M.bind
    rw [h]; rfl
  generalize List.zipWith Cand.keep cs (OutcomeProof.answer (World fm (lost at' e) M E marks) q cs o ls none) = cs2 at kept run
  have mine := LocalValueProof.copied C.once (RankerOutcome.scored_each L) r.kept
  refine ⟨cs2, t2, run, kept.ids.trans mine.ids.symm, ?_, ?_⟩ <;>
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map]
    cases hc : cs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hc
      rw [List.getElem?_eq_none (by rw [kept.length]; exact hc), List.getElem?_eq_none (by rw [mine.length]; exact hc)]
    | some c =>
      obtain ⟨x, hx, -, A⟩ := kept.each i c hc
      obtain ⟨y, hy, -, B⟩ := mine.each i c hc
      obtain ⟨s, h1, h2⟩ := A.score
      obtain ⟨s', h3, h4⟩ := B.score
      rw [h1] at h3; cases h3
      rw [hx, hy]
      first
        | exact congrArg some (h2.trans h4.symm)
        | exact congrArg some (A.weighted.trans B.weighted.symm)
end

/-! ## 2. The release default -/

/-- An instance of the service with the published parameters. Its sort for the log ends. -/
def site (mode : String) (config : Bool) : Site Float where
  outside := { ReplyPathProof.Witness.outside mode with compute := ScoringInputs.computeFn (f64 pow) LocalValueProof.Witness.host }
  around := { permit := true, coin := false, user := none, user_alt := none, changed_at := 0, sorts := fun _ l => .ok l }
  server := ⟨none, false, config⟩

theorem client_of {at' : List (Val Float) → List (Event Float) → Site Float} {M : OutcomeProof.Outside Float} (calm : M.cold = LocalValueProof.Witness.outside.cold)
    (T : Typed M) (A : M.Answers) (marks : List (Val Float) → List (Event Float) → Nat → Marks) (f : Flags) (a : Ask Float)
    (ps : List (Post' Float × Extras Float × Bool × Quality)) (count : ∀ p ∈ ps, ∀ n, p.2.1.followers = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31)
    (once : (ps.map (·.1.tweet_id)).Nodup) :
    Client (f64 pow) at' M named marks (asking f a) f a (ps.map fun p => whole p.1 p.2.1 p.2.2.1 p.2.2.2) (ps.map fun p => (p.1, p.2.1))
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) (RankerOutcome.defaults LocalValueProof.Witness.outside) where
  setting := RequestPathProof.asking_set (O := wired (f64 pow) at' M) calm named marks f a _ (by
    intro c m n e
    simp only [List.map_map, List.mem_map] at m
    obtain ⟨p, hp, rfl⟩ := m
    exact count p hp n e)
  typed := T
  reads := RequestPathProof.asking_reads f a
  length := by simp
  holds i c p hc hp := by
    rw [List.getElem?_map] at hc hp
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [hx] at hp; cases hp
    exact RequestPathProof.whole_holds ..
  no_reply := by cases ps <;> rfl
  no_critic := by unfold OutcomeProof.wants RankerOutcome.defaults; simp
  answers := A
  once := by rw [List.map_map]; exact once

/-- **There is such a round for any posts with different ids**, any switches of the request, and any topics, labels and marks. -/
theorem copy_every_pool (topics : List (Val Float) → List (Event Float) → List (Option (Val Float))) (labels : List (Val Float) → List (Event Float) → List (Bool × Quality))
    (marks : List (Val Float) → List (Event Float) → Nat → Marks) (mode : String) (f : Flags) (a : Ask Float) (ps : List (Post' Float × Extras Float × Bool × Quality))
    (count : ∀ p ∈ ps, ∀ n, p.2.1.followers = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31) (once : (ps.map (·.1.tweet_id)).Nodup) (b : Built) (st : Val Float) (t : Past Float) :
    let at' := fun _ _ => site mode false
    let cs := ps.map fun p => whole p.1 p.2.1 p.2.2.1 p.2.2.2
    ∃ o R cs' t', Round (f64 pow) at' (answering topics labels) named marks (asking f a) f a cs (ps.map fun p => (p.1, p.2.1)) (RankerOutcome.defaults LocalValueProof.Witness.outside)
        b st t o R (copyOf cs o.scores) cs' t' ∧ cs'.map Cand.id = ps.map (·.1.tweet_id) ∧ cs'.map Cand.score = o.scores.map some := by
  intro at' cs
  have C := client_of (at' := at') (M := answering topics labels) rfl RequestPathProof.answering_typed RequestPathProof.answering_answers marks f a ps count once
  obtain ⟨o, R, cs', t', -, -, r, i, s, -⟩ := copy_round C (fun _ _ => ⟨rfl, rfl, rfl, rfl, _, rfl⟩) b st t (fun _ _ _ _ => ⟨_, rfl⟩)
  exact ⟨o, R, cs', t', r, i.trans (by rw [List.map_map]; rfl), s⟩

/-! ## 3. A config -/

/-- The pool: a repost with a cached weighted score of 3.5 and the id of its original beside its own, and an ordinary post of a followed author with 3.3. -/
def pool : List (Post' Float × Extras Float × Bool × Quality) := [
  ({ tweet_id := 2, author_id := 11, retweeted := some 1, weighted_score := some ((f64 pow).lit 35 1) }, {}, false, {}),
  ({ tweet_id := 3, author_id := 12, in_network := some true, weighted_score := some ((f64 pow).lit 33 1) }, {}, false, {})]
/-- A request with cached scores. -/
def cachedRequest : Ask Float := ⟨9, 1000, true, false, [], false, false, "RequestType::ForYou", none, [], none⟩
def poolItems : PoolOf Float := pool.map fun p => (p.1, none)
def poolCands : List (Cand Float) := pool.map fun p => whole p.1 p.2.1 p.2.2.1 p.2.2.2
def poolPosts : List (Post' Float × Extras Float) := pool.map fun p => (p.1, p.2.1)
def configured : List (Val Float) → List (Event Float) → Site Float := fun _ _ => site "weighted" true
abbrev plainMarks : List (Val Float) → List (Event Float) → Nat → Marks := fun _ _ _ => {}

/-- What the ranker makes of the pool. -/
def poolOut : ForYou.Scoring.Out Float := ReplyPathProof.Witness.out "weighted" poolItems

theorem pool_numbers : poolOut.scores = [2.625, (f64 pow).lit 33 1] ∧ poolOut.weighted = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] := by
  unfold poolOut; count
theorem pool_sent : (LocalValueProof.Witness.sentPool (floatLibm pow) (knobs (f64 pow) "weighted") poolItems).map (·.score) = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] := by
  decide +kernel
theorem pool_calm : ReplyPathProof.Witness.tame "weighted" poolItems = true := by count
theorem pool_client : Client (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking {} cachedRequest) {} cachedRequest poolCands poolPosts
    (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) (RankerOutcome.defaults LocalValueProof.Witness.outside) :=
  client_of rfl ⟨fun _ _ _ e => by cases e; exact ⟨[], rfl⟩, fun _ _ _ e => by cases e; exact fun _ m => nomatch m⟩ (by constructor <;> intro _ _ <;> exact ⟨_, rfl⟩)
    plainMarks {} cachedRequest pool (by decide) (by decide)

/-- What the request of such a run holds: the pool with the cached scores, no lift and no payload. -/
theorem pool_items {b : Built} {o : ColdProof.Outcome Float} {R : Message Float}
    (L : RankerOutcome.Local (World (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (asking {} cachedRequest) poolCands
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) o)
    (P : Posted (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking {} cachedRequest) {} cachedRequest poolCands poolPosts b o R) :
    itemsOf (paired poolPosts R) o = LocalValueProof.Witness.sentPool (floatLibm pow) (knobs (f64 pow) "weighted") poolItems := by
  obtain ⟨ts, ls, mk, an, -, s⟩ := P
  have hts : ts = [] := an.topics
  have hls : ls = [] := an.labels
  subst hts hls
  have e : o = _ := LocalValueProof.Witness.no_lift L (by decide)
  refine List.ext_getElem? fun i => ?_
  rw [LocalValueProof.items_at, LocalValueProof.Witness.sentPool, List.getElem?_map, RequestPathProof.paired_at]
  unfold poolPosts poolItems poolCands at *
  simp only [List.getElem?_map]
  cases h : pool[i]? with
  | none => rfl
  | some x =>
    obtain ⟨r, hr, A⟩ := s.each i (whole x.1 x.2.1 x.2.2.1 x.2.2.2) (x.1, x.2.1) (by rw [List.getElem?_map, h]; rfl) (by rw [List.getElem?_map, h]; rfl)
    have plain : x.2 = ({}, false, {}) := by
      have m := List.mem_of_getElem? h
      simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> rfl
    obtain ⟨y, z⟩ := x
    obtain rfl : z = _ := plain
    have w := LocalValueProof.weigh_text (f64_reads pow) (unit_float pow) (wired (f64 pow) configured LocalValueProof.Witness.outside)
      (RequestPathProof.asking_asks {} cachedRequest) (RequestPathProof.whole_holds y {} false {}).1
    have sc : o.scores[i]? = some (ForYou.Scoring.localWeighted (floatLibm pow) (LocalValueProof.homeS (knobs (f64 pow) "weighted")) false y) := by
      rw [e]; simp only [List.map_map, List.getElem?_map, h, Option.map_some, Function.comp]
      exact congrArg some w
    have l : OutcomeProof.liftOf o i = none := by rw [e]; rfl
    have pay : r.payload = none := by
      have t0 : r.sheet.topics = none := A.topics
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
      have sh : r.sheet = {} := sh
      unfold RequestPathProof.Row.payload
      rw [sh]; rfl
    simp only [Option.map_some, Option.bind_some, hr, sc, l, pay, Option.getD_some]

/-- **There and back with a config.** The cached scores 3.5 and 3.3 went out. The answer has 2.625 for the repost and 3.3 for the other post, and both reach the post
with the id of their row. So the order is turned, and it is not that of a failed call. The two weighted scores come back as they were. -/
theorem value_example (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' t', Round (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking {} cachedRequest) {} cachedRequest poolCands poolPosts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ o.scores = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] ∧ cs'.map Cand.id = [2, 3] ∧
      cs'.map Cand.score = [some 2.625, some ((f64 pow).lit 33 1)] ∧ cs'.map Cand.weighted = [some ((f64 pow).lit 35 1), some ((f64 pow).lit 33 1)] := by
  have out : ∀ o R, RankerOutcome.Local (World (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (asking {} cachedRequest) poolCands
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) o → Posted (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking {} cachedRequest) {} cachedRequest poolCands poolPosts b o R →
      rankerOut (floatLibm pow) (knobs (f64 pow) "weighted") (ctxS ((f64 pow).lit 75 2)) true (some fun _ => 0) (itemsOf (paired poolPosts R) o) = poolOut := by
    intro o R L P; rw [pool_items L P]; rfl
  obtain ⟨o, R, cs', t', L, D, r, P, i, s, w⟩ := value_round (f64_reads pow) (totals_float pow) (unit_float pow) pool_client (RequestPathProof.asking_asks {} cachedRequest)
    (sw := ReplyPathProof.Witness.switches (f64 pow)) (w := (f64 pow).lit 75 2) (x := true) (rules := fun _ => 0) (head := fun _ => [])
    (fun _ _ => { up := rfl, permit := rfl, config := rfl, no_dpp := rfl
                  host := ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, by decide, by decide⟩
                  table := ⟨_, ScoringInputs.publishedCtx (f64 pow), rfl, LocalValueProof.Witness.full _ _, ReplyPathProof.Witness.published _ _, LocalValueProof.Witness.context _ _, by
                    show RequestPathProof.plainContext _ = _
                    unfold RequestPathProof.plainContext ScoringInputs.publishedCtx ctxS ForYou.Scoring.classFactors
                    simp only [show Arith.le (ForYou.Scoring.zero : Float) ((f64 pow).neg ((f64 pow).lit 10 1)) = false from by decide +kernel, Bool.and_false, Bool.not_false, Bool.and_self, ite_true]⟩ })
    (by decide) (by decide) (by show (f64 pow).le ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true; decide +kernel) rfl rfl
    (fun y => Nat.lt_of_le_of_lt List.count_le_length (by decide)) b st t (by
      intro o R L _ P _ _
      refine ⟨⟨?_, ReplyPathProof.chain_dedup rfl rfl (.inr (.inl (by decide +kernel))) _⟩, _, rfl⟩
      rw [pool_items L P]
      exact sortable_float pow _ (by
        intro x hx
        have := List.all_eq_true.mp pool_calm x hx
        simpa using this))
  have e := out o R L r.sent
  have it := pool_items L r.sent
  refine ⟨o, R, _, cs', t', r, ?_, i.trans rfl, ?_, ?_⟩
  · refine Eq.trans (List.ext_getElem? fun n => ?_) pool_sent
    rw [← it, List.getElem?_map]
    cases h : (itemsOf (paired poolPosts R) o)[n]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at h
      have l1 := P.length
      have l2 := RankerOutcome.scored_each L
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some x => exact P.score n x h
  · rw [s]; simp only [e, pool_numbers.1]; rfl
  · rw [w]; simp only [e, pool_numbers.2]; rfl
end RoundTripProof
