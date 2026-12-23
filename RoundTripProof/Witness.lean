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

/-- If each post finds a row that holds what the post already has, the merge changes nothing. -/
theorem merge_same {rows : List (Row α)} : ∀ (l : List (Nat × Cand α)) (seen : List Nat), (l.map (·.1)).Nodup → (∀ x ∈ l, x.1 ∉ seen) →
    (∀ x ∈ l, ∃ r, lastRow rows x.1 = some r ∧ x.2.take r = x.2) → (merge rows seen l).1 = l.map (·.2)
  | [], _, _, _, _ => rfl
  | (id, c) :: l, seen, nd, new, has => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have h := merge_same l (id :: seen) nd.2 (fun x m => by
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => nd.1 (e ▸ List.mem_map_of_mem m), new x (List.mem_cons_of_mem _ m)⟩) fun x m => has x (List.mem_cons_of_mem _ m)
    obtain ⟨r, hr, same⟩ := has (id, c) List.mem_cons_self
    have same : c.take r = c := same
    simp only [merge, new (id, c) List.mem_cons_self, ite_false, hr, h, same, List.map_cons]

theorem labelled_heads (O : OutcomeProof.Outside α) : ∀ (out : List (Cand α)) (ls : List (Label α)), (∀ x ∈ out, x.heads = []) → ∀ y ∈ labelled O out ls, y.heads = []
  | [], ls, _, y, m => by cases ls <;> exact nomatch (show y ∈ ([] : List (Cand α)) from m)
  | c :: out, [], h, y, m => h y m
  | c :: out, l :: ls, h, y, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact h c List.mem_cons_self
    · exact labelled_heads O out ls (fun x n => h x (List.mem_cons_of_mem _ n)) y m

/-- A row with the score that a post has, and nothing else, changes nothing in a post without heads. -/
theorem take_same {i : Nat} {s : α} (c : Cand α) (sc : c.score = some s) (hd : c.heads = []) : c.take ⟨i, s, none, []⟩ = c := by
  cases c
  simp only at sc hd
  subst sc hd
  rfl

/-- **Merging the copied scores changes no field**, if a new post has no heads, as in Rust. -/
theorem copy_changes_nothing (O : OutcomeProof.Outside α) (empty : O.blank.heads = []) (once : (cs.map Cand.id).Nodup) {o : ColdProof.Outcome α} (len : o.scores.length = cs.length)
    (ls : List (Label α)) : OutcomeProof.answer O q cs o ls (some (copyOf cs o.scores)) = OutcomeProof.answer O q cs o ls none := by
  have n : (labelled O (locals O q cs o) ls).length = cs.length := by simp [labelled_length, locals]
  have ids : ((cs.map Cand.id).zip (labelled O (locals O q cs o) ls)).map (·.1) = cs.map Cand.id := List.map_fst_zip (by simp [n])
  show (merge (copyOf cs o.scores) [] ((cs.map Cand.id).zip (labelled O (locals O q cs o) ls))).1 = labelled O (locals O q cs o) ls
  refine (merge_same _ [] (by rw [ids]; exact once) (fun _ _ m => nomatch m) fun x m => ?_).trans (List.map_snd_zip (by simp [n]))
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
  rw [List.getElem?_map] at h1
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h1
  have here : (locals O q cs o)[i]? = some (localOne O q cs o i c) := by
    unfold locals; rw [List.getElem?_mapIdx]; exact congrArg (Option.map fun c => localOne O q cs o i c) hc
  obtain ⟨y, hy, sc, -⟩ := labelled_get O _ ls i here
  rw [h2] at hy; cases hy
  obtain ⟨s, hs, row⟩ := LocalValueProof.last_of once (fun c s => ⟨c.id, s, none, []⟩) (fun _ _ => rfl) o.scores len hc
  have row : lastRow (copyOf cs o.scores) c.id = some ⟨c.id, s, none, []⟩ := by
    have row : (if c.id ∈ (cs.take i).map Cand.id then none else lastRow (copyOf cs o.scores) c.id) = some (⟨c.id, s, none, []⟩ : Row α) := row
    by_cases dup : c.id ∈ (cs.take i).map Cand.id
    · rw [ite_eq_left dup] at row; cases row
    · rwa [ite_eq_right dup] at row
  have hd : x.2.heads = [] := labelled_heads O _ ls (by
    intro z hz
    unfold locals at hz
    obtain ⟨j, lj, rfl⟩ := List.mem_mapIdx.mp hz
    exact empty) _ (List.mem_of_getElem? h2)
  exact ⟨⟨c.id, s, none, []⟩, by rw [← e]; exact row, take_same x.2 (sc.trans hs) hd⟩

/-- Labels use nothing of the outside but `union`. -/
theorem labelled_same {O O' : OutcomeProof.Outside α} (u : O.union = O'.union) (out : List (Cand α)) (ls : List (Label α)) : labelled O out ls = labelled O' out ls := by
  have same : Cand.label O = Cand.label O' := by
    funext c l
    unfold Cand.label
    rw [u]
  rw [labelled_eq, labelled_eq, same]

/-- The local scores use nothing of the outside but the empty post and the value model. -/
theorem locals_same {O O' : OutcomeProof.Outside α} (blank : O.blank = O'.blank) (mode : O.multiplicative = O'.multiplicative) (value : O.value = O'.value) (o : ColdProof.Outcome α) :
    locals O q cs o = locals O' q cs o := by
  unfold locals localOne weigh
  rw [blank, mode, value]

/-- **Without rows the routes to the ranker do not matter**: two outsides that agree on the four functions below give the same posts. -/
theorem answer_same {O O' : OutcomeProof.Outside α} (blank : O.blank = O'.blank) (mode : O.multiplicative = O'.multiplicative) (value : O.value = O'.value) (union : O.union = O'.union)
    (o : ColdProof.Outcome α) (ls : List (Label α)) : OutcomeProof.answer O q cs o ls none = OutcomeProof.answer O' q cs o ls none := by
  show labelled O (locals O q cs o) ls = labelled O' (locals O' q cs o) ls
  rw [locals_same blank mode value, labelled_same union]

/-- **The posts are those of a failed call, in every field.** After the round with copied scores, and after errors on both routes from the same past, the stage returns the same list.
The failed run records the fallback at its end. -/
theorem copy_is_failure (C : Client fm at' M E marks q f a cs ps p k) (empty : M.blank.heads = []) {b : Built} {st : Val α} {t : Past α} {o : ColdProof.Outcome α} {R : Message α}
    {cs' : List (Cand α)} {t' : Past α} (L : RankerOutcome.Local (World fm at' M E marks) q cs p o)
    (r : Round fm at' M E marks q f a cs ps k b st t o R (copyOf cs o.scores) cs' t') (e : Val α) :
    ∃ (l : List (Event α)) (t2 : Past α), RankerOutcome.stage (World fm (lost at' e) M E marks) b q cs st t = .ok (.list (cs'.map Cand.enc)) t2 ∧
      t2.calls = t.calls ++ l ++ [⟨"record_fallback", [.str "rpc_error", Bridge.usz cs.length]⟩] := by
  obtain ⟨ls, ⟨t0, v, h0, first, j⟩, rfl⟩ := r.whole
  have S : RankerOutcome.Setting (World fm (lost at' e) M E marks) q cs p k := ⟨C.setting.laws, C.setting.cold, C.setting.knobs, C.setting.counts⟩
  have L2 : RankerOutcome.Local (World fm (lost at' e) M E marks) q cs p o := L
  have run := LocalValueProof.stage_at (World fm (lost at' e) M E marks) b q cs S st t L2 first
  have T : Typed (withText fm (wired fm (lost at' e) M)) := ⟨C.typed.topics, C.typed.labels⟩
  have A := wired_answers (fm := fm) (at' := lost at' e) C.answers
  have A : (withText fm (wired fm (lost at' e) M)).Answers := ⟨A.topics, A.labels, A.build, A.recent, A.gate, A.xds, A.dns, A.phoenix⟩
  obtain ⟨out, t2, h⟩ := RequestPathProof.request_returns (fm := fm) (E := E) (marks := marks) (o := o) T C.reads C.length C.holds C.no_reply A b k { t with tick := t0 }
  have h : OutcomeProof.scoreM (World fm (lost at' e) M E marks) b q k cs o { t with tick := t0 } = .ok out t2 := h
  obtain ⟨an, h1, ls2, l, ⟨v2, h2, j2⟩, c, -, told, tail⟩ := parted (O := World fm (lost at' e) M E marks) C.no_reply h
  -- the labels were asked for before the ranker, so they are the same
  have j2 : joined (topicsM (World fm at' M E marks) b q cs (ColdProof.flts (cs.map (weigh (World fm at' M E marks) q))))
      (labelsM (World fm at' M E marks) b q cs (ColdProof.flts (cs.map (weigh (World fm at' M E marks) q)))) { t with tick := t0 } = .ok (v2, ls2) h2 := j2
  rw [j] at j2
  obtain rfl : ls = ls2 := by injection j2 with j2; injection j2
  have error : ∀ vs past rows, Reply.gave ((lost at' e vs past).reach fm vs) ≠ Reply.gave (.ok rows) := by
    intro vs past rows
    unfold Site.reach lost
    split <;> simp
  cases an with
  | ok rs =>
    have told : Heard (World fm (lost at' e) M E marks) q k t.calls (some rs) h1.calls := told
    generalize h1.calls = z at told
    cases told with
    | dns _ _ y => exact (error _ _ _ y).elim
    | xds _ _ y => exact (error _ _ _ y).elim
    | critic _ _ w => rw [show wants (World fm (lost at' e) M E marks) q k = false from C.no_critic] at w; cases w
  | error er =>
    obtain ⟨_, h3, m, tail⟩ := bind_ok (m := metric "record_fallback" [.str "rpc_error", OutcomeProof.usz cs.length])
      (f := fun _ => pure (labelled (World fm (lost at' e) M E marks) (locals (World fm (lost at' e) M E marks) q cs o) ls)) tail
    obtain ⟨-, rfl⟩ := call_ok m
    cases tail
    refine ⟨l, { h1 with calls := h1.calls ++ [⟨"record_fallback", [.str "rpc_error", OutcomeProof.usz cs.length]⟩] }, ?_,
      congrArg (fun x => x ++ [(⟨"record_fallback", [.str "rpc_error", OutcomeProof.usz cs.length]⟩ : Event α)]) c⟩
    rw [run]
    show OutcomeProof.M.bind _ _ _ = _
    unfold OutcomeProof.M.bind
    rw [h, copy_changes_nothing (World fm at' M E marks) empty C.once (RankerOutcome.scored_each L) ls,
      answer_same (O := World fm at' M E marks) (O' := World fm (lost at' e) M E marks) rfl rfl rfl rfl]
    rfl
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
  obtain ⟨o, R, cs', t', -, -, r, i, s, -⟩ := copy_round C ⟨fun _ _ => rfl, .inr fun _ _ => rfl⟩ (fun _ _ _ => ⟨rfl, rfl, rfl, _, rfl⟩) b st t (fun _ _ _ _ _ => ⟨_, rfl⟩)
  exact ⟨o, R, cs', t', r, i.trans (by rw [List.map_map]; rfl), s⟩

/-! ## 3. A config -/

/-- The pool: an ordinary post from out of network with a cached weighted score of 3.5, and an ordinary post of a followed author with 3.3. -/
def pool : List (Post' Float × Extras Float × Bool × Quality) := [
  ({ tweet_id := 1, author_id := 11, in_network := some false, weighted_score := some ((f64 pow).lit 35 1) }, {}, false, {}),
  ({ tweet_id := 2, author_id := 12, in_network := some true, weighted_score := some ((f64 pow).lit 33 1) }, {}, false, {})]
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

/-- **There and back with a config.** The cached scores 3.5 and 3.3 went out. The answer has 2.625 for the post from out of network and 3.3 for the other post, and both reach the post
with the id of their row. So the order is turned, and it is not that of a failed call. The two weighted scores come back as they were. -/
theorem value_example (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' t', Round (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking {} cachedRequest) {} cachedRequest poolCands poolPosts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ o.scores = [(f64 pow).lit 35 1, (f64 pow).lit 33 1] ∧ cs'.map Cand.id = [1, 2] ∧
      cs'.map Cand.score = [some 2.625, some ((f64 pow).lit 33 1)] ∧ cs'.map Cand.weighted = [some ((f64 pow).lit 35 1), some ((f64 pow).lit 33 1)] := by
  have out : ∀ o R, RankerOutcome.Local (World (f64 pow) configured LocalValueProof.Witness.outside named plainMarks) (asking {} cachedRequest) poolCands
      (ColdStartSelection.published LocalValueProof.Witness.outside.cold.fm) o → Posted (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking {} cachedRequest) {} cachedRequest poolCands poolPosts b o R →
      rankerOut (floatLibm pow) (knobs (f64 pow) "weighted") (ctxS ((f64 pow).lit 75 2)) true (some fun _ => 0) (itemsOf (paired poolPosts R) o) = poolOut := by
    intro o R L P; rw [pool_items L P]; rfl
  obtain ⟨o, R, cs', t', L, D, r, P, i, s, w⟩ := value_round (f64_reads pow) (totals_float pow) (unit_float pow) pool_client ⟨fun _ _ => rfl, .inr fun _ _ => rfl⟩ (RequestPathProof.asking_asks {} cachedRequest)
    (sw := ReplyPathProof.Witness.switches (f64 pow)) (w := (f64 pow).lit 75 2) (x := true) (rules := fun _ => 0) (head := fun _ => [])
    (fun _ _ _ => { permit := rfl, config := rfl, no_dpp := rfl
                    host := ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, by decide, by decide⟩
                    table := ⟨_, ScoringInputs.publishedCtx (f64 pow), rfl, LocalValueProof.Witness.full _ _, ReplyPathProof.Witness.published _ _, LocalValueProof.Witness.context _ _, by
                      show RequestPathProof.plainContext _ = _
                      unfold RequestPathProof.plainContext ScoringInputs.publishedCtx ctxS ForYou.Scoring.classFactors
                      simp only [show Arith.le (ForYou.Scoring.zero : Float) ((f64 pow).neg ((f64 pow).lit 10 1)) = false from by decide +kernel, Bool.and_false, Bool.not_false, Bool.and_self, ite_true]⟩ })
    (by decide) (by decide) (by show (f64 pow).le ((f64 pow).lit 0 1) ((f64 pow).lit 0 1) = true; decide +kernel) rfl rfl
    (fun y => Nat.lt_of_le_of_lt List.count_le_length (by decide)) b st t (by
      intro o R L _ P _ _ _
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
