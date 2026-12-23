import RequestPathProof.Score
import RequestPathProof.Context
import LocalValue
import RankerOutcome

/-! The request that leaves `score`, and the rows of `LocalValue.lean`. -/
namespace RequestPathProof
open Bridge (Val FloatModel assoc optV)
open ForYou.Scoring (Arith Post' Payload)
open OutcomeProof (Outside Built Knobs Event Label Past scoreM liftOf scoreFn)
open LocalValueProof (Holds Item Pool itemsOf homeS)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable {α : Type} [Arith α] {fm : FloatModel α} {E : Elsewhere α} {f : Flags} {a : Ask α} {q : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)}
  {ps : List (Post' α × Extras α)} {o : ColdProof.Outcome α} {ts : List (Option (Val α))} {ls : List (Label α)} {mk : Nat → Marks} {R : Request α}

/-- The posts of the pool, each with the payload that was sent for it. -/
def paired (ps : List (Post' α × Extras α)) (R : Request α) : List (Post' α × Option (Payload α)) := (ps.map (·.1)).zip (R.rows.map Row.payload)

theorem paired_at (i : Nat) : (paired ps R)[i]? = ps[i]?.bind fun p => R.rows[i]?.map fun r => (p.1, r.payload) := by
  simp only [paired, List.zip, List.getElem?_zipWith, List.getElem?_map]
  cases ps[i]? <;> cases R.rows[i]? <;> rfl

theorem Sent.paired_length (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) : (paired ps R).length = cs.length := by
  simp [paired, s.length, len]

/-- **The rows in the request are the rows of the pool**, for the same posts, scores and lifts that the local side has. -/
theorem Sent.rows (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (scored : o.scores.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) (K : LocalValueProof.Knobs α) (mode : f.mode = K.mode) :
    R.req.candidates.map (·.2) = LocalValueProof.rows K (itemsOf (paired ps R) o) := by
  have e : R.req.candidates.map (·.2) = R.rows.map Row.rank := by simp only [Request.req, List.map_map]; rfl
  rw [e]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, LocalValueProof.rows, List.getElem?_map, LocalValueProof.items_at, paired_at]
  by_cases lt : i < cs.length
  · have c := List.getElem?_eq_getElem lt
    have p := List.getElem?_eq_getElem (l := ps) (i := i) (by omega)
    have x := List.getElem?_eq_getElem (l := o.scores) (i := i) (by omega)
    obtain ⟨r, hr, A⟩ := s.each i _ _ c p
    have w := (hold i _ _ c p).1.cached
    rw [hr, p, x]
    have m : (shapeOf f a).omitCached = (homeS K).multiplicative := by
      show decide (f.mode = "multiplicative") = _
      rw [mode]; rfl
    simp only [Option.map_some, Option.bind_some, Option.getD_some, Row.rank, Item.row, LocalValueProof.sent, ForYou.Scoring.toRank,
      A.post, A.score, A.lift, A.weighted, x, m, w]
  · have h1 : R.rows[i]? = none := by rw [List.getElem?_eq_none_iff, s.length]; omega
    have h2 : ps[i]? = none := by rw [List.getElem?_eq_none_iff]; omega
    rw [h1, h2]; rfl

/-- And they are a pool for the local side. -/
theorem Sent.pool (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (scored : o.scores.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) : Pool cs o (itemsOf (paired ps R) o) := by
  refine LocalValueProof.pool_of (s.paired_length len) scored fun i c p hc hp => ?_
  rw [paired_at] at hp
  obtain ⟨p', a', b'⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp b'
  exact (hold i c p' hc a').1

/-- Both read the mode from one parameter. -/
theorem same_mode (Q : Reads' q f a) {K : LocalValueProof.Knobs α} {n : Option Int} (A : LocalValueProof.Asks q K n) : f.mode = K.mode := by
  have := Q.flags.mode.symm.trans A.shared.mode
  simpa using this

/-! ## What the rows say about the candidates -/

/-- Row `i` has the id of candidate `i` itself, and beside it the post that it reposts. -/
theorem Sent.ids (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length)
    (hold : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2) {i : Nat} {c : OutcomeProof.Cand α} (hc : cs[i]? = some c) :
    ∃ r, R.rows[i]? = some r ∧ r.post.tweet_id = c.id ∧ r.post.retweeted = c.post.retweeted_tweet_id := by
  have p := List.getElem?_eq_getElem (l := ps) (i := i) (by rw [len]; exact (List.getElem?_eq_some_iff.mp hc).1)
  obtain ⟨r, hr, A⟩ := s.each i _ _ hc p
  have H := (hold i _ _ hc p).1
  exact ⟨r, hr, by rw [A.post, H.id], by rw [A.post, H.repost]⟩

/-- Candidates without a weighted score give rows without one, in every mode. -/
theorem Sent.unscored (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) (none' : ∀ c ∈ cs, c.weighted = none) : ∀ r ∈ R.rows, r.weighted = none := by
  intro r m
  obtain ⟨i, hi⟩ := List.getElem?_of_mem m
  have lt : i < cs.length := by rw [← s.length]; exact (List.getElem?_eq_some_iff.mp hi).1
  have c := List.getElem?_eq_getElem lt
  obtain ⟨r', hr, A⟩ := s.each i _ _ c (List.getElem?_eq_getElem (l := ps) (i := i) (by omega))
  cases hr.symm.trans hi
  rw [A.weighted, none' _ (List.mem_of_getElem? c)]; split <;> rfl

theorem Sent.authors (s : Sent E f a q cs ps o ts ls mk R) (len : ps.length = cs.length) :
    (itemsOf (paired ps R) o).map (·.post.author_id) = ps.map (·.1.author_id) := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map, LocalValueProof.items_at, paired_at]
  by_cases lt : i < cs.length
  · rw [List.getElem?_eq_getElem (l := ps) (i := i) (by omega), List.getElem?_eq_getElem (l := R.rows) (i := i) (by rw [s.length]; exact lt)]; rfl
  · rw [List.getElem?_eq_none_iff.mpr (by omega : ps.length ≤ i)]; rfl

theorem lifts_small {xs : List (Post' α × Option (Payload α))} (h : ∀ l, o.lift = some l → l.2 < 2 ^ 32) :
    ∀ i ∈ itemsOf xs o, ∀ k, i.lift = some k → k < 2 ^ 32 := by
  intro i m k e
  obtain ⟨n, hn⟩ := List.getElem?_of_mem m
  rw [LocalValueProof.items_at] at hn
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp hn
  simp only [liftOf] at e
  obtain ⟨l, hl, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · cases e; exact h l hl
  · cases e

/-- **With an attached reply neither the ranker nor Phoenix is called.** -/
theorem attached_calm {O : Outside α} {b : Built} {k : Knobs α} {rows : List (OutcomeProof.Row α)} (att : cs.head?.bind (·.attached) = some rows) (h : Past α) :
    ∃ out h' l, scoreM O b q k cs o h = .ok out h' ∧ h'.calls = h.calls ++ l ∧ ∀ e ∈ l, Calm e := by
  obtain ⟨h', e, -, c⟩ := OutcomeProof.attached_run (O := O) (b := b) (q := q) (k := k) att o h
  rcases c with c | ⟨n, c⟩
  · refine ⟨_, h', [⟨"record_ranker_vm_rank", _⟩], e, c, fun e m => ?_⟩
    cases List.mem_singleton.mp m; exact ⟨show "record_ranker_vm_rank" ≠ _ by decide, show "record_ranker_vm_rank" ≠ _ by decide⟩
  · refine ⟨_, h', [⟨"record_ranker_vm_rank", _⟩, ⟨"record_fallback", _⟩], e, by rw [c]; simp [Past.note, Past.and]; exact ⟨rfl, rfl⟩, fun e m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨show "record_ranker_vm_rank" ≠ _ by decide, show "record_ranker_vm_rank" ≠ _ by decide⟩
    · cases List.mem_singleton.mp m; exact ⟨show "record_fallback" ≠ _ by decide, show "record_fallback" ≠ _ by decide⟩

/-! ## The parsed function -/

theorem ended_map {β γ : Type} (g : β → γ) (m : OutcomeProof.M α β) (h : Past α) : ended ((g <$> m) h) = ended (m h) := by
  show ended (OutcomeProof.M.bind m (fun x => OutcomeProof.M.pure (g x)) h) = _
  unfold OutcomeProof.M.bind OutcomeProof.M.pure
  cases m h <;> rfl

/-- A run that returned without an attached reply has called the ranker or Phoenix. -/
theorem someone_asked {O : Outside α} {b : Built} {k : Knobs α} (att : cs.head?.bind (·.attached) = none) {h h' : Past α} {out : List (OutcomeProof.Cand α)}
    {l : List (Event α)} (x : scoreM O b q k cs o h = .ok out h') (c : h'.calls = h.calls ++ l) : ∃ e ∈ l, e.name = "rank" ∨ e.name = "predict" := by
  obtain ⟨_, r, -, told⟩ := OutcomeProof.scoreM_told x
  rw [att] at told
  simp only at told
  have key : ∀ (y m : List (Event α)) (e : Event α), h.calls <+: y → h.calls ++ l = y ++ e :: m → e ∈ l := by
    rintro _ m e ⟨z, rfl⟩ w
    rw [List.append_assoc] at w
    rw [List.append_cancel_left w]; simp
  rw [c] at told
  generalize hz : h.calls ++ l = z at told
  cases told with
  | critic p => exact ⟨_, key _ _ _ p hz, .inr rfl⟩
  | _ p => exact ⟨_, key _ _ _ p hz, .inl rfl⟩

end RequestPathProof
