import ColdStartTraceProof.Walk

/-!
The parsed cold start with an alarm on its clock.

`alarm bell clock` answers as `clock` does, but it panics if it is called at a tick and for a post ID for which `bell` rings. The
parsed text stays the same. Only the function that is linked under the name `duration_since_creation_opt` changes. So a panic shows
that the parsed code made that call, and `apply_to` says exactly when it happens. With a bell that never rings it is the run of
`ColdProof/Model.lean`, and then `apply_to` gives the age that each post got.

The steps are those of `ColdStartClosureProof/Run.lean`. New is that they keep the tick of each reading.
-/
namespace ColdStartTraceProof
open ColdProof
open ColdStartClosureProof (asks asks_first asks_second carry thompson_up)
open Bridge (Val)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
variable {F : Type} (W : World F)

/-- Whether `bell` rings for a call of the clock with these arguments at tick `t`. -/
def called (bell : Nat → Nat → Bool) : List (Val F) → Nat → Bool
  | [.int .u64 id], t => bell t id.toNat
  | _, _ => false

/-- The clock, but it panics where the bell rings. -/
def alarm (bell : Nat → Nat → Bool) (clock : Fn F) : Fn F := fun vs t => if called bell vs t then .panic else clock vs t

/-- A bell that never rings changes nothing. -/
theorem silent (clock : Fn F) : alarm (fun _ _ => false) clock = clock := by
  funext vs t
  have c : called (fun _ _ => false) vs t = false := by
    unfold called
    split <;> rfl
  have n : ¬ called (fun _ _ => false) vs t = true := fun e => by rw [c] at e; cases e
  show (if called (fun _ _ => false) vs t = true then Ans.panic else clock vs t) = clock vs t
  exact ite_eq_right n

theorem alarm_rings {bell : Nat → Nat → Bool} {id t : Nat} (r : bell t id = true) :
    alarm bell (ageFn W) [.int .u64 (id : Int)] t = .panic := by
  have c : called (F := F) bell [.int .u64 (id : Int)] t = true := r
  show (if called (F := F) bell [.int .u64 (id : Int)] t = true then Ans.panic else ageFn W [.int .u64 (id : Int)] t) = Ans.panic
  exact ite_eq_left c

theorem alarm_quiet {bell : Nat → Nat → Bool} {id t : Nat} (r : bell t id = false) :
    alarm bell (ageFn W) [.int .u64 (id : Int)] t = .ok (optV (fun n => .int .u128 (n : Nat)) (W.age t id)) (t + 1) := by
  have c : called (F := F) bell [.int .u64 (id : Int)] t = false := r
  have n : ¬ called (F := F) bell [.int .u64 (id : Int)] t = true := fun e => by rw [c] at e; cases e
  show (if called (F := F) bell [.int .u64 (id : Int)] t = true then Ans.panic else ageFn W [.int .u64 (id : Int)] t) = _
  exact ite_eq_right n

/-! ## The parsed functions with another clock -/

/-- `ColdProof.applyFn` with `clock` as `duration_since_creation_opt`. -/
def applyWith (clock : Fn F) : Fn F := callFn (link W [("positions_among_nonzero", positionsFn W),
  ("cold_start_base_eligible", baseFn W), ("cold_start_corpus_eligible", corpusEligibleFn W),
  ("duration_since_creation_opt", clock), ("readable_by_viewer", readableFn W),
  ("pick_thompson", thompsonFn W), ("pick_by_score", pickFn W), ("rand::rng", rngFn),
  ("record_cold_started_posts", metric 2)]) Src.applyColdStart
/-- `ColdProof.decideFn` with that. -/
def decideWith (clock : Fn F) : Fn F := callFn (link W [("ColdStartParams::read", readFn W), ("record_tracked_ids", metric 2),
  ("author_corpus", corpusFn W), ("ColdStartOutcome::unchanged", unchangedFn W),
  ("cold_start_target", targetFn W), ("apply_cold_start", applyWith W clock)]) Src.decide
/-- **The parsed `apply_with_decisions`**, `ColdProof.coldStartFn`, with `clock` as `duration_since_creation_opt`. -/
def coldStartWith (clock : Fn F) : Fn F := callFn { link W [("ColdStartOutcome::unchanged", unchangedFn W),
  ("record_cold_start_slot", metric 2)] with meths := [("is_topic_request", topicFn W), ("decide", decideWith W clock)] }
  Src.applyWithDecisions

/-- With the clock of the model it is the function of the model. -/
theorem coldStartWith_age : coldStartWith W (ageFn W) = coldStartFn W := rfl

/-! ## `apply_cold_start` -/

/-- The parsed `apply_cold_start` from tick `t`, for any property `Q` of its result. -/
theorem apply_to (h : Laws W) (bell : Nat → Nat → Bool) (p : Switches F) (langs : Option (List String)) (cs : List (Post F))
    (xs : List F) (ks : List Corpus) (target : F) (hc : cs.length = xs.length) (hf : Counts cs)
    (hk : ∀ (i : Nat) c, cs[i]? = some c → ∃ k, ks[i]? = some k ∧ armTakes (arm p) k = rightArm W p c) (t : Nat)
    (Q : Ans F → Prop) (rang : rings W p bell cs t = true → Q .panic)
    (hQ : rings W p bell cs t = false → ∀ (draw : Nat → F) (t' : Nat), t + cs.countP (asks W p) ≤ t' →
      Draws W p cs (eligible W p langs cs xs (own W p cs t)) draw →
      Q (.ok (match pick W p xs draw (eligible W p langs cs xs (own W p cs t)) with
          | none => .tup [flts xs, .none]
          | some i => .tup [flts (xs.set i (W.fm.max (nth W xs i) target)), .some (usz i)]) t')) :
    Q (applyWith W (alarm bell (ageFn W)) [knobs p langs, .list (cs.map Post.enc), flts xs, .list (ks.map Corpus.enc), .flt target] t) := by
  have ps := positions_run W h.total xs t
  simp only [applyWith, cold, Src.applyColdStart]
  simp [cold, ps, knobs, enum_posts]
  generalize hm : filterF _ (cs.zipIdx.map _) _ _ = m
  have walked := walk_eq W hm p bell (fun x a => gates W p langs xs x.1 x.2 a) (by
      rintro ⟨c, i⟩ hi t
      have hi : cs[i]? = some c := by simpa [List.mem_zipIdx_iff_getElem?] using hi
      obtain ⟨k, hk1, hk2⟩ := hk i c hi
      have lt : i < xs.length := by rw [← hc]; exact (List.getElem?_eq_some_iff.mp hi).1
      have b := base_run W p c t (hf c (List.mem_of_getElem? hi))
      have r := takes_run W (arm p) k t
      rw [hk2] at r
      simp only [Step, gates, ← position_gate W h]
      cases B : (original c && smallAuthor p c)
      · refine Or.inl ⟨asks_first W B, ?_⟩
        simp [enclose, cold, b, B]
      cases K : rightArm W p c
      · refine Or.inl ⟨asks_second W K, ?_⟩
        simp [enclose, cold, b, B, r, K, hk1]
      have ha : asks W p c = true := by
        have both := congr (congrArg and B) K
        exact both
      cases R : bell t c.tweet_id with
      | true =>
        have now := alarm_rings W R
        refine Or.inr (Or.inr ⟨ha, rfl, ?_⟩)
        simp [enclose, cold, b, B, r, K, hk1, now]
      | false =>
        have now := alarm_quiet W R
        -- The one reading of the clock for this post.
        refine Or.inr (Or.inl ⟨ha, rfl, ?_⟩)
        simp [enclose, cold, b, B, r, K, hk1, now]
        have cu : W.toUsize (W.fm.mul p.ratio (W.fm.ofInt (order W xs).length)) = cutoff W p xs := rfl
        rw [cu]
        cases A : W.age t c.tweet_id with
        | none => simp [cold, fresh]
        | some n =>
          rw [show fresh p (some n) = decide (n ≤ p.maxAgeSecs * 1000000000) from rfl]
          by_cases N : n ≤ p.maxAgeSecs * 1000000000
          · have N' : (n : Int) ≤ (p.maxAgeSecs : Int) * 1000000000 := by omega
            by_cases L : position W xs i < cutoff W p xs
            · cases V : c.view_count_on_home with
              | none => simp [enclose, cold, N, N', L, lt, V, unseen]
              | some v =>
                by_cases U : v < p.impressions
                · cases Z : viewerLanguages langs with
                  | none => simp [enclose, cold, N, N', L, lt, V, unseen, U, readable, Z]
                  | some ls =>
                    have q := readable_run W ls c (t + 1)
                    simp [enclose, cold, N, N', L, lt, V, unseen, U, readable, Z, q]
                · simp [enclose, cold, N, N', L, lt, V, unseen, U]
            · simp [enclose, cold, N, N', L, lt]
          · have N' : ¬ (n : Int) ≤ (p.maxAgeSecs : Int) * 1000000000 := by omega
            simp [enclose, cold, N, N'])
  clear hm
  rcases walked with ⟨R, w⟩ | ⟨R, ages, t1, et, ha, w⟩
  · subst w
    simp [cold]
    exact rang R
  subst w
  have ea : eligible W p langs cs xs ages = eligible W p langs cs xs (own W p cs t) :=
    eligible_congr W fun i c hi => by rw [ha i c hi, own_at W hi]
  replace hQ := hQ R
  rw [← ea] at hQ
  clear ea
  have en := eligible_nodup W p langs cs xs ages
  have el : ∀ i ∈ eligible W p langs cs xs ages, i < xs.length := fun i hi => by
    obtain ⟨c, x, _⟩ := (eligible_mem W).mp hi
    rw [← hc]; exact (List.getElem?_eq_some_iff.mp x).1
  have dr : ∃ draw, Draws W p cs (eligible W p langs cs xs ages) draw :=
    ⟨fun i => match cs[i]? with | some c => reward W p c 0 | none => zero W, fun i hi => by
      obtain ⟨c, x, _⟩ := (eligible_mem W).mp hi
      exact ⟨c, 0, x, by simp [x]⟩⟩
  have em : ((cs.zipIdx.filter fun x => gates W p langs xs x.1 x.2 (ages x.2)).map fun x => usz (F := F) x.2) =
      (eligible W p langs cs xs ages).map usz := by simp [eligible, List.map_map]
  simp [cold]
  rw [map_pure _ _ (fun x => usz (F := F) x.2) _ _ _ (by intro i _; simp [enclose, cold]), em]
  generalize eligible W p langs cs xs ages = E at *
  obtain ⟨draw, t2, up2, hd, hr⟩ : ∃ draw t2, t1 ≤ t2 ∧ Draws W p cs E draw ∧ (if p.thompson then
      thompsonFn W [.list (E.map usz), .list (cs.map Post.enc), flts xs, .flt p.alpha0, .flt p.beta0, .flt p.scale,
        usz p.topK, rngV] t1 else pickFn W [.list (E.map usz), flts xs] t1) = .ok (optV usz (pick W p xs draw E)) t2 := by
    cases hp : p.thompson with
    | true =>
      obtain ⟨draw, t2, up, a, b⟩ := thompson_up W h.total p cs xs E en el hc hp t1
      exact ⟨draw, t2, up, a, by simpa using b⟩
    | false =>
      obtain ⟨draw, a⟩ := dr
      exact ⟨draw, t1, Nat.le_refl t1, a, by simpa [pick, hp] using pick_run W xs E el t1⟩
  refine carry (Q := Q) (hQ draw t2 (by rw [← et]; exact up2) hd) ?_
  have pm := fun i => pick_mem W h (p := p) (xs := xs) (draw := draw) (e := E) (i := i)
  have fl : flts xs = .list (xs.map Val.flt) := rfl
  cases hp : p.thompson <;> cases hq : pick W p xs draw E <;> simp [hp, hq, cold, fl] at hr <;>
    simp [cold, hr, fl]
  all_goals
    next i =>
    have lt := el i (pm i hq)
    cases arm p <;> simp [cold, lt, nth, List.map_set, flts]

/-- If the bell rings at a reading, the call panics. -/
theorem apply_rings (h : Laws W) {bell : Nat → Nat → Bool} (p : Switches F) (langs : Option (List String)) (cs : List (Post F))
    (xs : List F) (ks : List Corpus) (target : F) (hc : cs.length = xs.length) (hf : Counts cs)
    (hk : ∀ (i : Nat) c, cs[i]? = some c → ∃ k, ks[i]? = some k ∧ armTakes (arm p) k = rightArm W p c) (t : Nat)
    (R : rings W p bell cs t = true) :
    applyWith W (alarm bell (ageFn W)) [knobs p langs, .list (cs.map Post.enc), flts xs, .list (ks.map Corpus.enc), .flt target] t = .panic :=
  apply_to W h bell p langs cs xs ks target hc hf hk t (fun a => a = .panic) (fun _ => rfl)
    (fun R' => by rw [R] at R'; cases R')

/-- Otherwise it returns, and each post was judged by the age of its own reading. -/
theorem apply_quiet (h : Laws W) {bell : Nat → Nat → Bool} (p : Switches F) (langs : Option (List String)) (cs : List (Post F))
    (xs : List F) (ks : List Corpus) (target : F) (hc : cs.length = xs.length) (hf : Counts cs)
    (hk : ∀ (i : Nat) c, cs[i]? = some c → ∃ k, ks[i]? = some k ∧ armTakes (arm p) k = rightArm W p c) (t : Nat)
    (R : rings W p bell cs t = false) :
    ∃ (draw : Nat → F) (t' : Nat), t + cs.countP (asks W p) ≤ t' ∧
      Draws W p cs (eligible W p langs cs xs (own W p cs t)) draw ∧
      applyWith W (alarm bell (ageFn W)) [knobs p langs, .list (cs.map Post.enc), flts xs, .list (ks.map Corpus.enc), .flt target] t =
        .ok (match pick W p xs draw (eligible W p langs cs xs (own W p cs t)) with
          | none => .tup [flts xs, .none]
          | some i => .tup [flts (xs.set i (W.fm.max (nth W xs i) target)), .some (usz i)]) t' := by
  refine apply_to W h bell p langs cs xs ks target hc hf hk t (fun a => ∃ (draw : Nat → F) (t' : Nat),
    t + cs.countP (asks W p) ≤ t' ∧ Draws W p cs (eligible W p langs cs xs (own W p cs t)) draw ∧
      a = .ok (match pick W p xs draw (eligible W p langs cs xs (own W p cs t)) with
          | none => .tup [flts xs, .none]
          | some i => .tup [flts (xs.set i (W.fm.max (nth W xs i) target)), .some (usz i)]) t')
    (fun R' => by rw [R] at R'; cases R') ?_
  intro _ draw t' up dr
  exact ⟨draw, t', up, dr, rfl⟩
end ColdStartTraceProof
