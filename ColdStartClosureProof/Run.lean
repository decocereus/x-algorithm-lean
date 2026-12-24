import ColdStartClosureProof.Ticks

/-!
`apply_cold_start`, `decide` and `apply_with_decisions`, run from source with the ticks of the call. Each step is that of
`ColdProof/Whole.lean`. New is where the ages are read: between the first and the last tick of the call itself.
-/
namespace ColdStartClosureProof
open ColdProof
open Bridge (Val)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
variable {F : Type} (W : World F)

/-- The parsed `apply_cold_start`, for any property `Q` of its result. -/
theorem apply_to (h : Laws W) (p : Switches F) (langs : Option (List String)) (cs : List (Post F)) (xs : List F)
    (ks : List Corpus) (target : F) (hc : cs.length = xs.length) (hf : Counts cs)
    (hk : ∀ (i : Nat) c, cs[i]? = some c → ∃ k, ks[i]? = some k ∧ armTakes (arm p) k = rightArm W p c) (t : Nat)
    (Q : Ans F → Prop)
    (hQ : ∀ (ages : Nat → Option Nat) (draw : Nat → F) (t' : Nat), t ≤ t' → ClockIn W p cs t t' ages →
      Draws W p cs (eligible W p langs cs xs ages) draw →
      Q (.ok (match pick W p xs draw (eligible W p langs cs xs ages) with
          | none => .tup [flts xs, .none]
          | some i => .tup [flts (xs.set i (W.fm.max (nth W xs i) target)), .some (usz i)]) t')) :
    Q (applyFn W [knobs p langs, .list (cs.map Post.enc), flts xs, .list (ks.map Corpus.enc), .flt target] t) := by
  have ps := positions_run W h.total xs t
  simp only [applyFn, cold, Src.applyColdStart]
  simp [cold, ps, knobs, enum_posts]
  generalize hm : filterF _ (cs.zipIdx.map _) _ _ = m
  obtain ⟨ages, t1, up1, ha, rfl⟩ := filter_in_eq hm (·.2) (fun x a => gates W p langs xs x.1 x.2 a)
    (fun t₀ t₁ x a => ReadIn W p x.1 t₀ t₁ a) (fun _ _ _ _ _ _ x y z => readIn_wide W x y z) (zipIdx_keys cs) (by
      rintro ⟨c, i⟩ hi t
      have hi : cs[i]? = some c := by simpa [List.mem_zipIdx_iff_getElem?] using hi
      obtain ⟨k, hk1, hk2⟩ := hk i c hi
      have lt : i < xs.length := by rw [← hc]; exact (List.getElem?_eq_some_iff.mp hi).1
      have b := base_run W p c t (hf c (List.mem_of_getElem? hi))
      have r := takes_run W (arm p) k t
      rw [hk2] at r
      simp only [gates, ← position_gate W h]
      cases B : (original c && smallAuthor p c)
      · refine ⟨_, t, Nat.le_refl t, ⟨t, rfl, Nat.le_refl t, fun k => absurd ((asks_first W B).symm.trans k) (by decide)⟩, ?_⟩
        simp [enclose, cold, b, B]
      cases K : rightArm W p c
      · refine ⟨_, t, Nat.le_refl t, ⟨t, rfl, Nat.le_refl t, fun k => absurd ((asks_second W K).symm.trans k) (by decide)⟩, ?_⟩
        simp [enclose, cold, b, B, r, K, hk1]
      -- The one reading of the clock for this post.
      refine ⟨_, t + 1, Nat.le_succ t, ⟨t, rfl, Nat.le_refl t, fun _ => Nat.lt_succ_self t⟩, ?_⟩
      simp [enclose, cold, b, B, r, K, hk1]
      have cu : W.toUsize (W.fm.mul p.ratio (W.fm.ofInt (order W xs).length)) = cutoff W p xs := rfl
      rw [cu]
      cases A : W.age t c.tweet_id with
      | none => simp [enclose, cold, fresh]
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
  have ca : ClockIn W p cs t t1 ages := fun i c hi => by
    have := ha (c, i) (by simpa [List.mem_zipIdx_iff_getElem?] using hi)
    exact this
  replace hQ := hQ ages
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
  refine carry (Q := Q) (hQ draw t2 (Nat.le_trans up1 up2) (clockIn_wide W (Nat.le_refl t) up2 ca) hd) ?_
  have pm := fun i => pick_mem W h (p := p) (xs := xs) (draw := draw) (e := E) (i := i)
  have fl : flts xs = .list (xs.map Val.flt) := rfl
  cases hp : p.thompson <;> cases hq : pick W p xs draw E <;> simp [hp, hq, cold, fl] at hr <;>
    simp [cold, hp, hr, fl]
  all_goals
    next i =>
    have lt := el i (pm i hq)
    cases arm p <;> simp [cold, lt, nth_get W xs i lt, nth, List.map_set, flts]

/-- **The parsed `apply_cold_start`.** The tick does not go down, and every age that it uses is read before it returns. -/
theorem apply_up (h : Laws W) (p : Switches F) (langs : Option (List String)) (cs : List (Post F)) (xs : List F)
    (ks : List Corpus) (target : F) (hc : cs.length = xs.length) (hf : Counts cs)
    (hk : ∀ (i : Nat) c, cs[i]? = some c → ∃ k, ks[i]? = some k ∧ armTakes (arm p) k = rightArm W p c) (t : Nat) :
    ∃ (ages : Nat → Option Nat) (draw : Nat → F) (t' : Nat), t ≤ t' ∧ ClockIn W p cs t t' ages ∧
      Draws W p cs (eligible W p langs cs xs ages) draw ∧
      applyFn W [knobs p langs, .list (cs.map Post.enc), flts xs, .list (ks.map Corpus.enc), .flt target] t =
        .ok (match pick W p xs draw (eligible W p langs cs xs ages) with
          | none => .tup [flts xs, .none]
          | some i => .tup [flts (xs.set i (W.fm.max (nth W xs i) target)), .some (usz i)]) t' := by
  refine apply_to W h p langs cs xs ks target hc hf hk t (fun a => ∃ (ages : Nat → Option Nat) (draw : Nat → F) (t' : Nat),
    t ≤ t' ∧ ClockIn W p cs t t' ages ∧ Draws W p cs (eligible W p langs cs xs ages) draw ∧
      a = .ok (match pick W p xs draw (eligible W p langs cs xs ages) with
          | none => .tup [flts xs, .none]
          | some i => .tup [flts (xs.set i (W.fm.max (nth W xs i) target)), .some (usz i)]) t') ?_
  intro ages draw t' up ca dr
  exact ⟨ages, draw, t', up, ca, dr, rfl⟩

/-- **The parsed `decide`**, with ticks. -/
theorem decide_up (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', t ≤ t' ∧ decideFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      if opens p xs.length then ∃ ages draw rank, slotLo p xs.length ≤ rank ∧ rank < slotHi p xs.length ∧
        ClockIn W p cs t t' ages ∧ Draws W p cs (eligible W p q.understood_languages cs xs ages) draw ∧
        o = lifted W p q.understood_languages cs xs rank ages draw
      else o = ⟨xs, none⟩ := by
  have rd := read_run W tb t
  have un := unchanged_run W xs
  have ta := target_run W h.total p q.understood_languages xs t (h.slot t)
  obtain ⟨ks, kv, hk⟩ : ∃ ks : List Corpus, (match arm p with
      | .holdout => .ok (.list (List.replicate cs.length (Corpus.notBucketed.enc (F := F)))) t
      | _ => corpusFn W [.ctor "AuthorRules" [], .list (cs.map Post.enc)] t) = Ans.ok (.list (ks.map Corpus.enc)) t ∧
      ∀ (i : Nat) c, cs[i]? = some c → ∃ k, ks[i]? = some k ∧ armTakes (arm p) k = rightArm W p c := by
    have co := corpus_run W cs t
    cases a : arm p with
    | holdout =>
      refine ⟨List.replicate cs.length .notBucketed, by simp, fun i c hi => ⟨.notBucketed, ?_, by simp [armTakes, rightArm, a]⟩⟩
      simp [List.getElem?_replicate, (List.getElem?_eq_some_iff.mp hi).1]
    | control =>
      refine ⟨cs.map fun c => corpusOf W c.author_id, by simp [co], fun i c hi => ⟨corpusOf W c.author_id, by simp [hi], by simp [armTakes, rightArm, a]⟩⟩
    | treatment =>
      refine ⟨cs.map fun c => corpusOf W c.author_id, by simp [co], fun i c hi => ⟨corpusOf W c.author_id, by simp [hi], by simp [armTakes, rightArm, a]⟩⟩
  have ap := fun target => apply_up W h p q.understood_languages cs xs ks target hc hf hk
  simp only [decideFn, cold, Src.decide, scorer]
  have en : ((opens p xs.length = true) ↔ p.enabled = true ∧ slotLo p xs.length < slotHi p xs.length) := by simp [opens]
  cases E : p.enabled with
  | false =>
    refine ⟨⟨xs, none⟩, t, Nat.le_refl t, ?_, by simp [en, E]⟩
    cases a : arm p <;> simp [a, cold] at kv <;> simp [cold, rd, a, kv, E, un]
  | true =>
    by_cases c : slotLo p xs.length < slotHi p xs.length
    · simp only [c, ite_true] at ta
      obtain ⟨s1, s2⟩ := h.slot t _ _ c
      generalize W.slot t (slotLo p xs.length) (slotHi p xs.length) = rank at *
      obtain ⟨ages, draw, t', up, ca, dr, run⟩ := ap (nth W (ranked W xs) rank) (t + 1)
      refine ⟨lifted W p q.understood_languages cs xs rank ages draw, t', Nat.le_of_succ_le up, ?_, ?_⟩
      · have li : lifted W p q.understood_languages cs xs rank ages draw =
            match pick W p xs draw (eligible W p q.understood_languages cs xs ages) with
            | none => ⟨xs, none⟩
            | some i => ⟨xs.set i (W.fm.max (nth W xs i) (nth W (ranked W xs) rank)), some (i, rank)⟩ := rfl
        rw [li]
        cases k : pick W p xs draw (eligible W p q.understood_languages cs xs ages) <;> rw [k] at run <;>
          cases a : arm p <;> simp [a, cold] at kv ta run <;> simp [cold, rd, a, kv, E, ta, run, Outcome.enc, enclose]
      · rw [ite_eq_left (en.mpr ⟨E, c⟩)]
        exact ⟨ages, draw, rank, s1, s2, clockIn_wide W (Nat.le_succ t) (Nat.le_refl t') ca, dr, rfl⟩
    · simp only [c, ite_false] at ta
      refine ⟨⟨xs, none⟩, t, Nat.le_refl t, ?_, by simp [en, c]⟩
      cases a : arm p <;> simp [a, cold] at kv <;> simp [cold, rd, a, kv, E, ta, un]

/-- **The parsed entry point `apply_with_decisions`**, with ticks. It starts at `t` and returns at `t'`, and the ages that decide
who passes are read in between. -/
theorem cold_start_up (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F))
    (xs : List F) (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', t ≤ t' ∧ coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      if q.topic_ids = [] ∧ opens p xs.length then ∃ ages draw rank, slotLo p xs.length ≤ rank ∧ rank < slotHi p xs.length ∧
        ClockIn W p cs t t' ages ∧ Draws W p cs (eligible W p q.understood_languages cs xs ages) draw ∧
        o = lifted W p q.understood_languages cs xs rank ages draw
      else o = ⟨xs, none⟩ := by
  have tr := topic_run W q t
  have un := unchanged_run W xs
  obtain ⟨o, t', up, run, spec⟩ := decide_up W h tb cs xs hc hf t
  cases T : q.topic_ids with
  | cons a l =>
    refine ⟨⟨xs, none⟩, t, Nat.le_refl t, ?_, by simp⟩
    rw [T] at tr
    simp only [coldStartFn, cold, Src.applyWithDecisions]
    simp [cold, tr, un]
  | nil =>
    refine ⟨o, t', up, ?_, by simpa using spec⟩
    rw [T] at tr
    simp only [coldStartFn, cold, Src.applyWithDecisions]
    simp [cold, tr, run]
    cases hl : o.lift <;> simp [Outcome.enc, cold, hl]
end ColdStartClosureProof
