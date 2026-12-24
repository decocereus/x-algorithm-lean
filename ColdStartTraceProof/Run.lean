import ColdStartTraceProof.Alarm

/-!
`decide` and `apply_with_decisions`, run from source with an alarm on the clock. The steps are those of `ColdStartClosureProof/Run.lean`.
New is that the target place is named as the draw at the first tick, and that every age is named as the reading for its own post.
-/
namespace ColdStartTraceProof
open ColdProof
open ColdStartClosureProof (asks)
open Bridge (Val)
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
variable {F : Type} (W : World F)

/-- What `random_range(lo..hi)` gives at tick `t` for a pool of `n` posts. `drawn_is_random_range` runs it. -/
def drawn (p : Switches F) (n t : Nat) : Nat := W.slot t (slotLo p n) (slotHi p n)

/-- The result `o` of a run from tick `t` to tick `t'`, written out. `look` says whether the code looks for a post. If it does, it draws the
place at tick `t` and walks over the posts from tick `t + 1` on. Only the Beta samples keep no tick here. -/
def Exact (p : Switches F) (langs : Option (List String)) (cs : List (Post F)) (xs : List F) (look : Prop) (t t' : Nat)
    (o : Outcome F) : Prop :=
  (look ∧ ∃ draw, t + 1 + cs.countP (asks W p) ≤ t' ∧ Draws W p cs (eligible W p langs cs xs (own W p cs (t + 1))) draw ∧
    o = lifted W p langs cs xs (drawn W p xs.length t) (own W p cs (t + 1)) draw) ∨
  (¬ look ∧ t' = t ∧ o = ⟨xs, none⟩)

/-- **The parsed `decide`**, with an alarm on its clock. -/
theorem decide_walk (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (bell : Nat → Nat → Bool) (t : Nat) :
    (opens p xs.length = true ∧ rings W p bell cs (t + 1) = true ∧
      decideWith W (alarm bell (ageFn W)) [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .panic) ∨
    ((opens p xs.length = true → rings W p bell cs (t + 1) = false) ∧ ∃ o t',
      decideWith W (alarm bell (ageFn W)) [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      Exact W p q.understood_languages cs xs (opens p xs.length = true) t t' o) := by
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
      simp [(List.getElem?_eq_some_iff.mp hi).1]
    | control =>
      refine ⟨cs.map fun c => corpusOf W c.author_id, by simp [co], fun i c hi => ⟨corpusOf W c.author_id, by simp [hi], by simp [armTakes, rightArm, a]⟩⟩
    | treatment =>
      refine ⟨cs.map fun c => corpusOf W c.author_id, by simp [co], fun i c hi => ⟨corpusOf W c.author_id, by simp [hi], by simp [armTakes, rightArm, a]⟩⟩
  simp only [decideWith, cold, Src.decide, scorer]
  have en : ((opens p xs.length = true) ↔ p.enabled = true ∧ slotLo p xs.length < slotHi p xs.length) := by simp [opens]
  cases E : p.enabled with
  | false =>
    have shut : ¬ opens p xs.length = true := fun o => by
      have e := (en.mp o).1
      rw [E] at e
      cases e
    refine Or.inr ⟨fun o => absurd o shut, ⟨xs, none⟩, t, ?_, Or.inr ⟨shut, rfl, rfl⟩⟩
    cases a : arm p <;> simp [a, cold] at kv <;> simp [cold, rd, a, kv, E, un]
  | true =>
    by_cases c : slotLo p xs.length < slotHi p xs.length
    · have op : opens p xs.length = true := en.mpr ⟨E, c⟩
      simp only [c, ite_true] at ta
      -- The draw at the first tick, under a name.
      obtain ⟨rank, rk⟩ : ∃ rank, rank = W.slot t (slotLo p xs.length) (slotHi p xs.length) := ⟨_, rfl⟩
      rw [← rk] at ta
      cases R : rings W p bell cs (t + 1) with
      | true =>
        have run := apply_rings W h p q.understood_languages cs xs ks (nth W (ranked W xs) rank) hc hf hk (t + 1) R
        refine Or.inl ⟨op, rfl, ?_⟩
        cases a : arm p <;> simp [a, cold] at kv ta run <;> simp [cold, rd, a, kv, E, ta, run]
      | false =>
        obtain ⟨draw, t', up, dr, run⟩ := apply_quiet W h p q.understood_languages cs xs ks (nth W (ranked W xs) rank) hc hf hk (t + 1) R
        refine Or.inr ⟨fun _ => rfl, lifted W p q.understood_languages cs xs rank (own W p cs (t + 1)) draw, t', ?_,
          Or.inl ⟨op, draw, up, dr, by subst rk; rfl⟩⟩
        have li : lifted W p q.understood_languages cs xs rank (own W p cs (t + 1)) draw =
            match pick W p xs draw (eligible W p q.understood_languages cs xs (own W p cs (t + 1))) with
            | none => ⟨xs, none⟩
            | some i => ⟨xs.set i (W.fm.max (nth W xs i) (nth W (ranked W xs) rank)), some (i, rank)⟩ := rfl
        rw [li]
        cases k : pick W p xs draw (eligible W p q.understood_languages cs xs (own W p cs (t + 1))) <;> rw [k] at run <;>
          cases a : arm p <;> simp [a, cold] at kv ta run <;> simp [cold, rd, a, kv, E, ta, run, Outcome.enc, enclose]
    · have shut : ¬ opens p xs.length = true := fun o => c (en.mp o).2
      simp only [c, ite_false] at ta
      refine Or.inr ⟨fun o => absurd o shut, ⟨xs, none⟩, t, ?_, Or.inr ⟨shut, rfl, rfl⟩⟩
      cases a : arm p <;> simp [a, cold] at kv <;> simp [cold, rd, a, kv, E, ta, un]

/-- **The parsed entry point `apply_with_decisions`**, with an alarm on its clock. It panics if the bell rings at a reading of the walk,
and otherwise it returns what `Exact` says. -/
theorem cold_walk (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (bell : Nat → Nat → Bool) (t : Nat) :
    ((q.topic_ids = [] ∧ opens p xs.length = true) ∧ rings W p bell cs (t + 1) = true ∧
      coldStartWith W (alarm bell (ageFn W)) [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .panic) ∨
    ((q.topic_ids = [] ∧ opens p xs.length = true → rings W p bell cs (t + 1) = false) ∧ ∃ o t',
      coldStartWith W (alarm bell (ageFn W)) [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      Exact W p q.understood_languages cs xs (q.topic_ids = [] ∧ opens p xs.length = true) t t' o) := by
  have tr := topic_run W q t
  have un := unchanged_run W xs
  have decided := decide_walk W h tb cs xs hc hf bell t
  cases T : q.topic_ids with
  | cons a l =>
    refine Or.inr ⟨fun o => absurd o.1 (List.cons_ne_nil a l), ⟨xs, none⟩, t, ?_, Or.inr ⟨fun o => absurd o.1 (List.cons_ne_nil a l), rfl, rfl⟩⟩
    rw [T] at tr
    simp only [coldStartWith, cold, Src.applyWithDecisions]
    simp [cold, tr, un]
  | nil =>
    rw [T] at tr
    rcases decided with ⟨op, R, run⟩ | ⟨R, o, t', run, ex⟩
    · refine Or.inl ⟨⟨rfl, op⟩, R, ?_⟩
      simp only [coldStartWith, cold, Src.applyWithDecisions]
      simp [cold, tr, run]
    · refine Or.inr ⟨fun l => R l.2, o, t', ?_, ?_⟩
      · simp only [coldStartWith, cold, Src.applyWithDecisions]
        simp [cold, tr, run]
        cases hl : o.lift <;> simp [Outcome.enc, cold, hl]
      · rcases ex with ⟨op, x⟩ | ⟨op, x⟩
        · exact Or.inl ⟨⟨rfl, op⟩, x⟩
        · exact Or.inr ⟨fun l => op l.2, x⟩

/-! ## The run with the clock as it is -/

theorem rings_off {p : Switches F} (cs : List (Post F)) (t : Nat) : rings W p (fun _ _ => false) cs t = false := by
  cases e : rings W p (fun _ _ => false) cs t with
  | false => rfl
  | true =>
    obtain ⟨_, _, _, _, b⟩ := (rings_iff W cs t).mp e
    simp at b

/-- **The parsed `apply_with_decisions` returns, and `Exact` holds.** -/
theorem exact_run (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      Exact W p q.understood_languages cs xs (q.topic_ids = [] ∧ opens p xs.length = true) t t' o := by
  have w := cold_walk W h tb cs xs hc hf (fun _ _ => false) t
  rw [silent, coldStartWith_age] at w
  rcases w with ⟨_, R, _⟩ | ⟨_, o, t', run, ex⟩
  · rw [rings_off] at R
    cases R
  · exact ⟨o, t', run, ex⟩

/-! ## Which readings the parsed code makes -/

/-- The bell for one tick and one post ID. -/
def spot (u id : Nat) : Nat → Nat → Bool := fun v n => v == u && n == id

/-- **The parsed code reads the clock at tick `u` for post ID `id`.** The call with these arguments from tick `t` panics once that one
answer of `duration_since_creation_opt` is replaced by a panic. With the clock as it is it returns, by `exact_run`. -/
def AsksClock (args : List (Val F)) (t u id : Nat) : Prop := coldStartWith W (alarm (spot u id) (ageFn W)) args t = .panic

/-- **All readings, and no others.** One for each post that passes the gates before the age, at the tick of its own turn. -/
theorem asks_clock (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t u id : Nat) :
    AsksClock W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t u id ↔
      (q.topic_ids = [] ∧ opens p xs.length = true) ∧ ∃ i c, ReadAt W p cs (t + 1) u i c ∧ c.tweet_id = id := by
  unfold AsksClock
  rcases cold_walk W h tb cs xs hc hf (spot u id) t with ⟨l, R, run⟩ | ⟨R, o, t', run, _⟩
  · constructor
    · intro _
      obtain ⟨v, i, c, r, b⟩ := (rings_iff W cs (t + 1)).mp R
      simp only [spot, Bool.and_eq_true, beq_iff_eq] at b
      exact ⟨l, i, c, by rw [← b.1]; exact r, b.2⟩
    · intro _
      exact run
  · constructor
    · intro e
      rw [run] at e
      cases e
    · rintro ⟨l, i, c, r, e⟩
      have rang : rings W p (spot u id) cs (t + 1) = true := (rings_iff W cs (t + 1)).mpr ⟨u, i, c, r, by simp [spot, e]⟩
      rw [R l] at rang
      cases rang

/-! ## The draw -/

/-- **`random_range` at the first tick.** The meaning of `rng.random_range(lo..hi)` gives `drawn` at tick `t`, and takes that tick. -/
theorem drawn_is_random_range (p : Switches F) (n t : Nat) (one : Bool) (s : Env F) (c : slotLo p n < slotHi p n) :
    M.randomRange W one rngV [.val (.ctor ".." [usz (slotLo p n), usz (slotHi p n)])] s t = .ok (usz (drawn W p n t)) s (t + 1) := by
  simp [M.randomRange, rngV, usz, drawn, c]

/-- **The parsed `cold_start_target` at tick `t`** returns that number and the score at that place, and takes one tick. -/
theorem target_drawn (h : Laws W) (p : Switches F) (langs : Option (List String)) (xs : List F) (t : Nat)
    (c : slotLo p xs.length < slotHi p xs.length) :
    targetFn W [knobs p langs, flts xs] t =
      .ok (.some (.tup [usz (drawn W p xs.length t), .flt (nth W (ranked W xs) (drawn W p xs.length t))])) (t + 1) := by
  have ta := target_run W h.total p langs xs t (h.slot t)
  simp only [c, ite_true] at ta
  exact ta
end ColdStartTraceProof
