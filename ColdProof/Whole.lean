import ColdProof.Draws

/-! `apply_cold_start`, `decide` and `apply_with_decisions`, run from source. -/
namespace ColdProof
open Bridge (Val FloatModel)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
variable {F : Type} (W : World F)

/-- What Rust and `rand` promise about the inputs from outside. -/
structure Laws (W : World F) : Prop where
  /-- `total_cmp` is a total order. -/
  total : Total W.fm
  /-- `random_range(lo..hi)` stays in its range. -/
  slot : ∀ t lo hi, lo < hi → lo ≤ W.slot t lo hi ∧ W.slot t lo hi < hi
  /-- `as usize` gives a 64-bit number. -/
  cast : ∀ x, W.toUsize x ≤ 2 ^ 64 - 1

/-- Follower counts are `i32`, as the field declares. -/
def Counts (cs : List (Post F)) : Prop :=
  ∀ c ∈ cs, ∀ f, c.author_followers_count = some f → -2 ^ 31 ≤ f ∧ f < 2 ^ 31

/-- Each age is what the clock gave for that post at some moment. -/
def Clock (cs : List (Post F)) (ages : Nat → Option Nat) : Prop :=
  ∀ (i : Nat) c, cs[i]? = some c → ∃ t, ages i = W.age t c.tweet_id
/-- Each draw is a reward sampled for that post at some moment. -/
def Draws (p : Switches F) (cs : List (Post F)) (e : List Nat) (draw : Nat → F) : Prop :=
  ∀ i ∈ e, ∃ c t, cs[i]? = some c ∧ draw i = reward W p c t

def armTakes : Arm → Corpus → Bool
  | .holdout, _ => true
  | .control, k => k == .control
  | .treatment, k => k == .treatment

theorem takes_run (a : Arm) (k : Corpus) (t : Nat) :
    corpusEligibleFn W [a.enc, k.enc] t = .ok (.bool (armTakes a k)) t := by
  cases a <;> cases k <;> simp [corpusEligibleFn, cold, Src.corpusEligible, armTakes] <;> decide

theorem enum_posts (cs : List (Post F)) :
    ((cs.map Post.enc).zipIdx.map fun p => Val.tup [.int .usize (p.2 : Nat), p.1]) =
      cs.zipIdx.map fun x => .tup [.int .usize (x.2 : Nat), x.1.enc] := by
  rw [List.zipIdx_map, List.map_map]; rfl

theorem zipIdx_keys (cs : List (Post F)) : (cs.zipIdx.map (·.2)).Nodup := by
  rw [show (cs.zipIdx.map (·.2)) = List.range cs.length by simp [List.zipIdx_map_snd, List.range_eq_range']]
  exact List.nodup_range

/-- The position test of the source is the position gate. -/
theorem position_gate (h : Laws W) (p : Switches F) (xs : List F) (i : Nat) :
    decide (position W xs i < cutoff W p xs) = placed W p xs i := by
  have b : cutoff W p xs ≤ 2 ^ 64 - 1 := h.cast _
  unfold position placed
  cases place W xs i with
  | none => simpa using b
  | some k => simp

theorem eligible_mem {p : Switches F} {langs cs} {xs : List F} {ages i} :
    i ∈ eligible W p langs cs xs ages ↔ ∃ c, cs[i]? = some c ∧ gates W p langs xs c i (ages i) = true := by
  simp only [eligible, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c, j⟩, ⟨m, g⟩, rfl⟩
    exact ⟨c, by simpa [List.mem_zipIdx_iff_getElem?] using m, g⟩
  · rintro ⟨c, m, g⟩
    exact ⟨(c, i), ⟨by simpa [List.mem_zipIdx_iff_getElem?] using m, g⟩, rfl⟩

theorem eligible_nodup (p : Switches F) (langs cs) (xs : List F) (ages) : (eligible W p langs cs xs ages).Nodup :=
  List.Nodup.sublist (List.filter_sublist.map _) (zipIdx_keys cs)

theorem best_mem (h : Laws W) {xs : List F} {e : List Nat} {i : Nat} (g : best W xs e = some i) : i ∈ e := by
  cases e with
  | nil => simp [best] at g
  | cons a e =>
    simp only [best, Option.some.injEq] at g
    exact g ▸ (fold_max (byScore_pre W h.total xs) e a).1

theorem pick_mem (h : Laws W) {p : Switches F} {xs : List F} {draw} {e : List Nat} {i : Nat}
    (g : pick W p xs draw e = some i) : i ∈ e := by
  unfold pick at g
  split at g
  · exact (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take (best_mem W h g))
  · exact best_mem W h g

@[cold] theorem post_tweet (c : Post F) : fieldOf "tweet_id" c.enc = some (.int .u64 (c.tweet_id : Int)) := by
  simp [Post.enc, cold]
@[cold] theorem post_views (c : Post F) : fieldOf "view_count_on_home" c.enc = some (optV u64 c.view_count_on_home) := by
  simp [Post.enc, cold]

theorem apply_run (h : Laws W) (p : Switches F) (langs : Option (List String)) (cs : List (Post F)) (xs : List F)
    (ks : List Corpus) (target : F) (hc : cs.length = xs.length) (hf : Counts cs)
    (hk : ∀ (i : Nat) c, cs[i]? = some c → ∃ k, ks[i]? = some k ∧ armTakes (arm p) k = rightArm W p c) (t : Nat) :
    ∃ ages draw t', Clock W cs ages ∧ Draws W p cs (eligible W p langs cs xs ages) draw ∧
      applyFn W [knobs p langs, .list (cs.map Post.enc), flts xs, .list (ks.map Corpus.enc), .flt target] t =
        .ok (match pick W p xs draw (eligible W p langs cs xs ages) with
          | none => .tup [flts xs, .none]
          | some i => .tup [flts (xs.set i (W.fm.max (nth W xs i) target)), .some (usz i)]) t' := by
  have ps := positions_run W h.total xs t
  simp only [applyFn, cold, Src.applyColdStart]
  simp [cold, ps, knobs, enum_posts]
  generalize hm : filterF _ (cs.zipIdx.map _) _ _ = m
  obtain ⟨ages, t1, ha, rfl⟩ := filter_eq hm (·.2) (fun x a => gates W p langs xs x.1 x.2 a)
    (fun x a => ∃ t, a = W.age t x.1.tweet_id) (zipIdx_keys cs) (by
      rintro ⟨c, i⟩ hi t
      have hi : cs[i]? = some c := by simpa [List.mem_zipIdx_iff_getElem?] using hi
      obtain ⟨k, hk1, hk2⟩ := hk i c hi
      have lt : i < xs.length := by rw [← hc]; exact (List.getElem?_eq_some_iff.mp hi).1
      have b := base_run W p c t (hf c (List.mem_of_getElem? hi))
      have r := takes_run W (arm p) k t
      rw [hk2] at r
      simp only [gates, ← position_gate W h]
      cases B : (original c && smallAuthor p c)
      · refine ⟨_, t, ⟨t, rfl⟩, ?_⟩
        simp [enclose, cold, b, B]
      cases K : rightArm W p c
      · refine ⟨_, t, ⟨t, rfl⟩, ?_⟩
        simp [enclose, cold, b, B, r, K, hk1]
      refine ⟨_, t + 1, ⟨t, rfl⟩, ?_⟩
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
  have ca : Clock W cs ages := fun i c hi => by
    have := ha (c, i) (by simpa [List.mem_zipIdx_iff_getElem?] using hi)
    exact this
  refine ⟨ages, ca, ?_⟩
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
  obtain ⟨draw, t2, hd, hr⟩ : ∃ draw t2, Draws W p cs E draw ∧ (if p.thompson then
      thompsonFn W [.list (E.map usz), .list (cs.map Post.enc), flts xs, .flt p.alpha0, .flt p.beta0, .flt p.scale,
        usz p.topK, rngV] t1 else pickFn W [.list (E.map usz), flts xs] t1) = .ok (optV usz (pick W p xs draw E)) t2 := by
    cases hp : p.thompson with
    | true => obtain ⟨draw, t2, a, b⟩ := thompson_run W h.total p cs xs E en el hc hp t1; exact ⟨draw, t2, a, by simpa using b⟩
    | false =>
      obtain ⟨draw, a⟩ := dr
      exact ⟨draw, t1, a, by simpa [pick, hp] using pick_run W xs E el t1⟩
  refine ⟨draw, hd, t2, ?_⟩
  have pm := fun i => pick_mem W h (p := p) (xs := xs) (draw := draw) (e := E) (i := i)
  have fl : flts xs = .list (xs.map Val.flt) := rfl
  cases hp : p.thompson <;> cases hq : pick W p xs draw E <;> simp [hp, hq, cold, fl] at hr <;>
    simp [cold, hp, hr, fl]
  all_goals
    next i =>
    have lt := el i (pm i hq)
    cases arm p <;> simp [cold, lt, nth_get W xs i lt, nth, List.map_set, flts]

/-! ### `decide` -/

/-- When the scorer looks for a post to lift. -/
def opens (p : Switches F) (n : Nat) : Bool := p.enabled && decide (slotLo p n < slotHi p n)

theorem unchanged_run (xs : List F) (t : Nat) : unchangedFn W [flts xs] t = .ok (Outcome.enc ⟨xs, none⟩) t := by
  simp [unchangedFn, cold, Src.unchanged, flts, Outcome.enc]

@[cold] theorem knob_enabled (p : Switches F) (langs) : fieldOf "enabled" (knobs p langs) = some (.bool p.enabled) := by
  simp [knobs, cold]
@[cold] theorem knob_tracked (p : Switches F) (langs) : fieldOf "tracked_ids" (knobs p langs) = some (.str p.tracked) := by
  simp [knobs, cold]
@[cold] theorem knob_arm (p : Switches F) (langs) : fieldOf "arm" (knobs p langs) = some (arm p).enc := by
  simp [knobs, cold]

theorem decide_run (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', decideFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      if opens p xs.length then ∃ ages draw rank, slotLo p xs.length ≤ rank ∧ rank < slotHi p xs.length ∧
        Clock W cs ages ∧ Draws W p cs (eligible W p q.understood_languages cs xs ages) draw ∧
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
  have ap := fun target => apply_run W h p q.understood_languages cs xs ks target hc hf hk
  simp only [decideFn, cold, Src.decide, scorer]
  have en : ((opens p xs.length = true) ↔ p.enabled = true ∧ slotLo p xs.length < slotHi p xs.length) := by simp [opens]
  cases E : p.enabled with
  | false =>
    refine ⟨⟨xs, none⟩, t, ?_, by simp [en, E]⟩
    cases a : arm p <;> simp [a, cold] at kv <;> simp [cold, rd, a, kv, E, un]
  | true =>
    by_cases c : slotLo p xs.length < slotHi p xs.length
    · simp only [c, ite_true] at ta
      obtain ⟨s1, s2⟩ := h.slot t _ _ c
      generalize W.slot t (slotLo p xs.length) (slotHi p xs.length) = rank at *
      obtain ⟨ages, draw, t', ca, dr, run⟩ := ap (nth W (ranked W xs) rank) (t + 1)
      refine ⟨lifted W p q.understood_languages cs xs rank ages draw, t', ?_, ?_⟩
      · have li : lifted W p q.understood_languages cs xs rank ages draw =
            match pick W p xs draw (eligible W p q.understood_languages cs xs ages) with
            | none => ⟨xs, none⟩
            | some i => ⟨xs.set i (W.fm.max (nth W xs i) (nth W (ranked W xs) rank)), some (i, rank)⟩ := rfl
        rw [li]
        cases k : pick W p xs draw (eligible W p q.understood_languages cs xs ages) <;> rw [k] at run <;>
          cases a : arm p <;> simp [a, cold] at kv ta run <;> simp [cold, rd, a, kv, E, ta, run, Outcome.enc, enclose]
      · rw [ite_eq_left (en.mpr ⟨E, c⟩)]
        exact ⟨ages, draw, rank, s1, s2, ca, dr, rfl⟩
    · simp only [c, ite_false] at ta
      refine ⟨⟨xs, none⟩, t, ?_, by simp [en, c]⟩
      cases a : arm p <;> simp [a, cold] at kv <;> simp [cold, rd, a, kv, E, ta, un]

/-! ### `apply_with_decisions` -/

/-- **The parsed entry point.** It always returns, and what it returns is `lifted` for some target place in
the range, some clock readings and some draws, or else the scores as they were. -/
theorem cold_start_run (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F))
    (xs : List F) (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      if q.topic_ids = [] ∧ opens p xs.length then ∃ ages draw rank, slotLo p xs.length ≤ rank ∧ rank < slotHi p xs.length ∧
        Clock W cs ages ∧ Draws W p cs (eligible W p q.understood_languages cs xs ages) draw ∧
        o = lifted W p q.understood_languages cs xs rank ages draw
      else o = ⟨xs, none⟩ := by
  have tr := topic_run W q t
  have un := unchanged_run W xs
  obtain ⟨o, t', run, spec⟩ := decide_run W h tb cs xs hc hf t
  cases T : q.topic_ids with
  | cons a l =>
    refine ⟨⟨xs, none⟩, t, ?_, by simp⟩
    rw [T] at tr
    simp only [coldStartFn, cold, Src.applyWithDecisions]
    simp [cold, tr, un]
  | nil =>
    refine ⟨o, t', ?_, by simpa using spec⟩
    rw [T] at tr
    simp only [coldStartFn, cold, Src.applyWithDecisions]
    simp [cold, tr, run]
    cases hl : o.lift <;> simp [Outcome.enc, cold, hl]
end ColdProof
