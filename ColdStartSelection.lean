import ColdProof.Still
import MachineBridge
import SelectorOrder

/-!
# Author cold start: which post is lifted, and what the lift does

`home-mixer/scorers/author_cold_start.rs` can raise the score of one post by a small author before the
feed is cut. The kernel parses the whole call from its exact text, from `apply_with_decisions` down to the
Beta parameters, and the theorems below are about running it.

* `contract`: at most one post is lifted. It passes every gate. The recorded rank is a place in the drawn
  range. Its new score is the larger of its own score and the score at that rank. No other score changes.
  If nothing is lifted, no post passed.
* `gates_iff`: the gates, one by one.
* `lift_answers`: `lift_to_rank` gives that rank for that post and nothing for any other.
* `order_after`: after the lift at most `rank` scores are higher. The score only moves if more than `rank`
  were higher before.
* `not_the_rank`: the post need not end at the recorded rank. This refutes one reading of "assigns the stated
  lift rank", in which the rank is a final place.
* `sorted_places`: X's own `Selector::sort` puts the posts of those examples in the same places.
* `published_rank`, `small_pool`: at the published defaults the rank is always index 15, the 16th best score,
  and a pool of 17 or fewer never changes at all.
* `two_ignore_draws`: with one or two passing posts the random draws have no effect. `likes_can_decide` and
  `draw_decides` show that with three they can have one.
* `ranker_repeats`: the scorer further down that repeats the lift from the recorded rank gets the same scores
  from the same input.

Clock readings, the drawn place, Beta samples and the author rules are arbitrary inputs. `ColdProof/Semantics.lean`
says what each piece of Rust means. That is a definition, compared with rustc by
`checks/ColdStartSelection.py`, not proved against it. `notes/ColdStartSelection.md` lists the limits.
-/
namespace ColdStartSelection
open ColdProof
open Bridge (Val FloatModel)
set_option linter.unusedSimpArgs false
variable {F : Type} (W : World F)

/-! ## 1. The contract -/

/-- Post `i` passed every gate, with its age as the clock gives it at some tick. That this tick lies within the call is
not stated. -/
def Passed (p : Switches F) (langs : Option (List String)) (cs : List (Post F)) (xs : List F) (i : Nat) : Prop :=
  ∃ c t, cs[i]? = some c ∧ gates W p langs xs c i (W.age t c.tweet_id) = true

/-- What the call promises about its result `o`. -/
structure Contract (p : Switches F) (q : Query F) (cs : List (Post F)) (xs : List F) (o : Outcome F) : Prop where
  length : o.scores.length = xs.length
  /-- Every post keeps its score, except the one recorded as lifted. -/
  kept : ∀ j, (∀ r, o.lift ≠ some (j, r)) → o.scores[j]? = xs[j]?
  /-- The lifted post. -/
  lifted : ∀ i r, o.lift = some (i, r) →
    q.topic_ids = [] ∧ p.enabled = true ∧ slotLo p xs.length ≤ r ∧ r < slotHi p xs.length ∧
    i < xs.length ∧ Passed W p q.understood_languages cs xs i ∧
    o.scores[i]? = some (W.fm.max (nth W xs i) (nth W (ranked W xs) r))
  /-- If it was looking and lifted nothing, then no post passed. -/
  missed : o.lift = none → q.topic_ids = [] → opens p xs.length = true →
    ∃ ages, Clock W cs ages ∧ ∀ i c, cs[i]? = some c → gates W p q.understood_languages xs c i (ages i) = false

theorem unchanged_contract {p : Switches F} {q : Query F} {cs : List (Post F)} {xs : List F}
    (h : ¬ (q.topic_ids = [] ∧ opens p xs.length = true)) : Contract W p q cs xs ⟨xs, none⟩ where
  length := rfl
  kept _ _ := rfl
  lifted _ _ e := by cases e
  missed _ a b := absurd ⟨a, b⟩ h

theorem lifted_contract (h : Laws W) {p : Switches F} {q : Query F} {cs : List (Post F)} {xs : List F}
    (hc : cs.length = xs.length) (tp : q.topic_ids = []) (en : p.enabled = true) {rank : Nat} (lo : slotLo p xs.length ≤ rank)
    (hi : rank < slotHi p xs.length) {ages draw} (ca : Clock W cs ages) :
    Contract W p q cs xs (lifted W p q.understood_languages cs xs rank ages draw) := by
  unfold lifted
  cases k : pick W p xs draw (eligible W p q.understood_languages cs xs ages) with
  | none =>
    refine ⟨rfl, fun _ _ => rfl, fun _ _ e => (by cases e), fun _ _ _ => ⟨ages, ca, fun i c hi => ?_⟩⟩
    rw [pick_none] at k
    cases g : gates W p q.understood_languages xs c i (ages i) with
    | false => rfl
    | true => have := (eligible_mem W).mpr ⟨c, hi, g⟩; rw [k] at this; cases this
  | some i =>
    obtain ⟨c, ci, g⟩ := (eligible_mem W).mp (pick_mem W h k)
    have lt : i < xs.length := by rw [← hc]; exact (List.getElem?_eq_some_iff.mp ci).1
    refine ⟨by simp, fun j hj => ?_, ?_, fun e => by cases e⟩
    · exact List.getElem?_set_ne fun e => hj rank (by rw [e])
    · intro i' r e
      cases e
      obtain ⟨t, at'⟩ := ca i c ci
      exact ⟨tp, en, lo, hi, lt, ⟨c, t, ci, at' ▸ g⟩, by simp [lt]⟩

/-- **The parsed `apply_with_decisions` always returns, and keeps the contract**, for any clock, draws, author
rules, number format and switch values. The two lists have the same length in `VMRanker::local_scores`, the only caller
outside tests. -/
theorem contract (h : Laws W) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F)) (xs : List F)
    (hc : cs.length = xs.length) (hf : Counts cs) (t : Nat) :
    ∃ o t', coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc o) t' ∧
      Contract W p q cs xs o := by
  obtain ⟨o, t', run, s⟩ := cold_start_run W h tb cs xs hc hf t
  refine ⟨o, t', run, ?_⟩
  split at s
  · rename_i g
    obtain ⟨ages, draw, rank, lo, hi, ca, _, rfl⟩ := s
    have en : p.enabled = true := by have := g.2; simp [opens] at this; exact this.1
    exact lifted_contract W h hc g.1 en lo hi ca
  · rename_i g; subst s; exact unchanged_contract W g

/-- Every gate in words. A follower count, view count or age that is not known fails its gate. A language that is
not known passes. -/
theorem gates_iff {p : Switches F} {langs : Option (List String)} {xs : List F} {c : Post F} {i : Nat} {age : Option Nat} :
    gates W p langs xs c i age = true ↔
      c.in_reply_to_tweet_id = none ∧ c.retweeted_tweet_id = none ∧
      (∃ n, c.author_followers_count = some n ∧ n ≤ p.followerCap) ∧
      (match arm p with
        | .holdout => True
        | .control => corpusOf W c.author_id = .control
        | .treatment => corpusOf W c.author_id = .treatment) ∧
      (∃ a, age = some a ∧ a ≤ p.maxAgeSecs * 1000000000) ∧
      (∃ k, place W xs i = some k ∧ k < cutoff W p xs) ∧
      (∃ v, c.view_count_on_home = some v ∧ v < p.impressions) ∧
      (∀ ls l, viewerLanguages langs = some ls → c.language_code = some l → normal l ∈ ls) := by
  have r : rightArm W p c = true ↔ (match arm p with
      | .holdout => True
      | .control => corpusOf W c.author_id = .control
      | .treatment => corpusOf W c.author_id = .treatment) := by
    unfold rightArm; cases arm p <;> simp
  simp only [gates, Bool.and_eq_true, r, original, smallAuthor, fresh, placed, unseen, readable, Option.isNone_iff_eq_none,
    Option.any_eq_true, Option.all_eq_true, decide_eq_true_eq, List.contains_iff_mem, and_assoc]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨a, b, c, d, e, f, g, fun ls l x y => h ls x l y⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨a, b, c, d, e, f, g, fun ls x l y => h ls l x y⟩

/-- **The parsed `lift_to_rank`**: the rank for the lifted post, `None` for every other. -/
theorem lift_answers (o : Outcome F) (i t : Nat) (small : ∀ j r, o.lift = some (j, r) → r < 2 ^ 32) :
    liftToRankFn W [o.enc, usz i] t =
      .ok (optV (fun r : Nat => .int .u32 (r : Int)) (o.lift.bind fun l => if l.1 = i then some l.2 else none)) t := by
  cases hl : o.lift with
  | none => simp [liftToRankFn, cold, Src.liftToRank, Outcome.enc, hl]
  | some l =>
    obtain ⟨j, r⟩ := l
    have w := wrap_fits .u32 (r : Int) (by
      have := small j r hl
      simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
    by_cases e : j = i
    · subst e
      simp [liftToRankFn, cold, Src.liftToRank, Outcome.enc, hl, enclose, w]
    · have e' : ¬ (j : Int) = i := by omega
      simp [liftToRankFn, cold, Src.liftToRank, Outcome.enc, hl, enclose, e, e']

/-- The rank fits in the `u32` that `lift_to_rank` returns. -/
theorem rank_small {p : Switches F} {q : Query F} (tb : Table q.params p) {cs : List (Post F)} {xs : List F} {o : Outcome F}
    (c : Contract W p q cs xs o) : ∀ j r, o.lift = some (j, r) → r < 2 ^ 32 := by
  intro j r e
  have := (c.lifted j r e).2.2.2.1
  have := tb.small.2.2.1
  unfold slotHi at *
  omega

/-! ## 2. What the lift does to the order -/

/-- **What holds of "assigns the stated lift rank".** After the lift at most `r` scores are higher
than the lifted one. Either the score was high enough already and did not move, or more than `r` scores were
higher before and it now equals the one that was at place `r`. -/
theorem order_after (h : Laws W) (n : Numbers W.fm) {p : Switches F} {q : Query F} {cs : List (Post F)} {xs : List F}
    {o : Outcome F} (c : Contract W p q cs xs o) (fin : ∀ x ∈ xs, W.fm.finite x = true) {i r : Nat} (e : o.lift = some (i, r)) :
    above W.fm (nth W o.scores i) o.scores ≤ r ∧
    (o.scores = xs ∨ nth W o.scores i = nth W (ranked W xs) r ∧ r < above W.fm (nth W xs i) xs) := by
  obtain ⟨_, _, _, hi, lt, _, new⟩ := c.lifted i r e
  have hr : r < xs.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have s : o.scores = xs.set i (W.fm.max (nth W xs i) (nth W (ranked W xs) r)) := by
    apply List.ext_getElem?
    intro j
    by_cases k : i = j
    · subst k; rw [new]; simp [lt]
    · rw [List.getElem?_set_ne k]; exact c.kept j fun r' e' => k (by rw [e] at e'; cases e'; rfl)
  have ni : nth W o.scores i = W.fm.max (nth W xs i) (nth W (ranked W xs) r) := by unfold nth at new ⊢; rw [new]; rfl
  obtain ⟨a, b⟩ := lift_order W h.total n fin lt hr
  rw [ni, s]
  refine ⟨a, ?_⟩
  rcases b with b | ⟨b1, _, b3⟩
  · left
    rw [b]
    apply List.ext_getElem?
    intro j
    by_cases k : i = j
    · subst k; simp [lt, nth]
    · rw [List.getElem?_set_ne k]
  · exact .inr ⟨b1, b3⟩

/-! ## 3. The published defaults -/

/-- The values in `param.rs`. -/
def published (fm : FloatModel F) : Switches F where
  enabled := true
  tracked := ""
  followerCap := 50000
  impressions := 200
  maxAgeSecs := 7200
  ratio := fm.lit 97 2
  slotMin := 15
  slotMax := 16
  thompson := true
  alpha0 := fm.lit 75 2
  beta0 := fm.lit 4925 2
  scale := fm.lit 10 1
  topK := 2
  viewerTreatment := false
  viewerControl := false

/-- The defaults of the parsed `param!` items. -/
def defaults : List (String × Val F) := [Src.pEnableViewerColdStart, Src.pColdStartTrackedIds, Src.pColdStartFollowerCap,
  Src.pColdStartImpressionThreshold, Src.pColdStartMaxPostAgeSecs, Src.pLowImpressionsMaxPositionRatio, Src.pColdStartSlotMin,
  Src.pColdStartSlotMax, Src.pEnableColdStartThompsonSampling, Src.pColdStartBetaAlpha0, Src.pColdStartBetaBeta0,
  Src.pColdStartImpressionScale, Src.pColdStartTsTopK, Src.pPhoenixMoeCodivertViewerIsTreatment,
  Src.pPhoenixMoeCodivertViewerIsControl].map (defaultV W)

/-- **The parsed defaults are the values above**, each with the type that the code reads. -/
theorem defaults_table : Table (defaults W) (published W.fm) := by
  constructor <;> first | rfl | simp [published]

/-- At the defaults it looks for a post only in a pool of 16 or more, and then the place is index 15. -/
theorem published_rank (fm : FloatModel F) (n : Nat) :
    (opens (published fm) n = true ↔ 16 ≤ n) ∧
    ∀ r, slotLo (published fm) n ≤ r → r < slotHi (published fm) n → r = 15 ∧ 16 ≤ n := by
  constructor
  · show decide (min 15 (min 16 n) < min 16 n) = true ↔ 16 ≤ n
    exact ⟨fun h => by have := of_decide_eq_true h; omega, fun h => decide_eq_true (by omega)⟩
  · simp only [slotLo, slotHi, published]; omega

/-- At the defaults there is no gate on the author's group. -/
theorem published_arm (fm : FloatModel F) : arm (published fm) = .holdout := rfl

/-! ## 4. Binary64 -/

/-- `as usize`: round toward zero, stay in range, NaN is 0. -/
def toUsize64 (x : Float) : Nat := x.toUInt64.toNat

theorem numbers64 (pow : Float → Float → Float) : Numbers (Bridge.Machine.f64 pow) where
  less a b fa fb h := by
    simp only [Bridge.Machine.f64, decide_eq_true_eq] at fa fb h ⊢
    have := ForYou.ScoreBounds.totalKey_lt fa fb ((ForYou.Numerics.lt_exact fa fb).mp h)
    simp [compare, compareOfLessAndEq, this]
  between a b c fa fb fc h := by
    simp only [Bridge.Machine.f64, decide_eq_true_eq] at fa fb fc h ⊢
    rw [ForYou.Numerics.lt_exact fa fc] at h
    rw [ForYou.Numerics.lt_exact fa fb, ForYou.Numerics.lt_exact fb fc]
    grind
  max a b fa fb := by
    have := ForYou.ScoreBounds.rmax_float (t := b) fa
    simp only [Bridge.Machine.f64, decide_eq_true_eq]
    exact this

theorem total64 (pow : Float → Float → Float) : Total (Bridge.Machine.f64 pow) :=
  ⟨(Bridge.Machine.totals_float pow).swap, fun a b c => by
    simpa only [bne_iff_ne] using (Bridge.Machine.totals_float pow).trans a b c⟩

/-- `f64` arithmetic and the cast. Everything else from outside stays arbitrary. -/
structure Binary64 (W : World Float) (pow : Float → Float → Float) : Prop where
  fm : W.fm = Bridge.Machine.f64 pow
  cast : W.toUsize = toUsize64
  slot : ∀ t lo hi, lo < hi → lo ≤ W.slot t lo hi ∧ W.slot t lo hi < hi

theorem Binary64.laws {W : World Float} {pow} (b : Binary64 W pow) : Laws W where
  total := b.fm ▸ total64 pow
  slot := b.slot
  cast x := by rw [b.cast]; have := x.toUInt64.toNat_lt; unfold toUsize64; omega

/-- With 17 scored posts or fewer, the published ratio of 0.97 leaves out at least the last one. -/
theorem cutoff_small : ∀ m < 18, toUsize64 (Float.ofScientific 97 true 2 * Float.ofInt (m : Nat)) ≤ m - 1 := by
  decide +kernel

/-- **At the published defaults a pool of 17 or fewer posts keeps every score**, whoever is lifted. -/
theorem small_pool {W : World Float} {pow} (b : Binary64 W pow) {q : Query Float} {cs : List (Post Float)} {xs : List Float}
    {o : Outcome Float} (c : Contract W (published W.fm) q cs xs o) (fin : ∀ x ∈ xs, x.isFinite = true) (few : xs.length ≤ 17) :
    o.scores = xs := by
  have fin' : ∀ x ∈ xs, W.fm.finite x = true := by rw [b.fm]; exact fin
  have n : Numbers W.fm := b.fm ▸ numbers64 pow
  cases e : o.lift with
  | none => exact List.ext_getElem? fun j => c.kept j (by simp [e])
  | some l =>
    obtain ⟨i, r⟩ := l
    obtain ⟨_, _, lo, hi, lt, ⟨post, t, _, g⟩, new⟩ := c.lifted i r e
    obtain ⟨rfl, n16⟩ := (published_rank W.fm xs.length).2 r lo hi
    have pl : placed W (published W.fm) xs i = true := by
      unfold gates at g; simp only [Bool.and_eq_true] at g; exact g.1.1.2
    have m : (order W xs).length < 18 := by
      have := List.length_filter_le (fun i => !W.fm.eq (nth W xs i) (zero W)) (List.range xs.length)
      simp only [order, List.length_mergeSort, List.length_range] at this ⊢
      omega
    have out : cutoff W (published W.fm) xs ≤ (order W xs).length - 1 := by
      have := cutoff_small _ m
      unfold cutoff
      rw [b.cast, b.fm]; exact this
    have idle := low_target_idle W b.laws.total n fin' out (r := 15) (by omega) (by omega) pl
    have fx : ∀ (ys : List Float) j, (∀ y ∈ ys, W.fm.finite y = true) → j < ys.length → W.fm.finite (nth W ys j) = true := by
      intro ys j f hj; simp only [nth, hj, List.getElem?_eq_getElem, Option.getD_some]; exact f _ (List.getElem_mem _)
    rw [n.max _ _ (fx xs i fin' lt) (fx (ranked W xs) 15 (fun y hy => fin' y ((ranked_perm W xs).mem_iff.mp hy))
      (by rw [(ranked_perm W xs).length_eq]; omega)), idle] at new
    refine List.ext_getElem? fun j => ?_
    by_cases k : i = j
    · subst k; rw [new]; simp [nth, lt]
    · exact c.kept j fun r' e' => k (by rw [e] at e'; cases e'; rfl)

/-! ## 5. The scorer that repeats the lift -/

/-- **`apply_cold_start_decisions` repeats the lift.** That scorer is in `MachineBridge.cold_on`, from its own parsed
source. If it is given the recorded ranks and the same scores, it returns the same scores. On other scores it
aims at the score at that rank in its own list. -/
theorem ranker_repeats {W : World Float} {pow} (b : Binary64 W pow) {p : Switches Float} {q : Query Float}
    {cs : List (Post Float)} {xs : List Float} {o : Outcome Float} (c : Contract W p q cs xs o)
    (cands : List (ForYou.Scoring.Cand Float))
    (marks : cands.map (·.cold_start_lift_to_rank) =
      (List.range xs.length).map fun i => o.lift.bind fun l => if l.1 = i then some l.2 else none) :
    ForYou.Scoring.coldStart cands xs = o.scores := by
  have f : ForYou.Scoring.firstLift cands = o.lift := by
    rw [ForYou.ScoreBounds.firstLift_map, marks]
    cases e : o.lift with
    | none =>
      rw [List.findSome?_eq_none_iff]
      rintro ⟨l, i⟩ hx
      have := List.mem_zipIdx_iff_getElem?.mp hx
      simp only [List.getElem?_map] at this
      cases k : (List.range xs.length)[i]? <;> simp [k] at this
      subst this; rfl
    | some l =>
      obtain ⟨i, r⟩ := l
      have lt := (c.lifted i r e).2.2.2.2.1
      have only : ∀ x ∈ ((List.range xs.length).map fun j => (some (i, r)).bind fun l => if l.1 = j then some l.2 else none).zipIdx,
          ∀ y, (fun (l : Option Nat × Nat) => l.1.map fun r => (l.2, r)) x = some y → y = (i, r) := by
        rintro ⟨l, j⟩ hx y hy
        have := List.mem_zipIdx_iff_getElem?.mp hx
        simp only [List.getElem?_map] at this
        by_cases kj : j < xs.length
        · simp only [List.getElem?_range kj, Option.map_some, Option.some.injEq, Option.bind_some] at this
          subst this
          by_cases ij : i = j
          · subst ij; simpa using hy.symm
          · simp [ij] at hy
        · rw [List.getElem?_eq_none (by simpa using Nat.not_lt.mp kj)] at this; cases this
      cases k : (((List.range xs.length).map fun j => (some (i, r)).bind fun l => if l.1 = j then some l.2 else none).zipIdx).findSome?
          fun (l, i) => l.map fun r => (i, r) with
      | some y =>
        obtain ⟨x, hx, hy⟩ := List.exists_of_findSome?_eq_some k
        rw [only x hx y hy]
      | none =>
        have := List.findSome?_eq_none_iff.mp k (some r, i) (List.mem_zipIdx_iff_getElem?.mpr (by
          simp [List.getElem?_range lt]))
        simp at this
  unfold ForYou.Scoring.coldStart
  rw [f]
  cases e : o.lift with
  | none => exact (List.ext_getElem? fun j => c.kept j (by simp [e])).symm
  | some l =>
    obtain ⟨i, r⟩ := l
    obtain ⟨_, _, _, hi, lt, _, new⟩ := c.lifted i r e
    have hr : r < xs.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
    have so : ForYou.Scoring.sortDesc xs = ranked W xs := by
      unfold ForYou.Scoring.sortDesc ranked
      rw [b.fm]
      refine mergeSort_congr fun x _ y _ => ?_
      exact ((Bridge.Machine.totals_float pow).le y x).symm
    obtain ⟨hr', g⟩ := ranked_get W hr
    rw [g, b.fm] at new
    simp only [so, List.getElem?_eq_getElem hr', List.getElem?_eq_getElem lt]
    refine List.ext_getElem? fun j => ?_
    by_cases k : i = j
    · subst k
      rw [new]
      simp only [nth, List.getElem?_eq_getElem lt, List.getElem?_set_self lt, Option.getD_some]
      rfl
    · rw [List.getElem?_set_ne k]; exact (c.kept j fun r' e' => k (by rw [e] at e'; cases e'; rfl)).symm

/-! ## 6. Examples at the published defaults

`f64`, the defaults read from `param.rs`, and a clock and sampler that do not change during the call. -/

/-- A world where `A` gives ages and `B` samples. -/
def calm (A : Nat → Option Nat) (B : Float → Float → Float) : World Float where
  fm := Bridge.Machine.f64 fun x _ => x
  toUsize := toUsize64
  age _ := A
  slot _ lo _ := lo
  betaOk a b := decide (0 < a) && decide (0 < b)
  beta _ := B
  rules _ _ := false

theorem calm64 (A B) : Binary64 (calm A B) fun x _ => x := ⟨rfl, rfl, fun _ lo _ h => ⟨Nat.le_refl lo, h⟩⟩

/-- What the parsed code returns: the scores, and the lifted post with its rank. -/
def Returns (A : Nat → Option Nat) (B : Float → Float → Float) (cs : List (Post Float)) (xs : List Float)
    (langs : Option (List String)) (ys : List Float) (lift : Option (Nat × Nat)) : Prop :=
  ∃ o t', coldStartFn (calm A B) [scorer, Query.enc { params := defaults (calm A B), understood_languages := langs },
    .list (cs.map Post.enc), flts xs] 0 = .ok (Outcome.enc o) t' ∧ o.scores.map Float.toBits = ys.map Float.toBits ∧ o.lift = lift

theorem returns {A B} {cs : List (Post Float)} {xs ys : List Float} {langs lift} (hc : cs.length = xs.length) (hn : 16 ≤ xs.length)
    (hf : Counts cs)
    (r : let o := lifted (calm A B) (published (calm A B).fm) langs cs xs 15 (agesOf A cs)
          (drawsOf (calm A B) (published (calm A B).fm) cs)
         o.scores.map Float.toBits = ys.map Float.toBits ∧ o.lift = lift) : Returns A B cs xs langs ys lift := by
  have lo : slotLo (published (calm A B).fm) xs.length = 15 := by show min 15 (min 16 xs.length) = 15; omega
  have hi : slotHi (published (calm A B).fm) xs.length = 16 := by show min 16 xs.length = 16; omega
  obtain ⟨t', run⟩ := still_run (calm A B) (calm64 A B).laws ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    (q := { params := defaults (calm A B), understood_languages := langs }) (defaults_table _) cs xs hc hf rfl rfl (by omega) 0
  rw [lo] at run
  exact ⟨_, t', run, r⟩

/-- An hour old. -/
def hour (_ : Nat) : Option Nat := some 3600000000000
/-- The mean of the Beta distribution, in place of a sample. -/
def mean (a b : Float) : Float := a / (a + b)
/-- An original post. -/
def post (id : Nat) (followers views likes : Nat) : Post Float :=
  { tweet_id := id, author_id := id, author_followers_count := some followers, view_count_on_home := some views, fav_count := some likes }
/-- An account over the follower cap. -/
def big (id : Nat) : Post Float := post id 60000 5000 50
/-- `100, 99, 98, …`. -/
def falling (n : Nat) : List Float := (List.range n).map fun i : Nat => Float.ofInt (100 - (i : Int))

/-- `List.mergeSort` does not run in the kernel, so it is replaced by the equal `fuelSort` first. -/
macro "settle" : tactic => `(tactic|
  (simp only [lifted, pick, best, eligible, gates, placed, place, cutoff, order, ranked, ForYou.ScoreBounds.sort_fuel]
   decide +kernel))

/-- Follower counts of the examples are `i32`. -/
theorem counts_of {cs : List (Post Float)}
    (h : (cs.all fun c => c.author_followers_count.all fun f => decide (-2 ^ 31 ≤ f ∧ f < 2 ^ 31)) = true) : Counts cs := by
  intro c hc f hf
  have := List.all_eq_true.mp h c hc
  simpa [hf] using this

/-- 18 posts in score order. Only the 17th is by a small account. -/
def low : List (Post Float) := (List.range 18).map fun i => if i = 16 then post i 300 40 2 else big i
/-- The same post first in the list, where the order of the others is the same. -/
def lowFirst : List (Post Float) := post 16 300 40 2 :: ((List.range 18).filter (· ≠ 16)).map big
def lowFirstScores : List Float := Float.ofInt 84 :: ((List.range 18).filter (· ≠ 16)).map fun i : Nat => Float.ofInt (100 - (i : Int))
/-- The small account already has the best post. -/
def high : List (Post Float) := (List.range 18).map fun i => if i = 0 then post i 300 40 2 else big i

/-- **Raised, but still 17th.** The 17th post gets the score of the 16th, 85. It comes later in the list, so with a
stable sort its place is still index 16, not the recorded 15. -/
theorem raised_still_17th : Returns hour mean low (falling 18) none ((falling 18).set 16 (Float.ofInt 85)) (some (16, 15)) ∧
    place (calm hour mean) (falling 18) 16 = some 16 ∧
    place (calm hour mean) ((falling 18).set 16 (Float.ofInt 85)) 16 = some 16 :=
  ⟨returns rfl (by decide) (counts_of (by decide +kernel)) (by settle), by settle, by settle⟩

/-- **Raised to 16th.** The same posts and scores. This time the small account's post comes first in the list, and it
wins the tie. -/
theorem raised_to_16th : Returns hour mean lowFirst lowFirstScores none (lowFirstScores.set 0 (Float.ofInt 85)) (some (0, 15)) ∧
    place (calm hour mean) lowFirstScores 0 = some 16 ∧
    place (calm hour mean) (lowFirstScores.set 0 (Float.ofInt 85)) 0 = some 15 :=
  ⟨returns rfl (by decide) (counts_of (by decide +kernel)) (by settle), by settle, by settle⟩

/-- **Recorded as lifted, and nothing changes.** The best post passes, it is picked, and it stays first. -/
theorem lifted_from_first : Returns hour mean high (falling 18) none (falling 18) (some (0, 15)) ∧
    place (calm hour mean) (falling 18) 0 = some 0 :=
  ⟨returns rfl (by decide) (counts_of (by decide +kernel)) (by settle), by settle⟩

/-- **The rank is not a final place.** At the published defaults the parsed code can record rank 15 for a post that
ends first, and for a raised post that ends at index 16. -/
theorem not_the_rank : ∃ cs xs ys i r, Returns hour mean cs xs none ys (some (i, r)) ∧
    ∃ k, place (calm hour mean) ys i = some k ∧ k < r := ⟨_, _, _, _, _, lifted_from_first.1, 0, lifted_from_first.2, by decide⟩
theorem not_the_rank' : ∃ cs xs ys i r, Returns hour mean cs xs none ys (some (i, r)) ∧
    ∃ k, place (calm hour mean) ys i = some k ∧ r < k := ⟨_, _, _, _, _, raised_still_17th.1, 16, raised_still_17th.2.2, by decide⟩

/-- Posts with these scores, as the selector sees them. The id is the place in the input. -/
def shown (xs : List Float) : List (Bridge.Cand Float) :=
  xs.zipIdx.map fun (x, i) => { tweet_id := i, author_id := i, score := some x }

/-- **The places above are those of X's own sort.** The parsed `Selector::sort`, with the parsed `score` of
`TopKScoreSelector`, gets the scores that the three examples return. The raised post, 16, stays 17th. The raised post, 0,
becomes 16th. The best post, 0, stays first. This is about the scores of this step. A ranker that answers replaces them. -/
theorem sorted_places (size fuel : Nat) (big : 18 < fuel) {S U : SelectorProof.SortFn Float}
    (hS : SelectorProof.StableSort S) (hU : SelectorProof.UnstableSort U) (s : Bridge.Env Float) :
    ∀ x ∈ [((falling 18).set 16 (Float.ofInt 85), List.range 18),
        (lowFirstScores.set 0 (Float.ofInt 85), (List.range 16).drop 1 ++ [0, 16, 17]),
        (falling 18, List.range 18)],
      ∃ out : List (Bridge.Cand Float), (SelectorOrder.link64 (fun x _ => x) size fuel S U).sort [.val SelectorProof.me,
          .val (.list ((shown x.1).map Bridge.Cand.enc))] s = .ok (.list (out.map Bridge.Cand.enc)) s ∧
        out.map (·.tweet_id) = x.2 := by
  intro x hx
  have n : ∀ c ∈ shown x.1, (Bridge.Machine.f64 fun x _ => x).nan (SelectorOrder.scoreOf (Bridge.Machine.f64 fun x _ => x) c) = false := by
    revert x
    decide +kernel
  have l : (shown x.1).length = 18 := by revert x; decide +kernel
  refine ⟨_, (SelectorOrder.sort_source s (SelectorOrder.f64_laws _) hS hU (SelectorOrder.score_source _ rfl) _ n
    (by rw [l]; exact big)).1, ?_⟩
  simp only [SelectorProof.descending, ForYou.ScoreBounds.sort_fuel, SelectorOrder.link64]
  revert x
  decide +kernel

/-- **With one or two passing posts the draws do not matter.** At the published defaults, for given scores and ages, the
passing post with the highest score is picked, whatever `Beta::new` and the sampler return. Likes and views still
count elsewhere. Views decide whether a post passes at all, and other steps read likes. -/
theorem two_ignore_draws (h : Laws W) {A : Nat → Option Nat} (age : ∀ t id, W.age t id = A id) {q : Query F}
    (tb : Table q.params (published W.fm)) (cs : List (Post F)) (xs : List F) (hc : cs.length = xs.length) (hf : Counts cs)
    (tp : q.topic_ids = []) (big : 16 ≤ xs.length)
    (few : (eligible W (published W.fm) q.understood_languages cs xs (agesOf A cs)).length ≤ 2) (t : Nat) :
    ∃ t', coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t = .ok (Outcome.enc
      (match best W xs (eligible W (published W.fm) q.understood_languages cs xs (agesOf A cs)) with
        | none => ⟨xs, none⟩
        | some i => ⟨xs.set i (W.fm.max (nth W xs i) (nth W (ranked W xs) 15)), some (i, 15)⟩)) t' := by
  obtain ⟨o, t', run, s⟩ := cold_start_run W h tb cs xs hc hf t
  rw [ite_eq_left ⟨tp, (published_rank W.fm xs.length).1.mpr big⟩] at s
  obtain ⟨ages, draw, rank, lo, hi, ca, _, rfl⟩ := s
  obtain ⟨rfl, _⟩ := (published_rank W.fm xs.length).2 rank lo hi
  have e : eligible W (published W.fm) q.understood_languages cs xs ages =
      eligible W (published W.fm) q.understood_languages cs xs (agesOf A cs) :=
    eligible_congr W fun i c hi => by
      obtain ⟨t, e⟩ := ca i c hi
      simp [agesOf, hi, e, age]
  refine ⟨t', ?_⟩
  rw [run]
  unfold lifted
  rw [e, draws_idle W h.total few]
  cases best W xs (eligible W (published W.fm) q.understood_languages cs xs (agesOf A cs)) <;> rfl

/-- Two small accounts: the best post and the 17th. -/
def both : List (Post Float) := (List.range 18).map fun i => if i = 0 ∨ i = 16 then post i 300 40 2 else big i

/-- **One lift for each request, and the better post takes it.** With two passing posts the draws do not matter. The best
post is picked, and the 17th is not raised. -/
theorem better_post_takes_it (B : Float → Float → Float) : Returns hour B both (falling 18) none (falling 18) (some (0, 15)) := by
  refine returns rfl (by decide) (counts_of (by decide +kernel)) ?_
  have e : eligible (calm hour B) (published (calm hour B).fm) none both (falling 18) (agesOf hour both) = [0, 16] := by
    have : eligible (calm hour mean) (published (calm hour mean).fm) none both (falling 18) (agesOf hour both) = [0, 16] := by settle
    exact this
  unfold lifted
  rw [e, draws_idle (calm hour B) (calm64 hour B).laws.total (p := published (calm hour B).fm) (e := [0, 16]) (Nat.le_refl 2)]
  have b : best (calm hour B) (falling 18) [0, 16] = some 0 := by
    have : best (calm hour mean) (falling 18) [0, 16] = some 0 := by settle
    exact this
  rw [b]
  have : ((falling 18).set 0 ((calm hour mean).fm.max (nth (calm hour mean) (falling 18) 0)
      (nth (calm hour mean) (ranked (calm hour mean) (falling 18)) 15))).map Float.toBits = (falling 18).map Float.toBits := by settle
  exact ⟨this, rfl⟩

/-- Three small accounts in a pool of 19: the best post with no likes, and two lower posts with early likes. -/
def liked : List (Post Float) := (List.range 19).map fun i =>
  if i = 0 then post i 300 150 0 else if i = 16 then post i 300 40 10 else if i = 17 then post i 300 40 8 else big i

theorem liked_pass : eligible (calm hour mean) (published (calm hour mean).fm) none liked (falling 19) (agesOf hour liked) =
    [0, 16, 17] := by settle
theorem liked_draws : (byDraw (calm hour mean) (drawsOf (calm hour mean) (published (calm hour mean).fm) liked) 16 17 = .lt) ∧
    (byDraw (calm hour mean) (drawsOf (calm hour mean) (published (calm hour mean).fm) liked) 17 0 = .lt) := by decide +kernel
theorem liked_pick : pick (calm hour mean) (published (calm hour mean).fm) (falling 19)
    (drawsOf (calm hour mean) (published (calm hour mean).fm) liked) [0, 16, 17] = some 16 := by settle
theorem liked_score : ((falling 19).set 16 ((calm hour mean).fm.max (nth (calm hour mean) (falling 19) 16)
    (nth (calm hour mean) (ranked (calm hour mean) (falling 19)) 15))).map Float.toBits =
      ((falling 19).set 16 (Float.ofInt 85)).map Float.toBits := by settle

/-- **With three passing posts, early likes can decide.** Each sample is replaced by the mean of its distribution. Then the
two posts with likes have the highest draws, and the better of them is raised. A real sample is random, so this is one
possible outcome and says nothing about how likely it is. -/
theorem likes_can_decide : Returns hour mean liked (falling 19) none ((falling 19).set 16 (Float.ofInt 85)) (some (16, 15)) := by
  refine returns rfl (by decide) (counts_of (by decide +kernel)) ?_
  have e : lifted (calm hour mean) (published (calm hour mean).fm) none liked (falling 19) 15 (agesOf hour liked)
      (drawsOf (calm hour mean) (published (calm hour mean).fm) liked) =
      ⟨(falling 19).set 16 ((calm hour mean).fm.max (nth (calm hour mean) (falling 19) 16)
        (nth (calm hour mean) (ranked (calm hour mean) (falling 19)) 15)), some (16, 15)⟩ := by
    unfold lifted
    rw [liked_pass, liked_pick]
  rw [e]
  exact ⟨liked_score, rfl⟩

/-- Another sampler, whose values are also between 0 and 1. It favours posts with few likes. -/
def rivals (a b : Float) : Float := b / (a + b)
theorem rivals_pass : eligible (calm hour rivals) (published (calm hour rivals).fm) none liked (falling 19) (agesOf hour liked) =
    [0, 16, 17] := by settle
theorem rivals_pick : pick (calm hour rivals) (published (calm hour rivals).fm) (falling 19)
    (drawsOf (calm hour rivals) (published (calm hour rivals).fm) liked) [0, 16, 17] = some 0 := by settle
theorem rivals_score : ((falling 19).set 0 ((calm hour rivals).fm.max (nth (calm hour rivals) (falling 19) 0)
    (nth (calm hour rivals) (ranked (calm hour rivals) (falling 19)) 15))).map Float.toBits = (falling 19).map Float.toBits := by settle
/-- **The same posts with other draws.** The best post is picked, although it has no likes, and no score changes. So likes
do not settle the choice. The draw does. -/
theorem draw_decides : Returns hour rivals liked (falling 19) none (falling 19) (some (0, 15)) := by
  refine returns rfl (by decide) (counts_of (by decide +kernel)) ?_
  have e : lifted (calm hour rivals) (published (calm hour rivals).fm) none liked (falling 19) 15 (agesOf hour liked)
      (drawsOf (calm hour rivals) (published (calm hour rivals).fm) liked) =
      ⟨(falling 19).set 0 ((calm hour rivals).fm.max (nth (calm hour rivals) (falling 19) 0)
        (nth (calm hour rivals) (ranked (calm hour rivals) (falling 19)) 15)), some (0, 15)⟩ := by
    unfold lifted
    rw [rivals_pass, rivals_pick]
  rw [e]
  exact ⟨rivals_score, rfl⟩

/-- **The edges of the gates.** 50,000 followers pass and 50,001 do not. 199 views pass and 200 do not. An age of exactly
two hours passes and a nanosecond more does not. A missing number never passes. -/
theorem edges (fm : FloatModel F) (c : Post F) :
    (smallAuthor (published fm) { c with author_followers_count := some 50000 } = true ∧
      smallAuthor (published fm) { c with author_followers_count := some 50001 } = false ∧
      smallAuthor (published fm) { c with author_followers_count := none } = false) ∧
    (unseen (published fm) { c with view_count_on_home := some 199 } = true ∧
      unseen (published fm) { c with view_count_on_home := some 200 } = false ∧
      unseen (published fm) { c with view_count_on_home := none } = false) ∧
    (fresh (published fm) (some 7200000000000) = true ∧ fresh (published fm) (some 7200000000001) = false ∧
      fresh (published fm) none = false) := by
  have cap : (published fm).followerCap = 50000 := rfl
  have age : (published fm).maxAgeSecs * 1000000000 = 7200000000000 := by
    rw [show (published fm).maxAgeSecs = 7200 from rfl]
  have seen : (published fm).impressions = 200 := rfl
  simp only [smallAuthor, unseen, fresh, Option.any_some, Option.any_none, cap, age, seen]
  decide

/-- **Languages.** The viewer's list has to contain the post's code. An alias is looked up in lower case, but a code that is
not an alias keeps its capitals. A post without a code passes. So does every post if the viewer's list is missing or has only
codes for posts without text. -/
theorem languages (c : Post F) :
    readable (some ["es"]) { c with language_code := some "en" } = false ∧
    readable (some ["en"]) { c with language_code := some "en" } = true ∧
    readable (some ["en"]) { c with language_code := some "EN-GB" } = true ∧
    readable (some ["en"]) { c with language_code := some "EN" } = false ∧
    readable (some ["es"]) { c with language_code := none } = true ∧
    readable (some ["und"]) { c with language_code := some "en" } = true ∧
    readable none { c with language_code := some "en" } = true := by
  simp only [readable]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **A score of exactly zero can never be lifted**, whatever the settings. -/
theorem zero_out {p : Switches F} {xs : List F} {i : Nat} (h : W.fm.eq (nth W xs i) (zero W) = true) : placed W p xs i = false := by
  have : place W xs i = none := by
    unfold place
    rw [List.idxOf?_eq_none_iff, order_mem]
    simp [h]
  simp [placed, this]
end ColdStartSelection
