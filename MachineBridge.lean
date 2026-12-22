import SourceBridge
import ScoreBounds
/-!
# The parsed Rust value model in binary64

`SourceBridge.lean` runs the Rust text of X's value model on exact numbers. `ScoreBounds.lean` bounds
the rounding error of a hand-written `f64` model. This file joins them: the same Rust text, parsed by
the kernel, is run on Lean's bit-level `Float`, and the bounds are proved for that run.

* `f64` is the evaluator's `f64`. Each operation is Lean's binary64 one. `powf` is a parameter.
* `scores_reads`: the parsed `compute_value_scores` is `Scoring.valueScores`, for any arithmetic.
* `f64_reads_source`: the same for `f64`, unless a score being ranked is NaN.
* `source_bound`: the parsed Rust run on `f64` and on exact numbers, how far apart, and in what order.
* `final_scores_f64`: `Bridge.final_scores` with `f64` in place of exact numbers.
* `lifted_bound`: the bound with cold-start lifts and bonuses, and equality of the whole ranking.
* `nan_no_ranks`, `seam_flip`: what goes wrong without two of the conditions.

All of it is for the additive mode with multipliers after the offset, author diversity on and no class
factors, which is the published setting. The meaning given to Rust is `Bridge/Semantics.lean`. It is
a definition, not proved against rustc. `notes/MachineBridge.md` lists every assumption.
-/
namespace Bridge.Machine
open Src ForYou
open ForYou.Numerics (val Approx ab)
open ForYou.Scoring (Arith Libm)
set_option autoImplicit false

/-! ## 1. The two float models -/

/-- `f64::min`: a NaN operand is ignored. -/
def rmin (a b : Float) : Float := if b < a then b else if a == a then a else b

/-- Lean's binary64 `Float` as the evaluator's `f64`. Every operation is the bit-level
one that the kernel computes. `pow` stands for `powf`, whose precision Rust does not specify. -/
def f64 (pow : Float → Float → Float) : FloatModel Float where
  lit m e := Float.ofScientific m true e
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  lt a b := decide (a < b)
  le a b := decide (a ≤ b)
  eq a b := a == b
  max := Scoring.rmax
  min := rmin
  powf := pow
  finite := Float.isFinite
  nan := Float.isNaN
  negInf := -(1 / 0)
  ofInt := Float.ofInt
  total a b := compare (Scoring.totalKey a) (Scoring.totalKey b)
  sum0 := -0.0

section
variable {α : Type} [Arith α]

/-- A float model of the evaluator and the arithmetic of `Scoring.lean` are the same. `zero` and
`one` say that `0.0` and `0`, and `1.0` and `1`, are the same number. -/
structure Reads (fm : FloatModel α) (m : Libm α) : Prop where
  lit : fm.lit = Arith.lit
  add : fm.add = Arith.add
  sub : fm.sub = Arith.sub
  mul : fm.mul = Arith.mul
  div : fm.div = Arith.div
  neg : fm.neg = Arith.neg
  lt : fm.lt = Arith.lt
  le : fm.le = Arith.le
  eq : fm.eq = Arith.beq
  max : fm.max = Scoring.rmax
  powf : fm.powf = m.pow
  finite : fm.finite = Arith.fin
  ofInt : fm.ofInt = Arith.ofInt
  sum0 : fm.sum0 = Arith.sumZero
  zero : (Arith.lit 0 1 : α) = Scoring.zero
  one : (Arith.lit 10 1 : α) = Scoring.one
  ordered : Arith.lt (Scoring.one : α) Scoring.zero = false
  less : ∀ x y : α, Arith.lt x y = (Arith.le x y && !Arith.le y x)
end

/-- Where a float that is not NaN lies: negative infinity, finite, or positive infinity. -/
def grade (a : Float) : Int :=
  match a.toModel.unpack with
  | .infinity .positive => 1
  | .infinity .negative => -1
  | _ => 0

/-- Either finite, or an infinity that the grade tells apart, or NaN. -/
theorem kinds (a : Float) : a.isNaN = true ∨ (a.isFinite = true ∧ grade a = 0) ∨
    (∃ s, a.toModel.unpack = .infinity s) := by
  have e : ∀ b : BitVec Numerics.B.numBits, a.toModel.toBits.toBitVec = b →
      a.toModel.unpack = Float.Model.UnpackedFloat.unpack Numerics.B b := fun _ h => h ▸ rfl
  have e := e _ rfl
  unfold Float.isNaN Float.Model.isNaN Float.isFinite Float.Model.isFinite grade
  rw [e]
  rcases Numerics.unpack_ok a.toModel.toBits.toBitVec with h | ⟨s, h⟩ | h
  · refine .inr (.inl ?_)
    revert h
    cases Float.Model.UnpackedFloat.unpack Numerics.B a.toModel.toBits.toBitVec <;>
      simp [Numerics.UOk, Float.Model.UnpackedFloat.isFinite]
  · exact .inr (.inr ⟨s, h⟩)
  · exact .inl (by rw [h]; rfl)

/-- Comparison of floats that are not NaN is comparison of the grade, then of the value. -/
theorem order_float {a b : Float} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (a < b ↔ grade a < grade b ∨ grade a = grade b ∧ val a < val b) ∧
    (a ≤ b ↔ grade a < grade b ∨ grade a = grade b ∧ val a ≤ val b) := by
  have ha := (kinds a).resolve_left (by simp [ha])
  have hb := (kinds b).resolve_left (by simp [hb])
  rcases ha with ⟨fa, ga⟩ | ⟨s, ha⟩ <;> rcases hb with ⟨fb, gb⟩ | ⟨t, hb⟩
  · rw [Numerics.lt_exact fa fb, Numerics.le_exact fa fb, ga, gb]; simp
  · have u := Numerics.fin_ok fa
    rw [Numerics.lt_iff, Numerics.le_iff, ga]
    simp only [grade, hb]
    revert u
    cases a.toModel.unpack <;> cases t <;>
      simp [Numerics.UOk, Float.Model.UnpackedFloat.compare]
  · have u := Numerics.fin_ok fb
    rw [Numerics.lt_iff, Numerics.le_iff, gb]
    simp only [grade, ha]
    revert u
    cases b.toModel.unpack <;> cases s <;>
      simp [Numerics.UOk, Float.Model.UnpackedFloat.compare]
  · rw [Numerics.lt_iff, Numerics.le_iff]
    simp only [grade, val, ha, hb]
    cases s <;> cases t <;> simp [Float.Model.UnpackedFloat.compare, Numerics.uval, compare]

theorem lt_float (x y : Float) :
    (Arith.lt x y : Bool) = (Arith.le x y && !(Arith.le y x : Bool)) := by
  change decide (x < y) = (decide (x ≤ y) && !decide (y ≤ x))
  by_cases h : x.isNaN = true ∨ y.isNaN = true
  · simp [Numerics.nan_unordered h]
  · have hx : x.isNaN = false := by simpa using fun e => h (.inl e)
    have hy : y.isNaN = false := by simpa using fun e => h (.inr e)
    have h1 := order_float hx hy
    have h2 := order_float hy hx
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, h1.1, h1.2, h2.2]
    grind

def floatLibm (pow : Float → Float → Float) : Libm Float := { ScoreBounds.modelF with pow }
theorem f64_reads (pow : Float → Float → Float) : Reads (f64 pow) (floatLibm pow) where
  lit := rfl
  add := rfl
  sub := rfl
  mul := rfl
  div := rfl
  neg := rfl
  lt := rfl
  le := rfl
  eq := rfl
  max := rfl
  powf := rfl
  finite := rfl
  ofInt := rfl
  sum0 := rfl
  zero := by decide +kernel
  one := by decide +kernel
  ordered := by decide +kernel
  less := lt_float

def ratLibm : Libm Rat := { ScoreBounds.modelR with pow := rat.powf }
theorem rat_reads : Reads rat ratLibm where
  lit := rfl
  add := rfl
  sub := rfl
  mul := rfl
  div := rfl
  neg := rfl
  lt := rfl
  le := rfl
  eq := rfl
  max := by
    funext a b; rw [Scoring.rmax_rat]; simp only [rat]; split <;> split <;> grind
  powf := rfl
  finite := rfl
  ofInt := rfl
  sum0 := rfl
  zero := by decide +kernel
  one := by decide +kernel
  ordered := by decide +kernel
  less := by
    intro x y; simp only [Scoring.rat_lt, Scoring.rat_le]
    by_cases h : x < y <;> simp [h] <;> grind

section
variable {α : Type} [Arith α]
/-! ## 2. Records -/

def toW (w : Weights α) : Scoring.Weights α where
  favorite := w.favorite
  reply := w.reply
  retweet := w.retweet
  photo_expand := w.photo_expand
  video_open := w.video_open
  click := w.click
  open_link := w.open_link
  profile_click := w.profile_click
  vqv := w.vqv
  share := w.share
  share_via_dm := w.share_via_dm
  share_via_copy_link := w.share_via_copy_link
  dwell := w.dwell
  quote := w.quote
  quoted_click := w.quoted_click
  quoted_vqv := w.quoted_vqv
  follow_author := w.follow_author
  post_unexplored := w.post_unexplored
  post_unexplored_include_out_of_network := w.post_unexplored_include_out_of_network
  post_video := w.post_video
  grok_analyze := w.grok_analyze
  completion := w.completion
  completion_min_video_duration_ms := w.completion_min_video_duration_ms
  not_interested := w.not_interested
  block_author := w.block_author
  mute_author := w.mute_author
  report := w.report
  not_dwelled := w.not_dwelled
  cont_dwell_time := w.cont_dwell_time
  cont_click_dwell_time := w.cont_click_dwell_time
  video_continuation := w.video_continuation
  user_video_continuation := w.user_video_continuation
  profile_visit_secs := w.profile_visit_secs
  future_time_5m := w.future_time_5m
  min_video_duration_ms := w.min_video_duration_ms
  enable_quoted_vqv_duration_check := w.enable_quoted_vqv_duration_check
  bidirectional_follow_reply_weight_boost := w.bidirectional_follow_reply_weight_boost
  bidirectional_follow_dwell_weight_boost := w.bidirectional_follow_dwell_weight_boost
  enable_author_diversity := w.enable_author_diversity
  author_diversity_decay := w.author_diversity_decay
  author_diversity_floor := w.author_diversity_floor
  oon_rescore_in_network_replies_retweets := w.oon_rescore_in_network_replies_retweets
  multiplier_pre_offset := w.multiplier_pre_offset
  multiplicative := w.multiplicative
  not_dwelled_power_exponent := w.not_dwelled_power_exponent
  not_dwelled_power_offset := w.not_dwelled_power_offset
  engage_bias := w.engage_bias

def toS (p : Scores α) : Scoring.Scores α where
  favorite_score := p.favorite_score
  reply_score := p.reply_score
  retweet_score := p.retweet_score
  photo_expand_score := p.photo_expand_score
  video_open_score := p.video_open_score
  click_score := p.click_score
  open_link_score := p.open_link_score
  profile_click_score := p.profile_click_score
  vqv_score := p.vqv_score
  share_score := p.share_score
  share_via_dm_score := p.share_via_dm_score
  share_via_copy_link_score := p.share_via_copy_link_score
  dwell_score := p.dwell_score
  quote_score := p.quote_score
  quoted_click_score := p.quoted_click_score
  quoted_vqv_score := p.quoted_vqv_score
  follow_author_score := p.follow_author_score
  not_interested_score := p.not_interested_score
  block_author_score := p.block_author_score
  mute_author_score := p.mute_author_score
  report_score := p.report_score
  not_dwelled_score := p.not_dwelled_score
  post_unexplored_score := p.post_unexplored_score
  post_video_score := p.post_video_score
  grok_analyze_score := p.grok_analyze_score
  completion_score := p.completion_score
  dwell_time := p.dwell_time
  click_dwell_time := p.click_dwell_time
  home_video_continuation_secs := p.home_video_continuation_secs
  home_profile_visit_secs := p.home_profile_visit_secs
  home_future_time_5m_secs := p.home_future_time_5m_secs

def toC (c : Inputs α) : Scoring.Cand α where
  phoenix_scores := toS c.phoenix_scores
  author_id := c.author_id
  in_network := c.in_network
  is_reply := c.is_reply
  is_retweet := c.is_retweet
  is_mutual_follow_author := c.is_mutual_follow_author
  vqv_eligible := c.vqv_eligible
  quoted_vqv_eligible := c.quoted_vqv_eligible
  min_video_duration_ms := c.min_video_duration_ms
  cold_start_lift_to_rank := c.cold_start_lift_to_rank
  weighted_score := c.weighted_score
  author_exploration_bonus := c.author_exploration_bonus
  user_video_continuation_secs := c.user_video_continuation_secs
  future_time_5m_centered_secs := c.future_time_5m_centered_secs

/-! ## 3. One post, for any arithmetic -/
variable {fm : FloatModel α} {m : Libm α}

theorem terms_reads (R : Reads fm m) (w : Weights α) (c : Inputs α) :
    terms fm w c = Scoring.weightedTerms (toW w) (toC c) := by
  have hz : fm.lit 0 1 = Scoring.zero := by rw [R.lit, R.zero]
  have ho : fm.lit 10 1 = Scoring.one := by rw [R.lit, R.one]
  have ht : ∀ s x, term fm s x = Scoring.apply s x := by
    intro s x; rw [term, hz, R.mul]; rfl
  have hp : ∀ a b, prod fm a b = Scoring.product a b := by
    intro a b; cases a <;> cases b <;> simp [prod, Scoring.product, R.mul]
  have hb : ∀ x y, boosted fm c x y = if !Arith.beq y Scoring.zero && Scoring.boostEligible (toC c)
      then Arith.add x y else x := by
    intro x y; rw [boosted, hz, R.eq, R.add]; rfl
  have hf : futureTerm fm w c = Scoring.futureTerm (toW w) (toC c) := by
    simp only [futureTerm, ht, hz, R.finite]; rfl
  have hc : completion fm w c = Scoring.completionOf (toW w) (toC c) := by
    have h : ∀ (o : Option α) (ms : Option Int) (k : Int),
        (match o, ms with
          | some p, some ms => if Arith.fin p && decide (k < ms) then
              let x := if Arith.lt p Scoring.zero then Scoring.zero else p
              if Arith.lt Scoring.one x then Scoring.one else x
            else Scoring.zero
          | _, _ => Scoring.zero) =
        match o with
          | some p => if Arith.fin p && ms.any (· > k) then Scoring.clamp p Scoring.zero Scoring.one
            else Scoring.zero
          | none => (Scoring.zero : α) := by
      intro o ms k
      cases o <;> cases ms <;> simp [Scoring.clamp]
      split
      · split <;> simp [R.ordered]
      · rfl
    simp only [completion, hz, ho, R.finite, R.lt]
    exact h _ _ _
  simp only [terms, ht, hp, hz, ho, hf, hc, replyWeight, dwellWeight, hb, R.mul, R.add]
  rfl

theorem raw_reads (R : Reads fm m) (w : Weights α) (c : Inputs α) :
    weightedSum fm w c = Scoring.weightedScore (toW w) (toC c) := by
  rw [weightedSum, terms_reads R, R.add, R.sum0]; rfl

theorem offTotal_reads (R : Reads fm m) (w : Weights α) :
    offTotal fm w = Scoring.offsetTotalSum (toW w) := by
  simp only [offTotal, positive, multNegative, negative, R.add, R.neg]; rfl
theorem offNegative_reads (R : Reads fm m) (w : Weights α) :
    offNegative fm w = Scoring.offsetNegativeSum (toW w) := by
  simp only [offNegative, multNegative, negative, R.add, R.neg]; rfl

theorem offset_reads (R : Reads fm m) (w : Weights α) (x : α) :
    offsetSpec fm w x = Scoring.offsetScore x (toW w) := by
  simp only [offsetSpec, offTotal_reads R, offNegative_reads R, R.lit, R.zero, R.eq, R.max, R.lt,
    R.add, R.mul, R.div]; rfl
theorem unoffset_reads (R : Reads fm m) (w : Weights α) (x : α) :
    unoffsetSpec fm w x = Scoring.unoffsetScore x (toW w) := by
  simp only [unoffsetSpec, offTotal_reads R, offNegative_reads R, R.lit, R.zero, R.eq, R.lt,
    R.sub, R.mul, R.div]; rfl

theorem bonus_reads (R : Reads fm m) (w : Weights α) (x b : α) :
    withBonus fm w x b = Scoring.addBonus x b (toW w) := by
  simp only [withBonus, offset_reads R, unoffset_reads R, R.lit, R.zero, R.eq, R.add]; rfl

theorem weighted_reads (R : Reads fm m) (w : Weights α) (c : Inputs α)
    (hw : w.multiplicative = false) :
    weightedF fm w c = Scoring.baseWeighted m (toW w) (toC c) := by
  have h : (toW w).multiplicative = false := hw
  simp only [weightedF, Scoring.baseWeighted, Scoring.fuseHeads, h, offset_reads R, raw_reads R]
  show Option.getD c.weighted_score _ = _
  cases hc : c.weighted_score <;> simp [toC, hc]

theorem base_reads (R : Reads fm m) (w : Weights α) (c : Inputs α)
    (hw : w.multiplicative = false) :
    baseF fm w c = Scoring.addBonus (Scoring.baseWeighted m (toW w) (toC c))
      (toC c).author_exploration_bonus (toW w) := by
  rw [baseF, bonus_reads R, weighted_reads R w c hw]; rfl

theorem diversity_reads (R : Reads fm m) (w : Weights α) (k : Nat) :
    diversityF fm w k = Scoring.diversityMultiplier m (toW w).author_diversity_decay
      (toW w).author_diversity_floor k := by
  simp only [diversityF, R.lit, R.one, R.powf, R.ofInt, R.add, R.sub, R.mul]; rfl

theorem oon_reads (w : Weights α) (c : Inputs α) :
    oonSpec w c = Scoring.oonApplies (toW w) (toC c) := by
  simp only [oonSpec, Scoring.oonApplies, toC, toW]
  cases c.in_network with
  | none => rfl
  | some b => cases b <;> rfl

/-! ## 4. Author ranks, when the scores can be sorted

`Pool.lean` asks for a comparison that is a total preorder on every value. `f64` has none, because
NaN ties with everything. Here the condition is only about the scores being sorted. -/

/-- The scores of this list are totally preordered. `f64` scores are if none is NaN. -/
def SortableOn (fm : FloatModel α) (xs : List α) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, fm.le x x = true ∧ (fm.le x y = true ∨ fm.le y x = true) ∧
    (fm.le x y = true → fm.le y z = true → fm.le x z = true)

omit [Arith α] in
theorem scoreCmp_gt (fm : FloatModel α) (x y : Nat × α) :
    (scoreCmp fm x y != .gt) = !(fm.le x.2 y.2 && !fm.le y.2 x.2) := by
  simp only [scoreCmp, partialCmp]
  cases fm.le y.2 x.2 <;> cases fm.le x.2 y.2 <;> rfl

omit [Arith α] in
theorem scoreCmp_swap (fm : FloatModel α) (x y : Nat × α) :
    scoreCmp fm y x = (scoreCmp fm x y).swap := by
  simp only [scoreCmp, partialCmp]
  cases fm.le y.2 x.2 <;> cases fm.le x.2 y.2 <;> rfl

omit [Arith α] in
/-- `sort_by` on a list that the comparator orders. -/
theorem sortV_on {β : Type} (e : β → Val α) (c : Val α → Val α → Option Ordering)
    (k : β → β → Ordering) (h : ∀ a b, c (e a) (e b) = .some (k a b))
    (sw : ∀ a b, k b a = (k a b).swap) (l : List β)
    (tr : ∀ a ∈ l, ∀ b ∈ l, ∀ d ∈ l, (k a b != .gt) = true → (k b d != .gt) = true →
      (k a d != .gt) = true) :
    sortV c (l.map e) = .some ((l.mergeSort fun a b => k a b != .gt).map e) := by
  have t : totalOn c (l.map e) = true := by
    simp only [totalOn, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp, h]
    refine ⟨fun a _ b _ => ⟨rfl, by rw [sw a b, Option.map_some]; exact beq_self_eq_true _⟩,
      fun a ha b hb d hd => ?_⟩
    have := tr a ha b hb d hd
    revert this
    generalize k a b = x; generalize k b d = y; generalize k a d = z
    cases x <;> cases y <;> cases z <;> decide
  rw [sortV, t]
  simp only [ite_true, Option.some.injEq]
  refine (List.map_mergeSort fun a _ b _ => ?_).symm
  rw [h]
  cases k a b <;> rfl

omit [Arith α] in
theorem cmp_trans {fm : FloatModel α} {xs : List α} (hs : SortableOn fm xs) :
    ∀ a ∈ xs.zipIdx.map (fun x => (x.2, x.1)), ∀ b ∈ xs.zipIdx.map (fun x => (x.2, x.1)),
      ∀ d ∈ xs.zipIdx.map (fun x => (x.2, x.1)), (scoreCmp fm a b != .gt) = true →
        (scoreCmp fm b d != .gt) = true → (scoreCmp fm a d != .gt) = true := by
  have m : ∀ a ∈ xs.zipIdx.map (fun x => (x.2, x.1)), a.2 ∈ xs := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact List.fst_mem_of_mem_zipIdx hp
  intro a ha b hb d hd
  simp only [scoreCmp_gt]
  have h1 := hs _ (m a ha) _ (m b hb) _ (m d hd)
  have h2 := hs _ (m d hd) _ (m b hb) _ (m a ha)
  have h3 := hs _ (m b hb) _ (m a ha) _ (m d hd)
  have h4 := hs _ (m b hb) _ (m d hd) _ (m a ha)
  have h5 := hs _ (m a ha) _ (m d hd) _ (m b hb)
  have h6 := hs _ (m d hd) _ (m a ha) _ (m b hb)
  revert h1 h2 h3 h4 h5 h6
  cases fm.le a.2 b.2 <;> cases fm.le b.2 a.2 <;> cases fm.le b.2 d.2 <;> cases fm.le d.2 b.2 <;>
    cases fm.le a.2 d.2 <;> cases fm.le d.2 a.2 <;> simp

omit [Arith α] in
/-- `author_pool_counts`, with the sort specified for these scores only. The proof is that of
`Bridge.pool_eq`, with a weaker condition on the sort. -/
theorem pool_on (fm : FloatModel α) (authors : List Nat) (scores : List α)
    (hs : SortableOn fm scores)
    (hl : scores.length = authors.length) (hn : ∀ a, authors.count a < 128) (s : Env α) :
    poolFn fm [.val (.list (authors.map u64)), .val (.list (scores.map .flt))] s =
      .ok (.list ((List.range authors.length).map fun i =>
        litV (rankIn authors (scoreOrder fm scores) i))) s := by
  have he : ((scores.map (Val.flt (F := α))).zipIdx.map fun x => Val.tup [usz x.2, x.1]) =
      (scores.zipIdx.map fun x => (x.2, x.1)).map pairS := by
    rw [List.zipIdx_map, List.map_map, List.map_map]; rfl
  simp [poolFn, rust, authorPoolCounts]
  rw [he, mapF_eq _ pairS id pairS]
  · simp only [Res.lazy, bind_ok, List.map_id]
    simp [rust, -List.map_map]
    rw [sortV_on pairS _ (scoreCmp fm) (by
      intro a b
      simp [cmpOf, rust, pairS, scoreCmp]
      cases partialCmp fm b.2 a.2 <;> simp [rust]) (scoreCmp_swap fm) _ (cmp_trans hs)]
    generalize ho : (scores.zipIdx.map fun x => (x.2, x.1)).mergeSort _ = ord
    simp [rust, -List.map_map]
    simp only [show (usz authors.length : Val α) = .int .usize (authors.length : Int) from rfl]
    simp [rust, -List.map_map]
    have hp : (ord.map (·.1)).Perm (List.range authors.length) := by
      rw [← ho, ← hl]; exact order_perm fm scores
    have hm : scoreOrder fm scores = ord.map (·.1) := by rw [← ho]; rfl
    rw [show [("author_counts", Val.map []),
        ("counts", Val.list (List.replicate authors.length (Val.int IntTy.u32 0))),
        ("indexed", Val.list (ord.map pairS)), ("ordering_scores", Val.list (scores.map Val.flt)),
        ("author_ids", Val.list (authors.map u64))] =
        poolEnv authors scores ord (List.replicate authors.length .none, []) by
          simp [poolEnv, countV],
      forLoop_inv (st := poolEnv authors scores ord) (step := fun t x => poolStep authors t x.1)
        (Inv := PoolInv authors (ord.map (·.1)))]
    · have hf := pool_fold authors (ord.map (·.1)) [] (List.replicate authors.length .none, [])
        (by simpa using hp.nodup_iff.mpr List.nodup_range) (by simp) (by simp [countOf]) (by simp)
      rw [List.foldl_map] at hf
      generalize ord.foldl (fun t x => poolStep authors t x.1) _ = r at hf
      simp [rust, poolEnv, hm]
      apply List.ext_getElem (by simpa using hf.1)
      intro i h1 h2
      have hi : i < authors.length := by simpa using h2
      have h3 := hf.2 i (by simpa using hp.mem_iff.mpr (List.mem_range.mpr hi)) hi
      rw [List.nil_append] at h3
      rw [List.getElem_map, List.getElem_map, List.getElem_range,
        (List.getElem?_eq_some_iff.mp h3).2]
      rfl
    · intro t x l ⟨h1, done, h2, h3⟩
      have hx : x.1 < authors.length := by
        apply List.mem_range.mp; rw [← hp.mem_iff, ← h2]; simp
      have hc : countOf t.2 authors[x.1] + 1 < 128 := by
        have h4 := author_total authors _ hp authors[x.1]
        have h5 := hn authors[x.1]
        rw [← h2, List.filter_append, List.length_append, List.map_cons, List.filter_cons] at h4
        simp [hx] at h4
        rw [h3]; omega
      refine ⟨?_, by simpa [poolStep] using h1, done ++ [x.1], by simp [← h2], ?_⟩
      · simp [rust, poolEnv, pairS, hx, h1, poolStep, succ_litV _ _ _ hc, countV]
      · intro a
        simp only [poolStep, countOf_upsert, h3, List.filter_append, List.length_append]
        by_cases h : authors[x.1]?.getD 0 = a
        · subst h; simp
        · simp [h]
    · exact ⟨by simp, [], by simp, by simp [countOf]⟩
  · intro x _; simp [rust, pairS]

omit [Arith α] in
/-- `Bridge.multipliers_eq` under the weaker condition. -/
theorem multipliers_on (fm : FloatModel α) (w : Weights α) (o : α) (a b : Val α)
    (cs : List (Inputs α)) (scores : List α) (hs : SortableOn fm scores)
    (hl : scores.length = cs.length)
    (hn : ∀ a, (cs.map (·.author_id)).count a < 128) (he : w.enable_author_diversity = true) (s : Env α) :
    multipliersFn fm [.val w.enc, .val (ctxV o a b), .val (.list (cs.map Inputs.enc)),
      .val (.list (scores.map .flt))] s =
      .ok (.list (cs.zipIdx.map fun x =>
        mulV (diversityF fm w (rankIn (cs.map (·.author_id)) (scoreOrder fm scores) x.2))
          (if oonSpec w x.1 then o else fm.lit 10 1))) s := by
  have ho : ∀ c s, oonFn fm [.val w.enc, .val c.enc] s = .ok (.bool (oonSpec w c)) s :=
    oon_eq fm w
  have hd : ∀ d f e s, diversityFn fm [.val (.flt d), .val (.flt f), .val (.flt e)] s = _ :=
    diversity_eq fm
  have hp := fun s => pool_on fm (cs.map (·.author_id)) scores hs (by simpa using hl) hn s
  simp [multipliersFn, rust, postFusionMultipliers, ctxV, he, boolV]
  rw [mapF_eq _ Inputs.enc (·.author_id) u64]
  · simp only [Res.lazy, bind_ok]
    generalize hr : rankIn (cs.map (·.author_id)) (scoreOrder fm scores) = r at hp ⊢
    have hm : (List.range (cs.map (·.author_id)).length).map (fun i => (litV (r i) : Val α)) =
        ((List.range cs.length).map r).map litV := by simp
    rw [hm] at hp
    simp [rust, hp, -List.map_map]
    rw [mapF_eq _ litV (diversityF fm w) .flt]
    · simp only [Res.lazy, bind_ok]
      simp [rust, -List.map_map]
      rw [zip_enc, mapF_eq _ (fun x : Inputs α × α => Val.tup [x.1.enc, .flt x.2])
        (fun x => (x.2, if oonSpec w x.1 then o else fm.lit 10 1)) (fun x => mulV x.1 x.2)]
      · simp only [Res.lazy, bind_ok]
        simp [rust, -List.map_map]
        apply List.ext_getElem (by simp)
        intro i _ _
        simp
      · intro x _
        simp [rust, ho, mulV]
    · intro k _
      simp [rust, litV, hd, diversityF]
  · intro c _; simp [rust]
end

section
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}
/-! ## 5. Cold start and the whole function -/

/-- `total_cmp` orders every value, NaN included, as `Scoring.lean` says. -/
structure Totals (fm : FloatModel α) : Prop where
  le : ∀ a b, (fm.total a b != .gt) = Arith.totalLe a b
  swap : ∀ a b, fm.total b a = (fm.total a b).swap
  trans : ∀ a b d, (fm.total a b != .gt) = true → (fm.total b d != .gt) = true →
    (fm.total a d != .gt) = true

omit [Arith α] in
theorem findMap_eq {β γ : Type} (f : Fun α) (e : β → Val α) (g : β → Option γ) (d : γ → Val α)
    (s : Env α) (xs : List β) (h : ∀ x ∈ xs, f [e x] s = .ok (optV d (g x)) s) :
    findMapF f (xs.map e) s = .ok (optV d (xs.findSome? g)) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, findMapF, h x (by simp), bind_ok, List.findSome?_cons]
    cases g x with
    | none => exact ih fun y hy => h y (by simp [hy])
    | some y => rfl

/-- Index and target rank, as the closure in `apply_cold_start_decisions` pairs them. -/
def liftV (p : Nat × Nat) : Val α := .tup [usz p.1, usz p.2]

omit [Arith α] in
theorem u32_usize (fm : FloatModel α) (n : Nat) (h : n < 2 ^ 32) :
    castV fm "usize" (u32V n) = .some (usz n) := by
  simp [castV, u32V, intTyOf, wrap, IntTy.lo, IntTy.hi, usz]
  omega

omit [Arith α] in
@[rust] theorem rd_u32V (fm : FloatModel α) (s : Env α) (n : Nat) :
    rd fm s (u32V n) = .some (u32V n) := rfl

theorem firstLift_eq (cs : List (Inputs α)) :
    Scoring.firstLift (cs.map toC) =
      cs.zipIdx.findSome? fun x => x.1.cold_start_lift_to_rank.map fun r => (x.2, r) := by
  rw [Scoring.firstLift, List.zipIdx_map, List.findSome?_map]; rfl

/-- `apply_cold_start_decisions`, with or without a post to lift. -/
theorem cold_on (R : Reads fm m) (T : Totals fm) (xs : List α) (cs : List (Inputs α))
    (hl : xs.length = cs.length)
    (hr : ∀ c ∈ cs, ∀ r, c.cold_start_lift_to_rank = .some r → r < 2 ^ 32) (s : Env α) :
    coldFn fm [.val (.list (xs.map .flt)), .val (.list (cs.map Inputs.enc))] s =
      .ok (.list ((Scoring.coldStart (cs.map toC) xs).map .flt)) s := by
  have he : (cs.map Inputs.enc).zipIdx.map (fun x => Val.tup [usz x.2, x.1]) =
      cs.zipIdx.map fun x => .tup [usz x.2, x.1.enc] := by
    rw [List.zipIdx_map, List.map_map]; rfl
  simp [coldFn, rust, applyColdStart]
  rw [he, findMap_eq _ _ (fun x : Inputs α × Nat => x.1.cold_start_lift_to_rank.map fun r => (x.2, r))
    liftV, ← firstLift_eq]
  · rw [Scoring.coldStart]
    have hi : ∀ i r, Scoring.firstLift (cs.map toC) = .some (i, r) → i < xs.length := by
      intro i r h
      rw [firstLift_eq] at h
      obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      cases h
      rw [hl]; exact List.snd_lt_of_mem_zipIdx hx
    cases h : Scoring.firstLift (cs.map toC) with
    | none => simp [rust]
    | some p =>
      obtain ⟨i, r⟩ := p
      have hi := hi i r h
      by_cases hr : r < xs.length
      · simp [rust, liftV, hr]
        rw [sortV_map Val.flt _ (fun a b => fm.total b a) (by
          intro a b; simp [cmpOf, rust]) (fun a b => T.swap b a)
          (fun a b d h1 h2 => T.trans d b a h2 h1)]
        have hz : (xs.mergeSort fun a b => fm.total b a != .gt) = Scoring.sortDesc xs := by
          rw [Scoring.sortDesc]; congr 1; funext a b; exact T.le b a
        have hr' : r < (Scoring.sortDesc xs).length := by simpa [Scoring.sortDesc] using hr
        simp only [hz]
        simp [rust, hi, hr', R.max]
      · simp [rust, liftV, hr, Scoring.sortDesc]
  · intro x hx
    have h := hr x.1 (List.fst_mem_of_mem_zipIdx hx)
    cases hc : x.1.cold_start_lift_to_rank with
    | none => simp [rust, hc]
    | some r => simp [rust, hc, u32_usize fm r (h r hc), liftV]

/-! ### Author counts are the ranks -/

theorem order_reads (R : Reads fm m) (xs : List α) :
    (Scoring.descOrder xs).map (·.2) = scoreOrder fm xs := by
  rw [scoreOrder, Scoring.descOrder,
    ← List.map_mergeSort (r := fun a b : α × Nat => !Arith.lt a.1 b.1)
      (f := fun x : α × Nat => (x.2, x.1)), List.map_map]
  · rfl
  · intro a _ b _
    rw [scoreCmp_gt, R.less, R.le]

omit [Arith α] in
theorem count_lookup (authors : List Nat) (i : Nat) (l : List (α × Nat)) (passed : List Nat)
    (h : i ∈ l.map (·.2)) :
    (Scoring.countAuthors authors passed l).lookup i =
      .some (passed.count (authors[i]?.getD 0) + (((l.map (·.2)).takeWhile (· != i)).filter
        fun j => authors[j]?.getD 0 == authors[i]?.getD 0).length) := by
  induction l generalizing passed with
  | nil => simp at h
  | cons x l ih =>
    simp only [Scoring.countAuthors, List.lookup_cons, List.map_cons, List.takeWhile_cons]
    by_cases e : i = x.2
    · subst e; simp
    · have e1 : (i == x.2) = false := by simpa using e
      have e2 : (x.2 != i) = true := by simpa using fun q => e q.symm
      rw [e1, e2, ih _ (by simpa [e] using h)]
      simp only [ite_true, List.count_cons, List.filter_cons]
      split <;> simp <;> omega

theorem counts_reads (R : Reads fm m) (authors : List Nat) (xs : List α)
    (hl : xs.length = authors.length) :
    Scoring.authorPoolCounts authors xs =
      (List.range authors.length).map (rankIn authors (scoreOrder fm xs)) := by
  rw [Scoring.authorPoolCounts]
  apply List.map_congr_left
  intro i hi
  have hm : i ∈ (Scoring.descOrder xs).map (·.2) := by
    rw [order_reads R, (order_perm fm xs).mem_iff, hl]; exact hi
  rw [count_lookup _ _ _ _ hm, order_reads R, rankIn]
  simp

/-! ### `compute_value_scores` -/

/-- The network weight of the query, without class factors. -/
def ctxS (o : α) : Scoring.Ctx α := { effective_oon_weight := o }

/-- The scores before cold start, in the terms of `Scoring.lean`. -/
def basesS (m : Libm α) (w : Weights α) (cs : List (Inputs α)) : List α :=
  cs.map fun c => Scoring.addBonus (Scoring.baseWeighted m (toW w) (toC c))
    c.author_exploration_bonus (toW w)

omit [Arith α] in
/-- `compute_value_scores_with_adjustment` in the default mode. The proof is that of
`Bridge.adjusted_eq`, with the weaker condition on the sort. -/
theorem adjusted_on (h01 : UnitOrdered fm)
    (mult : List (Arg α) → Env α → Res α (Val α))
    (w : Weights α) (o : α) (cs : List (Inputs α)) (f : Fun α) (b : Bool) (adj : List α)
    (hs : SortableOn fm adj)
    (s : Env α) (hw : w.multiplicative = false) (hp : w.multiplier_pre_offset = false)
    (he : w.enable_author_diversity = true)
    (hf : f [.list ((cs.map (baseF fm w)).map .flt)] s = .ok (.list (adj.map .flt)) s)
    (hl : adj.length = cs.length) (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    callFn (scoresCtx fm mult) "Self" scoresWithAdjustment
      [.val w.enc, .val (plainCtx o), .val (.list (cs.map Inputs.enc)), .fn b f] s =
    .ok (.struct "ValueScores"
      [("weighted", .list ((cs.map (weightedF fm w)).map .flt)),
       ("scores", .list ((adj.zip cs).zipIdx.map fun x =>
         .flt (finalF fm w o cs adj x.2 x.1.2 x.1.1)))]) s := by
  simp [scoresCtx, rust, scoresWithAdjustment]
  rw [mapF_eq _ Inputs.enc (weightedF fm w) .flt]
  · simp only [Res.lazy, bind_ok]
    rw [ite_eq_right (by simp [Weights.enc, plainCtx, ctxV])]
    simp [rust, hp, -List.map_map]
    rw [zip_enc, mapF_eq _ (fun x : α × Inputs α => Val.tup [.flt x.1, x.2.enc])
      (fun x => withBonus fm w x.1 x.2.author_exploration_bonus) .flt]
    · simp only [Res.lazy, bind_ok]
      have hz : ((cs.map (weightedF fm w)).zip cs).map
          (fun x => withBonus fm w x.1 x.2.author_exploration_bonus) = cs.map (baseF fm w) := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp [baseF]
      rw [hz]
      have hm := fun s => multipliers_on fm w o .none .none cs adj hs hl hn he s
      have hd : (cs.zipIdx.map fun x =>
          mulV (diversityF fm w (rankIn (cs.map (·.author_id)) (scoreOrder fm adj) x.2))
            (if oonSpec w x.1 then o else fm.lit 10 1)) = (pairsM fm w o cs adj).map pairM := by
        simp [pairsM, pairM]
      simp only [hd, show ctxV o .none .none = plainCtx o from rfl] at hm
      simp [rust, hf, hm, -List.map_map]
      rw [zip_enc Val.flt pairM, List.zipWith_map, zip_enc (fun p : α × (α × α) => Val.tup [.flt p.1, pairM p.2]) Inputs.enc,
        mapF_eq _ (fun x : (α × (α × α)) × Inputs α => Val.tup [.tup [.flt x.1.1, pairM x.1.2], x.2.enc])
        (fun x => fm.mul (fm.mul x.1.1 x.1.2.1) x.1.2.2) .flt]
      · simp only [Res.lazy, bind_ok]
        simp [rust, -List.map_map]
        refine ⟨by simp, ?_⟩
        apply List.ext_getElem (by simp [pairsM])
        intro i h1 h2
        simp [pairsM, finalF]
      · intro x _
        have hc := fun s => class_eq fm w o x.2 x.1.1 hw s
        simp only [show ctxV o .none .none = plainCtx o from rfl] at hc
        simp [rust, hc]
    · intro x _
      simp [rust, bonus_eq]
  · intro c _
    cases h : c.weighted_score <;>
      simp [rust, h, hw, boolV, fuseFn_eq fm h01 mult w c hw, weightedF]

/-- `ValueScores`. -/
def outV (o : Scoring.Out α) : Val α := .struct "ValueScores"
  [("weighted", .list (o.weighted.map .flt)), ("scores", .list (o.scores.map .flt))]

/-- What the default mode returns for base scores `adj` after cold start. -/
def formV (fm : FloatModel α) (w : Weights α) (o : α) (cs : List (Inputs α)) (adj : List α) :
    Val α := .struct "ValueScores"
  [("weighted", .list ((cs.map (weightedF fm w)).map .flt)),
   ("scores", .list ((adj.zip cs).zipIdx.map fun x =>
     .flt (finalF fm w o cs adj x.2 x.1.2 x.1.1)))]

/-- The parsed `compute_value_scores` as a formula over the evaluator's operations. -/
theorem scores_form (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm)
    (mult : List (Arg α) → Env α → Res α (Val α))
    (w : Weights α) (o : α) (cs : List (Inputs α))
    (hw : w.multiplicative = false) (hp : w.multiplier_pre_offset = false)
    (he : w.enable_author_diversity = true)
    (hs : SortableOn fm (Scoring.coldStart (cs.map toC) (basesS m w cs)))
    (hr : ∀ c ∈ cs, ∀ r, c.cold_start_lift_to_rank = .some r → r < 2 ^ 32)
    (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    run (scoresFnCtx fm mult) computeValueScores
      [w.enc, plainCtx o, .list (cs.map Inputs.enc)] =
    .some (formV fm w o cs (Scoring.coldStart (cs.map toC) (basesS m w cs))) := by
  have hb : cs.map (baseF fm w) = basesS m w cs :=
    List.map_congr_left fun c _ => base_reads R w c hw
  generalize ha : Scoring.coldStart (cs.map toC) (basesS m w cs) = adj at hs ⊢
  have hl : adj.length = cs.length := by
    rw [← ha, Scoring.cold_start_length]; simp [basesS]
  have h := fun f b s hf => adjusted_on h01 mult w o cs f b adj hs s hw hp he hf hl hn
  simp [run, scoresFnCtx, rust, computeValueScores]
  rw [adjustedFn, h]
  · simp [rust, formV]
  · rw [hb]
    have hc := fun s => cold_on R T (basesS m w cs) cs (by simp [basesS]) hr s
    rw [ha] at hc
    simp [rust, hc, -List.map_map]

/-- Without class factors the adjusted score is two products. -/
theorem post_plain (w : Weights α) (o : α) (c : Inputs α) (hw : w.multiplicative = false) (s d n : α) :
    Scoring.postOffset (toW w) (ctxS o) s (toC c) ⟨d, n⟩ = Arith.mul (Arith.mul s d) n := by
  have h : (toW w).multiplicative = false := hw
  simp only [Scoring.postOffset, Scoring.classFactorScore, h, ctxS, Bool.false_eq_true, ite_false]
  cases (toC c).in_network with
  | none => rfl
  | some b => cases b <;> rfl

/-- `Scoring.valueScores` is the same formula. -/
theorem value_form (R : Reads fm m) (w : Weights α) (o : α) (cs : List (Inputs α))
    (hw : w.multiplicative = false) (hp : w.multiplier_pre_offset = false)
    (he : w.enable_author_diversity = true) :
    outV (Scoring.valueScores m (toW w) (ctxS o) (cs.map toC)) =
      formV fm w o cs (Scoring.coldStart (cs.map toC) (basesS m w cs)) := by
  generalize ha : Scoring.coldStart (cs.map toC) (basesS m w cs) = adj
  have hl : adj.length = cs.length := by
    rw [← ha, Scoring.cold_start_length]; simp [basesS]
  have e1 : (toW w).multiplier_pre_offset = false := hp
  have e3 : (toW w).enable_author_diversity = true := he
  have e4 : List.zipWith (fun s (c : Scoring.Cand α) =>
      Scoring.addBonus s c.author_exploration_bonus (toW w))
      ((cs.map toC).map (Scoring.baseWeighted m (toW w))) (cs.map toC) = basesS m w cs := by
    apply List.ext_getElem (by simp [basesS])
    intro i _ _; simp [basesS, toC]
  simp only [Scoring.valueScores, Scoring.valueScoresWith, e1, Bool.false_eq_true, ite_false, e4,
    ha, outV, formV]
  have e5 : (cs.map toC).map (·.author_id) = cs.map (·.author_id) := by
    rw [List.map_map]; rfl
  have e6 : ((cs.map toC).map (Scoring.baseWeighted m (toW w))) = cs.map (weightedF fm w) := by
    rw [List.map_map]; exact List.map_congr_left fun c _ => (weighted_reads R w c hw).symm
  rw [e6]
  congr 5
  rw [Scoring.multipliers, e3]
  simp only [ite_true, e5, counts_reads R _ _ (show adj.length = (cs.map (·.author_id)).length by
    simpa using hl)]
  apply List.ext_getElem (by simp [Scoring.zip3, hl])
  intro i h1 h2
  have hi : i < cs.length := by simpa [hl] using h2
  simp only [Scoring.zip3, List.getElem_map, List.getElem_zipWith, List.getElem_zip,
    List.getElem_zipIdx, List.getElem_range, post_plain w o _ hw, Nat.zero_add]
  simp only [finalF, R.mul, diversity_reads R, oon_reads, R.lit, R.one]
  rfl

/-- **The parsed `compute_value_scores` is `Scoring.valueScores`**, for any arithmetic, in the
additive mode with author diversity on. Bonuses, cached scores, unknown network membership and a
cold-start lift are all allowed. `hs` asks that the scores being ranked can be ordered. `hn` is a
limit of the evaluator, not of upstream: see `litV`. -/
theorem scores_reads (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm)
    (mult : List (Arg α) → Env α → Res α (Val α))
    (w : Weights α) (o : α) (cs : List (Inputs α))
    (hw : w.multiplicative = false) (hp : w.multiplier_pre_offset = false)
    (he : w.enable_author_diversity = true)
    (hs : SortableOn fm (Scoring.coldStart (cs.map toC) (basesS m w cs)))
    (hr : ∀ c ∈ cs, ∀ r, c.cold_start_lift_to_rank = .some r → r < 2 ^ 32)
    (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    run (scoresFnCtx fm mult) computeValueScores
      [w.enc, plainCtx o, .list (cs.map Inputs.enc)] =
    .some (outV (Scoring.valueScores m (toW w) (ctxS o) (cs.map toC))) := by
  rw [scores_form R T h01 mult w o cs hw hp he hs hr hn, value_form R w o cs hw hp he]
end

/-! ## 6. Binary64 -/

/-- Finite scores, and infinite ones, can be sorted. NaN cannot. -/
theorem sortable_float (pow : Float → Float → Float) (xs : List Float)
    (h : ∀ x ∈ xs, x.isNaN = false) : SortableOn (f64 pow) xs := by
  intro x hx y hy z hz
  simp only [f64, decide_eq_true_iff, (order_float (h x hx) (h y hy)).2, (order_float (h y hy) (h x hx)).2,
    (order_float (h x hx) (h x hx)).2, (order_float (h y hy) (h z hz)).2, (order_float (h x hx) (h z hz)).2]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem sortable_rat (xs : List Rat) : SortableOn rat xs := by
  intro x _ y _ z _
  simp only [rat, decide_eq_true_iff]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- NaN compares with nothing, not even itself, so this is not true of every list of floats.
`nan_no_ranks` shows what the parsed code then does. -/
theorem nan_not_sortable (pow : Float → Float → Float) (n : Float) (xs : List Float)
    (hn : n.isNaN = true) (h : n ∈ xs) : ¬ SortableOn (f64 pow) xs := by
  intro s
  have := (s n h n h n h).1
  simp only [f64, decide_eq_true_iff] at this
  exact (Numerics.nan_unordered (.inl hn)).2 this

theorem compare_total (a b : Int) :
    (compare a b != .gt) = decide (a ≤ b) ∧ compare b a = (compare a b).swap := by
  rcases Int.lt_trichotomy a b with h | h | h <;>
    simp [compare, compareOfLessAndEq, h, Int.le_of_lt, Int.not_lt_of_ge, Int.ne_of_gt] <;> omega

theorem totals_float (pow : Float → Float → Float) : Totals (f64 pow) where
  le a b := (compare_total _ _).1
  swap a b := (compare_total _ _).2
  trans a b d := by
    simp only [f64, (compare_total _ _).1, decide_eq_true_iff]; exact Int.le_trans

theorem totals_rat : Totals rat where
  le a b := by
    show ((if a < b then Ordering.lt else if a = b then .eq else .gt) != .gt) = decide (a ≤ b)
    by_cases h1 : a < b <;> by_cases h2 : a = b <;> simp [h1, h2] <;> grind
  swap a b := by
    simp only [rat]
    split <;> split <;> (try split) <;> grind [Ordering.swap]
  trans a b d := by
    simp only [rat]
    intro h1 h2
    split <;> (try split) <;> grind

theorem unit_float (pow : Float → Float → Float) : UnitOrdered (f64 pow) := by
  change (decide ((Float.ofScientific 0 true 1) ≤ Float.ofScientific 10 true 1)) = true
  decide +kernel

/-! ### The published weights in both readings -/

theorem weights_float (pow : Float → Float → Float) : toW (defaults (f64 pow)) = ScoreBounds.published := by
  simp only [toW, defaults, f64, ScoreBounds.published, Scoring.Weights.mk.injEq]
  decide +kernel

theorem weights_rat : toW (defaults rat) = Scoring.defaults := by
  simp only [toW, defaults, rat, Scoring.defaults, Scoring.Weights.mk.injEq]
  decide +kernel

/-- Running the parsed parameter table on `f64` gives the published `f64` weights. -/
theorem defaults_float (pow : Float → Float → Float) (viewer : Nat) :
    run (paramCtx (f64 pow)) weightsFromParams
      [.struct "Params" (featureTable (f64 pow) vmParams), u64 viewer] = .some (defaults (f64 pow)).enc :=
  defaults_source _ (by change decide (Float.ofScientific 0 true 1 ≤ Float.ofScientific 0 true 1) = true; decide +kernel)
    (by simp only [f64]; decide +kernel) viewer

/-- The parsed `compute_value_scores` on `f64` with the published weights is the `f64` reading of
`Scoring.valueScores`. The only numeric condition is that no score being ranked is NaN: infinities
are allowed. -/
theorem f64_reads_source (pow : Float → Float → Float) (mult : List (Arg Float) → Env Float → Res Float (Val Float))
    (o : Float) (cs : List (Inputs Float))
    (hs : ∀ x ∈ Scoring.coldStart (cs.map toC) (basesS (floatLibm pow) (defaults (f64 pow)) cs), x.isNaN = false)
    (hr : ∀ c ∈ cs, ∀ r, c.cold_start_lift_to_rank = .some r → r < 2 ^ 32)
    (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    run (scoresFnCtx (f64 pow) mult) computeValueScores
      [(defaults (f64 pow)).enc, plainCtx o, .list (cs.map Inputs.enc)] =
    .some (outV (Scoring.valueScores (floatLibm pow) ScoreBounds.published (ctxS o) (cs.map toC))) := by
  rw [scores_reads (f64_reads pow) (totals_float pow) (unit_float pow) mult _ o cs rfl rfl rfl
    (sortable_float pow _ hs) hr hn, weights_float]

/-! ## 7. Exact inputs -/

/-- The same record with every float read exactly. -/
def exactS (p : Scores Float) : Scores Rat where
  favorite_score := p.favorite_score.map val
  reply_score := p.reply_score.map val
  retweet_score := p.retweet_score.map val
  photo_expand_score := p.photo_expand_score.map val
  video_open_score := p.video_open_score.map val
  click_score := p.click_score.map val
  open_link_score := p.open_link_score.map val
  profile_click_score := p.profile_click_score.map val
  vqv_score := p.vqv_score.map val
  share_score := p.share_score.map val
  share_via_dm_score := p.share_via_dm_score.map val
  share_via_copy_link_score := p.share_via_copy_link_score.map val
  dwell_score := p.dwell_score.map val
  quote_score := p.quote_score.map val
  quoted_click_score := p.quoted_click_score.map val
  quoted_vqv_score := p.quoted_vqv_score.map val
  follow_author_score := p.follow_author_score.map val
  not_interested_score := p.not_interested_score.map val
  block_author_score := p.block_author_score.map val
  mute_author_score := p.mute_author_score.map val
  report_score := p.report_score.map val
  not_dwelled_score := p.not_dwelled_score.map val
  post_unexplored_score := p.post_unexplored_score.map val
  post_video_score := p.post_video_score.map val
  grok_analyze_score := p.grok_analyze_score.map val
  completion_score := p.completion_score.map val
  dwell_time := p.dwell_time.map val
  click_dwell_time := p.click_dwell_time.map val
  home_video_continuation_secs := p.home_video_continuation_secs.map val
  home_profile_visit_secs := p.home_profile_visit_secs.map val
  home_future_time_5m_secs := p.home_future_time_5m_secs.map val

def exactI (c : Inputs Float) : Inputs Rat where
  phoenix_scores := exactS c.phoenix_scores
  author_id := c.author_id
  in_network := c.in_network
  is_reply := c.is_reply
  is_retweet := c.is_retweet
  is_mutual_follow_author := c.is_mutual_follow_author
  vqv_eligible := c.vqv_eligible
  quoted_vqv_eligible := c.quoted_vqv_eligible
  min_video_duration_ms := c.min_video_duration_ms
  cold_start_lift_to_rank := c.cold_start_lift_to_rank
  weighted_score := c.weighted_score.map val
  author_exploration_bonus := val c.author_exploration_bonus
  user_video_continuation_secs := c.user_video_continuation_secs.map val
  future_time_5m_centered_secs := c.future_time_5m_centered_secs.map val

/-- A present number is finite and at most `b` in size. -/
def Within (b : Rat) (x : Option Float) : Prop := ∀ v ∈ x, v.isFinite = true ∧ ab (val v) ≤ b

/-- Limits on the numbers `compute_value_scores` receives for one post. Numbers 16 to 20 of
`scoreAt` are durations in seconds, 30 is the uncentred session time, which it never reads, and the
others are probabilities. -/
structure InputOk (c : Inputs Float) : Prop where
  scores : ∀ i, i ≠ 30 → Within (ScoreBounds.inputLimits i).mag (ScoreBounds.scoreAt (toS c.phoenix_scores) i)
  user : Within 3600 c.user_video_continuation_secs
  session : Within 7200 c.future_time_5m_centered_secs
  cached : ∀ s ∈ c.weighted_score, s.isFinite = true
  bonus : c.author_exploration_bonus.isFinite = true

theorem exact_at (p : Scores Float) (i : Nat) :
    ScoreBounds.scoreAt (toS (exactS p)) i = (ScoreBounds.scoreAt (toS p) i).map val := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
  | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | n + 32 => rfl

theorem near_of {b : Numerics.Bd} {x : Option Float} (h : Within b.mag x) (h0 : 0 ≤ b.err)
    (h1 : 0 ≤ b.mag) : ScoreBounds.OptNear b x (x.map val) := by
  cases x with
  | none => exact ⟨h0, h1⟩
  | some v =>
    refine ⟨(h v rfl).1, ?_, (h v rfl).2⟩
    rw [show val v - val v = 0 by grind]; exact h0

theorem cand_near {K : ScoreBounds.Caps} (hK : K.input = ScoreBounds.inputLimits) {c : Inputs Float}
    (h : InputOk c) : ScoreBounds.CandNear K (toC c) (toC (exactI c)) := by
  have p : ∀ i, 0 ≤ (ScoreBounds.inputLimits i).err ∧ 0 ≤ (ScoreBounds.inputLimits i).mag := by
    intro i; unfold ScoreBounds.inputLimits; split
    · decide +kernel
    · split <;> decide +kernel
  constructor
  case scores =>
    intro i hi
    rw [hK]
    show ScoreBounds.OptNear _ (ScoreBounds.scoreAt (toS c.phoenix_scores) i)
      (ScoreBounds.scoreAt (toS (exactS c.phoenix_scores)) i)
    rw [exact_at]
    exact near_of (h.scores i hi) (p i).1 (p i).2
  case user =>
    rw [hK]
    exact near_of (b := ScoreBounds.inputLimits 19) h.user (p 19).1 (p 19).2
  case future =>
    rw [hK]
    exact near_of (b := ScoreBounds.inputLimits 30) h.session (p 30).1 (p 30).2
  case cached => exact ⟨rfl, h.cached⟩
  case bonus_finite => exact h.bonus
  all_goals rfl

/-! ## 8. What is assumed of `powf`

Rust does not specify the precision of `powf`. These theorems need powers of one half only, to
within `2 ^ -52`. -/

def HalfPow (pow : Float → Float → Float) (n : Nat) : Prop :=
  ∀ k ≤ n, Approx (pow 0.5 (Float.ofInt k)) ((0.5 : Rat) ^ k) ⟨1, Numerics.two (-52)⟩

theorem half_decay {pow : Float → Float → Float} {n : Nat} (h : HalfPow pow n) {C : ScoreBounds.Cert}
    (hC : C.pow = ⟨1, Numerics.two (-52)⟩) :
    ScoreBounds.DecayPow C (floatLibm pow) ratLibm ScoreBounds.published Scoring.defaults n := by
  intro k hk
  rw [hC]
  have e : ratLibm.pow Scoring.defaults.author_diversity_decay (Arith.ofInt (k : Int)) = (0.5 : Rat) ^ k := by
    show rat.powf 0.5 ((k : Int) : Rat) = _
    simp [rat]
    exact fun h => absurd (Rat.intCast_nonneg.mpr (Int.natCast_nonneg k)) h
  rw [e]
  exact h k hk

/-- One function that meets the condition: the correctly rounded power of one half. -/
theorem half_model (n : Nat) (hn : n ≤ 4096) : HalfPow ScoreBounds.modelF.pow n := by
  intro k hk
  have h := ScoreBounds.model_decay (C := ScoreBounds.publishedCert) (wF := ScoreBounds.published)
    (w := Scoring.defaults) rfl n hn k hk
  have e : ScoreBounds.modelR.pow Scoring.defaults.author_diversity_decay (Arith.ofInt (k : Int)) = (0.5 : Rat) ^ k := by
    show (if ((k : Int) : Rat) = -1 then (1 / Scoring.defaults.author_diversity_decay : Rat) else (0.5 : Rat) ^ ((k : Int) : Rat).num.toNat) = _
    have : ¬ ((k : Int) : Rat) = -1 := by
      intro h; have : (0 : Rat) ≤ ((k : Int) : Rat) := Rat.intCast_nonneg.mpr (Int.natCast_nonneg k); grind
    rw [ite_eq_right this]; rfl
  rw [e] at h
  exact h

/-! ## 9. From source text to the error bound, for a whole pool -/
section
variable {C : ScoreBounds.Cert}

/-- The certificates below: published weights, multipliers after the offset, no class factors. -/
structure Plain (C : ScoreBounds.Cert) : Prop where
  setting : ScoreBounds.Setting C ScoreBounds.published Scoring.defaults
  pre : C.pre = false
  pow : C.pow = ⟨1, Numerics.two (-52)⟩
  oon : C.oon = ⟨1, Numerics.two (-53)⟩

theorem plain_published : Plain ScoreBounds.publishedCert := ⟨ScoreBounds.published_setting, rfl, rfl, rfl⟩
theorem plain_bonus : Plain ScoreBounds.bonusCert := ⟨ScoreBounds.bonus_setting, rfl, rfl, rfl⟩

theorem ctx_near (H : Plain C) {o : Float} (ho : o.isFinite = true ∧ ab (val o) ≤ 1) :
    ScoreBounds.CtxNear C (ctxS o) (ctxS (val o)) := by
  refine ⟨?_, trivial, trivial⟩
  rw [H.oon]
  refine ⟨ho.1, ?_, ho.2⟩
  show ab (val o - val o) ≤ Numerics.two (-53)
  rw [show val o - val o = 0 by grind]; decide +kernel

theorem machine_ok (H : Plain C) {pow : Float → Float → Float} {o : Float} {cs : List (Inputs Float)}
    (hp : HalfPow pow cs.length) (ho : o.isFinite = true ∧ ab (val o) ≤ 1) (hc : ∀ c ∈ cs, InputOk c) :
    ScoreBounds.MachineOk C (floatLibm pow) ratLibm ScoreBounds.published Scoring.defaults (ctxS o)
      (ctxS (val o)) (cs.map toC) ((cs.map exactI).map toC) where
  cert := H.setting.cert
  weights := ScoreBounds.weights_checked H.setting.weights H.setting.caps
  normal := H.setting.normal
  ctx := ctx_near H ho
  before := H.setting.before
  skip := ScoreBounds.no_skip rfl
  decay := fun _ => by simpa using half_decay hp H.pow
  cands := by
    refine ⟨by simp, fun i x y hx hy => ?_⟩
    simp only [List.getElem?_map, Option.map_eq_some_iff, Option.map_map] at hx hy
    obtain ⟨c, h1, rfl⟩ := hx
    obtain ⟨d, h2, rfl⟩ := hy
    rw [h1] at h2; cases h2
    exact cand_near H.setting.inputs (hc c (List.mem_of_getElem? h1))

end

/-! ### Ranks need only the order among one author's posts -/

/-- Post `j` goes before post `i`: a higher score, or a tie and an earlier place in the input. -/
def ahead (ys : List Rat) (j i : Nat) : Prop :=
  ys.getD i 0 < ys.getD j 0 ∨ (ys.getD i 0 = ys.getD j 0 ∧ j < i)

instance (ys : List Rat) (j i : Nat) : Decidable (ahead ys j i) := by unfold ahead; infer_instance

theorem order_ahead (ys : List Rat) :
    (scoreOrder rat ys).Pairwise fun j i => j = i ∨ ahead ys j i := by
  let r : Rat × Nat → Rat × Nat → Bool := fun a b => decide (b.1 ≤ a.1)
  have e : scoreOrder rat ys = (ys.zipIdx.mergeSort r).map (·.2) := by
    rw [scoreOrder, ← List.map_mergeSort (r := r) (f := fun x : Rat × Nat => (x.2, x.1)), List.map_map]
    · rfl
    · intro a _ b _
      rw [scoreCmp_gt]
      simp only [r, rat]
      by_cases h : b.1 ≤ a.1 <;> by_cases h2 : a.1 ≤ b.1 <;> simp [h, h2] <;> grind
  rw [e, ← List.mergeSort_zipIdx, List.map_map, List.pairwise_map]
  have p := List.pairwise_mergeSort (le := List.zipIdxLE r)
    (by
      intro a b c
      simp only [List.zipIdxLE, r]
      intro h1 h2
      by_cases h3 : b.1.1 ≤ a.1.1 <;> by_cases h4 : a.1.1 ≤ b.1.1 <;> by_cases h5 : c.1.1 ≤ b.1.1 <;>
        by_cases h6 : b.1.1 ≤ c.1.1 <;> by_cases h7 : c.1.1 ≤ a.1.1 <;> by_cases h8 : a.1.1 ≤ c.1.1 <;>
        simp_all <;> grind)
    (by
      intro a b
      simp only [List.zipIdxLE, r]
      by_cases h3 : b.1.1 ≤ a.1.1 <;> by_cases h4 : a.1.1 ≤ b.1.1 <;> simp [h3, h4] <;> grind)
    ys.zipIdx.zipIdx
  refine List.Pairwise.imp_of_mem ?_ p
  intro a b ha hb h
  have q : ∀ a ∈ ys.zipIdx.zipIdx.mergeSort (List.zipIdxLE r), a.2 = a.1.2 ∧ ys.getD a.1.2 0 = a.1.1 := by
    intro a ha
    rw [List.mem_mergeSort] at ha
    obtain ⟨⟨v, i⟩, j⟩ := a
    have h1 := List.mem_zipIdx_iff_getElem?.1 ha
    simp only [List.getElem?_zipIdx, Option.map_eq_some_iff, Prod.mk.injEq, Nat.zero_add] at h1
    obtain ⟨v', h1, rfl, rfl⟩ := h1
    exact ⟨rfl, by simp [List.getD, h1]⟩
  have qa := q a ha
  have qb := q b hb
  simp only [Function.comp, ahead, qa.2, qb.2]
  simp only [List.zipIdxLE, r, qa.1, qb.1] at h
  by_cases h3 : b.1.1 ≤ a.1.1 <;> by_cases h4 : a.1.1 ≤ b.1.1 <;> simp [h3, h4] at h <;> grind

theorem rank_count (authors : List Nat) (ys : List Rat) (i : Nat) (hi : i < ys.length) :
    rankIn authors (scoreOrder rat ys) i = ((List.range ys.length).filter fun j =>
      authors[j]?.getD 0 == authors[i]?.getD 0 && decide (j ≠ i ∧ ahead ys j i)).length := by
  have p := order_perm rat ys
  have w := order_ahead ys
  have nd : (scoreOrder rat ys).Nodup := p.nodup_iff.mpr List.nodup_range
  have m : i ∈ scoreOrder rat ys := p.mem_iff.mpr (List.mem_range.mpr hi)
  rw [← (p.filter _).length_eq, rankIn]
  obtain ⟨pre, post, e⟩ := List.append_of_mem m
  rw [e] at nd w ⊢
  have n1 : i ∉ pre := by
    intro h; exact (List.nodup_append.mp nd).2.2 i h i (by simp) rfl
  have n2 : i ∉ post := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have t : (pre ++ i :: post).takeWhile (· != i) = pre := by
    rw [List.takeWhile_append_of_pos (by intro y hy; simpa using fun e : y = i => n1 (e ▸ hy))]
    simp
  rw [t, List.filter_append, List.filter_cons]
  rw [List.pairwise_append] at w
  have f1 : post.filter (fun j => authors[j]?.getD 0 == authors[i]?.getD 0 && decide (j ≠ i ∧ ahead ys j i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := (List.pairwise_cons.mp w.2.1).1 j hj
    unfold ahead at *
    rcases this with rfl | this
    · exact h.2.1 rfl
    · grind
  rw [f1]
  simp only [ne_eq, not_true_eq_false, false_and, decide_false, Bool.and_false, Bool.false_eq_true,
    ite_false, List.append_nil]
  congr 1
  apply List.filter_congr
  intro j hj
  have hne : j ≠ i := fun e => n1 (e ▸ hj)
  have := (w.2.2 j hj i (by simp)).resolve_left hne
  simp [hne, this]

theorem order_val (pow : Float → Float → Float) (xs : List Float) (h : ∀ x ∈ xs, x.isFinite = true) :
    scoreOrder (f64 pow) xs = scoreOrder rat (xs.map val) := by
  have e : (xs.map val).zipIdx.map (fun x => (x.2, x.1)) =
      (xs.zipIdx.map fun x => (x.2, x.1)).map fun p : Nat × Float => (p.1, val p.2) := by
    rw [List.zipIdx_map, List.map_map, List.map_map]; rfl
  have m : ∀ a ∈ xs.zipIdx.map (fun x => (x.2, x.1)), a.2.isFinite = true := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact h _ (List.fst_mem_of_mem_zipIdx hp)
  rw [scoreOrder, scoreOrder, e, ← List.map_mergeSort (r := fun a b => scoreCmp (f64 pow) a b != .gt), List.map_map]
  · rfl
  · intro a ha b hb
    rw [scoreCmp_gt, scoreCmp_gt]
    simp only [f64, rat, Numerics.le_exact (m a ha) (m b hb), Numerics.le_exact (m b hb) (m a ha)]

/-- Equal author ranks for the machine and exact scores, if one author's scores never cross. -/
theorem rank_same (pow : Float → Float → Float) (authors : List Nat) (xs : List Float) (ys : List Rat)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x.isFinite = true) (i : Nat) (hi : i < ys.length)
    (h : ∀ j < ys.length, j ≠ i → authors[j]?.getD 0 = authors[i]?.getD 0 →
      (val (xs.getD i 0) < val (xs.getD j 0) ↔ ys.getD i 0 < ys.getD j 0) ∧
      (val (xs.getD i 0) = val (xs.getD j 0) ↔ ys.getD i 0 = ys.getD j 0)) :
    rankIn authors (scoreOrder (f64 pow) xs) i = rankIn authors (scoreOrder rat ys) i := by
  rw [order_val pow xs hx, rank_count _ _ _ (by simpa [hl] using hi), rank_count _ _ _ hi, List.length_map, hl]
  congr 1
  apply List.filter_congr
  intro j hj
  have v : ∀ k, (xs.map val).getD k 0 = val (xs.getD k 0) := by
    intro k
    simp only [List.getD, List.getElem?_map]
    cases xs[k]? with
    | none => exact (by decide +kernel : (0 : Rat) = val 0)
    | some _ => rfl
  by_cases e : authors[j]?.getD 0 = authors[i]?.getD 0
  · by_cases n : j = i
    · simp [n]
    · have := h j (List.mem_range.mp hj) n e
      congr 1
      rw [decide_eq_decide]
      simp only [ahead, v, this.1, this.2]
  · have : (authors[j]?.getD 0 == authors[i]?.getD 0) = false := by simpa using e
    simp [this]

section
variable {C : ScoreBounds.Cert} {pow : Float → Float → Float} {o : Float} {cs : List (Inputs Float)}

/-- The `f64` score of a post before the multipliers, and the exact one. -/
def baseM (pow : Float → Float → Float) (c : Inputs Float) : Float := baseF (f64 pow) (defaults (f64 pow)) c
def baseX (c : Inputs Float) : Rat := baseF rat (defaults rat) (exactI c)

/-- What one post needs, all about exact numbers. The offset jumps at a sum of zero, so a sum that
enters it must be farther from zero than its rounding error. A cached score enters no offset. -/
structure Clear (C : ScoreBounds.Cert) (c : Inputs Float) : Prop where
  bonus : ab (val c.author_exploration_bonus) ≤ C.bonus
  cached : ∀ s ∈ c.weighted_score, -C.head.band.low.mag ≤ val s ∧ val s ≤ C.head.band.high.mag
  sum : c.weighted_score = .none → C.head.head.err < ab (weightedSum rat (defaults rat) (exactI c))
  net : val c.author_exploration_bonus ≠ 0 → C.net.err <
    ab (unoffsetSpec rat (defaults rat) (weightedF rat (defaults rat) (exactI c)) + val c.author_exploration_bonus)

theorem weighted_scored (H : Plain C) {c : Inputs Float} (hc : InputOk c) (h : Clear C c) :
    ScoreBounds.Scored C.head.band (weightedF (f64 pow) (defaults (f64 pow)) c)
      (weightedF rat (defaults rat) (exactI c)) := by
  have V := ScoreBounds.Cert.valid H.setting.cert
  have hw := ScoreBounds.weights_checked H.setting.weights H.setting.caps
  have b := ScoreBounds.base_near (mF := floatLibm pow) (m := ratLibm) V.head hw H.setting.normal
    (cand_near H.setting.inputs hc) (ScoreBounds.no_skip rfl)
    (by
      intro s hs
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp (show (c.weighted_score.map val) = .some s from hs)
      exact h.cached v hv)
    (by
      show c.weighted_score.map val = none → _
      intro n
      have := h.sum (Option.map_eq_none_iff.mp n)
      rwa [raw_reads rat_reads, weights_rat] at this)
  rw [weighted_reads (f64_reads pow) _ _ rfl, weighted_reads rat_reads _ _ rfl, weights_float, weights_rat]
  exact b

theorem base_scored (H : Plain C) {c : Inputs Float} (hc : InputOk c) (h : Clear C c) :
    ScoreBounds.Scored C.band (baseM pow c) (baseX c) := by
  have hw := ScoreBounds.weights_checked H.setting.weights H.setting.caps
  have b := weighted_scored (pow := pow) H hc h
  have := ScoreBounds.bonus_near H.setting.cert hw H.setting.normal (cand_near H.setting.inputs hc) h.bonus H.pre b (by
    intro z
    have := h.net z
    rwa [unoffset_reads rat_reads, weights_rat] at this)
  rw [baseM, baseX, baseF, baseF, bonus_reads (f64_reads pow), bonus_reads rat_reads, weights_float, weights_rat]
  exact this

theorem weighted_joined (H : Plain C) {c : Inputs Float} (hc : InputOk c) (h : Clear C c) :
    Approx (weightedF (f64 pow) (defaults (f64 pow)) c) (weightedF rat (defaults rat) (exactI c)) C.joined := by
  have V := ScoreBounds.Cert.valid H.setting.cert
  exact ScoreBounds.scored_join V.join_low V.join_high
    (ScoreBounds.scored_widen V.low V.high (weighted_scored H hc h))

theorem scored_joined (H : Plain C) {s : Float} {q : Rat} (h : ScoreBounds.Scored C.band s q) :
    Approx s q C.joined := by
  have V := ScoreBounds.Cert.valid H.setting.cert
  exact ScoreBounds.scored_join V.join_low V.join_high h

/-- One author's posts either have exact base scores farther apart than the rounding error can
bridge, or are the same record twice. Posts by different authors need no gap. -/
def Settled (C : ScoreBounds.Cert) (cs : List (Inputs Float)) : Prop :=
  ∀ (i j : Nat) (c d : Inputs Float), i ≠ j → cs[i]? = .some c → cs[j]? = .some d →
    c.author_id = d.author_id → c = d ∨ 2 * C.joined.err < ab (baseX c - baseX d)

theorem ranks_agree (H : Plain C) (hc : ∀ c ∈ cs, InputOk c) (hq : ∀ c ∈ cs, Clear C c)
    (hs : Settled C cs) (i : Nat) (hi : i < cs.length) :
    rankIn (cs.map (·.author_id)) (scoreOrder (f64 pow) (cs.map (baseM pow))) i =
      rankIn (cs.map (·.author_id)) (scoreOrder rat (cs.map baseX)) i := by
  have near : ∀ c ∈ cs, Approx (baseM pow c) (baseX c) C.joined := fun c h =>
    scored_joined H (base_scored H (hc c h) (hq c h))
  refine rank_same pow _ _ _ (by simp) ?_ i (by simpa using hi) ?_
  · intro x hx
    obtain ⟨c, h, rfl⟩ := List.mem_map.mp hx
    exact (near c h).1
  · intro j hj n ha
    have hj : j < cs.length := by simpa using hj
    have ha : cs[j].author_id = cs[i].author_id := by simpa [hi, hj] using ha
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
    have h1 := (near cs[i] (List.getElem_mem hi)).2.1
    have h2 := (near cs[j] (List.getElem_mem hj)).2.1
    rcases hs i j _ _ (Ne.symm n) (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) ha.symm with e | e
    · rw [e]; simp
    · unfold ab at *; constructor <;> constructor <;> intro _ <;> grind

/-- Final score of post `i`: base, author diversity at its rank, network weight. -/
def finalM (pow : Float → Float → Float) (o : Float) (cs : List (Inputs Float)) (i : Nat) (c : Inputs Float) : Float :=
  finalF (f64 pow) (defaults (f64 pow)) o cs (cs.map (baseM pow)) i c (baseM pow c)
def finalX (o : Float) (cs : List (Inputs Float)) (i : Nat) (c : Inputs Float) : Rat :=
  finalF rat (defaults rat) (val o) (cs.map exactI) (cs.map baseX) i (exactI c) (baseX c)

theorem rank_le (authors order : List Nat) (i : Nat) : rankIn authors order i ≤ order.length := by
  rw [rankIn]
  exact Nat.le_trans (List.length_filter_le _ _) (List.takeWhile_sublist _).length_le

theorem final_near (H : Plain C) (hp : HalfPow pow cs.length) (ho : o.isFinite = true ∧ ab (val o) ≤ 1)
    (hc : ∀ c ∈ cs, InputOk c) (hq : ∀ c ∈ cs, Clear C c) (hs : Settled C cs) (i : Nat) (hi : i < cs.length) :
    Approx (finalM pow o cs i cs[i]) (finalX o cs i cs[i]) C.out := by
  have hw := ScoreBounds.weights_checked H.setting.weights H.setting.caps
  have m := List.getElem_mem hi
  have b := base_scored (pow := pow) H (hc _ m) (hq _ m)
  have k := rank_le ((cs.map exactI).map (·.author_id)) (scoreOrder rat (cs.map baseX)) i
  rw [(order_perm rat _).length_eq, List.length_range, List.length_map] at k
  have d := ScoreBounds.diversity_near H.setting.cert hw (half_decay hp H.pow) k
  have r := ScoreBounds.post_near H.setting.cert hw (cand_near H.setting.inputs (hc _ m)) (ctx_near H ho) H.pre b d
  have ha : (cs.map exactI).map (·.author_id) = cs.map (·.author_id) := by rw [List.map_map]; rfl
  have e1 := post_plain (α := Float) (defaults (f64 pow)) o cs[i] rfl
  have e2 := post_plain (α := Rat) (defaults rat) (val o) (exactI cs[i]) rfl
  rw [weights_float] at e1
  rw [weights_rat] at e2
  rw [e1, e2, ha] at r
  simp only [finalM, finalX, finalF, ha, ranks_agree H hc hq hs i hi, (f64_reads pow).mul, rat_reads.mul,
    diversity_reads (f64_reads pow), diversity_reads rat_reads, oon_reads, weights_float, weights_rat,
    (f64_reads pow).lit, (f64_reads pow).one, rat_reads.lit, rat_reads.one]
  exact r

theorem finite_not_nan {a : Float} (h : a.isFinite = true) : a.isNaN = false := by
  have := Numerics.fin_ok h
  unfold Float.isNaN Float.Model.isNaN
  revert this
  cases a.toModel.unpack <;> simp [Numerics.UOk, Float.Model.UnpackedFloat.isNaN]

/-! ### The parsed function on both number types -/

theorem no_lift_first {α : Type} [Arith α] (cs : List (Inputs α))
    (h : ∀ c ∈ cs, c.cold_start_lift_to_rank = .none) : Scoring.firstLift (cs.map toC) = none := by
  rw [firstLift_eq, List.findSome?_eq_none_iff]
  intro x hx
  rw [h x.1 (List.fst_mem_of_mem_zipIdx hx)]; rfl

/-- `ValueScores` from its two columns. -/
def scoresV {F : Type} (weighted scores : List F) : Val F := .struct "ValueScores"
  [("weighted", .list (weighted.map .flt)), ("scores", .list (scores.map .flt))]

theorem run_plain {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α} (R : Reads fm m) (T : Totals fm)
    (h01 : UnitOrdered fm) (mult : List (Arg α) → Env α → Res α (Val α)) (w : Weights α) (o : α) (cs : List (Inputs α))
    (hw : w.multiplicative = false) (hp : w.multiplier_pre_offset = false) (he : w.enable_author_diversity = true)
    (hs : SortableOn fm (cs.map (baseF fm w))) (hl : ∀ c ∈ cs, c.cold_start_lift_to_rank = .none)
    (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    run (scoresFnCtx fm mult) computeValueScores [w.enc, plainCtx o, .list (cs.map Inputs.enc)] =
      .some (scoresV (cs.map (weightedF fm w))
        (cs.zipIdx.map fun x => finalF fm w o cs (cs.map (baseF fm w)) x.2 x.1 (baseF fm w x.1))) := by
  have hb : basesS m w cs = cs.map (baseF fm w) :=
    List.map_congr_left fun c _ => (base_reads R w c hw).symm
  have hk : Scoring.coldStart (cs.map toC) (basesS m w cs) = cs.map (baseF fm w) := by
    rw [ScoreBounds.no_lift (no_lift_first cs hl), hb]
  rw [scores_form R T h01 mult w o cs hw hp he (by rw [hk]; exact hs) (by intro c hc r e; rw [hl c hc] at e; cases e) hn,
    hk, formV, scoresV]
  congr 6
  apply List.ext_getElem (by simp)
  intro i _ _; simp

/-- **From source text to an error bound, in binary64.** The parsed parameter table and the parsed
`compute_value_scores` are run twice, on `f64` and on exact numbers. Every final score is finite and
within `C.out.err` of the exact one. Two posts whose exact scores differ by more than twice that are
in the exact order. `multF` and `multR` are any meanings of the branch that this mode never takes. -/
theorem source_bound (H : Plain C) (viewer : Nat)
    (multF : List (Arg Float) → Env Float → Res Float (Val Float)) (multR : List (Arg Rat) → Env Rat → Res Rat (Val Rat))
    (hp : HalfPow pow cs.length) (ho : o.isFinite = true ∧ ab (val o) ≤ 1)
    (hc : ∀ c ∈ cs, InputOk c) (hq : ∀ c ∈ cs, Clear C c) (hs : Settled C cs)
    (hl : ∀ c ∈ cs, c.cold_start_lift_to_rank = .none) (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    ∃ wF wR weightedF weightedR scoresF scoresR,
      run (paramCtx (f64 pow)) weightsFromParams [.struct "Params" (featureTable (f64 pow) vmParams), u64 viewer] = .some wF ∧
      run (paramCtx rat) weightsFromParams [.struct "Params" (featureTable rat vmParams), u64 viewer] = .some wR ∧
      run (scoresFnCtx (f64 pow) multF) computeValueScores [wF, plainCtx o, .list (cs.map Inputs.enc)] =
        .some (scoresV weightedF scoresF) ∧
      run (scoresFnCtx rat multR) computeValueScores [wR, plainCtx (val o), .list (cs.map fun c => (exactI c).enc)] =
        .some (scoresV weightedR scoresR) ∧
      scoresF.length = cs.length ∧ scoresR.length = cs.length ∧
      ∀ (i : Nat) x y, scoresF[i]? = .some x → scoresR[i]? = .some y →
        (x.isFinite = true ∧ ab (val x - y) ≤ C.out.err) ∧
        (∀ x' y', weightedF[i]? = .some x' → weightedR[i]? = .some y' →
          x'.isFinite = true ∧ ab (val x' - y') ≤ C.joined.err) ∧
        ∀ (j : Nat) x' y', scoresF[j]? = .some x' → scoresR[j]? = .some y' →
          2 * C.out.err < y' - y → x < x' := by
  have near : ∀ c ∈ cs, Approx (baseM pow c) (baseX c) C.joined := fun c h =>
    scored_joined H (base_scored H (hc c h) (hq c h))
  have r1 := run_plain (f64_reads pow) (totals_float pow) (unit_float pow) multF (defaults (f64 pow)) o cs rfl rfl rfl
    (sortable_float pow _ (by
      intro x hx
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp hx
      exact finite_not_nan (near c h).1)) hl hn
  have r2 := run_plain rat_reads totals_rat rat_unit multR (defaults rat) (val o) (cs.map exactI) rfl rfl rfl
    (sortable_rat _) (by intro c h; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h; exact hl d hd)
    (by rw [List.map_map]; exact hn)
  rw [List.map_map] at r2
  refine ⟨_, _, _, _, _, _, defaults_float pow viewer, defaults_source rat (by decide +kernel) rfl viewer, r1, r2,
    by simp, by simp, fun i x y hx hy => ?_⟩
  have e : (cs.map exactI).map (baseF rat (defaults rat)) = cs.map baseX := by rw [List.map_map]; rfl
  have all : ∀ (i : Nat) x y, (cs.zipIdx.map fun x => finalF (f64 pow) (defaults (f64 pow)) o cs
        (cs.map (baseF (f64 pow) (defaults (f64 pow)))) x.2 x.1 (baseF (f64 pow) (defaults (f64 pow)) x.1))[i]? = .some x →
      ((cs.map exactI).zipIdx.map fun x => finalF rat (defaults rat) (val o) (cs.map exactI)
        ((cs.map exactI).map (baseF rat (defaults rat))) x.2 x.1 (baseF rat (defaults rat) x.1))[i]? = .some y →
      x.isFinite = true ∧ ab (val x - y) ≤ C.out.err := by
    intro i x y hx hy
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    have hi : i < cs.length := by simpa using hi
    have b := final_near H hp ho hc hq hs i hi
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, e]
    exact ⟨b.1, b.2.1⟩
  have a := all i x y hx hy
  refine ⟨a, fun x' y' hx' hy' => ?_, fun j x' y' hx' hy' g => ?_⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hx' hy'
    obtain ⟨c, h1, rfl⟩ := hx'
    obtain ⟨_, ⟨d, h2, rfl⟩, rfl⟩ := hy'
    rw [h1] at h2; cases h2
    have m := List.mem_of_getElem? h1
    have b := weighted_joined (pow := pow) H (hc c m) (hq c m)
    exact ⟨b.1, b.2.1⟩
  · have b := all j x' y' hx' hy'
    rw [Numerics.lt_exact a.1 b.1]
    have h1 := a.2
    have h2 := b.2
    unfold ab at h1 h2
    grind

/-! ### The published settings, in round numbers -/

theorem sizes :
    ScoreBounds.publishedCert.out.err ≤ Numerics.two (-36) ∧ ScoreBounds.bonusCert.out.err ≤ Numerics.two (-35) ∧
    ScoreBounds.publishedCert.head.head.err ≤ Numerics.two (-37) ∧
    2 * ScoreBounds.publishedCert.joined.err ≤ Numerics.two (-36) ∧
    ScoreBounds.publishedCert.head.band.low.mag = 1 / 128 ∧ 1900 ≤ ScoreBounds.publishedCert.head.band.high.mag ∧
    ScoreBounds.publishedCert.bonus = 0 := by decide +kernel

/-- **`Bridge.final_scores` for `f64`.** The parsed Rust, run on binary64 with its own parsed
defaults, gives every post a finite score within `2 ^ -36` of the same `ForYou.adjusted` value that
`final_scores` proves for exact numbers. Two posts whose exact scores differ by more than `2 ^ -35`
are in the exact order.

`hp` is the accuracy assumed of `powf`. `hsum` keeps a computed weighted sum away from zero, where
the offset jumps. `hgap` asks for a gap between the base scores of different posts by one author. -/
theorem final_scores_f64 (mult : List (Arg Float) → Env Float → Res Float (Val Float)) (viewer : Nat)
    (xs : List (ForYou.Context × Inputs Float)) (hp : HalfPow pow xs.length)
    (hc : ∀ p ∈ xs, InputOk p.2) (hx : ∀ p ∈ xs, Matches p.1 (exactI p.2))
    (hcache : ∀ p ∈ xs, ∀ s ∈ p.2.weighted_score, -1 / 128 ≤ val s ∧ val s ≤ 1900)
    (hsum : ∀ p ∈ xs, p.2.weighted_score = .none →
      Numerics.two (-37) < ab (ForYou.raw p.1 (exactI p.2).heads))
    (hgap : ∀ (i j : Nat) p q, i ≠ j → xs[i]? = .some p → xs[j]? = .some q → p.2.author_id = q.2.author_id →
      p.2 = q.2 ∨ Numerics.two (-36) < ab (ForYou.base p.1 (exactI p.2).heads (exactI p.2).weighted_score -
        ForYou.base q.1 (exactI q.2).heads (exactI q.2).weighted_score))
    (hn : ∀ a, (xs.map (·.2.author_id)).count a < 128) :
    let ideal := xs.map fun p => (p.1, exactI p.2)
    let score := fun (p : ForYou.Context × Inputs Float) (i : Nat) =>
      ForYou.adjusted p.1 (ForYou.base p.1 (exactI p.2).heads (exactI p.2).weighted_score) (authorRank ideal i)
    ∃ weights weighted scores,
      run (paramCtx (f64 pow)) weightsFromParams
        [.struct "Params" (featureTable (f64 pow) vmParams), u64 viewer] = .some weights ∧
      run (scoresFnCtx (f64 pow) mult) computeValueScores
        [weights, plainCtx 0.75, .list (xs.map (·.2.enc))] = .some (scoresV weighted scores) ∧
      scores.length = xs.length ∧
      ∀ (i : Nat) p x, xs[i]? = .some p → scores[i]? = .some x →
        (x.isFinite = true ∧ ab (val x - score p i) ≤ Numerics.two (-36)) ∧
        ∀ (j : Nat) q y, xs[j]? = .some q → scores[j]? = .some y →
          Numerics.two (-35) < score q j - score p i → x < y := by
  intro ideal score
  obtain ⟨s1, _, s3, s4, s5, s6, s7⟩ := sizes
  have q : (0.75 : Float).isFinite = true ∧ ab (val 0.75) ≤ 1 := by decide +kernel
  have q2 : val 0.75 = 0.75 := by decide +kernel
  have hb : ∀ p ∈ xs, baseX p.2 = ForYou.base p.1 (exactI p.2).heads (exactI p.2).weighted_score :=
    fun p h => base_matches _ _ (hx p h)
  have hz : ∀ p ∈ xs, val p.2.author_exploration_bonus = 0 := fun p h => (hx p h).noBonus
  have hi : ideal.map (·.2) = (xs.map (·.2)).map exactI := by simp [ideal]
  obtain ⟨wF, wR, ws, wsR, sF, sR, h1, h2, h3, h4, h5, h6, h7⟩ :=
    source_bound (cs := xs.map (·.2)) (pow := pow) (o := 0.75) plain_published viewer mult (fun _ _ => .panic)
      (by simpa using hp) q
      (by intro c h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact hc p hp)
      (by
        intro c h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        refine ⟨?_, fun s hs => ?_, fun n => ?_, fun z => absurd (hz p hp) z⟩
        · rw [hz p hp, s7]; decide +kernel
        · have := hcache p hp s hs
          rw [s5]
          constructor <;> grind
        · rw [raw_exact p.1 _ (hx p hp).describes]
          have := hsum p hp n
          grind)
      (by
        intro i j c d n hi hj a
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hi hj
        obtain ⟨p, hi, rfl⟩ := hi
        obtain ⟨q, hj, rfl⟩ := hj
        rw [hb p (List.mem_of_getElem? hi), hb q (List.mem_of_getElem? hj)]
        exact (hgap i j p q n hi hj a).imp_right fun g => by grind)
      (by intro c h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact (hx p hp).noLift)
      (by rw [List.map_map]; exact hn)
  rw [defaults_source rat (by decide +kernel) rfl viewer] at h2
  cases h2
  have hR : sR = xs.zipIdx.map fun p => score p.1 p.2 := by
    have f := final_scores (fun _ _ => .panic) viewer ideal
      (by intro p h; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h; exact hx r hr)
      (by simp only [ideal, List.map_map]; exact hn)
    obtain ⟨w, g1, g2⟩ := f
    rw [defaults_source rat (by decide +kernel) rfl viewer] at g1
    cases g1
    have e : ideal.map (·.2.enc) = (xs.map (·.2)).map fun c => (exactI c).enc := by simp [ideal]
    rw [e, ← q2, h4] at g2
    simp only [scoresV, Option.some.injEq, Val.struct.injEq, List.cons.injEq, Prod.mk.injEq, Val.list.injEq,
      true_and, and_true] at g2
    have g := g2.2
    apply List.ext_getElem (by simpa using h6)
    intro i a b
    have := congrArg (fun l => l[i]?) g
    simp only [List.getElem?_map, List.getElem?_eq_getElem a, Option.map_some] at this
    have bi : i < xs.length := by simpa using b
    simp [ideal, bi] at this
    simp [score, this, ideal]
  rw [List.map_map] at h3
  refine ⟨wF, ws, sF, h1, h3, by simpa using h5, fun i p x hp hx => ?_⟩
  have get : ∀ (i : Nat) p, xs[i]? = .some p → sR[i]? = .some (score p i) := by
    intro i p h; rw [hR]; simp [h]
  have r := h7 i x _ hx (get i p hp)
  refine ⟨⟨r.1.1, Rat.le_trans r.1.2 s1⟩, fun j q y hq hy g => r.2.2 j y _ hy (get j q hq) ?_⟩
  have : 2 * Numerics.two (-36) = Numerics.two (-35) := by decide +kernel
  grind

/-! ### With a cold-start lift

A lift copies a score chosen by rank in the whole pool, so here every pair of posts needs a gap.
`ScoreBounds.PoolOk` states that, along with the conditions of `Clear`. -/

theorem finite_lift {cs : List (Scoring.Cand Float)} {xs : List Float} (h : ∀ x ∈ xs, x.isFinite = true) :
    ∀ x ∈ Scoring.coldStart cs xs, x.isFinite = true := by
  unfold Scoring.coldStart
  split
  · exact h
  · split
    · rename_i t s ht hs
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact h x hx
      · have h1 := h _ (List.mem_of_getElem? hs)
        have h2 := h t (by
          have := List.mem_of_getElem? ht
          simpa [Scoring.sortDesc] using this)
        rw [ScoreBounds.rmax_float h1]; split <;> assumption
    · exact h

theorem pool_clear {x : Scoring.Ctx Rat}
    (P : ScoreBounds.PoolOk C ratLibm Scoring.defaults x ((cs.map exactI).map toC)) {c : Inputs Float} (h : c ∈ cs) :
    Clear C c := by
  have m : toC (exactI c) ∈ (cs.map exactI).map toC := List.mem_map_of_mem (List.mem_map_of_mem h)
  have e : (toC (exactI c)).author_exploration_bonus = val c.author_exploration_bonus := rfl
  have b := P.bonus _ m
  rw [e] at b
  refine ⟨b, fun s hs => ?_, fun n => ?_, fun z => ?_⟩
  · have q := P.cache _ m
    unfold ScoreBounds.CacheRange at q
    refine q (val s) ?_
    show c.weighted_score.map val = _
    rw [show c.weighted_score = .some s from hs]; rfl
  · rw [raw_reads rat_reads, weights_rat]
    have k : Scoring.defaults.multiplicative = false := rfl
    have q := P.clear _ m
    simp only [ScoreBounds.Clear, k, Bool.false_eq_true, ite_false] at q
    exact q (by show c.weighted_score.map val = none; rw [n]; rfl)
  · have q := P.net rfl _ m (by rw [e]; exact z)
    rw [← weights_rat, ← weighted_reads rat_reads _ _ rfl, ← unoffset_reads rat_reads] at q
    rw [e] at q; exact q

/-- `source_bound` for a pool in which cold start may lift a post, with the whole order. -/
theorem lifted_bound (H : Plain C) (viewer : Nat)
    (multF : List (Arg Float) → Env Float → Res Float (Val Float)) (multR : List (Arg Rat) → Env Rat → Res Rat (Val Rat))
    (hp : HalfPow pow cs.length) (ho : o.isFinite = true ∧ ab (val o) ≤ 1) (hc : ∀ c ∈ cs, InputOk c)
    (P : ScoreBounds.PoolOk C ratLibm Scoring.defaults (ctxS (val o)) ((cs.map exactI).map toC))
    (hr : ∀ c ∈ cs, ∀ r, c.cold_start_lift_to_rank = .some r → r < 2 ^ 32)
    (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    ∃ wF wR weightedF weightedR scoresF scoresR,
      run (paramCtx (f64 pow)) weightsFromParams [.struct "Params" (featureTable (f64 pow) vmParams), u64 viewer] = .some wF ∧
      run (paramCtx rat) weightsFromParams [.struct "Params" (featureTable rat vmParams), u64 viewer] = .some wR ∧
      run (scoresFnCtx (f64 pow) multF) computeValueScores [wF, plainCtx o, .list (cs.map Inputs.enc)] =
        .some (scoresV weightedF scoresF) ∧
      run (scoresFnCtx rat multR) computeValueScores [wR, plainCtx (val o), .list (cs.map fun c => (exactI c).enc)] =
        .some (scoresV weightedR scoresR) ∧
      ScoreBounds.Pairs (fun x y => Approx x y C.out) scoresF scoresR ∧
      (ScoreBounds.Apart (2 * C.out.err) scoresR → ScoreBounds.ranking scoresF = ScoreBounds.ranking scoresR) := by
  have M := machine_ok H hp ho hc
  have fin : ∀ x ∈ Scoring.coldStart (cs.map toC) (basesS (floatLibm pow) (defaults (f64 pow)) cs), x.isFinite = true := by
    apply finite_lift
    intro x hx
    obtain ⟨c, h, rfl⟩ := List.mem_map.mp hx
    have b := base_scored (pow := pow) H (hc c h) (pool_clear P h)
    rw [baseM, base_reads (f64_reads pow) _ _ rfl] at b
    exact b.1.1
  have r1 := f64_reads_source pow multF o cs (fun x h => finite_not_nan (fin x h)) hr hn
  have r2 := scores_reads rat_reads totals_rat rat_unit multR (defaults rat) (val o) (cs.map exactI) rfl rfl rfl
    (sortable_rat _)
    (by intro c h; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h; exact hr d hd)
    (by rw [List.map_map]; exact hn)
  rw [List.map_map, weights_rat] at r2
  refine ⟨_, _, _, _, _, _, defaults_float pow viewer, defaults_source rat (by decide +kernel) rfl viewer, r1, r2,
    (ScoreBounds.pool_near M P).2, fun a => ScoreBounds.pool_ranking M P ?_⟩
  unfold ScoreBounds.settled
  exact a

/-! ### NaN -/

/-- The parsed `author_pool_counts` has no result when a NaN score sits beside two different ones:
its comparator ties NaN with both, so it is not transitive, and `sort_by` then promises no order and
may panic. This is why `f64_reads_source` excludes NaN. -/
theorem nan_no_ranks (pow : Float → Float → Float) (authors : List Nat) (scores : List Float) (s : Env Float)
    {n a b : Float} (hn : n.isNaN = true) (h : a < b) (m1 : n ∈ scores) (m2 : a ∈ scores) (m3 : b ∈ scores) :
    ∃ why, poolFn (f64 pow) [.val (.list (authors.map u64)), .val (.list (scores.map .flt))] s = .stuck why := by
  have he : ((scores.map (Val.flt (F := Float))).zipIdx.map fun x => Val.tup [usz x.2, x.1]) =
      (scores.zipIdx.map fun x => (x.2, x.1)).map pairS := by
    rw [List.zipIdx_map, List.map_map, List.map_map]; rfl
  simp [poolFn, rust, authorPoolCounts]
  rw [he, mapF_eq _ pairS id pairS]
  · simp only [Res.lazy, bind_ok, List.map_id]
    simp [rust, -List.map_map]
    have no : ∀ c : Val Float → Val Float → Option Ordering,
        (∀ a b : Nat × Float, c (pairS a) (pairS b) = .some (scoreCmp (f64 pow) a b)) →
        sortV c ((scores.zipIdx.map fun x => (x.2, x.1)).map pairS) = .none := by
      intro c hc
      have pos : ∀ x ∈ scores, ∃ i, (i, x) ∈ scores.zipIdx.map fun x => (x.2, x.1) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨i, List.mem_map.mpr ⟨(scores[i], i), by simp [List.mem_zipIdx_iff_getElem?, hi], rfl⟩⟩
      obtain ⟨i, hi⟩ := pos n m1
      obtain ⟨j, hj⟩ := pos a m2
      obtain ⟨k, hk⟩ := pos b m3
      generalize scores.zipIdx.map (fun x => (x.2, x.1)) = l at hi hj hk ⊢
      have t : totalOn c (l.map pairS) = false := by
        rw [Bool.eq_false_iff]
        intro t
        simp only [totalOn, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp, hc] at t
        have t := t.2 _ hj _ hi _ hk
        have u1 := Numerics.nan_unordered (a := n) (b := a) (.inl hn)
        have u2 := Numerics.nan_unordered (a := a) (b := n) (.inr hn)
        have u3 := Numerics.nan_unordered (a := n) (b := b) (.inl hn)
        have u4 := Numerics.nan_unordered (a := b) (b := n) (.inr hn)
        have l := lt_float a b
        change decide (a < b) = (decide (a ≤ b) && !decide (b ≤ a)) at l
        rw [decide_eq_true h] at l
        have l := l.symm
        simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not] at l
        simp [scoreCmp, partialCmp, f64, u1.2, u2.2, u3.2, u4.2, l.1, l.2] at t
      rw [sortV, t]; rfl
    rw [no]
    · exact ⟨_, rfl⟩
    · intro a b
      simp [cmpOf, rust, pairS, scoreCmp]
      cases partialCmp (f64 pow) b.2 a.2 <;> simp [rust]
  · intro x _; simp [rust, pairS]
end

/-! ## 10. The hypotheses hold together, and one of them is needed -/

/-- `InputOk` as a computation. -/
def inputCheck (c : Inputs Float) : Bool :=
  let ok := fun (b : Rat) (x : Option Float) => x.all fun v => v.isFinite && decide (ab (val v) ≤ b)
  (List.range 32).all (fun i => i == 30 ||
    ok (ScoreBounds.inputLimits i).mag (ScoreBounds.scoreAt (toS c.phoenix_scores) i)) &&
  ok 3600 c.user_video_continuation_secs && ok 7200 c.future_time_5m_centered_secs &&
  c.weighted_score.all Float.isFinite && c.author_exploration_bonus.isFinite

theorem input_checked {c : Inputs Float} (h : inputCheck c = true) : InputOk c := by
  simp only [inputCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have ok : ∀ {b : Rat} {x : Option Float},
      (x.all fun v => v.isFinite && decide (ab (val v) ≤ b)) = true → Within b x := by
    intro b x h v hv
    rw [show x = .some v from hv] at h
    simpa using h
  refine ⟨fun i n => ?_, ok h2, ok h3, fun s hs => ?_, h5⟩
  · by_cases l : i < 32
    · have := List.all_eq_true.mp h1 i (List.mem_range.mpr l)
      exact ok (by simpa [n] using this)
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 32 := ⟨i - 32, by omega⟩
      intro v hv; cases hv
  · rw [show c.weighted_score = .some s from hs] at h4; simpa using h4

/-- No prediction. -/
def blank : Scores Float where
  favorite_score := none
  reply_score := none
  retweet_score := none
  photo_expand_score := none
  video_open_score := none
  click_score := none
  open_link_score := none
  profile_click_score := none
  vqv_score := none
  share_score := none
  share_via_dm_score := none
  share_via_copy_link_score := none
  dwell_score := none
  quote_score := none
  quoted_click_score := none
  quoted_vqv_score := none
  follow_author_score := none
  not_interested_score := none
  block_author_score := none
  mute_author_score := none
  report_score := none
  not_dwelled_score := none
  post_unexplored_score := none
  post_video_score := none
  grok_analyze_score := none
  completion_score := none
  dwell_time := none
  click_dwell_time := none
  home_video_continuation_secs := none
  home_profile_visit_secs := none
  home_future_time_5m_secs := none

def post (author : Nat) (network : Bool) (p : Scores Float) : Inputs Float where
  phoenix_scores := p
  author_id := author
  in_network := some network
  is_reply := false
  is_retweet := false
  is_mutual_follow_author := false
  vqv_eligible := false
  quoted_vqv_eligible := false
  min_video_duration_ms := none
  cold_start_lift_to_rank := none
  weighted_score := none
  author_exploration_bonus := 0.0
  user_video_continuation_secs := none
  future_time_5m_centered_secs := none

/-- Two posts by one author, a cached post, and an out-of-network post with a harmful prediction. -/
def demo : List (ForYou.Context × Inputs Float) := [
  ({}, post 1 true { blank with favorite_score := some 0.2, reply_score := some 0.01 }),
  ({}, post 1 true { blank with favorite_score := some 0.1, dwell_time := some 12.5 }),
  ({}, { post 1 true blank with weighted_score := some 0.3 }),
  ({ follows := false }, post 2 false { blank with favorite_score := some 0.3, block_author_score := some 0.01 })]

/-- Evaluate a list computation in the kernel, with each sort replaced by its counting copy. -/
local macro "evaluate" : tactic => `(tactic|
  (simp only [ScoreBounds.poolCheck, authorRank, scoreOrder, ScoreBounds.settled, ScoreBounds.ordering, ScoreBounds.ranking,
      Scoring.valueScores, Scoring.valueScoresWith, Scoring.multipliers, Scoring.authorPoolCounts,
      Scoring.coldStart, Scoring.sortDesc, Scoring.descOrder, ScoreBounds.sort_fuel]
   decide +kernel))

theorem scores_inj {F : Type} {a b c d : List F} (h : scoresV a b = scoresV c d) : b = d := by
  simp only [scoresV, Val.struct.injEq, List.cons.injEq, Prod.mk.injEq, Val.list.injEq, true_and, and_true] at h
  exact List.map_inj_right (fun _ _ e => by injection e) |>.mp h.2

/-- Every hypothesis of `final_scores_f64` holds for `demo` with the correctly rounded power, so the
parsed Rust puts its four posts in the exact order. -/
theorem demo_final (mult : List (Arg Float) → Env Float → Res Float (Val Float)) (viewer : Nat) :
    ∃ weights weighted a b c d,
      run (paramCtx (f64 ScoreBounds.modelF.pow)) weightsFromParams
        [.struct "Params" (featureTable (f64 ScoreBounds.modelF.pow) vmParams), u64 viewer] = .some weights ∧
      run (scoresFnCtx (f64 ScoreBounds.modelF.pow) mult) computeValueScores
        [weights, plainCtx 0.75, .list (demo.map (·.2.enc))] = .some (scoresV weighted [a, b, c, d]) ∧
      d < b ∧ b < a ∧ a < c := by
  have F := final_scores_f64 (pow := ScoreBounds.modelF.pow) mult viewer demo (half_model _ (by decide))
    (fun p h => input_checked (List.all_eq_true.mp
      (by decide +kernel : (demo.all fun p => inputCheck p.2) = true) p h))
    (by
      intro p h
      simp only [demo, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact ⟨⟨rfl, rfl, rfl⟩, rfl, by decide +kernel, rfl⟩)
    (by
      have h : (demo.all fun p => p.2.weighted_score.all fun s =>
        decide (-1 / 128 ≤ val s) && decide (val s ≤ 1900)) = true := by decide +kernel
      intro p m s hs
      have := List.all_eq_true.mp h p m
      rw [show p.2.weighted_score = .some s from hs] at this
      simpa using this)
    (by
      have h : (demo.all fun p => p.2.weighted_score.isSome ||
        decide (Numerics.two (-37) < ab (ForYou.raw p.1 (exactI p.2).heads))) = true := by decide +kernel
      intro p m n
      have := List.all_eq_true.mp h p m
      rw [n] at this
      simpa using this)
    (by
      have h : ((List.range 4).all fun i => (List.range 4).all fun j =>
        match demo[i]?, demo[j]? with
        | .some p, .some q => i == j || p.2.author_id != q.2.author_id ||
          decide (Numerics.two (-36) < ab (ForYou.base p.1 (exactI p.2).heads (exactI p.2).weighted_score -
            ForYou.base q.1 (exactI q.2).heads (exactI q.2).weighted_score))
        | _, _ => true) = true := by decide +kernel
      intro i j p q n hi hj a
      have li : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
      have lj : j < 4 := (List.getElem?_eq_some_iff.mp hj).1
      have := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr li)) j (List.mem_range.mpr lj)
      simp only [hi, hj] at this
      right
      simpa [n, a] using this)
    (fun a => Nat.lt_of_le_of_lt List.count_le_length (by decide))
  obtain ⟨w, ws, scores, h1, h2, h3, h4⟩ := F
  match scores, h3 with
  | [a, b, c, d], _ =>
    refine ⟨w, ws, a, b, c, d, h1, h2, ?_⟩
    refine ⟨(h4 3 _ d rfl rfl).2 1 _ b rfl rfl ?_, (h4 1 _ b rfl rfl).2 0 _ a rfl rfl ?_,
      (h4 0 _ a rfl rfl).2 2 _ c rfl rfl ?_⟩ <;> evaluate

/-- A pool with a repeated author, a bonus, unknown network membership and a lift to rank 1. -/
def liftPool : List (Inputs Float) := [
  { post 1 true { blank with favorite_score := some 0.2 } with author_exploration_bonus := 0.05 },
  post 2 false { blank with favorite_score := some 0.3, block_author_score := some 0.01 },
  { post 1 true { blank with favorite_score := some 0.1 } with in_network := none },
  { post 3 true { blank with reply_score := some 0.001 } with cold_start_lift_to_rank := some 1 }]

theorem lift_pool_ok : ScoreBounds.PoolOk ScoreBounds.bonusCert ratLibm Scoring.defaults (ctxS (val 0.75))
    ((liftPool.map exactI).map toC) := ScoreBounds.pool_checked (by evaluate)

/-- The hypotheses of `lifted_bound` hold for `liftPool`. -/
theorem demo_lifted (viewer : Nat) (multF : List (Arg Float) → Env Float → Res Float (Val Float)) :
    ∃ wF weightedF scoresF,
      run (paramCtx (f64 ScoreBounds.modelF.pow)) weightsFromParams
        [.struct "Params" (featureTable (f64 ScoreBounds.modelF.pow) vmParams), u64 viewer] = .some wF ∧
      run (scoresFnCtx (f64 ScoreBounds.modelF.pow) multF) computeValueScores
        [wF, plainCtx 0.75, .list (liftPool.map Inputs.enc)] = .some (scoresV weightedF scoresF) ∧
      ScoreBounds.ranking scoresF = [0, 3, 2, 1] := by
  have F := lifted_bound (pow := ScoreBounds.modelF.pow) (o := 0.75) (cs := liftPool) plain_bonus viewer multF (fun _ _ => .panic)
    (half_model _ (by decide)) (by decide +kernel)
    (fun c h => input_checked (List.all_eq_true.mp
      (by decide +kernel : (liftPool.all inputCheck) = true) c h))
    lift_pool_ok
    (by
      intro c h r e
      have := List.all_eq_true.mp
        (by decide +kernel : (liftPool.all fun c => c.cold_start_lift_to_rank.all (· < 2 ^ 32)) = true) c h
      rw [e] at this
      simpa using this)
    (fun a => Nat.lt_of_le_of_lt List.count_le_length (by decide))
  obtain ⟨wF, wR, uF, uR, sF, sR, h1, h2, h3, h4, _, h6⟩ := F
  rw [defaults_source rat (by decide +kernel) rfl viewer] at h2
  cases h2
  have b := scores_reads rat_reads totals_rat rat_unit (fun _ _ => .panic) (defaults rat) (val 0.75)
    (liftPool.map exactI) rfl rfl rfl (sortable_rat _)
    (by intro c h r e
        have := List.all_eq_true.mp (by decide +kernel :
          ((liftPool.map exactI).all fun c => c.cold_start_lift_to_rank.all (· < 2 ^ 32)) = true) c h
        rw [e] at this
        simpa using this)
    (fun a => Nat.lt_of_le_of_lt List.count_le_length (by decide))
  rw [List.map_map] at b
  have e := scores_inj (Option.some.inj (h4.symm.trans b))
  subst e
  rw [weights_rat] at h6
  exact ⟨wF, uF, sF, h1, h3, (h6 (ScoreBounds.apart_checked (by evaluate))).trans (by evaluate)⟩

/-- A post whose bonus cancels its harmful prediction, beside a weak out-of-network post. -/
def seam : List (Inputs Float) := [
  post 1 false { blank with favorite_score := some 0.0002 },
  { post 2 true { blank with block_author_score := some 0.004 } with author_exploration_bonus := 0.1248 }]

/-- **The distance from zero cannot be dropped.** One parsed function, one pool, one set of
published weights. In `f64` the second post wins, in exact arithmetic the first does, by more than
`10 ^ -5`. -/
theorem seam_flip (multF : List (Arg Float) → Env Float → Res Float (Val Float))
    (multR : List (Arg Rat) → Env Rat → Res Rat (Val Rat)) :
    ∃ weightedF weightedR scoresF scoresR,
      run (scoresFnCtx (f64 ScoreBounds.modelF.pow) multF) computeValueScores
        [(defaults (f64 ScoreBounds.modelF.pow)).enc, plainCtx 0.75, .list (seam.map Inputs.enc)] =
          .some (scoresV weightedF scoresF) ∧
      run (scoresFnCtx rat multR) computeValueScores
        [(defaults rat).enc, plainCtx (val 0.75), .list ((seam.map exactI).map Inputs.enc)] =
          .some (scoresV weightedR scoresR) ∧
      ScoreBounds.ranking scoresF = [1, 0] ∧ ScoreBounds.ranking scoresR = [0, 1] ∧
      scoresR.getD 1 0 + 1 / 100000 < scoresR.getD 0 0 := by
  have a := f64_reads_source ScoreBounds.modelF.pow multF 0.75 seam
    (fun x h => by
      have := List.all_eq_true.mp (by evaluate : ((Scoring.coldStart (seam.map toC)
        (basesS (floatLibm ScoreBounds.modelF.pow) (defaults (f64 ScoreBounds.modelF.pow)) seam)).all
          fun x => !x.isNaN) = true) x h
      simpa using this)
    (by intro c h r e
        have := List.all_eq_true.mp
          (by decide +kernel : (seam.all fun c => c.cold_start_lift_to_rank.isNone) = true) c h
        rw [e] at this; cases this)
    (fun a => Nat.lt_of_le_of_lt List.count_le_length (by decide))
  have b := scores_reads rat_reads totals_rat rat_unit multR (defaults rat) (val 0.75) (seam.map exactI) rfl rfl rfl
    (sortable_rat _)
    (by intro c h r e
        have := List.all_eq_true.mp
          (by decide +kernel : ((seam.map exactI).all fun c => c.cold_start_lift_to_rank.isNone) = true) c h
        rw [e] at this; cases this)
    (fun a => Nat.lt_of_le_of_lt List.count_le_length (by decide))
  rw [weights_rat] at b
  exact ⟨_, _, _, _, a, b, by evaluate⟩

end Bridge.Machine
