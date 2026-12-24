/-!
# The six `dormant_in_network` terms at weight zero

xai-org/x-algorithm, release of 18 December 2026 `706805eb64838b32149655d53aad106794f71122`
against its child of 23 December 2026 `7e15606a396122627075f34345461fa9090c8ac2`.

The newer release adds six terms to the weighted sum of `xai-value-model/scoring.rs`, and their six
weights to the divisor in `xai-value-model/weights.rs`. This file models both versions on Lean's
binary64 `Float` and proves what the six weights do when each is `0.0` or `-0.0`.

* Machine arithmetic: sections 1 to 6. Every statement is about `Float`, whose operations Lean
  defines through `Float.Model`, so rounding, infinities, NaN and signed zeros are included.
* Exact arithmetic: section 7, over `Rat`. It is about nonzero weights and says nothing about rounding.

What is assumed, and not proved here:
* the definitions of section 3 follow the Rust. They are written by hand. `check.py` runs them
  against both compiled releases and compares bits;
* Rust's `f64` operations are the IEEE binary64 ones that `Float.Model` defines. `Float` has a single
  NaN, so the sign and payload bits of a Rust NaN are outside every statement here;
* both releases get the same shared weights and the same shared predictions;
* `powf` and the choice between two equal arguments of `max` are the same function in both builds.

The Rust text is by X and under the Apache License 2.0. This file has names and formulas from it.
Nothing here is imported, so the file needs only Lean 4.37.1.
-/
namespace ReleaseComparison.Score
open Float.Model
set_option autoImplicit false

/-! ## 1. Unpacking a float and packing it again changes nothing -/

abbrev B := Format.binary64

theorem sign_bits (v : BitVec 1) : (UnpackedFloat.Sign.ofBitVec v).toBitVec = v := by
  by_cases h : v = 0#1
  · rw [h]; rfl
  · have h1 : v = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      have hv := v.isLt
      have h0 : v.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
      change v.toNat = 1
      omega
    rw [h1]; rfl

theorem glue (b : BitVec (1 + 11 + 52)) :
    b.extractLsb' (52 + 11) 1 ++ b.extractLsb' 52 11 ++ b.extractLsb' 0 52 = b := by
  have h : b.extractLsb' (52 + 11) 1 ++ b.extractLsb' 52 11 = b.extractLsb' 52 (1 + 11) :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl
  rw [h]
  exact BitVec.extractLsb'_append_extractLsb'

theorem parts (b : BitVec B.numBits) :
    UnpackedFloat.packComponents B (UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := B) b))
      (UnpackedFloat.unpackExponent (spec := B) b) (UnpackedFloat.unpackMantissa (spec := B) b) = b := by
  unfold UnpackedFloat.packComponents
  rw [sign_bits]
  exact glue b

theorem ofNat_self {n : Nat} (v : BitVec n) : BitVec.ofNat n v.toNat = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

theorem ones : (-1#11 : BitVec 11).toNat = 2047 := by decide

/-- The biased exponent that `pack` computes. -/
theorem biased (x : Nat) :
    (((x : Int) - 1075) + B.exponentBias + B.mantissaBitsWithoutImplicit).toNat = x := by
  have hbias : (B.exponentBias : Int) = 1023 := by decide
  rw [hbias]
  change ((x : Int) - 1075 + 1023 + 52).toNat = x
  omega

theorem pack_normal (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (hm : 0 < m) (x : Nat)
    (h1 : 2 ^ 52 ≤ m) (h2 : m < 2 ^ 53) (he : e = (x : Int) - 1075) (hx : x < 2047) :
    UnpackedFloat.pack B (.finite s m e hm) =
      UnpackedFloat.packComponents B s (BitVec.ofNat _ x) (BitVec.ofNat _ m) := by
  subst he
  have h3 : ¬ (2 ^ B.exponentBits ≤
      ((x : Int) - 1075 + B.exponentBias + B.mantissaBitsWithoutImplicit).toNat + 1) := by
    rw [biased]
    change ¬ (2048 ≤ x + 1)
    omega
  have h4 : m.log2 + 1 = B.mantissaBits := by
    rw [show B.mantissaBits = 53 from by decide, (Nat.log2_eq_iff (by omega)).2 ⟨h1, h2⟩]
  have h5 := congrArg (fun y => UnpackedFloat.packComponents B s (BitVec.ofNat _ y) (BitVec.ofNat _ m)) (biased x)
  unfold UnpackedFloat.pack
  refine (ite_eq_right h3).trans ?_
  refine (ite_eq_left h4).trans ?_
  exact h5

theorem pack_subnormal (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (hm : 0 < m) (x : Nat)
    (h2 : m < 2 ^ 52) (he : e = (x : Int) - 1075) (hx : x < 2047) :
    UnpackedFloat.pack B (.finite s m e hm) =
      UnpackedFloat.packComponents B s 0#_ (BitVec.ofNat _ m) := by
  subst he
  have h3 : ¬ (2 ^ B.exponentBits ≤
      ((x : Int) - 1075 + B.exponentBias + B.mantissaBitsWithoutImplicit).toNat + 1) := by
    rw [biased]
    change ¬ (2048 ≤ x + 1)
    omega
  have h4 : ¬ (m.log2 + 1 = B.mantissaBits) := by
    rw [show B.mantissaBits = 53 from by decide]
    have := (Nat.log2_lt (n := m) (k := 52) (by omega)).2 h2
    omega
  unfold UnpackedFloat.pack
  refine (ite_eq_right h3).trans ?_
  exact ite_eq_right h4

/-- Packing inverts unpacking on every bit pattern that a `Float` can hold. -/
theorem pack_unpack (b : BitVec B.numBits) (v : B.Valid b) :
    UnpackedFloat.pack B (UnpackedFloat.unpack B b) = b := by
  have he := (UnpackedFloat.unpackExponent (spec := B) b).isLt
  have hm := (UnpackedFloat.unpackMantissa (spec := B) b).isLt
  change (UnpackedFloat.unpackExponent (spec := B) b).toNat < 2 ^ 11 at he
  change (UnpackedFloat.unpackMantissa (spec := B) b).toNat < 2 ^ 52 at hm
  have hp := parts b
  unfold UnpackedFloat.unpack
  dsimp only
  split
  · rename_i h0
    split
    · rename_i h1
      rw [h0, h1] at hp
      exact hp
    · rename_i h1
      exact (v.eq_packedNaN h0 h1).symm
  · rename_i h0
    split
    · rename_i h1
      split
      · rename_i h2
        rw [h1, h2] at hp
        exact hp
      · refine (pack_subnormal _ _ _ _ 1 hm ?_ (by decide)).trans ?_
        · rw [h1]; decide +kernel
        · rw [h1] at hp
          rw [ofNat_self (UnpackedFloat.unpackMantissa (spec := B) b)]
          exact hp
    · have hx : (UnpackedFloat.unpackExponent (spec := B) b).toNat < 2047 := by
        have : (UnpackedFloat.unpackExponent (spec := B) b).toNat ≠ 2047 :=
          fun e => h0 (BitVec.eq_of_toNat_eq (e.trans ones.symm))
        omega
      have hv : (1#1 ++ UnpackedFloat.unpackMantissa (spec := B) b).toNat =
          2 ^ 52 + (UnpackedFloat.unpackMantissa (spec := B) b).toNat := by
        rw [BitVec.toNat_append]
        change (1 <<< 52) ||| _ = _
        rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]
      have hr : BitVec.ofNat B.mantissaBitsWithoutImplicit
          (1#1 ++ UnpackedFloat.unpackMantissa (spec := B) b).toNat =
          UnpackedFloat.unpackMantissa (spec := B) b := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hv]
        change (2 ^ 52 + (UnpackedFloat.unpackMantissa (spec := B) b).toNat) % 2 ^ 52 = _
        omega
      refine (pack_normal _ _ _ _ (UnpackedFloat.unpackExponent (spec := B) b).toNat ?_ ?_ ?_ hx).trans ?_
      · rw [hv]; omega
      · rw [hv]; omega
      · change ((UnpackedFloat.unpackExponent (spec := B) b).toNat : Int) - (1023 + 52) = _
        omega
      · rw [ofNat_self (UnpackedFloat.unpackExponent (spec := B) b), hr]
        exact hp

def un (x : Float) : UnpackedFloat := x.toModel.unpack
def re (u : UnpackedFloat) : Float := Float.ofModel (Float.Model.pack u)

theorem re_un (x : Float) : re (un x) = x := by
  obtain ⟨⟨b, v⟩⟩ := x
  have h : UInt64.ofBitVec (UnpackedFloat.pack B (UnpackedFloat.unpack B b.toBitVec)) = b :=
    (congrArg UInt64.ofBitVec (pack_unpack b.toBitVec v)).trans rfl
  have same : ∀ (c d : UInt64) (hc : B.Valid c.toBitVec) (hd : B.Valid d.toBitVec), c = d →
      Float.ofModel (Float.Model.mk c hc) = Float.ofModel (Float.Model.mk d hd) := by
    intro c d hc hd e
    subst e
    rfl
  exact same _ _ _ _ h

/-! ## 2. Zeros in binary64 -/

/-- `x` is `0.0` or `-0.0`. -/
def IsZero (x : Float) : Prop := ∃ s, un x = .zero s

theorem un_zero (s : UnpackedFloat.Sign) : un (re (.zero s)) = .zero s := by cases s <;> rfl

theorem plus_zero : (0.0 : Float) = re (.zero .positive) := by decide +kernel
theorem minus_zero : (-0.0 : Float) = re (.zero .negative) := by decide +kernel

theorem isZero_plus : IsZero 0.0 := ⟨.positive, by rw [plus_zero]; exact un_zero _⟩
theorem isZero_minus : IsZero (-0.0) := ⟨.negative, by rw [minus_zero]; exact un_zero _⟩

theorem zero_cases {x : Float} (h : IsZero x) : x = 0.0 ∨ x = -0.0 := by
  obtain ⟨s, hs⟩ := h
  have e := re_un x
  rw [hs] at e
  cases s with
  | negative => exact Or.inr (e.symm.trans minus_zero.symm)
  | positive => exact Or.inl (e.symm.trans plus_zero.symm)

/-- The same number: the same bits, or two zeros. -/
def Same (x y : Float) : Prop := x = y ∨ (IsZero x ∧ IsZero y)

theorem same_refl (x : Float) : Same x x := Or.inl rfl

theorem same_trans {x y z : Float} (h : Same x y) (k : Same y z) : Same x z := by
  rcases h with rfl | ⟨hx, hy⟩
  · exact k
  · rcases k with rfl | ⟨_, hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

theorem same_eq {x y : Float} (h : Same x y) (hy : ¬ IsZero y) : x = y := by
  rcases h with h | ⟨_, z⟩
  · exact h
  · exact (hy z).elim

/-- Adding a zero to anything but a zero gives it back, bit for bit. Infinities and NaN are included. -/
theorem add_zero_right {x z : Float} (hz : IsZero z) (hx : ¬ IsZero x) : x + z = x := by
  obtain ⟨s, hs⟩ := hz
  have e : x + z = re (UnpackedFloat.add B (un x) (un z)) := rfl
  have k : UnpackedFloat.add B (un x) (un z) = un x := by
    rw [hs]
    cases h : un x with
    | infinity _ => rfl
    | notANumber => rfl
    | zero t => exact (hx ⟨t, h⟩).elim
    | finite _ _ _ _ => rfl
  rw [e, k, re_un]

theorem zero_add_left {z x : Float} (hz : IsZero z) (hx : ¬ IsZero x) : z + x = x := by
  obtain ⟨s, hs⟩ := hz
  have e : z + x = re (UnpackedFloat.add B (un z) (un x)) := rfl
  have k : UnpackedFloat.add B (un z) (un x) = un x := by
    rw [hs]
    cases h : un x with
    | infinity _ => rfl
    | notANumber => rfl
    | zero t => exact (hx ⟨t, h⟩).elim
    | finite _ _ _ _ => rfl
  rw [e, k, re_un]

theorem zero_add_zero {x z : Float} (hx : IsZero x) (hz : IsZero z) : IsZero (x + z) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hz
  have e : x + z = re (UnpackedFloat.add B (un x) (un z)) := rfl
  have k : UnpackedFloat.add B (.zero s) (.zero t) = .zero (if s == t then s else .positive) := by
    cases s <;> cases t <;> rfl
  rw [e, hs, ht, k]
  exact ⟨_, un_zero _⟩

theorem same_add_zero {x z : Float} (hz : IsZero z) : Same (x + z) x := by
  by_cases hx : IsZero x
  · exact Or.inr ⟨zero_add_zero hx hz, hx⟩
  · exact Or.inl (add_zero_right hz hx)

/-- The only number that an added zero can change is `-0.0`, which `0.0` turns into `0.0`. -/
theorem add_zero_exact {x z : Float} (hz : IsZero z) (hx : x ≠ -0.0) : x + z = x := by
  by_cases h : IsZero x
  · rcases zero_cases h with rfl | rfl
    · rcases zero_cases hz with rfl | rfl
      · decide +kernel
      · decide +kernel
    · exact (hx rfl).elim
  · exact add_zero_right hz h

theorem same_add {x y : Float} (h : Same x y) (c : Float) : Same (x + c) (y + c) := by
  rcases h with rfl | ⟨hx, hy⟩
  · exact same_refl _
  · by_cases hc : IsZero c
    · exact Or.inr ⟨zero_add_zero hx hc, zero_add_zero hy hc⟩
    · exact Or.inl ((zero_add_left hx hc).trans (zero_add_left hy hc).symm)

theorem same_mul_left {x y : Float} (h : Same x y) (a : Float) : Same (a * x) (a * y) := by
  rcases h with rfl | ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  · exact same_refl _
  · have ex : a * x = re (UnpackedFloat.mul B (un a) (un x)) := rfl
    have ey : a * y = re (UnpackedFloat.mul B (un a) (un y)) := rfl
    rw [ex, ey, hs, ht]
    cases un a with
    | infinity _ => exact same_refl _
    | notANumber => exact same_refl _
    | zero r => exact Or.inr ⟨⟨r * s, un_zero _⟩, ⟨r * t, un_zero _⟩⟩
    | finite r _ _ _ => exact Or.inr ⟨⟨r * s, un_zero _⟩, ⟨r * t, un_zero _⟩⟩

theorem same_mul_right {x y : Float} (h : Same x y) (a : Float) : Same (x * a) (y * a) := by
  rcases h with rfl | ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  · exact same_refl _
  · have ex : x * a = re (UnpackedFloat.mul B (un x) (un a)) := rfl
    have ey : y * a = re (UnpackedFloat.mul B (un y) (un a)) := rfl
    rw [ex, ey, hs, ht]
    cases un a with
    | infinity _ => exact same_refl _
    | notANumber => exact same_refl _
    | zero r => exact Or.inr ⟨⟨s * r, un_zero _⟩, ⟨t * r, un_zero _⟩⟩
    | finite r _ _ _ => exact Or.inr ⟨⟨s * r, un_zero _⟩, ⟨t * r, un_zero _⟩⟩

/-- Anything times a zero is a zero or NaN. It is NaN for an infinite or NaN factor. -/
theorem times_zero {a z : Float} (hz : IsZero z) : IsZero (a * z) ∨ a * z = re .notANumber := by
  obtain ⟨s, hs⟩ := hz
  have e : a * z = re (UnpackedFloat.mul B (un a) (un z)) := rfl
  rw [e, hs]
  cases un a with
  | infinity _ => exact Or.inr rfl
  | notANumber => exact Or.inr rfl
  | zero r => exact Or.inl ⟨r * s, un_zero _⟩
  | finite r _ _ _ => exact Or.inl ⟨r * s, un_zero _⟩

theorem nan_not_finite : (re .notANumber).isFinite = false := by decide +kernel

theorem not_lt_zero {x : Float} (h : IsZero x) : ¬ x < 0.0 := by
  rcases zero_cases h with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem zero_not_lt {x : Float} (h : IsZero x) : ¬ 0.0 < x := by
  rcases zero_cases h with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem beq_zero {x : Float} (h : IsZero x) : (x == 0.0) = true := by
  rcases zero_cases h with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem beq_self {x : Float} (h : IsZero x) : (x == x) = true := by
  rcases zero_cases h with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem beq_not_zero {x : Float} (h : ¬ IsZero x) : ¬ (x == 0.0) = true := by
  have e : (x == 0.0) = UnpackedFloat.beq (un x) (un 0.0) := rfl
  have z : un 0.0 = .zero .positive := by rw [plus_zero]; exact un_zero _
  have k : UnpackedFloat.beq (un x) (.zero .positive) = false := by
    cases hx : un x with
    | infinity t => cases t <;> rfl
    | notANumber => rfl
    | zero t => exact (h ⟨t, hx⟩).elim
    | finite t _ _ _ => cases t <;> rfl
  rw [e, z, k]
  exact Bool.false_ne_true

theorem not_isZero {x : Float} (h : (x == 0.0) = false) : ¬ IsZero x := by
  intro z
  have e := (beq_zero z).symm.trans h
  cases e

/-! ## 3. The two versions of the value model

Field names are the Rust names. `Dormant` and `DormantScores` hold the fields that only the newer
release has, without the prefix `dormant_in_network_` and the suffix `_score`. -/

/-- `ValueModelWeights` of 18 December. The defaults are those of Rust's `Default`. -/
structure Weights where
  favorite : Float := 0.0
  reply : Float := 0.0
  retweet : Float := 0.0
  photo_expand : Float := 0.0
  video_open : Float := 0.0
  click : Float := 0.0
  open_link : Float := 0.0
  profile_click : Float := 0.0
  vqv : Float := 0.0
  share : Float := 0.0
  share_via_dm : Float := 0.0
  share_via_copy_link : Float := 0.0
  dwell : Float := 0.0
  quote : Float := 0.0
  quoted_click : Float := 0.0
  quoted_vqv : Float := 0.0
  follow_author : Float := 0.0
  post_unexplored : Float := 0.0
  post_unexplored_include_out_of_network : Bool := false
  post_video : Float := 0.0
  grok_analyze : Float := 0.0
  completion : Float := 0.0
  completion_min_video_duration_ms : Int := 0
  not_interested : Float := 0.0
  block_author : Float := 0.0
  mute_author : Float := 0.0
  report : Float := 0.0
  not_dwelled : Float := 0.0
  cont_dwell_time : Float := 0.0
  cont_click_dwell_time : Float := 0.0
  video_continuation : Float := 0.0
  user_video_continuation : Float := 0.0
  profile_visit_secs : Float := 0.0
  future_time_5m : Float := 0.0
  min_video_duration_ms : Int := 0
  enable_quoted_vqv_duration_check : Bool := false
  bidirectional_follow_reply_weight_boost : Float := 0.0
  bidirectional_follow_dwell_weight_boost : Float := 0.0
  enable_author_diversity : Bool := false
  author_diversity_decay : Float := 0.0
  author_diversity_floor : Float := 0.0
  oon_rescore_in_network_replies_retweets : Bool := false
  multiplier_pre_offset : Bool := false
  multiplicative : Bool := false
  not_dwelled_power_exponent : Float := 0.0
  not_dwelled_power_offset : Float := 0.0
  engage_bias : Float := 0.0

/-- The six weights that 23 December adds. -/
structure Dormant where
  favorite : Float := 0.0
  dwell : Float := 0.0
  large_dwell : Float := 0.0
  large_favorite : Float := 0.0
  retweet : Float := 0.0
  favorite_or_retweet : Float := 0.0

/-- `PhoenixScores` of 18 December. -/
structure Scores where
  favorite_score : Option Float := none
  reply_score : Option Float := none
  retweet_score : Option Float := none
  photo_expand_score : Option Float := none
  video_open_score : Option Float := none
  click_score : Option Float := none
  open_link_score : Option Float := none
  profile_click_score : Option Float := none
  vqv_score : Option Float := none
  share_score : Option Float := none
  share_via_dm_score : Option Float := none
  share_via_copy_link_score : Option Float := none
  dwell_score : Option Float := none
  quote_score : Option Float := none
  quoted_click_score : Option Float := none
  quoted_vqv_score : Option Float := none
  follow_author_score : Option Float := none
  not_interested_score : Option Float := none
  block_author_score : Option Float := none
  mute_author_score : Option Float := none
  report_score : Option Float := none
  not_dwelled_score : Option Float := none
  post_unexplored_score : Option Float := none
  post_video_score : Option Float := none
  grok_analyze_score : Option Float := none
  completion_score : Option Float := none
  dwell_time : Option Float := none
  click_dwell_time : Option Float := none
  home_video_continuation_secs : Option Float := none
  home_profile_visit_secs : Option Float := none
  home_future_time_5m_secs : Option Float := none

/-- The six predictions that 23 December adds. -/
structure DormantScores where
  favorite : Option Float := none
  dwell : Option Float := none
  large_dwell : Option Float := none
  large_favorite : Option Float := none
  retweet : Option Float := none
  favorite_or_retweet : Option Float := none

/-- `CandidateScoringInputs`, the same struct in both releases apart from the six predictions. -/
structure Cand where
  phoenix_scores : Scores := {}
  author_id : Nat := 0
  in_network : Option Bool := none
  is_reply : Bool := false
  is_retweet : Bool := false
  is_mutual_follow_author : Bool := false
  vqv_eligible : Bool := false
  quoted_vqv_eligible : Bool := false
  min_video_duration_ms : Option Int := none
  cold_start_lift_to_rank : Option Nat := none
  weighted_score : Option Float := none
  author_exploration_bonus : Float := 0.0
  user_video_continuation_secs : Option Float := none
  future_time_5m_centered_secs : Option Float := none

/-- What Rust leaves open: the precision of `powf`, and which of two equal numbers `f64::max` returns.
That choice shows only for `0.0` against `-0.0`. -/
structure Host where
  pow : Float → Float → Float
  tie : Float → Float → Float
  tie_mem : ∀ a b, tie a b = a ∨ tie a b = b

/-- `f64::max`. A NaN argument is ignored. -/
def Host.max (H : Host) (a b : Float) : Float :=
  if a < b then b else if b < a then a else
    if (a == a) = true then (if (b == b) = true then H.tie a b else a) else b

def applyW (score : Option Float) (weight : Float) : Float := score.getD 0.0 * weight

def product : Option Float → Option Float → Option Float
  | some p, some v => some (p * v)
  | _, _ => none

def boostEligible (c : Cand) : Bool := !c.is_reply && !c.is_retweet && c.is_mutual_follow_author

def replyWeight (w : Weights) (c : Cand) : Float :=
  if w.bidirectional_follow_reply_weight_boost != 0.0 && boostEligible c then
    w.reply + w.bidirectional_follow_reply_weight_boost else w.reply

def dwellWeight (w : Weights) (c : Cand) : Float :=
  if w.bidirectional_follow_dwell_weight_boost != 0.0 && boostEligible c then
    w.dwell + w.bidirectional_follow_dwell_weight_boost else w.dwell

def completionOf (w : Weights) (c : Cand) : Float :=
  match c.phoenix_scores.completion_score, c.min_video_duration_ms with
  | some p, some ms =>
    if p.isFinite && decide (w.completion_min_video_duration_ms < ms) then
      (if p < 0.0 then 0.0 else if 1.0 < p then 1.0 else p) else 0.0
  | _, _ => 0.0

def futureTerm (w : Weights) (c : Cand) : Float :=
  if (applyW c.future_time_5m_centered_secs w.future_time_5m).isFinite then
    applyW c.future_time_5m_centered_secs w.future_time_5m else 0.0

/-- `weighted_terms` of 18 December: 31 terms. -/
def terms18 (w : Weights) (c : Cand) : List (String × Float) :=
  [("favorite", applyW c.phoenix_scores.favorite_score w.favorite),
   ("reply", applyW c.phoenix_scores.reply_score (replyWeight w c)),
   ("retweet", applyW c.phoenix_scores.retweet_score w.retweet),
   ("photo_expand", applyW c.phoenix_scores.photo_expand_score w.photo_expand),
   ("video_open", applyW c.phoenix_scores.video_open_score w.video_open),
   ("click", applyW c.phoenix_scores.click_score w.click),
   ("open_link", applyW c.phoenix_scores.open_link_score w.open_link),
   ("profile_click", applyW c.phoenix_scores.profile_click_score w.profile_click),
   ("vqv", applyW c.phoenix_scores.vqv_score (if c.vqv_eligible then w.vqv else 0.0)),
   ("share", applyW c.phoenix_scores.share_score w.share),
   ("share_via_dm", applyW c.phoenix_scores.share_via_dm_score w.share_via_dm),
   ("share_via_copy_link", applyW c.phoenix_scores.share_via_copy_link_score w.share_via_copy_link),
   ("dwell", applyW c.phoenix_scores.dwell_score (dwellWeight w c)),
   ("quote", applyW c.phoenix_scores.quote_score w.quote),
   ("quoted_click", applyW c.phoenix_scores.quoted_click_score w.quoted_click),
   ("quoted_vqv", applyW c.phoenix_scores.quoted_vqv_score (if c.quoted_vqv_eligible then w.quoted_vqv else 0.0)),
   ("dwell_time", applyW c.phoenix_scores.dwell_time w.cont_dwell_time),
   ("click_dwell_time", applyW c.phoenix_scores.click_dwell_time w.cont_click_dwell_time),
   ("video_continuation", applyW (product c.phoenix_scores.video_open_score
      c.phoenix_scores.home_video_continuation_secs) w.video_continuation * (1.0 + w.completion * completionOf w c)),
   ("user_video_continuation", applyW (product c.phoenix_scores.video_open_score
      c.user_video_continuation_secs) w.user_video_continuation),
   ("profile_visit_secs", applyW (product c.phoenix_scores.profile_click_score
      c.phoenix_scores.home_profile_visit_secs) w.profile_visit_secs),
   ("follow_author", applyW c.phoenix_scores.follow_author_score w.follow_author),
   ("not_interested", applyW c.phoenix_scores.not_interested_score w.not_interested),
   ("block_author", applyW c.phoenix_scores.block_author_score w.block_author),
   ("mute_author", applyW c.phoenix_scores.mute_author_score w.mute_author),
   ("report", applyW c.phoenix_scores.report_score w.report),
   ("not_dwelled", applyW c.phoenix_scores.not_dwelled_score w.not_dwelled),
   ("post_unexplored", applyW c.phoenix_scores.post_unexplored_score
      (if w.post_unexplored_include_out_of_network || c.in_network == some true then w.post_unexplored else 0.0)),
   ("post_video", applyW c.phoenix_scores.post_video_score w.post_video),
   ("grok_analyze", applyW c.phoenix_scores.grok_analyze_score w.grok_analyze),
   ("future_time_5m", futureTerm w c)]

/-- `dormant_in_network_term`. -/
def dormantTerm (network : Option Bool) (score : Option Float) (weight : Float) : Float :=
  if network != some true then 0.0
  else if (applyW score weight).isFinite then applyW score weight else 0.0

/-- The six entries that 23 December appends to `weighted_terms`. -/
def dormantTerms (d : Dormant) (network : Option Bool) (s : DormantScores) : List (String × Float) :=
  [("dormant_in_network_favorite", dormantTerm network s.favorite d.favorite),
   ("dormant_in_network_dwell", dormantTerm network s.dwell d.dwell),
   ("dormant_in_network_large_dwell", dormantTerm network s.large_dwell d.large_dwell),
   ("dormant_in_network_large_favorite", dormantTerm network s.large_favorite d.large_favorite),
   ("dormant_in_network_retweet", dormantTerm network s.retweet d.retweet),
   ("dormant_in_network_favorite_or_retweet", dormantTerm network s.favorite_or_retweet d.favorite_or_retweet)]

/-- `weighted_terms` of 23 December: 37 terms. -/
def terms23 (w : Weights) (d : Dormant) (c : Cand) (s : DormantScores) : List (String × Float) :=
  terms18 w c ++ dormantTerms d c.in_network s

/-- `compute_weighted_score`. Rust's `Sum for f64` starts from `-0.0`. -/
def weightedSum (ts : List (String × Float)) : Float := (ts.map (·.2)).foldl (· + ·) (-0.0)

/-- The filter of `engage_sum`. -/
def engages (name : String) : Bool := name != "dwell_time" && name != "not_dwelled"
def engageSum (ts : List (String × Float)) : Float := weightedSum (ts.filter fun t => engages t.1)

/-- `positive_sum` of 18 December. -/
def positive18 (w : Weights) : Float :=
  w.favorite + w.reply + w.retweet + w.photo_expand + w.video_open + w.click + w.open_link +
  w.profile_click + w.vqv + w.share + w.share_via_dm + w.share_via_copy_link + w.dwell + w.quote +
  w.quoted_click + w.quoted_vqv + w.follow_author + w.post_unexplored + w.post_video + w.grok_analyze

/-- `positive_sum` of 23 December. -/
def positive23 (w : Weights) (d : Dormant) : Float :=
  positive18 w + d.favorite + d.dwell + d.large_dwell + d.large_favorite + d.retweet + d.favorite_or_retweet

def negativeSum (w : Weights) : Float :=
  -(w.not_interested + w.block_author + w.mute_author + w.report + w.not_dwelled)
def multNegativeSum (w : Weights) : Float := -(w.not_interested + w.block_author + w.mute_author + w.report)

/-- `offset_negative_sum`, the same in both releases. -/
def offsetNegative (w : Weights) : Float := if w.multiplicative then multNegativeSum w else negativeSum w

/-- `offset_total_sum`, the divisor, from a `positive_sum`. -/
def total (w : Weights) (positive : Float) : Float :=
  if w.multiplicative then positive + w.engage_bias + multNegativeSum w else positive + negativeSum w

/-- `offset_score` for a divisor `t`. -/
def offsetWith (H : Host) (t negative score : Float) : Float :=
  if (t == 0.0) = true then H.max score 0.0
  else if score < 0.0 then (score + negative) / t * 0.001 else score + 0.001

/-- `unoffset_score` for a divisor `t`. -/
def unoffsetWith (t negative score : Float) : Float :=
  if (t == 0.0) = true then score
  else if score < 0.001 then score / 0.001 * t - negative else score - 0.001

def skipScore (H : Host) (w : Weights) (c : Cand) : Float :=
  match c.phoenix_scores.not_dwelled_score with
  | none => 1.0
  | some p => if !p.isFinite || w.not_dwelled_power_exponent == 0.0 then 1.0 else
      H.pow (H.max (p + H.max w.not_dwelled_power_offset 0.01) 0.000001) w.not_dwelled_power_exponent

def timeFactor (H : Host) (w : Weights) (c : Cand) : Float :=
  1.0 + H.max (applyW c.phoenix_scores.dwell_time w.cont_dwell_time) 0.0

/-- `fuse_heads` with `multiplicative_score`, for a divisor and a list of terms. -/
def fuseWith (H : Host) (w : Weights) (c : Cand) (t : Float) (ts : List (String × Float)) : Float :=
  if w.multiplicative = true then
    (if engageSum ts + w.engage_bias < 0.0 then
      offsetWith H t (offsetNegative w) (engageSum ts + w.engage_bias)
    else offsetWith H t (offsetNegative w) (skipScore H w c * (engageSum ts + w.engage_bias) * timeFactor H w c))
  else offsetWith H t (offsetNegative w) (weightedSum ts)

def weighted18 (w : Weights) (c : Cand) : Float := weightedSum (terms18 w c)
def weighted23 (w : Weights) (d : Dormant) (c : Cand) (s : DormantScores) : Float := weightedSum (terms23 w d c s)

def fuse18 (H : Host) (w : Weights) (c : Cand) : Float := fuseWith H w c (total w (positive18 w)) (terms18 w c)
def fuse23 (H : Host) (w : Weights) (d : Dormant) (c : Cand) (s : DormantScores) : Float :=
  fuseWith H w c (total w (positive23 w d)) (terms23 w d c s)

def offset18 (H : Host) (w : Weights) (x : Float) : Float :=
  offsetWith H (total w (positive18 w)) (offsetNegative w) x
def offset23 (H : Host) (w : Weights) (d : Dormant) (x : Float) : Float :=
  offsetWith H (total w (positive23 w d)) (offsetNegative w) x
def unoffset18 (w : Weights) (x : Float) : Float := unoffsetWith (total w (positive18 w)) (offsetNegative w) x
def unoffset23 (w : Weights) (d : Dormant) (x : Float) : Float :=
  unoffsetWith (total w (positive23 w d)) (offsetNegative w) x

/-! ## 4. The new terms -/

/-- Each of the six new weights is `0.0` or `-0.0`. -/
structure AllZero (d : Dormant) : Prop where
  favorite : IsZero d.favorite
  dwell : IsZero d.dwell
  large_dwell : IsZero d.large_dwell
  large_favorite : IsZero d.large_favorite
  retweet : IsZero d.retweet
  favorite_or_retweet : IsZero d.favorite_or_retweet

/-- A zero weight gives a zero term for every prediction, NaN and infinities included. -/
theorem dormant_term_zero (network : Option Bool) (score : Option Float) {weight : Float} (h : IsZero weight) :
    IsZero (dormantTerm network score weight) := by
  unfold dormantTerm
  split
  · exact isZero_plus
  · split
    · rename_i f
      rcases times_zero (a := score.getD 0.0) h with z | z
      · exact z
      · have e : applyW score weight = re .notANumber := z
        rw [e, nan_not_finite] at f
        cases f
    · exact isZero_plus

/-- For any weight, a new term is finite. By itself it cannot bring NaN or an infinity into the sum. -/
theorem dormant_term_finite (network : Option Bool) (score : Option Float) (weight : Float) :
    (dormantTerm network score weight).isFinite = true := by
  unfold dormantTerm
  split
  · decide +kernel
  · split
    · assumption
    · decide +kernel

/-- For any weight, a post that is not known to be in network gets `0.0` from each new term. -/
theorem dormant_term_outside {network : Option Bool} (h : network ≠ some true) (score : Option Float)
    (weight : Float) : dormantTerm network score weight = 0.0 := by
  rcases network with _ | _ | _
  · rfl
  · rfl
  · exact (h rfl).elim

theorem six_same {x a b c d e f : Float} (ha : IsZero a) (hb : IsZero b) (hc : IsZero c) (hd : IsZero d)
    (he : IsZero e) (hf : IsZero f) : Same (x + a + b + c + d + e + f) x :=
  same_trans (same_add_zero hf) (same_trans (same_add_zero he) (same_trans (same_add_zero hd)
    (same_trans (same_add_zero hc) (same_trans (same_add_zero hb) (same_add_zero ha)))))

theorem six_exact {x a b c d e f : Float} (ha : IsZero a) (hb : IsZero b) (hc : IsZero c) (hd : IsZero d)
    (he : IsZero e) (hf : IsZero f) (hx : x ≠ -0.0) : x + a + b + c + d + e + f = x := by
  rw [add_zero_exact ha hx, add_zero_exact hb hx, add_zero_exact hc hx, add_zero_exact hd hx,
    add_zero_exact he hx, add_zero_exact hf hx]

theorem sum_append (ts : List (String × Float)) (n₁ n₂ n₃ n₄ n₅ n₆ : String) (a b c d e f : Float) :
    weightedSum (ts ++ [(n₁, a), (n₂, b), (n₃, c), (n₄, d), (n₅, e), (n₆, f)]) =
      weightedSum ts + a + b + c + d + e + f := by
  unfold weightedSum
  rw [List.map_append, List.foldl_append]
  rfl

theorem filter_keeps (p : String → Bool) (n : String) (x : Float) (ts : List (String × Float)) (h : p n = true) :
    ((n, x) :: ts).filter (fun t => p t.1) = (n, x) :: ts.filter (fun t => p t.1) :=
  List.filter_cons_of_pos (p := fun t : String × Float => p t.1) (a := (n, x)) h

theorem filter_six (p : String → Bool) {n₁ n₂ n₃ n₄ n₅ n₆ : String} (a b c d e f : Float)
    (h₁ : p n₁ = true) (h₂ : p n₂ = true) (h₃ : p n₃ = true) (h₄ : p n₄ = true) (h₅ : p n₅ = true)
    (h₆ : p n₆ = true) :
    [(n₁, a), (n₂, b), (n₃, c), (n₄, d), (n₅, e), (n₆, f)].filter (fun t => p t.1) =
      [(n₁, a), (n₂, b), (n₃, c), (n₄, d), (n₅, e), (n₆, f)] := by
  rw [filter_keeps p _ _ _ h₁, filter_keeps p _ _ _ h₂, filter_keeps p _ _ _ h₃, filter_keeps p _ _ _ h₄,
    filter_keeps p _ _ _ h₅, filter_keeps p _ _ _ h₆, List.filter_nil]

theorem names_engage :
    engages "dormant_in_network_favorite" = true ∧ engages "dormant_in_network_dwell" = true ∧
    engages "dormant_in_network_large_dwell" = true ∧ engages "dormant_in_network_large_favorite" = true ∧
    engages "dormant_in_network_retweet" = true ∧ engages "dormant_in_network_favorite_or_retweet" = true := by
  decide +kernel

/-- The six terms are added to the end of the old sum, one rounding each. True for all weights. -/
theorem weighted23_adds (w : Weights) (d : Dormant) (c : Cand) (s : DormantScores) :
    weighted23 w d c s = weighted18 w c +
      dormantTerm c.in_network s.favorite d.favorite + dormantTerm c.in_network s.dwell d.dwell +
      dormantTerm c.in_network s.large_dwell d.large_dwell +
      dormantTerm c.in_network s.large_favorite d.large_favorite +
      dormantTerm c.in_network s.retweet d.retweet +
      dormantTerm c.in_network s.favorite_or_retweet d.favorite_or_retweet :=
  sum_append (terms18 w c) _ _ _ _ _ _ _ _ _ _ _ _

/-- The same for the sum that the multiplicative mode uses. None of the six names is filtered out. -/
theorem engage23_adds (w : Weights) (d : Dormant) (c : Cand) (s : DormantScores) :
    engageSum (terms23 w d c s) = engageSum (terms18 w c) +
      dormantTerm c.in_network s.favorite d.favorite + dormantTerm c.in_network s.dwell d.dwell +
      dormantTerm c.in_network s.large_dwell d.large_dwell +
      dormantTerm c.in_network s.large_favorite d.large_favorite +
      dormantTerm c.in_network s.retweet d.retweet +
      dormantTerm c.in_network s.favorite_or_retweet d.favorite_or_retweet := by
  unfold engageSum terms23 dormantTerms
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := names_engage
  rw [List.filter_append, filter_six engages _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆]
  exact sum_append _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## 5. The two releases agree when the six weights are zero -/

section
variable {w : Weights} {d : Dormant}

theorem weighted_same (hd : AllZero d) (c : Cand) (s : DormantScores) :
    Same (weighted23 w d c s) (weighted18 w c) := by
  rw [weighted23_adds]
  exact six_same (dormant_term_zero _ _ hd.favorite) (dormant_term_zero _ _ hd.dwell)
    (dormant_term_zero _ _ hd.large_dwell) (dormant_term_zero _ _ hd.large_favorite)
    (dormant_term_zero _ _ hd.retweet) (dormant_term_zero _ _ hd.favorite_or_retweet)

/-- **The weighted sum has the same bits**, unless the old one is `-0.0`. An old sum that is NaN or
infinite stays so. `signed_zero_corner` shows that the exception is needed. -/
theorem weighted_unchanged (hd : AllZero d) (c : Cand) (s : DormantScores) (h : weighted18 w c ≠ -0.0) :
    weighted23 w d c s = weighted18 w c := by
  rw [weighted23_adds]
  exact six_exact (dormant_term_zero _ _ hd.favorite) (dormant_term_zero _ _ hd.dwell)
    (dormant_term_zero _ _ hd.large_dwell) (dormant_term_zero _ _ hd.large_favorite)
    (dormant_term_zero _ _ hd.retweet) (dormant_term_zero _ _ hd.favorite_or_retweet) h

theorem engage_same (hd : AllZero d) (c : Cand) (s : DormantScores) :
    Same (engageSum (terms23 w d c s)) (engageSum (terms18 w c)) := by
  rw [engage23_adds]
  exact six_same (dormant_term_zero _ _ hd.favorite) (dormant_term_zero _ _ hd.dwell)
    (dormant_term_zero _ _ hd.large_dwell) (dormant_term_zero _ _ hd.large_favorite)
    (dormant_term_zero _ _ hd.retweet) (dormant_term_zero _ _ hd.favorite_or_retweet)

/-- The divisor is the same number, in both modes. -/
theorem total_same (hd : AllZero d) : Same (total w (positive23 w d)) (total w (positive18 w)) := by
  have h : Same (positive23 w d) (positive18 w) :=
    six_same hd.favorite hd.dwell hd.large_dwell hd.large_favorite hd.retweet hd.favorite_or_retweet
  unfold total
  split
  · exact same_add (same_add h _) _
  · exact same_add h _

theorem offset_total {t t' : Float} (H : Host) (n x : Float) (h : Same t' t) :
    offsetWith H t' n x = offsetWith H t n x := by
  rcases h with rfl | ⟨z', z⟩
  · rfl
  · unfold offsetWith
    rw [ite_eq_left (beq_zero z'), ite_eq_left (beq_zero z)]

theorem unoffset_total {t t' : Float} (n x : Float) (h : Same t' t) : unoffsetWith t' n x = unoffsetWith t n x := by
  rcases h with rfl | ⟨z', z⟩
  · rfl
  · unfold unoffsetWith
    rw [ite_eq_left (beq_zero z'), ite_eq_left (beq_zero z)]

/-- `offset_score` is the same function in both releases. -/
theorem offset_unchanged (H : Host) (hd : AllZero d) : offset23 H w d = offset18 H w :=
  funext fun x => offset_total H _ x (total_same hd)

/-- `unoffset_score` is the same function in both releases. -/
theorem unoffset_unchanged (hd : AllZero d) : unoffset23 w d = unoffset18 w :=
  funext fun x => unoffset_total _ x (total_same hd)

theorem max_zero (H : Host) {x : Float} (h : IsZero x) : IsZero (H.max x 0.0) := by
  unfold Host.max
  rw [ite_eq_right (not_lt_zero h), ite_eq_right (zero_not_lt h), ite_eq_left (beq_self h),
    ite_eq_left (beq_self isZero_plus)]
  rcases H.tie_mem x 0.0 with e | e
  · rw [e]; exact h
  · rw [e]; exact isZero_plus

/-- With a divisor that is not zero, the offset hides the sign of a zero. -/
theorem offset_value {t x y : Float} (H : Host) (n : Float) (ht : ¬ IsZero t) (h : Same x y) :
    offsetWith H t n x = offsetWith H t n y := by
  rcases h with rfl | ⟨zx, zy⟩
  · rfl
  · have k : ¬ IsZero 0.001 := not_isZero (by decide +kernel)
    unfold offsetWith
    rw [ite_eq_right (beq_not_zero ht), ite_eq_right (beq_not_zero ht), ite_eq_right (not_lt_zero zx),
      ite_eq_right (not_lt_zero zy), zero_add_left zx k, zero_add_left zy k]

theorem offset_value_same {t x y : Float} (H : Host) (n : Float) (h : Same x y) :
    Same (offsetWith H t n x) (offsetWith H t n y) := by
  by_cases ht : IsZero t
  · rcases h with rfl | ⟨zx, zy⟩
    · exact same_refl _
    · unfold offsetWith
      rw [ite_eq_left (beq_zero ht), ite_eq_left (beq_zero ht)]
      exact Or.inr ⟨max_zero H zx, max_zero H zy⟩
  · exact Or.inl (offset_value H n ht h)

theorem not_negative {x y : Float} (h : Same x y) (hy : ¬ y < 0.0) : ¬ x < 0.0 := by
  rcases h with rfl | ⟨z, _⟩
  · exact hy
  · exact not_lt_zero z

theorem fuse_with {t t' : Float} {ts ts' : List (String × Float)} (H : Host) (c : Cand) (ht : ¬ IsZero t)
    (h₁ : Same t' t) (h₂ : Same (weightedSum ts') (weightedSum ts)) (h₃ : Same (engageSum ts') (engageSum ts)) :
    fuseWith H w c t' ts' = fuseWith H w c t ts := by
  rw [same_eq h₁ ht]
  unfold fuseWith
  by_cases m : w.multiplicative = true
  · rw [ite_eq_left m, ite_eq_left m]
    have k := same_add h₃ w.engage_bias
    by_cases n : engageSum ts + w.engage_bias < 0.0
    · rw [same_eq k fun z => not_lt_zero z n]
    · rw [ite_eq_right n, ite_eq_right (not_negative k n)]
      exact offset_value H _ ht (same_mul_right (same_mul_left k _) _)
  · rw [ite_eq_right m, ite_eq_right m]
    exact offset_value H _ ht h₂

theorem fuse_with_same {t t' : Float} {ts ts' : List (String × Float)} (H : Host) (c : Cand)
    (h₁ : Same t' t) (h₂ : Same (weightedSum ts') (weightedSum ts)) (h₃ : Same (engageSum ts') (engageSum ts)) :
    Same (fuseWith H w c t' ts') (fuseWith H w c t ts) := by
  unfold fuseWith
  by_cases m : w.multiplicative = true
  · rw [ite_eq_left m, ite_eq_left m]
    have k := same_add h₃ w.engage_bias
    by_cases n : engageSum ts + w.engage_bias < 0.0
    · rw [same_eq k fun z => not_lt_zero z n, ite_eq_left n, ite_eq_left n, offset_total H _ _ h₁]
      exact same_refl _
    · rw [ite_eq_right n, ite_eq_right (not_negative k n), offset_total H _ _ h₁]
      exact offset_value_same H _ (same_mul_right (same_mul_left k _) _)
  · rw [ite_eq_right m, ite_eq_right m, offset_total H _ _ h₁]
    exact offset_value_same H _ h₂

/-- **`fuse_heads` gives the same bits** in the additive and the multiplicative mode, for every post and
every prediction, if the six weights are zeros and the old divisor is not a zero. A NaN divisor counts as
not zero. -/
theorem fuse_unchanged (H : Host) (hd : AllZero d) (ht : ¬ IsZero (total w (positive18 w))) (c : Cand)
    (s : DormantScores) : fuse23 H w d c s = fuse18 H w c :=
  fuse_with H c ht (total_same hd) (weighted_same hd c s) (engage_same hd c s)

/-- Without the condition on the divisor, `fuse_heads` gives the same number. Only the sign of a zero is
left open, because Rust does not specify it for `max(-0.0, 0.0)`. -/
theorem fuse_same (H : Host) (hd : AllZero d) (c : Cand) (s : DormantScores) :
    Same (fuse23 H w d c s) (fuse18 H w c) :=
  fuse_with_same H c (total_same hd) (weighted_same hd c s) (engage_same hd c s)

/-- **Nothing computed from these values can tell the releases apart.** `rest` is any function of the pool
without its new predictions, the fused scores, and the two offset functions. In both releases the remainder
of `compute_value_scores` has this form: bonuses, cold-start lifts, author diversity, network factors and
class factors. So its scores, and every order made from them, are the same. That `rest` is the same function
in both releases is a fact about the source text, which `check.py` compares. The cold-start step sorts with
`total_cmp`, which sees the sign of a NaN. `Float` has none, so for NaN scores that step is only sampled. -/
theorem pool_unchanged {β : Type} (H : Host) (hd : AllZero d) (ht : ¬ IsZero (total w (positive18 w)))
    (rest : List Cand → List Float → (Float → Float) → (Float → Float) → β)
    (pool : List (Cand × DormantScores)) :
    rest (pool.map fun p => p.1) (pool.map fun p => fuse23 H w d p.1 p.2) (offset23 H w d) (unoffset23 w d) =
      rest (pool.map fun p => p.1) (pool.map fun p => fuse18 H w p.1) (offset18 H w) (unoffset18 w) := by
  have e : (fun p : Cand × DormantScores => fuse23 H w d p.1 p.2) = fun p => fuse18 H w p.1 :=
    funext fun p => fuse_unchanged H hd ht p.1 p.2
  rw [e, offset_unchanged H hd, unoffset_unchanged hd]
end

/-! ### The published defaults

These are the declared defaults. The release does not show the values that X's switches have. -/

def declared : Dormant := {}

theorem declared_zero : AllZero declared :=
  ⟨isZero_plus, isZero_plus, isZero_plus, isZero_plus, isZero_plus, isZero_plus⟩

/-- `weights_from_params` in vm-ranker/scoring/value_model.rs at the defaults of vm-ranker/params.rs. -/
def vmDefaults : Weights where
  favorite := 0.708
  reply := 5.0
  retweet := 1.0
  photo_expand := 0.05
  click := 0.274
  open_link := 0.2
  share := 2.118
  share_via_dm := 5.0
  share_via_copy_link := 20.0
  dwell := 0.05
  quote := 7.0
  quoted_click := 0.05
  follow_author := 4.0
  post_unexplored := 0.02
  post_unexplored_include_out_of_network := true
  post_video := 25.0
  completion_min_video_duration_ms := 30000
  not_interested := -61.8
  block_author := -31.2
  mute_author := -58.8
  report := -234.0
  not_dwelled := -0.02
  cont_dwell_time := 0.0075
  cont_click_dwell_time := 0.385
  video_continuation := 0.005
  profile_visit_secs := 0.01
  future_time_5m := 0.000225
  min_video_duration_ms := 10000
  bidirectional_follow_reply_weight_boost := 15.0
  enable_author_diversity := true
  author_diversity_decay := 0.5
  author_diversity_floor := 0.25
  oon_rescore_in_network_replies_retweets := true
  not_dwelled_power_offset := 0.01

/-- `weights_for` in home-mixer/scorers/value_model.rs at the defaults of home-mixer/params/param.rs. -/
def homeDefaults : Weights :=
  { vmDefaults with
    post_unexplored_include_out_of_network := false
    video_continuation := 0.0
    profile_visit_secs := 0.0
    future_time_5m := 0.0
    enable_author_diversity := false
    author_diversity_decay := 1.0
    author_diversity_floor := 1.0
    oon_rescore_in_network_replies_retweets := false }

theorem vm_total : ¬ IsZero (total vmDefaults (positive18 vmDefaults)) := not_isZero (by decide +kernel)
theorem home_total : ¬ IsZero (total homeDefaults (positive18 homeDefaults)) := not_isZero (by decide +kernel)

/-- At the declared defaults of the VM ranker, every post has the same fused score in both releases. -/
theorem vm_defaults_unchanged (H : Host) (c : Cand) (s : DormantScores) :
    fuse23 H vmDefaults declared c s = fuse18 H vmDefaults c := fuse_unchanged H declared_zero vm_total c s

/-- The same for Home Mixer's local fallback, where the six weights are written as `0.0` in the code. -/
theorem home_defaults_unchanged (H : Host) (c : Cand) (s : DormantScores) :
    fuse23 H homeDefaults declared c s = fuse18 H homeDefaults c := fuse_unchanged H declared_zero home_total c s

/-! ### Weight perturbation

`perturbed` multiplies each weight by `exp(±sigma)` when `sigma` is above zero. The default is 0.0. -/

/-- A zero weight stays a zero under a finite factor. -/
theorem perturbed_zero {weight factor : Float} (h : IsZero weight) (hf : factor.isFinite = true) :
    IsZero (weight * factor) := by
  obtain ⟨s, hs⟩ := h
  have e : weight * factor = re (UnpackedFloat.mul B (un weight) (un factor)) := rfl
  have f : factor.isFinite = UnpackedFloat.isFinite (un factor) := rfl
  rw [f] at hf
  rw [e, hs]
  cases k : un factor with
  | infinity _ => rw [k] at hf; exact Bool.noConfusion (show false = true from hf)
  | notANumber => rw [k] at hf; exact Bool.noConfusion (show false = true from hf)
  | zero r => exact ⟨s * r, un_zero _⟩
  | finite r _ _ _ => exact ⟨s * r, un_zero _⟩

/-- An infinite factor, from a `sigma` above about 709.78, turns a zero weight into NaN. -/
theorem perturbed_overflow : (0.0 : Float) * Float.inf = Float.nan := by decide +kernel

/-! ## 6. Where the agreement ends -/

/-- A host for examples that call neither `powf` nor a tied `max`. -/
def plain : Host := ⟨fun a _ => a, fun a _ => a, fun _ _ => Or.inl rfl⟩

def negativeWeights : Weights where
  favorite := -1.0
  reply := -1.0
  retweet := -1.0
  photo_expand := -1.0
  video_open := -1.0
  click := -1.0
  open_link := -1.0
  profile_click := -1.0
  vqv := -1.0
  share := -1.0
  share_via_dm := -1.0
  share_via_copy_link := -1.0
  dwell := -1.0
  quote := -1.0
  quoted_click := -1.0
  quoted_vqv := -1.0
  follow_author := -1.0
  post_unexplored := -1.0
  post_unexplored_include_out_of_network := true
  post_video := -1.0
  grok_analyze := -1.0
  not_interested := -1.0
  block_author := -1.0
  mute_author := -1.0
  report := -1.0
  not_dwelled := -1.0
  cont_dwell_time := -1.0
  cont_click_dwell_time := -1.0
  video_continuation := -1.0
  user_video_continuation := -1.0
  profile_visit_secs := -1.0
  future_time_5m := -1.0

def bare : Cand := { in_network := some false, vqv_eligible := true, quoted_vqv_eligible := true }

/-- **Bit equality of the weighted sum fails for one value.** With all old weights negative and no
predictions the old sum is `-0.0` and the new one is `0.0`. The fused score is still the same. -/
theorem signed_zero_corner :
    weighted18 negativeWeights bare = -0.0 ∧ weighted23 negativeWeights declared bare {} = 0.0 ∧
      (0.0 : Float) ≠ -0.0 ∧
      fuse23 plain negativeWeights declared bare {} = fuse18 plain negativeWeights bare := by decide +kernel

def flipWeights : Weights := { favorite := 0.125, not_interested := -1.0 }
def switched : Dormant := { favorite := 1.0 }
def disliked : Cand := { phoenix_scores := { not_interested_score := some 0.1 }, in_network := some true }
def stranger : Cand := { in_network := some false }

/-- **One nonzero weight can reorder posts that have no new prediction.** Both posts keep their weighted
sum. The first has a negative one, so its score is divided by the divisor, which grows from 1.125 to 2.125.
It falls below an out-of-network post whose score is multiplied by 0.75. -/
theorem divisor_reorders :
    weighted23 flipWeights switched disliked {} = weighted18 flipWeights disliked ∧
    weighted23 flipWeights switched stranger {} = weighted18 flipWeights stranger ∧
    fuse18 plain flipWeights stranger * 1.0 * 0.75 < fuse18 plain flipWeights disliked * 1.0 * 1.0 ∧
    fuse23 plain flipWeights switched disliked {} * 1.0 * 1.0 <
      fuse23 plain flipWeights switched stranger {} * 1.0 * 0.75 := by decide +kernel

/-- 2⁻⁵³, half the distance from 1 to the next float. -/
def half : Float := Float.ofBits 0x3CA0000000000000

def liked : Cand := { phoenix_scores := { favorite_score := some 1.0 }, in_network := some true }
def tiny : DormantScores := { favorite := some half, dwell := some half }

/-- **With nonzero weights, "old score plus the sum of the new terms" is not the machine result.** Each new
term is rounded away here, while their sum is not. -/
theorem terms_round_one_by_one :
    weighted23 { favorite := 1.0 } { favorite := 1.0, dwell := 1.0 } liked tiny = weighted18 { favorite := 1.0 } liked ∧
    weighted18 { favorite := 1.0 } liked + (half * 1.0 + half * 1.0) ≠ weighted18 { favorite := 1.0 } liked := by
  decide +kernel

/-! ## 7. Nonzero weights in exact arithmetic -/

/-- `offset_score` over the rationals, for a divisor that is not zero. -/
def exactOffset (t n x : Rat) : Rat := if x < 0 then (x + n) / t * (1 / 1000) else x + 1 / 1000

theorem exact_offset_mono {t n x y : Rat} (ht : 0 < t) (hn : n ≤ t) (h : x < y) :
    exactOffset t n x < exactOffset t n y := by
  have hk : 0 < t⁻¹ := Rat.inv_pos.2 ht
  have hone : t * t⁻¹ = 1 := Rat.mul_inv_cancel t (by grind)
  unfold exactOffset
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · rw [ite_eq_left hx, ite_eq_left hy, Rat.div_def _ t, Rat.div_def _ t]
      have := Rat.mul_lt_mul_of_pos_right (show x + n < y + n by grind) hk
      grind
    · rw [ite_eq_left hx, ite_eq_right hy, Rat.div_def _ t]
      have := Rat.mul_lt_mul_of_pos_right (show x + n < t by grind) hk
      grind
  · rw [ite_eq_right hx, ite_eq_right (show ¬ y < 0 by grind)]
    grind

/-- In exact arithmetic the offset keeps the order of two sums, whatever the positive divisor `t ≥ n`.
So a new divisor alone cannot reorder posts with equal multipliers and unchanged sums. In
`divisor_reorders` the multipliers differ. This says nothing about rounding. -/
theorem exact_order (t n x y : Rat) (ht : 0 < t) (hn : n ≤ t) :
    exactOffset t n x < exactOffset t n y ↔ x < y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    by_cases e : x = y
    · subst e; exact Rat.lt_irrefl h
    · have := exact_offset_mono ht hn (show y < x by grind)
      grind
  · exact exact_offset_mono ht hn

end ReleaseComparison.Score
