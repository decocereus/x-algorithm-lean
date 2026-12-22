import Numerics
import Scoring

/-!
How far the f64 value model can drift from exact arithmetic, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122.

Scoring.lean writes each scoring step once and reads it at `Float` and at `Rat`. This file compares
those two readings of the same definitions, for pools of any size. Numerics.lean covers the published
additive path with session time already centred. This file adds the pre-offset and multiplicative modes,
cached scores, bonuses, class factors, cold start, the centring itself, input construction and f32.

Bounds are data. A `Cert` lists them and `Cert.ok` checks them, so other weights need no new proof.
`powf` is a parameter whose accuracy is a hypothesis. Nothing here says that Scoring.lean is
equivalent to the Rust source. notes/ScoreBounds.md lists the assumptions and the gaps.
-/

/-! ## 0. Rounding to binary32

The argument of Numerics.lean with the binary32 constants, for narrowing in section 11. -/

namespace ForYou.ScoreBounds.Single
open Float.Model Float.Model.UnpackedFloat
open ForYou.Numerics (two two_pos two_add two_nat two_succ two_le Describes describes_shift describes_shiftn shiftn_mantissa rounded_near log2_bounds uval mk_finite ab natCast_nonneg)
set_option maxHeartbeats 2000000

abbrev B := Format.binary32

def tgt (m : Nat) (e : Int) : Int := B.targetExponent (totalExponent m e)

theorem tgt_eq (m : Nat) (e : Int) : tgt m e = max ((m.log2 : Int) + e - 23) (-149) := by
  simp only [tgt, Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]
  have : (2:Int)^(8-1) = 128 := by decide
  simp only [this]; omega

def Canon (m : Nat) (e : Int) : Prop :=
  0 < m ∧ m < 2 ^ 24 ∧ -149 ≤ e ∧ (2 ^ 23 ≤ m ∨ e = -149)

theorem log2_lt24 {m : Nat} (h : 0 < m) (h2 : m < 2 ^ 24) : m.log2 ≤ 23 := by
  have := (Nat.log2_lt (n := m) (k := 24) (by omega)).2 h2
  omega

theorem canon_tgt {m : Nat} {e : Int} (h : Canon m e) : tgt m e = e := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hl := log2_lt24 h0 h1
  rw [tgt_eq]
  rcases h3 with h3 | h3
  · have : 23 ≤ m.log2 := (Nat.le_log2 (by omega)).2 h3
    omega
  · omega

def UOk : UnpackedFloat → Prop
  | .zero _ => True
  | .finite _ m e _ => Canon m e
  | _ => False

theorem round_core (s : Sign) (M : Nat) (e : Int) (acc : Accuracy) (y : Rat)
    (hy : Describes (ExtendedMantissa.ofMantissaAndAccuracy M acc) y)
    (hT : e ≤ tgt M e) (hM : 0 < M ∨ tgt M e = -149) :
    ∃ R : Nat, R ≤ 2 ^ 24 ∧
      UOk (roundWithAccuracy B s M e acc) ∧
      uval (roundWithAccuracy B s M e acc) =
        (match s with | .positive => (R * two (tgt M e) : Rat) | .negative => -(R * two (tgt M e))) ∧
      2 * (R * two (tgt M e)) ≤ 2 * (y * two e) + two (tgt M e) ∧
      2 * (y * two e) ≤ 2 * (R * two (tgt M e)) + two (tgt M e) ∧
      (tgt M e = -149 ∨ two (tgt M e + 23) ≤ y * two e) := by
  generalize hTd : tgt M e = T at *
  obtain ⟨n, hn⟩ := Int.le.dest hT
  let em0 := ExtendedMantissa.ofMantissaAndAccuracy M acc
  have hm0 : em0.mantissa = M := by
    cases acc with
    | exact => rfl
    | inexact o => cases o <;> rfl
  let em1 := em0 >>> n
  have hs1 : shiftToTargetExponent B M e acc = (em1, T) := by
    simp only [shiftToTargetExponent, shiftToExponent]
    change (em0 >>> (tgt M e - e).toNat, e + ((tgt M e - e).toNat : Int)) = _
    rw [hTd]
    have : (T - e).toNat = n := by omega
    rw [this, hn]
  have hd : Describes em1 (y / ((2 ^ n : Nat) : Rat)) := describes_shiftn _ _ n hy
  have hx : y * two e = y / ((2 ^ n : Nat) : Rat) * two T := by
    have hp : (0:Rat) < ((2 ^ n : Nat) : Rat) := by exact_mod_cast Nat.two_pow_pos n
    rw [← hn, two_add, two_nat]; grind
  have hmant : em1.mantissa = M / 2 ^ n := by rw [shiftn_mantissa, hm0]
  have hT' := hTd
  rw [tgt_eq] at hT'
  have hlt : em1.mantissa < 2 ^ 24 := by
    rw [hmant, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add]
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0]; exact Nat.two_pow_pos _
    · exact Nat.lt_of_lt_of_le (log2_bounds h0).2 (Nat.pow_le_pow_right (by omega) (by omega))
  have hge : T = -149 ∨ 2 ^ 23 ≤ em1.mantissa := by
    rcases hM with h0 | h0
    · by_cases hc : T = -149
      · exact .inl hc
      · right
        rw [hmant, Nat.le_div_iff_mul_le (Nat.two_pow_pos n), ← Nat.pow_add]
        exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (log2_bounds h0).1
    · exact .inl h0
  obtain ⟨r1, r2, r3, r4, r5⟩ := rounded_near em1 _ hd
  have hpT := two_pos T
  generalize hR : em1.roundedMantissa = R at *
  have hR24 : R ≤ 2 ^ 24 := by omega
  have hTmin : -149 ≤ T := by omega
  refine ⟨R, hR24, ?_⟩
  have hround : roundWithAccuracy B s M e acc =
      (let p := shiftToTargetExponent B R T .exact
       if h : p.1.mantissa = 0 then .zero s
       else .finite s p.1.mantissa p.2 (Nat.pos_of_ne_zero h)) := by
    simp only [roundWithAccuracy, hs1, hR]
  have hs2 : shiftToTargetExponent B R T .exact =
      ((ExtendedMantissa.mk R false false) >>> (tgt R T - T).toNat, T + ((tgt R T - T).toNat : Int)) := rfl
  have hy' : 2 * (R * two T) ≤ 2 * (y * two e) + two T ∧
      2 * (y * two e) ≤ 2 * (R * two T) + two T := by
    rw [hx]; constructor
    · have := Rat.mul_le_mul_of_nonneg_right r1 (Rat.le_of_lt hpT); grind
    · have := Rat.mul_le_mul_of_nonneg_right r2 (Rat.le_of_lt hpT); grind
  have hbig : T = -149 ∨ two (T + 23) ≤ y * two e := by
    rcases hge with h | h
    · exact .inl h
    · right
      have h1 : ((2 ^ 23 : Nat) : Rat) ≤ (em1.mantissa : Rat) := by exact_mod_cast h
      have h2 : ((2 ^ 23 : Nat) : Rat) ≤ y / ((2 ^ n : Nat) : Rat) := Rat.le_trans h1 r5
      have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hpT)
      rw [hx, two_add, show two 23 = ((2 ^ 23 : Nat) : Rat) from two_nat 23]; grind
  rcases Nat.eq_zero_or_pos R with h0 | h0
  · subst h0
    have : roundWithAccuracy B s M e acc = .zero s := by
      rw [hround, hs2]; simp [shiftn_mantissa]
    rw [this]
    refine ⟨trivial, ?_, hy'.1, hy'.2, hbig⟩
    cases s <;> simp [uval] <;> grind
  · rcases Nat.lt_or_ge R (2 ^ 24) with h1 | h1
    · have hl := log2_lt24 h0 h1
      have hz : (tgt R T - T).toNat = 0 := by rw [tgt_eq]; omega
      have : roundWithAccuracy B s M e acc = .finite s R T h0 := by
        rw [hround, hs2, hz]
        exact mk_finite _ _ _ _ _ (by rw [shiftn_mantissa]; simp) h0 (by simp)
      rw [this]
      refine ⟨⟨h0, h1, hTmin, by omega⟩, ?_, hy'.1, hy'.2, hbig⟩
      cases s <;> simp [uval]
    · have hRe : R = 2 ^ 24 := by omega
      have hl : R.log2 = 24 := by rw [hRe]; exact Nat.log2_two_pow
      have hz : (tgt R T - T).toNat = 1 := by rw [tgt_eq]; omega
      have : roundWithAccuracy B s M e acc = .finite s (2 ^ 23) (T + 1) (by decide) := by
        rw [hround, hs2, hz]
        exact mk_finite _ _ _ _ _ (by rw [shiftn_mantissa, hRe]; decide) (by decide) (by simp)
      rw [this]
      refine ⟨⟨by decide, by decide, by omega, by omega⟩, ?_, hy'.1, hy'.2, hbig⟩
      have hd : (((2 ^ 23 : Nat) : Rat)) * two (T + 1) = (R : Rat) * two T := by
        rw [two_succ, hRe]
        have : ((2 ^ 24 : Nat) : Rat) = 2 * ((2 ^ 23 : Nat) : Rat) := by decide +kernel
        rw [this]; grind
      cases s <;> simp only [uval, hd]


def Rep (z : Rat) : Prop :=
  ∃ k q : Int, -(2 ^ 24) < k ∧ k < 2 ^ 24 ∧ -149 ≤ q ∧ z = k * two q

structure Rounds (x r : Rat) : Prop where
  rep : Rep r
  near : ∀ z, Rep z → ab (r - x) ≤ ab (z - x)
  error : ab (r - x) ≤ ab x * two (-24) + two (-150)

theorem rep_neg {z : Rat} (h : Rep z) : Rep (-z) := by
  obtain ⟨k, q, h1, h2, h3, h4⟩ := h
  exact ⟨-k, q, by omega, by omega, h3, by rw [h4, Rat.intCast_neg]; grind⟩

theorem rounds_neg {x r : Rat} (h : Rounds x r) : Rounds (-x) (-r) := by
  refine ⟨rep_neg h.rep, fun z hz => ?_, ?_⟩
  · have := h.near (-z) (rep_neg hz)
    unfold ab at *; grind
  · have := h.error
    unfold ab at *; grind

theorem rep_nat {R : Nat} {T : Int} (h : R ≤ 2 ^ 24) (hT : -149 ≤ T) : Rep (R * two T) := by
  rcases Nat.lt_or_ge R (2 ^ 24) with h1 | h1
  · exact ⟨R, T, by omega, by omega, hT, rfl⟩
  · refine ⟨2 ^ 23, T + 1, by decide, by decide, by omega, ?_⟩
    have hR : R = 2 ^ 24 := by omega
    rw [two_succ, hR]
    have : ((2 ^ 24 : Nat) : Rat) = 2 * (((2 ^ 23 : Int)) : Rat) := by decide +kernel
    rw [this]; grind

theorem rounds_of_core {R : Nat} {T : Int} {x : Rat} (hx : 0 ≤ x) (hR : R ≤ 2 ^ 24)
    (hTm : -149 ≤ T)
    (h1 : 2 * (R * two T) ≤ 2 * x + two T) (h2 : 2 * x ≤ 2 * (R * two T) + two T)
    (h3 : T = -149 ∨ two (T + 23) ≤ x) : Rounds x (R * two T) := by
  have hp := two_pos T
  refine ⟨rep_nat hR hTm, fun z hz => ?_, ?_⟩
  · obtain ⟨k, q, k1, k2, hq, rfl⟩ := hz
    -- every multiple of two T is at least as far away as the rounded value
    have grid (j : Int) : ab (R * two T - x) ≤ ab (j * two T - x) := by
      rcases Int.lt_trichotomy j R with h | h | h
      · have : (j : Rat) + 1 ≤ (R : Rat) := by
          have : j + 1 ≤ (R : Int) := by omega
          exact_mod_cast this
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hp)
        unfold ab; grind
      · have : (j : Rat) = (R : Rat) := by rw [h]; rfl
        rw [this]; exact Rat.le_refl
      · have : (R : Rat) + 1 ≤ (j : Rat) := by
          have : (R : Int) + 1 ≤ j := by omega
          exact_mod_cast this
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hp)
        unfold ab; grind
    by_cases hqT : T ≤ q
    · obtain ⟨n, hn⟩ := Int.le.dest hqT
      have : (k : Rat) * two q = ((k * 2 ^ n : Int) : Rat) * two T := by
        rw [← hn, two_add, two_nat, Rat.intCast_mul]
        have : (((2:Int) ^ n : Int) : Rat) = ((2 ^ n : Nat) : Rat) := by
          have : ((2:Int) ^ n) = ((2 ^ n : Nat) : Int) := by simp
          rw [this]; simp
        rw [this]; grind
      rw [this]; exact grid _
    · have h3' : two (T + 23) ≤ x := by
        rcases h3 with h | h
        · omega
        · exact h
      have hz : (k : Rat) * two q ≤ two (T + 23) := by
        have a1 : (k : Rat) ≤ two 24 := by
          rw [show two 24 = ((2 ^ 24 : Int) : Rat) by decide +kernel]
          exact_mod_cast Int.le_of_lt k2
        have a2 := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt (two_pos q))
        rw [← two_add] at a2
        exact Rat.le_trans a2 (two_le (by omega))
      have g := grid (2 ^ 23)
      have : (((2:Int) ^ 23 : Int) : Rat) * two T = two (T + 23) := by
        rw [two_add, show two 23 = (((2:Int) ^ 23 : Int) : Rat) by decide +kernel]; grind
      rw [this] at g
      unfold ab at *; grind
  · have hhalf : two T = 2 * two (T - 1) := by rw [← two_succ]; congr 1; omega
    have key : two (T - 1) ≤ x * two (-24) + two (-150) := by
      have p1 := two_pos (-150)
      have p2 := two_pos (-24)
      rcases h3 with h | h
      · subst h
        have := Rat.mul_nonneg hx (Rat.le_of_lt p2)
        change two (-150) ≤ _; grind
      · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p2)
        rw [← two_add, show T + 23 + -24 = T - 1 by omega] at this; grind
    have hab : ab x = x := by unfold ab; grind
    rw [hab]; unfold ab; grind

theorem sign_roundtrip (s : Sign) (e : BitVec B.exponentBits) (m : BitVec B.mantissaBitsWithoutImplicit) :
    Sign.ofBitVec (unpackSign (packComponents B s e m)) = s := by
  have : unpackSign (packComponents B s e m) = s.toBitVec := by
    ext i hi
    have : i = 0 := by omega
    subst this
    simp only [unpackSign, packComponents, BitVec.getElem_extractLsb']
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
    rfl
  rw [this]; cases s <;> rfl

theorem finite_congr {s : Sign} {m m' : Nat} {e e' : Int} (h : 0 < m) (h' : 0 < m')
    (a : m = m') (b : e = e') : UnpackedFloat.finite s m e h = .finite s m' e' h' := by
  subst a b; rfl

theorem unpack_pack_canon {s m e} (hm : 0 < m) (h : Canon m e) (he : e ≤ 104) :
    UnpackedFloat.unpack B (UnpackedFloat.pack B (.finite s m e hm)) = .finite s m e hm := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hl := log2_lt24 h0 h1
  obtain ⟨b, hb⟩ : ∃ b : Nat, (e + B.exponentBias + B.mantissaBitsWithoutImplicit).toNat = b := ⟨_, rfl⟩
  have hbias : (B.exponentBias : Int) = 127 := by decide
  have hb' : (b : Int) = e + 150 := by
    rw [hbias] at hb; change (e + 127 + 23).toNat = b at hb; omega
  have ho : ¬ (2 ^ B.exponentBits ≤ b + 1) := by change ¬ (256 ≤ b + 1); omega
  unfold UnpackedFloat.pack
  simp only [hb, ho, ite_false]
  have hmb : B.mantissaBits = 24 := by decide
  rw [hmb]
  have hbn : (b % 2 ^ 8 : Nat) = b := Nat.mod_eq_of_lt (by omega)
  by_cases hn : m.log2 + 1 = 24
  · rw [ite_eq_left hn]
    have hm23 : 2 ^ 23 ≤ m := by
      have := (log2_bounds h0).1
      rwa [show m.log2 = 23 by omega] at this
    unfold UnpackedFloat.unpack
    simp only [unpackMantissa_packComponents, unpackExponent_packComponents, sign_roundtrip]
    have e1 : ¬ BitVec.ofNat B.exponentBits b = -1#_ := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      change b % 2 ^ 8 = 255 at this; omega
    have e2 : ¬ BitVec.ofNat B.exponentBits b = 0#_ := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      change b % 2 ^ 8 = 0 at this; omega
    rw [ite_eq_right e1, ite_eq_right e2]
    apply finite_congr
    · rw [BitVec.toNat_append]
      simp only [BitVec.toNat_ofNat]
      change (1 <<< 23) ||| (m % 2 ^ 23) = m
      rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]; omega
    · simp only [BitVec.toNat_ofNat]
      change ((b % 2 ^ 8 : Nat) : Int) - (127 + 23) = e
      rw [hbn]; omega
  · rw [ite_eq_right hn]
    have hlt : m < 2 ^ 23 := (Nat.log2_lt (by omega)).1 (by omega)
    have hee : e = -149 := by omega
    unfold UnpackedFloat.unpack
    simp only [unpackMantissa_packComponents, unpackExponent_packComponents, sign_roundtrip]
    have e1 : ¬ (0#B.exponentBits) = -1#_ := by decide
    have hmod : m % 2 ^ 23 = m := Nat.mod_eq_of_lt hlt
    have e3 : ¬ BitVec.ofNat B.mantissaBitsWithoutImplicit m = 0#_ := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      change m % 2 ^ 23 = 0 at this; omega
    rw [ite_eq_right e1, ite_true, dite_eq_right e3]
    apply finite_congr
    · simp only [BitVec.toNat_ofNat]; exact hmod
    · change (0 : Int) - (127 + 23) + 1 = e; omega

theorem unpack_ok (b : BitVec B.numBits) :
    UOk (UnpackedFloat.unpack B b) ∨ (∃ s, UnpackedFloat.unpack B b = .infinity s) ∨ UnpackedFloat.unpack B b = .notANumber := by
  unfold UnpackedFloat.unpack
  have hb := (unpackExponent b).isLt
  have hm := (unpackMantissa b).isLt
  change (unpackExponent b).toNat < 2 ^ 8 at hb
  change (unpackMantissa b).toNat < 2 ^ 23 at hm
  dsimp only
  split
  · split
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr rfl)
  · split
    · split
      · exact .inl trivial
      · rename_i h0 h1
        left
        have : 0 < (unpackMantissa b).toNat := by
          rcases Nat.eq_zero_or_pos (unpackMantissa b).toNat with h | h
          · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h1
          · exact h
        rw [h0]
        exact ⟨this, by omega, by decide, .inr (by decide)⟩
    · rename_i h0 h1
      left
      have hp : 0 < (unpackExponent b).toNat := by
        rcases Nat.eq_zero_or_pos (unpackExponent b).toNat with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h1
        · exact h
      have hv : (1#1 ++ unpackMantissa b).toNat = 2 ^ 23 + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append]
        change (1 <<< 23) ||| _ = _
        rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]
      refine ⟨by omega, by omega, ?_, .inl (by omega)⟩
      change -149 ≤ ((unpackExponent b).toNat : Int) - (127 + 23)
      omega


def val (a : Float32) : Rat := uval a.toModel.unpack

theorem fin_ok {a : Float32} (h : a.isFinite = true) : UOk a.toModel.unpack := by
  rcases unpack_ok a.toModel.toBits.toBitVec with h1 | ⟨s, h1⟩ | h1
  · exact h1
  · simp [Float32.isFinite, Float32.Model.isFinite, Float32.Model.unpack, h1, UnpackedFloat.isFinite] at h
  · simp [Float32.isFinite, Float32.Model.isFinite, Float32.Model.unpack, h1, UnpackedFloat.isFinite] at h

theorem unpack_ofpack (u : UnpackedFloat) :
    (Float32.Model.pack u).unpack = UnpackedFloat.unpack B (UnpackedFloat.pack B u) := by
  simp [Float32.Model.pack, Float32.Model.unpack]

theorem unpack_pack_zero (s : Sign) :
    UnpackedFloat.unpack B (UnpackedFloat.pack B (.zero s)) = .zero s := by
  cases s <;> rfl

theorem rep_zero : Rep 0 := ⟨0, 0, by decide, by decide, by decide, by simp⟩

theorem lift_round {x : Rat} {u : UnpackedFloat} (hx : ab x < two 127) (hu : UOk u)
    (hr : Rounds x (uval u)) :
    (Float32.ofModel (Float32.Model.pack u)).isFinite = true ∧
      Rounds x (val (Float32.ofModel (Float32.Model.pack u))) := by
  have key : (Float32.Model.pack u).unpack = u := by
    rw [unpack_ofpack]
    match u, hu, hr with
    | .zero s, _, _ => exact unpack_pack_zero s
    | .finite s m e hm, hu, hr =>
      apply unpack_pack_canon _ hu
      apply Classical.byContradiction
      intro hc
      have hm2 : 2 ^ 23 ≤ m := by obtain ⟨_, _, _, h⟩ := hu; omega
      have a1 : two 23 ≤ (m : Rat) := by
        rw [show two 23 = ((2 ^ 23 : Nat) : Rat) from two_nat 23]; exact_mod_cast hm2
      have a2 := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt (two_pos e))
      rw [← two_add] at a2
      have a3 : two 128 ≤ two (23 + e) := two_le (by omega)
      have a4 : two 128 = 2 * two 127 := two_succ 127
      have near := hr.near 0 rep_zero
      cases s <;> simp only [uval] at near <;> unfold ab at near hx <;> grind
  constructor
  · simp only [Float32.isFinite, Float32.Model.isFinite, key]
    match u, hu with
    | .zero _, _ => rfl
    | .finite .., _ => rfl
  · simp only [val, key]; exact hr

theorem round_signed (s : Sign) (M : Nat) (e : Int) (acc : Accuracy) (y : Rat) (hy0 : 0 ≤ y)
    (hy : Describes (ExtendedMantissa.ofMantissaAndAccuracy M acc) y)
    (hT : e ≤ tgt M e) (hM : 0 < M ∨ tgt M e = -149) :
    UOk (roundWithAccuracy B s M e acc) ∧
      Rounds (match s with | .positive => y * two e | .negative => -(y * two e))
        (uval (roundWithAccuracy B s M e acc)) := by
  obtain ⟨R, h1, h2, h3, h4, h5, h6⟩ := round_core s M e acc y hy hT hM
  have hTm : -149 ≤ tgt M e := by rw [tgt_eq]; omega
  have hr := rounds_of_core (Rat.mul_nonneg hy0 (Rat.le_of_lt (two_pos e))) h1 hTm h4 h5 h6
  refine ⟨h2, ?_⟩
  rw [h3]
  cases s
  · exact rounds_neg hr
  · exact hr

theorem rounds_self {x : Rat} (h : Rep x) : Rounds x x := by
  have h0 : ab (x - x) = 0 := by unfold ab; grind
  have p1 := two_pos (-24)
  have p2 := two_pos (-150)
  have p3 : 0 ≤ ab x := by unfold ab; grind
  refine ⟨h, fun z _ => ?_, ?_⟩
  · rw [h0]; unfold ab; grind
  · rw [h0]; have := Rat.mul_nonneg p3 (Rat.le_of_lt p1); grind

theorem uok_rep {u : UnpackedFloat} (h : UOk u) : Rep (uval u) := by
  match u, h with
  | .zero _, _ => exact rep_zero
  | .finite .positive m e _, h => exact rep_nat (by have := h.2.1; omega) h.2.2.1
  | .finite .negative m e _, h => exact rep_neg (rep_nat (by have := h.2.1; omega) h.2.2.1)

theorem rounds_zero {x : Rat} (h : x = 0) : Rounds x 0 := by
  subst h; exact rounds_self rep_zero

theorem canon_lt {m₁ m₂ : Nat} {e₁ e₂ : Int} (c₁ : Canon m₁ e₁) (c₂ : Canon m₂ e₂)
    (h : e₁ < e₂) : (m₁ : Rat) * two e₁ < m₂ * two e₂ := by
  obtain ⟨_, h1, h2, _⟩ := c₁
  obtain ⟨_, _, _, h3⟩ := c₂
  have h3 : 2 ^ 23 ≤ m₂ := by omega
  have a : (m₁ : Rat) < two 24 := by
    rw [show two 24 = ((2 ^ 24 : Nat) : Rat) from two_nat 24]; exact_mod_cast h1
  have b : two 23 ≤ (m₂ : Rat) := by
    rw [show two 23 = ((2 ^ 23 : Nat) : Rat) from two_nat 23]; exact_mod_cast h3
  have a' := Rat.mul_lt_mul_of_pos_right a (two_pos e₁)
  have b' := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (two_pos e₂))
  rw [← two_add] at a' b'
  have := two_le (show 24 + e₁ ≤ 23 + e₂ by omega)
  grind

theorem canon_compare {m₁ m₂ : Nat} {e₁ e₂ : Int} (c₁ : Canon m₁ e₁) (c₂ : Canon m₂ e₂) :
    match (compare e₁ e₂).then (compare m₁ m₂) with
    | .lt => (m₁ : Rat) * two e₁ < m₂ * two e₂
    | .eq => (m₁ : Rat) * two e₁ = m₂ * two e₂
    | .gt => (m₂ : Rat) * two e₂ < m₁ * two e₁ := by
  rcases Int.lt_trichotomy e₁ e₂ with h | h | h
  · rw [Int.compare_eq_lt.2 h]; exact canon_lt c₁ c₂ h
  · subst h
    rw [Int.compare_eq_eq.2 rfl]
    rcases Nat.lt_trichotomy m₁ m₂ with h | h | h
    · rw [Nat.compare_eq_lt.2 h]
      exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast h) (two_pos _)
    · rw [Nat.compare_eq_eq.2 h, h]; rfl
    · rw [Nat.compare_eq_gt.2 h]
      exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast h) (two_pos _)
  · rw [Int.compare_eq_gt.2 h]; exact canon_lt c₂ c₁ h

theorem canon_pos {m : Nat} {e : Int} (c : Canon m e) : (0 : Rat) < m * two e :=
  Rat.mul_pos (by exact_mod_cast c.1) (two_pos e)

theorem compare_unpacked {a b : UnpackedFloat} (ha : UOk a) (hb : UOk b) :
    ∃ o, UnpackedFloat.compare a b = some o ∧
      match o with
      | .lt => uval a < uval b
      | .eq => uval a = uval b
      | .gt => uval b < uval a := by
  match a, b, ha, hb with
  | .zero _, .zero _, _, _ => exact ⟨.eq, rfl, rfl⟩
  | .zero _, .finite .positive _ _ _, _, hb => exact ⟨.lt, rfl, canon_pos hb⟩
  | .zero _, .finite .negative _ _ _, _, hb =>
    exact ⟨.gt, rfl, by have := canon_pos hb; simp only [uval]; grind⟩
  | .finite .positive _ _ _, .zero _, ha, _ => exact ⟨.gt, rfl, canon_pos ha⟩
  | .finite .negative _ _ _, .zero _, ha, _ =>
    exact ⟨.lt, rfl, by have := canon_pos ha; simp only [uval]; grind⟩
  | .finite .positive _ _ _, .finite .negative _ _ _, ha, hb =>
    exact ⟨.gt, rfl, by have := canon_pos ha; have := canon_pos hb; simp only [uval]; grind⟩
  | .finite .negative _ _ _, .finite .positive _ _ _, ha, hb =>
    exact ⟨.lt, rfl, by have := canon_pos ha; have := canon_pos hb; simp only [uval]; grind⟩
  | .finite .positive m₁ e₁ _, .finite .positive m₂ e₂ _, ha, hb =>
    exact ⟨_, rfl, canon_compare ha hb⟩
  | .finite .negative m₁ e₁ _, .finite .negative m₂ e₂ _, ha, hb =>
    refine ⟨_, rfl, ?_⟩
    have := canon_compare ha hb
    revert this
    cases (compare e₁ e₂).then (compare m₁ m₂) <;> simp only [Ordering.swap, uval] <;> grind

theorem lt_iff (a b : Float32) :
    a < b ↔ UnpackedFloat.compare a.toModel.unpack b.toModel.unpack = some .lt := by
  have h : a < b ↔ Float32.lt a b = true := Iff.rfl
  have h2 : a.toModel < b.toModel ↔ Float32.Model.lt a.toModel b.toModel = true := Iff.rfl
  rw [h, Float32.lt, decide_eq_true_iff, h2, Float32.Model.lt, UnpackedFloat.lt]
  cases UnpackedFloat.compare a.toModel.unpack b.toModel.unpack with
  | none => simp
  | some o => cases o <;> simp

theorem lt_exact {a b : Float32} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    a < b ↔ val a < val b := by
  obtain ⟨o, h1, h2⟩ := compare_unpacked (fin_ok ha) (fin_ok hb)
  rw [lt_iff, h1]; unfold val
  cases o <;> simp at h2 ⊢ <;> grind

theorem rounds_mono {x y r s : Rat} (hx : Rounds x r) (hy : Rounds y s) (h : x < y) : r ≤ s := by
  have h1 := hx.near s hy.rep
  have h2 := hy.near r hx.rep
  unfold ab at h1 h2; grind


theorem rounds_exact {x r : Rat} (h : Rounds x r) (hx : Rep x) : r = x := by
  have := h.near x hx
  unfold ab at this; grind

end ForYou.ScoreBounds.Single

namespace ForYou.ScoreBounds
open Float.Model Float.Model.UnpackedFloat
open ForYou.Numerics hiding totalKey terms w
open ForYou.Scoring (Arith Libm totalKey Weights Scores Cand Ctx Factors Multiplier RankCand Payload)
set_option maxHeartbeats 400000

/-! ## 1. The remaining f64 operations -/

theorem neg_unpacked {u : UnpackedFloat} (k : UOk u) : UOk u.neg ∧ uval u.neg = -uval u := by
  match u, k with
  | .zero _, _ => exact ⟨trivial, by simp [UnpackedFloat.neg, uval]⟩
  | .finite .positive _ _ _, k => exact ⟨k, rfl⟩
  | .finite .negative m e _, k =>
    refine ⟨k, ?_⟩
    change (m : Rat) * two e = - -(m * two e)
    grind

theorem ab_neg (x : Rat) : ab (-x) = ab x := by unfold ab; grind

/-- Negation is exact. -/
theorem neg_exact {a : Float} (h : a.isFinite = true) (s : ab (val a) < two 1023) :
    (-a).isFinite = true ∧ val (-a) = -val a := by
  have u := neg_unpacked (fin_ok h)
  have r := lift_round (x := -val a) (by rw [ab_neg]; exact s) u.1
    (by have := rounds_self (uok_rep u.1); rw [u.2] at this ⊢; exact this)
  exact ⟨r.1, rounds_exact r.2 (rep_neg (uok_rep (fin_ok h)))⟩

theorem sub_unpacked {a b : UnpackedFloat} (ha : UOk a) (hb : UOk b) :
    UnpackedFloat.sub B a b = UnpackedFloat.add B a b.neg := by
  match a, b, ha, hb with
  | .zero s, .zero t, _, _ => cases s <;> cases t <;> rfl
  | .zero _, .finite _ _ _ _, _, _ => rfl
  | .finite _ _ _ _, .zero _, _, _ => rfl
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _, _, _ =>
    have (n : Nat) : (-s₂).apply n = -(s₂.apply n) := by
      cases s₂
      · exact (Int.neg_neg _).symm
      · rfl
    simp only [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg, this, Int.sub_eq_add_neg]

theorem sub_rounds {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : ab (val a - val b) < two 1023) :
    (a - b).isFinite = true ∧ Rounds (val a - val b) (val (a - b)) := by
  have n := neg_unpacked (fin_ok hb)
  have r := add_unpacked (fin_ok ha) n.1
  rw [n.2, ← sub_unpacked (fin_ok ha) (fin_ok hb)] at r
  exact lift_round h r.1 (by have := r.2; rwa [← Rat.sub_eq_add_neg] at this)

theorem beq_exact {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    (a == b) = decide (val a = val b) := by
  obtain ⟨o, h1, h2⟩ := compare_unpacked (fin_ok ha) (fin_ok hb)
  have e : (a == b) = (UnpackedFloat.compare a.toModel.unpack b.toModel.unpack == some .eq) := rfl
  rw [e, h1]; unfold val
  cases o <;> simp at h2 ⊢ <;> grind

/-- Counts convert without error. -/
theorem ofInt_exact {n : Nat} (h : n < 2 ^ 53) :
    (Float.ofInt n).isFinite = true ∧ val (Float.ofInt n) = n := by
  have e : Float.ofInt n = Float.ofScientific n false 0 := rfl
  have hn : (UInt64.ofNat n) = n.toUInt64 := rfl
  have o := ofNat_exact h
  rw [hn] at o
  have one : (Float.ofBits 0x3FF0000000000000).isFinite = true ∧ val (Float.ofBits 0x3FF0000000000000) = 1 := by
    decide +kernel
  have e2 : Float.ofInt n = n.toUInt64.toFloat * Float.ofBits 0x3FF0000000000000 := by
    rw [e]; unfold Float.ofScientific
    rw [dite_eq_left ⟨h, by decide⟩]; rfl
  have big : ab (val n.toUInt64.toFloat * val (Float.ofBits 0x3FF0000000000000)) < two 1023 := by
    rw [o.2, one.2]
    have a : (n : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast h
    have b : ((2 ^ 53 : Nat) : Rat) < two 1023 := by decide +kernel
    have := natCast_nonneg n
    unfold ab; grind
  have r := mul_rounds o.1 one.1 big
  rw [e2]
  refine ⟨r.1, ?_⟩
  rw [o.2, one.2, Rat.mul_one] at r
  exact rounds_exact r.2 (o.2 ▸ val_rep o.1)

/-! `total_cmp` agrees with the order of the represented values. -/

/-- Magnitude encoded by the low 63 bits. -/
def magBits (n : Nat) : Rat :=
  if n / 2 ^ 52 = 0 then ((n % 2 ^ 52 : Nat) : Rat) * two (-1074)
  else ((2 ^ 52 + n % 2 ^ 52 : Nat) : Rat) * two ((n / 2 ^ 52 : Nat) - 1075)

theorem magBits_nonneg (n : Nat) : 0 ≤ magBits n := by
  unfold magBits; split <;> exact Rat.mul_nonneg (natCast_nonneg _) (Rat.le_of_lt (two_pos _))

theorem magBits_lt {n m : Nat} (h : n < m) : magBits n < magBits m := by
  have hn := Nat.mod_lt n (show 0 < 2 ^ 52 by decide)
  have hm := Nat.mod_lt m (show 0 < 2 ^ 52 by decide)
  have dn := Nat.div_add_mod n (2 ^ 52)
  have dm := Nat.div_add_mod m (2 ^ 52)
  have hd : n / 2 ^ 52 ≤ m / 2 ^ 52 := Nat.div_le_div_right (by omega)
  have same {a b : Nat} (e : Int) (h : a < b) : (a : Rat) * two e < b * two e :=
    Rat.mul_lt_mul_of_pos_right (by exact_mod_cast h) (two_pos e)
  unfold magBits
  by_cases h0 : m / 2 ^ 52 = 0
  · rw [ite_eq_left (by omega), ite_eq_left h0]
    exact same _ (by omega)
  · rw [ite_eq_right h0]
    by_cases h1 : n / 2 ^ 52 = 0
    · rw [ite_eq_left h1]
      by_cases h2 : m / 2 ^ 52 = 1
      · rw [h2]; exact same _ (by omega)
      · by_cases h3 : n % 2 ^ 52 = 0
        · rw [h3]
          have : (0 : Rat) < ((2 ^ 52 + m % 2 ^ 52 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 ^ 52 + m % 2 ^ 52)
          have := Rat.mul_pos this (two_pos ((m / 2 ^ 52 : Nat) - 1075))
          grind
        · exact canon_lt ⟨by omega, by omega, by decide, .inr rfl⟩ ⟨by omega, by omega, by omega, .inl (by omega)⟩ (by omega)
    · rw [ite_eq_right h1]
      by_cases h2 : n / 2 ^ 52 = m / 2 ^ 52
      · rw [h2]; exact same _ (by omega)
      · exact canon_lt ⟨by omega, by omega, by omega, .inl (by omega)⟩ ⟨by omega, by omega, by omega, .inl (by omega)⟩ (by omega)

def signed (s : Sign) (r : Rat) : Rat := match s with | .positive => r | .negative => -r

theorem val_bits {x : Float} (h : x.isFinite = true) :
    val x = if x.toBits.toNat < 2 ^ 63 then magBits x.toBits.toNat else -magBits (x.toBits.toNat - 2 ^ 63) := by
  have k := fin_ok h
  let b : BitVec B.numBits := x.toModel.toBits.toBitVec
  have hu : x.toModel.unpack = UnpackedFloat.unpack B b := rfl
  have hn : x.toBits.toNat = b.toNat := rfl
  have hE : (unpackExponent b).toNat = b.toNat / 2 ^ 52 % 2 ^ 11 := by
    simp only [unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hM : (unpackMantissa b).toNat = b.toNat % 2 ^ 52 := by
    simp only [unpackMantissa, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    try rfl
  have hS : (unpackSign b).toNat = b.toNat / 2 ^ 63 % 2 := by
    simp only [unpackSign, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have sgn : Sign.ofBitVec (unpackSign b) = if b.toNat < 2 ^ 63 then .positive else .negative := by
    unfold Sign.ofBitVec
    by_cases c : b.toNat < 2 ^ 63
    · rw [ite_eq_left c, ite_eq_left]
      apply BitVec.eq_of_toNat_eq; rw [hS]; change _ = 0; omega
    · rw [ite_eq_right c, ite_eq_right]
      intro hh; have := congrArg BitVec.toNat hh; rw [hS] at this; change _ = 0 at this; omega
  rw [hn]
  unfold val; rw [hu] at k ⊢
  revert k
  unfold UnpackedFloat.unpack
  dsimp only
  rw [sgn]
  generalize hs : (if b.toNat < 2 ^ 63 then Sign.positive else Sign.negative) = s
  have low : b.toNat % 2 ^ 63 = if b.toNat < 2 ^ 63 then b.toNat else b.toNat - 2 ^ 63 := by split <;> omega
  have goal : ∀ r : Rat, r = magBits (b.toNat % 2 ^ 63) →
      signed s r =
        if b.toNat < 2 ^ 63 then magBits b.toNat else -magBits (b.toNat - 2 ^ 63) := by
    rintro r rfl
    rw [low, ← hs]; split <;> rfl
  have m1 : b.toNat % 2 ^ 63 / 2 ^ 52 = b.toNat / 2 ^ 52 % 2 ^ 11 := by omega
  have m2 : b.toNat % 2 ^ 63 % 2 ^ 52 = b.toNat % 2 ^ 52 := by omega
  split
  · split <;> intro k <;> exact absurd k (by simp [UOk])
  · split
    · rename_i h1
      have z : b.toNat / 2 ^ 52 % 2 ^ 11 = 0 := by rw [← hE, h1]; rfl
      split
      · rename_i h2
        have z2 : b.toNat % 2 ^ 52 = 0 := by rw [← hM, h2]; rfl
        intro _
        rw [← goal 0 (by unfold magBits; rw [m1, m2, z, z2]; decide +kernel)]
        cases s <;> simp [uval, signed]
      · intro _
        have e : ((unpackExponent b).toNat : Int) - (B.exponentBias + B.mantissaBitsWithoutImplicit) + 1 = -1074 := by
          rw [h1]; decide
        rw [← goal (((unpackMantissa b).toNat : Rat) * two (-1074)) (by unfold magBits; rw [m1, m2, z, hM]; rfl), ← e]
        cases s <;> rfl
    · rename_i h1
      have z : b.toNat / 2 ^ 52 % 2 ^ 11 ≠ 0 := by
        intro z; apply h1; apply BitVec.eq_of_toNat_eq; rw [hE, z]; rfl
      intro _
      have hv : (1#1 ++ unpackMantissa b).toNat = 2 ^ 52 + b.toNat % 2 ^ 52 := by
        rw [BitVec.toNat_append]
        change (1 <<< 52) ||| _ = _
        rw [← Nat.shiftLeft_add_eq_or_of_lt (by have := (unpackMantissa b).isLt; exact this), Nat.shiftLeft_eq, hM]
      rw [← goal (((1#1 ++ unpackMantissa b).toNat : Rat) * two (((unpackExponent b).toNat : Int) - 1075))
        (by unfold magBits; rw [m1, m2, ite_eq_right z, hv, hE])]
      cases s <;> rfl

theorem neg_gap {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x < -y) : False := by grind

/-- On finite values `total_cmp` refines the numeric order. Only equal values
(the two zeros) need a tie rule. -/
theorem totalKey_lt {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : val a < val b) : totalKey a < totalKey b := by
  rw [val_bits ha, val_bits hb] at h
  unfold totalKey
  generalize a.toBits.toNat = n at *
  generalize b.toBits.toNat = m at *
  have lt_of {i j : Nat} (h : magBits i < magBits j) : i < j := by
    rcases Nat.lt_trichotomy i j with c | c | c
    · exact c
    · subst c; grind
    · have := magBits_lt c; grind
  dsimp only
  by_cases h1 : n < 2 ^ 63 <;> by_cases h2 : m < 2 ^ 63 <;>
    simp only [h1, h2, ite_true, ite_false] at h ⊢
  · have := lt_of h; omega
  · exact (neg_gap (magBits_nonneg n) (magBits_nonneg _) h).elim
  · omega
  · have := lt_of (show magBits (m - 2 ^ 63) < magBits (n - 2 ^ 63) by grind); omega

section
/-! ## 2. Error bounds that combine

`Approx f q b`, from Numerics, says that `f` is finite, is within `b.err` of `q`, and `|q| ≤ b.mag`. -/

/-- `a` fits inside `o`, with no risk of overflow. -/
def fits (a o : Bd) : Bool := decide (a.err ≤ o.err) && decide (a.mag ≤ o.mag) && decide (o.mag + o.err < two 1023)

theorem weaken {f q} {a b : Bd} (h : Approx f q a) (h1 : a.err ≤ b.err) (h2 : a.mag ≤ b.mag) : Approx f q b :=
  ⟨h.1, Rat.le_trans h.2.1 h1, Rat.le_trans h.2.2 h2⟩

theorem fits_small {a o : Bd} (h : fits a o = true) :
    a.err ≤ o.err ∧ a.mag ≤ o.mag ∧ a.mag + a.err < two 1023 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, by grind⟩

theorem fit {f q} {a o : Bd} (h : fits a o = true) (x : Approx f q a) : Approx f q o :=
  weaken x (fits_small h).1 (fits_small h).2.1

def addBd (a b : Bd) : Bd := .round (a.mag + b.mag) (a.err + b.err)
/-- Quotient bound when the ideal divisor is at least `lo` in size. -/
def divBd (a b : Bd) (lo : Rat) : Bd :=
  .round (a.mag * (1 / lo)) ((a.err + a.mag * (1 / lo) * b.err) * (1 / (lo - b.err)))

variable {f g : Float} {p q : Rat} {a b o : Bd}

theorem mul_fit (h : fits (mulBd a b) o = true) (hf : Approx f p a) (hg : Approx g q b) :
    Approx (f * g) (p * q) o := fit h (approx_mul hf hg (fits_small h).2.2)

theorem add_fit (h : fits (addBd a b) o = true) (hf : Approx f p a) (hg : Approx g q b) :
    Approx (f + g) (p + q) o := by
  have hd : ab (val f + val g - (p + q)) ≤ a.err + b.err := by
    have := hf.2.1; have := hg.2.1; unfold ab at *; grind
  have hm : ab (p + q) ≤ a.mag + b.mag := by
    have := hf.2.2; have := hg.2.2; unfold ab at *; grind
  have r := add_rounds hf.1 hg.1 (round_small hd hm (fits_small h).2.2)
  exact fit h ⟨r.1, round_step hd hm r.2, hm⟩

theorem sub_fit (h : fits (addBd a b) o = true) (hf : Approx f p a) (hg : Approx g q b) :
    Approx (f - g) (p - q) o := by
  have hd : ab (val f - val g - (p - q)) ≤ a.err + b.err := by
    have := hf.2.1; have := hg.2.1; unfold ab at *; grind
  have hm : ab (p - q) ≤ a.mag + b.mag := by
    have := hf.2.2; have := hg.2.2; unfold ab at *; grind
  have r := sub_rounds hf.1 hg.1 (round_small hd hm (fits_small h).2.2)
  exact fit h ⟨r.1, round_step hd hm r.2, hm⟩

theorem neg_fit (h : a.mag + a.err < two 1023) (hf : Approx f p a) : Approx (-f) (-p) a := by
  have s : ab (val f) < two 1023 := by
    have := hf.2.1; have := hf.2.2; unfold ab at *; grind
  have r := neg_exact hf.1 s
  refine ⟨r.1, ?_, by rw [ab_neg]; exact hf.2.2⟩
  have := hf.2.1
  rw [r.2]; unfold ab at *; grind

theorem ab_inv_le {x lo : Rat} (h0 : 0 < lo) (h : lo ≤ ab x) : ab (1 / x) ≤ 1 / lo := by
  have key : ∀ y : Rat, lo ≤ y → 0 ≤ 1 / y ∧ 1 / y ≤ 1 / lo := by
    intro y hy
    have py : 0 < y := by grind
    have p1 : 0 < y⁻¹ := Rat.inv_pos.2 py
    have p2 : 0 < lo⁻¹ := Rat.inv_pos.2 h0
    have e1 : y * y⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have e2 : lo * lo⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have m := Rat.mul_le_mul_of_nonneg_right hy (Rat.le_of_lt (Rat.mul_pos p1 p2))
    simp only [Rat.div_def, Rat.one_mul]
    constructor <;> grind
  unfold ab at h
  by_cases hx : 0 ≤ x
  · have := key x (by grind)
    unfold ab; grind
  · have := key (-x) (by grind)
    have e : 1 / (-x) = -(1 / x) := by
      have c1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
      have c2 : (-x) * (-x)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
      simp only [Rat.div_def, Rat.one_mul]; grind
    rw [e] at this
    unfold ab; grind

theorem div_fit {lo : Rat} (h : fits (divBd a b lo) o = true) (hlo : b.err < lo) (hq : lo ≤ ab q)
    (hf : Approx f p a) (hg : Approx g q b) : Approx (f / g) (p / q) o := by
  have eb := (bd_nonneg hg).1
  have p0 : 0 < lo := by grind
  have q0 : q ≠ 0 := by intro e; subst e; unfold ab at hq; grind
  have gl : lo - b.err ≤ ab (val g) := by have := hg.2.1; unfold ab at *; grind
  have g0 : val g ≠ 0 := by intro e; rw [e] at gl; unfold ab at gl; grind
  have ig := ab_inv_le (by grind : 0 < lo - b.err) gl
  have iq := ab_inv_le p0 hq
  have hm : ab (p / q) ≤ a.mag * (1 / lo) := by
    have e : p / q = p * (1 / q) := by simp only [Rat.div_def, Rat.one_mul]
    rw [e]; exact ab_mul_le hf.2.2 iq
  have hd : ab (val f / val g - p / q) ≤ (a.err + a.mag * (1 / lo) * b.err) * (1 / (lo - b.err)) := by
    have e : val f / val g - p / q = ((val f - p) - p / q * (val g - q)) * (1 / val g) := by
      have c1 : val g * (val g)⁻¹ = 1 := Rat.mul_inv_cancel _ g0
      have c2 : q * q⁻¹ = 1 := Rat.mul_inv_cancel _ q0
      simp only [Rat.div_def, Rat.one_mul]; grind
    rw [e]
    refine ab_mul_le ?_ ig
    have t := ab_mul_le hm hg.2.1
    have := hf.2.1
    unfold ab at *; grind
  have r := div_rounds hf.1 hg.1 g0 (round_small hd hm (fits_small h).2.2)
  exact fit h ⟨r.1, round_step hd hm r.2, hm⟩

/-- An input that the ideal calculation reads exactly. -/
theorem exact_in {f : Float} {m : Rat} (h : f.isFinite = true) (hm : ab (val f) ≤ m) : Approx f (val f) ⟨m, 0⟩ :=
  ⟨h, by rw [show val f - val f = 0 by grind]; exact (by decide +kernel : ab 0 ≤ 0), hm⟩

theorem lt_near (hf : Approx f p a) (hg : Approx g q b) (gap : a.err + b.err < ab (p - q)) :
    f < g ↔ p < q := by
  rw [lt_exact hf.1 hg.1]
  have := hf.2.1; have := hg.2.1; unfold ab at *; constructor <;> intro _ <;> grind

/-! `f64::max` and `f64::clamp` cannot amplify an error. -/

theorem rmax_approx (hf : Approx f p a) (hg : Approx g q a) :
    Approx (Scoring.rmax f g) (Scoring.rmax p q) a := by
  have ef : (Arith.beq f f : Bool) = true := by
    change (f == f) = true; rw [beq_exact hf.1 hf.1]; simp
  have e1 : Scoring.rmax f g = if f < g then g else f := by
    unfold Scoring.rmax; rw [ef]
    change (if decide (f < g) = true then g else if true = true then f else g) = _
    simp
  rw [e1, Scoring.rmax_rat]
  have hl := lt_exact hf.1 hg.1
  obtain ⟨f1, f2, f3⟩ := hf
  obtain ⟨g1, g2, g3⟩ := hg
  by_cases c : f < g
  · rw [ite_eq_left c]
    have := hl.1 c
    split
    · exact ⟨g1, g2, g3⟩
    · refine ⟨g1, ?_, f3⟩; unfold ab at *; grind
  · rw [ite_eq_right c]
    have : ¬ val f < val g := fun h => c (hl.2 h)
    split
    · refine ⟨f1, ?_, g3⟩; unfold ab at *; grind
    · exact ⟨f1, f2, f3⟩

/-- Clamp between nearby bounds, for ordered ideal and machine bounds. -/
theorem clamp_approx {l u : Float} {l' u' : Rat} (hf : Approx f p a) (hl : Approx l l' a) (hu : Approx u u' a)
    (o1 : val l ≤ val u) (o2 : l' ≤ u') :
    Approx (Scoring.clamp f l u) (Scoring.clamp p l' u') a := by
  have e1 : Scoring.clamp f l u = if f < l then l else if u < f then u else f := by
    unfold Scoring.clamp
    change (if decide (f < l) = true then l else if decide (u < f) = true then u else f) = _
    simp
  rw [e1, Scoring.clamp_rat]
  have h1 := lt_exact hf.1 hl.1
  have h2 := lt_exact hu.1 hf.1
  obtain ⟨f1, f2, f3⟩ := hf
  obtain ⟨l1, l2, l3⟩ := hl
  obtain ⟨u1, u2, u3⟩ := hu
  simp only [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · repeat' split
    all_goals assumption
  · unfold ab at *; repeat' split
    all_goals grind
  · unfold ab at *; repeat' split
    all_goals grind
end

/-! ## 3. Constants and inputs -/

theorem lit_zero : (Scoring.zero : Float) = 0 := by decide +kernel
theorem lit_one : (Scoring.one : Float).isFinite = true ∧ val (Scoring.one : Float) = 1 := by decide +kernel

/-- Numbers in `Weights`, with the index used for bounds. -/
def weightAt {α : Type} [Arith α] (w : Weights α) : Nat → α
  | 0 => w.favorite | 1 => w.reply | 2 => w.retweet | 3 => w.photo_expand | 4 => w.video_open
  | 5 => w.click | 6 => w.open_link | 7 => w.profile_click | 8 => w.vqv | 9 => w.share
  | 10 => w.share_via_dm | 11 => w.share_via_copy_link | 12 => w.dwell | 13 => w.quote
  | 14 => w.quoted_click | 15 => w.quoted_vqv | 16 => w.cont_dwell_time | 17 => w.cont_click_dwell_time
  | 18 => w.video_continuation | 19 => w.user_video_continuation | 20 => w.profile_visit_secs
  | 21 => w.follow_author | 22 => w.not_interested | 23 => w.block_author | 24 => w.mute_author
  | 25 => w.report | 26 => w.not_dwelled | 27 => w.post_unexplored | 28 => w.post_video
  | 29 => w.grok_analyze | 30 => w.future_time_5m | 31 => w.completion | 32 => w.engage_bias
  | 33 => w.bidirectional_follow_reply_weight_boost | 34 => w.bidirectional_follow_dwell_weight_boost
  | 35 => w.author_diversity_floor | 36 => w.not_dwelled_power_offset
  | _ => Scoring.zero

/-- Predictions, with the index used in Numerics.lean. 30 is the uncentred session time. -/
def scoreAt {α : Type} (s : Scores α) : Nat → Option α
  | 0 => s.favorite_score | 1 => s.reply_score | 2 => s.retweet_score | 3 => s.photo_expand_score
  | 4 => s.video_open_score | 5 => s.click_score | 6 => s.open_link_score | 7 => s.profile_click_score
  | 8 => s.vqv_score | 9 => s.share_score | 10 => s.share_via_dm_score | 11 => s.share_via_copy_link_score
  | 12 => s.dwell_score | 13 => s.quote_score | 14 => s.quoted_click_score | 15 => s.quoted_vqv_score
  | 16 => s.dwell_time | 17 => s.click_dwell_time | 18 => s.home_video_continuation_secs
  | 20 => s.home_profile_visit_secs | 21 => s.follow_author_score | 22 => s.not_interested_score
  | 23 => s.block_author_score | 24 => s.mute_author_score | 25 => s.report_score
  | 26 => s.not_dwelled_score | 27 => s.post_unexplored_score | 28 => s.post_video_score
  | 29 => s.grok_analyze_score | 30 => s.home_future_time_5m_secs | 31 => s.completion_score
  | _ => none

/-- Both missing, or both present and close. -/
def OptNear (b : Bd) : Option Float → Option Rat → Prop
  | none, none => 0 ≤ b.err ∧ 0 ≤ b.mag
  | some f, some q => Approx f q b
  | _, _ => False

theorem OptNear.getD {b x y} (h : OptNear b x y) : Approx (x.getD 0) (y.getD 0) b := by
  match x, y, h with
  | none, none, h => exact approx_zero h.1 h.2
  | some _, some _, h => exact h

/-- Bounds for every weight and input. -/
structure Caps where
  weight : Nat → Bd
  /-- Reply and dwell weight after a possible mutual-follow boost. -/
  reply : Bd
  dwell : Bd
  /-- Inputs. 19 is user video seconds, 30 is centred session time. -/
  input : Nat → Bd

def Caps.effective (K : Caps) (j : Nat) : Bd := if j = 1 then K.reply else if j = 12 then K.dwell else K.weight j
def Caps.slot (K : Caps) (i : Nat) : Bd := if i < 40 then K.input i else K.effective (i - 40)

/-- The machine weights are close to the ideal ones and every switch is equal.
Zero tests must also agree, because the source branches on them. -/
structure WeightsNear (K : Caps) (wF : Weights Float) (w : Weights Rat) : Prop where
  near : ∀ i, Approx (weightAt wF i) (weightAt w i) (K.weight i)
  reply_boost : val wF.bidirectional_follow_reply_weight_boost = 0 ↔ w.bidirectional_follow_reply_weight_boost = 0
  dwell_boost : val wF.bidirectional_follow_dwell_weight_boost = 0 ↔ w.bidirectional_follow_dwell_weight_boost = 0
  exponent : wF.not_dwelled_power_exponent.isFinite = true ∧
    (val wF.not_dwelled_power_exponent = 0 ↔ w.not_dwelled_power_exponent = 0)
  unexplored : wF.post_unexplored_include_out_of_network = w.post_unexplored_include_out_of_network
  min_completion : wF.completion_min_video_duration_ms = w.completion_min_video_duration_ms
  diversity : wF.enable_author_diversity = w.enable_author_diversity
  rescore : wF.oon_rescore_in_network_replies_retweets = w.oon_rescore_in_network_replies_retweets
  pre_offset : wF.multiplier_pre_offset = w.multiplier_pre_offset
  mode : wF.multiplicative = w.multiplicative

/-- One candidate as the machine and the ideal calculation see it. -/
structure CandNear (K : Caps) (cF : Cand Float) (c : Cand Rat) : Prop where
  scores : ∀ i, i ≠ 30 → OptNear (K.input i) (scoreAt cF.phoenix_scores i) (scoreAt c.phoenix_scores i)
  user : OptNear (K.input 19) cF.user_video_continuation_secs c.user_video_continuation_secs
  future : OptNear (K.input 30) cF.future_time_5m_centered_secs c.future_time_5m_centered_secs
  cached : c.weighted_score = cF.weighted_score.map val ∧ ∀ s ∈ cF.weighted_score, s.isFinite = true
  bonus_finite : cF.author_exploration_bonus.isFinite = true
  bonus : c.author_exploration_bonus = val cF.author_exploration_bonus
  author : cF.author_id = c.author_id
  network : cF.in_network = c.in_network
  is_reply : cF.is_reply = c.is_reply
  is_retweet : cF.is_retweet = c.is_retweet
  mutual_follow : cF.is_mutual_follow_author = c.is_mutual_follow_author
  vqv : cF.vqv_eligible = c.vqv_eligible
  quoted_vqv : cF.quoted_vqv_eligible = c.quoted_vqv_eligible
  duration : cF.min_video_duration_ms = c.min_video_duration_ms
  lift : cF.cold_start_lift_to_rank = c.cold_start_lift_to_rank

/-! ## 4. The weighted sum and the normaliser -/

def slots {α : Type} [Arith α] (w : Weights α) (c : Cand α) (i : Nat) : Option α :=
  if i = 19 then c.user_video_continuation_secs
  else if i = 30 then c.future_time_5m_centered_secs
  else if i = 31 then some (Scoring.completionOf w c)
  else if i < 40 then scoreAt c.phoenix_scores i
  else some (match i - 40 with
    | 1 => Scoring.replyWeightFor w c
    | 8 => if c.vqv_eligible then w.vqv else Scoring.zero
    | 12 => Scoring.dwellWeightFor w c
    | 15 => if c.quoted_vqv_eligible then w.quoted_vqv else Scoring.zero
    | 27 => Scoring.unexploredWeight w c
    | j => weightAt w j)

def head (i : Nat) : Ex := .mul (.inp i) (.inp (40 + i))

/-- `weighted_terms` as expressions, in source order. -/
def terms : List (String × Ex) := [
  ("favorite", head 0), ("reply", head 1), ("retweet", head 2), ("photo_expand", head 3),
  ("video_open", head 4), ("click", head 5), ("open_link", head 6), ("profile_click", head 7),
  ("vqv", head 8), ("share", head 9), ("share_via_dm", head 10), ("share_via_copy_link", head 11),
  ("dwell", head 12), ("quote", head 13), ("quoted_click", head 14), ("quoted_vqv", head 15),
  ("dwell_time", head 16), ("click_dwell_time", head 17),
  ("video_continuation", .mul (.mul (.prod 4 18) (.inp 58))
    (.add (.lit Scoring.one 1) (.mul (.inp 71) (.inp 31)))),
  ("user_video_continuation", .mul (.prod 4 19) (.inp 59)),
  ("profile_visit_secs", .mul (.prod 7 20) (.inp 60)),
  ("follow_author", head 21), ("not_interested", head 22), ("block_author", head 23),
  ("mute_author", head 24), ("report", head 25), ("not_dwelled", head 26),
  ("post_unexplored", head 27), ("post_video", head 28), ("grok_analyze", head 29),
  ("future_time_5m", .guard (head 30))]

def sumEx (ts : List (String × Ex)) : Ex := (ts.map (·.2)).foldl .add (.lit (-0.0) 0)
def rawEx : Ex := sumEx terms
def engageEx : Ex := sumEx (terms.filter fun t => t.1 != "dwell_time" && t.1 != "not_dwelled")

theorem run_apply (s : Option Float) (x : Float) : Scoring.apply s x = s.getD 0 * x := by
  unfold Scoring.apply; rw [lit_zero]; rfl

theorem run_product (a b : Option Float) :
    (Scoring.product a b).getD 0 = (match a, b with | some a, some b => a * b | _, _ => 0) := by
  cases a <;> cases b <;> rfl

theorem run_terms (w : Weights Float) (c : Cand Float) :
    terms.map (fun t => (t.1, t.2.run (slots w c))) = Scoring.weightedTerms w c := by
  have hf : (Ex.guard (head 30)).run (slots w c) = Scoring.futureTerm w c := by
    unfold Scoring.futureTerm; rw [run_apply, lit_zero]; rfl
  simp only [terms, List.map, hf]
  unfold Scoring.weightedTerms
  simp only [run_apply, run_product]
  rfl

theorem zero_rat : (Scoring.zero : Rat) = 0 := Scoring.rat_zero
theorem one_rat : (Scoring.one : Rat) = 1 := Scoring.rat_one

theorem ideal_apply (s : Option Rat) (x : Rat) : Scoring.apply s x = s.getD 0 * x := by
  unfold Scoring.apply; rw [zero_rat]; rfl

theorem ideal_terms (w : Weights Rat) (c : Cand Rat) :
    terms.map (fun t => (t.1, t.2.ideal (fun i => (slots w c i).getD 0))) = Scoring.weightedTerms w c := by
  have hf : (Ex.guard (head 30)).ideal (fun i => (slots w c i).getD 0) = Scoring.futureTerm w c := by
    unfold Scoring.futureTerm; rw [ideal_apply]; rfl
  simp only [terms, List.map, hf]
  unfold Scoring.weightedTerms
  simp only [ideal_apply, Scoring.product_getD, one_rat]
  rfl

theorem run_sum (x : Env) (ts : List (String × Ex)) :
    (sumEx ts).run x = Scoring.sum (ts.map fun t => t.2.run x) := by
  unfold sumEx Scoring.sum
  rw [run_foldl, List.foldl_map, List.foldl_map]; rfl

theorem ideal_sum (q : Nat → Rat) (ts : List (String × Ex)) :
    (sumEx ts).ideal q = Scoring.sum (ts.map fun t => t.2.ideal q) := by
  unfold sumEx Scoring.sum
  have : ∀ (ts : List Ex) (a : Ex), (ts.foldl .add a).ideal q = ts.foldl (fun s t => s + t.ideal q) (a.ideal q) := by
    intro ts; induction ts with
    | nil => exact fun _ => rfl
    | cons t ts ih => exact fun a => ih _
  rw [this, List.foldl_map, List.foldl_map]; rfl

theorem raw_run (w : Weights Float) (c : Cand Float) : rawEx.run (slots w c) = Scoring.weightedScore w c := by
  unfold rawEx Scoring.weightedScore; rw [run_sum, ← run_terms, List.map_map]; rfl

theorem raw_ideal (w : Weights Rat) (c : Cand Rat) :
    rawEx.ideal (fun i => (slots w c i).getD 0) = Scoring.weightedScore w c := by
  unfold rawEx Scoring.weightedScore; rw [ideal_sum, ← ideal_terms, List.map_map]; rfl

theorem engage_run (w : Weights Float) (c : Cand Float) : engageEx.run (slots w c) = Scoring.engageSum w c := by
  unfold engageEx Scoring.engageSum; rw [run_sum, ← run_terms, List.filter_map, List.map_map]; rfl

theorem engage_ideal (w : Weights Rat) (c : Cand Rat) :
    engageEx.ideal (fun i => (slots w c i).getD 0) = Scoring.engageSum w c := by
  unfold engageEx Scoring.engageSum; rw [ideal_sum, ← ideal_terms, List.filter_map, List.map_map]; rfl

section
variable {K : Caps} {wF : Weights Float} {w : Weights Rat} {cF : Cand Float} {c : Cand Rat}

/-- The effective weights and the completion clamp stay inside their bounds. -/
def Caps.inputsOk (K : Caps) : Bool :=
  fits (addBd (K.weight 1) (K.weight 33)) K.reply && fits (K.weight 1) K.reply &&
  fits (addBd (K.weight 12) (K.weight 34)) K.dwell && fits (K.weight 12) K.dwell &&
  fits ⟨1, 0⟩ (K.input 31)

theorem zero_near {b : Bd} (h : 0 ≤ b.err ∧ 0 ≤ b.mag) : Approx (Scoring.zero : Float) (Scoring.zero : Rat) b := by
  rw [lit_zero, zero_rat]; exact approx_zero h.1 h.2

theorem one_near {b : Bd} (h : fits ⟨1, 0⟩ b = true) : Approx (Scoring.one : Float) (Scoring.one : Rat) b := by
  have e := fits_small h
  refine ⟨lit_one.1, ?_, ?_⟩
  · rw [lit_one.2, one_rat]; exact Rat.le_trans (by decide +kernel) e.1
  · rw [one_rat]; exact Rat.le_trans (by decide +kernel) e.2.1

theorem beq_zero {x : Float} (h : x.isFinite = true) : Arith.beq x Scoring.zero = decide (val x = 0) := by
  change (x == (Scoring.zero : Float)) = _
  rw [lit_zero, beq_exact h (by decide +kernel), show val 0 = 0 by decide +kernel]

/-- A weight with an optional mutual-follow boost. -/
theorem boosted_near {a b o : Bd} {x y : Float} {p q : Rat} (e : Bool)
    (h1 : fits (addBd a b) o = true) (h2 : fits a o = true) (hx : Approx x p a) (hy : Approx y q b)
    (hz : val y = 0 ↔ q = 0) :
    Approx (if (!Arith.beq y Scoring.zero && e) = true then x + y else x)
      (if (!Arith.beq q Scoring.zero && e) = true then p + q else p) o := by
  rw [beq_zero hy.1, zero_rat, Scoring.rat_beq]
  by_cases c : q = 0
  · simp only [hz.2 c, c, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    exact fit h2 hx
  · have : ¬ val y = 0 := fun h => c (hz.1 h)
    simp only [this, c, decide_false, Bool.not_false, Bool.true_and]
    split
    · exact add_fit h1 hx hy
    · exact fit h2 hx

theorem completion_near (hK : fits ⟨1, 0⟩ (K.input 31) = true) (hw : WeightsNear K wF w) (hc : CandNear K cF c) :
    Approx (Scoring.completionOf wF cF) (Scoring.completionOf w c) (K.input 31) := by
  have hs := hc.scores 31 (by decide)
  have z : 0 ≤ (K.input 31).err ∧ 0 ≤ (K.input 31).mag := bd_nonneg (one_near hK)
  change OptNear _ cF.phoenix_scores.completion_score c.phoenix_scores.completion_score at hs
  unfold Scoring.completionOf
  rw [hw.min_completion, hc.duration]
  match cF.phoenix_scores.completion_score, c.phoenix_scores.completion_score, hs with
  | none, none, _ => exact zero_near z
  | some f, some q, hs =>
    have hf : (Arith.fin f : Bool) = true := hs.1
    simp only [hf, Scoring.rat_fin, Bool.true_and]
    split
    · exact clamp_approx hs (zero_near z) (one_near hK)
        (by rw [lit_one.2, lit_zero]; decide +kernel) (by rw [one_rat, zero_rat]; decide)
    · exact zero_near z

theorem slot_near (hK : K.inputsOk = true) (hw : WeightsNear K wF w) (hc : CandNear K cF c) (i : Nat) :
    Approx ((slots wF cF i).getD 0) ((slots w c i).getD 0) (K.slot i) := by
  simp only [Caps.inputsOk, Bool.and_eq_true] at hK
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hK
  unfold slots Caps.slot
  by_cases h19 : i = 19
  · subst h19; exact hc.user.getD
  by_cases h30 : i = 30
  · subst h30; exact hc.future.getD
  by_cases h31 : i = 31
  · subst h31; exact completion_near k5 hw hc
  simp only [h19, h30, h31, ite_false]
  by_cases h40 : i < 40
  · simp only [h40, ite_true]; exact (hc.scores i h30).getD
  · simp only [h40, ite_false, Option.getD_some]
    generalize i - 40 = j
    have gate (e : Bool) (x : Float) (p : Rat) (b : Bd) (h : Approx x p b) :
        Approx (if e = true then x else Scoring.zero) (if e = true then p else Scoring.zero) b := by
      split
      · exact h
      · exact zero_near (bd_nonneg h)
    have eligible : Scoring.boostEligible cF = Scoring.boostEligible c := by
      unfold Scoring.boostEligible; rw [hc.is_reply, hc.is_retweet, hc.mutual_follow]
    split
    · unfold Scoring.replyWeightFor; rw [eligible]
      exact boosted_near _ k1 k2 (hw.near 1) (hw.near 33) hw.reply_boost
    · rw [hc.vqv]; exact gate _ _ _ _ (hw.near 8)
    · unfold Scoring.dwellWeightFor; rw [eligible]
      exact boosted_near _ k3 k4 (hw.near 12) (hw.near 34) hw.dwell_boost
    · rw [hc.quoted_vqv]; exact gate _ _ _ _ (hw.near 15)
    · unfold Scoring.unexploredWeight; rw [hw.unexplored, hc.network]; exact gate _ _ _ _ (hw.near 27)
    · rename_i n1 _ n2 _ _
      have : K.effective j = K.weight j := by unfold Caps.effective; rw [ite_eq_right n1, ite_eq_right n2]
      rw [this]; exact hw.near j

theorem slot_none (hc : CandNear K cF c) (i : Nat) (h : slots wF cF i = none) : (slots w c i).getD 0 = 0 := by
  have key {b x y} (n : OptNear b x y) (h : x = none) : y.getD 0 = 0 := by
    subst h; cases y with
    | none => rfl
    | some _ => exact n.elim
  unfold slots at h ⊢
  by_cases h19 : i = 19
  · subst h19; exact key hc.user h
  by_cases h30 : i = 30
  · subst h30; exact key hc.future h
  by_cases h31 : i = 31
  · subst h31; cases h
  simp only [h19, h30, h31, ite_false] at h ⊢
  by_cases h40 : i < 40
  · simp only [h40, ite_true] at h ⊢; exact key (hc.scores i h30) h
  · simp only [h40, ite_false] at h; cases h

/-- A certified bound on the sum follows from evaluating the analyser once. -/
theorem raw_near {o : Bd} (hK : K.inputsOk = true) (hok : (rawEx.ok K.slot && fits (rawEx.bd K.slot) o) = true)
    (hw : WeightsNear K wF w) (hc : CandNear K cF c) :
    Approx (Scoring.weightedScore wF cF) (Scoring.weightedScore w c) o := by
  simp only [Bool.and_eq_true] at hok
  have s := analysis_sound _ _ _ (slot_near hK hw hc) (slot_none hc) rawEx hok.1
  rw [raw_run, raw_ideal] at s; exact fit hok.2 s

theorem engage_near {o : Bd} (hK : K.inputsOk = true)
    (hok : (engageEx.ok K.slot && fits (engageEx.bd K.slot) o) = true)
    (hw : WeightsNear K wF w) (hc : CandNear K cF c) :
    Approx (Scoring.engageSum wF cF) (Scoring.engageSum w c) o := by
  simp only [Bool.and_eq_true] at hok
  have s := analysis_sound _ _ _ (slot_near hK hw hc) (slot_none hc) engageEx hok.1
  rw [engage_run, engage_ideal] at s; exact fit hok.2 s

/-! The normaliser. -/

def posEx : Ex := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 27, 28, 29].foldl (fun e i => .add e (.inp i)) (.inp 0)
def negEx : Ex := .add (.add (.add (.inp 22) (.inp 23)) (.inp 24)) (.inp 25)

/-- Bounds for the normaliser, with ideal lower limits on the total and on the positive weights. -/
structure Norm where
  /-- The mode these bounds are for. -/
  mult : Bool
  neg : Bd
  tot : Bd
  lo : Rat
  pos : Rat

def Norm.ok (K : Caps) (N : Norm) : Bool :=
  let P := posEx.bd K.weight
  let n4 := negEx.bd K.weight
  let n5 := addBd n4 (K.weight 26)
  posEx.ok K.weight && negEx.ok K.weight && fits n4 N.neg && fits n5 N.neg && fits (addBd P n5) N.tot &&
    fits (addBd P (K.weight 32)) (addBd P (K.weight 32)) && fits (addBd (addBd P (K.weight 32)) n4) N.tot &&
    decide (N.tot.err < N.lo) && decide (0 ≤ N.pos)

/-- What the ideal weights must satisfy: a positive total and enough positive weight. -/
structure Normal (N : Norm) (w : Weights Rat) : Prop where
  mode : w.multiplicative = N.mult
  total : N.lo ≤ Scoring.offsetTotalSum w
  positive : N.pos ≤ Scoring.offsetTotalSum w - Scoring.offsetNegativeSum w

theorem sums_near {N : Norm} (h : N.ok K = true) (hw : WeightsNear K wF w) :
    Approx (Scoring.offsetNegativeSum wF) (Scoring.offsetNegativeSum w) N.neg ∧
      Approx (Scoring.offsetTotalSum wF) (Scoring.offsetTotalSum w) N.tot := by
  simp only [Norm.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have hin : ∀ i, Approx (((fun i => some (weightAt wF i)) i : Option Float).getD 0) (weightAt w i) (K.weight i) := hw.near
  have hno : ∀ i, (some (weightAt wF i) : Option Float) = none → weightAt w i = 0 := fun _ h => by cases h
  have P := analysis_sound _ _ _ hin hno posEx h1
  have M := analysis_sound _ _ _ hin hno negEx h2
  have eP : posEx.run (fun i => some (weightAt wF i)) = Scoring.positiveSum wF := rfl
  have iP : posEx.ideal (weightAt w) = Scoring.positiveSum w := rfl
  rw [eP, iP] at P
  have M4 := neg_fit (fits_small h3).2.2 M
  have M5 := neg_fit (fits_small h4).2.2 (add_fit (o := addBd _ _) (by
    have := fits_small h4
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨Rat.le_refl, Rat.le_refl⟩, this.2.2⟩) M (hw.near 26))
  have n4 : Approx (Scoring.multNegativeSum wF) (Scoring.multNegativeSum w) (negEx.bd K.weight) := M4
  have n5 : Approx (Scoring.negativeSum wF) (Scoring.negativeSum w) (addBd (negEx.bd K.weight) (K.weight 26)) := M5
  unfold Scoring.offsetNegativeSum Scoring.offsetTotalSum
  rw [hw.mode]
  cases w.multiplicative
  · exact ⟨fit h4 n5, add_fit h5 P n5⟩
  · exact ⟨fit h3 n4, add_fit h7 (add_fit h6 P (hw.near 32)) n4⟩
end

section
variable {K : Caps} {N : Norm} {wF : Weights Float} {w : Weights Rat} {cF : Cand Float} {c : Cand Rat}

/-! ## 5. The offset and its inverse

Below 0.001 the offset divides by a large total, so errors there are far smaller. A `Band` keeps
a separate bound for each side. One shared bound would be multiplied back up by the inverse. -/

def small (b : Bd) : Bool := fits b b

structure Band where
  low : Bd
  high : Bd

def Band.at (B : Band) (q : Rat) : Bd := if q < 1 / 1000 then B.low else B.high

/-- Close to the ideal score, and on the same side of 0.001. -/
def Scored (B : Band) (s : Float) (q : Rat) : Prop :=
  Approx s q (B.at q) ∧ (s < Scoring.negOffset ↔ q < 1 / 1000)

def cN : Bd := ⟨1 / 1000, two (-62)⟩

theorem offset_const : Approx (Scoring.negOffset : Float) (1 / 1000) cN := by unfold Approx; decide +kernel
theorem offset_const_rat : (Scoring.negOffset : Rat) = 1 / 1000 := by decide +kernel

theorem div_bridge (m : Nat) (h : m < 2 ^ 53) (x : Float) (hx : x.isFinite = true) (v : val x ≠ 0)
    (s : ab ((m : Rat) / val x) < two 1023) :
    Rounds ((m : Rat) / val x) (val (m.toUInt64.toFloat / x)) := by
  have o := ofNat_exact h
  have hn : (UInt64.ofNat m) = m.toUInt64 := rfl
  rw [hn] at o
  have := (div_rounds o.1 hx v (by rw [o.2]; exact s)).2
  rwa [o.2] at this

/-- No float lies between 1/1000 and the float written `0.001`, so an exact input is always on the
right side of the threshold. -/
theorem threshold_exact {s : Float} (h : s.isFinite = true) : s < Scoring.negOffset ↔ val s < 1 / 1000 := by
  have r : Rounds (1 / 1000) (val Scoring.negOffset) := by
    have b : (Float.ofBits 0x408F400000000000).isFinite = true ∧ val (Float.ofBits 0x408F400000000000) = 1000 := by
      decide +kernel
    have := div_bridge 1 (by decide +kernel) _ b.1 (by rw [b.2]; decide +kernel) (by rw [b.2]; decide +kernel)
    rw [b.2] at this; exact this
  have c : (1 / 1000 : Rat) < val Scoring.negOffset := by decide +kernel
  rw [lt_exact h offset_const.1]
  have := r.near _ (val_rep h)
  generalize val (Scoring.negOffset : Float) = t at *
  unfold ab at this; constructor <;> intro _ <;> grind

def Norm.offsetOk (N : Norm) (I : Bd) (B : Band) : Bool :=
  let x := addBd I N.neg
  let y := divBd x N.tot N.lo
  small x && small y && fits (mulBd y cN) B.low && fits (addBd I cN) B.high &&
    decide (B.low.err + cN.err < 1 / 1000 * (N.pos * (1 / N.tot.mag)))

theorem total_nonzero (hs : Approx (Scoring.offsetTotalSum wF) (Scoring.offsetTotalSum w) N.tot)
    (hn : Normal N w) (lo : N.tot.err < N.lo) :
    Arith.beq (Scoring.offsetTotalSum wF) Scoring.zero = false ∧
      Arith.beq (Scoring.offsetTotalSum w) Scoring.zero = false := by
  have e := (bd_nonneg hs).1
  have t := hn.total
  have h := hs.2.1
  constructor
  · rw [beq_zero hs.1]; apply decide_eq_false
    intro z; rw [z] at h; unfold ab at h; grind
  · rw [zero_rat, Scoring.rat_beq]; apply decide_eq_false; grind

theorem norm_lo (h : N.ok K = true) : N.tot.err < N.lo := by
  simp only [Norm.ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

theorem below_threshold {a n t p T : Rat} (ha : a < 0) (ht : 0 < t) (hp0 : 0 ≤ p) (hp : p ≤ t - n) (hT : t ≤ T) :
    (a + n) / t * (1 / 1000) + 1 / 1000 * (p * (1 / T)) ≤ 1 / 1000 := by
  have pt : 0 < t⁻¹ := Rat.inv_pos.2 ht
  have c1 : t * t⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have inv : 1 / T ≤ 1 / t := by
    have := ab_inv_le ht (by unfold ab; grind : t ≤ ab T)
    unfold ab at this
    split at this
    · exact this
    · have : 0 < T⁻¹ := Rat.inv_pos.2 (by grind)
      simp only [Rat.div_def, Rat.one_mul] at *; grind
  have m := Rat.mul_le_mul_of_nonneg_left inv hp0
  have m2 := Rat.mul_le_mul_of_nonneg_right (show a + n ≤ t - p by grind) (Rat.le_of_lt pt)
  simp only [Rat.div_def, Rat.one_mul] at *
  grind

theorem offset_near {I : Bd} {B : Band} {x : Float} {a : Rat} (hN : N.ok K = true) (h : N.offsetOk I B = true)
    (hw : WeightsNear K wF w) (hn : Normal N w) (hx : Approx x a I) (side : x < 0 ↔ a < 0) :
    Scored B (Scoring.offsetScore x wF) (Scoring.offsetScore a w) := by
  obtain ⟨s1, s2⟩ := sums_near hN hw
  have lo := norm_lo hN
  have p0 : 0 ≤ N.pos := by
    simp only [Norm.ok, Bool.and_eq_true, decide_eq_true_eq] at hN; exact hN.2
  obtain ⟨z1, z2⟩ := total_nonzero s2 hn lo
  simp only [Norm.offsetOk, small, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have t0 : 0 < Scoring.offsetTotalSum w := by have := (bd_nonneg s2).1; have := hn.total; grind
  have e1 : Scoring.offsetScore x wF = if x < 0 then
      (x + Scoring.offsetNegativeSum wF) / Scoring.offsetTotalSum wF * Scoring.negOffset
      else x + Scoring.negOffset := by
    unfold Scoring.offsetScore
    simp only [z1]
    change (if decide (x < Scoring.zero) = true then _ else _) = _
    rw [lit_zero]; simp only [decide_eq_true_eq]; rfl
  have e2 : Scoring.offsetScore a w = if a < 0 then
      (a + Scoring.offsetNegativeSum w) / Scoring.offsetTotalSum w * (1 / 1000) else a + 1 / 1000 := by
    unfold Scoring.offsetScore
    simp only [z2]
    simp only [zero_rat, offset_const_rat, Scoring.rat_lt, decide_eq_true_eq]
    rfl
  rw [e1, e2]
  by_cases ha : a < 0
  · rw [ite_eq_left ha, ite_eq_left (side.2 ha)]
    have hT : Scoring.offsetTotalSum w ≤ N.tot.mag := by have := s2.2.2; unfold ab at this; grind
    have g := below_threshold (n := Scoring.offsetNegativeSum w) ha t0 p0 hn.positive hT
    have y := mul_fit h3 (div_fit h2 lo (by have := hn.total; unfold ab; grind) (add_fit h1 hx s1) s2) offset_const
    have q1 : (a + Scoring.offsetNegativeSum w) / Scoring.offsetTotalSum w * (1 / 1000) < 1 / 1000 := by
      have := (bd_nonneg y).1; have := two_pos (-62); simp only [cN] at h5; grind
    refine ⟨by unfold Band.at; rw [ite_eq_left q1]; exact y, ?_⟩
    rw [lt_near y offset_const]
    unfold ab; grind
  · have hx0 : ¬ x < 0 := fun h => ha (side.1 h)
    rw [ite_eq_right ha, ite_eq_right hx0]
    have y := add_fit h4 hx offset_const
    have q1 : ¬ a + 1 / 1000 < 1 / 1000 := by grind
    refine ⟨by unfold Band.at; rw [ite_eq_right q1]; exact y, ?_⟩
    have v0 : (0 : Float).isFinite = true ∧ val 0 = 0 := by decide +kernel
    rw [lt_exact hx.1 v0.1, v0.2] at hx0
    rw [lt_exact y.1 offset_const.1]
    have sm := fits_small h4
    have hd : ab (val x + val (Scoring.negOffset : Float) - (a + 1 / 1000)) ≤ I.err + cN.err := by
      have := hx.2.1; have h2 := offset_const.2.1
      generalize val (Scoring.negOffset : Float) = t at *
      generalize cN.err = e at *
      unfold ab at *; grind
    have hm : ab (a + 1 / 1000) ≤ I.mag + cN.mag := by
      have := hx.2.2; have := offset_const.2.2; unfold ab at *; grind
    have r := (add_rounds hx.1 offset_const.1 (round_small hd hm sm.2.2)).2
    have r0 := rounds_self (val_rep offset_const.1)
    constructor
    · intro hh
      exfalso
      by_cases e : val x = 0
      · rw [e, Rat.zero_add] at r
        rw [rounds_exact r (val_rep offset_const.1)] at hh; grind
      · have := rounds_mono r0 r (by grind); grind
    · intro hh; exact absurd hh q1

def Norm.inverseOk (N : Norm) (B : Band) (U : Bd) : Bool :=
  let y := divBd B.low cN (1 / 1000)
  let z := mulBd y N.tot
  small y && small z && fits (addBd z N.neg) U && fits (addBd B.high cN) U

theorem unoffset_near {B : Band} {U : Bd} {s : Float} {q : Rat} (hN : N.ok K = true) (h : N.inverseOk B U = true)
    (hw : WeightsNear K wF w) (hn : Normal N w) (hs : Scored B s q) :
    Approx (Scoring.unoffsetScore s wF) (Scoring.unoffsetScore q w) U := by
  obtain ⟨s1, s2⟩ := sums_near hN hw
  have lo := norm_lo hN
  obtain ⟨z1, z2⟩ := total_nonzero s2 hn lo
  simp only [Norm.inverseOk, small, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : Scoring.unoffsetScore s wF = if s < Scoring.negOffset then
      s / Scoring.negOffset * Scoring.offsetTotalSum wF - Scoring.offsetNegativeSum wF
      else s - Scoring.negOffset := by
    unfold Scoring.unoffsetScore
    simp only [z1]
    change (if decide (s < Scoring.negOffset) = true then _ else _) = _
    simp only [decide_eq_true_eq]; rfl
  have e2 : Scoring.unoffsetScore q w = if q < 1 / 1000 then
      q / (1 / 1000) * Scoring.offsetTotalSum w - Scoring.offsetNegativeSum w else q - 1 / 1000 := by
    unfold Scoring.unoffsetScore
    simp only [z2, offset_const_rat, Scoring.rat_lt, decide_eq_true_eq]
    rfl
  rw [e1, e2]
  obtain ⟨a1, a2⟩ := hs
  unfold Band.at at a1
  by_cases c : q < 1 / 1000
  · rw [ite_eq_left c] at a1
    rw [ite_eq_left c, ite_eq_left (a2.2 c)]
    exact sub_fit h3 (mul_fit h2 (div_fit h1 (by decide +kernel) (by decide +kernel) a1 offset_const) s2) s1
  · rw [ite_eq_right c] at a1
    rw [ite_eq_right c, ite_eq_right (fun h => c (a2.1 h))]
    exact sub_fit h4 a1 offset_const

/-! ## 6. The head score: additive, multiplicative or cached -/

/-- Bounds used only by the multiplicative mode. -/
structure MultCaps where
  powOffset : Bd
  skipIn : Bd
  skip : Bd
  dwell : Bd
  time : Bd
  partialProduct : Bd
  /-- Least base passed to `powf`. -/
  base : Rat

/-- Bounds from the inputs to the head score. `head` covers whatever enters the first offset. -/
structure HeadCaps where
  caps : Caps
  norm : Norm
  engage : Bd
  mult : MultCaps
  head : Bd
  band : Band

def cPower : Bd := ⟨1 / 100, two (-59)⟩
def cBase : Bd := ⟨1 / 1000000, two (-72)⟩

def HeadCaps.additiveOk (H : HeadCaps) : Bool :=
  rawEx.ok H.caps.slot && fits (rawEx.bd H.caps.slot) H.head

def HeadCaps.multiplicativeOk (H : HeadCaps) : Bool :=
  let S := H.caps.slot
  engageEx.ok S && small (engageEx.bd S) && fits (addBd (engageEx.bd S) (H.caps.weight 32)) H.engage &&
  fits H.engage H.head &&
  fits (H.caps.weight 36) H.mult.powOffset && fits cPower H.mult.powOffset &&
  fits (addBd (H.caps.input 26) H.mult.powOffset) H.mult.skipIn && fits cBase H.mult.skipIn &&
  fits ⟨1, 0⟩ H.mult.skip && fits (mulBd (H.caps.input 16) (H.caps.weight 16)) H.mult.dwell &&
  fits (addBd ⟨1, 0⟩ H.mult.dwell) H.mult.time && fits (mulBd H.mult.skip H.engage) H.mult.partialProduct &&
  fits (mulBd H.mult.partialProduct H.mult.time) H.head

/-- Only the mode in use has to be bounded. -/
def HeadCaps.ok (H : HeadCaps) : Bool :=
  H.caps.inputsOk && H.norm.ok H.caps && H.norm.offsetOk H.head H.band &&
  decide (0 ≤ H.band.low.err) && decide (0 ≤ H.band.high.err) && decide (1 / 1000 ≤ H.band.low.mag) &&
  (H.norm.mult || H.additiveOk) && (!H.norm.mult || H.multiplicativeOk)

/-- Each present not-dwelled prediction gives a base of at least `H.mult.base`. -/
def BaseOk (H : HeadCaps) (w : Weights Rat) (c : Cand Rat) : Prop :=
  ∀ p ∈ c.phoenix_scores.not_dwelled_score,
    H.mult.base ≤ p + Scoring.rmax w.not_dwelled_power_offset Scoring.minPowerOffset

/-- The accuracy assumed of `powf` in `skip_score`. The error includes the effect of a rounded base. -/
def SkipPow (H : HeadCaps) (mF : Libm Float) (m : Libm Rat) (wF : Weights Float) (w : Weights Rat) : Prop :=
  w.multiplicative = true → w.not_dwelled_power_exponent ≠ 0 → ∀ x a, Approx x a H.mult.skipIn → H.mult.base ≤ a →
    Approx (mF.pow x wF.not_dwelled_power_exponent) (m.pow a w.not_dwelled_power_exponent) H.mult.skip

variable {H : HeadCaps} {mF : Libm Float} {m : Libm Rat}

theorem skip_near (hH : H.multiplicativeOk = true) (hw : WeightsNear H.caps wF w) (hc : CandNear H.caps cF c)
    (hp : SkipPow H mF m wF w) (hm : w.multiplicative = true) (hb : BaseOk H w c) :
    Approx (Scoring.skipScore mF wF cF) (Scoring.skipScore m w c) H.mult.skip := by
  simp only [HeadCaps.multiplicativeOk, Bool.and_eq_true] at hH
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, _⟩, _⟩, _⟩, _⟩ := hH
  have hs := hc.scores 26 (by decide)
  change OptNear _ cF.phoenix_scores.not_dwelled_score c.phoenix_scores.not_dwelled_score at hs
  unfold Scoring.skipScore
  match cF.phoenix_scores.not_dwelled_score, ho : c.phoenix_scores.not_dwelled_score, hs with
  | none, none, _ => exact one_near k5
  | some f, some q, hs =>
    have hf : (Arith.fin f : Bool) = true := hs.1
    simp only [hf, Scoring.rat_fin, Bool.not_true, Bool.false_or, beq_zero hw.exponent.1, hw.exponent.2,
      zero_rat, Scoring.rat_beq]
    by_cases e : w.not_dwelled_power_exponent = 0
    · simp only [e, decide_true, ite_true]; exact one_near k5
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]
      have c1 : Approx (Scoring.minPowerOffset : Float) (Scoring.minPowerOffset : Rat) cPower := by
        unfold Approx; decide +kernel
      have c2 : Approx (Scoring.minSkipBase : Float) (Scoring.minSkipBase : Rat) cBase := by
        unfold Approx; decide +kernel
      refine hp hm e _ _ (rmax_approx (add_fit k3 hs (rmax_approx (fit k1 (hw.near 36)) (fit k2 c1))) (fit k4 c2)) ?_
      have hb := hb q ho
      rw [Scoring.rmax_rat]
      change H.mult.base ≤ if q + _ < _ then _ else q + _
      split <;> grind

/-- The ideal head value stays clear of the jump at zero. Cached additive scores need nothing. -/
def Clear (H : HeadCaps) (m : Libm Rat) (w : Weights Rat) (c : Cand Rat) : Prop :=
  if w.multiplicative then
    let e := Scoring.engageSum w c + w.engage_bias
    BaseOk H w c ∧ H.engage.err < ab e ∧ (0 ≤ e → H.head.err < Scoring.skipScore m w c * e * Scoring.timeFactor w c)
  else c.weighted_score = none → H.head.err < ab (Scoring.weightedScore w c)

/-- Cached scores must lie in the range that the bounds cover. -/
def CacheRange (B : Band) (c : Cand Rat) : Prop :=
  ∀ s ∈ c.weighted_score, -B.low.mag ≤ s ∧ s ≤ B.high.mag

theorem side_of {x : Float} {a : Rat} {b : Bd} (h : Approx x a b) (gap : b.err < ab a) : x < 0 ↔ a < 0 := by
  have z : (0 : Float).isFinite = true ∧ val 0 = 0 := by decide +kernel
  rw [lt_exact h.1 z.1, z.2]
  have := h.2.1; unfold ab at *; constructor <;> intro _ <;> grind

theorem lt_ab {b x : Rat} (h : 0 ≤ b) (g : b < x) : b < ab x := by unfold ab; grind

theorem fuse_near (hH : H.ok = true) (hw : WeightsNear H.caps wF w) (hn : Normal H.norm w)
    (hc : CandNear H.caps cF c) (hp : SkipPow H mF m wF w) (fresh : w.multiplicative = true ∨ c.weighted_score = none)
    (clear : Clear H m w c) : Scored H.band (Scoring.fuseHeads mF wF cF) (Scoring.fuseHeads m w c) := by
  simp only [HeadCaps.ok, Bool.and_eq_true] at hH
  obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g18⟩, _⟩, _⟩, _⟩, ha⟩, hb⟩ := hH
  rw [← hn.mode] at ha hb
  unfold Scoring.fuseHeads
  rw [hw.mode]
  unfold Clear at clear
  cases hm : w.multiplicative
  · simp only [hm, Bool.false_eq_true, ite_false] at clear ⊢
    rw [hm] at ha
    simp only [Bool.false_or, HeadCaps.additiveOk, Bool.and_eq_true] at ha
    obtain ⟨g3, g4⟩ := ha
    have r := raw_near g1 (by rw [Bool.and_eq_true]; exact ⟨g3, g4⟩) hw hc
    refine offset_near g2 g18 hw hn r (side_of r (clear (fresh.resolve_left (by rw [hm]; decide))))
  · simp only [hm, ite_true] at clear ⊢
    rw [hm] at hb
    simp only [Bool.not_true, Bool.false_or] at hb
    have hH0 := hb
    simp only [HeadCaps.multiplicativeOk, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g5, g6⟩, g7⟩, g8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, g14⟩, g15⟩, g16⟩, g17⟩ := hb
    have e0 := engage_near (o := engageEx.bd H.caps.slot) g1 (by rw [Bool.and_eq_true]; exact ⟨g5, g6⟩) hw hc
    have e := add_fit g7 e0 (hw.near 32)
    have eF : Scoring.engageSum wF cF + weightAt wF 32 = Scoring.engageSum wF cF ⊞ wF.engage_bias := rfl
    have eR : Scoring.engageSum w c + weightAt w 32 = Scoring.engageSum w c + w.engage_bias := rfl
    rw [eF, eR] at e
    have side := side_of e clear.2.1
    unfold Scoring.multiplicativeScore
    have l1 : (Arith.lt (Scoring.engageSum wF cF ⊞ wF.engage_bias) Scoring.zero : Bool) =
        decide (Scoring.engageSum wF cF ⊞ wF.engage_bias < 0) := by rw [lit_zero]; rfl
    simp only [l1, zero_rat, Scoring.rat_lt, Scoring.rat_add, decide_eq_true_eq, side]
    by_cases neg : Scoring.engageSum w c + w.engage_bias < 0
    · rw [ite_eq_left neg, ite_eq_left neg]
      exact offset_near g2 g18 hw hn (fit g8 e) side
    · rw [ite_eq_right neg, ite_eq_right neg]
      have sk := skip_near hH0 hw hc hp hm clear.1
      have d : Approx (Scoring.apply cF.phoenix_scores.dwell_time wF.cont_dwell_time)
          (Scoring.apply c.phoenix_scores.dwell_time w.cont_dwell_time) H.mult.dwell := by
        rw [run_apply, ideal_apply]; exact mul_fit g14 (hc.scores 16 (by decide)).getD (hw.near 16)
      have t : Approx (Scoring.timeFactor wF cF) (Scoring.timeFactor w c) H.mult.time :=
        add_fit g15 (one_near (b := ⟨1, 0⟩) (by decide +kernel)) (rmax_approx d (zero_near (bd_nonneg d)))
      have y := mul_fit g17 (mul_fit g16 sk e) t
      exact offset_near g2 g18 hw hn y (side_of y (lt_ab (bd_nonneg y).1 (clear.2.2 (Rat.not_lt.1 neg))))

theorem base_near (hH : H.ok = true) (hw : WeightsNear H.caps wF w) (hn : Normal H.norm w)
    (hc : CandNear H.caps cF c) (hp : SkipPow H mF m wF w) (hr : CacheRange H.band c)
    (clear : Clear H m w c) : Scored H.band (Scoring.baseWeighted mF wF cF) (Scoring.baseWeighted m w c) := by
  unfold Scoring.baseWeighted
  have hs := hc.cached
  cases hF : cF.weighted_score with
  | none =>
    rw [hF] at hs; rw [hs.1]
    exact fuse_near hH hw hn hc hp (.inr hs.1) clear
  | some s =>
    rw [hF] at hs; rw [hs.1]
    dsimp only [Option.map]
    rw [hw.mode]
    cases hm : w.multiplicative
    · have f := hs.2 s rfl
      have r := hr (val s) (by rw [hs.1]; rfl)
      simp only [Bool.not_false, ite_true]
      simp only [HeadCaps.ok, Bool.and_eq_true, decide_eq_true_eq] at hH
      refine ⟨⟨f, ?_, ?_⟩, threshold_exact f⟩
      · rw [show val s - val s = 0 by grind, show ab 0 = 0 by decide +kernel]
        unfold Band.at; split
        · exact hH.1.1.1.1.2
        · exact hH.1.1.1.2
      · have := hH.1.1.2; unfold Band.at ab; split <;> grind
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact fuse_near hH hw hn hc hp (.inl hm) clear
end

section
/-! ## 7. Orders on a pool -/

/-- Entry by entry, with equal lengths. -/
def Pairs {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → R x y

/-- Each pair of entries is exactly tied in both lists, or strictly ordered the same way in both. -/
def SameOrder (xs : List Float) (ys : List Rat) : Prop :=
  ∀ (i j : Nat) x x' y y', xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
    (x = x' ∧ y = y') ∨ (val x < val x' ∧ y < y') ∨ (val x' < val x ∧ y' < y)

/-- Ideal scores in different positions differ by more than `e`. -/
def Apart (e : Rat) (ys : List Rat) : Prop :=
  ∀ (i j : Nat) (y y' : Rat), i ≠ j → ys[i]? = some y → ys[j]? = some y' → e < ab (y - y')

/-- Positions in descending score order, as the stable sorts in the source place them. -/
def ranking {α : Type} [Arith α] (scores : List α) : List Nat := (Scoring.descOrder scores).map (·.2)

variable {xs : List Float} {ys : List Rat}

theorem same_order {e : Rat} (h : Pairs (fun x y => x.isFinite = true ∧ ab (val x - y) ≤ e) xs ys)
    (a : Apart (2 * e) ys) : SameOrder xs ys := by
  intro i j x x' y y' hi hj ki kj
  by_cases c : i = j
  · subst c; rw [hi] at hj; rw [ki] at kj; cases hj; cases kj; exact .inl ⟨rfl, rfl⟩
  · have h1 := (h.2 i x y hi ki).2
    have h2 := (h.2 j x' y' hj kj).2
    have h3 := a i j y y' c ki kj
    unfold ab at *
    by_cases l : y < y'
    · exact .inr (.inl ⟨by grind, l⟩)
    · exact .inr (.inr ⟨by grind, by grind⟩)

theorem zipIdx_range {α : Type} (l : List α) (z : α) :
    l.zipIdx = (List.range l.length).map fun i => (l.getD i z, i) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_zipIdx, List.getElem?_map, Nat.zero_add]
  by_cases h : i < l.length
  · simp [h, List.getD]
  · simp [Nat.not_lt.1 h]

theorem getD_of {α : Type} {l : List α} {i : Nat} (z : α) (h : i < l.length) : l[i]? = some (l.getD i z) := by
  simp [h, List.getD]

theorem ranking_index {α : Type} [Arith α] (l : List α) :
    ranking l = (List.range l.length).mergeSort
      (fun i j => !Arith.lt (l.getD i Scoring.zero) (l.getD j Scoring.zero)) := by
  unfold ranking Scoring.descOrder
  rw [zipIdx_range l Scoring.zero,
    ← List.map_mergeSort (r := fun i j => !Arith.lt (l.getD i Scoring.zero) (l.getD j Scoring.zero))
      (f := fun i => (l.getD i Scoring.zero, i)) (fun _ _ _ _ => rfl), List.map_map]
  exact List.map_id _

theorem sort_congr {α : Type} (l : List α) (r s : α → α → Bool) (h : ∀ a ∈ l, ∀ b ∈ l, r a b = s a b) :
    l.mergeSort r = l.mergeSort s := by
  have := List.map_mergeSort (f := id) (l := l) (r := r) (s := s) h
  simpa using this

/-- The machine ranks a pool exactly as the ideal scores do. -/
theorem ranking_eq (hl : xs.length = ys.length) (fin : ∀ x ∈ xs, x.isFinite = true) (h : SameOrder xs ys) :
    ranking xs = ranking ys := by
  rw [ranking_index, ranking_index, hl]
  apply sort_congr
  intro i hi j hj
  have hi := List.mem_range.1 hi
  have hj := List.mem_range.1 hj
  have a := getD_of (Scoring.zero : Float) (hl ▸ hi : i < xs.length)
  have b := getD_of (Scoring.zero : Float) (hl ▸ hj : j < xs.length)
  have t := h i j _ _ _ _ a b (getD_of Scoring.zero hi) (getD_of Scoring.zero hj)
  have f1 := fin _ (List.mem_of_getElem? a)
  have f2 := fin _ (List.mem_of_getElem? b)
  generalize xs.getD i Scoring.zero = x at *
  generalize xs.getD j Scoring.zero = x' at *
  change (!decide (x < x')) = !decide (_ < _)
  congr 1
  rw [decide_eq_decide, lt_exact f1 f2]
  rcases t with ⟨rfl, t⟩ | t | t
  · rw [t]; constructor <;> intro _ <;> grind
  · exact ⟨fun _ => t.2, fun _ => t.1⟩
  · constructor <;> intro _ <;> grind

theorem count_congr' {α β : Type} [Arith α] [Arith β] (authors : List Nat) (l₁ : List (α × Nat)) (l₂ : List (β × Nat))
    (h : l₁.map (·.2) = l₂.map (·.2)) (p : List Nat) :
    Scoring.countAuthors authors p l₁ = Scoring.countAuthors authors p l₂ := by
  induction l₁ generalizing l₂ p with
  | nil => cases l₂ with
    | nil => rfl
    | cons _ _ => cases h
  | cons a l₁ ih => cases l₂ with
    | nil => cases h
    | cons b l₂ =>
      simp only [List.map, List.cons.injEq] at h
      simp only [Scoring.countAuthors, h.1, ih l₂ h.2]

/-- Equal rankings give equal author counts. -/
theorem counts_eq (authors : List Nat) (h : ranking xs = ranking ys) :
    Scoring.authorPoolCounts authors xs = Scoring.authorPoolCounts authors ys := by
  unfold Scoring.authorPoolCounts; rw [count_congr' authors _ _ h]

theorem count_bound {α : Type} [Arith α] (authors p : List Nat) (l : List (α × Nat)) :
    ∀ e ∈ Scoring.countAuthors authors p l, e.2 ≤ p.length + l.length := by
  induction l generalizing p with
  | nil => intro e h; cases h
  | cons a l ih =>
    intro e h
    simp only [Scoring.countAuthors, List.mem_cons] at h
    rcases h with rfl | h
    · have := List.count_le_length (a := authors[a.2]?.getD 0) (l := p); simp only [List.length_cons]; omega
    · have := ih _ e h; simp only [List.length_cons] at this ⊢; omega

theorem pool_count_bound {α : Type} [Arith α] (authors : List Nat) (l : List α) :
    ∀ k ∈ Scoring.authorPoolCounts authors l, k ≤ l.length := by
  intro k h
  unfold Scoring.authorPoolCounts at h
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
  cases e : (Scoring.countAuthors authors [] (Scoring.descOrder l)).lookup i with
  | none => exact Nat.zero_le _
  | some k =>
    have : (i, k) ∈ Scoring.countAuthors authors [] (Scoring.descOrder l) := by
      obtain ⟨a, b, hab⟩ := List.lookup_eq_some_iff.1 e
      rw [hab.1]; simp
    have := count_bound _ _ _ _ this
    have hl : (Scoring.descOrder l).length = l.length := by
      unfold Scoring.descOrder; rw [List.length_mergeSort, List.length_zipIdx]
    simpa [hl] using this

/-! ### Cold start -/

theorem sortDesc_index {α : Type} [Arith α] (l : List α) :
    Scoring.sortDesc l = ((List.range l.length).mergeSort
      (fun i j => Arith.totalLe (l.getD j Scoring.zero) (l.getD i Scoring.zero))).map
        (fun i => l.getD i Scoring.zero) := by
  unfold Scoring.sortDesc
  rw [List.map_mergeSort (s := fun a b => Arith.totalLe b a) (fun _ _ _ _ => rfl)]
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases h : i < l.length
  · simp [h, List.getD]
  · simp [Nat.not_lt.1 h]

theorem firstLift_map {α : Type} [Arith α] (cs : List (Cand α)) :
    Scoring.firstLift cs = (cs.map (·.cold_start_lift_to_rank)).zipIdx.findSome? fun (l, i) => l.map fun r => (i, r) := by
  unfold Scoring.firstLift; rw [List.zipIdx_map, List.findSome?_map]; rfl

theorem rmax_float {x t : Float} (hx : x.isFinite = true) : Scoring.rmax x t = if x < t then t else x := by
  have ef : (Arith.beq x x : Bool) = true := by
    change (x == x) = true; rw [beq_exact hx hx]; simp
  unfold Scoring.rmax; rw [ef]
  change (if decide (x < t) = true then t else if true = true then x else t) = _
  simp

/-- A lift copies the same position's score in both calculations. -/
theorem cold_select {csF : List (Cand Float)} {cs : List (Cand Rat)} (hl : xs.length = ys.length)
    (fin : ∀ x ∈ xs, x.isFinite = true) (h : SameOrder xs ys)
    (lifts : Scoring.firstLift csF = Scoring.firstLift cs) :
    ∃ σ : Nat → Nat, ∀ j, (Scoring.coldStart csF xs)[j]? = xs[σ j]? ∧ (Scoring.coldStart cs ys)[j]? = ys[σ j]? := by
  unfold Scoring.coldStart
  rw [lifts]
  cases Scoring.firstLift cs with
  | none => exact ⟨id, fun _ => ⟨rfl, rfl⟩⟩
  | some p =>
    obtain ⟨i, rank⟩ := p
    dsimp only
    have key : (List.range xs.length).mergeSort
          (fun i j => Arith.totalLe (xs.getD j Scoring.zero) (xs.getD i Scoring.zero)) =
        (List.range ys.length).mergeSort
          (fun i j => Arith.totalLe (ys.getD j Scoring.zero) (ys.getD i Scoring.zero)) := by
      rw [hl]
      apply sort_congr
      intro i hi j hj
      have hi := List.mem_range.1 hi
      have hj := List.mem_range.1 hj
      have a := getD_of (Scoring.zero : Float) (hl ▸ hi : i < xs.length)
      have b := getD_of (Scoring.zero : Float) (hl ▸ hj : j < xs.length)
      have t := h i j _ _ _ _ a b (getD_of Scoring.zero hi) (getD_of Scoring.zero hj)
      have f1 := fin _ (List.mem_of_getElem? a)
      have f2 := fin _ (List.mem_of_getElem? b)
      generalize xs.getD i Scoring.zero = x at *
      generalize xs.getD j Scoring.zero = x' at *
      change decide (totalKey x' ≤ totalKey x) = decide (_ ≤ _)
      rw [decide_eq_decide]
      rcases t with ⟨rfl, t⟩ | t | t
      · rw [t]; exact ⟨fun _ => Rat.le_refl, fun _ => Int.le_refl _⟩
      · have := totalKey_lt f1 f2 t.1
        exact ⟨fun _ => by omega, fun _ => by grind⟩
      · have := totalKey_lt f2 f1 t.1
        exact ⟨fun _ => by grind, fun _ => by omega⟩
    rw [sortDesc_index, sortDesc_index, key, List.getElem?_map, List.getElem?_map]
    generalize hs : (List.range ys.length).mergeSort _ = S
    cases hk : S[rank]? with
    | none => exact ⟨id, fun _ => ⟨rfl, rfl⟩⟩
    | some k =>
      have hk2 : k < ys.length := by
        have := List.mem_of_getElem? hk
        rw [← hs, List.mem_mergeSort] at this; exact List.mem_range.1 this
      by_cases hi : i < ys.length
      · have a := getD_of (Scoring.zero : Float) (hl ▸ hi : i < xs.length)
        have b := getD_of (Scoring.zero : Float) (hl ▸ hk2 : k < xs.length)
        have a' := getD_of (Scoring.zero : Rat) hi
        have b' := getD_of (Scoring.zero : Rat) hk2
        have t := h i k _ _ _ _ a b a' b'
        have f1 := fin _ (List.mem_of_getElem? a)
        have f2 := fin _ (List.mem_of_getElem? b)
        simp only [Option.map_some, a, a']
        rw [rmax_float f1, Scoring.rmax_rat]
        have lt := lt_exact f1 f2
        refine ⟨fun j => if j = i then (if ys.getD i Scoring.zero < ys.getD k Scoring.zero then k else i) else j, fun j => ?_⟩
        by_cases c : j = i
        · subst c
          simp only [ite_true, List.getElem?_set_self (hl ▸ hi : j < xs.length), List.getElem?_set_self hi]
          generalize xs.getD j Scoring.zero = x at *
          generalize xs.getD k Scoring.zero = x' at *
          by_cases d : ys.getD j Scoring.zero < ys.getD k Scoring.zero
          · have : x < x' := lt.2 (by rcases t with t | t | t <;> grind)
            rw [ite_eq_left d, ite_eq_left d, ite_eq_left this]; exact ⟨b.symm, b'.symm⟩
          · have : ¬ x < x' := fun q => by
              have := lt.1 q
              rcases t with t | t | t
              · rw [t.1] at this; grind
              · exact d t.2
              · grind
            rw [ite_eq_right d, ite_eq_right d, ite_eq_right this]; exact ⟨a.symm, a'.symm⟩
        · simp only [c, ite_false]
          rw [List.getElem?_set_ne (Ne.symm c), List.getElem?_set_ne (Ne.symm c)]; exact ⟨rfl, rfl⟩
      · have n1 : ys[i]? = none := List.getElem?_eq_none (Nat.not_lt.1 hi)
        have n2 : xs[i]? = none := List.getElem?_eq_none (hl ▸ Nat.not_lt.1 hi)
        simp only [n1, n2, Option.map_some]; exact ⟨id, fun _ => ⟨rfl, rfl⟩⟩

/-- Lifting keeps every per-entry bound and the shared order. -/
theorem cold_near {csF : List (Cand Float)} {cs : List (Cand Rat)} {R : Float → Rat → Prop} (hR : Pairs R xs ys)
    (fin : ∀ x ∈ xs, x.isFinite = true) (h : SameOrder xs ys)
    (lifts : Scoring.firstLift csF = Scoring.firstLift cs) :
    Pairs R (Scoring.coldStart csF xs) (Scoring.coldStart cs ys) ∧
      SameOrder (Scoring.coldStart csF xs) (Scoring.coldStart cs ys) := by
  obtain ⟨σ, hσ⟩ := cold_select hR.1 fin h lifts
  refine ⟨⟨?_, fun i x y a b => ?_⟩, fun i j x x' y y' a b a' b' => ?_⟩
  · rw [Scoring.cold_start_length, Scoring.cold_start_length]; exact hR.1
  · rw [(hσ i).1] at a; rw [(hσ i).2] at b; exact hR.2 _ _ _ a b
  · rw [(hσ i).1] at a; rw [(hσ j).1] at b; rw [(hσ i).2] at a'; rw [(hσ j).2] at b'
    exact h _ _ _ _ _ _ a b a' b'
end

section
/-! ## 8. Certificates for a whole pool -/

/-- All bounds used by `valueScores`. A certificate is plain data. `Cert.ok` checks by evaluation that
the bounds are consistent, so new weights or input limits need a new certificate, not a new proof. -/
structure Cert where
  head : HeadCaps
  /-- Multipliers come before the offset. -/
  pre : Bool
  /-- Class factors may be present. -/
  classes : Bool
  /-- Largest author exploration bonus. -/
  bonus : Rat
  inverse : Bd
  net : Bd
  band : Band
  oon : Bd
  factor : Bd
  pow : Bd
  diversity : Bd
  joined : Bd
  scaled : Bd
  preBand : Band
  out : Bd

/-- Conditions after the offset, on the usual path. -/
def Cert.postOk (C : Cert) : Bool :=
  let x := mulBd C.joined C.diversity
  small x && fits (mulBd x C.oon) C.out

/-- Extra conditions when class factors split the score. -/
def Cert.classOk (C : Cert) : Bool :=
  let K := C.head.caps
  let J := C.joined
  let d := mulBd (K.input 16) (K.weight 16)
  let gap := addBd J J
  let part := mulBd C.factor gap
  let both := addBd part part
  let level := mulBd C.oon both
  fits d J && small gap && small part && fits (mulBd C.factor J) part && small both && small level &&
  fits (mulBd level C.diversity) C.out

def Cert.preOk (C : Cert) : Bool :=
  let m := mulBd C.diversity C.oon
  let p := mulBd m C.net
  small m && fits p C.scaled && fits C.net C.scaled &&
  decide (C.net.err * (2 + m.mag) + p.err ≤ C.scaled.err) && C.head.norm.offsetOk C.scaled C.preBand &&
  fits C.preBand.low C.out && fits C.preBand.high C.out

def Cert.netOk (C : Cert) : Bool :=
  C.head.norm.inverseOk C.head.band C.inverse && fits (addBd C.inverse ⟨C.bonus, 0⟩) C.net

/-- The bounds are consistent. Bonus, class-factor and pre-offset bounds are checked only when used. -/
def Cert.ok (C : Cert) : Bool :=
  let floor := C.head.caps.weight 35
  let rest := addBd ⟨1, 0⟩ floor
  C.head.ok && fits C.head.band.low C.band.low && fits C.head.band.high C.band.high &&
  fits C.band.low C.joined && fits C.band.high C.joined &&
  small rest && small (mulBd rest C.pow) && fits (addBd (mulBd rest C.pow) floor) C.diversity &&
  fits ⟨1, 0⟩ C.diversity && fits ⟨1, 0⟩ C.oon &&
  (!C.pre && decide (C.bonus = 0) || C.netOk) && (C.pre || decide (C.bonus = 0) || C.head.norm.offsetOk C.net C.band) &&
  (C.pre || C.postOk) && (!C.classes || C.classOk) && (!C.pre || C.preOk)

structure CtxNear (C : Cert) (xF : Ctx Float) (x : Ctx Rat) : Prop where
  oon : Approx xF.effective_oon_weight x.effective_oon_weight C.oon
  outside : match xF.oon_factors, x.oon_factors with
    | none, none => True
    | some f, some g => C.classes = true ∧ Approx f.engagement g.engagement C.factor ∧ Approx f.dwell_time g.dwell_time C.factor
    | _, _ => False
  inside : match xF.in_network_factors, x.in_network_factors with
    | none, none => True
    | some f, some g => C.classes = true ∧ Approx f.engagement g.engagement C.factor ∧ Approx f.dwell_time g.dwell_time C.factor
    | _, _ => False

/-- The accuracy assumed of `powf` in the author factor, for every count up to `n`. -/
def DecayPow (C : Cert) (mF : Libm Float) (m : Libm Rat) (wF : Weights Float) (w : Weights Rat) (n : Nat) : Prop :=
  ∀ k ≤ n, Approx (mF.pow wF.author_diversity_decay (Arith.ofInt k)) (m.pow w.author_diversity_decay (Arith.ofInt k)) C.pow

variable {C : Cert} {wF : Weights Float} {w : Weights Rat} {cF : Cand Float} {c : Cand Rat}
  {mF : Libm Float} {m : Libm Rat} {xF : Ctx Float} {x : Ctx Rat}

/-- The certificate's conjuncts by name. Taking the check apart once keeps later proofs small. -/
structure Cert.Valid (C : Cert) : Prop where
  head : C.head.ok = true
  norm : C.head.norm.ok C.head.caps = true
  low : fits C.head.band.low C.band.low = true
  high : fits C.head.band.high C.band.high = true
  join_low : fits C.band.low C.joined = true
  join_high : fits C.band.high C.joined = true
  rest : fits (addBd ⟨1, 0⟩ (C.head.caps.weight 35)) (addBd ⟨1, 0⟩ (C.head.caps.weight 35)) = true
  decay : fits (mulBd (addBd ⟨1, 0⟩ (C.head.caps.weight 35)) C.pow)
    (mulBd (addBd ⟨1, 0⟩ (C.head.caps.weight 35)) C.pow) = true
  diversity : fits (addBd (mulBd (addBd ⟨1, 0⟩ (C.head.caps.weight 35)) C.pow) (C.head.caps.weight 35)) C.diversity = true
  one_diversity : fits ⟨1, 0⟩ C.diversity = true
  one_oon : fits ⟨1, 0⟩ C.oon = true
  net : (C.pre = false ∧ C.bonus = 0) ∨ C.netOk = true
  offset : (C.pre = true ∨ C.bonus = 0) ∨ C.head.norm.offsetOk C.net C.band = true
  post : C.pre = true ∨ C.postOk = true
  classes : C.classes = false ∨ C.classOk = true
  before : C.pre = false ∨ C.preOk = true

theorem HeadCaps.normOk {H : HeadCaps} (h : H.ok = true) : H.norm.ok H.caps = true := by
  simp only [HeadCaps.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, k⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact k

theorem Cert.valid (h : C.ok = true) : C.Valid := by
  simp only [Cert.ok, small, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  exact ⟨h1, HeadCaps.normOk h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem scored_join {B : Band} {s : Float} {q : Rat} {o : Bd} (h1 : fits B.low o = true) (h2 : fits B.high o = true)
    (h : Scored B s q) : Approx s q o := by
  have := h.1; unfold Band.at at this
  split at this
  · exact fit h1 this
  · exact fit h2 this

theorem scored_widen {B B' : Band} {s : Float} {q : Rat} (h1 : fits B.low B'.low = true) (h2 : fits B.high B'.high = true)
    (h : Scored B s q) : Scored B' s q := by
  refine ⟨?_, h.2⟩
  have := h.1; unfold Band.at at *
  by_cases c : q < 1 / 1000
  · rw [ite_eq_left c] at *; exact fit h1 this
  · rw [ite_eq_right c] at *; exact fit h2 this

theorem net_near {B : Band} {U o : Bd} {b : Rat} {s : Float} {q : Rat} {N : Norm} {K : Caps}
    (hN : N.ok K = true) (h1 : N.inverseOk B U = true) (h2 : fits (addBd U ⟨b, 0⟩) o = true)
    (hw : WeightsNear K wF w) (hn : Normal N w) (hc : CandNear K cF c) (hb : ab c.author_exploration_bonus ≤ b)
    (hs : Scored B s q) :
    Approx (Scoring.unoffsetScore s wF + cF.author_exploration_bonus)
      (Scoring.unoffsetScore q w + c.author_exploration_bonus) o := by
  refine add_fit h2 (unoffset_near hN h1 hw hn hs) ?_
  rw [hc.bonus] at hb ⊢; exact exact_in hc.bonus_finite hb

/-- Adding the author bonus. A zero bonus returns the score untouched. -/
theorem bonus_near (hC : C.ok = true) (hw : WeightsNear C.head.caps wF w) (hn : Normal C.head.norm w)
    (hc : CandNear C.head.caps cF c) (hb : ab c.author_exploration_bonus ≤ C.bonus) (hp : C.pre = false) {s : Float} {q : Rat}
    (hs : Scored C.head.band s q)
    (clear : c.author_exploration_bonus ≠ 0 → C.net.err < ab (Scoring.unoffsetScore q w + c.author_exploration_bonus)) :
    Scored C.band (Scoring.addBonus s cF.author_exploration_bonus wF) (Scoring.addBonus q c.author_exploration_bonus w) := by
  have V := C.valid hC
  unfold Scoring.addBonus
  rw [beq_zero hc.bonus_finite, zero_rat, Scoring.rat_beq, ← hc.bonus]
  by_cases z : c.author_exploration_bonus = 0
  · simp only [z, decide_true, ite_true]; exact scored_widen V.low V.high hs
  · simp only [z, decide_false, Bool.false_eq_true, ite_false]
    have b0 : C.bonus ≠ 0 := by intro e; rw [e] at hb; unfold ab at hb; grind
    have k := V.net.resolve_left fun h => b0 h.2
    simp only [Cert.netOk, Bool.and_eq_true] at k
    have net := net_near V.norm k.1 k.2 hw hn hc hb hs
    have k2 := V.offset.resolve_left fun h => h.elim (fun h => by rw [hp] at h; cases h) b0
    exact offset_near V.norm k2 hw hn net (side_of net (clear z))

theorem diversity_near (hC : C.ok = true) (hw : WeightsNear C.head.caps wF w) {n k : Nat}
    (hp : DecayPow C mF m wF w n) (hk : k ≤ n) :
    Approx (Scoring.diversityMultiplier mF wF.author_diversity_decay wF.author_diversity_floor k)
      (Scoring.diversityMultiplier m w.author_diversity_decay w.author_diversity_floor k) C.diversity := by
  have V := C.valid hC
  have fl : Approx wF.author_diversity_floor w.author_diversity_floor (C.head.caps.weight 35) := hw.near 35
  have a : Approx (Scoring.one - wF.author_diversity_floor) (Scoring.one - w.author_diversity_floor) _ :=
    sub_fit V.rest (one_near (b := ⟨1, 0⟩) (by decide +kernel)) fl
  exact add_fit V.diversity (mul_fit V.decay a (hp k hk)) fl

theorem oon_applies (hw : WeightsNear C.head.caps wF w) (hc : CandNear C.head.caps cF c) :
    Scoring.oonApplies wF cF = Scoring.oonApplies w c := by
  unfold Scoring.oonApplies; rw [hc.network, hw.rescore, hc.is_reply, hc.is_retweet]

theorem oon_near (hC : C.ok = true) (hw : WeightsNear C.head.caps wF w) (hc : CandNear C.head.caps cF c)
    (hx : CtxNear C xF x) :
    Approx (if Scoring.oonApplies wF cF then xF.effective_oon_weight else Scoring.one)
      (if Scoring.oonApplies w c then x.effective_oon_weight else Scoring.one) C.oon := by
  rw [oon_applies hw hc]; split
  · exact hx.oon
  · exact one_near (C.valid hC).one_oon

/-- The part of a score that `class_factor_score` credits to dwell time. -/
def dwellPart {α : Type} [Arith α] (w : Weights α) (c : Cand α) (s : α) : α :=
  let d := Scoring.apply c.phoenix_scores.dwell_time w.cont_dwell_time
  if Arith.le Scoring.negOffset s && Arith.fin d then Scoring.clamp d Scoring.zero s else Scoring.zero

/-- Multipliers after the offset, with either the single network factor or class factors. -/
theorem post_near (hC : C.ok = true) (hw : WeightsNear C.head.caps wF w) (hc : CandNear C.head.caps cF c)
    (hx : CtxNear C xF x) (hp : C.pre = false) {s : Float} {q : Rat} (hs : Scored C.band s q) {d : Float} {e : Rat}
    (hd : Approx d e C.diversity) :
    Approx
      (Scoring.postOffset wF xF s cF ⟨d, if Scoring.oonApplies wF cF then xF.effective_oon_weight else Scoring.one⟩)
      (Scoring.postOffset w x q c ⟨e, if Scoring.oonApplies w c then x.effective_oon_weight else Scoring.one⟩) C.out := by
  have ho := oon_near hC hw hc hx
  have V := C.valid hC
  have k := V.post.resolve_left (by rw [hp]; decide)
  simp only [Cert.postOk, small, Bool.and_eq_true] at k
  obtain ⟨p3, p4⟩ := k
  have j := scored_join V.join_low V.join_high hs
  have one1 : Approx (Scoring.one : Float) (Scoring.one : Rat) C.oon :=
    one_near V.one_oon
  have plain := mul_fit p4 (mul_fit p3 j hd) ho
  have scaled : C.classes = true → ∀ (f : Factors Float) (g : Factors Rat) (l : Float) (l' : Rat),
      Approx f.engagement g.engagement C.factor ∧ Approx f.dwell_time g.dwell_time C.factor → Approx l l' C.oon →
      Approx (l * (f.engagement * (s - dwellPart wF cF s) + f.dwell_time * dwellPart wF cF s) * d)
        (l' * (g.engagement * (q - dwellPart w c q) + g.dwell_time * dwellPart w c q) * e) C.out := by
    intro cl
    have k := V.classes.resolve_left (by rw [cl]; decide)
    simp only [Cert.classOk, small, Bool.and_eq_true] at k
    obtain ⟨⟨⟨⟨⟨⟨p5, p6⟩, p7⟩, p8⟩, p9⟩, p10⟩, p11⟩ := k
    have dw : Approx (Scoring.apply cF.phoenix_scores.dwell_time wF.cont_dwell_time)
        (Scoring.apply c.phoenix_scores.dwell_time w.cont_dwell_time) C.joined := by
      rw [run_apply, ideal_apply]; exact mul_fit p5 (hc.scores 16 (by decide)).getD (hw.near 16)
    have part : Approx (dwellPart wF cF s) (dwellPart w c q) C.joined := by
      unfold dwellPart; dsimp only
      have f1 : (Arith.fin (Scoring.apply cF.phoenix_scores.dwell_time wF.cont_dwell_time) : Bool) = true := dw.1
      have f2 : (Arith.le Scoring.negOffset s : Bool) = decide (Scoring.negOffset ≤ s) := rfl
      have side : (Scoring.negOffset : Float) ≤ s ↔ 1 / 1000 ≤ q := by
        have := hs.2
        rw [lt_exact hs.1.1 offset_const.1] at this
        rw [le_exact offset_const.1 hs.1.1]
        constructor <;> intro _ <;> grind
      rw [f1, f2, Scoring.rat_fin, Scoring.rat_le, offset_const_rat]
      simp only [Bool.and_true, decide_eq_true_eq, side]
      split
      · rename_i h
        refine clamp_approx dw (zero_near (bd_nonneg j)) j ?_ ?_
        · have a := (le_exact offset_const.1 hs.1.1).1 (side.2 h)
          have b : val (Scoring.zero : Float) ≤ val (Scoring.negOffset : Float) := by decide +kernel
          exact Rat.le_trans b a
        · rw [zero_rat]; grind
      · exact zero_near (bd_nonneg j)
    intro f g l l' hf hl
    exact mul_fit p11 (mul_fit p10 hl (add_fit p9 (mul_fit p7 hf.1 (sub_fit p6 j part)) (mul_fit p8 hf.2 part))) hd
  unfold Scoring.postOffset Scoring.classFactorScore
  rw [hw.mode, hc.network, oon_applies hw hc]
  rw [oon_applies hw hc] at plain
  cases w.multiplicative
  case true => exact plain
  simp only [Bool.false_eq_true, ite_false]
  cases c.in_network with
  | none => exact plain
  | some b =>
    cases b
    · have h := hx.outside
      cases h1 : xF.oon_factors <;> cases h2 : x.oon_factors <;> rw [h1, h2] at h
      · exact plain
      · exact h.elim
      · exact h.elim
      · exact scaled h.1 _ _ _ _ h.2 one1
    · have h := hx.inside
      cases h1 : xF.in_network_factors <;> cases h2 : x.in_network_factors <;> rw [h1, h2] at h
      · exact plain
      · exact h.elim
      · exact h.elim
      · refine scaled h.1 _ _ _ _ h.2 ?_
        split
        · exact hx.oon
        · exact one1

/-- The ideal value handed to the second offset when multipliers apply before it. -/
def preScaled (w : Weights Rat) (q : Rat) (c : Cand Rat) (mu : Multiplier Rat) : Rat :=
  let net := Scoring.unoffsetScore q w + c.author_exploration_bonus
  if 0 ≤ net then mu.combined * net else net

/-- Scaling only nonnegative values is continuous at zero, so a wrong branch there costs no more than
the error already present. -/
theorem scale_near {f g : Float} {p q : Rat} {a b o : Bd} (hf : Approx f p a) (hg : Approx g q b)
    (h1 : fits (mulBd a b) o = true) (h2 : fits b o = true)
    (h3 : b.err * (2 + a.mag) + (mulBd a b).err ≤ o.err) :
    Approx (if 0 ≤ g then f * g else g) (if 0 ≤ q then p * q else q) o := by
  have sm := fits_small h1
  have y := approx_mul hf hg sm.2.2
  have z : (0 : Float).isFinite = true ∧ val 0 = 0 := by decide +kernel
  have le := le_exact z.1 hg.1
  rw [z.2] at le
  have eb := (bd_nonneg hg).1
  have ea := (bd_nonneg hf).2
  have ey := (bd_nonneg y).1
  have hq := hg.2.1
  by_cases c1 : 0 ≤ g <;> by_cases c2 : 0 ≤ q
  · rw [ite_eq_left c1, ite_eq_left c2]; exact fit h1 y
  · rw [ite_eq_left c1, ite_eq_right c2]
    have v := le.1 c1
    have sq : ab q ≤ b.err := by unfold ab at *; grind
    have t := ab_mul_le hf.2.2 sq
    refine ⟨y.1, ?_, Rat.le_trans hg.2.2 (fits_small h2).2.1⟩
    have := y.2.1
    have t2 : ab (val (f * g) - q) ≤ (mulBd a b).err + a.mag * b.err + b.err := by unfold ab at *; grind
    grind
  · rw [ite_eq_right c1, ite_eq_left c2]
    have v : ¬ 0 ≤ val g := fun h => c1 (le.2 h)
    have sq : ab q ≤ b.err := by unfold ab at *; grind
    have t := ab_mul_le hf.2.2 sq
    refine ⟨hg.1, ?_, Rat.le_trans y.2.2 sm.2.1⟩
    have t2 : ab (val g - p * q) ≤ 2 * b.err + a.mag * b.err := by unfold ab at *; grind
    grind
  · rw [ite_eq_right c1, ite_eq_right c2]; exact fit h2 hg

theorem pre_near (hC : C.ok = true) (hw : WeightsNear C.head.caps wF w) (hn : Normal C.head.norm w)
    (hc : CandNear C.head.caps cF c) (hb : ab c.author_exploration_bonus ≤ C.bonus) (hx : CtxNear C xF x)
    (hp : C.pre = true) {s : Float} {q : Rat} (hs : Scored C.head.band s q) {d : Float} {e : Rat} (hd : Approx d e C.diversity)
    (clear : C.scaled.err < ab (preScaled w q c
      ⟨e, if Scoring.oonApplies w c then x.effective_oon_weight else Scoring.one⟩)) :
    Scored C.preBand
      (Scoring.preOffset wF s cF ⟨d, if Scoring.oonApplies wF cF then xF.effective_oon_weight else Scoring.one⟩)
      (Scoring.preOffset w q c ⟨e, if Scoring.oonApplies w c then x.effective_oon_weight else Scoring.one⟩) := by
  have ho := oon_near hC hw hc hx
  have V := C.valid hC
  have k := V.before.resolve_left (by rw [hp]; decide)
  simp only [Cert.preOk, small, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, _⟩, _⟩ := k
  have kn := V.net.resolve_left fun h => by rw [hp] at h; cases h.1
  simp only [Cert.netOk, Bool.and_eq_true] at kn
  have net := net_near V.norm kn.1 kn.2 hw hn hc hb hs
  have y := scale_near (mul_fit p1 hd ho) net p2 p3 p4
  have e1 : ∀ (n : Float), (Arith.le Scoring.zero n : Bool) = decide (0 ≤ n) := by intro n; rw [← lit_zero]; rfl
  unfold Scoring.preOffset
  simp only [e1, zero_rat, Scoring.rat_le, decide_eq_true_eq]
  exact offset_near V.norm p5 hw hn y (side_of y clear)
end

section
/-! ## 9. A whole pool -/

section Lists
variable {α β γ δ ε ζ η θ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {T : ε → ζ → Prop}

theorem pairs_map {xs : List α} {ys : List β} (h : Pairs R xs ys) {f : α → γ} {g : β → δ}
    (H : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → R x y → S (f x) (g y)) :
    Pairs S (xs.map f) (ys.map g) := by
  refine ⟨by simp [h.1], fun i a b ha hb => ?_⟩
  rw [List.getElem?_map] at ha hb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact H i x y hx hy (h.2 i x y hx hy)

theorem pairs_zipWith {xs : List α} {ys : List β} {us : List γ} {vs : List δ} (h : Pairs R xs ys) (k : Pairs S us vs)
    {f : α → γ → ε} {g : β → δ → ζ}
    (H : ∀ (i : Nat) x y u v, xs[i]? = some x → ys[i]? = some y → us[i]? = some u → vs[i]? = some v →
      R x y → S u v → T (f x u) (g y v)) :
    Pairs T (List.zipWith f xs us) (List.zipWith g ys vs) := by
  refine ⟨by simp [h.1, k.1], fun i a b ha hb => ?_⟩
  rw [List.getElem?_zipWith_eq_some] at ha hb
  obtain ⟨x, u, hx, hu, rfl⟩ := ha
  obtain ⟨y, v, hy, hv, rfl⟩ := hb
  exact H i x y u v hx hy hu hv (h.2 i x y hx hy) (k.2 i u v hu hv)

theorem pairs_zip3 {U : η → θ → Prop} {xs : List α} {ys : List β} {us : List γ} {vs : List δ} {ps : List ε} {qs : List ζ}
    (h : Pairs R xs ys) (k : Pairs S us vs) (l : Pairs T ps qs) {f : α → γ → ε → η} {g : β → δ → ζ → θ}
    (H : ∀ (i : Nat) x y u v p q, xs[i]? = some x → ys[i]? = some y → us[i]? = some u → vs[i]? = some v →
      ps[i]? = some p → qs[i]? = some q → R x y → S u v → T p q → U (f x u p) (g y v q)) :
    Pairs U (Scoring.zip3 f xs us ps) (Scoring.zip3 g ys vs qs) := by
  have z : Pairs (fun (a : γ × ε) (b : δ × ζ) => S a.1 b.1 ∧ T a.2 b.2) (us.zip ps) (vs.zip qs) :=
    pairs_zipWith k l fun _ _ _ _ _ _ _ _ _ a b => ⟨a, b⟩
  refine pairs_zipWith h z fun i x y a b hx hy ha hb r t => ?_
  obtain ⟨u1, u2⟩ := List.getElem?_zip_eq_some.1 ha
  obtain ⟨v1, v2⟩ := List.getElem?_zip_eq_some.1 hb
  exact H i _ _ _ _ _ _ hx hy u1 v1 u2 v2 r t.1 t.2

theorem pairs_mono {R' : α → β → Prop} {xs : List α} {ys : List β} (h : Pairs R xs ys) (H : ∀ x y, R x y → R' x y) :
    Pairs R' xs ys := ⟨h.1, fun i x y a b => H _ _ (h.2 i x y a b)⟩

theorem pairs_left {xs : List α} {ys : List β} (h : Pairs R xs ys) {p : α → Prop} (H : ∀ x y, R x y → p x) :
    ∀ x ∈ xs, p x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact H _ _ (h.2 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (h.1 ▸ hi)))

theorem pairs_map_eq {xs : List α} {ys : List β} (h : Pairs R xs ys) {f : α → γ} {g : β → γ}
    (H : ∀ x y, R x y → f x = g y) : xs.map f = ys.map g := by
  apply List.ext_getElem (by simp [h.1])
  intro i h1 h2
  simp only [List.length_map] at h1 h2
  simp only [List.getElem_map]
  exact H _ _ (h.2 i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2))
end Lists

/-- The scores that decide author order: with the bonus on the usual path, without it when
multipliers come before the offset. -/
def ordering (m : Libm Rat) (w : Weights Rat) (cs : List (Cand Rat)) : List Rat :=
  if w.multiplier_pre_offset then cs.map (Scoring.baseWeighted m w)
  else List.zipWith (fun s (c : Cand Rat) => Scoring.addBonus s c.author_exploration_bonus w)
    (cs.map (Scoring.baseWeighted m w)) cs

/-- Scores before cold start when multipliers come before the offset. -/
def early (m : Libm Rat) (w : Weights Rat) (x : Ctx Rat) (cs : List (Cand Rat)) : List Rat :=
  let weighted := cs.map (Scoring.baseWeighted m w)
  Scoring.zip3 (Scoring.preOffset w) weighted cs (Scoring.multipliers m w x cs weighted)

/-- What the ideal pool must satisfy. Every condition is about exact arithmetic on the ideal inputs.
`clear` keeps sums away from zero, where the offset jumps. `apart` and `lift` keep apart the scores
that a stable sort will compare. They are needed only when author diversity or a lift reads that order. -/
structure PoolOk (C : Cert) (m : Libm Rat) (w : Weights Rat) (x : Ctx Rat) (cs : List (Cand Rat)) : Prop where
  cache : ∀ c ∈ cs, CacheRange C.head.band c
  bonus : ∀ c ∈ cs, ab c.author_exploration_bonus ≤ C.bonus
  clear : ∀ c ∈ cs, Clear C.head m w c
  net : w.multiplier_pre_offset = false → ∀ c ∈ cs, c.author_exploration_bonus ≠ 0 →
    C.net.err < ab (Scoring.unoffsetScore (Scoring.baseWeighted m w c) w + c.author_exploration_bonus)
  scaled : w.multiplier_pre_offset = true → ∀ (i : Nat) c mu, cs[i]? = some c →
    (Scoring.multipliers m w x cs (cs.map (Scoring.baseWeighted m w)))[i]? = some mu →
    C.scaled.err < ab (preScaled w (Scoring.baseWeighted m w c) c mu)
  apart : w.enable_author_diversity = true ∨
      (w.multiplier_pre_offset = false ∧ (Scoring.firstLift cs).isSome = true) →
    Apart (2 * C.joined.err) (ordering m w cs)
  lift : w.multiplier_pre_offset = true → (Scoring.firstLift cs).isSome = true →
    Apart (2 * C.out.err) (early m w x cs)

/-- The machine side: near inputs, near weights and an accurate `powf`. -/
structure MachineOk (C : Cert) (mF : Libm Float) (m : Libm Rat) (wF : Weights Float) (w : Weights Rat)
    (xF : Ctx Float) (x : Ctx Rat) (csF : List (Cand Float)) (cs : List (Cand Rat)) : Prop where
  cert : C.ok = true
  weights : WeightsNear C.head.caps wF w
  normal : Normal C.head.norm w
  ctx : CtxNear C xF x
  before : w.multiplier_pre_offset = C.pre
  skip : SkipPow C.head mF m wF w
  decay : w.enable_author_diversity = true → DecayPow C mF m wF w cs.length
  cands : Pairs (CandNear C.head.caps) csF cs

variable {C : Cert} {wF : Weights Float} {w : Weights Rat} {mF : Libm Float} {m : Libm Rat} {xF : Ctx Float} {x : Ctx Rat}
  {csF : List (Cand Float)} {cs : List (Cand Rat)}

theorem mem_of {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : a ∈ l := List.mem_of_getElem? h

theorem base_pool (M : MachineOk C mF m wF w xF x csF cs) (P : PoolOk C m w x cs) :
    Pairs (Scored C.head.band) (csF.map (Scoring.baseWeighted mF wF)) (cs.map (Scoring.baseWeighted m w)) :=
  pairs_map M.cands fun _ _ c _ hc near =>
    base_near (Cert.valid M.cert).head M.weights M.normal near M.skip (P.cache c (mem_of hc)) (P.clear c (mem_of hc))

theorem multipliers_near (M : MachineOk C mF m wF w xF x csF cs) {xs : List Float} {ys : List Rat}
    (hl : ys.length = cs.length) (h : w.enable_author_diversity = true → ranking xs = ranking ys) :
    Pairs (fun (a : Multiplier Float) (b : Multiplier Rat) => Approx a.author_diversity b.author_diversity C.diversity)
      (Scoring.multipliers mF wF xF csF xs) (Scoring.multipliers m w x cs ys) := by
  have V := Cert.valid M.cert
  have oneD : Approx (Scoring.one : Float) (Scoring.one : Rat) C.diversity := one_near V.one_diversity
  unfold Scoring.multipliers
  rw [M.weights.diversity]
  cases e : w.enable_author_diversity
  · simp only [Bool.false_eq_true, ite_false]
    refine pairs_zipWith (S := fun a b => Approx a b C.diversity) M.cands
      (pairs_map M.cands fun _ _ _ _ _ _ => oneD) fun _ _ _ _ _ _ _ _ _ _ d => d
  · simp only [ite_true]
    have a : csF.map (·.author_id) = cs.map (·.author_id) := pairs_map_eq M.cands fun _ _ h => h.author
    rw [a, counts_eq _ (h e)]
    refine pairs_zipWith (S := fun a b => Approx a b C.diversity) M.cands
      (pairs_map (R := fun (a b : Nat) => a = b ∧ a ≤ cs.length) ⟨rfl, fun i k k' h1 h2 => ?_⟩
        fun _ k _ _ _ r => r.1 ▸ diversity_near M.cert M.weights (M.decay e) r.2)
      fun _ _ _ _ _ _ _ _ _ _ d => d
    rw [h1] at h2; cases h2
    exact ⟨rfl, hl ▸ pool_count_bound _ _ _ (mem_of h1)⟩

/-- Author and network multipliers of one entry. -/
theorem multiplier_oon {α : Type} [Arith α] {m : Libm α} {w : Weights α} {x : Ctx α} {cs : List (Cand α)} {ys : List α}
    {i : Nat} {c : Cand α} {mu : Multiplier α} (hc : cs[i]? = some c)
    (h : (Scoring.multipliers m w x cs ys)[i]? = some mu) :
    mu = ⟨mu.author_diversity, if Scoring.oonApplies w c then x.effective_oon_weight else Scoring.one⟩ := by
  unfold Scoring.multipliers at h
  rw [List.getElem?_zipWith_eq_some] at h
  obtain ⟨c', d, h1, _, rfl⟩ := h
  rw [hc] at h1; cases h1; rfl

theorem lifts_eq (h : Pairs (CandNear C.head.caps) csF cs) : Scoring.firstLift csF = Scoring.firstLift cs := by
  rw [firstLift_map, firstLift_map, pairs_map_eq h fun _ _ h => h.lift]

theorem no_lift {α : Type} [Arith α] {cs : List (Cand α)} (h : Scoring.firstLift cs = none) (l : List α) :
    Scoring.coldStart cs l = l := by unfold Scoring.coldStart; rw [h]

theorem approx_order {o : Bd} {xs : List Float} {ys : List Rat} (h : Pairs (fun x y => Approx x y o) xs ys)
    (a : Apart (2 * o.err) ys) : SameOrder xs ys :=
  same_order (pairs_mono h fun _ _ a => ⟨a.1, a.2.1⟩) a

/-- Cold start keeps bounds always, and order when it was settled before. -/
theorem lifted {R : Float → Rat → Prop} {xs : List Float} {ys : List Rat} (near : Pairs (CandNear C.head.caps) csF cs)
    (h : Pairs R xs ys) (fin : ∀ x y, R x y → x.isFinite = true) {Q : Prop}
    (a : Q ∨ (Scoring.firstLift cs).isSome = true → SameOrder xs ys) :
    Pairs R (Scoring.coldStart csF xs) (Scoring.coldStart cs ys) ∧
      (Q → SameOrder (Scoring.coldStart csF xs) (Scoring.coldStart cs ys)) := by
  have e := lifts_eq near
  cases f : Scoring.firstLift cs with
  | none => rw [no_lift f, no_lift (e.trans f)]; exact ⟨h, fun q => a (.inl q)⟩
  | some p =>
    have := cold_near h (pairs_left h fin) (a (.inr (by rw [f]; rfl))) e
    exact ⟨this.1, fun _ => this.2⟩

/-- The machine's scores just before cold start, when multipliers come before the offset. -/
theorem early_near (M : MachineOk C mF m wF w xF x csF cs) (P : PoolOk C m w x cs)
    (e : w.multiplier_pre_offset = true) :
    Pairs (fun a b => Approx a b C.out)
      (Scoring.zip3 (Scoring.preOffset wF) (csF.map (Scoring.baseWeighted mF wF)) csF
        (Scoring.multipliers mF wF xF csF (csF.map (Scoring.baseWeighted mF wF)))) (early m w x cs) := by
  have V := Cert.valid M.cert
  have hb := base_pool M P
  have j1 := V.join_low
  have j2 := V.join_high
  have kp := V.before.resolve_left (by rw [← M.before, e]; decide)
  simp only [Cert.preOk, Bool.and_eq_true] at kp
  obtain ⟨⟨_, o1⟩, o2⟩ := kp
  have wj : Pairs (fun a b => Approx a b C.joined) _ _ := pairs_mono hb fun _ _ h =>
    scored_join j1 j2 (scored_widen V.low V.high h)
  have ap := P.apart
  simp only [ordering, e, ite_true] at ap
  have mu := multipliers_near (xF := xF) (x := x) M (by simp : (cs.map (Scoring.baseWeighted m w)).length = cs.length)
    fun q => ranking_eq hb.1 (pairs_left hb fun _ _ h => h.1.1) (approx_order wj (ap (.inl q)))
  refine pairs_zip3 hb M.cands mu fun i s q cF c a b _ hq hcF hc ha hb hs near d => ?_
  have cl := P.scaled e i c b hc hb
  rw [List.getElem?_map, hc] at hq; cases hq
  rw [multiplier_oon hcF ha, multiplier_oon hc hb]
  rw [multiplier_oon hc hb] at cl
  exact scored_join o1 o2 (pre_near M.cert M.weights M.normal near (P.bonus c (mem_of hc)) M.ctx (M.before ▸ e) hs d cl)

/-- Main bound. For every pool of any size, each weighted score and each final score that the f64
reading of Scoring.lean computes is finite and close to the exact value. -/
theorem pool_near (M : MachineOk C mF m wF w xF x csF cs) (P : PoolOk C m w x cs) :
    Pairs (Scored C.head.band) (Scoring.valueScores mF wF xF csF).weighted (Scoring.valueScores m w x cs).weighted ∧
    Pairs (fun a b => Approx a b C.out) (Scoring.valueScores mF wF xF csF).scores (Scoring.valueScores m w x cs).scores := by
  have V := Cert.valid M.cert
  have hb := base_pool M P
  have j1 := V.join_low
  have j2 := V.join_high
  unfold Scoring.valueScores Scoring.valueScoresWith
  rw [M.weights.pre_offset]
  cases e : w.multiplier_pre_offset
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨hb, ?_⟩
    have bonus : Pairs (Scored C.band)
        (List.zipWith (fun s (c : Cand Float) => Scoring.addBonus s c.author_exploration_bonus wF)
          (csF.map (Scoring.baseWeighted mF wF)) csF)
        (List.zipWith (fun s (c : Cand Rat) => Scoring.addBonus s c.author_exploration_bonus w)
          (cs.map (Scoring.baseWeighted m w)) cs) := by
      refine pairs_zipWith hb M.cands fun i s q cF c _ hq _ hc hs near => ?_
      refine bonus_near M.cert M.weights M.normal near (P.bonus c (mem_of hc)) (M.before ▸ e) hs fun z => ?_
      have := P.net e c (mem_of hc) z
      rw [List.getElem?_map, hc] at hq; cases hq; exact this
    have ap := P.apart
    simp only [ordering, e, Bool.false_eq_true, ite_false, true_and] at ap
    have L := lifted (Q := w.enable_author_diversity = true) M.cands bonus (fun _ _ h => h.1.1)
      fun q => approx_order (pairs_mono bonus fun _ _ h => scored_join j1 j2 h) (ap q)
    have len : (Scoring.coldStart cs (List.zipWith (fun s (c : Cand Rat) =>
        Scoring.addBonus s c.author_exploration_bonus w) (cs.map (Scoring.baseWeighted m w)) cs)).length = cs.length := by
      rw [Scoring.cold_start_length]; simp
    have mu := multipliers_near (xF := xF) (x := x) M len
      fun q => ranking_eq L.1.1 (pairs_left L.1 fun _ _ h => h.1.1) (L.2 q)
    refine pairs_zip3 L.1 M.cands mu fun i s q cF c a b _ _ hcF hc ha hb hs near d => ?_
    rw [multiplier_oon hcF ha, multiplier_oon hc hb]
    exact post_near M.cert M.weights near M.ctx (M.before ▸ e) hs d
  · simp only [ite_true]
    refine ⟨hb, ?_⟩
    have pre := early_near M P e
    refine (lifted (Q := False) M.cands pre (fun _ _ h => h.1) fun q => approx_order pre ?_).1
    exact P.lift e (q.resolve_left id)

/-- The exact scores whose separation settles the final order. When the lift is the last step it
creates an exact tie by copying a score, so there the separation is asked for just before the lift. -/
def settled (m : Libm Rat) (w : Weights Rat) (x : Ctx Rat) (cs : List (Cand Rat)) : List Rat :=
  if w.multiplier_pre_offset then early m w x cs else (Scoring.valueScores m w x cs).scores

/-- Main ranking result. If the settled exact scores differ by more than twice the error bound, the
machine puts the pool in the exact order. -/
theorem pool_ranking (M : MachineOk C mF m wF w xF x csF cs) (P : PoolOk C m w x cs)
    (a : Apart (2 * C.out.err) (settled m w x cs)) :
    ranking (Scoring.valueScores mF wF xF csF).scores = ranking (Scoring.valueScores m w x cs).scores := by
  have h := (pool_near M P).2
  refine ranking_eq h.1 (pairs_left h fun _ _ h => h.1) ?_
  unfold settled at a
  cases e : w.multiplier_pre_offset
  · simp only [e, Bool.false_eq_true, ite_false] at a
    exact approx_order h a
  · simp only [e, ite_true] at a
    have pre := early_near M P e
    have := (lifted (Q := True) M.cands pre (fun _ _ h => h.1) fun _ => approx_order pre a).2 trivial
    unfold Scoring.valueScores Scoring.valueScoresWith
    rw [M.weights.pre_offset, e]; exact this
end

section
/-! ## 10. Session time centred by the machine

`set_future_time_5m_centered_secs` subtracts the pool mean. The mean is a rounded sum and a rounded
division, so the result is only close to the exact centred value. -/

/-- Rounding allowed for each addition in the pool sum. -/
def perAdd : Rat := two (-28)
def cSession : Bd := ⟨7200, two (-27)⟩

theorem sum_step {s q x : Rat} {k : Nat} (hk : k < 4096) (h1 : ab (s - q) ≤ k * perAdd) (h2 : ab q ≤ k * 3600)
    (hx : ab x ≤ 3600) :
    ab (s + x) < two 1023 ∧ ab (q + x) ≤ ((k + 1 : Nat) : Rat) * 3600 ∧
      ∀ r, Rounds (s + x) r → ab (r - (q + x)) ≤ ((k + 1 : Nat) : Rat) * perAdd := by
  have hk' : (k : Rat) ≤ 4095 := by
    have : (k : Rat) ≤ ((4095 : Nat) : Rat) := Rat.natCast_le_natCast.2 (by omega)
    exact this
  have e : ((k + 1 : Nat) : Rat) = k + 1 := Rat.natCast_add k 1
  have d0 : (0 : Rat) ≤ perAdd := by decide +kernel
  have d1 : 4095 * perAdd ≤ 1 := by decide +kernel
  have a1 : (k : Rat) * perAdd ≤ 1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hk' d0) d1
  have a2 : (k : Rat) * 3600 ≤ 4095 * 3600 := Rat.mul_le_mul_of_nonneg_right hk' (by decide)
  have b : ab (s + x) ≤ 14745601 := by unfold ab at *; grind
  refine ⟨?_, by rw [e]; unfold ab at *; grind, fun r hr => ?_⟩
  · have : (14745601 : Rat) < two 1023 := by decide +kernel
    grind
  · have er := hr.error
    have m := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (two_pos (-53)))
    have t : 14745601 * two (-53) + two (-1075) ≤ perAdd := by decide +kernel
    rw [e]
    have g : ab (r - (s + x)) ≤ perAdd := by grind
    unfold ab at *; grind

theorem mean_fold (l : List Float) (hl : ∀ x ∈ l, x.isFinite = true ∧ ab (val x) ≤ 3600) :
    ∀ (s : Float) (q : Rat) (k : Nat), s.isFinite = true → ab (val s - q) ≤ k * perAdd → ab q ≤ k * 3600 →
      k + l.length ≤ 4096 →
      ∃ s' q', l.foldl (fun (a : Float × Nat) x => (a.1 ⊞ x, a.2 + 1)) (s, k) = (s', k + l.length) ∧
        (l.map val).foldl (fun (a : Rat × Nat) x => (a.1 ⊞ x, a.2 + 1)) (q, k) = (q', k + l.length) ∧
        s'.isFinite = true ∧ ab (val s' - q') ≤ ((k + l.length : Nat) : Rat) * perAdd ∧
        ab q' ≤ ((k + l.length : Nat) : Rat) * 3600 := by
  induction l with
  | nil => intro s q k h1 h2 h3 _; exact ⟨s, q, rfl, rfl, h1, h2, h3⟩
  | cons x l ih =>
    intro s q k h1 h2 h3 h4
    simp only [List.length_cons] at h4 ⊢
    have hx := hl x (List.mem_cons_self ..)
    obtain ⟨a, b, c⟩ := sum_step (by omega) h2 h3 hx.2
    have r := add_rounds h1 hx.1 a
    have := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (s + x) (q + val x) (k + 1) r.1 (c _ r.2) b (by omega)
    rw [show k + 1 + l.length = k + (l.length + 1) by omega] at this
    exact this

/-- The mean of up to 4,096 session times is within 2⁻²⁸ plus one rounding of the exact mean. -/
theorem mean_near (l : List Float) (hl : ∀ x ∈ l, x.isFinite = true ∧ ab (val x) ≤ 3600) (h0 : l ≠ [])
    (hn : l.length ≤ 4096) :
    Approx ((l.foldl (fun (a : Float × Nat) x => (a.1 ⊞ x, a.2 + 1)) (Scoring.zero, 0)).1 / Float.ofInt l.length)
      (((l.map val).foldl (fun (a : Rat × Nat) x => (a.1 ⊞ x, a.2 + 1)) (Scoring.zero, 0)).1 / (l.length : Rat))
      (.round 3600 perAdd) := by
  have z : (Scoring.zero : Float).isFinite = true ∧ val (Scoring.zero : Float) = 0 := by decide +kernel
  obtain ⟨s, q, e1, e2, f, h1, h2⟩ := mean_fold l hl Scoring.zero Scoring.zero 0 z.1
    (by rw [z.2, zero_rat]; decide +kernel) (by rw [zero_rat]; decide +kernel) (by omega)
  rw [e1, e2]
  simp only [Nat.zero_add] at h1 h2 ⊢
  have o := ofInt_exact (show l.length < 2 ^ 53 from Nat.lt_of_le_of_lt hn (by decide +kernel))
  have np : (0 : Rat) < (l.length : Rat) := by
    have : l.length ≠ 0 := by simpa using h0
    exact Rat.natCast_pos.2 (by omega)
  have iv : (0 : Rat) < (l.length : Rat)⁻¹ := Rat.inv_pos.2 np
  have c1 : (l.length : Rat) * (l.length : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have scale : ∀ y d : Rat, ab y ≤ (l.length : Rat) * d → ab (y * (l.length : Rat)⁻¹) ≤ d := by
    intro y d h
    have m := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt iv)
    rw [ab_mul, show ab ((l.length : Rat)⁻¹) = (l.length : Rat)⁻¹ by unfold ab; grind]
    grind
  have hm : ab (q / (l.length : Rat)) ≤ 3600 := by rw [Rat.div_def]; exact scale _ _ h2
  have hd : ab (val s / val (Float.ofInt l.length) - q / (l.length : Rat)) ≤ perAdd := by
    rw [o.2, Rat.div_def, Rat.div_def, show val s * (l.length : Rat)⁻¹ - q * (l.length : Rat)⁻¹ =
      (val s - q) * (l.length : Rat)⁻¹ by grind]
    exact scale _ _ h1
  have r := div_rounds f o.1 (by rw [o.2]; grind) (round_small hd hm (by decide +kernel))
  exact ⟨r.1, round_step hd hm r.2, hm⟩

/-- Session times as the machine and the ideal calculation read them. -/
def SecsNear (cF : Cand Float) (c : Cand Rat) : Prop :=
  Scoring.futureSecs c = (Scoring.futureSecs cF).map val ∧ ∀ s ∈ Scoring.futureSecs cF, ab (val s) ≤ 3600

variable {K : Caps} {csF : List (Cand Float)} {cs : List (Cand Rat)}

/-- Centring, computed by the machine, keeps every candidate within its bounds. -/
theorem centered_near (h : Pairs (CandNear K) csF cs) (s : Pairs SecsNear csF cs) (hn : csF.length ≤ 4096)
    (hK : fits cSession (K.input 30) = true) :
    Pairs (CandNear K) (Scoring.setFutureCentered csF) (Scoring.setFutureCentered cs) := by
  have es : cs.filterMap Scoring.futureSecs = (csF.filterMap Scoring.futureSecs).map val := by
    have a : csF.map (fun c => (Scoring.futureSecs c).map val) = cs.map Scoring.futureSecs :=
      pairs_map_eq s fun _ _ h => h.1.symm
    rw [List.map_filterMap, show cs.filterMap Scoring.futureSecs = (cs.map Scoring.futureSecs).filterMap id by
      rw [List.filterMap_map]; rfl, ← a, List.filterMap_map]
    rfl
  have fin : ∀ c, ∀ y ∈ Scoring.futureSecs (α := Float) c, y.isFinite = true := by
    intro c y hy
    unfold Scoring.futureSecs at hy
    exact (Option.mem_filter_iff.1 hy).2
  have hl : ∀ x ∈ csF.filterMap Scoring.futureSecs, x.isFinite = true ∧ ab (val x) ≤ 3600 := by
    intro y hy
    obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hy
    exact ⟨fin c y e, pairs_left (p := fun c => ∀ y ∈ Scoring.futureSecs c, ab (val y) ≤ 3600) s (fun _ _ h => h.2) c hc y e⟩
  have len : (csF.filterMap Scoring.futureSecs).length ≤ 4096 := Nat.le_trans (List.length_filterMap_le ..) hn
  have z0 : 0 ≤ (K.input 30).err ∧ 0 ≤ (K.input 30).mag := by
    have := fits_small hK
    exact ⟨Rat.le_trans (by decide +kernel) this.1, Rat.le_trans (by decide +kernel) this.2.1⟩
  -- the count agrees and is exact
  have cnt : ∀ {α : Type} [Arith α] (l : List α) (s : α) (k : Nat),
      (l.foldl (fun (a : α × Nat) x => (a.1 ⊞ x, a.2 + 1)) (s, k)).2 = k + l.length := by
    intro α _ l
    induction l with
    | nil => intro _ _; rfl
    | cons x l ih => intro s k; rw [List.foldl_cons, ih, List.length_cons]; omega
  have mean : OptNear (.round 3600 perAdd) (Scoring.futureMean csF) (Scoring.futureMean cs) := by
    unfold Scoring.futureMean
    simp only [es, cnt, Nat.zero_add, List.length_map]
    by_cases e : csF.filterMap Scoring.futureSecs = []
    · rw [e]; exact ⟨by decide +kernel, by decide +kernel⟩
    · have p : (csF.filterMap Scoring.futureSecs).length > 0 := List.length_pos_iff.2 e
      simp only [p, ite_true]
      exact mean_near _ hl e len
  refine pairs_map h fun i cF c hcF hc n => ?_
  have sx := s.2 i cF c hcF hc
  refine { n with future := ?_ }
  dsimp only
  rw [sx.1]
  cases e : Scoring.futureSecs cF with
  | none => exact z0
  | some y =>
    match hF : Scoring.futureMean csF, hR : Scoring.futureMean cs, mean with
    | none, none, _ => exact z0
    | some a, some b, hm =>
      simp only [Option.map_some]
      exact fit hK (sub_fit (by decide +kernel : fits _ cSession = true) (exact_in (fin cF y e) (sx.2 y e)) hm)
end

/-! ## 11. Narrowing to f32

`ScoredPost.score` is `score as f32`. `toF32` in Numerics.lean models that cast. -/

/-- The narrowed value is a nearest binary32 value. The limit excludes overflow to infinity. -/
theorem narrow_rounds {a : Float} (h : a.isFinite = true) (s : ab (val a) < two 127) :
    (toF32 a).isFinite = true ∧ Single.Rounds (val a) (Single.val (toF32 a)) := by
  have k := fin_ok h
  unfold toF32
  unfold val at s ⊢
  generalize a.toModel.unpack = u at *
  match u, k, s with
  | .zero z, _, s => exact Single.lift_round s trivial (Single.rounds_self Single.rep_zero)
  | .finite z m e hm, k, s =>
    have d : Describes (ExtendedMantissa.ofMantissaAndAccuracy m .exact) (m : Rat) := by
      constructor <;> simp [ExtendedMantissa.ofMantissaAndAccuracy]
    have t : e ≤ Single.tgt m e := by
      rw [Single.tgt_eq]
      rcases k with ⟨_, _, k3, k4⟩
      rcases Nat.lt_or_ge m (2 ^ 52) with c | c
      · have : e = -1074 := by omega
        omega
      · have : 52 ≤ m.log2 := (Nat.le_log2 (by omega)).2 c
        omega
    have r := Single.round_signed z m e .exact m (natCast_nonneg m) d t (.inl hm)
    refine Single.lift_round s r.1 ?_
    have := r.2
    cases z <;> exact this

/-- Narrowing never reverses two scores. It can only merge them. -/
theorem narrow_mono {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true) (sa : ab (val a) < two 127)
    (sb : ab (val b) < two 127) (h : a < b) : ¬ toF32 b < toF32 a := by
  have ra := narrow_rounds ha sa
  have rb := narrow_rounds hb sb
  rw [Single.lt_exact rb.1 ra.1]
  have := Single.rounds_mono ra.2 rb.2 ((lt_exact ha hb).1 h)
  grind

/-- Scores further apart than the binary32 rounding error keep their strict order. -/
theorem narrow_strict {a b : Float} {M : Rat} (ha : a.isFinite = true) (hb : b.isFinite = true) (hM : M < two 127)
    (sa : ab (val a) ≤ M) (sb : ab (val b) ≤ M) (gap : 2 * (M * two (-24) + two (-150)) < val b - val a) :
    toF32 a < toF32 b := by
  have ra := narrow_rounds ha (by grind)
  have rb := narrow_rounds hb (by grind)
  rw [Single.lt_exact ra.1 rb.1]
  have e1 := ra.2.error
  have e2 := rb.2.error
  have p := Rat.le_of_lt (two_pos (-24))
  have m1 := Rat.mul_le_mul_of_nonneg_right sa p
  have m2 := Rat.mul_le_mul_of_nonneg_right sb p
  unfold ab at *; grind

section
/-! ## 12. From request candidates to value-model inputs

`exact` reads a request exactly. `inputs_near` covers `from_rank_candidate`, ineligible heads,
session centring and the bonus rules. -/

/-- A session time that is not finite counts as missing, as in the source. -/
def exactScores (s : Scores Float) : Scores Rat where
  favorite_score := s.favorite_score.map val
  reply_score := s.reply_score.map val
  retweet_score := s.retweet_score.map val
  photo_expand_score := s.photo_expand_score.map val
  video_open_score := s.video_open_score.map val
  click_score := s.click_score.map val
  open_link_score := s.open_link_score.map val
  profile_click_score := s.profile_click_score.map val
  vqv_score := s.vqv_score.map val
  share_score := s.share_score.map val
  share_via_dm_score := s.share_via_dm_score.map val
  share_via_copy_link_score := s.share_via_copy_link_score.map val
  dwell_score := s.dwell_score.map val
  quote_score := s.quote_score.map val
  quoted_click_score := s.quoted_click_score.map val
  quoted_vqv_score := s.quoted_vqv_score.map val
  follow_author_score := s.follow_author_score.map val
  not_interested_score := s.not_interested_score.map val
  block_author_score := s.block_author_score.map val
  mute_author_score := s.mute_author_score.map val
  report_score := s.report_score.map val
  not_dwelled_score := s.not_dwelled_score.map val
  post_unexplored_score := s.post_unexplored_score.map val
  post_video_score := s.post_video_score.map val
  grok_analyze_score := s.grok_analyze_score.map val
  completion_score := s.completion_score.map val
  dwell_time := s.dwell_time.map val
  click_dwell_time := s.click_dwell_time.map val
  home_video_continuation_secs := s.home_video_continuation_secs.map val
  home_profile_visit_secs := s.home_profile_visit_secs.map val
  home_future_time_5m_secs := (s.home_future_time_5m_secs.filter Float.isFinite).map val

def exactPayload (p : Payload Float) : Payload Rat :=
  { reply_ineligible := p.reply_ineligible, share_ineligible := p.share_ineligible
    click_ineligible := p.click_ineligible, quoted_tweet_id := p.quoted_tweet_id
    source_post_ids := p.source_post_ids, media_ids := p.media_ids, md5s := p.md5s, critic := p.critic.map val }

def exactCand (c : RankCand Float) : RankCand Rat :=
  { tweet_id := c.tweet_id, author_id := c.author_id, retweeted_tweet_id := c.retweeted_tweet_id
    score := c.score.map val, in_network := c.in_network, is_reply := c.is_reply, is_retweet := c.is_retweet
    is_mutual_follow_author := c.is_mutual_follow_author, cold_start_lift_to_rank := c.cold_start_lift_to_rank
    min_video_duration_ms := c.min_video_duration_ms, phoenix_scores := c.phoenix_scores.map exactScores
    weighted_score := c.weighted_score.map val, fav_count := c.fav_count, repost_count := c.repost_count
    payload := c.payload.map exactPayload }

/-- The rule set as the source applies it: a bonus that is not finite becomes zero. -/
def exactRule (r : Nat → Float) (a : Nat) : Rat := if (r a).isFinite then val (r a) else 0

/-- Predictions are finite and inside the limits. Session time only needs its limit when finite. -/
def InRange (K : Caps) (s : Scores Float) : Prop :=
  (∀ i, i ≠ 30 → ∀ x ∈ scoreAt s i, x.isFinite = true ∧ ab (val x) ≤ (K.input i).mag) ∧
  ∀ x ∈ s.home_future_time_5m_secs, x.isFinite = true → ab (val x) ≤ 3600

variable {K : Caps} {wF : Weights Float} {w : Weights Rat}

theorem exact_scoreAt (s : Scores Float) (i : Nat) (h : i ≠ 30) :
    scoreAt (exactScores s) i = (scoreAt s i).map val := by
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _
  | 29, _ | 31, _ => rfl
  | n + 32, _ => rfl

theorem exact_exclude (p : Option (Payload Float)) (s : Scores Float) :
    Scoring.excludeHeads (p.map exactPayload) (exactScores s) = exactScores (Scoring.excludeHeads p s) := by
  cases p with
  | none => rfl
  | some p =>
    obtain ⟨a, b, c, _, _, _, _, _⟩ := p
    cases a <;> cases b <;> cases c <;> rfl

theorem exclude_range (p : Option (Payload Float)) (s : Scores Float) (h : InRange K s) :
    InRange K (Scoring.excludeHeads p s) := by
  cases p with
  | none => exact h
  | some p =>
    obtain ⟨a, b, c, p1, p2, p3, p4, p5⟩ := p
    have key : ∀ i, scoreAt (Scoring.excludeHeads (some ⟨a, b, c, p1, p2, p3, p4, p5⟩) s) i = scoreAt s i ∨
        scoreAt (Scoring.excludeHeads (some ⟨a, b, c, p1, p2, p3, p4, p5⟩) s) i = none := by
      intro i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22
      | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
        cases a <;> cases b <;> cases c <;> first | exact .inl rfl | exact .inr rfl
      | n + 32 => exact .inl rfl
    refine ⟨fun i hi x hx => ?_, ?_⟩
    · rcases key i with e | e
      · rw [e] at hx; exact h.1 i hi x hx
      · rw [e] at hx; cases hx
    · cases a <;> cases b <;> cases c <;> exact h.2

/-- The input bounds are nonnegative, so any exact value in range fits. -/
def Caps.exactOk (K : Caps) : Prop := ∀ i, 0 ≤ (K.input i).err ∧ 0 ≤ (K.input i).mag

theorem candidate_near (hK : K.exactOk) (hv : wF.min_video_duration_ms = w.min_video_duration_ms) (e : Bool)
    (c : RankCand Float) (h : ∀ s ∈ c.phoenix_scores, InRange K s) (hw : ∀ s ∈ c.weighted_score, s.isFinite = true) :
    CandNear K (Scoring.candInput wF e c) (Scoring.candInput w e (exactCand c)) ∧
      SecsNear (Scoring.candInput wF e c) (Scoring.candInput w e (exactCand c)) := by
  have z : (Scoring.zero : Float).isFinite = true ∧ val (Scoring.zero : Float) = 0 := by decide +kernel
  have h0 : InRange K (c.phoenix_scores.getD {}) := by
    cases hs : c.phoenix_scores with
    | none =>
      refine ⟨fun i _ x hx => ?_, fun x hx => by cases hx⟩
      have : scoreAt ({} : Scores Float) i = none := by
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22
        | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
        | n + 32 => rfl
      rw [Option.getD_none, this] at hx; cases hx
    | some s => exact h s hs
  have e0 : (exactCand c).phoenix_scores.getD {} = exactScores (c.phoenix_scores.getD {}) := by
    unfold exactCand; cases c.phoenix_scores <;> rfl
  -- both sides see the same heads
  obtain ⟨s, r, s1, s2⟩ : ∃ s, InRange K s ∧ (Scoring.candInput wF e c).phoenix_scores = s ∧
      (Scoring.candInput w e (exactCand c)).phoenix_scores = exactScores s := by
    unfold Scoring.candInput; dsimp only; rw [e0]
    cases e
    · exact ⟨_, h0, rfl, rfl⟩
    · exact ⟨_, exclude_range c.payload _ h0, rfl, exact_exclude _ _⟩
  constructor
  · refine ⟨fun i hi => ?_, hK 19, hK 30, ⟨rfl, hw⟩, z.1, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    · rw [s1, s2, exact_scoreAt s i hi]
      cases q : scoreAt s i with
      | none => exact hK i
      | some y =>
        have := r.1 i hi y q
        exact weaken (exact_in this.1 this.2) (hK i).1 Rat.le_refl
    · change (Scoring.zero : Rat) = val (Scoring.zero : Float); rw [zero_rat, z.2]
    · unfold Scoring.candInput; rw [hv]; rfl
  · have f : ∀ o : Option Float, ((o.filter Float.isFinite).map val).filter (Arith.fin : Rat → Bool) =
        (o.filter Float.isFinite).map val := by
      intro o; cases o.filter Float.isFinite <;> rfl
    constructor
    · unfold Scoring.futureSecs; rw [s1, s2]; exact f _
    · intro y hy
      unfold Scoring.futureSecs at hy; rw [s1] at hy
      have := Option.mem_filter_iff.1 hy
      exact r.2 y this.1 this.2

/-- Every candidate that `vm_inputs` builds from a request is close to its exact reading. The
user-video average is outside this theorem, so its weight must be zero, as published. -/
theorem inputs_near (hK : K.exactOk) (hs : fits cSession (K.input 30) = true) (hw : WeightsNear K wF w)
    (hv : wF.min_video_duration_ms = w.min_video_duration_ms) (e : Bool) (rules : Option (Nat → Float))
    (cs : List (RankCand Float)) (hn : cs.length ≤ 4096)
    (h : ∀ c ∈ cs, (∀ s ∈ c.phoenix_scores, InRange K s) ∧ ∀ s ∈ c.weighted_score, s.isFinite = true)
    (hu : val wF.user_video_continuation = 0 ∧ w.user_video_continuation = 0)
    (hf : val wF.future_time_5m = 0 ↔ w.future_time_5m = 0) :
    Pairs (CandNear K) (Scoring.vmInputs wF e rules cs)
      (Scoring.vmInputs w e (rules.map exactRule) (cs.map exactCand)) := by
  have base : Pairs (fun a b => CandNear K a b ∧ SecsNear a b) (cs.map (Scoring.candInput wF e))
      ((cs.map exactCand).map (Scoring.candInput w e)) := by
    rw [List.map_map]
    refine pairs_map (R := fun a b => a = b ∧ a ∈ cs) ⟨rfl, fun i a b x y => ?_⟩ fun _ a b _ _ r => ?_
    · rw [x] at y; cases y; exact ⟨rfl, mem_of x⟩
    · obtain ⟨rfl, r⟩ := r; exact candidate_near hK hv e a (h a r).1 (h a r).2
  have cap : Pairs (CandNear K)
      (if Arith.beq wF.future_time_5m Scoring.zero then cs.map (Scoring.candInput wF e)
        else Scoring.setFutureCentered (cs.map (Scoring.candInput wF e)))
      (if Arith.beq w.future_time_5m Scoring.zero then (cs.map exactCand).map (Scoring.candInput w e)
        else Scoring.setFutureCentered ((cs.map exactCand).map (Scoring.candInput w e))) := by
    rw [beq_zero (show wF.future_time_5m.isFinite = true from (hw.near 30).1), zero_rat, Scoring.rat_beq]
    by_cases c : w.future_time_5m = 0
    · simp only [hf.2 c, c, decide_true, ite_true]; exact pairs_mono base fun _ _ h => h.1
    · have : ¬ val wF.future_time_5m = 0 := fun x => c (hf.1 x)
      simp only [this, c, decide_false, Bool.false_eq_true, ite_false]
      exact centered_near (pairs_mono base fun _ _ h => h.1) (pairs_mono base fun _ _ h => h.2)
        (by rw [List.length_map]; exact hn) hs
  unfold Scoring.vmInputs
  dsimp only
  have u1 : (Arith.beq wF.user_video_continuation Scoring.zero : Bool) = true := by
    rw [beq_zero (show wF.user_video_continuation.isFinite = true from (hw.near 19).1)]; exact decide_eq_true hu.1
  have u2 : (Arith.beq w.user_video_continuation Scoring.zero : Bool) = true := by
    rw [zero_rat, hu.2]; rfl
  rw [u1, u2]
  simp only [ite_true]
  cases rules with
  | none => exact cap
  | some r =>
    refine pairs_map cap fun _ a b _ _ n => ?_
    have z : (Scoring.zero : Float).isFinite = true ∧ val (Scoring.zero : Float) = 0 := by decide +kernel
    unfold Scoring.setBonus exactRule
    rw [← n.author]
    refine { n with author := rfl, bonus_finite := ?_, bonus := ?_ }
    · change (if (r a.author_id).isFinite = true then r a.author_id else Scoring.zero).isFinite = true
      split
      · assumption
      · exact z.1
    · change (if true = true then (if (r a.author_id).isFinite = true then val (r a.author_id) else 0) else Scoring.zero) =
        val (if (r a.author_id).isFinite = true then r a.author_id else Scoring.zero)
      simp only [ite_true]; split
      · rfl
      · exact z.2.symm

/-- Without debiasing, `vm_compute` returns the value model's scores for the built inputs. -/
theorem compute_scores {α : Type} [Arith α] (m : Libm α) (p : Scoring.VmParams α) (sign : String → α)
    (rules : Option (Nat → α)) (r : Scoring.Request α) :
    (Scoring.vmCompute m p sign rules none r).scores =
      (Scoring.valueScores m (Scoring.weightsFrom m p sign)
        (Scoring.scoringContext p.ctx r.topic r.viewer_id r.now_ms r.following)
        (Scoring.vmInputs (Scoring.weightsFrom m p sign) p.exclude_ineligible rules r.candidates)).scores := by
  unfold Scoring.vmCompute
  dsimp only [Option.map_none, Option.getD_none, Option.isNone_none]
  split
  · rfl
  · simp only [Bool.or_true, ite_true]
end

/-! ## 13. Building and checking certificates -/

/-- Round a bound up to a short number, so that a certificate stays small. -/
def upTo (k : Nat) (x : Rat) : Rat := ((x * 2 ^ k).ceil : Rat) / 2 ^ k
def _root_.ForYou.Numerics.Bd.up (b : Bd) : Bd := ⟨upTo 8 b.mag, upTo 100 b.err⟩
def _root_.ForYou.Numerics.Bd.or (a b : Bd) : Bd := ⟨max a.mag b.mag, max a.err b.err⟩

/-- Limits chosen by the user of a certificate. Everything else is computed from them. -/
structure Limits where
  /-- Multiplicative mode, multipliers before the offset, class factors allowed. -/
  mult : Bool
  pre : Bool
  classes : Bool
  weight : Nat → Bd
  input : Nat → Bd
  bonus : Rat
  oon : Bd
  factor : Bd
  pow : Bd
  skip : Bd
  base : Rat
  /-- Least total and least positive part of the normaliser. -/
  lo : Rat
  pos : Rat

/-- A certificate for the given limits. Its correctness is not assumed: `Cert.ok` checks it. -/
def Limits.cert (L : Limits) : Cert :=
  let one : Bd := ⟨1, 0⟩
  let K : Caps := { weight := L.weight, input := L.input
                    reply := (addBd (L.weight 1) (L.weight 33)).up, dwell := (addBd (L.weight 12) (L.weight 34)).up }
  let P := posEx.bd L.weight
  let n4 := negEx.bd L.weight
  let n5 := addBd n4 (L.weight 26)
  let N : Norm := { mult := L.mult, neg := n5.up, tot := ((addBd P n5).or (addBd (addBd P (L.weight 32)) n4)).up, lo := L.lo, pos := L.pos }
  let engage := (addBd (engageEx.bd K.slot) (L.weight 32)).up
  let powOffset := ((L.weight 36).or cPower).up
  let skipIn := ((addBd (L.input 26) powOffset).or cBase).up
  let dwell := (mulBd (L.input 16) (L.weight 16)).up
  let time := (addBd one dwell).up
  let part := (mulBd L.skip engage).up
  let head := (if L.mult then engage.or (mulBd part time) else rawEx.bd K.slot).up
  let bandOf := fun (I : Bd) (least : Rat) =>
    let y := divBd (addBd I N.neg) N.tot N.lo
    let l := (mulBd y cN).up
    let h := (addBd I cN).up
    ({ low := ⟨max l.mag least, l.err⟩, high := h } : Band)
  let hb := bandOf head (1 / 256)
  let inverse := ((addBd (mulBd (divBd hb.low cN (1 / 1000)) N.tot) N.neg).or (addBd hb.high cN)).up
  let net := (addBd inverse ⟨L.bonus, 0⟩).up
  let nb := bandOf net (1 / 256)
  let band : Band := if L.pre || L.bonus = 0 then hb else { low := nb.low.or hb.low, high := nb.high.or hb.high }
  let rest := addBd one (L.weight 35)
  let diversity := ((addBd (mulBd rest L.pow) (L.weight 35)).or one).up
  let joined := (if L.classes then (band.low.or band.high).or dwell else band.low.or band.high).up
  let scaled := let m := mulBd diversity L.oon
    let p := mulBd m net
    (Bd.mk (max p.mag net.mag) (net.err * (2 + m.mag) + p.err)).up
  let preBand := bandOf scaled 0
  let gap := addBd joined joined
  let q := mulBd L.factor gap
  let usual := mulBd (mulBd joined diversity) L.oon
  let split := mulBd (mulBd L.oon (addBd q q)) diversity
  let out := (if L.pre then preBand.low.or preBand.high else if L.classes then usual.or split else usual).up
  { head := { caps := K, norm := N, engage := engage, head := head, band := hb
              mult := { powOffset := powOffset, skipIn := skipIn, skip := L.skip, dwell := dwell, time := time
                        partialProduct := part, base := L.base } }
    pre := L.pre, classes := L.classes, bonus := L.bonus, inverse := inverse, net := net, band := band, oon := L.oon, factor := L.factor, pow := L.pow
    diversity := diversity, joined := joined, scaled := scaled, preBand := preBand, out := out }

/-- Exact limits for one concrete pair of weight sets. -/
def weightLimits (wF : Weights Float) (w : Weights Rat) (i : Nat) : Bd :=
  ⟨ab (weightAt w i), ab (val (weightAt wF i) - weightAt w i)⟩

/-- Everything `WeightsNear` asks of concrete weights, as one evaluation. -/
def weightsCheck (wF : Weights Float) (w : Weights Rat) : Bool :=
  (List.range 38).all (fun i => (weightAt wF i).isFinite) &&
  (decide (val wF.bidirectional_follow_reply_weight_boost = 0) == decide (w.bidirectional_follow_reply_weight_boost = 0)) &&
  (decide (val wF.bidirectional_follow_dwell_weight_boost = 0) == decide (w.bidirectional_follow_dwell_weight_boost = 0)) &&
  wF.not_dwelled_power_exponent.isFinite &&
  (decide (val wF.not_dwelled_power_exponent = 0) == decide (w.not_dwelled_power_exponent = 0)) &&
  (wF.post_unexplored_include_out_of_network == w.post_unexplored_include_out_of_network) &&
  (wF.completion_min_video_duration_ms == w.completion_min_video_duration_ms) &&
  (wF.enable_author_diversity == w.enable_author_diversity) &&
  (wF.oon_rescore_in_network_replies_retweets == w.oon_rescore_in_network_replies_retweets) &&
  (wF.multiplier_pre_offset == w.multiplier_pre_offset) && (wF.multiplicative == w.multiplicative)

theorem weights_checked {wF : Weights Float} {w : Weights Rat} (h : weightsCheck wF w = true) {K : Caps}
    (hK : K.weight = weightLimits wF w) : WeightsNear K wF w := by
  simp only [weightsCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨fun i => ?_, h2, h3, ⟨h4, h5⟩, h6, h7, h8, h9, h10, h11⟩
  rw [hK]
  refine ⟨?_, Rat.le_refl, Rat.le_refl⟩
  by_cases c : i < 38
  · exact List.all_eq_true.1 h1 i (List.mem_range.2 c)
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 38 := ⟨i - 38, by omega⟩
    exact (by decide +kernel : (Scoring.zero : Float).isFinite = true)

/-! `PoolOk` as a computation, for concrete pools. -/

def apartCheck (e : Rat) (ys : List Rat) : Bool :=
  (List.range ys.length).all fun i => (List.range ys.length).all fun j =>
    i == j || decide (e < ab (ys.getD i 0 - ys.getD j 0))

theorem apart_checked {e : Rat} {ys : List Rat} (h : apartCheck e ys = true) : Apart e ys := by
  intro i j y y' n hi hj
  have li := (List.getElem?_eq_some_iff.1 hi).1
  have lj := (List.getElem?_eq_some_iff.1 hj).1
  have := List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 li)) j (List.mem_range.2 lj)
  simp only [Bool.or_eq_true, beq_iff_eq, n, false_or, decide_eq_true_eq] at this
  rw [List.getD, List.getD, hi, hj] at this
  exact this

def clearCheck (H : HeadCaps) (m : Libm Rat) (w : Weights Rat) (c : Cand Rat) : Bool :=
  if w.multiplicative then
    let e := Scoring.engageSum w c + w.engage_bias
    c.phoenix_scores.not_dwelled_score.all
        (fun p => decide (H.mult.base ≤ p + Scoring.rmax w.not_dwelled_power_offset Scoring.minPowerOffset)) &&
      decide (H.engage.err < ab e) &&
      (decide (e < 0) || decide (H.head.err < Scoring.skipScore m w c * e * Scoring.timeFactor w c))
  else c.weighted_score.isSome || decide (H.head.err < ab (Scoring.weightedScore w c))

theorem clear_checked {H : HeadCaps} {m : Libm Rat} {w : Weights Rat} {c : Cand Rat}
    (h : clearCheck H m w c = true) : Clear H m w c := by
  unfold clearCheck at h; unfold Clear
  split <;> rename_i t
  · rw [ite_eq_left t] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun p hp => ?_, h.1.2, fun g => h.2.resolve_left (Rat.not_lt.2 g)⟩
    have := h.1.1
    rw [show c.phoenix_scores.not_dwelled_score = some p from hp] at this
    simpa using this
  · rw [ite_eq_right t] at h
    intro n
    rw [n] at h; simpa using h

/-- Runs every condition of `PoolOk`. -/
def poolCheck (C : Cert) (m : Libm Rat) (w : Weights Rat) (x : Ctx Rat) (cs : List (Cand Rat)) : Bool :=
  let mus := Scoring.multipliers m w x cs (cs.map (Scoring.baseWeighted m w))
  let lifts := (Scoring.firstLift cs).isSome
  cs.all (fun c =>
    c.weighted_score.all (fun s => decide (-C.head.band.low.mag ≤ s) && decide (s ≤ C.head.band.high.mag)) &&
    decide (ab c.author_exploration_bonus ≤ C.bonus) && clearCheck C.head m w c &&
    (w.multiplier_pre_offset || decide (c.author_exploration_bonus = 0) ||
      decide (C.net.err < ab (Scoring.unoffsetScore (Scoring.baseWeighted m w c) w + c.author_exploration_bonus)))) &&
  (!w.multiplier_pre_offset || (cs.zip mus).all fun (c, mu) =>
    decide (C.scaled.err < ab (preScaled w (Scoring.baseWeighted m w c) c mu))) &&
  (!(w.enable_author_diversity || !w.multiplier_pre_offset && lifts) ||
    apartCheck (2 * C.joined.err) (ordering m w cs)) &&
  (!(w.multiplier_pre_offset && lifts) || apartCheck (2 * C.out.err) (early m w x cs))

theorem pool_checked {C : Cert} {m : Libm Rat} {w : Weights Rat} {x : Ctx Rat} {cs : List (Cand Rat)}
    (h : poolCheck C m w x cs = true) : PoolOk C m w x cs := by
  simp only [poolCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun c hc s hs => ?_, fun c hc => (h1 c hc).1.1.2, fun c hc => clear_checked (h1 c hc).1.2,
    fun p c hc z => ?_, fun p i c mu hc hmu => ?_, fun p => ?_, fun p q => ?_⟩
  · have := (h1 c hc).1.1.1
    rw [show c.weighted_score = some s from hs] at this
    simpa using this
  · have := (h1 c hc).2
    rcases this with (t | t) | t
    · rw [p] at t; cases t
    · exact absurd t z
    · exact t
  · rcases h2 with t | t
    · rw [p] at t; cases t
    · exact t (c, mu) (mem_of (List.getElem?_zip_eq_some.2 ⟨hc, hmu⟩))
  · apply apart_checked
    refine h3.resolve_left fun t => ?_
    rcases p with p | p
    · rw [p] at t; cases t.1
    · rcases t.2 with u | u
      · rw [p.1] at u; cases u
      · rw [p.2] at u; cases u
  · apply apart_checked
    refine h4.resolve_left fun t => ?_
    rcases t with u | u
    · rw [p] at u; cases u
    · rw [q] at u; cases u

section
/-! ## 14. The published settings, and settings that turn the unused modes on -/

/-- `Scoring.defaults` as the f64 literals in params.rs. -/
def published : Weights Float where
  favorite := 0.708
  reply := 5
  retweet := 1
  photo_expand := 0.05
  video_open := 0
  click := 0.274
  open_link := 0.2
  profile_click := 0
  vqv := 0
  share := 2.118
  share_via_dm := 5
  share_via_copy_link := 20
  dwell := 0.05
  quote := 7
  quoted_click := 0.05
  quoted_vqv := 0
  follow_author := 4
  post_unexplored := 0.02
  post_unexplored_include_out_of_network := true
  post_video := 25
  grok_analyze := 0
  completion := 0
  completion_min_video_duration_ms := 30000
  not_interested := -61.8
  block_author := -31.2
  mute_author := -58.8
  report := -234
  not_dwelled := -0.02
  cont_dwell_time := 0.0075
  cont_click_dwell_time := 0.385
  video_continuation := 0.005
  user_video_continuation := 0
  profile_visit_secs := 0.01
  future_time_5m := 0.000225
  min_video_duration_ms := 10000
  enable_quoted_vqv_duration_check := false
  bidirectional_follow_reply_weight_boost := 15
  bidirectional_follow_dwell_weight_boost := 0
  enable_author_diversity := true
  author_diversity_decay := 0.5
  author_diversity_floor := 0.25
  oon_rescore_in_network_replies_retweets := true
  multiplier_pre_offset := false
  multiplicative := false
  not_dwelled_power_exponent := 0
  not_dwelled_power_offset := 0.01
  engage_bias := 0

/-- Probabilities up to 1, durations up to an hour, and a machine-centred session time. -/
def inputLimits (i : Nat) : Bd := if i = 30 then cSession else if 16 ≤ i ∧ i ≤ 20 then ⟨3600, 0⟩ else ⟨1, 0⟩

/-- Limits for concrete weights. Decay powers may be off by 2⁻⁵². -/
def limits (wF : Weights Float) (w : Weights Rat) (lo pos : Rat) : Limits where
  mult := w.multiplicative
  pre := w.multiplier_pre_offset
  classes := false
  weight := weightLimits wF w
  input := inputLimits
  bonus := 0
  oon := ⟨1, two (-53)⟩
  factor := ⟨0, 0⟩
  pow := ⟨1, two (-52)⟩
  skip := ⟨1, 0⟩
  base := 1 / 100
  lo := lo
  pos := pos

def publishedCert : Cert := (limits published Scoring.defaults 456 70).cert
def bonusCert : Cert := { limits published Scoring.defaults 456 70 with bonus := 1 }.cert
def classCert : Cert := { limits published Scoring.defaults 456 70 with classes := true, factor := ⟨1, two (-53)⟩ }.cert

/-- Multipliers before the offset. -/
def preF : Weights Float := { published with multiplier_pre_offset := true }
def preR : Weights Rat := { Scoring.defaults with multiplier_pre_offset := true }
def preCert : Cert := { limits preF preR 456 70 with bonus := 1 }.cert

/-- Multiplicative mode with exponent -1, which needs a real quotient from `powf`. -/
def multF : Weights Float := { published with multiplicative := true, not_dwelled_power_exponent := -1, engage_bias := 0.5 }
def multR : Weights Rat := { Scoring.defaults with multiplicative := true, not_dwelled_power_exponent := -1, engage_bias := 1 / 2 }
def multCert : Cert := { limits multF multR 456 70 with skip := ⟨100, two (-38)⟩ }.cert
def multPreF : Weights Float := { multF with multiplier_pre_offset := true }
def multPreR : Weights Rat := { multR with multiplier_pre_offset := true }
def multPreCert : Cert := { limits multPreF multPreR 456 70 with skip := ⟨100, two (-38)⟩, bonus := 1 }.cert
/-- What the request theorems need from one pair of weights and its certificate. -/
structure Setting (C : Cert) (wF : Weights Float) (w : Weights Rat) : Prop where
  cert : C.ok = true
  caps : C.head.caps.weight = weightLimits wF w
  weights : weightsCheck wF w = true
  normal : Normal C.head.norm w
  before : w.multiplier_pre_offset = C.pre
  inputs : C.head.caps.input = inputLimits
  duration : wF.min_video_duration_ms = w.min_video_duration_ms
  user_video : val wF.user_video_continuation = 0 ∧ w.user_video_continuation = 0
  future : val wF.future_time_5m = 0 ↔ w.future_time_5m = 0

theorem normal_of {N : Norm} {w : Weights Rat} (h : (w.multiplicative == N.mult &&
    decide (N.lo ≤ Scoring.offsetTotalSum w) &&
    decide (N.pos ≤ Scoring.offsetTotalSum w - Scoring.offsetNegativeSum w)) = true) : Normal N w := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem published_setting : Setting publishedCert published Scoring.defaults :=
  ⟨by decide +kernel, rfl, by decide +kernel, normal_of (by decide +kernel), rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem bonus_setting : Setting bonusCert published Scoring.defaults :=
  ⟨by decide +kernel, rfl, by decide +kernel, normal_of (by decide +kernel), rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem class_setting : Setting classCert published Scoring.defaults :=
  ⟨by decide +kernel, rfl, by decide +kernel, normal_of (by decide +kernel), rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem pre_setting : Setting preCert preF preR :=
  ⟨by decide +kernel, rfl, by decide +kernel, normal_of (by decide +kernel), rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem mult_setting : Setting multCert multF multR :=
  ⟨by decide +kernel, rfl, by decide +kernel, normal_of (by decide +kernel), rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem mult_pre_setting : Setting multPreCert multPreF multPreR :=
  ⟨by decide +kernel, rfl, by decide +kernel, normal_of (by decide +kernel), rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- The bounds in round numbers: first for scores that are sorted before the multipliers, then for
final scores. -/
theorem bounds :
    (publishedCert.joined.err ≤ two (-37) ∧ publishedCert.out.err ≤ two (-36)) ∧
    (bonusCert.joined.err ≤ two (-36) ∧ bonusCert.out.err ≤ two (-35)) ∧
    (classCert.joined.err ≤ two (-37) ∧ classCert.out.err ≤ two (-34)) ∧
    (preCert.joined.err ≤ two (-37) ∧ preCert.out.err ≤ two (-33)) ∧
    (multCert.joined.err ≤ two (-22) ∧ multCert.out.err ≤ two (-21)) ∧
    (multPreCert.joined.err ≤ two (-22) ∧ multPreCert.out.err ≤ two (-19)) := by decide +kernel

/-! ## 15. From a request to an order -/

/-- Limits on a request, stated on the f64 values the service receives. -/
def RequestOk (K : Caps) (cs : List (RankCand Float)) : Prop :=
  cs.length ≤ 4096 ∧
    ∀ c ∈ cs, (∀ s ∈ c.phoenix_scores, InRange K s) ∧ ∀ s ∈ c.weighted_score, s.isFinite = true

/-- The exact inputs that the request stands for. -/
def exactInputs (w : Weights Rat) (e : Bool) (rules : Option (Nat → Float)) (cs : List (RankCand Float)) :
    List (Cand Rat) := Scoring.vmInputs w e (rules.map exactRule) (cs.map exactCand)

variable {C : Cert} {wF : Weights Float} {w : Weights Rat} {mF : Libm Float} {m : Libm Rat} {xF : Ctx Float} {x : Ctx Rat}
  {e : Bool} {rules : Option (Nat → Float)} {cs : List (RankCand Float)}

theorem request_machine (S : Setting C wF w) (hx : CtxNear C xF x) (hp : SkipPow C.head mF m wF w)
    (hd : ∀ n, w.enable_author_diversity = true → n ≤ 4096 → DecayPow C mF m wF w n) (R : RequestOk C.head.caps cs) :
    MachineOk C mF m wF w xF x (Scoring.vmInputs wF e rules cs) (exactInputs w e rules cs) := by
  have hw := weights_checked S.weights S.caps
  have near := inputs_near (K := C.head.caps) (rules := rules) (e := e)
    (by intro i; rw [S.inputs]; unfold inputLimits; split
        · decide +kernel
        · split <;> decide +kernel)
    (by rw [S.inputs]; decide +kernel) hw S.duration cs R.1 R.2 S.user_video S.future
  refine ⟨S.cert, hw, S.normal, hx, S.before, hp, fun h => hd _ h ?_, near⟩
  have len : (Scoring.vmInputs wF e rules cs).length = cs.length := by
    unfold Scoring.vmInputs Scoring.setFutureCentered Scoring.setUserVideoContinuation
    dsimp only
    cases rules <;> (repeat' split) <;> simp
  have l2 := near.1; rw [len] at l2; exact l2 ▸ R.1

/-- End-to-end error bound: request in, final scores out, in every mode that a `Setting` covers. -/
theorem request_error (S : Setting C wF w) (hx : CtxNear C xF x) (hp : SkipPow C.head mF m wF w)
    (hd : ∀ n, w.enable_author_diversity = true → n ≤ 4096 → DecayPow C mF m wF w n) (R : RequestOk C.head.caps cs)
    (P : PoolOk C m w x (exactInputs w e rules cs)) :
    Pairs (fun a b => Approx a b C.out) (Scoring.valueScores mF wF xF (Scoring.vmInputs wF e rules cs)).scores
      (Scoring.valueScores m w x (exactInputs w e rules cs)).scores :=
  (pool_near (request_machine S hx hp hd R) P).2

/-- End-to-end order: request in, ranking out. -/
theorem request_order (S : Setting C wF w) (hx : CtxNear C xF x) (hp : SkipPow C.head mF m wF w)
    (hd : ∀ n, w.enable_author_diversity = true → n ≤ 4096 → DecayPow C mF m wF w n) (R : RequestOk C.head.caps cs)
    (P : PoolOk C m w x (exactInputs w e rules cs))
    (a : Apart (2 * C.out.err) (settled m w x (exactInputs w e rules cs))) :
    ranking (Scoring.valueScores mF wF xF (Scoring.vmInputs wF e rules cs)).scores =
      ranking (Scoring.valueScores m w x (exactInputs w e rules cs)).scores :=
  pool_ranking (request_machine S hx hp hd R) P a

/-- The same order for `vm_compute`, whenever debiasing does not apply. -/
theorem compute_order {pF : Scoring.VmParams Float} {sF : String → Float} {r : Scoring.Request Float}
    (hwF : Scoring.weightsFrom mF pF sF = wF) (S : Setting C wF w)
    (hx : CtxNear C (Scoring.scoringContext pF.ctx r.topic r.viewer_id r.now_ms r.following) x)
    (hp : SkipPow C.head mF m wF w)
    (hd : ∀ n, w.enable_author_diversity = true → n ≤ 4096 → DecayPow C mF m wF w n)
    (R : RequestOk C.head.caps r.candidates) (P : PoolOk C m w x (exactInputs w pF.exclude_ineligible rules r.candidates))
    (a : Apart (2 * C.out.err) (settled m w x (exactInputs w pF.exclude_ineligible rules r.candidates))) :
    ranking (Scoring.vmCompute mF pF sF rules none r).scores =
      ranking (Scoring.valueScores m w x (exactInputs w pF.exclude_ineligible rules r.candidates)).scores := by
  rw [compute_scores, hwF]; exact request_order S hx hp hd R P a

/-- After `as f32`, an order can be lost only if the exact scores are close. The first part never
reverses. The second keeps the order strict. `M` is any size limit for the two scores. -/
theorem served_order {a b : Float} {p q : Rat} {o : Bd} {M : Rat} (ha : Approx a p o) (hb : Approx b q o)
    (hp : ab p ≤ M) (hq : ab q ≤ M) (hM : M + o.err < two 127) (gap : 2 * o.err < q - p) :
    ¬ toF32 b < toF32 a ∧ (2 * o.err + 2 * ((M + o.err) * two (-24) + two (-150)) < q - p → toF32 a < toF32 b) := by
  have h1 := ha.2.1
  have h2 := hb.2.1
  have s1 : ab (val a) ≤ M + o.err := by unfold ab at *; grind
  have s2 : ab (val b) ≤ M + o.err := by unfold ab at *; grind
  have lt : a < b := (lt_exact ha.1 hb.1).2 (by unfold ab at *; grind)
  refine ⟨narrow_mono ha.1 hb.1 (by grind) (by grind) lt, fun g => narrow_strict ha.1 hb.1 hM s1 s2 ?_⟩
  unfold ab at h1 h2; grind
end

/-! ## 16. The assumptions can hold

`powf` has no specified accuracy, so it is a hypothesis. `modelF` is one function that satisfies it:
powers of one half, correctly rounded, and a rounded reciprocal. -/

def modelF : Libm Float where
  pow x y := if y == -1 then 1 / x else halfPow y.toUInt64.toNat
  exp x := x
  ln x := x
  sqrt x := x

def modelR : Libm Rat where
  pow x y := if y = -1 then 1 / x else (0.5 : Rat) ^ y.num.toNat
  exp x := x
  ln x := x
  sqrt x := x

theorem model_decay {C : Cert} {wF : Weights Float} {w : Weights Rat} (h : C.pow = ⟨1, two (-52)⟩) (n : Nat)
    (hn : n ≤ 4096) : DecayPow C modelF modelR wF w n := by
  intro k hk
  have lim : k < 2 ^ 53 := Nat.lt_of_le_of_lt (Nat.le_trans hk hn) (by decide +kernel)
  have o := ofInt_exact lim
  have kn := natCast_nonneg k
  have e1 : (Float.ofInt k == -1) = false := by
    have m : (-1 : Float).isFinite = true ∧ val (-1) = -1 := by decide +kernel
    rw [beq_exact o.1 m.1, o.2, m.2]; apply decide_eq_false; grind
  have e2 : (Float.ofInt k).toUInt64.toNat = k := by
    have b : (k : Rat) < two 63 := by
      have a : (k : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.2 lim
      have : ((2 ^ 53 : Nat) : Rat) < two 63 := by decide +kernel
      grind
    have t := trunc_spec o.1 (by rw [o.2]; exact kn) (by rw [o.2]; exact b)
    rw [o.2] at t
    have t1 := Rat.natCast_le_natCast.1 t.1
    have t2 : (k : Rat) < (((Float.ofInt k).toUInt64.toNat + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; exact t.2
    have t3 := Rat.natCast_lt_natCast.1 t2
    omega
  have e3 : ¬ ((k : Int) : Rat) = -1 := by
    intro h; have : (k : Rat) = -1 := h; grind
  change Approx (if (Float.ofInt k == -1) = true then 1 / wF.author_diversity_decay else halfPow (Float.ofInt k).toUInt64.toNat)
    (if ((k : Int) : Rat) = -1 then 1 / w.author_diversity_decay else (0.5 : Rat) ^ ((k : Int) : Rat).num.toNat) C.pow
  rw [e1, e2, ite_eq_right e3, h]
  change Approx (halfPow k) ((0.5 : Rat) ^ k) _
  have r := halfPow_refines k
  have p : ab ((0.5 : Rat) ^ k) ≤ 1 := by
    have q := two_pos (-(k : Int))
    have b : two (-(k : Int)) ≤ two 0 := two_le (by omega)
    rw [show two 0 = 1 by decide +kernel] at b
    rw [half_two]; unfold ab; grind
  refine ⟨r.1, Rat.le_trans r.2.1.error ?_, p⟩
  have m := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt (two_pos (-53)))
  have : 1 * two (-53) + two (-1075) ≤ two (-52) := by decide +kernel
  grind

/-- No power is taken when the exponent is zero or the mode is additive. -/
theorem no_skip {H : HeadCaps} {mF : Libm Float} {m : Libm Rat} {wF : Weights Float} {w : Weights Rat}
    (h : w.multiplicative = false) : SkipPow H mF m wF w := by
  intro h2; rw [h] at h2; cases h2

theorem model_skip {H : HeadCaps} {wF : Weights Float} {w : Weights Rat}
    (h1 : wF.not_dwelled_power_exponent == -1) (h2 : w.not_dwelled_power_exponent = -1) (hb : H.mult.base = 1 / 100)
    (he : H.mult.skipIn.err < 1 / 100) (hs : fits (divBd ⟨1, 0⟩ H.mult.skipIn (1 / 100)) H.mult.skip = true) :
    SkipPow H modelF modelR wF w := by
  intro _ _ x a hx ha
  unfold modelF modelR
  simp only [h1, h2, ite_true]
  rw [hb] at ha
  have one : Approx (1 : Float) 1 ⟨1, 0⟩ := by unfold Approx; decide +kernel
  exact div_fit hs he (by unfold ab; grind) one hx

theorem mult_model : SkipPow multCert.head modelF modelR multF multR :=
  model_skip (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
theorem mult_pre_model : SkipPow multPreCert.head modelF modelR multPreF multPreR :=
  model_skip (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)

/-- An out-of-network factor of 0.75, exact in both readings. -/
def outsideF : Ctx Float := { effective_oon_weight := 0.75 }
def outsideR : Ctx Rat := { effective_oon_weight := 3 / 4 }

theorem outside_near {C : Cert} (h : C.oon = ⟨1, two (-53)⟩) : CtxNear C outsideF outsideR := by
  refine ⟨?_, trivial, trivial⟩
  rw [h]; unfold Approx; decide +kernel

/-- Published mode settings leave the published weights as they are. The stored power offset is 0, and
`set_multiplicative` raises it to 0.01. -/
theorem published_params (m : Libm Float) (p : Scoring.VmParams Float) (sign : String → Float)
    (h1 : p.weights = { published with not_dwelled_power_offset := 0 }) (h2 : p.mode = "weighted") (h3 : p.exponent = 0)
    (h4 : p.power_offset = 0) (h5 : p.bias = 0) (h6 : p.sigma = 0) : Scoring.weightsFrom m p sign = published := by
  have a : (Arith.le (0 : Float) Scoring.zero : Bool) = true := by decide +kernel
  have b : (Arith.fin (0 : Float) : Bool) = true := by decide +kernel
  have c : Scoring.rmax (0 : Float) Scoring.minPowerOffset = 0.01 := by decide +kernel
  have d : ("weighted" == "multiplicative") = false := by decide +kernel
  unfold Scoring.weightsFrom Scoring.perturbed Scoring.setMultiplicative
  rw [h1, h2, h3, h4, h5, h6, a, b, c, d]; rfl

/-! ### A pool that meets every condition, in each mode -/

/-- Five posts: two by author 1, one lifted to second place, and three session times. -/
def pool : List (RankCand Float) := [
  { author_id := 1, in_network := true, phoenix_scores := some
      { favorite_score := some 0.1, not_dwelled_score := some 0.6, home_future_time_5m_secs := some 300.5 } },
  { author_id := 1, in_network := true, phoenix_scores := some
      { favorite_score := some 0.3, not_dwelled_score := some 0.4, home_future_time_5m_secs := some 100.1 } },
  { author_id := 2, phoenix_scores := some
      { reply_score := some 0.07, not_dwelled_score := some 0.5, dwell_time := some 12.7 } },
  { author_id := 3, cold_start_lift_to_rank := some 1, phoenix_scores := some
      { click_score := some 0.2, not_dwelled_score := some 0.9, home_future_time_5m_secs := some 7.3 } },
  { author_id := 4, in_network := true, phoenix_scores := some { report_score := some 0.01, block_author_score := some 0.2 } }]

/-- A bonus for author 2 only. -/
def poolRule (a : Nat) : Float := if a = 2 then 0.25 else 0

theorem pool_ok (K : Caps) (h : K.input = inputLimits) : RequestOk K pool := by
  refine ⟨by decide, ?_⟩
  have : ∀ c ∈ pool, (∀ s ∈ c.phoenix_scores,
      (∀ i ∈ List.range 32, i ≠ 30 → ∀ y ∈ scoreAt s i, y.isFinite = true ∧ ab (val y) ≤ (inputLimits i).mag) ∧
        ∀ y ∈ s.home_future_time_5m_secs, y.isFinite = true → ab (val y) ≤ 3600) ∧
      ∀ s ∈ c.weighted_score, s.isFinite = true := by decide +kernel
  intro c hc
  have t := this c hc
  refine ⟨fun s hs => ⟨fun i hi y hy => ?_, (t.1 s hs).2⟩, t.2⟩
  rw [h]
  by_cases c : i < 32
  · exact (t.1 s hs).1 i (List.mem_range.2 c) hi y hy
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 32 := ⟨i - 32, by omega⟩
    cases hy

/-- One evaluation of all ideal conditions for a request. -/
def requestCheck (C : Cert) (w : Weights Rat) (x : Ctx Rat) (rules : Option (Nat → Float)) (cs : List (RankCand Float)) : Bool :=
  poolCheck C modelR w x (exactInputs w false rules cs) &&
    apartCheck (2 * C.out.err) (settled modelR w x (exactInputs w false rules cs))

theorem check_order {C : Cert} {wF : Weights Float} {w : Weights Rat} {rules : Option (Nat → Float)}
    {cs : List (RankCand Float)} (S : Setting C wF w) (hp : C.pow = ⟨1, two (-52)⟩) (ho : C.oon = ⟨1, two (-53)⟩)
    (sk : SkipPow C.head modelF modelR wF w) (R : RequestOk C.head.caps cs)
    (h : requestCheck C w outsideR rules cs = true) :
    ranking (Scoring.valueScores modelF wF outsideF (Scoring.vmInputs wF false rules cs)).scores =
      ranking (Scoring.valueScores modelR w outsideR (exactInputs w false rules cs)).scores := by
  simp only [requestCheck, Bool.and_eq_true] at h
  exact request_order S (outside_near ho) sk (fun n _ hn => model_decay hp n hn) R (pool_checked h.1) (apart_checked h.2)
/-! `List.mergeSort` uses well-founded recursion, which the kernel does not evaluate. This copy counts
down instead, and equals it for every comparison, transitive or not. -/

def fuelMerge {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys => if le x y then x :: fuelMerge le n xs (y :: ys) else y :: fuelMerge le n (x :: xs) ys

def fuelSort {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | _, [] => []
  | _, [a] => [a]
  | 0, a :: b :: l => a :: b :: l
  | n + 1, a :: b :: l =>
    let k := (l.length + 3) / 2
    fuelMerge le (l.length + 2) (fuelSort le n ((a :: b :: l).take k)) (fuelSort le n ((a :: b :: l).drop k))

theorem fuelMerge_eq {α : Type} (le : α → α → Bool) (n : Nat) :
    ∀ xs ys : List α, xs.length + ys.length ≤ n → fuelMerge le n xs ys = List.merge xs ys le := by
  induction n with
  | zero =>
    intro xs ys h
    have a : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have b : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst a; subst b; simp [fuelMerge]
  | succ n ih =>
    intro xs ys h
    match xs, ys with
    | [], ys => simp [fuelMerge]
    | x :: xs, [] => simp [fuelMerge]
    | x :: xs, y :: ys =>
      simp only [List.length_cons] at h
      simp only [fuelMerge]
      rw [List.cons_merge_cons, ih _ _ (by simp only [List.length_cons]; omega), ih _ _ (by simp only [List.length_cons]; omega)]

theorem fuelSort_eq {α : Type} (le : α → α → Bool) (n : Nat) :
    ∀ l : List α, l.length ≤ n → fuelSort le n l = l.mergeSort le := by
  induction n with
  | zero => intro l h; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [fuelSort]
  | succ n ih =>
    intro l h
    match l with
    | [] => simp [fuelSort]
    | [a] => simp [fuelSort]
    | a :: b :: l =>
      simp only [List.length_cons] at h
      simp only [fuelSort]
      have e1 : ((a :: b :: l).take ((l.length + 3) / 2)).length = (l.length + 3) / 2 := by
        rw [List.length_take]; simp only [List.length_cons]; omega
      have e2 : ((a :: b :: l).drop ((l.length + 3) / 2)).length = l.length + 2 - (l.length + 3) / 2 := by
        rw [List.length_drop]; simp only [List.length_cons]
      rw [ih _ (by rw [e1]; omega), ih _ (by rw [e2]; omega), fuelMerge_eq, ← List.mergeSort_append, List.take_append_drop]
      · rw [e1, e2]; omega
      · rw [e1, e2]; omega
      · rw [List.length_mergeSort, List.length_mergeSort, e1, e2]; omega

theorem sort_fuel {α : Type} (le : α → α → Bool) (l : List α) : l.mergeSort le = fuelSort le l.length l :=
  (fuelSort_eq le _ l (Nat.le_refl _)).symm

/-- Replace each sort by the counting copy, then let the kernel evaluate the statement. -/
macro "evaluate" : tactic => `(tactic|
  (simp only [requestCheck, poolCheck, settled, early, ordering, ranking, Scoring.valueScores, Scoring.valueScoresWith,
      Scoring.multipliers, Scoring.authorPoolCounts, Scoring.coldStart, Scoring.sortDesc, Scoring.descOrder, sort_fuel]
   decide +kernel))

/-- The hypotheses of `request_order` hold together, in all six settings, on one pool with a repeated
author, a lift, computed session centring and, where the setting has one, a bonus. -/
theorem demo_published : ranking (Scoring.valueScores modelF published outsideF (Scoring.vmInputs published false none pool)).scores =
    ranking (Scoring.valueScores modelR Scoring.defaults outsideR (exactInputs Scoring.defaults false none pool)).scores :=
  check_order published_setting rfl rfl (no_skip rfl) (pool_ok _ rfl) (by evaluate)
theorem demo_bonus : ranking (Scoring.valueScores modelF published outsideF (Scoring.vmInputs published false (some poolRule) pool)).scores =
    ranking (Scoring.valueScores modelR Scoring.defaults outsideR (exactInputs Scoring.defaults false (some poolRule) pool)).scores :=
  check_order bonus_setting rfl rfl (no_skip rfl) (pool_ok _ rfl) (by evaluate)
theorem demo_pre : ranking (Scoring.valueScores modelF preF outsideF (Scoring.vmInputs preF false (some poolRule) pool)).scores =
    ranking (Scoring.valueScores modelR preR outsideR (exactInputs preR false (some poolRule) pool)).scores :=
  check_order pre_setting rfl rfl (no_skip rfl) (pool_ok _ rfl) (by evaluate)
theorem demo_mult : ranking (Scoring.valueScores modelF multF outsideF (Scoring.vmInputs multF false none pool)).scores =
    ranking (Scoring.valueScores modelR multR outsideR (exactInputs multR false none pool)).scores :=
  check_order mult_setting rfl rfl mult_model (pool_ok _ rfl) (by evaluate)
theorem demo_mult_pre : ranking (Scoring.valueScores modelF multPreF outsideF (Scoring.vmInputs multPreF false (some poolRule) pool)).scores =
    ranking (Scoring.valueScores modelR multPreR outsideR (exactInputs multPreR false (some poolRule) pool)).scores :=
  check_order mult_pre_setting rfl rfl mult_pre_model (pool_ok _ rfl) (by evaluate)

/-- Class factors of 0.5 and 1 for both networks. -/
def splitF : Ctx Float :=
  { effective_oon_weight := 0.75, oon_factors := some ⟨0.5, 1⟩, in_network_factors := some ⟨1, 0.5⟩ }
def splitR : Ctx Rat :=
  { effective_oon_weight := 3 / 4, oon_factors := some ⟨1 / 2, 1⟩, in_network_factors := some ⟨1, 1 / 2⟩ }
theorem split_near : CtxNear classCert splitF splitR := by
  refine ⟨?_, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩ <;> unfold Approx <;> decide +kernel

theorem demo_class : ranking (Scoring.valueScores modelF published splitF (Scoring.vmInputs published false none pool)).scores =
    ranking (Scoring.valueScores modelR Scoring.defaults splitR (exactInputs Scoring.defaults false none pool)).scores :=
  request_order class_setting split_near (no_skip rfl) (fun n _ hn => model_decay rfl n hn) (pool_ok _ rfl)
    (pool_checked (by evaluate)) (apart_checked (by evaluate))

/-! ## 17. Where the conditions fail -/

/-- One out-of-network post, then three posts whose only prediction is the same session time. -/
def seamPool : List (RankCand Float) :=
  { author_id := 1, phoenix_scores := some { favorite_score := some 0.0002 } } ::
    [2, 3, 4].map fun a => { author_id := a, in_network := true, phoenix_scores := some { home_future_time_5m_secs := some 0.1 } }

/-- Three equal session times have a centred value of zero. In f64 their mean rounds up, so the
centred value is negative, the score drops across the jump, and all three posts lose a comparison
that they win by more than 10⁻⁴ in exact arithmetic. Published weights, no bonus. -/
theorem centering_seam_flip :
    let machine := (Scoring.valueScores modelF published outsideF (Scoring.vmInputs published false none seamPool)).scores
    let exact := (Scoring.valueScores modelR Scoring.defaults outsideR (exactInputs Scoring.defaults false none seamPool)).scores
    ranking machine = [0, 1, 2, 3] ∧ ranking exact = [1, 2, 3, 0] ∧
      exact.getD 0 0 + 1 / 10000 < exact.getD 1 0 := by evaluate

/-- P(block) = 0.004 costs 0.1248, which a bonus of 0.1248 cancels. The exact sum of the f64 inputs is
just below zero. The offset is undone and redone in f64, which gives a sum above zero. -/
def bonusPool : List (RankCand Float) := [
  { author_id := 1, phoenix_scores := some { favorite_score := some 0.0002 } },
  { author_id := 2, in_network := true, phoenix_scores := some { block_author_score := some 0.004 } }]
def bonusRule (a : Nat) : Float := if a = 2 then 0.1248 else 0

theorem bonus_seam_flip :
    let machine := (Scoring.valueScores modelF published outsideF (Scoring.vmInputs published false (some bonusRule) bonusPool)).scores
    let exact := (Scoring.valueScores modelR Scoring.defaults outsideR (exactInputs Scoring.defaults false (some bonusRule) bonusPool)).scores
    ranking machine = [1, 0] ∧ ranking exact = [0, 1] ∧ exact.getD 1 0 + 1 / 100000 < exact.getD 0 0 := by evaluate

/-- One in-network post with P(report) = 10⁻¹⁷ and nothing else. -/
def tinyPool : List (RankCand Float) := [
  { author_id := 1, in_network := true, phoenix_scores := some { report_score := some 1e-17 } }]

/-- With neutral multipliers and no bonus, putting the multipliers before the offset changes nothing in
exact arithmetic. In f64 it lifts this post across the jump, by more than 10⁻⁴. -/
theorem pre_offset_jump :
    let score := fun (w : Weights Float) => (Scoring.valueScores modelF w {} (Scoring.vmInputs w false none tinyPool)).scores.map val
    let exact := fun (w : Weights Rat) => (Scoring.valueScores modelR w {} (exactInputs w false none tinyPool)).scores
    exact preR = exact Scoring.defaults ∧ (score published).getD 0 0 + 1 / 10000 < (score preF).getD 0 0 := by evaluate

end ForYou.ScoreBounds
